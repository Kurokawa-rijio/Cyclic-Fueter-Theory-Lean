/-
  鍵 K2（VII.8-C、5/6）：楕円体 M の内部の Dirac 作用素と、点ごとの Lichnerowicz の等式。

  スピノルは外の自明なスピノル束の制限：ψ : E → S（M の近くの関数。Dψ は M 上の値だけで決まる、`dirac_congr`）。
    スピン接続 ∇_vψ = Dψ(v) − ½γ(Wv)γ(ν)ψ（`snabla`、v は接ベクトル）
    Dirac 作用素 Dψ = Σ_i γ(t_i)∇_{t_i}ψ（`dirac`。接空間の正規直交基底の取り方によらない、`dirac_frame`）
  約束：γ(v)² = +|v|²、i は掛けていないので D は（形式的に）反自己共役で D² = ∇² − R/4。核は iD の核と同じ。
  スピン接続であることの根拠：γ(ν) は平行（`snabla_nu`）、接ベクトル場 Y について ∇_v(γ(Y)ψ) = γ(∇_vY)ψ + γ(Y)∇_vψ
  （`snabla_clifford`、右辺の ∇_vY は Levi-Civita 接続）、内積を保つ（`snabla_metric`）。
  γ(ν) は D と反可換（`dirac_nu`）：n が奇数のとき S は内在的なスピノル束の 2 個分を含む。S の核が 0 なら部分も 0。

  示すこと（ψ は x の近くで C² 級、x ∈ M。Dψ = 0 は仮定しない）：
    ½Δ|ψ|² = Σ|∇_{t_i}ψ|² + ¼(H² − tr W²)|ψ|² + ⟨ψ, D(Dψ)⟩（`lichnerowicz_pointwise`）
  Δf = Σ_i t_i(t_i f)（t_i = Pβ_i は点とともに動く。M の Laplace–Beltrami 作用素 = Σ D²f(t_i, t_i) − H ∂_νf、`lap_eq`）。
  最後に、f が M 上の最大点で Δf ≤ 0（`lap_nonpos_of_max`）と、R > 0 なら核が 0 であること（`kernel_zero`）を示す。
  測度も部分積分も使わない。
-/
import CFT.Quantum.EllipsoidCliffordAlgebra
import CFT.Quantum.EllipsoidShapeOperator

namespace CFT.EllipsoidDirac -- Dirac 作用素

open Finset Filter Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {E S F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] E} {γ : E →L[ℝ] S →L[ℝ] S} {x : E} {c : ℝ}

/-- スピン接続 ∇_vψ = Dψ(v) − ½γ(Wv)γ(ν)ψ（定義、v は接ベクトル） -/
noncomputable def snabla (A : E →L[ℝ] E) (γ : E →L[ℝ] S →L[ℝ] S) (ψ : E → S) (x v : E) : S :=
  fderiv ℝ ψ x v - (1 / 2 : ℝ) • γ (sh A x v) (γ (nu A x) (ψ x))

/-! ### 1. スピン接続の両立 -/

/-- 補題（軽）：D(γ(Y)ψ)(v) = γ(DY(v))ψ + γ(Y)Dψ(v) -/
theorem fderiv_gamma {Y : E → E} {ψ : E → S} (hY : DifferentiableAt ℝ Y x) (hψ : DifferentiableAt ℝ ψ x) (v : E) :
    fderiv ℝ (fun y => γ (Y y) (ψ y)) x v = γ (fderiv ℝ Y x v) (ψ x) + γ (Y x) (fderiv ℝ ψ x v) := by
  have h1 : HasFDerivAt (fun y => γ (Y y)) (γ.comp (fderiv ℝ Y x)) x := γ.hasFDerivAt.comp x hY.hasFDerivAt
  rw [(h1.clm_apply hψ.hasFDerivAt).fderiv]
  exact add_comm _ _

/-- 定理（中）：γ(ν) は平行：∇_v(γ(ν)ψ) = γ(ν)∇_vψ -/
theorem snabla_nu (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : DifferentiableAt ℝ ψ x) {v : E}
    (hv : ⟪nu A x, v⟫ = 0) : snabla A γ (fun y => γ (nu A y) (ψ y)) x v = γ (nu A x) (snabla A γ ψ x v) := by
  unfold snabla
  rw [fderiv_gamma (nu_diff h) hψ, ← sh_of_perp hv, map_sub, map_smul, cliff_swap hγ (nu_sh h v), cliff_sq hγ,
    norm_nu h, one_pow, one_smul]
  module

/-- 定理（中）：接ベクトル場 Y について ∇_v(γ(Y)ψ) = γ(P DY(v))ψ + γ(Y)∇_vψ（P DY(v) は Levi-Civita 接続）。
    Y は x の近くで接ベクトル場 -/
theorem snabla_clifford (hγ : IsCliff γ) (h : A x ≠ 0) {Y : E → E} {ψ : E → S} (hY : DifferentiableAt ℝ Y x)
    (hYt : ∀ᶠ y in 𝓝 x, ⟪nu A y, Y y⟫ = 0) (hψ : DifferentiableAt ℝ ψ x) {v : E} (hv : ⟪nu A x, v⟫ = 0) :
    snabla A γ (fun y => γ (Y y) (ψ y)) x v
      = γ (pr A x (fderiv ℝ Y x v)) (ψ x) + γ (Y x) (snabla A γ ψ x v) := by
  have hY0 : ⟪nu A x, Y x⟫ = 0 := hYt.self_of_nhds
  have n : ⟪nu A x, fderiv ℝ Y x v⟫ = -⟪sh A x v, Y x⟫ := by
    have e : (fun y => ⟪nu A y, Y y⟫) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hYt
    have k := fderiv_inner_apply ℝ (nu_diff h) hY v
    rw [e.fderiv_eq, fderiv_const] at k
    have k' : (0 : ℝ) = ⟪nu A x, fderiv ℝ Y x v⟫ + ⟪fderiv ℝ (nu A) x v, Y x⟫ := k
    rw [sh_of_perp hv]
    linarith
  have r : γ (sh A x v) (γ (Y x) (γ (nu A x) (ψ x))) = (2 * ⟪sh A x v, Y x⟫) • γ (nu A x) (ψ x)
      - γ (Y x) (γ (sh A x v) (γ (nu A x) (ψ x))) := eq_sub_of_add_eq (hγ.rel _ _ _)
  unfold snabla
  rw [fderiv_gamma hY hψ, cliff_swap hγ hY0, map_neg, r, pr_apply, n, map_sub, map_sub, map_smul, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  module

/-- 定理（中）：スピン接続は内積を保つ：D⟨ψ, χ⟩(v) = ⟨∇_vψ, χ⟩ + ⟨ψ, ∇_vχ⟩ -/
theorem snabla_metric (hγ : IsCliff γ) (h : A x ≠ 0) {ψ χ : E → S} (hψ : DifferentiableAt ℝ ψ x)
    (hχ : DifferentiableAt ℝ χ x) (v : E) :
    fderiv ℝ (fun y => ⟪ψ y, χ y⟫) x v = ⟪snabla A γ ψ x v, χ x⟫ + ⟪ψ x, snabla A γ χ x v⟫ := by
  have k : ⟪γ (sh A x v) (γ (nu A x) (ψ x)), χ x⟫ = -⟪ψ x, γ (sh A x v) (γ (nu A x) (χ x))⟫ := by
    rw [hγ.symm, hγ.symm, cliff_swap hγ (nu_sh h v), inner_neg_right]
  unfold snabla
  rw [fderiv_inner_apply ℝ hψ hχ, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, k]
  ring1

section operator

variable [FiniteDimensional ℝ E]

/-- 内部の Dirac 作用素 Dψ = Σ_i γ(t_i)∇_{t_i}ψ（定義） -/
noncomputable def dirac (A : E →L[ℝ] E) (γ : E →L[ℝ] S →L[ℝ] S) (ψ : E → S) (x : E) : S :=
  ∑ i, γ (tf A x i) (snabla A γ ψ x (tf A x i))

/-- Laplace–Beltrami 作用素 Δf = Σ_i t_i(t_i f)（定義、t_i = Pβ_i は点とともに動く） -/
noncomputable def lap (A : E →L[ℝ] E) (f : E → F) (x : E) : F :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (tf A y i)) x (tf A x i)

/-- 補題（軽）：t_i は接空間の枠 -/
theorem tf_isTFrame (h : A x ≠ 0) : IsTFrame (nu A x) (tf A x) := ⟨nu_tf h, tf_res h⟩

/-- 定理（中）：Dψ は接空間の枠（正規直交基底）の取り方によらない -/
theorem dirac_frame (h : A x ≠ 0) (ψ : E → S) {κ : Type*} [Fintype κ] {e : κ → E} (he : IsTFrame (nu A x) e) :
    dirac A γ ψ x = ∑ a, γ (e a) (snabla A γ ψ x (e a)) := by
  have k := frame_trace (tf_isTFrame h) he
    (fun v => (γ v).comp (fderiv ℝ ψ x - (1 / 2 : ℝ) • (γ.flip (γ (nu A x) (ψ x))).comp (sh A x)))
    (fun w => γ.flip (snabla A γ ψ x w)) (fun v w => rfl)
  exact k.symm

/-- 定理（中）：Dψ = Σγ(t_i)Dψ(t_i) − ½Hγ(ν)ψ -/
theorem dirac_eq (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) (ψ : E → S) :
    dirac A γ ψ x = ∑ i, γ (tf A x i) (fderiv ℝ ψ x (tf A x i)) - (mc A x / 2) • γ (nu A x) (ψ x) := by
  have e : ∀ i, γ (tf A x i) (snabla A γ ψ x (tf A x i)) = γ (tf A x i) (fderiv ℝ ψ x (tf A x i))
      - (1 / 2 : ℝ) • γ (tf A x i) (γ (sh A x (tf A x i)) (γ (nu A x) (ψ x))) := by
    intro i
    unfold snabla
    rw [map_sub, map_smul]
  have k : ∑ i, γ (tf A x i) (γ (sh A x (tf A x i)) (γ (nu A x) (ψ x))) = mc A x • γ (nu A x) (ψ x) :=
    cliff_trace hγ (tf_isTFrame h) (sh_symm hA h) (nu_sh h) _
  unfold dirac
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.smul_sum, k]
  module

/-- 定理（中）：γ(ν) は D と反可換：D(γ(ν)ψ) = −γ(ν)Dψ -/
theorem dirac_nu (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : DifferentiableAt ℝ ψ x) :
    dirac A γ (fun y => γ (nu A y) (ψ y)) x = -γ (nu A x) (dirac A γ ψ x) := by
  unfold dirac
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [snabla_nu hγ h hψ (nu_tf h i), cliff_swap hγ ((real_inner_comm (nu A x) (tf A x i)).trans (nu_tf h i))]

/-- 定理（中）：M 上で等しいスピノルの Dψ は M 上で等しい（Dψ は M 上の値だけで決まる） -/
theorem dirac_congr (hA : IsEll A c) (hx : x ∈ ell A) {ψ χ : E → S} (hψ : DifferentiableAt ℝ ψ x)
    (hχ : DifferentiableAt ℝ χ x) (he : ∀ y ∈ ell A, ψ y = χ y) : dirac A γ ψ x = dirac A γ χ x := by
  unfold dirac snabla
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_tangent_eq hA hx hψ hχ he (nu_tf (ell_ne hx) i), he x hx]

/-! ### 2. Dψ の微分 -/

/-- 補題（中）：Σ_iγ(t_i)L(t_i) = Σ_iγ(β_i)L(β_i) − γ(ν)L(ν)（β は外の正規直交基底） -/
theorem amb_trace (h : A x ≠ 0) (L : E →L[ℝ] S) :
    ∑ i, γ (tf A x i) (L (tf A x i))
      = ∑ i, γ (stdOrthonormalBasis ℝ E i) (L (stdOrthonormalBasis ℝ E i)) - γ (nu A x) (L (nu A x)) := by
  have e : ∀ i, γ (tf A x i) (L (tf A x i)) = γ (stdOrthonormalBasis ℝ E i) (L (stdOrthonormalBasis ℝ E i))
      - ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • γ (stdOrthonormalBasis ℝ E i) (L (nu A x))
      - ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • γ (nu A x) (L (stdOrthonormalBasis ℝ E i))
      + ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • γ (nu A x) (L (nu A x)) := by
    intro i
    unfold tf
    rw [pr_apply, real_inner_comm (stdOrthonormalBasis ℝ E i) (nu A x), map_sub, map_sub, map_smul, map_smul,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, map_sub, map_sub, map_smul, map_smul]
    module
  have b : ∀ T : E →L[ℝ] S, ∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • T (stdOrthonormalBasis ℝ E i) = T (nu A x) := by
    intro T
    have k : T (∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • stdOrthonormalBasis ℝ E i) = T (nu A x) := by
      rw [(stdOrthonormalBasis ℝ E).sum_repr' (nu A x)]
    rw [← k, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul T _ _).symm
  have b1 : ∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • γ (stdOrthonormalBasis ℝ E i) (L (nu A x)) = γ (nu A x) (L (nu A x)) :=
    b (γ.flip (L (nu A x)))
  have b2 : ∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • γ (nu A x) (L (stdOrthonormalBasis ℝ E i)) = γ (nu A x) (L (nu A x)) :=
    b ((γ (nu A x)).comp L)
  have b3 : ∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • γ (nu A x) (L (nu A x))
      = γ (nu A x) (L (nu A x)) := by
    have k := b ((innerSL ℝ (nu A x)).smulRight (γ (nu A x) (L (nu A x))))
    have k2 : ∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • ⟪nu A x, stdOrthonormalBasis ℝ E i⟫ • γ (nu A x) (L (nu A x))
        = ⟪nu A x, nu A x⟫ • γ (nu A x) (L (nu A x)) := k
    rw [nu_self h, one_smul] at k2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) k2
    rw [real_inner_comm (stdOrthonormalBasis ℝ E i) (nu A x)]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, b1, b2,
    b3]
  abel

/-- 補題（中）：曲線に沿う Σγ(β_i)Q(β_i) − γ(n)Q(n) − (μ/2)γ(n)P の微分 -/
theorem deriv_along {κ : Type*} [Fintype κ] (b : κ → E) {P : ℝ → S} {Q : ℝ → E →L[ℝ] S} {n : ℝ → E} {μ : ℝ → ℝ} {P' : S}
    {Q' : E →L[ℝ] S} {n' : E} {μ' : ℝ} (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0) (hn : HasDerivAt n n' 0)
    (hμ : HasDerivAt μ μ' 0) :
    HasDerivAt (fun t => ∑ i, γ (b i) (Q t (b i)) - γ (n t) (Q t (n t)) - (μ t / 2) • γ (n t) (P t))
      (∑ i, γ (b i) (Q' (b i)) - (γ n' (Q 0 (n 0)) + γ (n 0) (Q' (n 0) + Q 0 n'))
        - ((μ 0 / 2) • (γ n' (P 0) + γ (n 0) P') + (μ' / 2) • γ (n 0) (P 0))) 0 := by
  have g : HasDerivAt (fun t => γ (n t)) (γ n') 0 := γ.hasFDerivAt.comp_hasDerivAt 0 hn
  have s : ∀ i, HasDerivAt (fun t => γ (b i) (Q t (b i))) (γ (b i) (Q' (b i))) 0 := by
    intro i
    have q : HasDerivAt (fun t => Q t (b i)) (Q' (b i)) 0 := by
      refine (hQ.clm_apply (hasDerivAt_const 0 (b i))).congr_deriv ?_
      rw [map_zero, add_zero]
    exact (γ (b i)).hasFDerivAt.comp_hasDerivAt 0 q
  exact ((HasDerivAt.sum fun i _ => s i).sub (g.clm_apply (hQ.clm_apply hn))).sub
    ((hμ.div_const 2).smul (g.clm_apply hP))

/-- 補題（中）：x の近くで Dψ = Σγ(β_i)Dψ(β_i) − γ(ν)Dψ(ν) − ½Hγ(ν)ψ -/
theorem dirac_near (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) (ψ : E → S) :
    dirac A γ ψ =ᶠ[𝓝 x] fun y => ∑ i, γ (stdOrthonormalBasis ℝ E i) (fderiv ℝ ψ y (stdOrthonormalBasis ℝ E i))
      - γ (nu A y) (fderiv ℝ ψ y (nu A y)) - (mc A y / 2) • γ (nu A y) (ψ y) :=
  (eventually_ne h).mono fun y hy => by rw [dirac_eq hA hγ hy, amb_trace hy]

/-- 補題（中）：ψ が C² 級なら Dψ は微分可能 -/
theorem dirac_diff (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (dirac A γ ψ) x := by
  rw [(dirac_near hA hγ h ψ).differentiableAt_iff]
  have hB := fderiv_diff hψ
  have hP := hψ.differentiableAt one_le_two
  have g : DifferentiableAt ℝ (fun y => γ (nu A y)) x := (γ.hasFDerivAt.comp x (nu_diff h).hasFDerivAt).differentiableAt
  have s : ∀ i, DifferentiableAt ℝ (fun y => γ (stdOrthonormalBasis ℝ E i) (fderiv ℝ ψ y (stdOrthonormalBasis ℝ E i))) x :=
    fun i => (γ (stdOrthonormalBasis ℝ E i)).differentiableAt.comp x (hB.clm_apply (differentiableAt_const _))
  have m : DifferentiableAt ℝ (fun y => mc A y / 2) x := by
    simpa only [div_eq_mul_inv] using (mc_diff h).mul_const (2 : ℝ)⁻¹
  exact ((DifferentiableAt.sum fun i _ => s i).sub (g.clm_apply (hB.clm_apply (nu_diff h)))).sub
    (m.smul (g.clm_apply hP))

/-- 定理（重）：接ベクトル v の方向の Dψ の微分 -/
theorem fderiv_dirac (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x) {v : E}
    (hv : ⟪nu A x, v⟫ = 0) :
    fderiv ℝ (dirac A γ ψ) x v = ∑ i, γ (tf A x i) (fderiv ℝ (fderiv ℝ ψ) x v (tf A x i))
      - γ (sh A x v) (fderiv ℝ ψ x (nu A x)) - γ (nu A x) (fderiv ℝ ψ x (sh A x v))
      - (fderiv ℝ (mc A) x v / 2) • γ (nu A x) (ψ x) - (mc A x / 2) • γ (sh A x v) (ψ x)
      - (mc A x / 2) • γ (nu A x) (fderiv ℝ ψ x v) := by
  have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have l0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have d1 := along (hψ.differentiableAt one_le_two).hasFDerivAt l l0
  have d2 := along (fderiv_diff hψ).hasFDerivAt l l0
  have d3 := along (nu_diff h).hasFDerivAt l l0
  have d4 := along (mc_diff h).hasFDerivAt l l0
  have k := deriv_along (γ := γ) (fun i => stdOrthonormalBasis ℝ E i) d1 d2 d3 d4
  have r := along ((dirac_near hA hγ h ψ).hasFDerivAt_iff.1 (dirac_diff hA hγ h hψ).hasFDerivAt) l l0
  rw [r.unique k, amb_trace h, sh_of_perp hv]
  simp only [l0, map_add, smul_add]
  abel

/-- 定理（重）：D(Dψ) の式（代数のモジュールの形） -/
theorem dirac_dirac (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x) :
    dirac A γ (dirac A γ ψ) x = ∑ j, γ (tf A x j) (∑ i, γ (tf A x i) (fderiv ℝ (fderiv ℝ ψ) x (tf A x j) (tf A x i))
          - γ (sh A x (tf A x j)) (fderiv ℝ ψ x (nu A x)) - γ (nu A x) (fderiv ℝ ψ x (sh A x (tf A x j)))
          - (fderiv ℝ (mc A) x (tf A x j) / 2) • γ (nu A x) (ψ x) - (mc A x / 2) • γ (sh A x (tf A x j)) (ψ x)
          - (mc A x / 2) • γ (nu A x) (fderiv ℝ ψ x (tf A x j)))
        - (mc A x / 2) • γ (nu A x) (∑ i, γ (tf A x i) (fderiv ℝ ψ x (tf A x i)) - (mc A x / 2) • γ (nu A x) (ψ x)) := by
  rw [dirac_eq hA hγ h (dirac A γ ψ), dirac_eq hA hγ h ψ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_dirac hA hγ h hψ (nu_tf h j)]

/-! ### 3. Laplace–Beltrami 作用素 -/

/-- 補題（軽）：Σ_i⟨ν, β_i⟩Wβ_i = 0、Σ_i⟨Wt_i, β_i⟩ = H の形で使う：枠の微分の和 -/
theorem frame_deriv_sum (h : A x ≠ 0) (T : E →L[ℝ] F) :
    ∑ i, T (fderiv ℝ (fun y => tf A y i) x (tf A x i)) = -(mc A x • T (nu A x)) := by
  have e : ∀ i, T (fderiv ℝ (fun y => tf A y i) x (tf A x i))
      = -(⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • T (sh A x (stdOrthonormalBasis ℝ E i)))
        - ⟪sh A x (tf A x i), tf A x i⟫ • T (nu A x) := by
    intro i
    have k := fderiv_pr h (differentiableAt_const (stdOrthonormalBasis ℝ E i)) (tf A x i)
    have k0 : fderiv ℝ (fun _ : E => stdOrthonormalBasis ℝ E i) x (tf A x i) = 0 := by
      rw [fderiv_const]
      rfl
    have n1 : fderiv ℝ (nu A) x (tf A x i) = sh A x (stdOrthonormalBasis ℝ E i) := rfl
    have n2 : ⟪sh A x (tf A x i), tf A x i⟫ = ⟪sh A x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫ := by
      unfold tf
      rw [sh_pr h, ← pr_symm, pr_of_perp (nu_sh h _)]
    have k1 : fderiv ℝ (fun y => tf A y i) x (tf A x i) = _ := k
    rw [k1, k0, n1, n2, inner_zero_right, zero_add, zero_sub, map_neg, map_add, map_smul, map_smul,
      real_inner_comm (stdOrthonormalBasis ℝ E i) (nu A x)]
    abel
  have z : ∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • T (sh A x (stdOrthonormalBasis ℝ E i)) = 0 := by
    have k : (T.comp (sh A x)) (∑ i, ⟪stdOrthonormalBasis ℝ E i, nu A x⟫ • stdOrthonormalBasis ℝ E i) = 0 := by
      rw [(stdOrthonormalBasis ℝ E).sum_repr' (nu A x), ContinuousLinearMap.comp_apply, sh_nu h, map_zero]
    rw [map_sum] at k
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) k
    rw [map_smul]
    rfl
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_neg_distrib, z, ← Finset.sum_smul, neg_zero,
    zero_sub]
  rfl

/-- 補題（軽）：t_i は点について微分可能 -/
theorem tf_diff (h : A x ≠ 0) (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ (fun y => tf A y i) x :=
  pr_diff h (differentiableAt_const _)

/-- 定理（中）：Δf = Σ_i D²f(t_i, t_i) − H Df(ν)。f は x で C² 級 -/
theorem lap_eq (h : A x ≠ 0) {f : E → F} (hf : ContDiffAt ℝ 2 f x) :
    lap A f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (tf A x i) (tf A x i) - mc A x • fderiv ℝ f x (nu A x) := by
  have e : ∀ i, fderiv ℝ (fun y => fderiv ℝ f y (tf A y i)) x (tf A x i)
      = fderiv ℝ (fderiv ℝ f) x (tf A x i) (tf A x i) + fderiv ℝ f x (fderiv ℝ (fun y => tf A y i) x (tf A x i)) := by
    intro i
    rw [fderiv_clm_apply (fderiv_diff hf) (tf_diff h i)]
    exact add_comm _ _
  unfold lap
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, frame_deriv_sum h, ← sub_eq_add_neg]

/-- 定理（中）：Δ|ψ|² = 2Σ|Dψ(t_i)|² + 2⟨ψ, Δψ⟩ -/
theorem lap_norm_sq (h : A x ≠ 0) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x) :
    lap A (fun y => ‖ψ y‖ ^ 2) x = 2 * (∑ i, ‖fderiv ℝ ψ x (tf A x i)‖ ^ 2 + ⟪ψ x, lap A ψ x⟫) := by
  have e0 : (fun y => ‖ψ y‖ ^ 2) = fun y => ⟪ψ y, ψ y⟫ := funext fun y => (real_inner_self_eq_norm_sq (ψ y)).symm
  have e1 : ∀ i, (fun y => fderiv ℝ (fun y => ⟪ψ y, ψ y⟫) y (tf A y i))
      =ᶠ[𝓝 x] fun y => 2 * ⟪ψ y, fderiv ℝ ψ y (tf A y i)⟫ := fun i =>
    (eventually_diff hψ).mono fun y hy => by
      show fderiv ℝ (fun y => ⟪ψ y, ψ y⟫) y (tf A y i) = 2 * ⟪ψ y, fderiv ℝ ψ y (tf A y i)⟫
      rw [fderiv_inner_apply ℝ hy hy, real_inner_comm (ψ y) (fderiv ℝ ψ y (tf A y i))]
      ring1
  have hP := hψ.differentiableAt one_le_two
  have e2 : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun y => ⟪ψ y, ψ y⟫) y (tf A y i)) x (tf A x i)
      = 2 * (‖fderiv ℝ ψ x (tf A x i)‖ ^ 2 + ⟪ψ x, fderiv ℝ (fun y => fderiv ℝ ψ y (tf A y i)) x (tf A x i)⟫) := by
    intro i
    have hq : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y (tf A y i)) x := (fderiv_diff hψ).clm_apply (tf_diff h i)
    rw [(e1 i).fderiv_eq, fderiv_const_mul (hP.inner ℝ hq), ContinuousLinearMap.smul_apply, fderiv_inner_apply ℝ hP hq,
      real_inner_self_eq_norm_sq, smul_eq_mul, add_comm (‖fderiv ℝ ψ x (tf A x i)‖ ^ 2)]
  rw [e0]
  unfold lap
  rw [Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum, Finset.sum_add_distrib, inner_sum]

/-- 点ごとの Lichnerowicz の等式（定理・重）：½Δ|ψ|² = Σ|∇_{t_i}ψ|² + ¼(H² − tr W²)|ψ|² + ⟨ψ, D(Dψ)⟩。
    仮定：A は対称で正定値、γ は Clifford の表現、Ax ≠ 0、ψ は x で C² 級。Dψ = 0 は仮定しない -/
theorem lichnerowicz_pointwise (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x) :
    1 / 2 * lap A (fun y => ‖ψ y‖ ^ 2) x = ∑ i, ‖snabla A γ ψ x (tf A x i)‖ ^ 2
      + (mc A x ^ 2 - ∑ i, ‖sh A x (tf A x i)‖ ^ 2) / 4 * ‖ψ x‖ ^ 2 + ⟪ψ x, dirac A γ (dirac A γ ψ) x⟫ := by
  have k := bochner_algebra hγ (tf_isTFrame h) (norm_nu h) (sh_symm hA h) (nu_sh h) (fderiv ℝ ψ x)
    (fderiv ℝ (fderiv ℝ ψ) x) (fderiv_symm hψ) (fun j => fderiv ℝ (mc A) x (tf A x j) / 2) (mc A x) rfl (ψ x)
  rw [lap_norm_sq h hψ, lap_eq h hψ, dirac_dirac hA hγ h hψ, inner_sub_right, real_inner_smul_right]
  refine Eq.trans ?_ k
  ring1

/-! ### 4. 最大値の原理 -/

/-- 定理（重）：f が M 上で x で最大なら Δf(x) ≤ 0。f は x で C² 級 -/
theorem lap_nonpos_of_max (hA : IsEll A c) (hx : x ∈ ell A) {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hm : ∀ y ∈ ell A, f y ≤ f x) : lap A f x ≤ 0 := by
  have h := ell_ne hx
  have hx1 : ⟪A x, x⟫ = 1 := hx
  have n1 : ⟪nu A x, x⟫ = ‖A x‖⁻¹ := by rw [nu_inner, hx1, mul_one]
  have n2 : fderiv ℝ f x x = ‖A x‖⁻¹ * fderiv ℝ f x (nu A x) := by
    have k := (max_second hA hx hf hm (nu_pr h x)).1
    rw [pr_apply, map_sub, map_smul, n1, smul_eq_mul] at k
    linarith
  have s : ∑ i, (fderiv ℝ (fderiv ℝ f) x (tf A x i) (tf A x i) - ⟪A (tf A x i), tf A x i⟫ * fderiv ℝ f x x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => (max_second hA hx hf hm (nu_tf h i)).2
  have q : ∀ i, ⟪A (tf A x i), tf A x i⟫ * fderiv ℝ f x x = ⟪sh A x (tf A x i), tf A x i⟫ * fderiv ℝ f x (nu A x) := by
    intro i
    rw [n2, sh_quad h (nu_tf h i)]
    ring1
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => q i, ← Finset.sum_mul] at s
  rw [lap_eq h hf, smul_eq_mul]
  exact s

/-- 定理（中）：M 上で Dψ = 0 なら M 上で D(Dψ) = 0（D は接方向の微分だけを含む） -/
theorem dirac_dirac_zero (hA : IsEll A c) (hγ : IsCliff γ) (hx : x ∈ ell A) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x)
    (hD : ∀ y ∈ ell A, dirac A γ ψ y = 0) : dirac A γ (dirac A γ ψ) x = 0 := by
  have h := ell_ne hx
  rw [dirac_congr (χ := fun _ => (0 : S)) hA hx (dirac_diff hA hγ h hψ) (differentiableAt_const _) hD, dirac_eq hA hγ h,
    map_zero, smul_zero, sub_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [fderiv_const]
  show γ (tf A x i) (0 : S) = 0
  exact map_zero _

/-- 核の消去（定理・重）：M の各点で H² − tr W² > 0 なら、M 上で Dψ = 0 をみたす C² 級のスピノルは M 上で 0。
    |ψ|² の最大点での点ごとの等式だけを使う（積分しない） -/
theorem kernel_zero (hA : IsEll A c) (hγ : IsCliff γ)
    (hR : ∀ y ∈ ell A, 0 < mc A y ^ 2 - ∑ i, ‖sh A y (tf A y i)‖ ^ 2) {ψ : E → S} (hψ : ∀ y ∈ ell A, ContDiffAt ℝ 2 ψ y)
    (hD : ∀ y ∈ ell A, dirac A γ ψ y = 0) : ∀ y ∈ ell A, ψ y = 0 := by
  intro y hy
  have hcont : ContinuousOn (fun y => ‖ψ y‖ ^ 2) (ell A) := fun z hz =>
    ((hψ z hz).continuousAt.norm.pow 2).continuousWithinAt
  obtain ⟨p, hp, hm⟩ := (isCompact_ell hA).exists_isMaxOn ⟨y, hy⟩ hcont
  have hm' : ∀ z ∈ ell A, ‖ψ z‖ ^ 2 ≤ ‖ψ p‖ ^ 2 := fun z hz => hm hz
  have h := ell_ne hp
  have hf : ContDiffAt ℝ 2 (fun y => ‖ψ y‖ ^ 2) p := (hψ p hp).norm_sq ℝ
  have l := lap_nonpos_of_max hA hp hf hm'
  have b := lichnerowicz_pointwise hA hγ h (hψ p hp)
  rw [dirac_dirac_zero hA hγ hp (hψ p hp) hD, inner_zero_right, add_zero] at b
  have s : 0 ≤ ∑ i, ‖snabla A γ ψ p (tf A p i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have r := hR p hp
  have z : ‖ψ p‖ ^ 2 ≤ 0 := by
    by_contra hc
    have k := mul_pos (div_pos r (by norm_num : (0 : ℝ) < 4)) (not_le.1 hc)
    linarith
  have w : ‖ψ y‖ ^ 2 = 0 := le_antisymm ((hm' y hy).trans z) (sq_nonneg _)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 w)

end operator

end CFT.EllipsoidDirac
