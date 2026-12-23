/-
  鍵 K2（VII.8-C、2/6）：楕円体 M = {x : ⟨Ax, x⟩ = 1} の単位法線・形作用素・平均曲率と、最大点での 2 階の条件。

  E は有限次元の実の内積空間、A は対称で正定値（⟨Av, v⟩ ≥ c|v|²、c > 0。`IsEll`）。対角の A = diag(a_i) が Σa_ix_i² = 1。
    単位法線 ν(x) = Ax/|Ax|（F(x) = ⟨Ax, x⟩ の勾配 2Ax の正規化、`fderiv_quad`）
    接空間への射影 P_x v = v − ⟨ν, v⟩ν、 形作用素 W_x v = Dν(x)(P_x v)（実際の微分 `fderiv`）
    接空間の枠 t_i = P_x β_i（β は外の空間の正規直交基底）、 平均曲率 H = Σ_i⟨Wt_i, t_i⟩ = tr W
  示すこと：
  1. Dν(x)v = |Ax|⁻¹P_x(Av)（`fderiv_nu`）、W は対称で値は接ベクトル、接方向で ⟨Wv, v⟩ = ⟨Av, v⟩/|Ax| > 0（凸）。
  2. 接ベクトル v ごとに M の中の C² 級の曲線 c（c(0) = x、c'(0) = v、c''(0) = −⟨Av, v⟩x）がある（`exists_curve`）。
  3. M 上で等しい関数は、接方向の微分も等しい（`fderiv_tangent_eq`）。
  4. f が M 上で x で最大なら、接ベクトル v について Df(v) = 0、D²f(v, v) − ⟨Av, v⟩Df(x) ≤ 0（`max_second`）。
  5. M はコンパクト（`isCompact_ell`）。
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.EllipsoidDirac -- 形作用素・曲線・最大点

open Finset Filter Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- 楕円体の係数の作用素：対称で正定値（定義） -/
structure IsEll (A : E →L[ℝ] E) (c : ℝ) : Prop where
  pos : 0 < c
  symm : ∀ v w : E, ⟪A v, w⟫ = ⟪v, A w⟫
  coer : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫

/-- 楕円体 M = {x : ⟨Ax, x⟩ = 1}（定義） -/
def ell (A : E →L[ℝ] E) : Set E := {x | ⟪A x, x⟫ = 1}

/-- 単位法線 ν(x) = Ax/|Ax|（定義） -/
noncomputable def nu (A : E →L[ℝ] E) (x : E) : E := ‖A x‖⁻¹ • A x

/-- 接空間への射影 P_x v = v − ⟨ν, v⟩ν（定義） -/
noncomputable def pr (A : E →L[ℝ] E) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ (nu A x)).smulRight (nu A x)

/-- 形作用素（Weingarten の写像）W_x v = Dν(x)(P_x v)（定義、実際の微分） -/
noncomputable def sh (A : E →L[ℝ] E) (x : E) : E →L[ℝ] E := (fderiv ℝ (nu A) x).comp (pr A x)

theorem pr_apply (A : E →L[ℝ] E) (x v : E) : pr A x v = v - ⟪nu A x, v⟫ • nu A x := rfl

theorem sh_apply (A : E →L[ℝ] E) (x v : E) : sh A x v = fderiv ℝ (nu A) x (pr A x v) := rfl

variable {A : E →L[ℝ] E} {x : E} {c : ℝ}

theorem two_le : (1 : WithTop ℕ∞) + 1 ≤ 2 := by
  first
    | exact one_add_one_eq_two.le
    | norm_num

/-! ### 1. 単位法線と形作用素 -/

/-- 計算（軽）：F(x) = ⟨Ax, x⟩ の微分は 2⟨Ax, v⟩（勾配は 2Ax） -/
theorem fderiv_quad (hA : IsEll A c) (x v : E) : fderiv ℝ (fun y => ⟪A y, y⟫) x v = 2 * ⟪A x, v⟫ := by
  rw [fderiv_inner_apply ℝ A.differentiableAt differentiableAt_id', fderiv_id', A.fderiv]
  show ⟪A x, v⟫ + ⟪A v, x⟫ = _
  rw [hA.symm v x, real_inner_comm (A x) v]
  ring1

theorem ell_ne (hx : x ∈ ell A) : A x ≠ 0 := by
  intro h
  have k : ⟪A x, x⟫ = 1 := hx
  rw [h, inner_zero_left] at k
  exact zero_ne_one k

theorem norm_nu (h : A x ≠ 0) : ‖nu A x‖ = 1 := by
  unfold nu
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem nu_self (h : A x ≠ 0) : ⟪nu A x, nu A x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_nu h, one_pow]

theorem nu_inner (x v : E) : ⟪nu A x, v⟫ = ‖A x‖⁻¹ * ⟪A x, v⟫ := real_inner_smul_left _ _ _

theorem nu_contDiffAt (h : A x ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n (nu A) x :=
  ((A.contDiff.contDiffAt.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul A.contDiff.contDiffAt

theorem nu_diff (h : A x ≠ 0) : DifferentiableAt ℝ (nu A) x := (nu_contDiffAt h (n := 1)).differentiableAt le_rfl

theorem eventually_ne (h : A x ≠ 0) : ∀ᶠ y in 𝓝 x, A y ≠ 0 := A.continuous.continuousAt.eventually_ne h

/-- 補題（軽）：⟨ν, Dν(v)⟩ = 0（|ν| = 1 を微分する） -/
theorem nu_dnu (h : A x ≠ 0) (v : E) : ⟪nu A x, fderiv ℝ (nu A) x v⟫ = 0 := by
  have e : (fun y => ⟪nu A y, nu A y⟫) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := (eventually_ne h).mono fun y hy => nu_self hy
  have k := fderiv_inner_apply ℝ (nu_diff h) (nu_diff h) v
  rw [e.fderiv_eq, fderiv_const, real_inner_comm (nu A x) (fderiv ℝ (nu A) x v)] at k
  have k' : (0 : ℝ) = ⟪nu A x, fderiv ℝ (nu A) x v⟫ + ⟪nu A x, fderiv ℝ (nu A) x v⟫ := k
  linarith

/-- 計算（中）：Dν(x)v = |Ax|⁻¹ P_x(Av) -/
theorem fderiv_nu (h : A x ≠ 0) (v : E) : fderiv ℝ (nu A) x v = ‖A x‖⁻¹ • pr A x (A v) := by
  have h0 : ‖A x‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hN : DifferentiableAt ℝ (fun y => ‖A y‖) x := A.differentiableAt.norm ℝ h
  have e : (fun y => ‖A y‖ • nu A y) = fun y => A y := by
    funext y
    unfold nu
    by_cases hy : A y = 0
    · rw [hy, smul_zero, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  have h1 := hN.hasFDerivAt.smul (nu_diff h).hasFDerivAt
  rw [e] at h1
  have h2 : A v = ‖A x‖ • fderiv ℝ (nu A) x v + (fderiv ℝ (fun y => ‖A y‖) x v) • nu A x := by
    have k := (A.hasFDerivAt (x := x)).unique h1
    exact congrArg (fun T : E →L[ℝ] E => T v) k
  have h3 : ⟪nu A x, A v⟫ = fderiv ℝ (fun y => ‖A y‖) x v := by
    rw [h2, inner_add_right, real_inner_smul_right, real_inner_smul_right, nu_dnu h, nu_self h]
    ring1
  rw [pr_apply, h3, h2, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h0, one_smul]

theorem nu_pr (h : A x ≠ 0) (v : E) : ⟪nu A x, pr A x v⟫ = 0 := by
  rw [pr_apply, inner_sub_right, real_inner_smul_right, nu_self h, mul_one, sub_self]

theorem pr_of_perp {v : E} (hv : ⟪nu A x, v⟫ = 0) : pr A x v = v := by
  rw [pr_apply, hv, zero_smul, sub_zero]

theorem pr_nu (h : A x ≠ 0) : pr A x (nu A x) = 0 := by
  rw [pr_apply, nu_self h, one_smul, sub_self]

theorem pr_symm (x v w : E) : ⟪pr A x v, w⟫ = ⟪v, pr A x w⟫ := by
  rw [pr_apply, pr_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (nu A x) v]
  ring1

/-- 計算（軽）：W v = |Ax|⁻¹ P A P v -/
theorem sh_eq (h : A x ≠ 0) (v : E) : sh A x v = ‖A x‖⁻¹ • pr A x (A (pr A x v)) := by
  rw [sh_apply, fderiv_nu h]

/-- 補題（軽）：形作用素の値は接ベクトル -/
theorem nu_sh (h : A x ≠ 0) (v : E) : ⟪nu A x, sh A x v⟫ = 0 := by
  rw [sh_apply]
  exact nu_dnu h _

/-- 定理（中）：形作用素は対称 -/
theorem sh_symm (hA : IsEll A c) (h : A x ≠ 0) (v w : E) : ⟪sh A x v, w⟫ = ⟪v, sh A x w⟫ := by
  rw [sh_eq h, sh_eq h, real_inner_smul_left, real_inner_smul_right, pr_symm, hA.symm, ← pr_symm]

theorem sh_pr (h : A x ≠ 0) (v : E) : sh A x (pr A x v) = sh A x v := by
  rw [sh_apply, sh_apply, pr_of_perp (nu_pr h v)]

theorem sh_nu (h : A x ≠ 0) : sh A x (nu A x) = 0 := by
  rw [sh_apply, pr_nu h, map_zero]

/-- 補題（軽）：接ベクトル v では W v = Dν(v) -/
theorem sh_of_perp {v : E} (hv : ⟪nu A x, v⟫ = 0) : sh A x v = fderiv ℝ (nu A) x v := by
  rw [sh_apply, pr_of_perp hv]

/-- 計算（中）：接ベクトル v で第二基本形式 ⟨Wv, v⟩ = |Ax|⁻¹⟨Av, v⟩ -/
theorem sh_quad (h : A x ≠ 0) {v : E} (hv : ⟪nu A x, v⟫ = 0) : ⟪sh A x v, v⟫ = ‖A x‖⁻¹ * ⟪A v, v⟫ := by
  rw [sh_eq h, real_inner_smul_left, pr_symm, pr_of_perp hv]

/-- 定理（中）：楕円体は凸：接ベクトル v ≠ 0 で ⟨Wv, v⟩ > 0 -/
theorem sh_pos (hA : IsEll A c) (h : A x ≠ 0) {v : E} (hv : ⟪nu A x, v⟫ = 0) (h0 : v ≠ 0) : 0 < ⟪sh A x v, v⟫ := by
  rw [sh_quad h hv]
  have k : 0 < c * ‖v‖ ^ 2 := mul_pos hA.pos (pow_pos (norm_pos_iff.2 h0) 2)
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 h)) (lt_of_lt_of_le k (hA.coer v))

/-- 計算（中）：射影の微分。∂_u(P_y g(y)) = Dg(u) − ⟨ν, g⟩Dν(u) − (⟨ν, Dg(u)⟩ + ⟨Dν(u), g⟩)ν -/
theorem fderiv_pr (h : A x ≠ 0) {g : E → E} (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (fun y => pr A y (g y)) x u = fderiv ℝ g x u - (⟪nu A x, g x⟫ • fderiv ℝ (nu A) x u
      + (⟪nu A x, fderiv ℝ g x u⟫ + ⟪fderiv ℝ (nu A) x u, g x⟫) • nu A x) := by
  have hn := nu_diff h
  have hi : DifferentiableAt ℝ (fun y => ⟪nu A y, g y⟫) x := hn.inner ℝ hg
  have k : HasFDerivAt (fun y => pr A y (g y)) (fderiv ℝ g x - (⟪nu A x, g x⟫ • fderiv ℝ (nu A) x
      + (fderiv ℝ (fun y => ⟪nu A y, g y⟫) x).smulRight (nu A x))) x :=
    hg.hasFDerivAt.sub (hi.hasFDerivAt.smul hn.hasFDerivAt)
  rw [k.fderiv, ← fderiv_inner_apply ℝ hn hg u]
  rfl

theorem pr_diff (h : A x ≠ 0) {g : E → E} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => pr A y (g y)) x :=
  hg.sub (((nu_diff h).inner ℝ hg).smul (nu_diff h))

theorem pr_contDiffAt (h : A x ≠ 0) {n : WithTop ℕ∞} {g : E → E} (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => pr A y (g y)) x :=
  hg.sub (((nu_contDiffAt h).inner ℝ hg).smul (nu_contDiffAt h))

/-! ### 2. 接空間の枠と平均曲率 -/

section frame

variable [FiniteDimensional ℝ E]

/-- 接空間の枠 t_i = P_x β_i。β は外の空間の正規直交基底（定義） -/
noncomputable def tf (A : E →L[ℝ] E) (x : E) (i : Fin (Module.finrank ℝ E)) : E := pr A x (stdOrthonormalBasis ℝ E i)

/-- 平均曲率 H = tr W（定義） -/
noncomputable def mc (A : E →L[ℝ] E) (x : E) : ℝ := ∑ i, ⟪sh A x (tf A x i), tf A x i⟫

theorem nu_tf (h : A x ≠ 0) (i : Fin (Module.finrank ℝ E)) : ⟪nu A x, tf A x i⟫ = 0 := nu_pr h _

/-- 補題（中）：Σ_i⟨t_i, v⟩t_i = v − ⟨ν, v⟩ν -/
theorem tf_res (h : A x ≠ 0) (v : E) : ∑ i, ⟪tf A x i, v⟫ • tf A x i = v - ⟪nu A x, v⟫ • nu A x := by
  have k : pr A x (∑ i, ⟪stdOrthonormalBasis ℝ E i, pr A x v⟫ • stdOrthonormalBasis ℝ E i) = pr A x (pr A x v) := by
    rw [(stdOrthonormalBasis ℝ E).sum_repr' (pr A x v)]
  rw [pr_of_perp (nu_pr h v), map_sum] at k
  rw [← pr_apply, ← k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← pr_symm]
  rfl

/-- 補題（軽）：平均曲率は点について微分可能 -/
theorem mc_diff (h : A x ≠ 0) : DifferentiableAt ℝ (mc A) x := by
  have ht : ∀ i, DifferentiableAt ℝ (fun y => tf A y i) x := fun i => pr_diff h (differentiableAt_const _)
  have hN : DifferentiableAt ℝ (fderiv ℝ (nu A)) x :=
    ((nu_contDiffAt h (n := 2)).fderiv_right (m := 1) two_le).differentiableAt le_rfl
  have hs : ∀ i, DifferentiableAt ℝ (fun y => ⟪sh A y (tf A y i), tf A y i⟫) x := fun i =>
    (hN.clm_apply (pr_diff h (ht i))).inner ℝ (ht i)
  show DifferentiableAt ℝ (fun y => ∑ i, ⟪sh A y (tf A y i), tf A y i⟫) x
  exact DifferentiableAt.sum fun i _ => hs i

/-- 補題（軽）：M はコンパクト -/
theorem isCompact_ell (hA : IsEll A c) : IsCompact (ell A) := by
  have hc : IsClosed {x : E | ⟪A x, x⟫ = 1} := isClosed_eq (A.continuous.inner continuous_id) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := c⁻¹ + 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have h1 : c * ‖x‖ ^ 2 ≤ 1 := le_of_le_of_eq (hA.coer x) hx
  have h2 : ‖x‖ ^ 2 = c⁻¹ * (c * ‖x‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hA.pos.ne', one_mul]
  have h3 : c⁻¹ * (c * ‖x‖ ^ 2) ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hA.pos).le
  nlinarith [sq_nonneg (‖x‖ - 1 / 2)]

end frame

/-! ### 3. M の中の曲線と最大点の 2 階の条件 -/

/-- 補題（軽）：曲線に沿う微分 -/
theorem along {f : E → F} {f' : E →L[ℝ] F} {q : ℝ → E} {q' : E} (hf : HasFDerivAt f f' x) (hq : HasDerivAt q q' 0)
    (h0 : q 0 = x) : HasDerivAt (fun t => f (q t)) (f' q') 0 := by
  subst h0
  exact hf.comp_hasDerivAt 0 hq

/-- 定理（中）：x ∈ M と接ベクトル v について、M の中の曲線 q で q(0) = x、q'(0) = v、q''(0) = −⟨Av, v⟩x となるものがある。
    k² = ⟨Av, v⟩ として q(t) = cos(kt)x + (sin(kt)/k)v -/
theorem exists_curve (hA : IsEll A c) (hx : x ∈ ell A) {v : E} (hv : ⟪A x, v⟫ = 0) :
    ∃ q q' : ℝ → E, (∀ t, HasDerivAt q (q' t) t) ∧ HasDerivAt q' (-(⟪A v, v⟫ • x)) 0 ∧ q 0 = x ∧ q' 0 = v
      ∧ ∀ t, q t ∈ ell A := by
  have hx1 : ⟪A x, x⟫ = 1 := hx
  by_cases h0 : v = 0
  · refine ⟨fun _ => x, fun _ => 0, fun t => hasDerivAt_const t x, ?_, rfl, h0.symm, fun _ => hx⟩
    rw [h0, inner_zero_right, zero_smul, neg_zero]
    exact hasDerivAt_const 0 _
  have hp : 0 < ⟪A v, v⟫ := lt_of_lt_of_le (mul_pos hA.pos (pow_pos (norm_pos_iff.2 h0) 2)) (hA.coer v)
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = ⟪A v, v⟫ :=
    ⟨√⟪A v, v⟫, Real.sqrt_pos.2 hp, Real.sq_sqrt hp.le⟩
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => k * t) k t := fun t => by
    simpa using (hasDerivAt_id t).const_mul k
  refine ⟨fun t => Real.cos (k * t) • x + (Real.sin (k * t) / k) • v,
    fun t => (-Real.sin (k * t) * k) • x + Real.cos (k * t) • v, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine (((hl t).cos.smul_const x).add (((hl t).sin.div_const k).smul_const v)).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hk.ne']
  · refine ((((hl 0).sin.neg.mul_const k).smul_const x).add ((hl 0).cos.smul_const v)).congr_deriv ?_
    rw [mul_zero, Real.cos_zero, Real.sin_zero, ← hk2]
    module
  · show Real.cos (k * 0) • x + (Real.sin (k * 0) / k) • v = x
    rw [mul_zero, Real.cos_zero, Real.sin_zero, zero_div, zero_smul, one_smul, add_zero]
  · show (-Real.sin (k * 0) * k) • x + Real.cos (k * 0) • v = v
    rw [mul_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, zero_smul, one_smul, zero_add]
  · intro t
    show ⟪A (Real.cos (k * t) • x + (Real.sin (k * t) / k) • v), Real.cos (k * t) • x + (Real.sin (k * t) / k) • v⟫ = 1
    have hr : Real.sin (k * t) / k * k = Real.sin (k * t) := div_mul_cancel₀ _ hk.ne'
    have hv' : ⟪A v, x⟫ = 0 := by rw [hA.symm, real_inner_comm (A x) v, hv]
    have hs := Real.sin_sq_add_cos_sq (k * t)
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hx1, hv, hv', ← hk2]
    generalize Real.sin (k * t) / k = r at hr ⊢
    linear_combination hs + (r * k + Real.sin (k * t)) * hr

theorem perp_of_nu (h : A x ≠ 0) {v : E} (hv : ⟪nu A x, v⟫ = 0) : ⟪A x, v⟫ = 0 := by
  rw [nu_inner] at hv
  exact (mul_eq_zero.1 hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h))

/-- 定理（中）：M の上で等しい二つの関数は、接方向の微分も等しい -/
theorem fderiv_tangent_eq (hA : IsEll A c) (hx : x ∈ ell A) {f g : E → F} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (he : ∀ y ∈ ell A, f y = g y) {v : E} (hv : ⟪nu A x, v⟫ = 0) :
    fderiv ℝ f x v = fderiv ℝ g x v := by
  obtain ⟨q, q', h1, -, h3, h4, h5⟩ := exists_curve hA hx (perp_of_nu (ell_ne hx) hv)
  have a := along hf.hasFDerivAt (h1 0) h3
  have b := along hg.hasFDerivAt (h1 0) h3
  have e : (fun t => f (q t)) = fun t => g (q t) := funext fun t => he _ (h5 t)
  rw [e] at a
  rw [← h4]
  exact a.unique b

/-- 補題（中）：1 変数の最大点の条件 h'(0) = 0、h''(0) ≤ 0 -/
theorem second_order {h h' : ℝ → ℝ} {L : ℝ} (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (h' t) t) (h2 : HasDerivAt h' L 0)
    (hm : ∀ t, h t ≤ h 0) : h' 0 = 0 ∧ L ≤ 0 := by
  have h1 : HasDerivAt h (h' 0) 0 := hd.self_of_nhds
  have hloc : IsLocalMax h 0 := Filter.Eventually.of_forall hm
  have hz : h' 0 = 0 := hloc.hasDerivAt_eq_zero h1
  refine ⟨hz, not_lt.1 fun hL => ?_⟩
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope h' 0 t := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (eventually_gt_nhds hL)
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (hs.and hd)
  have hin : ∀ t : ℝ, 0 ≤ t → t ≤ ε / 2 → dist t 0 < ε := by
    intro t h0 h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  have hc : ContinuousOn h (Set.Icc 0 (ε / 2)) := fun t ht =>
    (H (hin t ht.1 ht.2)).2.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope h h' (half_pos hε) hc
    (fun t ht => (H (hin t ht.1.le ht.2.le)).2)
  have hne : ξ ∈ ({0}ᶜ : Set ℝ) := fun e => hξ.1.ne' e
  have hp : 0 < slope h' 0 ξ := (H (hin ξ hξ.1.le hξ.2.le)).1 hne
  rw [slope_def_field, hz, sub_zero, sub_zero] at hp
  have h3 : 0 < h' ξ := (div_pos_iff_of_pos_right hξ.1).1 hp
  have h4 : h' ξ ≤ 0 := by
    rw [he, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hm _)) (half_pos hε).le
  exact absurd h3 (not_lt.2 h4)

/-- 補題（軽）：C² 級なら近くで微分可能 -/
theorem eventually_diff {f : E → F} (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt one_le_two

/-- 補題（軽）：C² 級なら微分は微分可能 -/
theorem fderiv_diff {f : E → F} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) two_le).differentiableAt le_rfl

/-- 補題（軽）：2 階の微分は対称 -/
theorem fderiv_symm {f : E → F} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (hf.isSymmSndFDerivAt (by simp)) v w

/-- 定理（重）：f が M 上で x で最大なら、接ベクトル v について Df(v) = 0、D²f(v, v) − ⟨Av, v⟩Df(x) ≤ 0。
    f は x の近くで C² 級 -/
theorem max_second (hA : IsEll A c) (hx : x ∈ ell A) {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hm : ∀ y ∈ ell A, f y ≤ f x) {v : E} (hv : ⟪nu A x, v⟫ = 0) :
    fderiv ℝ f x v = 0 ∧ fderiv ℝ (fderiv ℝ f) x v v - ⟪A v, v⟫ * fderiv ℝ f x x ≤ 0 := by
  obtain ⟨q, q', h1, h2, h3, h4, h5⟩ := exists_curve hA hx (perp_of_nu (ell_ne hx) hv)
  have hq : Tendsto q (𝓝 0) (𝓝 x) := by
    have k := (h1 0).continuousAt.tendsto
    rw [h3] at k
    exact k
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f (q t)) (fderiv ℝ f (q t) (q' t)) t :=
    (hq.eventually (eventually_diff hf)).mono fun t ht => ht.hasFDerivAt.comp_hasDerivAt t (h1 t)
  have k := (along (fderiv_diff hf).hasFDerivAt (h1 0) h3).clm_apply h2
  have r : fderiv ℝ f (q 0) (q' 0) = 0 ∧ fderiv ℝ (fderiv ℝ f) x (q' 0) (q' 0)
      + fderiv ℝ f (q 0) (-(⟪A v, v⟫ • x)) ≤ 0 := second_order hd k (fun t => by
    show f (q t) ≤ f (q 0)
    rw [h3]
    exact hm _ (h5 t))
  rw [h3, h4, map_neg, map_smul, smul_eq_mul, ← sub_eq_add_neg] at r
  exact r

end CFT.EllipsoidDirac
