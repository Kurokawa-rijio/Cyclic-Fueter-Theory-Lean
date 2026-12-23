/-
  鍵 K2（XV.21）：4 次元の質量のない Dirac 作用素から、断面の作用素 D_A と 2 次元の Dirac 場へ。

  計量 Ω²(−dη² + F²Σdx_i²)、F(x) = r(ρ)/|x|（共形の枠 −dη² + dρ² + r²dΩ²）、Ω(η, x) > 0 は任意の微分可能な関数。
  4 次元の Dirac 作用素は `LorentzDirac.ldirac`（スピン接続は枠から Koszul の公式で計算したもの）、場は (χ₁, χ₂)（どちらも
  スピン ⊗ アイソスピンの 2×2 行列）、γ⁰(χ₁, χ₂) = (χ₂, −χ₁)、γ^a(χ₁, χ₂) = (σ_aχ₂, σ_aχ₁)。
  ゲージ場は断面のヘッジホッグの 1-形式（A_η = 0）。
  1. Dχ = (∂_ηχ₂ + D_Aχ₂, −∂_ηχ₁ + D_Aχ₁)（Ω = 1、`static_ldirac`）。D_A は `TwistDiracReduction` の断面の作用素。
  2. D(Ω^{−3/2}χ) = Ω^{−5/2}(同じ式)（`static_conformal`）。したがって方程式は Ω によらない。
  3. χ₁ = (uε − v x̂σε)/r、χ₂ = (aε + b x̂σε)/r とおくと、D(Ω^{−3/2}χ) = 0 は、同じ質量 m = W/r をもつ 2 次元の Dirac 方程式
     二組（(u, v) と (a, b)）と同値（`spacetime_reduction`）。
  微分はすべて実際の微分。|x| > 0。r と W は η によらない。
-/
import CFT.Quantum.TwistDirac2D
import CFT.Quantum.LorentzFrameDirac
import CFT.Quantum.S3DiracMatrices

namespace CFT.TwistDirac -- 4 次元からの縮約（XV.21、鍵 K2）

open CFT.FrameDirac CFT.BridgeTwist CFT.LorentzDirac
open CFT.S3Op (sgn sgn_sq)

/-! ### 1. 枠 -/

/-- 4 次元の枠 E₀ = ∂_η、E_a = F⁻¹∂_a（定義） -/
noncomputable def stE (F : (Fin 3 → ℝ) → ℝ) : Fin 4 → ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) :=
  Fin.cons (fun _ => (1, 0)) fun a X => (0, fr F a X.2)

/-- 双対の枠 θ⁰ = dη、θ^k = F dx^k（定義） -/
noncomputable def stT (F : (Fin 3 → ℝ) → ℝ) : Fin 4 → ℝ × (Fin 3 → ℝ) → (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  Fin.cons (fun _ => ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))
    fun k X => (cofr F k X.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))

/-- Dirac 行列 γ⁰(χ₁, χ₂) = (χ₂, −χ₁)、γ^a(χ₁, χ₂) = (σ_aχ₂, σ_aχ₁)（定義） -/
noncomputable def gamW : Fin 4 → (V2 × V2 →ₗ[ℝ] V2 × V2) :=
  Fin.cons (LinearMap.prod (LinearMap.snd ℝ V2 V2) (-(LinearMap.fst ℝ V2 V2)))
    fun a => LinearMap.prod (gL a ∘ₗ LinearMap.snd ℝ V2 V2) (gL a ∘ₗ LinearMap.fst ℝ V2 V2)

/-- 補題（軽）：δ の後者 -/
theorem dl_ss (a b : Fin 3) : dl a.succ b.succ = dl a b := CFT.S3Op.dl_succ a b

/-- 定理（中）：γ^aγ^b + γ^bγ^a = 2η^ab、η = diag(−1, 1, 1, 1) -/
theorem gamW_clifford (a b : Fin 4) (w : V2 × V2) :
    gamW a (gamW b w) + gamW b (gamW a w) = (2 * (sgn a * dl a b)) • w := by
  obtain ⟨u, v⟩ := w
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · have hd : dl (0 : Fin 4) 0 = 1 := if_pos rfl
    have hs : sgn 0 = -1 := rfl
    rw [hd, hs]
    refine Prod.ext ?_ ?_
    · show -u + -u = (2 * (-1 * 1) : ℝ) • u
      module
    · show -v + -v = (2 * (-1 * 1) : ℝ) • v
      module
  · have hd : dl (0 : Fin 4) j.succ = 0 := if_neg (Fin.succ_ne_zero j).symm
    rw [hd, mul_zero, mul_zero, zero_smul]
    show ((gL j u, -(gL j v)) + (gL j (-u), gL j v) : V2 × V2) = 0
    rw [map_neg]
    exact Prod.ext (add_neg_cancel _) (neg_add_cancel _)
  · have hd : dl i.succ (0 : Fin 4) = 0 := if_neg (Fin.succ_ne_zero i)
    rw [hd, mul_zero, mul_zero, zero_smul]
    show ((gL i (-u), gL i v) + (gL i u, -(gL i v)) : V2 × V2) = 0
    rw [map_neg]
    exact Prod.ext (neg_add_cancel _) (add_neg_cancel _)
  · have hs : sgn i.succ = 1 := rfl
    rw [dl_ss, hs, one_mul]
    exact Prod.ext (gL_clifford i j u) (gL_clifford i j v)

/-- 補題（中）：枠の双対性 θ^k(E_a) = δ_ka。仮定：F(x) ≠ 0 -/
theorem st_dual {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : F X.2 ≠ 0) (k a : Fin 4) :
    stT F k X (stE F a X) = dl k a := by
  refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) a
  · exact (if_pos rfl).symm
  · exact (if_neg (Fin.succ_ne_zero j).symm).symm
  · have hd : dl i.succ (0 : Fin 4) = 0 := if_neg (Fin.succ_ne_zero i)
    rw [hd]
    show cofr F i X.2 0 = 0
    exact map_zero _
  · rw [dl_ss]
    exact cofr_fr h i j

/-- 補題（中）：枠 E_a の微分 -/
theorem stE_hasFDerivAt {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} {a : Fin 3} (h : DifferentiableAt ℝ (fr F a) X.2) :
    HasFDerivAt (stE F a.succ) ((0 : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ).prod
      ((fderiv ℝ (fr F a) X.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))) X :=
  (hasFDerivAt_const (0 : ℝ) X).prod (h.hasFDerivAt.comp X hasFDerivAt_snd)

/-- 補題（軽）：枠 E₀ の微分は 0 -/
theorem stE_zero_hasFDerivAt (F : (Fin 3 → ℝ) → ℝ) (X : ℝ × (Fin 3 → ℝ)) :
    HasFDerivAt (stE F 0) (0 : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ × (Fin 3 → ℝ)) X :=
  hasFDerivAt_const ((1, 0) : ℝ × (Fin 3 → ℝ)) X

/-- 補題（中）：枠は微分可能 -/
theorem stE_diff {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : ∀ a, DifferentiableAt ℝ (fr F a) X.2) (a : Fin 4) :
    DifferentiableAt ℝ (stE F a) X := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact (stE_zero_hasFDerivAt F X).differentiableAt
  · exact (stE_hasFDerivAt (h i)).differentiableAt

/-- 補題（中）：空間の枠の交換子は断面の枠の交換子 -/
theorem st_bracket {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : ∀ a, DifferentiableAt ℝ (fr F a) X.2) (a b : Fin 3) :
    bracket (stE F a.succ) (stE F b.succ) X = (0, bracket (fr F a) (fr F b) X.2) := by
  unfold bracket
  rw [(stE_hasFDerivAt (h b)).fderiv, (stE_hasFDerivAt (h a)).fderiv]
  exact Prod.ext (sub_zero (0 : ℝ)) rfl

/-- 補題（中）：E₀ との交換子は 0 -/
theorem st_bracket_zero {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : ∀ a, DifferentiableAt ℝ (fr F a) X.2) (b : Fin 4) :
    bracket (stE F 0) (stE F b) X = 0 ∧ bracket (stE F b) (stE F 0) X = 0 := by
  have k : fderiv ℝ (stE F b) X (stE F 0 X) = 0 := by
    refine Fin.cases ?_ (fun i => ?_) b
    · rw [(stE_zero_hasFDerivAt F X).fderiv]
      rfl
    · rw [(stE_hasFDerivAt (h i)).fderiv]
      show ((0 : ℝ), fderiv ℝ (fr F i) X.2 0) = 0
      rw [map_zero]
      rfl
  have k0 : fderiv ℝ (stE F 0) X (stE F b X) = 0 := by
    rw [(stE_zero_hasFDerivAt F X).fderiv]
    rfl
  unfold bracket
  rw [k, k0, sub_zero]
  exact ⟨rfl, rfl⟩

/-- 補題（中）：構造関数。0 を含む成分は 0、空間の成分は断面のもの -/
theorem st_strc {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : ∀ a, DifferentiableAt ℝ (fr F a) X.2) :
    (∀ b k, strc (stE F) (stT F) 0 b k X = 0) ∧ (∀ a k, strc (stE F) (stT F) a 0 k X = 0)
      ∧ (∀ a b, strc (stE F) (stT F) a b 0 X = 0)
      ∧ ∀ a b k : Fin 3, strc (stE F) (stT F) a.succ b.succ k.succ X = strc (fr F) (cofr F) a b k X.2 := by
  have s1 : ∀ b k, strc (stE F) (stT F) 0 b k X = 0 := fun b k => by
    unfold strc
    rw [(st_bracket_zero h b).1, map_zero]
  have s2 : ∀ a k, strc (stE F) (stT F) a 0 k X = 0 := fun a k => by
    unfold strc
    rw [(st_bracket_zero h a).2, map_zero]
  refine ⟨s1, s2, fun a b => ?_, fun a b k => ?_⟩
  · refine Fin.cases (s1 b 0) (fun i => ?_) a
    refine Fin.cases (s2 _ 0) (fun j => ?_) b
    unfold strc
    rw [st_bracket h]
    rfl
  · unfold strc
    rw [st_bracket h]
    rfl

/-- 定理（中）：4 次元の接続。0 を含む成分は 0、空間の成分は断面の Levi-Civita 接続 -/
theorem st_conn {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : ∀ a, DifferentiableAt ℝ (fr F a) X.2) :
    (∀ b k, lconn sgn (stE F) (stT F) 0 b k X = 0) ∧ (∀ a k, lconn sgn (stE F) (stT F) a 0 k X = 0)
      ∧ (∀ a b, lconn sgn (stE F) (stT F) a b 0 X = 0)
      ∧ ∀ a b k : Fin 3, lconn sgn (stE F) (stT F) a.succ b.succ k.succ X = conn (fr F) (cofr F) a b k X.2 := by
  obtain ⟨s1, s2, s3, s4⟩ := st_strc h
  have hs : ∀ i : Fin 3, sgn i.succ = 1 := fun _ => rfl
  refine ⟨fun b k => ?_, fun a k => ?_, fun a b => ?_, fun a b k => ?_⟩
  · unfold lconn
    rw [s1, s3, s2]
    ring1
  · unfold lconn
    rw [s2, s1, s3]
    ring1
  · unfold lconn
    rw [s3, s2, s1]
    ring1
  · unfold lconn conn
    rw [s4, s4, s4, hs, hs, hs]
    ring1

/-- 補題（重）：スピン接続の項は、二つの成分のそれぞれで断面のもの -/
theorem st_spin {F : (Fin 3 → ℝ) → ℝ} {X : ℝ × (Fin 3 → ℝ)} (h : ∀ a, DifferentiableAt ℝ (fr F a) X.2) (a : Fin 3)
    (w : V2 × V2) :
    ∑ b, ∑ k, lconn sgn (stE F) (stT F) a.succ b k X • gamW b (gamW k w)
      = (∑ b, ∑ k, conn (fr F) (cofr F) a b k X.2 • gL b (gL k w.1),
          ∑ b, ∑ k, conn (fr F) (cofr F) a b k X.2 • gL b (gL k w.2)) := by
  obtain ⟨-, z2, z3, z4⟩ := st_conn h
  have s0 : ∑ k, lconn sgn (stE F) (stT F) a.succ 0 k X • gamW 0 (gamW k w) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [z2, zero_smul]
  have s1 : ∀ b : Fin 3, ∑ k, lconn sgn (stE F) (stT F) a.succ b.succ k X • gamW b.succ (gamW k w)
      = (∑ k, conn (fr F) (cofr F) a b k X.2 • gL b (gL k w.1), ∑ k, conn (fr F) (cofr F) a b k X.2 • gL b (gL k w.2)) := by
    intro b
    rw [Fin.sum_univ_succ, z3, zero_smul, zero_add]
    have t : ∀ k : Fin 3, lconn sgn (stE F) (stT F) a.succ b.succ k.succ X • gamW b.succ (gamW k.succ w)
        = (conn (fr F) (cofr F) a b k X.2 • gL b (gL k w.1), conn (fr F) (cofr F) a b k X.2 • gL b (gL k w.2)) := by
      intro k
      rw [z4]
      rfl
    rw [Finset.sum_congr rfl fun k _ => t k]
    exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])
  rw [Fin.sum_univ_succ, s0, zero_add, Finset.sum_congr rfl fun b _ => s1 b]
  exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

/-! ### 2. ゲージ場 -/

/-- アイソスピンへの作用 M ↦ M Aᵀ を実線形写像とみたもの（定義） -/
noncomputable def isoL (A : Matrix (Fin 2) (Fin 2) ℂ) : V2 →ₗ[ℝ] V2 where
  toFun M := isoR A M
  map_add' M N := Matrix.add_mul M N A.transpose
  map_smul' c M := Matrix.smul_mul c M A.transpose

/-- ヘッジホッグの 1-形式 A(v) = Σ_a v_a A_a（A_η = 0、二つの成分に同じ作用、定義） -/
noncomputable def hedA (P W : ℝ → ℝ) (X : ℝ × (Fin 3 → ℝ)) : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] V2 × V2 →ₗ[ℝ] V2 × V2 :=
  ∑ a : Fin 3, ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).comp (LinearMap.snd ℝ ℝ (Fin 3 → ℝ))).smulRight
    (LinearMap.prodMap (isoL (hedge (W (P (nr X.2))) X.2 a)) (isoL (hedge (W (P (nr X.2))) X.2 a)))

/-- 補題（軽）：`hedA` の値 -/
theorem hedA_apply (P W : ℝ → ℝ) (X v : ℝ × (Fin 3 → ℝ)) :
    hedA P W X v = ∑ a : Fin 3, v.2 a • LinearMap.prodMap (isoL (hedge (W (P (nr X.2))) X.2 a))
      (isoL (hedge (W (P (nr X.2))) X.2 a)) := by
  unfold hedA
  rw [LinearMap.sum_apply]
  rfl

/-- 補題（中）：枠の成分 A(E₀) = 0、A(E_b) = F⁻¹A_b -/
theorem hedA_frame (F : (Fin 3 → ℝ) → ℝ) (P W : ℝ → ℝ) (X : ℝ × (Fin 3 → ℝ)) :
    hedA P W X (stE F 0 X) = 0 ∧ ∀ b : Fin 3, hedA P W X (stE F b.succ X)
      = (F X.2)⁻¹ • LinearMap.prodMap (isoL (hedge (W (P (nr X.2))) X.2 b)) (isoL (hedge (W (P (nr X.2))) X.2 b)) := by
  constructor
  · rw [hedA_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    exact zero_smul ℝ _
  · intro b
    have e : ∀ a : Fin 3, (stE F b.succ X).2 a = (F X.2)⁻¹ * (Pi.single b (1 : ℝ) : Fin 3 → ℝ) a := fun _ => rfl
    rw [hedA_apply, Finset.sum_eq_single b]
    · rw [e, Pi.single_eq_same, mul_one]
    · intro a _ hab
      rw [e, Pi.single_eq_of_ne hab, mul_zero, zero_smul]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

/-! ### 3. Dirac 作用素 -/

/-- 補題（中）：断面と時間の線に沿った微分 -/
theorem slice_derivs {χ : ℝ × (Fin 3 → ℝ) → V2 × V2} {η : ℝ} {x : Fin 3 → ℝ} (h : DifferentiableAt ℝ χ (η, x)) :
    (∀ v, fderiv ℝ (fun y => (χ (η, y)).1) x v = (fderiv ℝ χ (η, x) (0, v)).1) ∧
    (∀ v, fderiv ℝ (fun y => (χ (η, y)).2) x v = (fderiv ℝ χ (η, x) (0, v)).2) ∧
    deriv (fun τ => (χ (τ, x)).1) η = (fderiv ℝ χ (η, x) (1, 0)).1 ∧
    deriv (fun τ => (χ (τ, x)).2) η = (fderiv ℝ χ (η, x) (1, 0)).2 := by
  have k : HasFDerivAt (fun y => χ (η, y)) ((fderiv ℝ χ (η, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) x :=
    HasFDerivAt.comp x (g := χ) (f := fun y => (η, y)) h.hasFDerivAt (hasFDerivAt_prod_mk_right η x)
  have t : HasDerivAt (fun τ => χ (τ, x)) (fderiv ℝ χ (η, x) (1, 0)) η :=
    HasFDerivAt.comp_hasDerivAt η (l := χ) (f := fun τ => (τ, x)) h.hasFDerivAt
      ((hasDerivAt_id' η).prod (hasDerivAt_const η x))
  have t1 : HasDerivAt (fun τ => (χ (τ, x)).1) (fderiv ℝ χ (η, x) (1, 0)).1 η :=
    ((ContinuousLinearMap.fst ℝ V2 V2).hasFDerivAt).comp_hasDerivAt η t
  have t2 : HasDerivAt (fun τ => (χ (τ, x)).2) (fderiv ℝ χ (η, x) (1, 0)).2 η :=
    ((ContinuousLinearMap.snd ℝ V2 V2).hasFDerivAt).comp_hasDerivAt η t
  refine ⟨fun v => ?_, fun v => ?_, t1.deriv, t2.deriv⟩
  · rw [k.fst.fderiv]
    rfl
  · rw [k.snd.fderiv]
    rfl

/-- 補題（中）：断面の枠の微分可能性 -/
theorem fr_diff {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hd : DifferentiableAt ℝ F x) (hF : F x ≠ 0) (a : Fin 3) :
    DifferentiableAt ℝ (fr F a) x := (hd.inv hF).smul_const (Pi.single a 1 : Fin 3 → ℝ)

/-- 定理（重）：計量 −dη² + dρ² + r²dΩ² とヘッジホッグの場の上で Dχ = (∂_ηχ₂ + D_Aχ₂, −∂_ηχ₁ + D_Aχ₁)。
    仮定：F = r/|x| は x で 0 でなく微分可能、χ は (η, x) で微分可能 -/
theorem static_ldirac {r P W : ℝ → ℝ} {χ : ℝ × (Fin 3 → ℝ) → V2 × V2} {η : ℝ} {x : Fin 3 → ℝ} (hF : cf r P x ≠ 0)
    (hd : DifferentiableAt ℝ (cf r P) x) (h : DifferentiableAt ℝ χ (η, x)) :
    ldirac sgn (stE (cf r P)) (stT (cf r P)) gamW (hedA P W) χ (η, x)
      = (deriv (fun τ => (χ (τ, x)).2) η + DA r P W (fun y => (χ (η, y)).2) x,
          -deriv (fun τ => (χ (τ, x)).1) η + DA r P W (fun y => (χ (η, y)).1) x) := by
  have hfr : ∀ a, DifferentiableAt ℝ (fr (cf r P) a) ((η, x) : ℝ × (Fin 3 → ℝ)).2 := fun a => fr_diff hd hF a
  obtain ⟨z1, -, -, -⟩ := st_conn hfr
  obtain ⟨g0, g1⟩ := hedA_frame (cf r P) P W (η, x)
  obtain ⟨d1, d2, e1, e2'⟩ := slice_derivs h
  have t0 : gamW 0 (fderiv ℝ χ (η, x) (stE (cf r P) 0 (η, x))
        - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn sgn (stE (cf r P)) (stT (cf r P)) 0 b k (η, x) • gamW b (gamW k (χ (η, x)))
        + hedA P W (η, x) (stE (cf r P) 0 (η, x)) (χ (η, x)))
      = (deriv (fun τ => (χ (τ, x)).2) η, -deriv (fun τ => (χ (τ, x)).1) η) := by
    have r0 : ∑ b, ∑ k, lconn sgn (stE (cf r P)) (stT (cf r P)) 0 b k (η, x) • gamW b (gamW k (χ (η, x))) = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by rw [z1, zero_smul]
    rw [r0, g0, smul_zero, sub_zero, LinearMap.zero_apply, add_zero, e1, e2']
    rfl
  have t1 : ∀ a : Fin 3, gamW a.succ (fderiv ℝ χ (η, x) (stE (cf r P) a.succ (η, x))
        - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn sgn (stE (cf r P)) (stT (cf r P)) a.succ b k (η, x) • gamW b (gamW k (χ (η, x)))
        + hedA P W (η, x) (stE (cf r P) a.succ (η, x)) (χ (η, x)))
      = (gL a (fderiv ℝ (fun y => (χ (η, y)).2) x (fr (cf r P) a x)
            - (1 / 4 : ℝ) • ∑ b, ∑ k, conn (fr (cf r P)) (cofr (cf r P)) a b k x • gL b (gL k (χ (η, x)).2))
          + gL a ((cf r P x)⁻¹ • isoR (hedge (W (P (nr x))) x a) (χ (η, x)).2),
        gL a (fderiv ℝ (fun y => (χ (η, y)).1) x (fr (cf r P) a x)
            - (1 / 4 : ℝ) • ∑ b, ∑ k, conn (fr (cf r P)) (cofr (cf r P)) a b k x • gL b (gL k (χ (η, x)).1))
          + gL a ((cf r P x)⁻¹ • isoR (hedge (W (P (nr x))) x a) (χ (η, x)).1)) := by
    intro a
    rw [st_spin hfr, g1 a, d1, d2, ← map_add, ← map_add]
    rfl
  unfold ldirac
  rw [Fin.sum_univ_succ, t0, Finset.sum_congr rfl fun a _ => t1 a]
  unfold DA dirac
  refine Prod.ext ?_ ?_
  · show _ + _ = _ + _
    refine congrArg _ ?_
    rw [Prod.fst_sum, ← Finset.sum_add_distrib]
  · show _ + _ = _ + _
    refine congrArg _ ?_
    rw [Prod.snd_sum, ← Finset.sum_add_distrib]

/-- 定理（重）：計量 Ω²(−dη² + dρ² + r²dΩ²) の上で D(Ω^{−3/2}χ) = Ω^{−5/2}(∂_ηχ₂ + D_Aχ₂, −∂_ηχ₁ + D_Aχ₁)。
    仮定は `static_ldirac` と、Ω が (η, x) で正で微分可能なこと -/
theorem static_conformal {r P W : ℝ → ℝ} {Ω : ℝ × (Fin 3 → ℝ) → ℝ} {χ : ℝ × (Fin 3 → ℝ) → V2 × V2} {η : ℝ} {x : Fin 3 → ℝ}
    (hF : cf r P x ≠ 0) (hd : DifferentiableAt ℝ (cf r P) x) (hΩ : DifferentiableAt ℝ Ω (η, x)) (h0 : 0 < Ω (η, x))
    (h : DifferentiableAt ℝ χ (η, x)) :
    ldirac sgn (fun a y => (Ω y)⁻¹ • stE (cf r P) a y) (fun k y => Ω y • stT (cf r P) k y) gamW (hedA P W)
        (fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y) (η, x)
      = Ω (η, x) ^ (-(5 / 2) : ℝ) • (deriv (fun τ => (χ (τ, x)).2) η + DA r P W (fun y => (χ (η, y)).2) x,
          -deriv (fun τ => (χ (τ, x)).1) η + DA r P W (fun y => (χ (η, y)).1) x) := by
  have t := ldirac_conformal (s := sgn) sgn_sq (e := stE (cf r P)) (θ := stT (cf r P)) (γ := gamW) (hedA P W) (Ω := Ω)
    (ψ := χ) (x := (η, x)) gamW_clifford (fun k a => st_dual (X := (η, x)) hF k a)
    (fun a => stE_diff (X := (η, x)) (fun a => fr_diff hd hF a) a) hΩ h0 h
  have c1 : (-(((Fintype.card (Fin 4) : ℝ) - 1) / 2) : ℝ) = -(3 / 2) := by
    rw [Fintype.card_fin]
    norm_num
  have c2 : (-(((Fintype.card (Fin 4) : ℝ) + 1) / 2) : ℝ) = -(5 / 2) := by
    rw [Fintype.card_fin]
    norm_num
  rw [c1, c2, static_ldirac hF hd h] at t
  exact t

/-! ### 4. 球対称な場の縮約 -/

/-- 補題（中）：共形因子 F = r/|x| の微分可能性 -/
theorem cf_diff {r P : ℝ → ℝ} {x : Fin 3 → ℝ} {r1 p1 : ℝ} (hs : 0 < nr x) (hP : HasDerivAt P p1 (nr x))
    (hr : HasDerivAt r r1 (P (nr x))) : DifferentiableAt ℝ (cf r P) x := by
  have k : HasDerivAt (fun s : ℝ => r (P s) / s) ((r1 * p1 * nr x - r (P (nr x)) * 1) / nr x ^ 2) (nr x) :=
    (hr.comp (nr x) hP).div (hasDerivAt_id' (nr x)) hs.ne'
  exact (radial_partial (h := fun s : ℝ => r (P s) / s) (P := id) (x := x) hs (hasDerivAt_id (nr x)) k).1

/-- 補題（重）：球対称な場 (uε + v x̂σε)/r は、u と v が (η, ρ) で微分可能なら 4 次元の点で微分可能 -/
theorem sph_diff {r P : ℝ → ℝ} {u v : ℝ → ℝ → ℂ} {η : ℝ} {x : Fin 3 → ℝ} {r1 p1 : ℝ} (hs : 0 < nr x) (hr0 : r (P (nr x)) ≠ 0)
    (hP : HasDerivAt P p1 (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) (η, P (nr x)))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) (η, P (nr x))) :
    DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => sph r P (u X.1) (v X.1) X.2) (η, x) := by
  have dn : DifferentiableAt ℝ nr x :=
    (radial_partial (h := id) (P := id) (x := x) hs (hasDerivAt_id (nr x)) (hasDerivAt_id (nr x))).1
  have sn : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => X.2) (η, x) := differentiableAt_snd
  have dρ : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => P (nr y)) x :=
    DifferentiableAt.comp x (g := P) (f := nr) hP.differentiableAt dn
  have dρ' : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => P (nr X.2)) (η, x) :=
    DifferentiableAt.comp (η, x) (g := fun y : Fin 3 → ℝ => P (nr y)) (f := fun X : ℝ × (Fin 3 → ℝ) => X.2) dρ sn
  have dq : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => (X.1, P (nr X.2))) (η, x) := differentiableAt_fst.prod dρ'
  have du : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => u X.1 (P (nr X.2))) (η, x) :=
    DifferentiableAt.comp (η, x) (g := fun q : ℝ × ℝ => u q.1 q.2) (f := fun X : ℝ × (Fin 3 → ℝ) => (X.1, P (nr X.2))) hu dq
  have dv : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => v X.1 (P (nr X.2))) (η, x) :=
    DifferentiableAt.comp (η, x) (g := fun q : ℝ × ℝ => v q.1 q.2) (f := fun X : ℝ × (Fin 3 → ℝ) => (X.1, P (nr X.2))) hv dq
  have dr : DifferentiableAt ℝ (fun ρ : ℝ => (((r ρ)⁻¹ : ℝ) : ℂ)) (P (nr x)) := (hr.inv hr0).ofReal_comp.differentiableAt
  have dr' : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => (((r (P (nr X.2)))⁻¹ : ℝ) : ℂ)) (η, x) :=
    DifferentiableAt.comp (η, x) (g := fun ρ : ℝ => (((r ρ)⁻¹ : ℝ) : ℂ)) (f := fun X : ℝ × (Fin 3 → ℝ) => P (nr X.2)) dr dρ'
  have dx : DifferentiableAt ℝ xe x := by
    have k := partner_diff (g := fun _ => (1 : ℂ)) (P := P) hs hP (hasDerivAt_const (P (nr x)) (1 : ℂ))
    have e : (fun y => (fun _ : ℝ => (1 : ℂ)) (P (nr y)) • xe y) = xe := funext fun y => one_smul ℂ (xe y)
    rwa [e] at k
  have dx' : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) => xe X.2) (η, x) :=
    DifferentiableAt.comp (η, x) (g := xe) (f := fun X : ℝ × (Fin 3 → ℝ) => X.2) dx sn
  exact ((dr'.mul du).smul (differentiableAt_const e2)).add ((dr'.mul dv).smul dx')

/-- 補題（中）：球対称な場の時間微分 -/
theorem sph_time {r P : ℝ → ℝ} {u v : ℝ → ℝ → ℂ} {η : ℝ} {x : Fin 3 → ℝ} {ut vt : ℂ}
    (hut : HasDerivAt (fun τ => u τ (P (nr x))) ut η) (hvt : HasDerivAt (fun τ => v τ (P (nr x))) vt η) :
    HasDerivAt (fun τ => sph r P (u τ) (v τ) x)
      ((((r (P (nr x)))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P (nr x)))⁻¹ : ℝ) * vt : ℂ) • xe x) η :=
  ((hut.const_mul (((r (P (nr x)))⁻¹ : ℝ) : ℂ)).smul_const e2).add
    ((hvt.const_mul (((r (P (nr x)))⁻¹ : ℝ) : ℂ)).smul_const (xe x))

/-- 点 (η, ρ) での、質量 m の 2 次元の Dirac 方程式 u_η = −(v_ρ + mv)、v_η = −(u_ρ − mu)（定義） -/
def Dirac2 (m : ℝ) (u v : ℝ → ℝ → ℂ) (η ρ : ℝ) : Prop :=
  deriv (fun τ => u τ ρ) η = -(deriv (v η) ρ + (m : ℂ) * v η ρ) ∧ deriv (fun τ => v τ ρ) η = -(deriv (u η) ρ - (m : ℂ) * u η ρ)

/-- 定理（組立て・重）：計量 Ω²(−dη² + dρ² + r²dΩ²) とヘッジホッグの場 W の上の、4 次元の質量のない Dirac 方程式
    D(Ω^{−3/2}(χ₁, χ₂)) = 0 は、χ₁ = (uε − v x̂σε)/r、χ₂ = (aε + b x̂σε)/r のとき、同じ質量 m = W/r の 2 次元の Dirac 方程式
    二組と同値。仮定：|x| > 0、r(ρ) ≠ 0、dP/ds = r/s、Ω は正、r, Ω, u, v, a, b は微分可能 -/
theorem spacetime_reduction {r P W : ℝ → ℝ} {Ω : ℝ × (Fin 3 → ℝ) → ℝ} {u v a b : ℝ → ℝ → ℂ} {η : ℝ} {x : Fin 3 → ℝ} {r1 : ℝ}
    (hs : 0 < nr x) (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x))
    (hr : HasDerivAt r r1 (P (nr x))) (hΩ : DifferentiableAt ℝ Ω (η, x)) (h0 : 0 < Ω (η, x))
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) (η, P (nr x)))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) (η, P (nr x)))
    (ha : DifferentiableAt ℝ (fun q : ℝ × ℝ => a q.1 q.2) (η, P (nr x)))
    (hb : DifferentiableAt ℝ (fun q : ℝ × ℝ => b q.1 q.2) (η, P (nr x))) :
    ldirac sgn (fun a y => (Ω y)⁻¹ • stE (cf r P) a y) (fun k y => Ω y • stT (cf r P) k y) gamW (hedA P W)
        (fun X => Ω X ^ (-(3 / 2) : ℝ) • ((sph r P (u X.1) (fun ρ => -v X.1 ρ) X.2, sph r P (a X.1) (b X.1) X.2) : V2 × V2))
        (η, x) = 0
      ↔ Dirac2 (W (P (nr x)) / r (P (nr x))) u v η (P (nr x)) ∧ Dirac2 (W (P (nr x)) / r (P (nr x))) a b η (P (nr x)) := by
  -- 時間と空間の偏微分
  have pt : ∀ {w : ℝ → ℝ → ℂ}, DifferentiableAt ℝ (fun q : ℝ × ℝ => w q.1 q.2) (η, P (nr x)) →
      HasDerivAt (fun τ => w τ (P (nr x))) (deriv (fun τ => w τ (P (nr x))) η) η := fun {w} hw =>
    (DifferentiableAt.comp η (g := fun q : ℝ × ℝ => w q.1 q.2) (f := fun τ : ℝ => (τ, P (nr x))) hw
      (differentiableAt_id'.prod (differentiableAt_const _))).hasDerivAt
  have ps : ∀ {w : ℝ → ℝ → ℂ}, DifferentiableAt ℝ (fun q : ℝ × ℝ => w q.1 q.2) (η, P (nr x)) →
      HasDerivAt (w η) (deriv (w η) (P (nr x))) (P (nr x)) := fun {w} hw =>
    (DifferentiableAt.comp (P (nr x)) (g := fun q : ℝ × ℝ => w q.1 q.2) (f := fun ρ : ℝ => (η, ρ)) hw
      ((differentiableAt_const _).prod differentiableAt_id')).hasDerivAt
  have hv' : DifferentiableAt ℝ (fun q : ℝ × ℝ => (fun τ ρ => -v τ ρ) q.1 q.2) (η, P (nr x)) := hv.neg
  have hF : cf r P x ≠ 0 := div_ne_zero hr0 hs.ne'
  have dχ : DifferentiableAt ℝ (fun X : ℝ × (Fin 3 → ℝ) =>
      ((sph r P (u X.1) (fun ρ => -v X.1 ρ) X.2, sph r P (a X.1) (b X.1) X.2) : V2 × V2)) (η, x) :=
    (sph_diff (v := fun τ ρ => -v τ ρ) hs hr0 hP hr hu hv').prod (sph_diff hs hr0 hP hr ha hb)
  rw [static_conformal (W := W) hF (cf_diff hs hP hr) hΩ h0 dχ, smul_eq_zero, or_iff_right (Real.rpow_pos_of_pos h0 _).ne',
    Prod.mk_eq_zero]
  have T1 := sph_time (r := r) (P := P) (v := fun τ ρ => -v τ ρ) (pt hu) (pt hv).neg
  have T2 := sph_time (r := r) (P := P) (pt ha) (pt hb)
  have D1 := DA_reduced (W := W) hs hr0 hP hr (ps hu) (ps hv).neg
  have D2 := DA_reduced (W := W) hs hr0 hP hr (ps ha) (ps hb)
  have e1 : deriv (fun τ => sph r P (u τ) (fun ρ => -v τ ρ) x) η = _ := T1.deriv
  have e2' : deriv (fun τ => sph r P (a τ) (b τ) x) η = _ := T2.deriv
  show deriv (fun τ => sph r P (a τ) (b τ) x) η + DA r P W (sph r P (a η) (b η)) x = 0 ∧
    -deriv (fun τ => sph r P (u τ) (fun ρ => -v τ ρ) x) η + DA r P W (sph r P (u η) (fun ρ => -v η ρ)) x = 0 ↔ _
  rw [e1, e2', D1, D2]
  unfold Dirac2
  have hrC : (((r (P (nr x)))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0)
  generalize ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) = m
  generalize (((r (P (nr x)))⁻¹ : ℝ) : ℂ) = i at hrC ⊢
  generalize deriv (fun τ => u τ (P (nr x))) η = ut
  generalize deriv (fun τ => v τ (P (nr x))) η = vt
  generalize deriv (fun τ => a τ (P (nr x))) η = at'
  generalize deriv (fun τ => b τ (P (nr x))) η = bt
  generalize deriv (u η) (P (nr x)) = us
  generalize deriv (v η) (P (nr x)) = vs
  generalize deriv (a η) (P (nr x)) = as'
  generalize deriv (b η) (P (nr x)) = bs
  constructor
  · rintro ⟨h2, h1⟩
    have z2 : (i * (at' + (bs + m * b η (P (nr x))))) • e2 + (i * (bt + (as' - m * a η (P (nr x))))) • xe x = 0 := by
      rw [← h2]
      module
    have z1 : (i * (-ut + (-vs + m * -v η (P (nr x))))) • e2 + (i * (vt + (us - m * u η (P (nr x))))) • xe x = 0 := by
      rw [← h1]
      module
    obtain ⟨p2, q2⟩ := singlet_indep hs z2
    obtain ⟨p1, q1⟩ := singlet_indep hs z1
    have p1' := (mul_eq_zero.mp p1).resolve_left hrC
    refine ⟨⟨by linear_combination -p1', eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp q1).resolve_left hrC)⟩,
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp p2).resolve_left hrC),
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp q2).resolve_left hrC)⟩
  · rintro ⟨⟨p1, q1⟩, p2, q2⟩
    rw [p1, q1, p2, q2]
    constructor <;> module

end CFT.TwistDirac
