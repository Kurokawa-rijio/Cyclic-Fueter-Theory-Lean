/-
  鍵 K2（XV.21）：球対称な Dirac 場は、質量 m = W/r の 2 次元の Dirac 場になる。

  静的な枠 −dη² + dρ² + r²dΩ²（共形の枠）の質量のない Weyl 方程式 ∂_ηΨ = −D_AΨ（i∂_ηΨ = −iσ·D_AΨ）で
    Ψ = (u ε + v (x̂·σ)ε)/r（u, v は η と ρ の関数）
  とおく。
  1. D_AΨ = ((v_ρ + mv) ε + (u_ρ − mu)(x̂·σ)ε)/r、m = W/r（`DA_reduced`）。
  2. ∂_ηΨ = −D_AΨ ⇔ u_η = −(v_ρ + mv)、v_η = −(u_ρ − mu)（`weyl_iff`）。
  3. 内積 tr((aε + b x̂σε)†(cε + d x̂σε)) = 2(āc + b̄d) は角度によらない（`singlet_inner`）。面積要素 r² sin θ dθdφ と
     1/r² が打ち消し合うので、密度に球面の面積 4π を掛けたものは 8π × 2 次元の密度（`action_reduced`。球面の上の実際の積分は `action_sphere`）。
-/
import CFT.Quantum.TwistDiracPartner
import CFT.Quantum.TwistZeroModes
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace CFT.TwistDirac -- 2 次元への縮約（XV.21、K2）

open Set CFT.FrameDirac CFT.BridgeTwist Topology Filter

/-! ### 1. 作用素の縮約 -/

/-- 補題（中）：一重項の場の微分可能性。仮定：|x| > 0 -/
theorem singlet_diff {f : ℝ → ℂ} {P : ℝ → ℝ} {x : Fin 3 → ℝ} {d : ℝ} {f1 : ℂ} (hs : 0 < nr x) (hP : HasDerivAt P d (nr x))
    (hf : HasDerivAt f f1 (P (nr x))) : DifferentiableAt ℝ (fun y => f (P (nr y)) • e2) x :=
  (radial_partial (h := fun ρ => f ρ • e2) (x := x) hs hP (hf.smul_const e2)).1

/-- 補題（中）：相方の場の微分可能性。仮定：|x| > 0 -/
theorem partner_diff {g : ℝ → ℂ} {P : ℝ → ℝ} {x : Fin 3 → ℝ} {d : ℝ} {g1 : ℂ} (hs : 0 < nr x) (hP : HasDerivAt P d (nr x))
    (hg : HasDerivAt g g1 (P (nr x))) : DifferentiableAt ℝ (fun y => g (P (nr y)) • xe y) x := by
  have e : (fun y => g (P (nr y)) • xe y)
      = fun y => ∑ b, y b • (fun s : ℝ => (s⁻¹ • g (P s)) • gL b e2) (id (nr y)) := by
    funext y
    have k' : ∑ a, (y a / nr y) • gL a e2 = xe y := sum_xhat_mul y eps
    rw [← k', Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    show g (P (nr y)) • (y b / nr y) • gL b e2 = y b • ((nr y)⁻¹ • g (P (nr y))) • gL b e2
    rw [smul_comm, div_eq_mul_inv, mul_smul, smul_assoc]
  rw [e]
  refine DifferentiableAt.sum fun b _ => ?_
  exact (hasFDerivAt_apply b x).differentiableAt.smul (radial_partial (h := fun s : ℝ => (s⁻¹ • g (P s)) • gL b e2) (P := id)
    (x := x) hs (hasDerivAt_id (nr x)) (((hasDerivAt_inv hs.ne').smul (hg.scomp (nr x) hP)).smul_const (gL b e2))).1

/-- 補題（中）：D_A は和を保つ。仮定：x で微分可能 -/
theorem DA_add {r P W : ℝ → ℝ} {ψ φ : (Fin 3 → ℝ) → V2} {x : Fin 3 → ℝ} (h1 : DifferentiableAt ℝ ψ x)
    (h2 : DifferentiableAt ℝ φ x) : DA r P W (fun y => ψ y + φ y) x = DA r P W ψ x + DA r P W φ x := by
  have iso : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (M N : V2), isoR A (M + N) = isoR A M + isoR A N := fun A M N =>
    Matrix.add_mul M N A.transpose
  have s : ∀ a : Fin 3, ∑ b, ∑ k, conn (fr (cf r P)) (cofr (cf r P)) a b k x • gL b (gL k (ψ x + φ x))
      = ∑ b, ∑ k, conn (fr (cf r P)) (cofr (cf r P)) a b k x • gL b (gL k (ψ x))
        + ∑ b, ∑ k, conn (fr (cf r P)) (cofr (cf r P)) a b k x • gL b (gL k (φ x)) := by
    intro a
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, smul_add]
  unfold DA dirac
  rw [fderiv_add h1 h2, add_add_add_comm]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    try beta_reduce
    rw [s a, ContinuousLinearMap.add_apply, ← map_add]
    congr 1
    module
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    try beta_reduce
    rw [iso, smul_add, map_add]

/-- 球対称な場 Ψ = (u ε + v (x̂·σ)ε)/r（定義） -/
noncomputable def sph (r P : ℝ → ℝ) (u v : ℝ → ℂ) (y : Fin 3 → ℝ) : V2 :=
  (((r (P (nr y)))⁻¹ : ℝ) * u (P (nr y)) : ℂ) • e2 + (((r (P (nr y)))⁻¹ : ℝ) * v (P (nr y)) : ℂ) • xe y

/-- 定理（重）：D_AΨ = ((v_ρ + mv) ε + (u_ρ − mu)(x̂·σ)ε)/r、m = W/r。
    仮定：|x| > 0、r(ρ) ≠ 0、dP/ds = r/s、r, u, v は ρ で微分可能 -/
theorem DA_reduced {r P W : ℝ → ℝ} {u v : ℝ → ℂ} {x : Fin 3 → ℝ} {r1 : ℝ} {u1 v1 : ℂ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hu : HasDerivAt u u1 (P (nr x))) (hv : HasDerivAt v v1 (P (nr x))) :
    DA r P W (sph r P u v) x
      = (((r (P (nr x)))⁻¹ : ℝ) * (v1 + ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * v (P (nr x))) : ℂ) • e2
        + (((r (P (nr x)))⁻¹ : ℝ) * (u1 - ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * u (P (nr x))) : ℂ) • xe x := by
  have hi : HasDerivAt (fun ρ => (((r ρ)⁻¹ : ℝ) : ℂ)) ((-r1 / r (P (nr x)) ^ 2 : ℝ) : ℂ) (P (nr x)) := (hr.inv hr0).ofReal_comp
  have hf := hi.mul hu
  have hg := hi.mul hv
  have a := twist_dirac_singlet (W := W) hs hr0 hP hr hf
  have b := twist_dirac_partner (W := W) hs hr0 hP hr hg
  have c : DA r P W (sph r P u v) x = _ := DA_add (singlet_diff hs hP hf) (partner_diff hs hP hg)
  rw [c, a, b, add_comm]
  have hrC : ((r (P (nr x)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  congr 1
  · congr 1
    push_cast
    field_simp
    ring1
  · congr 1
    push_cast
    field_simp
    ring1

/-- 補題（中）：ε と (x̂·σ)ε は一次独立。仮定：|x| > 0 -/
theorem singlet_indep {x : Fin 3 → ℝ} (hs : 0 < nr x) {a b : ℂ} (h : a • e2 + b • xe x = 0) : a = 0 ∧ b = 0 := by
  have x01 : xe x 0 1 = ((x 2 / nr x : ℝ) : ℂ) := by
    show (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps) 0 1 = _
    simp [xs, s1, s2, s3, eps, Matrix.mul_apply, Fin.sum_univ_two]
  have x10 : xe x 1 0 = ((x 2 / nr x : ℝ) : ℂ) := by
    show (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps) 1 0 = _
    simp [xs, s1, s2, s3, eps, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : a * 1 + b * xe x 0 1 = 0 := congrFun (congrFun h 0) 1
  have h10 : a * -1 + b * xe x 1 0 = 0 := congrFun (congrFun h 1) 0
  rw [x01] at h01
  rw [x10] at h10
  have ha : a = 0 := by linear_combination (1 / 2) * h01 - (1 / 2) * h10
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add] at h
  exact (smul_eq_zero.mp h).resolve_right (xe_ne_zero hs)

/-- 定理（重）：質量のない Weyl 方程式 ∂_ηΨ = −D_AΨ（Ψ = (uε + v x̂σε)/r）は、質量 m = W/r の 2 次元の Dirac 方程式
    u_η = −(v_ρ + mv)、v_η = −(u_ρ − mu) と同値。仮定は `DA_reduced` と同じ（η と ρ のそれぞれの微分） -/
theorem weyl_iff {r P W : ℝ → ℝ} {u v : ℝ → ℝ → ℂ} {η : ℝ} {x : Fin 3 → ℝ} {r1 : ℝ} {ut vt u1 v1 : ℂ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hut : HasDerivAt (fun τ => u τ (P (nr x))) ut η) (hvt : HasDerivAt (fun τ => v τ (P (nr x))) vt η)
    (hu : HasDerivAt (u η) u1 (P (nr x))) (hv : HasDerivAt (v η) v1 (P (nr x))) :
    HasDerivAt (fun τ => sph r P (u τ) (v τ) x) (-DA r P W (sph r P (u η) (v η)) x) η ↔
      ut = -(v1 + ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * v η (P (nr x))) ∧
        vt = -(u1 - ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * u η (P (nr x))) := by
  have hrC : (((r (P (nr x)))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0)
  have T : HasDerivAt (fun τ => sph r P (u τ) (v τ) x)
      ((((r (P (nr x)))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P (nr x)))⁻¹ : ℝ) * vt : ℂ) • xe x) η :=
    ((hut.const_mul (((r (P (nr x)))⁻¹ : ℝ) : ℂ)).smul_const e2).add
      ((hvt.const_mul (((r (P (nr x)))⁻¹ : ℝ) : ℂ)).smul_const (xe x))
  rw [DA_reduced (W := W) hs hr0 hP hr hu hv]
  generalize ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) = m
  generalize (((r (P (nr x)))⁻¹ : ℝ) : ℂ) = i at hrC T ⊢
  constructor
  · intro h
    have k := T.unique h
    have z : (i * (ut + (v1 + m * v η (P (nr x))))) • e2 + (i * (vt + (u1 - m * u η (P (nr x))))) • xe x = 0 := by
      have k0 := sub_eq_zero.mpr k
      rw [← k0]
      module
    obtain ⟨z1, z2⟩ := singlet_indep hs z
    exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z1).resolve_left hrC),
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z2).resolve_left hrC)⟩
  · rintro ⟨h1, h2⟩
    refine T.congr_deriv ?_
    rw [h1, h2]
    module

/-! ### 2. 作用の縮約 -/

/-- 内積 tr(M†N) = Σ_ij conj(M_ij) N_ij（定義） -/
noncomputable def trIn (M N : V2) : ℂ := ∑ i, ∑ j, (starRingEnd ℂ) (M i j) * N i j

/-- 定理（中）：tr((aε + b x̂σε)†(cε + d x̂σε)) = 2(āc + b̄d)。角度によらない。仮定：|x| > 0 -/
theorem singlet_inner {x : Fin 3 → ℝ} (hs : 0 < nr x) (a b c d : ℂ) :
    trIn (a • e2 + b • xe x) (c • e2 + d • xe x) = 2 * ((starRingEnd ℂ) a * c + (starRingEnd ℂ) b * d) := by
  have hq : (x 0 / nr x) ^ 2 + (x 1 / nr x) ^ 2 + (x 2 / nr x) ^ 2 = 1 := by
    have hq : nr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (rr_nonneg x)
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hq, div_self (pow_ne_zero 2 hs.ne')]
  have hqC : ((x 0 / nr x : ℝ) : ℂ) ^ 2 + ((x 1 / nr x : ℝ) : ℂ) ^ 2 + ((x 2 / nr x : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hq
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have x00 : xe x 0 0 = -(((x 0 / nr x : ℝ) : ℂ) - Complex.I * ((x 1 / nr x : ℝ) : ℂ)) := by
    show (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps) 0 0 = _
    simp [xs, s1, s2, s3, eps, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have x01 : xe x 0 1 = ((x 2 / nr x : ℝ) : ℂ) := by
    show (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps) 0 1 = _
    simp [xs, s1, s2, s3, eps, Matrix.mul_apply, Fin.sum_univ_two]
  have x10 : xe x 1 0 = ((x 2 / nr x : ℝ) : ℂ) := by
    show (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps) 1 0 = _
    simp [xs, s1, s2, s3, eps, Matrix.mul_apply, Fin.sum_univ_two]
  have x11 : xe x 1 1 = ((x 0 / nr x : ℝ) : ℂ) + Complex.I * ((x 1 / nr x : ℝ) : ℂ) := by
    show (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps) 1 1 = _
    simp [xs, s1, s2, s3, eps, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have m00 : ∀ p q : ℂ, (p • e2 + q • xe x) 0 0 = p * 0 + q * xe x 0 0 := fun p q => rfl
  have m01 : ∀ p q : ℂ, (p • e2 + q • xe x) 0 1 = p * 1 + q * xe x 0 1 := fun p q => rfl
  have m10 : ∀ p q : ℂ, (p • e2 + q • xe x) 1 0 = p * -1 + q * xe x 1 0 := fun p q => rfl
  have m11 : ∀ p q : ℂ, (p • e2 + q • xe x) 1 1 = p * 0 + q * xe x 1 1 := fun p q => rfl
  unfold trIn
  simp only [Fin.sum_univ_two, m00, m01, m10, m11, x00, x01, x10, x11, map_add, map_mul, map_neg, map_sub, map_one, map_zero,
    Complex.conj_ofReal, Complex.conj_I]
  linear_combination (2 * (starRingEnd ℂ) b * d) * hqC - (2 * (starRingEnd ℂ) b * d * ((x 1 / nr x : ℝ) : ℂ) ^ 2) * hI

/-- 定理（重）：作用の縮約。Ψ = (uε + v x̂σε)/r、∂_ηΨ = (u_ηε + v_η x̂σε)/r のとき、一つのカイラリティの密度
    r² tr(Ψ†(i∂_ηΨ + iD_AΨ)) は角度によらず、球面で積分すると
    8π[ū i(u_η + v_ρ + mv) + v̄ i(v_η + u_ρ − mu)]：質量 m = W/r の 2 次元の Dirac 場の作用（全体の係数 8π） -/
theorem action_reduced {r P W : ℝ → ℝ} {u v : ℝ → ℂ} {x : Fin 3 → ℝ} {r1 : ℝ} {ut vt u1 v1 : ℂ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hu : HasDerivAt u u1 (P (nr x))) (hv : HasDerivAt v v1 (P (nr x))) :
    ((4 * Real.pi * r (P (nr x)) ^ 2 : ℝ) : ℂ) * trIn (sph r P u v x)
        (Complex.I • ((((r (P (nr x)))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P (nr x)))⁻¹ : ℝ) * vt : ℂ) • xe x)
          + Complex.I • DA r P W (sph r P u v) x)
      = ((8 * Real.pi : ℝ) : ℂ) *
        ((starRingEnd ℂ) (u (P (nr x))) * (Complex.I * (ut + v1 + ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * v (P (nr x))))
          + (starRingEnd ℂ) (v (P (nr x))) * (Complex.I * (vt + u1 - ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * u (P (nr x))))) := by
  rw [DA_reduced (W := W) hs hr0 hP hr hu hv]
  have hi : ((r (P (nr x)) : ℝ) : ℂ) * (((r (P (nr x)))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr0, Complex.ofReal_one]
  have e : ∀ A B C D : ℂ, Complex.I • (A • e2 + B • xe x) + Complex.I • (C • e2 + D • xe x)
      = (Complex.I * (A + C)) • e2 + (Complex.I * (B + D)) • xe x := fun A B C D => by module
  rw [e]
  unfold sph
  rw [singlet_inner hs, map_mul, map_mul, Complex.conj_ofReal]
  generalize ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) = m
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize (((r (P (nr x)))⁻¹ : ℝ) : ℂ) = i at hi ⊢
  generalize ((r (P (nr x)) : ℝ) : ℂ) = R at hi ⊢
  push_cast
  linear_combination (8 * (Real.pi : ℂ) * ((starRingEnd ℂ) (u (P (nr x))) * (Complex.I * (ut + v1 + m * v (P (nr x))))
    + (starRingEnd ℂ) (v (P (nr x))) * (Complex.I * (vt + u1 - m * u (P (nr x)))))) * (R * i + 1) * hi

/-- 計算（軽）：単位球面の面積 ∫₀^π∫₀^{2π} sin θ dφdθ = 4π（上の係数の 4π） -/
theorem sphere_area : ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 4 * Real.pi := by
  have h : ∀ θ : ℝ, ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 2 * Real.pi * Real.sin θ := fun θ => by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  ring1

end CFT.TwistDirac
