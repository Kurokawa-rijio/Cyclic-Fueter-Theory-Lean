import Mathlib
import CFT.Spherical.EinsteinTensorSphericalMetrics

/-!
# 三角関数の体と、可換な四つの微分

球対称な計量の定理は、可換な微分 d₀, …, d₃ をもつ体の上で書かれている（`CFT.S4.SphD`）。滑らかな関数の環は体で
ないので、仮定をみたす体の実例をつくる。K は E_j = e^{i x_j}（j = 0, …, 3）の複素係数の有理関数の体、
d_j は d_j E_j = i E_j、d_j E_k = 0（k ≠ j）で決まる微分である。cos x_j、sin x_j は K の元で、
帽子 Ω = cos η、R = Ω sin χ と、首 R = 1、A = cos t が K の中で書ける。
-/

open MvPolynomial

namespace CFT.TrigField

/-- E₀, …, E₃ の多項式環（定義） -/
abbrev P := MvPolynomial (Fin 4) ℂ

/-! K は P の分数体 -/
variable (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]

/-! ### 微分を分数体に延ばす -/

/-- a ↦ a + ε δa（定義） -/
noncomputable def phi (δ : Derivation ℂ P P) : P →+* TrivSqZeroExt K K where
  toFun a := TrivSqZeroExt.inl (algebraMap P K a) + TrivSqZeroExt.inr (algebraMap P K (δ a))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      rw [Algebra.smul_def, Algebra.smul_def]; ring
  map_add' a b := by
    ext
    · simp
    · simp
      rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem phi_fst (δ : Derivation ℂ P P) (a : P) : (phi K δ a).fst = algebraMap P K a := by
  simp [phi]

theorem phi_snd (δ : Derivation ℂ P P) (a : P) : (phi K δ a).snd = algebraMap P K (δ a) := by
  simp [phi]
  rw [Algebra.smul_def, mul_one]

theorem phi_unit (δ : Derivation ℂ P P) (y : nonZeroDivisors P) : IsUnit (phi K δ y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, phi_fst K]
  exact IsLocalization.map_units K y

/-- 分数体からの環準同型 x ↦ x + ε Dx（定義） -/
noncomputable def Phi (δ : Derivation ℂ P P) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors P) (phi_unit K δ)

theorem Phi_map (δ : Derivation ℂ P P) (a : P) : Phi K δ (algebraMap P K a) = phi K δ a :=
  IsLocalization.lift_eq _ a

/-- 第一成分をとる環準同型（定義） -/
def fstR : TrivSqZeroExt K K →+* K where
  toFun x := x.fst
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

theorem Phi_fst (δ : Derivation ℂ P P) (x : K) : (Phi K δ x).fst = x := by
  have h : (fstR K).comp (Phi K δ) = RingHom.id K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors P) ?_
    refine RingHom.ext fun a => ?_
    show (Phi K δ (algebraMap P K a)).fst = algebraMap P K a
    rw [Phi_map K, phi_fst K]
  exact RingHom.congr_fun h x

/-- 分数体の微分（定義） -/
noncomputable def ext (δ : Derivation ℂ P P) : Derivation ℤ K K :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => (Phi K δ x).snd
      map_zero' := by simp
      map_add' := by intro x y; simp }) (by
    intro a b
    show (Phi K δ (a * b)).snd = a • (Phi K δ b).snd + b • (Phi K δ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, Phi_fst K, Phi_fst K, op_smul_eq_smul])

theorem ext_map (δ : Derivation ℂ P P) (a : P) : ext K δ (algebraMap P K a) = algebraMap P K (δ a) := by
  show (Phi K δ (algebraMap P K a)).snd = _
  rw [Phi_map K, phi_snd K]

/-- 補題（中）：多項式の上で 0 になる微分は 0 -/
theorem eq_zero_of_map (D : Derivation ℤ K K) (h : ∀ a : P, D (algebraMap P K a) = 0) (x : K) : D x = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P) x
  have hb0 : algebraMap P K b ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  have e : algebraMap P K a / algebraMap P K b * algebraMap P K b = algebraMap P K a :=
    div_mul_cancel₀ _ hb0
  have := congrArg D e
  rw [Derivation.leibniz, h, h, smul_zero, zero_add, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hb0

/-! ### 四つの微分 -/

/-- d_j E_j = i E_j、d_j E_k = 0（定義） -/
noncomputable def del (j : Fin 4) : Derivation ℂ P P :=
  mkDerivation ℂ fun k => if k = j then C Complex.I * X k else 0

theorem del_X (j k : Fin 4) : del j (X k) = if k = j then C Complex.I * X k else 0 :=
  mkDerivation_X ℂ _ k

theorem del_C (j : Fin 4) (c : ℂ) : del j (C c) = 0 := derivation_C _ c

theorem del_comm (i j : Fin 4) (a : P) : del i (del j a) = del j (del i a) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have h : ⁅del i, del j⁆ = 0 := by
    refine derivation_ext fun k => ?_
    rw [Derivation.commutator_apply, del_X, del_X]
    by_cases hi : k = i
    · have hj : k ≠ j := fun h => hij (hi.symm.trans h)
      rw [if_neg hj, if_pos hi, map_zero, Derivation.leibniz, del_C, del_X, if_neg hj]
      simp
    · by_cases hj : k = j
      · rw [if_pos hj, if_neg hi, map_zero, Derivation.leibniz, del_C, del_X, if_neg hi]
        simp
      · rw [if_neg hj, if_neg hi]
        simp
  have := DFunLike.congr_fun h a
  rw [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

/-- K の四つの微分（定義） -/
noncomputable def d (j : Fin 4) : Derivation ℤ K K := ext K (del j)

theorem d_comm (i j : Fin 4) (f : K) : d K i (d K j f) = d K j (d K i f) := by
  have h := eq_zero_of_map K ⁅d K i, d K j⁆ (fun a => by
    rw [Derivation.commutator_apply, d, d, ext_map K, ext_map K, ext_map K, ext_map K, del_comm, sub_self]) f
  rw [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

/-- 定数（定義） -/
noncomputable def cst : ℂ →+* K := (algebraMap P K).comp C

/-- E_j（定義） -/
noncomputable def E (j : Fin 4) : K := algebraMap P K (X j)

theorem E_ne (j : Fin 4) : E K j ≠ 0 := by
  simpa [E] using X_ne_zero (R := ℂ) j

theorem d_cst (j : Fin 4) (c : ℂ) : d K j (cst K c) = 0 := by
  show ext K (del j) (algebraMap P K (C c)) = 0
  rw [ext_map K, del_C, map_zero]

theorem d_E (j k : Fin 4) : d K j (E K k) = if k = j then cst K Complex.I * E K k else 0 := by
  show ext K (del j) (algebraMap P K (X k)) = _
  rw [ext_map K, del_X]
  split_ifs
  · rw [map_mul]; rfl
  · exact map_zero _

/-- cos x_k、sin x_k（定義） -/
noncomputable def co (k : Fin 4) : K := cst K (1 / 2) * (E K k + (E K k)⁻¹)
noncomputable def si (k : Fin 4) : K := cst K (-Complex.I / 2) * (E K k - (E K k)⁻¹)

theorem d_Einv (j k : Fin 4) : d K j (E K k)⁻¹ = if k = j then -(cst K Complex.I * (E K k)⁻¹) else 0 := by
  rw [Derivation.leibniz_inv, d_E K]
  split_ifs
  · have := E_ne K k
    rw [smul_eq_mul]
    field_simp <;> ring
  · simp

theorem d_co (j k : Fin 4) : d K j (co K k) = if k = j then -si K k else 0 := by
  rw [co, Derivation.leibniz, d_cst K, map_add, d_E K, d_Einv K, smul_zero, add_zero, smul_eq_mul]
  split_ifs
  · have h : cst K (-Complex.I / 2) = -(cst K (1 / 2) * cst K Complex.I) := by
      rw [← map_mul, ← map_neg]; congr 1; ring
    rw [si, h]; ring
  · simp

theorem d_si (j k : Fin 4) : d K j (si K k) = if k = j then co K k else 0 := by
  rw [si, Derivation.leibniz, d_cst K, map_sub, d_E K, d_Einv K, smul_zero, add_zero, smul_eq_mul]
  split_ifs
  · have h : cst K (1 / 2) = cst K (-Complex.I / 2) * cst K Complex.I := by
      rw [← map_mul]; congr 1
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    rw [co, h]; ring
  · simp

theorem si_sq_add_co_sq (k : Fin 4) : si K k ^ 2 + co K k ^ 2 = 1 := by
  have h1 : cst K (-Complex.I / 2) ^ 2 = -cst K (1 / 4) := by
    rw [← map_pow, ← map_neg]; congr 1
    linear_combination (1 / 4 : ℂ) * Complex.I_mul_I
  have h2 : cst K (1 / 2) ^ 2 = cst K (1 / 4) := by rw [← map_pow]; congr 1; norm_num
  have h3 : cst K (1 / 4) * 4 = 1 := by
    rw [show (4 : K) = cst K 4 from (map_ofNat (cst K) 4).symm, ← map_mul, ← map_one (cst K)]; congr 1; norm_num
  have hE : E K k * (E K k)⁻¹ = 1 := mul_inv_cancel₀ (E_ne K k)
  rw [si, co, mul_pow, mul_pow, h1, h2]
  linear_combination h3 + 4 * cst K (1 / 4) * hE

theorem si_ne (k : Fin 4) : si K k ≠ 0 := by
  intro h
  have h1 := d_si K k k
  rw [h, map_zero, if_pos rfl] at h1
  have h2 := si_sq_add_co_sq K k
  rw [h, ← h1] at h2
  simp at h2

theorem co_ne (k : Fin 4) : co K k ≠ 0 := by
  intro h
  have h1 := d_co K k k
  rw [h, map_zero, if_pos rfl] at h1
  have h2 := si_sq_add_co_sq K k
  rw [h, neg_eq_zero.mp h1.symm] at h2
  simp at h2

theorem charZeroK : CharZero K := charZero_of_injective_ringHom (cst K).injective

/-! ### 帽子と首 -/

/-- 定理（中）：帽子 N = A = cos η、R = cos η sin χ は `SphD` をみたす（x₀ = η、x₁ = χ、x₂ = θ） -/
theorem cap_sphD : CFT.S4.SphD (d K) (co K 0) (co K 0) (co K 0 * si K 1) (si K 2) (co K 2) := by
  constructor
  case hN => exact co_ne K 0
  case hA => exact co_ne K 0
  case hR => exact mul_ne_zero (co_ne K 0) (si_ne K 1)
  case hs => exact si_ne K 2
  case comm => exact d_comm K
  all_goals simp [d_co K, d_si K, Derivation.leibniz]

/-- 定理（中）：首 N = 1、A = cos t、R = 1 は `SphD` をみたす（x₀ = t、x₁ = z、x₂ = θ） -/
theorem neck_sphD : CFT.S4.SphD (d K) 1 (co K 0) 1 (si K 2) (co K 2) := by
  constructor
  case hN => exact one_ne_zero
  case hA => exact co_ne K 0
  case hR => exact one_ne_zero
  case hs => exact si_ne K 2
  case comm => exact d_comm K
  all_goals simp [d_co K, d_si K, Derivation.leibniz]

end CFT.TrigField
