/-
  Q5: ボルンの規則（確率 = 内積の絶対値の2乗）を状態空間の幾何から（2026-11-24）

  命題帳 Q5: 確率が |⟨ψ|φ⟩|² で与えられることを、状態空間の幾何
  （Q4 の Fubini–Study 計量・遷移確率の一意性、Gleason 型の議論）から導く、
  あるいは幾何と整合する唯一の割り当てであることを示す。難項目。

  この草稿で届いた範囲（正直な切り分け）:
  (a) 有限次元 ℂⁿ（一般の n）で、割り当て P(ψ,φ) = |⟨ψ|φ⟩|² が確率の公理を
      満たすこと: 非負性、対称性、単位ベクトル同士で P(ψ,ψ) = 1、直交すれば 0、
      標準基底への和が 1（= 単位ベクトルの成分の二乗和）。
  (b) ℂ² での幾何的特徴付け:
      * Cauchy–Schwarz を Lagrange 恒等式で証明し 0 ≤ P ≤ 1 を得る。
      * 直交補空間 φ⊥ = (−φ̄₁, φ̄₀) への確率との和が 1（完全性）。
      * FS 距離 d(ψ,φ) = arccos |⟨ψ|φ⟩| を置くと P = cos²(d)。つまり P は
        FS 距離だけの関数であり、同一状態で d = 0、直交状態で d = π/2。
      * 冪の割り当て P^k（k : ℕ）が完全性（基底への和 = 1）を満たすのは
        k = 1 のときに限る（t = 1/2 の具体例で強制される）。これが
        「幾何と整合する唯一の割り当て」の ℂ² での具体形。
  届かなかった部分:
  * Gleason の定理本体（dim ≥ 3 で frame function が二次形式になること）は
    範囲外。ここでは標準基底と ℂ² の直交補空間での和だけを扱った。
  * 一般の ℂⁿ（n ≥ 3）での直交基底全体に対する完全性と一意性、
    Bloch 球パラメトライズ経由の「FS 距離だけの関数 ⇒ cos²」の一般論は未着手。
  * Q4 の量子計量（RealFormsQuantumMetric の g^Q）との接続は、FS 距離を
    arccos |⟨ψ|φ⟩| と置く定義経由のみで、g^Q の積分としての FS 距離の
    再構成はしていない。

  sympy による照合: ℂ² の Lagrange 恒等式
  |⟨ψ|φ⟩|² + |det(ψ,φ)|² = ‖ψ‖²‖φ‖²（実成分展開で恒等式を確認。
  det は共役なしの ψ₀φ₁ − ψ₁φ₀ でなければならず、共役付きの交差項では
  余分な項 4·Im 系のずれが出ることを確認した）、Bloch 球パラメトライズで
  |⟨ψ|φ⟩|² = (1 + n·m)/2（数値照合）、t = 1/2 で t^k + (1−t)^k = 1 となるのは
  k = 1 のみ（k = 0,2,3,4,5 で 2, 1/2, 1/4, 1/8, 1/16）。
-/
import CFT.Foundations.RealFormsQuantumMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace CFT.Q5

open Complex Finset
open scoped ComplexConjugate

/-- 有限次元内積 ⟨ψ|φ⟩ = Σᵢ ψ̄ᵢ φᵢ（ℂⁿ、n は任意） -/
noncomputable def innC {n : ℕ} (ψ φ : Fin n → ℂ) : ℂ :=
  ∑ i, conj (ψ i) * φ i

/-- ボルン確率 P(ψ,φ) = |⟨ψ|φ⟩|² -/
noncomputable def bornProb {n : ℕ} (ψ φ : Fin n → ℂ) : ℝ :=
  Complex.normSq (innC ψ φ)

/-- 単位ベクトル（成分の二乗和 = 1） -/
def IsUnitVec {n : ℕ} (ψ : Fin n → ℂ) : Prop :=
  ∑ i, Complex.normSq (ψ i) = 1

/-! ### (a) 一般の ℂⁿ: ボルン割り当ては確率の公理を満たす -/

/-- ⟨ψ|ψ⟩ は実数で、成分の二乗和に等しい -/
theorem innC_self_ofReal {n : ℕ} (ψ : Fin n → ℂ) :
    innC ψ ψ = ((∑ i, Complex.normSq (ψ i) : ℝ) : ℂ) := by
  have h : ∀ i : Fin n, conj (ψ i) * ψ i = ((Complex.normSq (ψ i) : ℝ) : ℂ) := by
    intro i
    rw [mul_comm]
    exact Complex.mul_conj (ψ i)
  rw [innC, Finset.sum_congr rfl (fun i _ => h i), ← Complex.ofReal_sum]

/-- 確率は非負 -/
theorem bornProb_nonneg {n : ℕ} (ψ φ : Fin n → ℂ) : 0 ≤ bornProb ψ φ :=
  Complex.normSq_nonneg _

/-- 内積の共役対称性: ⟨φ|ψ⟩ = ⟨ψ|φ⟩ の共役 -/
theorem innC_conj_symm {n : ℕ} (ψ φ : Fin n → ℂ) :
    innC φ ψ = conj (innC ψ φ) := by
  rw [innC, innC, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- 確率は対称: P(ψ,φ) = P(φ,ψ) -/
theorem bornProb_comm {n : ℕ} (ψ φ : Fin n → ℂ) :
    bornProb ψ φ = bornProb φ ψ := by
  rw [bornProb, bornProb, innC_conj_symm, Complex.normSq_conj]

/-- 単位ベクトル自身への確率は 1 -/
theorem bornProb_self_of_unit {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) :
    bornProb ψ ψ = 1 := by
  rw [bornProb, innC_self_ofReal, hψ]
  simp

/-- 直交すれば確率は 0 -/
theorem bornProb_eq_zero_of_orth {n : ℕ} (ψ φ : Fin n → ℂ)
    (h : innC ψ φ = 0) : bornProb ψ φ = 0 := by
  rw [bornProb, h]
  simp

/-- 標準基底ベクトル eᵢ への確率 = 成分の二乗 |ψᵢ|² -/
theorem bornProb_std_basis {n : ℕ} (ψ : Fin n → ℂ) (i : Fin n) :
    bornProb ψ (Pi.single i 1) = Complex.normSq (ψ i) := by
  rw [bornProb, innC, Finset.sum_eq_single i]
  · simp [Complex.normSq_conj]
  · intro j _ hji
    simp [Pi.single_apply, hji]
  · simp

/-- 標準基底への確率の和は 1（完全性、一般の ℂⁿ・標準基底） -/
theorem sum_bornProb_std_basis {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) :
    ∑ i, bornProb ψ (Pi.single i 1) = 1 := by
  rw [Finset.sum_congr rfl (fun i _ => bornProb_std_basis ψ i)]
  exact hψ

/-! ### (b) ℂ²: Lagrange 恒等式・完全性・FS 距離・冪の一意性 -/

/-- 行列式 det(ψ,φ) = ψ₀φ₁ − ψ₁φ₀（共役なし。これが直交方向への振幅） -/
noncomputable def det2 (ψ φ : Fin 2 → ℂ) : ℂ :=
  ψ 0 * φ 1 - ψ 1 * φ 0

/-- 直交補空間: φ⊥ = (−φ̄₁, φ̄₀) -/
noncomputable def perp2 (φ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-conj (φ 1), conj (φ 0)]

/-- Lagrange 恒等式: |⟨ψ|φ⟩|² + |det(ψ,φ)|² = ‖ψ‖² ‖φ‖² -/
theorem lagrange_fin2 (ψ φ : Fin 2 → ℂ) :
    Complex.normSq (innC ψ φ) + Complex.normSq (det2 ψ φ)
      = (∑ i, Complex.normSq (ψ i)) * (∑ i, Complex.normSq (φ i)) := by
  simp only [innC, det2, Fin.sum_univ_two, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Cauchy–Schwarz（ℂ²、単位ベクトル）: ボルン確率は 1 以下 -/
theorem bornProb_le_one_fin2 (ψ φ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    bornProb ψ φ ≤ 1 := by
  have h := lagrange_fin2 ψ φ
  rw [hψ, hφ, mul_one] at h
  have hdet : 0 ≤ Complex.normSq (det2 ψ φ) := Complex.normSq_nonneg _
  unfold bornProb
  linarith

/-- φ⊥ も単位ベクトル -/
theorem perp2_unit (φ : Fin 2 → ℂ) (hφ : IsUnitVec φ) : IsUnitVec (perp2 φ) := by
  have h : (∑ i, Complex.normSq ((perp2 φ) i))
      = Complex.normSq (φ 0) + Complex.normSq (φ 1) := by
    simp [perp2, Fin.sum_univ_two, Complex.normSq_neg, Complex.normSq_conj, add_comm]
  rw [IsUnitVec, h]
  have hφ' : Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1 := by
    have := hφ
    rwa [IsUnitVec, Fin.sum_univ_two] at this
  exact hφ'

/-- φ と φ⊥ は直交する -/
theorem innC_perp2_self (φ : Fin 2 → ℂ) : innC φ (perp2 φ) = 0 := by
  simp only [innC, perp2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, map_neg]
  ring

/-- φ⊥ への振幅は det の共役（符号除く）: ⟨ψ|φ⊥⟩ = −det(ψ,φ) の共役 -/
theorem innC_perp2_eq (ψ φ : Fin 2 → ℂ) :
    innC ψ (perp2 φ) = -conj (det2 ψ φ) := by
  simp [innC, perp2, det2, Fin.sum_univ_two, map_sub, map_mul]
  ring

/-- φ⊥ への確率 = |det(ψ,φ)|² -/
theorem bornProb_perp2_eq_det (ψ φ : Fin 2 → ℂ) :
    bornProb ψ (perp2 φ) = Complex.normSq (det2 ψ φ) := by
  rw [bornProb, innC_perp2_eq]
  simp [Complex.normSq_neg, Complex.normSq_conj]

/-- 完全性（ℂ²）: 任意の単位 φ に対し P(ψ,φ) + P(ψ,φ⊥) = 1 -/
theorem bornProb_add_perp2 (ψ φ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    bornProb ψ φ + bornProb ψ (perp2 φ) = 1 := by
  have h := lagrange_fin2 ψ φ
  rw [hψ, hφ, mul_one] at h
  rw [bornProb_perp2_eq_det]
  unfold bornProb
  linarith

/-- Fubini–Study 距離（ℂ²）: d(ψ,φ) = arccos |⟨ψ|φ⟩| -/
noncomputable def fsDist (ψ φ : Fin 2 → ℂ) : ℝ :=
  Real.arccos (Complex.abs (innC ψ φ))

/-- 単位ベクトル同士では |⟨ψ|φ⟩| ≤ 1（FS 距離が定義できる範囲） -/
theorem abs_innC_le_one_fin2 (ψ φ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    Complex.abs (innC ψ φ) ≤ 1 := by
  have h := bornProb_le_one_fin2 ψ φ hψ hφ
  unfold bornProb at h
  rw [Complex.abs_apply]
  calc (Complex.normSq (innC ψ φ)).sqrt ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
    _ = 1 := Real.sqrt_one

/-- ボルン規則 = FS 距離の cos²: P(ψ,φ) = cos²(d(ψ,φ)) -/
theorem bornProb_eq_cos_sq_fsDist (ψ φ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    bornProb ψ φ = Real.cos (fsDist ψ φ) ^ 2 := by
  have hle := abs_innC_le_one_fin2 ψ φ hψ hφ
  have hnn : 0 ≤ Complex.abs (innC ψ φ) := by
    rw [Complex.abs_apply]; exact Real.sqrt_nonneg _
  rw [fsDist, Real.cos_arccos (by linarith) hle, Complex.sq_abs]
  rfl

/-- 同一状態との FS 距離は 0 -/
theorem fsDist_self (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) : fsDist ψ ψ = 0 := by
  have h : innC ψ ψ = 1 := by
    rw [innC_self_ofReal, hψ]
    simp
  rw [fsDist, h]
  simp

/-- 直交状態との FS 距離は π/2 -/
theorem fsDist_of_orth (ψ φ : Fin 2 → ℂ) (h : innC ψ φ = 0) :
    fsDist ψ φ = Real.pi / 2 := by
  rw [fsDist, h]
  simp [Real.arccos_zero]

/-! ### 冪の割り当ての一意性: 完全性を満たす冪は k = 1 のみ -/

/-- t = 1/2 の例: ψ = (1,0)、φ = (1/√2, 1/√2) は単位ベクトルで確率は 1/2 -/
theorem half_example_unit :
    IsUnitVec (![(1 : ℂ), 0] : Fin 2 → ℂ) ∧
    IsUnitVec (![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] : Fin 2 → ℂ) := by
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · simp [IsUnitVec, Fin.sum_univ_two, Complex.normSq_apply]
  · simp only [IsUnitVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Complex.normSq_ofReal]
    linarith

/-- t = 1/2 の例での確率: P = 1/2 かつ P⊥ = 1/2 -/
theorem half_example_prob :
    bornProb (![(1 : ℂ), 0] : Fin 2 → ℂ)
        (![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] : Fin 2 → ℂ) = 1 / 2 ∧
    bornProb (![(1 : ℂ), 0] : Fin 2 → ℂ)
        (perp2 (![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] : Fin 2 → ℂ))
        = 1 / 2 := by
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · simp only [bornProb, innC, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Complex.normSq_ofReal]
    simp [hs2]
  · simp only [bornProb, innC, perp2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Complex.normSq_neg, Complex.normSq_ofReal, Complex.conj_ofReal]
    simp [hs2]

/-- 実数側の核: (1/2)^k + (1/2)^k = 1 なら k = 1 -/
theorem half_pow_eq_one_imp (k : ℕ) (h : (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k = 1) : k = 1 := by
  rcases k with _ | _ | k
  · simp at h
  · rfl
  · exfalso
    have hle : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 2 k)
    norm_num at hle
    nlinarith

/-- 一意性（ℂ²、冪の割り当て）: 完全性 P^k(ψ,φ) + P^k(ψ,φ⊥) = 1 が
    全ての単位 ψ, φ で成り立つ冪 k は k = 1 のみ。
    つまり指数 1、すなわちボルンの二乗規則が強制される -/
theorem pow_assignment_unique (k : ℕ)
    (h : ∀ ψ φ : Fin 2 → ℂ, IsUnitVec ψ → IsUnitVec φ →
      (bornProb ψ φ) ^ k + (bornProb ψ (perp2 φ)) ^ k = 1) : k = 1 := by
  obtain ⟨hu1, hu2⟩ := half_example_unit
  obtain ⟨hp1, hp2⟩ := half_example_prob
  have h2 := h _ _ hu1 hu2
  rw [hp1, hp2] at h2
  exact half_pow_eq_one_imp k h2

end CFT.Q5
