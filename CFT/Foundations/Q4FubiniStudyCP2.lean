/-
  Q4 第4段: CP² の Fubini–Study 計量テンソル(アフィン座標、2×2 行列表示)
  (2026-11-25、qg-propositions-25min 00:56 の回)

  命題帳 Q4 の残り「一般 CPⁿ」のうち、n = 2 の場合(CP²、ℂ³ の射影空間)を
  第2段の非正規化切断による量子幾何テンソル表示で形式化する。
  アフィン切断 w(z) = (1, z₀, z₁) : ℂ² → ℂ³ に対し、第2段と同じ表示
    Q(u, v) = (⟨u|v⟩⟨w|w⟩ − ⟨u|w⟩⟨w|v⟩) / ⟨w|w⟩²
  (u, v は w の微分ベクトル)を `qgtPair3` として置き、その成分を計算する。
  S(z) = 1 + |z₀|² + |z₁|² とおく。

  ## 主結果
  - `qgt3_00`, `qgt3_11`: Q₀₀ = (1+|z₁|²)/S²、Q₁₁ = (1+|z₀|²)/S²。
  - `qgt3_01`, `qgt3_10`: Q₀₁ = −z₀z̄₁/S²、Q₁₀ = −z₁z̄₀/S²。
  - `qgt3_zzbar0`, `qgt3_zzbar1`: Q_{z z̄} = 0(正則切断の帰結)。
  - `qgt3_hermitian_01`: Q₁₀ = Q̄₀₁(エルミート性)。
  - `qgt3_det`: det Q = 1/S³(> 0)。`qgt3_trace`: tr Q = (2+|z₀|²+|z₁|²)/S²。
    すなわち Q は正定値の 2×2 エルミート行列で、CP² の FS 計量テンソル。
  - `qgt3_re_00`, `qgt3_re_11`: Re Q の対角成分 = FS 計量の成分。
  - `qgt3_reduce_00`, `qgt3_reduce_01`: z₁ = 0 では Q₀₀ = fsCoeff z₀、
    Q₀₁ = 0。すなわち CP¹ の場合(Q4-1/Q4-2)に帰着する。

  ## 検証
  全成分・行列式・トレース・CP¹ への帰着は sympy で照合済み
  (`/tmp/q4_4_sympy.py`: Q₀₀・Q₁₁・Q₀₁・Q₁₀ の差 0、det − 1/S³ = 0、
  tr − (2+|z₀|²+|z₁|²)/S² = 0、z₁ = 0 での Q₀₀ − 1/(1+|z₀|²)² = 0、
  乱数 3 組での det の数値一致)。

  ## 残り
  - 一般の CPⁿ(n ≥ 3): 本段の 2 変数の計算を n 変数に一般化する段が要る。
    Gram 行列式のランク論法は本段では使っていない。
  - 測地線方程式の CP² 版、距離の三角不等式の CP² 版。
  - Gleason の定理は OPEN のまま(Q5 の領分)。
-/
import CFT.Foundations.Q4QuantumGeometricTensor

namespace CFT.Q4

/-! ### Q4-4a ℂ³ の内積・ノルムとアフィン切断 -/

/-- ℂ³ の内積 ⟨ψ|φ⟩ = ψ̄₀φ₀ + ψ̄₁φ₁ + ψ̄₂φ₂ -/
def ip3 (ψ φ : Fin 3 → ℂ) : ℂ :=
  star (ψ 0) * φ 0 + star (ψ 1) * φ 1 + star (ψ 2) * φ 2

/-- ノルム二乗 ‖ψ‖² = |ψ₀|² + |ψ₁|² + |ψ₂|² -/
def normSq3 (ψ : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (ψ 0) + Complex.normSq (ψ 1) + Complex.normSq (ψ 2)

/-- アフィン切断 w(z) = (1, z₀, z₁) : ℂ² → ℂ³ -/
def w3 (z : Fin 2 → ℂ) : Fin 3 → ℂ := ![1, z 0, z 1]

/-- S(z) = 1 + |z₀|² + |z₁|² = ‖w(z)‖² -/
noncomputable def cp2S (z : Fin 2 → ℂ) : ℝ :=
  1 + Complex.normSq (z 0) + Complex.normSq (z 1)

/-- w(z) = (1, z₀, z₁) の z₀ 微分 ∂_{z₀} w = (0, 1, 0) -/
def dw3Dz0 : Fin 3 → ℂ := ![0, 1, 0]

/-- w(z) = (1, z₀, z₁) の z₁ 微分 ∂_{z₁} w = (0, 0, 1) -/
def dw3Dz1 : Fin 3 → ℂ := ![0, 0, 1]

/-- w(z) の z̄ 微分 ∂_{z̄} w = (0, 0, 0)(w は正則関数) -/
def dw3Dzb : Fin 3 → ℂ := ![0, 0, 0]

/-- 非正規化切断による量子幾何テンソル(CP² 版):
    Q(u, v) = (⟨u|v⟩⟨w|w⟩ − ⟨u|w⟩⟨w|v⟩) / ⟨w|w⟩² -/
noncomputable def qgtPair3 (u v : Fin 3 → ℂ) (z : Fin 2 → ℂ) : ℂ :=
  (ip3 u v * (normSq3 (w3 z) : ℂ) - ip3 u (w3 z) * ip3 (w3 z) v)
    / (normSq3 (w3 z) : ℂ) ^ 2

/-- S(z) > 0 -/
theorem cp2S_pos (z : Fin 2 → ℂ) : 0 < cp2S z := by
  have h0 := Complex.normSq_nonneg (z 0)
  have h1 := Complex.normSq_nonneg (z 1)
  unfold cp2S
  positivity

/-- ‖w(z)‖² = S(z) -/
theorem normSq3_w3 (z : Fin 2 → ℂ) : normSq3 (w3 z) = cp2S z := by
  simp [normSq3, w3, cp2S]

/-- ⟨ψ|ψ⟩ = ↑‖ψ‖² -/
theorem ip3_self (ψ : Fin 3 → ℂ) : ip3 ψ ψ = (normSq3 ψ : ℂ) := by
  simp only [ip3, normSq3, star_mul_self_eq_normSq, Complex.ofReal_add]

/-- ⟨∂_{z₀}w|∂_{z₀}w⟩ = 1 -/
theorem ip3_dw3Dz0_self : ip3 dw3Dz0 dw3Dz0 = 1 := by
  simp [ip3, dw3Dz0]

/-- ⟨∂_{z₁}w|∂_{z₁}w⟩ = 1 -/
theorem ip3_dw3Dz1_self : ip3 dw3Dz1 dw3Dz1 = 1 := by
  simp [ip3, dw3Dz1]

/-- ⟨∂_{z₀}w|∂_{z₁}w⟩ = 0 -/
theorem ip3_dw3Dz0_dw3Dz1 : ip3 dw3Dz0 dw3Dz1 = 0 := by
  simp [ip3, dw3Dz0, dw3Dz1]

/-- ⟨∂_{z₁}w|∂_{z₀}w⟩ = 0 -/
theorem ip3_dw3Dz1_dw3Dz0 : ip3 dw3Dz1 dw3Dz0 = 0 := by
  simp [ip3, dw3Dz0, dw3Dz1]

/-- ⟨∂_{z₀}w|w⟩ = z₀ -/
theorem ip3_dw3Dz0_w3 (z : Fin 2 → ℂ) : ip3 dw3Dz0 (w3 z) = z 0 := by
  simp [ip3, dw3Dz0, w3]

/-- ⟨w|∂_{z₀}w⟩ = z̄₀ -/
theorem ip3_w3_dw3Dz0 (z : Fin 2 → ℂ) : ip3 (w3 z) dw3Dz0 = star (z 0) := by
  simp [ip3, dw3Dz0, w3]

/-- ⟨∂_{z₁}w|w⟩ = z₁ -/
theorem ip3_dw3Dz1_w3 (z : Fin 2 → ℂ) : ip3 dw3Dz1 (w3 z) = z 1 := by
  simp [ip3, dw3Dz1, w3]

/-- ⟨w|∂_{z₁}w⟩ = z̄₁ -/
theorem ip3_w3_dw3Dz1 (z : Fin 2 → ℂ) : ip3 (w3 z) dw3Dz1 = star (z 1) := by
  simp [ip3, dw3Dz1, w3]

/-- ⟨∂_{z₀}w|∂_{z̄}w⟩ = 0 -/
theorem ip3_dw3Dz0_dw3Dzb : ip3 dw3Dz0 dw3Dzb = 0 := by
  simp [ip3, dw3Dz0, dw3Dzb]

/-- ⟨∂_{z₁}w|∂_{z̄}w⟩ = 0 -/
theorem ip3_dw3Dz1_dw3Dzb : ip3 dw3Dz1 dw3Dzb = 0 := by
  simp [ip3, dw3Dz1, dw3Dzb]

/-- ⟨∂_{z̄}w|w⟩ = 0 -/
theorem ip3_dw3Dzb_w3 (z : Fin 2 → ℂ) : ip3 dw3Dzb (w3 z) = 0 := by
  simp [ip3, dw3Dzb, w3]

/-- ⟨w|∂_{z̄}w⟩ = 0 -/
theorem ip3_w3_dw3Dzb (z : Fin 2 → ℂ) : ip3 (w3 z) dw3Dzb = 0 := by
  simp [ip3, dw3Dzb, w3]

/-! ### Q4-4b 量子幾何テンソルの成分 -/

/-- Q₀₀ = (1+|z₁|²)/S² -/
theorem qgt3_00 (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz0 dw3Dz0 z
      = ((1 + Complex.normSq (z 1) : ℝ) : ℂ) / ((cp2S z : ℂ)) ^ 2 := by
  have hS : (cp2S z : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cp2S_pos z)
  simp only [qgtPair3, ip3_dw3Dz0_self, ip3_dw3Dz0_w3, ip3_w3_dw3Dz0, normSq3_w3]
  rw [mul_comm (z 0) (star (z 0)), star_mul_self_eq_normSq]
  field_simp
  simp only [cp2S]
  push_cast
  ring

/-- Q₁₁ = (1+|z₀|²)/S² -/
theorem qgt3_11 (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz1 dw3Dz1 z
      = ((1 + Complex.normSq (z 0) : ℝ) : ℂ) / ((cp2S z : ℂ)) ^ 2 := by
  have hS : (cp2S z : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cp2S_pos z)
  simp only [qgtPair3, ip3_dw3Dz1_self, ip3_dw3Dz1_w3, ip3_w3_dw3Dz1, normSq3_w3]
  rw [mul_comm (z 1) (star (z 1)), star_mul_self_eq_normSq]
  field_simp
  simp only [cp2S]
  push_cast
  ring

/-- Q₀₁ = −z₀z̄₁/S² -/
theorem qgt3_01 (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz0 dw3Dz1 z
      = (-(z 0 * star (z 1))) / ((cp2S z : ℂ)) ^ 2 := by
  have hS : (cp2S z : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cp2S_pos z)
  simp only [qgtPair3, ip3_dw3Dz0_dw3Dz1, ip3_dw3Dz0_w3, ip3_w3_dw3Dz1, normSq3_w3]
  field_simp

/-- Q₁₀ = −z₁z̄₀/S² -/
theorem qgt3_10 (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz1 dw3Dz0 z
      = (-(z 1 * star (z 0))) / ((cp2S z : ℂ)) ^ 2 := by
  have hS : (cp2S z : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cp2S_pos z)
  simp only [qgtPair3, ip3_dw3Dz1_dw3Dz0, ip3_dw3Dz1_w3, ip3_w3_dw3Dz0, normSq3_w3]
  field_simp

/-- Q_{z₀ z̄} = 0。正則切断では混合成分は消える -/
theorem qgt3_zzbar0 (z : Fin 2 → ℂ) : qgtPair3 dw3Dz0 dw3Dzb z = 0 := by
  simp only [qgtPair3, ip3_dw3Dz0_dw3Dzb, ip3_dw3Dz0_w3, ip3_w3_dw3Dzb, normSq3_w3]
  simp

/-- Q_{z₁ z̄} = 0 -/
theorem qgt3_zzbar1 (z : Fin 2 → ℂ) : qgtPair3 dw3Dz1 dw3Dzb z = 0 := by
  simp only [qgtPair3, ip3_dw3Dz1_dw3Dzb, ip3_dw3Dz1_w3, ip3_w3_dw3Dzb, normSq3_w3]
  simp

/-- Q₁₀ = Q̄₀₁(エルミート性) -/
theorem qgt3_hermitian_01 (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz1 dw3Dz0 z = star (qgtPair3 dw3Dz0 dw3Dz1 z) := by
  rw [qgt3_10, qgt3_01]
  simp only [Complex.star_def, map_div₀, map_neg, map_mul, map_pow, Complex.conj_conj,
    Complex.conj_ofReal, mul_comm (z 1) ((starRingEnd ℂ) (z 0))]

/-! ### Q4-4c 行列式・トレース・正定値性 -/

/-- det Q = 1/S³ -/
theorem qgt3_det (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz0 dw3Dz0 z * qgtPair3 dw3Dz1 dw3Dz1 z
        - qgtPair3 dw3Dz0 dw3Dz1 z * qgtPair3 dw3Dz1 dw3Dz0 z
      = 1 / ((cp2S z : ℂ)) ^ 3 := by
  have hS : (cp2S z : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cp2S_pos z)
  have hcross : (z 0 * star (z 1)) * (z 1 * star (z 0))
      = ((Complex.normSq (z 0) * Complex.normSq (z 1) : ℝ) : ℂ) := by
    rw [show (z 0 * star (z 1)) * (z 1 * star (z 0))
        = (z 0 * star (z 0)) * (z 1 * star (z 1)) by ring,
      mul_comm (z 0) (star (z 0)), mul_comm (z 1) (star (z 1)),
      star_mul_self_eq_normSq, star_mul_self_eq_normSq]
    push_cast
    ring
  rw [qgt3_00, qgt3_11, qgt3_01, qgt3_10, div_mul_div_comm, div_mul_div_comm,
    neg_mul_neg, div_sub_div_same, hcross, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hS)) (pow_ne_zero 3 hS)]
  have hnum : (↑(1 + Complex.normSq (z 1)) * ↑(1 + Complex.normSq (z 0))
      - ↑(Complex.normSq (z 0) * Complex.normSq (z 1)) : ℂ) = (cp2S z : ℂ) := by
    simp only [cp2S]
    push_cast
    ring
  rw [hnum]
  ring

/-- tr Q = (2+|z₀|²+|z₁|²)/S² -/
theorem qgt3_trace (z : Fin 2 → ℂ) :
    qgtPair3 dw3Dz0 dw3Dz0 z + qgtPair3 dw3Dz1 dw3Dz1 z
      = ((2 + Complex.normSq (z 0) + Complex.normSq (z 1) : ℝ) : ℂ)
        / ((cp2S z : ℂ)) ^ 2 := by
  have hS : (cp2S z : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cp2S_pos z)
  rw [qgt3_00, qgt3_11, div_add_div_same,
    div_eq_div_iff (pow_ne_zero 2 hS) (pow_ne_zero 2 hS)]
  push_cast
  ring

/-- det Q の実数版は正: 0 < 1/S³ -/
theorem qgt3_det_pos (z : Fin 2 → ℂ) : 0 < ((cp2S z) ^ 3)⁻¹ := by
  have h := cp2S_pos z
  positivity

/-- tr Q の実数版は正 -/
theorem qgt3_trace_pos (z : Fin 2 → ℂ) :
    0 < (2 + Complex.normSq (z 0) + Complex.normSq (z 1)) / (cp2S z) ^ 2 := by
  have h := cp2S_pos z
  have h0 := Complex.normSq_nonneg (z 0)
  have h1 := Complex.normSq_nonneg (z 1)
  positivity

/-! ### Q4-4d 実部 = FS 計量の成分 -/

/-- Re Q₀₀ = (1+|z₁|²)/S²。量子幾何テンソルの実部 = FS 計量 -/
theorem qgt3_re_00 (z : Fin 2 → ℂ) :
    (qgtPair3 dw3Dz0 dw3Dz0 z).re
      = (1 + Complex.normSq (z 1)) / (cp2S z) ^ 2 := by
  rw [qgt3_00, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Re Q₁₁ = (1+|z₀|²)/S² -/
theorem qgt3_re_11 (z : Fin 2 → ℂ) :
    (qgtPair3 dw3Dz1 dw3Dz1 z).re
      = (1 + Complex.normSq (z 0)) / (cp2S z) ^ 2 := by
  rw [qgt3_11, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

/-! ### Q4-4e CP¹ への帰着 -/

/-- z₁ = 0 では Q₀₀ = fsCoeff z₀。CP¹ の場合に帰着する -/
theorem qgt3_reduce_00 (z : Fin 2 → ℂ) (h1 : z 1 = 0) :
    qgtPair3 dw3Dz0 dw3Dz0 z = (fsCoeff (z 0) : ℂ) := by
  have hcp : cp2S z = 1 + Complex.normSq (z 0) := by
    simp [cp2S, h1]
  rw [qgt3_00, hcp, h1]
  simp only [Complex.normSq_zero, add_zero]
  unfold fsCoeff
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]

/-- z₁ = 0 では Q₀₁ = 0 -/
theorem qgt3_reduce_01 (z : Fin 2 → ℂ) (h1 : z 1 = 0) :
    qgtPair3 dw3Dz0 dw3Dz1 z = 0 := by
  rw [qgt3_01, h1]
  simp

end CFT.Q4
