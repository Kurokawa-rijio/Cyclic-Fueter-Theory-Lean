/-
  Euler・Pontryagin 係数の鞍点の相対重みとエントロピーの
  定数ずれへの反映、および係数の同定可能性の判定核。

  鞍点は整数の位相不変量 (χ, τ)（Euler 標数と符号数）で
  指定され、その位相項の重みは
  exp(i(α_E·χ + Θ_grav·τ)) であるとする（入力）。
  ここで判定するのは、どの鞍点の組の相対重みがどの係数を
  見て、どの係数を見ないか、そして係数の組が重みから
  どこまで同定できるかである。

  * 相対重みの位相は α_E·Δχ + Θ_grav·Δτ であり、
    Δχ = 0 の組は α_E を、Δτ = 0 の組は Θ_grav を見ない。
    (χ, τ) が一致する鞍点同士の相対重みは係数に依らず 1 で、
    位相項では区別できない。
  * パリティ対 (χ, τ) と (χ, −τ) の相対位相は 2Θ_grav·τ で
    α_E は消える。τ = 0 の鞍点だけでは Θ_grav は同定できず、
    (χ, τ) がすべて比例する鞍点の族では、比例方向に直交する
    係数のずれが重みを変えない（階数 1 の族では同定は
    一つの組合せまで）。
  * 二つの鞍点の行列式 D = χ₁τ₂ − χ₂τ₁ が ±1 なら、
    重みの一致から係数の差は 2π の整数倍に限る。
    D の絶対値が大きいほど同定は粗くなる。
  * 閉じた向き付け可能な四次元多様体では χ + τ が偶数である
    （入力）。この偶奇性のもとでは対角シフト
    (α_E, Θ_grav) ↦ (α_E + π, Θ_grav + π) がすべての
    鞍点の重みを変えない。すなわち係数は各々 2π 周期である
    だけでなく、対角方向には π の冗長性がある。偶奇性を
    みたさない仮想的な鞍点 (1, 0) はこのシフトを区別するので、
    冗長性は偶奇性そのものに由来する。
  * 具体例（標準的な (χ, τ) の値を入力とする）：
    S⁴ は (2, 0)、S²×S² は (4, 0)、ℂP² は (3, 1)、
    向きを反転した ℂP² は (3, −1)、K3 は (24, −16)。
    S²×S² と S⁴ の相対位相は 2α_E で Θ_grav を見ず、
    ℂP² とその向き反転の相対位相は 2Θ_grav で α_E を見ない。
  * エントロピーの定数ずれを S = S₀ + c·α_E の形（c は
    地平線の位相で決まる量という入力）とすると、ずれは
    Θ_grav に依らず、c が一致する鞍点同士のエントロピー差
    では α_E も消える。c の異なる鞍点の差からは α_E が
    決まる。

  留保：鞍点が (χ, τ) で指定されること、具体例の (χ, τ) の値、
  χ + τ の偶奇性、エントロピーずれの線形形は入力であり、
  ここでは導出しない。係数の値そのものは固定しない。
  橋やワームホールの鞍点が実際に存在するかは別の問題である。
-/
import CFT.Quantum.EulerPontryaginCoefficients

namespace CFT.QG23Saddles

open CFT.QG23EulerPontryagin

/-- 鞍点 (χ, τ) の位相 α_E·χ + Θ_grav·τ。 -/
def saddlePhase (α Θ : ℝ) (χ τ : ℤ) : ℝ := α * χ + Θ * τ

theorem weight_eq_exp_phase (α Θ : ℝ) (χ τ : ℤ) :
    topoWeight α Θ χ τ = Complex.exp (saddlePhase α Θ χ τ * Complex.I) := by
  simp [topoWeight, saddlePhase]

/-! ## 相対重み -/

/-- 相対位相は係数と不変量の差の内積である。 -/
theorem relPhase (α Θ : ℝ) (χ₁ τ₁ χ₂ τ₂ : ℤ) :
    saddlePhase α Θ χ₁ τ₁ - saddlePhase α Θ χ₂ τ₂
      = α * (χ₁ - χ₂ : ℤ) + Θ * (τ₁ - τ₂ : ℤ) := by
  simp [saddlePhase]; ring

/-- 相対重みは差の不変量に対する重みに等しい。 -/
theorem relWeight (α Θ : ℝ) (χ₁ τ₁ χ₂ τ₂ : ℤ) :
    topoWeight α Θ χ₁ τ₁ / topoWeight α Θ χ₂ τ₂
      = topoWeight α Θ (χ₁ - χ₂) (τ₁ - τ₂) := by
  simp only [topoWeight, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- Δχ = 0 の組の相対重みは α_E に依らない。 -/
theorem relWeight_chi_eq (α α' Θ : ℝ) (χ τ₁ τ₂ : ℤ) :
    topoWeight α Θ χ τ₁ / topoWeight α Θ χ τ₂
      = topoWeight α' Θ χ τ₁ / topoWeight α' Θ χ τ₂ := by
  rw [relWeight, relWeight]
  simp [topoWeight]

/-- Δτ = 0 の組の相対重みは Θ_grav に依らない。 -/
theorem relWeight_tau_eq (α Θ Θ' : ℝ) (χ₁ χ₂ τ : ℤ) :
    topoWeight α Θ χ₁ τ / topoWeight α Θ χ₂ τ
      = topoWeight α Θ' χ₁ τ / topoWeight α Θ' χ₂ τ := by
  rw [relWeight, relWeight]
  simp [topoWeight]

/-- (χ, τ) が一致する鞍点同士の相対重みは 1 である。 -/
theorem relWeight_same (α Θ : ℝ) (χ τ : ℤ) :
    topoWeight α Θ χ τ / topoWeight α Θ χ τ = 1 := by
  rw [relWeight]; simp [topoWeight]

/-- パリティ対 (χ, τ) と (χ, −τ) の相対位相は 2Θ_grav·τ。 -/
theorem parityPair_phase (α Θ : ℝ) (χ τ : ℤ) :
    saddlePhase α Θ χ τ - saddlePhase α Θ χ (-τ) = 2 * Θ * τ := by
  simp [saddlePhase]; ring

/-- パリティ対の相対位相は α_E に依らない。 -/
theorem parityPair_alpha_free (α α' Θ : ℝ) (χ τ : ℤ) :
    saddlePhase α Θ χ τ - saddlePhase α Θ χ (-τ)
      = saddlePhase α' Θ χ τ - saddlePhase α' Θ χ (-τ) := by
  rw [parityPair_phase, parityPair_phase]

/-! ## 同定可能性 -/

/-- τ = 0 の鞍点だけでは Θ_grav は同定できない：
    Θ_grav の異なる二つの係数の組が同じ重みを与える。 -/
theorem tau_zero_not_identify (α Θ : ℝ) (χ : ℤ) :
    topoWeight α Θ χ 0 = topoWeight α (Θ + 1) χ 0 ∧ Θ ≠ Θ + 1 := by
  constructor
  · simp [topoWeight]
  · linarith

/-- (χ, τ) がすべて方向 (χ₀, τ₀) に比例する族では、
    係数のずれ (t·τ₀, −t·χ₀) がすべての重みを変えない。 -/
theorem rank_one_shift (α Θ t : ℝ) (χ₀ τ₀ k : ℤ) :
    topoWeight (α + t * τ₀) (Θ - t * χ₀) (k * χ₀) (k * τ₀)
      = topoWeight α Θ (k * χ₀) (k * τ₀) := by
  simp only [topoWeight]
  congr 1
  push_cast
  ring

/-- 二つの鞍点に対する位相の一致（2π の整数倍のずれ）から、
    行列式 D を掛けた係数の差が 2π の整数倍になる。 -/
theorem det_mul_diff {α Θ α' Θ' : ℝ} {χ₁ τ₁ χ₂ τ₂ k₁ k₂ : ℤ}
    (h₁ : (α - α') * χ₁ + (Θ - Θ') * τ₁ = 2 * Real.pi * k₁)
    (h₂ : (α - α') * χ₂ + (Θ - Θ') * τ₂ = 2 * Real.pi * k₂) :
    (χ₁ * τ₂ - χ₂ * τ₁ : ℤ) * (α - α')
        = 2 * Real.pi * (k₁ * τ₂ - k₂ * τ₁ : ℤ)
      ∧ (χ₁ * τ₂ - χ₂ * τ₁ : ℤ) * (Θ - Θ')
        = 2 * Real.pi * (χ₁ * k₂ - χ₂ * k₁ : ℤ) := by
  constructor
  · have : (χ₁ * τ₂ - χ₂ * τ₁ : ℤ) * (α - α')
        = τ₂ * ((α - α') * χ₁ + (Θ - Θ') * τ₁)
          - τ₁ * ((α - α') * χ₂ + (Θ - Θ') * τ₂) := by
      push_cast; ring
    rw [this, h₁, h₂]; push_cast; ring
  · have : (χ₁ * τ₂ - χ₂ * τ₁ : ℤ) * (Θ - Θ')
        = χ₁ * ((α - α') * χ₂ + (Θ - Θ') * τ₂)
          - χ₂ * ((α - α') * χ₁ + (Θ - Θ') * τ₁) := by
      push_cast; ring
    rw [this, h₁, h₂]; push_cast; ring

/-- 行列式が 1 の二鞍点では、重みの一致から係数の差は
    それぞれ 2π の整数倍に限る。 -/
theorem det_one_identifies {α Θ α' Θ' : ℝ} {χ₁ τ₁ χ₂ τ₂ k₁ k₂ : ℤ}
    (hD : χ₁ * τ₂ - χ₂ * τ₁ = 1)
    (h₁ : (α - α') * χ₁ + (Θ - Θ') * τ₁ = 2 * Real.pi * k₁)
    (h₂ : (α - α') * χ₂ + (Θ - Θ') * τ₂ = 2 * Real.pi * k₂) :
    ∃ m n : ℤ, α - α' = 2 * Real.pi * m ∧ Θ - Θ' = 2 * Real.pi * n := by
  obtain ⟨ha, hΘ⟩ := det_mul_diff h₁ h₂
  rw [hD] at ha hΘ
  exact ⟨k₁ * τ₂ - k₂ * τ₁, χ₁ * k₂ - χ₂ * k₁, by simpa using ha,
    by simpa using hΘ⟩

/-! ## 対角 π シフトの冗長性 -/

/-- χ + τ が偶数なら、対角シフト (α_E + π, Θ_grav + π) は
    重みを変えない。 -/
theorem diagonal_pi_shift {α Θ : ℝ} {χ τ m : ℤ} (h : χ + τ = 2 * m) :
    topoWeight (α + Real.pi) (Θ + Real.pi) χ τ = topoWeight α Θ χ τ := by
  simp only [topoWeight]
  have hphase : (((α + Real.pi : ℝ) : ℂ) * χ + ((Θ + Real.pi : ℝ) : ℂ) * τ) * Complex.I
      = (α * χ + Θ * τ) * Complex.I + m * (2 * Real.pi * Complex.I) := by
    have hm : (χ : ℂ) + τ = 2 * m := by exact_mod_cast h
    push_cast
    linear_combination (Real.pi * Complex.I) * hm
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- 偶奇性をみたさない仮想的な鞍点 (1, 0) は対角シフトを
    区別する：位相が π だけずれる。 -/
theorem diagonal_shift_distinguished (α Θ : ℝ) :
    saddlePhase (α + Real.pi) (Θ + Real.pi) 1 0
      = saddlePhase α Θ 1 0 + Real.pi := by
  simp [saddlePhase]

/-- χ − τ が偶数なら、反対角シフト (α_E + π, Θ_grav − π) も
    重みを変えない。 -/
theorem anti_diagonal_pi_shift {α Θ : ℝ} {χ τ m : ℤ} (h : χ - τ = 2 * m) :
    topoWeight (α + Real.pi) (Θ - Real.pi) χ τ = topoWeight α Θ χ τ := by
  simp only [topoWeight]
  have hphase : (((α + Real.pi : ℝ) : ℂ) * χ + ((Θ - Real.pi : ℝ) : ℂ) * τ) * Complex.I
      = (α * χ + Θ * τ) * Complex.I + m * (2 * Real.pi * Complex.I) := by
    have hm : (χ : ℂ) - τ = 2 * m := by exact_mod_cast h
    push_cast
    linear_combination (Real.pi * Complex.I) * hm
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## 具体例の位相 -/

theorem phase_s4 (α Θ : ℝ) : saddlePhase α Θ 2 0 = 2 * α := by
  simp [saddlePhase]; ring

theorem phase_s2s2 (α Θ : ℝ) : saddlePhase α Θ 4 0 = 4 * α := by
  simp [saddlePhase]; ring

theorem phase_cp2 (α Θ : ℝ) : saddlePhase α Θ 3 1 = 3 * α + Θ := by
  simp [saddlePhase]; ring

theorem phase_cp2_rev (α Θ : ℝ) : saddlePhase α Θ 3 (-1) = 3 * α - Θ := by
  simp [saddlePhase]; ring

theorem phase_k3 (α Θ : ℝ) : saddlePhase α Θ 24 (-16) = 24 * α - 16 * Θ := by
  simp [saddlePhase]; ring

/-- S²×S² と S⁴ の相対位相は 2α_E で、Θ_grav を見ない。 -/
theorem rel_s2s2_s4 (α Θ : ℝ) :
    saddlePhase α Θ 4 0 - saddlePhase α Θ 2 0 = 2 * α := by
  rw [phase_s2s2, phase_s4]; ring

/-- ℂP² とその向き反転の相対位相は 2Θ_grav で、α_E を見ない。 -/
theorem rel_cp2_pair (α Θ : ℝ) :
    saddlePhase α Θ 3 1 - saddlePhase α Θ 3 (-1) = 2 * Θ := by
  rw [phase_cp2, phase_cp2_rev]; ring

/-- 具体例はいずれも χ + τ が偶数であり、対角シフトで
    重みが変わらない。 -/
theorem examples_diagonal_invariant (α Θ : ℝ) :
    topoWeight (α + Real.pi) (Θ + Real.pi) 2 0 = topoWeight α Θ 2 0
      ∧ topoWeight (α + Real.pi) (Θ + Real.pi) 4 0 = topoWeight α Θ 4 0
      ∧ topoWeight (α + Real.pi) (Θ + Real.pi) 3 1 = topoWeight α Θ 3 1
      ∧ topoWeight (α + Real.pi) (Θ + Real.pi) 3 (-1) = topoWeight α Θ 3 (-1)
      ∧ topoWeight (α + Real.pi) (Θ + Real.pi) 24 (-16)
          = topoWeight α Θ 24 (-16) :=
  ⟨diagonal_pi_shift (m := 1) rfl, diagonal_pi_shift (m := 2) rfl,
   diagonal_pi_shift (m := 2) rfl, diagonal_pi_shift (m := 1) rfl,
   diagonal_pi_shift (m := 4) rfl⟩

/-! ## エントロピーの定数ずれ -/

/-- エントロピーの定数ずれ S₀ + c·α_E（c は入力）。 -/
def entropyShift (S₀ c α : ℝ) : ℝ := S₀ + c * α

/-- c が一致する鞍点同士のエントロピー差では α_E が消える。 -/
theorem entropy_diff_same_c (S₀ S₀' c α : ℝ) :
    entropyShift S₀ c α - entropyShift S₀' c α = S₀ - S₀' := by
  simp [entropyShift]

/-- エントロピー差は (c₁ − c₂)·α_E の形で、c が異なれば
    α_E が決まる。 -/
theorem entropy_diff (S₀ c₁ c₂ α : ℝ) :
    entropyShift S₀ c₁ α - entropyShift S₀ c₂ α = (c₁ - c₂) * α := by
  simp [entropyShift]; ring

theorem alpha_of_entropy_diff {S₀ c₁ c₂ α d : ℝ} (hc : c₁ ≠ c₂)
    (h : entropyShift S₀ c₁ α - entropyShift S₀ c₂ α = d) :
    α = d / (c₁ - c₂) := by
  rw [entropy_diff] at h
  rw [eq_div_iff (sub_ne_zero.mpr hc), mul_comm]; exact h

/-- 組立て：相対重みが見ない係数、対角冗長性、エントロピー差の
    形をまとめる。係数の値そのものは固定しない。 -/
theorem saddles_assembly (α Θ : ℝ) :
    (∀ α' : ℝ, topoWeight α Θ 3 1 / topoWeight α Θ 3 (-1)
        = topoWeight α' Θ 3 1 / topoWeight α' Θ 3 (-1))
      ∧ (∀ Θ' : ℝ, topoWeight α Θ 4 0 / topoWeight α Θ 2 0
        = topoWeight α Θ' 4 0 / topoWeight α Θ' 2 0)
      ∧ topoWeight (α + Real.pi) (Θ + Real.pi) 3 1 = topoWeight α Θ 3 1
      ∧ (∀ S₀ c : ℝ, entropyShift S₀ c α - entropyShift S₀ c α = 0) := by
  refine ⟨fun α' => relWeight_chi_eq α α' Θ 3 1 (-1),
    fun Θ' => relWeight_tau_eq α Θ Θ' 4 2 0,
    diagonal_pi_shift (m := 2) rfl, fun S₀ c => sub_self _⟩

end CFT.QG23Saddles
