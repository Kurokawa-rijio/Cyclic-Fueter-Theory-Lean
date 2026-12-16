/-
  θ = 0 を定義として置くことの帰結の整理。

  θ = 0 は証明で導かれた値ではなく、半周期の指標が 1 である部門を
  選ぶ定義である（ThetaZeroDefinition）。この定義で閉じるのは部門の
  同定までであり、次のものは閉じない。

    (1) 真空定数 c₀ の値そのもの：θ = 0 の部門条件は c₀ が偶整数で
        あることと同値であり、偶整数は一つに定まらない。
    (2) 正則化方式の選択：繰り込み定数 δ は 2 を法としてのみ決まり、
        δ と δ + 2 は同じ部門を与える。
    (3) 値の読みの同一視：ζ 処方の和 217/60 と R3 の値 821/120 は
        差が 129/40 で偶整数でないため、同じ δ で両方を偶整数に
        することはできない。二つの値は別の読みとして区別される。

  また θ = 0 の部門では半周期位相は +1 であり、スピノル的な
  ±i の分岐ではないこと、一周期の位相も 1 であることを明示する。
-/
import Mathlib
import CFT.Quantum.ThetaZeroDefinition

namespace CFT.ThetaZeroConsequences

/-- θ = 0 の部門条件（半周期位相 = 1）は c₀ が偶整数であることと同値。 -/
theorem half_period_phase_eq_one_iff (c0 : ℝ) :
    Complex.exp (-((Real.pi : ℂ) * Complex.I) * (c0 : ℂ)) = 1
      ↔ ∃ n : ℤ, c0 = 2 * n := by
  constructor
  · intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨-n, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have : (c0 : ℂ) = 2 * (-n : ℤ) := by
      apply mul_left_cancel₀ (a := -((Real.pi : ℂ) * Complex.I)) (by simp [hpi, hI])
      rw [hn]
      push_cast
      ring
    have : c0 = ((2 * (-n) : ℤ) : ℝ) := by exact_mod_cast this
    rw [this]
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    have harg : -((Real.pi : ℂ) * Complex.I) * ((2 * (n : ℝ) : ℝ) : ℂ)
        = ((2 * n : ℤ) : ℂ) * (-((Real.pi : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [harg]
    exact CFT.ThetaZero.half_period_phase_eq_one n

/-- θ = 0 の部門でも c₀ の値は一つに定まらない。 -/
theorem c0_not_unique :
    ∃ c1 c2 : ℝ, c1 ≠ c2
      ∧ Complex.exp (-((Real.pi : ℂ) * Complex.I) * (c1 : ℂ)) = 1
      ∧ Complex.exp (-((Real.pi : ℂ) * Complex.I) * (c2 : ℂ)) = 1 := by
  refine ⟨0, 2, by norm_num, ?_, ?_⟩
  · rw [half_period_phase_eq_one_iff]
    exact ⟨0, by norm_num⟩
  · rw [half_period_phase_eq_one_iff]
    exact ⟨1, by norm_num⟩

/-- 繰り込み定数 δ は 2 を法としてのみ決まる：δ と δ + 2 は同じ部門。 -/
theorem shift_by_two_same_sector (x δ : ℚ) (n : ℤ) (h : x + δ = 2 * n) :
    x + (δ + 2) = 2 * (n + 1) := by
  push_cast
  linarith [h]

/-- 同じ部門を与える二つの δ の差は偶整数である。 -/
theorem shift_difference_even (x δ₁ δ₂ : ℚ) (n₁ n₂ : ℤ)
    (h₁ : x + δ₁ = 2 * n₁) (h₂ : x + δ₂ = 2 * n₂) :
    ∃ m : ℤ, δ₁ - δ₂ = 2 * m := by
  refine ⟨n₁ - n₂, ?_⟩
  push_cast
  linarith [h₁, h₂]

/-- R3 の値 821/120 を偶整数 8 に移す繰り込み定数は δ = 139/120。
    これは δ の存在であり、正則化方式の選択ではない。 -/
theorem r3_shift_exists : ∃ δ : ℚ, (821 : ℚ) / 120 + δ = 8 := by
  exact ⟨139 / 120, by norm_num⟩

/-- 217/60 と 821/120 の差は 129/40 で、偶整数ではない。 -/
theorem readings_differ : (821 : ℚ) / 120 - 217 / 60 = 129 / 40 := by norm_num

/-- 同じ δ で 217/60 と 821/120 の両方を偶整数にすることはできない。
    二つの値は同じ真空定数の読みとしては同一視できない。 -/
theorem no_common_shift :
    ¬ ∃ (δ : ℚ) (n m : ℤ), 217 / 60 + δ = 2 * n ∧ 821 / 120 + δ = 2 * m := by
  rintro ⟨δ, n, m, h1, h2⟩
  have hdiff : (821 : ℚ) / 120 - 217 / 60 = 2 * (m - n) := by
    push_cast
    linarith [h1, h2]
  rw [readings_differ] at hdiff
  have h : (129 : ℚ) = 80 * (m - n) := by linarith [hdiff]
  have h2 : (129 : ℤ) = 80 * (m - n) := by exact_mod_cast h
  omega

/-- θ = 0 の部門の半周期位相は +1 であり、スピノル的な ±i ではない。 -/
theorem half_period_phase_not_spinor (n : ℤ) :
    Complex.exp (((2 * n : ℤ) : ℂ) * (-((Real.pi : ℂ) * Complex.I))) ≠ Complex.I
      ∧ Complex.exp (((2 * n : ℤ) : ℂ) * (-((Real.pi : ℂ) * Complex.I))) ≠ -Complex.I := by
  rw [CFT.ThetaZero.half_period_phase_eq_one n]
  constructor <;> intro h
  · have := congrArg Complex.im h
    simp at this
  · have := congrArg Complex.im h
    simp at this

/-- θ = 0 の部門では一周期（2π）の発展でも波動関数は不変である。 -/
theorem full_period_invariant (Ψ : ℝ → ℂ)
    (h : ∀ η, Ψ (η + Real.pi) = Ψ η) (η : ℝ) :
    Ψ (η + 2 * Real.pi) = Ψ η := by
  have h1 := h (η + Real.pi)
  have h2 := h η
  have : η + 2 * Real.pi = (η + Real.pi) + Real.pi := by ring
  rw [this, h1, h2]

/-- θ = 0 の部門条件は順序の 1 のずれと両立しない：
    c₀ が偶整数なら c₀ + 1 は偶整数でない。 -/
theorem ordering_shift_leaves_sector (n : ℤ) :
    ¬ ∃ m : ℤ, (2 * n : ℝ) + 1 = 2 * m := by
  rintro ⟨m, h⟩
  have h2 : (2 * n : ℤ) + 1 = 2 * m := by exact_mod_cast h
  omega

end CFT.ThetaZeroConsequences
