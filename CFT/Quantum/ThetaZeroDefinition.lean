/-
  θ = 0 を定義として置く場合の帰結

  半周期の指標は χ = e^{iθ} で、c₀ ≡ −θ/π (mod 2) をみたす。
  ここでは θ = 0 を理論の定義として選ぶ。これは証明で導かれた値ではなく、
  波動関数が U(2) の上で一価である部門を選ぶ定義である。
  この定義のもとで閉じるのは部門の同定であり、真空定数の値そのものや
  正則化方式の選択ではない。真空定数は繰り込みの定数 δ を 2 を法として
  固定する形で残る。
-/
import Mathlib
import CFT.Quantum.QuantizationPhaseU2
import CFT.Quantum.Stage1QuantizationRules

namespace CFT.ThetaZero

/-- 定義として選ぶ θ の値。 -/
noncomputable def theta : ℝ := 0

/-- θ = 0 の指標は 1 である。 -/
theorem character_eq_one : Complex.exp ((theta : ℂ) * Complex.I) = 1 := by
  simp [theta]

/-- c₀ ≡ −θ/π (mod 2) の形で書ける c₀ は偶整数である。 -/
theorem c0_even_of_theta_zero (c0 : ℝ) (k : ℤ)
    (h : c0 = -theta / Real.pi + 2 * k) : ∃ n : ℤ, c0 = 2 * n := by
  refine ⟨k, ?_⟩
  rw [h]
  simp [theta]

/-- 偶整数の c₀ では半周期位相は 1 である。 -/
theorem half_period_phase_eq_one (n : ℤ) :
    Complex.exp (((2 * n : ℤ) : ℂ) * (-((Real.pi : ℂ) * Complex.I))) = 1 := by
  have h := (CFT.PhaseU2.chi_integer (2 * n)).1
  rw [h]
  exact Even.neg_one_zpow ⟨n, by ring⟩

/-- θ = 0 の部門では半周期の変換で波動関数は不変である。 -/
theorem half_period_invariant (Ψ : ℝ → ℂ)
    (h : ∀ η, Ψ (η + Real.pi) =
      Complex.exp ((theta : ℂ) * Complex.I) * Ψ η) (η : ℝ) :
    Ψ (η + Real.pi) = Ψ η := by
  rw [h η, character_eq_one, one_mul]

/-- θ = 0 の部門は時間反転で保たれる。 -/
theorem time_reversal_invariant (Ψ : ℝ → ℂ)
    (h : ∀ η, Ψ (η + Real.pi) = Ψ η) (η : ℝ) :
    (starRingEnd ℂ) (Ψ (-(η + Real.pi))) = (starRingEnd ℂ) (Ψ (-η)) := by
  have h' : ∀ η, Ψ (η + Real.pi) = (1 : ℂ) * Ψ η := by
    intro η
    rw [h η, one_mul]
  have := CFT.PhaseU2.time_reversal_keeps_sector Ψ 1 (by simp) h' η
  simpa using this

/-- ζ 値 217/60 に対して θ = 0 を与える繰り込み定数は δ ≡ 23/60 (mod 2) の代表元で取れる。
    これは δ の存在であり、正則化方式の選択ではない。 -/
theorem zeta_shift_exists : ∃ δ : ℚ, (217 : ℚ) / 60 + δ = 4 := by
  exact ⟨23 / 60, by norm_num⟩

/-- R3 の値 821/120 は偶整数ではない。したがってこの値を真空定数そのものと
    同一視する読みでは θ = 0 の部門条件はそのままではみたされず、
    繰り込み定数による調整か、値の読みの区別が必要である。 -/
theorem r3_value_not_even_integer :
    ¬ ∃ n : ℤ, (821 : ℚ) / 120 = 2 * n := by
  rintro ⟨n, hn⟩
  have h : (821 : ℚ) = 240 * n := by linarith [hn]
  have h2 : (821 : ℤ) = 240 * n := by exact_mod_cast h
  omega

/-- 順序による c₀ の 1 のずれは半周期位相の符号を反転する。
    θ = 0 の定義は順序の固定と組で意味をもつ。 -/
theorem ordering_shift_flips_phase (c0 : ℂ) :
    Complex.exp (-((Real.pi : ℂ) * Complex.I) * (c0 + 1)) =
      -Complex.exp (-((Real.pi : ℂ) * Complex.I) * c0) := by
  rw [mul_add, Complex.exp_add]
  have h : Complex.exp (-((Real.pi : ℂ) * Complex.I) * (1 : ℂ)) = -1 := by
    rw [mul_one, show -((Real.pi : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) from rfl,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [h]
  ring

end CFT.ThetaZero
