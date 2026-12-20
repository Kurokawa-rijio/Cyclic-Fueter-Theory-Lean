/-
  左の作用だけでは独立な超電荷を作れないことの組立て

  四元数の左の掛け算 L(Im ℍ) の元 Y が SU(2)_L の生成子
  L(i)、L(j) と可換なら Y = 0 である。したがって電荷は
  Q = T₃ + Y/2 = T₃ となり、Weinberg 角の比
  tr T₃²/tr Q² は 1 で、混合は生じない。
-/
import CFT.Foundations.QuaternionCommutantSO4

open Matrix CFT.VIIComm

namespace CFT.HyperchargeObstructionAssembly

/-- 種類：組立て定理（中心の自明性から混合なしまで）。
    強さ：Y は左の作用の元 L(0, a₁, a₂, a₃) に限る。一般の
    so(4) の元で L(i)、L(j) と可換なものは右の掛け算に限る
    ことは別の定理であり、ここでは使わない。跡は ℝ⁴ への
    表現 L の上の跡、T₃ = L(i)/2 とする。
    仮定：Y が L(i) および L(j) と可換。
    結論：a₁ = a₂ = a₃ = 0 で、Q = T₃ + Y/2 に対して
    tr T₃²/tr Q² = 1。 -/
theorem hypercharge_left_obstruction (a1 a2 a3 : ℝ)
    (hi : Lm 0 a1 a2 a3 * Lm 0 1 0 0 = Lm 0 1 0 0 * Lm 0 a1 a2 a3)
    (hj : Lm 0 a1 a2 a3 * Lm 0 0 1 0 = Lm 0 0 1 0 * Lm 0 a1 a2 a3) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧
      (Lm 0 (1 / 2) 0 0 * Lm 0 (1 / 2) 0 0).trace
        / ((Lm 0 (1 / 2) 0 0 + (1 / 2 : ℝ) • Lm 0 a1 a2 a3)
            * (Lm 0 (1 / 2) 0 0 + (1 / 2 : ℝ) • Lm 0 a1 a2 a3)).trace = 1 := by
  obtain ⟨h1, h2, h3⟩ := no_hypercharge_left a1 a2 a3 hi hj
  subst h1; subst h2; subst h3
  have h0 : Lm 0 0 0 0 = (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Lm]
  rw [h0, smul_zero, add_zero]
  refine ⟨rfl, rfl, rfl, ?_⟩
  simpa using weinberg_left_only

end CFT.HyperchargeObstructionAssembly
