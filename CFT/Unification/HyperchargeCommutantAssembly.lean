/-
  超電荷の障害：so(4) の中の可換子の分類と左の作用

  四元数の左の掛け算 L(Im ℍ) が生成する SU(2) の生成子を
  L(i)、L(j)、L(k) とする。反対称行列 M が L(i)、L(j) と
  可換なら M は右の掛け算 R(Im ℍ) の元であり、L(k) とも
  可換である。逆に右の掛け算の元は反対称で、L(i)、L(j)、
  L(k) のすべてと可換である。したがって左の作用の中に
  独立な超電荷 Y になれる元は 0 しかなく、Q = T₃ + Y/2、
  T₃ = L(i)/2 に対して tr T₃²/tr Q² = 1、すなわち混合は
  生じない。独立な超電荷は右の作用からしか来ない。
-/
import CFT.Unification.HyperchargeObstructionAssembly

open Matrix CFT.VIIComm

namespace CFT.HyperchargeCommutantAssembly

/-- 種類：補助命題（生成子の完備性）。
    強さ：任意の 4×4 実行列について、L(i)、L(j) との可換性
    から L(k) = L(i)L(j) との可換性が従う。
    仮定：M が L(i) および L(j) と可換。 -/
theorem commutes_Lk (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hi : M * Lm 0 1 0 0 = Lm 0 1 0 0 * M)
    (hj : M * Lm 0 0 1 0 = Lm 0 0 1 0 * M) :
    M * Lm 0 0 0 1 = Lm 0 0 0 1 * M := by
  have hk : Lm 0 0 0 1 = Lm 0 1 0 0 * Lm 0 0 1 0 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Lm, Matrix.mul_apply, Fin.sum_univ_four]
  calc M * Lm 0 0 0 1 = M * (Lm 0 1 0 0 * Lm 0 0 1 0) := by rw [hk]
    _ = Lm 0 1 0 0 * (M * Lm 0 0 1 0) := by
        rw [← mul_assoc, hi, mul_assoc]
    _ = (Lm 0 1 0 0 * Lm 0 0 1 0) * M := by
        rw [hj, ← mul_assoc]
    _ = Lm 0 0 0 1 * M := by rw [hk]

/-- 種類：組立て定理（so(4) の中の可換子の分類、左の作用の
    自明性、混合なしの連言）。
    強さ：超電荷の候補は ℝ⁴ の回転の生成子、すなわち反対称な
    4×4 実行列 M とし、SU(2) の生成子は左の掛け算
    L(i)、L(j)、L(k) とする。この範囲では、M が生成子と
    可換であることと M が右の掛け算であることが両方向に
    示され、左の掛け算 L(0, a₁, a₂, a₃) が生成子と可換なら
    a₁ = a₂ = a₃ = 0 である。跡は ℝ⁴ への表現 L の上の跡、
    T₃ = L(i)/2、Q = T₃ + Y/2 とする。物理的な超電荷を
    so(4) の元と同定すること、および sin²θ_W をこの跡の比と
    同定することは入力であり、ここでは導かない。
    仮定：超電荷 Y は反対称行列 M と同定され（Y = M）、
    M は L(i)、L(j) と可換。左の掛け算
    L(0, a₁, a₂, a₃) は L(i)、L(j) と可換。
    sin²θ_W は跡の比 tr T₃²/tr Q² と同定される。
    結論：Y は右の掛け算 R(0, M₁₀, M₂₀, M₃₀) に等しく
    L(k) とも可換であり、逆に右の掛け算の元は反対称で
    L(i)、L(j)、L(k) のすべてと可換であり、
    a₁ = a₂ = a₃ = 0 で sin²θ_W = tr T₃²/tr Q² = 1。 -/
theorem hypercharge_obstruction_so4
    (Y M : Matrix (Fin 4) (Fin 4) ℝ) (hY : Y = M) (hM : Mᵀ = -M)
    (hiM : M * Lm 0 1 0 0 = Lm 0 1 0 0 * M)
    (hjM : M * Lm 0 0 1 0 = Lm 0 0 1 0 * M)
    (a1 a2 a3 : ℝ)
    (hi : Lm 0 a1 a2 a3 * Lm 0 1 0 0 = Lm 0 1 0 0 * Lm 0 a1 a2 a3)
    (hj : Lm 0 a1 a2 a3 * Lm 0 0 1 0 = Lm 0 0 1 0 * Lm 0 a1 a2 a3)
    (sinSq : ℝ)
    (hsin : sinSq
      = (Lm 0 (1 / 2) 0 0 * Lm 0 (1 / 2) 0 0).trace
          / ((Lm 0 (1 / 2) 0 0 + (1 / 2 : ℝ) • Lm 0 a1 a2 a3)
              * (Lm 0 (1 / 2) 0 0 + (1 / 2 : ℝ) • Lm 0 a1 a2 a3)).trace) :
    Y = Rm 0 (M 1 0) (M 2 0) (M 3 0)
      ∧ Y * Lm 0 0 0 1 = Lm 0 0 0 1 * Y
      ∧ (∀ b1 b2 b3 : ℝ,
          (Rm 0 b1 b2 b3)ᵀ = -Rm 0 b1 b2 b3
            ∧ Rm 0 b1 b2 b3 * Lm 0 1 0 0 = Lm 0 1 0 0 * Rm 0 b1 b2 b3
            ∧ Rm 0 b1 b2 b3 * Lm 0 0 1 0 = Lm 0 0 1 0 * Rm 0 b1 b2 b3
            ∧ Rm 0 b1 b2 b3 * Lm 0 0 0 1 = Lm 0 0 0 1 * Rm 0 b1 b2 b3)
      ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0
      ∧ sinSq = 1 := by
  obtain ⟨h1, h2, h3, htr⟩ :=
    CFT.HyperchargeObstructionAssembly.hypercharge_left_obstruction
      a1 a2 a3 hi hj
  have hyk : Y * Lm 0 0 0 1 = Lm 0 0 0 1 * Y := by
    rw [hY]
    exact commutes_Lk M hiM hjM
  refine ⟨hY.trans (commutant_so4 M hM hiM hjM), hyk, ?_,
    h1, h2, h3, hsin.trans htr⟩
  intro b1 b2 b3
  obtain ⟨hT, hbi, hbj⟩ := Rm_mem b1 b2 b3
  exact ⟨hT, hbi, hbj, commutes_Lk _ hbi hbj⟩

end CFT.HyperchargeCommutantAssembly
