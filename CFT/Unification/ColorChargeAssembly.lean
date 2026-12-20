/-
  Witten 型 ansatz における色電荷の接合面での保存の組立て。

  接続が両側とも同じ生成子に比例する A_t = a₀T、A_r = a₁T の形では
  交換子 [A_t, A_r] が消え、F_tr = (∂_t a₁ − ∂_r a₀)T である。
  純粋に磁気的な配位 a₀ = a₁ = 0 では ∂_t a₁ と ∂_r a₀ も消えるので、
  接合面の両側で F_tr = 0 となり、色電荷 Q^a = 4πr²E_r^a は両側とも
  0 で、その跳びも 0 である。
-/
import CFT.Unification.ClaimAssemblyX
import CFT.Unification.UnificationConsistencyChecks

open Real

namespace CFT.ColorChargeAssembly

/-- 種類：組立て定理（Witten 型 ansatz における色電荷の接合面での保存）。
    強さ：`CFT.FixUnify.witten_Ftr`（交換子の消滅）、
    `CFT.Unify.color_charge_zero`（成分ごとの電荷の消滅）、
    `CFT.ClaimAssemblyX.color_charge_jump_zero`（跳びの消滅）の合成。
    電場の係数 ∂_t a₁ − ∂_r a₀ が消えることは仮定せず、
    a₀ = a₁ = 0 から微分の唯一性で導く。ansatz が Yang–Mills 方程式の
    無矛盾な切り詰めであること、Gauss の法則そのもの、球面積分
    ∮ E_r^a が 4πr²E_r^a に帰着することは型に含めない。
    仮定：接合面の両側で a₀、a₁ が恒等的に 0 であること（純粋に磁気的な
    配位）、その微分の値、電場の成分が
    E_r^a = (∂_t a₁ − ∂_r a₀)c^a と書けること（c^a は生成子の成分）。
    結論：両側で F_tr = 0、色電荷 Q^a = 4πr²E_r^a が両側とも 0、
    その跳び Q₊^a − Q₋^a も 0 である。 -/
theorem color_charge_conserved_at_junction {n m : Type*} [Fintype n] [Fintype m]
    (TL : Matrix n n ℝ) (TR : Matrix m m ℝ) (rL rR : ℝ)
    (a0L a1L a0R a1R : ℝ → ℝ) (tL rLp tR rRp : ℝ)
    (a0rL a1tL a0rR a1tR : ℝ)
    (ha0L : ∀ x, a0L x = 0) (ha1L : ∀ x, a1L x = 0)
    (ha0R : ∀ x, a0R x = 0) (ha1R : ∀ x, a1R x = 0)
    (hda0L : HasDerivAt a0L a0rL rLp) (hda1L : HasDerivAt a1L a1tL tL)
    (hda0R : HasDerivAt a0R a0rR rRp) (hda1R : HasDerivAt a1R a1tR tR)
    (ErL ErR cL cR : Fin 3 → ℝ)
    (hErL : ∀ a, ErL a = (a1tL - a0rL) * cL a)
    (hErR : ∀ a, ErR a = (a1tR - a0rR) * cR a) :
    (a1tL • TL - a0rL • TL + ((a0L rLp • TL) * (a1L tL • TL)
        - (a1L tL • TL) * (a0L rLp • TL)) = 0)
      ∧ (a1tR • TR - a0rR • TR + ((a0R rRp • TR) * (a1R tR • TR)
        - (a1R tR • TR) * (a0R rRp • TR)) = 0)
      ∧ (∀ a, 4 * π * rL ^ 2 * ErL a = 0)
      ∧ (∀ a, 4 * π * rR ^ 2 * ErR a = 0)
      ∧ (∀ a, 4 * π * rR ^ 2 * ErR a - 4 * π * rL ^ 2 * ErL a = 0) := by
  have hzero : ∀ (f : ℝ → ℝ) (f' x : ℝ), (∀ y, f y = 0) →
      HasDerivAt f f' x → f' = 0 := by
    intro f f' x hf hd
    have e : f = fun _ => (0 : ℝ) := funext hf
    rw [e] at hd
    exact hd.unique (hasDerivAt_const x (0 : ℝ))
  have ha0rL : a0rL = 0 := hzero a0L a0rL rLp ha0L hda0L
  have ha1tL : a1tL = 0 := hzero a1L a1tL tL ha1L hda1L
  have ha0rR : a0rR = 0 := hzero a0R a0rR rRp ha0R hda0R
  have ha1tR : a1tR = 0 := hzero a1R a1tR tR ha1R hda1R
  have hcoeffL : a1tL - a0rL = 0 := by rw [ha1tL, ha0rL, sub_zero]
  have hcoeffR : a1tR - a0rR = 0 := by rw [ha1tR, ha0rR, sub_zero]
  have hjump := CFT.ClaimAssemblyX.color_charge_jump_zero TL TR rL rR
    (a0L rLp) (a1L tL) a0rL a1tL (a0R rRp) (a1R tR) a0rR a1tR
    hcoeffL hcoeffR
  have hErL0 : ∀ a, ErL a = 0 := by
    intro a
    rw [hErL a, hcoeffL, zero_mul]
  have hErR0 : ∀ a, ErR a = 0 := by
    intro a
    rw [hErR a, hcoeffR, zero_mul]
  have hQL : ∀ a, 4 * π * rL ^ 2 * ErL a = 0 :=
    CFT.Unify.color_charge_zero rL ErL hErL0
  have hQR : ∀ a, 4 * π * rR ^ 2 * ErR a = 0 :=
    CFT.Unify.color_charge_zero rR ErR hErR0
  exact ⟨hjump.1, hjump.2.1, hQL, hQR,
    fun a => by rw [hQR a, hQL a, sub_zero]⟩

end CFT.ColorChargeAssembly
