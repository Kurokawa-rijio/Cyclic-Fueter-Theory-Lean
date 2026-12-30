/-
  XI.7-B の補い:0 < ε < 10⁻¹⁶ のすべてで、4 次元の方程式の全成分をみたす滑らかな単極子がある

  exists_explicit(動径の方程式の解)に、4 次元の方程式(four_dim_of_radial)、中心での滑らかさ(smooth_centre)、
  直交座標の形(cart_of_radial、cart_smooth)を合わせる。exists_unique_explicit では、その解が平坦な解のまわりの半径 9ε の
  重みつきの球(InBall)の中にあり、球の中の σ → 1 となる動径の方程式の解はこれだけであることも、同じ解について述べる。

  断り:静的、電場なし、ゲージ結合 1、Higgs の遠方の値 1、ポテンシャル 0。α² = 4πG = ε²。10⁻¹⁶ は証明の都合で決まる値である。
-/
import CFT.Quantum.MonopoleUniqueness
import CFT.Quantum.CartesianSolution

namespace CFT.MonopoleCartesian

open Set Filter Topology
open CFT.PsMonopole (RadialEYMH Near InBall exists_explicit fix_explicit radial_of_fix con_nine ball_of_good near_of_fix
  sM sS_tendsto rough_of_good unique_of_fix sN_eq gN_ge at_bd)
open CFT.MonopoleCentre (SmoothCentre smooth_centre)
open CFT.MonopoleFourDim (nn EYMH4 lap rad four_dim_of_radial)

/-- 0 < ε < 10⁻¹⁶ のすべてで、直交座標のすべての点で 4 次元の方程式の全成分をみたす、滑らかな単極子がある -/
theorem exists_solution_explicit {ε : ℝ} (he : 0 < ε) (he1 : ε < 1 / 10 ^ 16) :
    ∃ W W1 h h1 m σ U H M S : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ
      ∧ (∀ r, 0 < r → EYMH4 (ε ^ 2) (lap m σ) (rad m) W h r)
      ∧ Near (10 ^ 15 * ε ^ 2) W h m
      ∧ (∀ r, 0 < r → 1 / 2 ≤ nn m r) ∧ (Tendsto W atTop (𝓝 0) ∧ Tendsto h atTop (𝓝 1) ∧ Tendsto σ atTop (𝓝 1))
      ∧ SmoothCentre W h m σ U H M S
      ∧ (∀ X, CartEYMH (ε ^ 2) (gM (TT M S) (FF M)) (hA U) (hP H) X)
      ∧ ((∀ i j, ContDiff ℝ (⊤ : ℕ∞) (gM (TT M S) (FF M) i j)) ∧ (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (hA U i a))
        ∧ (∀ a, ContDiff ℝ (⊤ : ℕ∞) (hP H a)) ∧ ∀ X, 0 < vol (gM (TT M S) (FF M)) X) := by
  obtain ⟨W, W1, h, h1, m, σ, a1, a2, a3, a4, a5⟩ := exists_explicit he he1
  obtain ⟨U, H, M, S, a6⟩ := smooth_centre a1 (sq_nonneg ε) a2 (by positivity) a5 a3
  have l := a2.limits (by positivity)
  exact ⟨W, W1, h, h1, m, σ, U, H, M, S, a1, fun r hr => four_dim_of_radial a1 hr, a2, a3, ⟨l.2.1, l.2.2, a4⟩, a6,
    fun X => cart_of_radial a6 a1 X, cart_smooth a6⟩

/-- 0 < ε < 10⁻¹⁶ のすべてで、4 次元の方程式の全成分をみたす滑らかな単極子があり、それは半径 9ε の重みつきの球の中で、
    σ → 1 となる動径の方程式のただ一つの解である -/
theorem exists_unique_explicit {ε : ℝ} (he : 0 < ε) (he1 : ε < 1 / 10 ^ 16) :
    ∃ W W1 h h1 m σ U H M S : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ
      ∧ (∀ r, 0 < r → EYMH4 (ε ^ 2) (lap m σ) (rad m) W h r)
      ∧ Near (10 ^ 15 * ε ^ 2) W h m
      ∧ (∀ r, 0 < r → 1 / 2 ≤ nn m r) ∧ (Tendsto W atTop (𝓝 0) ∧ Tendsto h atTop (𝓝 1) ∧ Tendsto σ atTop (𝓝 1))
      ∧ SmoothCentre W h m σ U H M S
      ∧ (∀ X, CartEYMH (ε ^ 2) (gM (TT M S) (FF M)) (hA U) (hP H) X)
      ∧ ((∀ i j, ContDiff ℝ (⊤ : ℕ∞) (gM (TT M S) (FF M) i j)) ∧ (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (hA U i a))
        ∧ (∀ a, ContDiff ℝ (⊤ : ℕ∞) (hP H a)) ∧ ∀ X, 0 < vol (gM (TT M S) (FF M)) X)
      ∧ InBall ε W W1 h h1 m
      ∧ ∀ W' W1' h' h1' m' σ' : ℝ → ℝ, RadialEYMH (ε ^ 2) W' W1' h' h1' m' σ' → InBall ε W' W1' h' h1' m' →
        Tendsto σ' atTop (𝓝 1) → ∀ r, 0 < r → W' r = W r ∧ W1' r = W1 r ∧ h' r = h r ∧ h1' r = h1 r ∧ m' r = m r
          ∧ σ' r = σ r := by
  obtain ⟨hε, V, hV, hf, hu⟩ := fix_explicit he he1
  have a1 := radial_of_fix con_nine hε hV hf
  have a2 := near_of_fix he hε hV hf
  have a3 : ∀ r, 0 < r → 1 / 2 ≤ nn (sM ε V) r := fun r hr => by
    show 1 / 2 ≤ 1 - 2 * sM ε V r / r
    rw [sN_eq]; exact gN_ge hε hr (at_bd hV hr)
  obtain ⟨U, H, M, S, a6⟩ := smooth_centre a1 (sq_nonneg ε) a2 (by positivity) (rough_of_good hε hV) a3
  have l := a2.limits (by positivity)
  exact ⟨_, _, _, _, _, _, U, H, M, S, a1, fun r hr => four_dim_of_radial a1 hr, a2, a3,
    ⟨l.2.1, l.2.2, sS_tendsto hε hV⟩, a6, fun X => cart_of_radial a6 a1 X, cart_smooth a6, ball_of_good he hV,
    fun _ _ _ _ _ _ R I T => unique_of_fix he hε hV hf hu R I T⟩

end CFT.MonopoleCartesian
