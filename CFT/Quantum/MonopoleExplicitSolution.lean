/-
  XI.7-B の補い:0 < ε < 10⁻¹⁶ のすべてで、4 次元の方程式の全成分をみたす滑らかな単極子がある

  exists_explicit(動径の方程式の解)に、4 次元の方程式(four_dim_of_radial)、中心での滑らかさ(smooth_centre)、
  直交座標の形(cart_of_radial、cart_smooth)を合わせる。

  断り:静的、電場なし、ゲージ結合 1、Higgs の遠方の値 1、ポテンシャル 0。α² = 4πG = ε²。10⁻¹⁶ は証明の都合で決まる値である。
-/
import CFT.Quantum.MonopoleExplicit
import CFT.Quantum.CartesianSolution

namespace CFT.MonopoleCartesian

open Set Filter Topology
open CFT.PsMonopole (RadialEYMH Near exists_explicit)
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

end CFT.MonopoleCartesian
