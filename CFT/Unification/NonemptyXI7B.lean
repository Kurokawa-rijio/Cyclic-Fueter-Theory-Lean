import CFT.Foundations.HypothesisType
import CFT.Quantum.MonopoleHeadline
import CFT.Quantum.CartesianSolution
import CFT.Quantum.MonopoleExplicitSolution

/-!
# XI.7-B の代表定理の仮定をみたす例

見出しの仮定は r ≠ 0 だけ。中心での滑らかさの仮定 SmoothCentre は、見出しの解がみたす。
-/

namespace CFT.NonemptyXI7B

open CFT.MonopoleCentre

theorem exHeadline : hyp% CFT.MonopoleCentre.xi7b_headline := by
  refine ⟨⟨1, one_ne_zero, trivial⟩, trivial, ⟨0, 0, trivial⟩, ⟨0, trivial⟩, ⟨0, 0, 0, trivial⟩, ⟨0, 0, trivial⟩⟩

theorem exSmooth : hyp% CFT.MonopoleCentre.hedgehog_smooth := by
  obtain ⟨ε₀, K, h0, -, X⟩ := exists_smooth_gravitating
  obtain ⟨W, W1, h, h1, m, σ, U, H, M, S, -, -, -, -, -, a⟩ := X (ε₀ / 2) (by linarith) (by linarith)
  exact ⟨⟨W, h, m, σ, U, H, M, S, a, 0, 0, trivial⟩, ⟨W, h, m, σ, U, H, M, S, a, 0, trivial⟩,
    ⟨W, h, m, σ, U, H, M, S, a, trivial⟩, ⟨W, h, m, σ, U, H, M, S, a, 0, trivial⟩⟩

/-- 直交座標の形の存在定理には仮定がない -/
theorem exCartesian : hyp% CFT.MonopoleCartesian.exists_cartesian := trivial

theorem exCartOfRadial : hyp% CFT.MonopoleCartesian.cart_of_radial := by
  obtain ⟨ε₀, K, h0, -, X⟩ := exists_smooth_gravitating
  obtain ⟨W, W1, h, h1, m, σ, U, H, M, S, R, -, -, -, -, a⟩ := X (ε₀ / 2) (by linarith) (by linarith)
  exact ⟨U, H, M, S, W, W1, h, h1, m, σ, (ε₀ / 2) ^ 2, a, R, 0, trivial⟩

theorem exUnique : hyp% CFT.MonopoleCartesian.exists_unique_explicit :=
  ⟨1 / 10 ^ 17, by norm_num, by norm_num, trivial⟩

end CFT.NonemptyXI7B
