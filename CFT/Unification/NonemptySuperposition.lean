import CFT.Foundations.HypothesisTypeBranch
import CFT.Unification.NonemptyHandE

/-!
# 倍率の足し算（XIV.8）の見出しの仮定をみたす例：枝ごとに見る

枝 (2) は背理法の途中の式で、Einstein–YM の方程式（8 番目の仮定）を外した残りに例があることを示す。
ほかの枝では仮定を全部残す。
-/

namespace CFT.NonemptySuperposition

open CFT.NonemptyHandE

theorem superposition_nonempty :
    hypExceptIn% CFT.Superposition.xiv8_superposition_headline 2 4 8 := by
  nonvac_split
  · exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, 1 / 2, 3 / 2, U0_mem, trivial⟩
  · exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, 1 / 2, 3 / 2, U0_mem, CFT.HypothesisType.sin_half_pos.ne', cos_th, trivial⟩
  · exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, ⟨_, U0_mem⟩, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, trivial⟩

end CFT.NonemptySuperposition
