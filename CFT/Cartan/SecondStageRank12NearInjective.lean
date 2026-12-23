/-
  x* の近傍での小行列の単射性と斉次方程式の解の一意性。
-/
import CFT.Cartan.SecondStageRank12NearStarForms

open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- x* の近傍で小行列は単射である（階数 12 の下半連続性による持ち上げ） -/
theorem injective_near :
    ∀ᶠ x in 𝓝 xStar, Function.Injective (fun v => minorC x *ᵥ v) :=
  RankLowerSemicontinuity.injective_near_of_det_ne_zero minorC
    minorC_continuous xStar minorC_star_det_ne_zero

/-- x* の近傍で小行列の斉次方程式の解は零だけである -/
theorem eq_zero_near :
    ∀ᶠ x in 𝓝 xStar, ∀ v : Fin 12 → ℝ, minorC x *ᵥ v = 0 → v = 0 :=
  RankLowerSemicontinuity.eq_zero_near_of_det_ne_zero minorC
    minorC_continuous xStar minorC_star_det_ne_zero


end CFT.Cartan.SecondStageRank12Near
