import CFT.Foundations.HypothesisType
import CFT.Unification.StandardEmbeddingHeadline

/-!
# VIII.2 の代表定理の仮定をみたす例

首の枠(半径 1、実際の C^∞ 関数)、H = 0、s = 1/2。
-/

namespace CFT.NonemptyVIII2

open CFT.BdR

theorem alt0 : Alt3 (fun _ _ _ : Fin 4 => (0 : CFT.SmoothBridge.SmOn neckDom)) :=
  ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩

theorem exHeadline : hyp% CFT.BdR.viii2_headline := by
  refine ⟨?_, ?_⟩
  · exact ⟨Fin 4, inferInstance, inferInstance, CFT.SmoothBridge.SmOn neckDom, inferInstance,
      inferInstance, neckFrame one_ne_zero, Fin 1, inferInstance, inferInstance, fun _ _ _ => 0,
      alt0, 1 / 2, 0, 1, 1, 1, trivial⟩
  · exact ⟨Fin 4, inferInstance, inferInstance, CFT.SmoothBridge.SmOn neckDom, inferInstance,
      inferInstance, neckFrame one_ne_zero, Fin 1, inferInstance, inferInstance, fun _ _ _ => 0,
      alt0, 1 / 2, 0, 1, 1, 1, 0, trivial⟩

end CFT.NonemptyVIII2
