import CFT.Foundations.HypothesisType
import CFT.Unification.StandardEmbeddingHeadline

/-!
# VIII.2 の代表定理の仮定をみたす例

首の枠(半径 1、実際の C^∞ 関数)、H = 0、s = 1/2。定理の仮定をみたす例であって、方程式の解の例ではない
(首は Ricci テンソルが 0 でないので、`viii2_headline` の同値の両辺はどちらも成り立たない)。H ≠ 0 の例でもない。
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

theorem exDumbbell : hyp% CFT.BdR.viii2_dumbbell := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨1, one_ne_zero, Fin 1, inferInstance, inferInstance, 1 / 2, 0, 0, trivial⟩
  · exact ⟨1, one_ne_zero, Fin 1, inferInstance, inferInstance, 1 / 2, trivial⟩
  · exact ⟨1, one_ne_zero, Fin 1, inferInstance, inferInstance, 1 / 2, 0, 0, 0, 0, trivial⟩
  · exact ⟨1, one_ne_zero, Fin 1, inferInstance, inferInstance, 1 / 2, 0, trivial⟩

theorem dH0 (a b c d : Fin 4) :
    (neckFrame one_ne_zero).dH (fun _ _ _ => 0) a b c d = 0 := by
  simp [OFrame.dH, OFrame.D3]

theorem exIdentity : hyp% CFT.BdR.OFrame.ymTor_eq :=
  ⟨Fin 4, inferInstance, CFT.SmoothBridge.SmOn neckDom, inferInstance, inferInstance,
    neckFrame one_ne_zero, fun _ _ _ => 0, alt0, dH0, 1 / 2, fun _ => 1, 0, 0, 1, trivial⟩

theorem capPt : (fun _ => 1 : Fin 4 → ℝ) ∈ capDom := by
  show (0 : ℝ) < 1 * 1 + 1 * 1 + 1 * 1 + 1 * 1
  norm_num

theorem neckPt : (fun _ => 1 : Fin 4 → ℝ) ∈ neckDom := by
  show (0 : ℝ) < 1 * 1 + 1 * 1 + 1 * 1
  norm_num

theorem exCapMetric : hyp% CFT.BdR.cap_metric := ⟨1, _, capPt, 1, 1, trivial⟩

theorem exNeckMetric : hyp% CFT.BdR.neck_metric := ⟨1, _, neckPt, 1, 1, trivial⟩

end CFT.NonemptyVIII2
