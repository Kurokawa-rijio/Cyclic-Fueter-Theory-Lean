import CFT.Foundations.HypothesisType
import CFT.Quantum.AffineHeadline

/-!
# VI.6 の定理の仮定をみたす例（標準の表現 S と、S から S への恒等写像）
-/

open MeasureTheory

namespace CFT.NonemptyVI6

set_option maxHeartbeats 0

open CFT.PhysInner

theorem id_ne : (ContinuousLinearMap.id ℂ L2R) ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : L2R)
  exact hx (congrArg (fun A : L2R →L[ℂ] L2R => A x) h)

theorem gen0 : (0 : L2R) =ᵐ[volume] fun u => ((Real.exp u : ℝ) : ℂ) * (0 : L2R) u := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h
  rw [h, Pi.zero_apply, mul_zero]

theorem exClassification : hyp% CFT.PhysInner.classification :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, S, inferInstance, S_irred, trivial⟩

theorem exInnerUnique : hyp% CFT.PhysInner.inner_unique :=
  ⟨L2R, L2R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, S, S_irred,
    ContinuousLinearMap.id ℂ L2R, id_ne, fun _ _ _ => rfl, fun _ _ => rfl, trivial⟩

theorem exHeadline : hyp% CFT.PhysInner.vi6_headline := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 1, 1, 1, 1, 1, one_pos, one_ne_zero, trivial⟩
  · exact ⟨1, 1, 1, one_pos, one_pos, trivial⟩
  · exact ⟨fun _ => 0, trivial⟩
  · exact ⟨1, 1, fun _ => 0, 0, trivial⟩
  · exact ⟨1, fun _ => 0, 0, trivial⟩
  · exact ⟨0, le_rfl, 0, trivial⟩
  · exact ⟨0, 0, trivial⟩
  · exact ⟨0, 0, gen0, trivial⟩
  · exact trivial
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, L2R, inferInstance, inferInstance, inferInstance, S, S,
      ContinuousLinearMap.id ℂ L2R, S_irred, id_ne, fun _ _ _ => rfl, fun _ _ => rfl, trivial⟩

end CFT.NonemptyVI6
