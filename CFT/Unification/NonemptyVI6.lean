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

theorem zero_ae : (0 : L2R) =ᵐ[volume] fun _ => (0 : ℂ) := Lp.coeFn_zero ℂ 2 volume

theorem exPhysModel : hyp% CFT.PhysInner.phys_model :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, 0, trivial⟩

theorem exClassification : hyp% CFT.PhysInner.classification :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, S, inferInstance, S_irred, trivial⟩

theorem exInnerUnique : hyp% CFT.PhysInner.inner_unique :=
  ⟨L2R, L2R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, S, S_irred,
    ContinuousLinearMap.id ℂ L2R, id_ne, fun _ _ _ => rfl, fun _ _ => rfl, trivial⟩

theorem exIrred : hyp% CFT.PhysInner.S_irred := trivial

theorem exKhat : hyp% CFT.PhysInner.khat_sa :=
  ⟨L2R, inferInstance, inferInstance, S, inferInstance, trivial⟩

theorem exDhat : hyp% CFT.PhysInner.dhat_sa :=
  ⟨L2R, inferInstance, inferInstance, S, inferInstance, 1, one_ne_zero, trivial⟩

theorem exHalfPlane : hyp% CFT.PhysInner.half_plane :=
  ⟨1, 1, 9, 0, one_pos, one_pos, by norm_num, trivial⟩

theorem exHeadline : hyp% CFT.PhysInner.vi6_headline := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 1, 1, 1, 1, one_pos, one_ne_zero, trivial⟩
  · exact ⟨1, 1, 9, 0, one_pos, one_pos, by norm_num, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, S, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, S, 1, one_ne_zero, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, S, 0, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, S, 0, (khat S).map_zero, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, S, 0, 0, trivial⟩
  · exact trivial
  · exact ⟨1, 0, fun _ => 0, 0, trivial⟩
  · exact ⟨1, fun _ => 0, 0, 0, contDiff_const, HasCompactSupport.zero, zero_ae, by
      simp only [deriv_const']
      exact zero_ae, trivial⟩
  · exact ⟨0, fun _ => 0, 0, 0, hasDerivAt_const _ _, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, 1, 1, trivial⟩
  · exact ⟨L2R, inferInstance, inferInstance, inferInstance, L2R, inferInstance, inferInstance, inferInstance, S, S,
      ContinuousLinearMap.id ℂ L2R, S_irred, id_ne, fun _ _ _ => rfl, fun _ _ => rfl, trivial⟩

end CFT.NonemptyVI6
