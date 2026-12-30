import CFT.Foundations.HypothesisType
import CFT.Quantum.PiTwoHeadline

/-!
# IX.34 の代表定理の仮定をみたす例

はりねずみの式 genS と、その縁つき写像 genLoop(次数 1)。
-/

namespace CFT.NonemptyIX34

open CFT.HopfDeg Quaternion

theorem genLoop_eq (t : Fin 2 → unitInterval) :
    (genLoop t).1 = genS ((t 0 : ℝ), (t 1 : ℝ)) := by
  show gen (t 0) (t 1) = _
  rw [gen_eq, pj_of_mem (t 0).2, pj_of_mem (t 1).2]

theorem exHeadline : hyp% CFT.HopfDeg.ix34_headline := by
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨genLoop, genLoop, trivial⟩
  · exact ⟨genS, genS_contDiff, genS_sphere, genLoop, genLoop_eq, trivial⟩
  · exact ⟨genS, genS_contDiff, genS_sphere, genLoop, genLoop_eq, (1 / 2, 1 / 2), (1, 0), trivial⟩
  · exact ⟨qi, qi_sphere, trivial⟩
  · exact ⟨1, qi, norm_one, qi_sphere.norm, trivial⟩

theorem exCurv : hyp% CFT.HopfDeg.curv_eq := ⟨genS, genS_contDiff, genS_sphere, (1 / 2, 1 / 2), trivial⟩

end CFT.NonemptyIX34
