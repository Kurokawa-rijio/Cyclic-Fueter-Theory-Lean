import CFT.Quantum.MeronHeadline
import CFT.Quantum.MeronLevels
import CFT.Quantum.FwBetaNeckAssembly
import CFT.Foundations.HypothesisType

/-!
# V.7′ の定理の仮定をみたす例
-/

open Real Filter Topology

namespace CFT.NonemptyV7p

set_option maxHeartbeats 0

open CFT.MeronSpectrum CFT.Sl2Strings

/-- 随伴表現は水準 2 の例 -/
theorem lev2 : Level ad1 ad2 ad3 2 := ⟨ad_su2, by simp, ⟨_, ad_prim⟩⟩

theorem nv_scalar_spectrum : hyp% CFT.MeronSpectrum.scalar_spectrum := ⟨T3, inferInstance, inferInstance, ad1, ad2, ad3, 2, lev2, trivial⟩
theorem nv_vector_spectrum : hyp% CFT.MeronSpectrum.vector_spectrum := ⟨T3, inferInstance, inferInstance, ad1, ad2, ad3, 2, lev2, trivial⟩
theorem nv_level : hyp% CFT.MeronLevels.level := ⟨1, 1, le_refl 1, trivial⟩
theorem nv_vector_functions : hyp% CFT.MeronLevels.vector_functions := ⟨1, 1, le_refl 1, trivial⟩
theorem nv_scalar_functions : hyp% CFT.MeronLevels.scalar_functions := ⟨1, 1, le_refl 1, trivial⟩
theorem nv_qq_prim : hyp% CFT.MeronFields.qq_prim := ⟨1, 1, le_refl 1, trivial⟩
theorem nv_qq_independent : hyp% CFT.MeronFields.qq_independent := ⟨1, trivial⟩
theorem nv_mag_expand : hyp% CFT.MeronAction.Fields.mag_expand := ⟨CFT.MeronFields.Nf, inferInstance, inferInstance, CFT.MeronFields.s3, 0, 0, 0, 1, trivial⟩
theorem nv_lag_expand : hyp% CFT.MeronAction.Fields.lag_expand :=
  ⟨CFT.MeronFields.Nf, inferInstance, inferInstance, CFT.MeronFields.s3, 0, 0, 0, 0, 0, 0, 0, 0, trivial⟩
theorem nv_ghost : hyp% CFT.MeronAction.Fields.ghost := ⟨CFT.MeronFields.Nf, inferInstance, inferInstance, CFT.MeronFields.s3, 0, 0, trivial⟩
theorem nv_Emer_lim : hyp% CFT.MeronModeCount.Emer_lim := ⟨1 / 2, by norm_num, le_refl _, trivial⟩
theorem nv_reindex : hyp% CFT.MeronModeCount.reindex := ⟨fun _ => 0, 0, trivial⟩
theorem nv_meron_energy : hyp% CFT.MeronModeCount.meron_energy := trivial
theorem nv_meron_log : hyp% CFT.MeronModeSum.meron_log := trivial
theorem nv_background_energy : hyp% CFT.MeronHeadline.background_energy := ⟨1, trivial⟩
theorem nv_v7p_headline : hyp% CFT.MeronHeadline.v7p_headline := by
  have k := (CFT.MeronHeadline.v7p_headline.2.2.1 1 1 1 exp exp exp exp (exp 0) 0 one_pos (hasDerivAt_exp 0) (hasDerivAt_exp 0) (hasDerivAt_exp 0)
    (hasDerivAt_exp 0) (exp_pos 0) _ rfl).1
  nonvac_split
  all_goals first
    | exact ⟨1, 1, 1, 1, 0, 0, 0, one_pos, one_pos, trivial⟩
    | exact ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, 2, one_lt_two, trivial⟩
    | exact ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, trivial⟩
    | exact ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, 0, 0, 0, trivial⟩
    | exact ⟨1, 1, 1, exp, exp, exp, exp, exp 0, 0, one_pos, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, exp_pos 0, _, rfl, trivial⟩
    | exact ⟨1, 1, 1, exp, exp, exp, exp, exp 0, 0, one_pos, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, exp_pos 0, _, rfl, _,
        (exp_pos 0).ne', k, trivial⟩
    | exact ⟨1, 1, 1, 0, one_pos, one_ne_zero, one_pos, by simp, trivial⟩
    | exact ⟨1, 1, 1, 0, one_pos, one_ne_zero, one_pos, by simp, 1 / 2, by norm_num, by norm_num, trivial⟩
theorem nv_total_conserved_at : hyp% CFT.CapStress.total_conserved_at := by
  have k := (CFT.CapStress.total_conserved_at (a := exp) (a1 := exp) (a2 := exp) (a3 := exp) (t := 0) 1 1 1 1 (hasDerivAt_exp 0) (hasDerivAt_exp 0)
    (hasDerivAt_exp 0) (hasDerivAt_exp 0) (exp_pos 0).ne').1
  nonvac_split
  all_goals first
    | exact ⟨exp, exp, exp, exp, exp 0, 0, 1, 1, 1, 1, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, (exp_pos 0).ne', trivial⟩
    | exact ⟨exp, exp, exp, exp, exp 0, 0, 1, 1, 1, 1, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, hasDerivAt_exp 0, (exp_pos 0).ne', _,
        (exp_pos 0).ne', k, trivial⟩
theorem nv_cap_conserved : hyp% CFT.CapStress.cap_conserved := ⟨1, 1, 1, 1, 1, 0, one_pos, by simp, trivial⟩

end CFT.NonemptyV7p
