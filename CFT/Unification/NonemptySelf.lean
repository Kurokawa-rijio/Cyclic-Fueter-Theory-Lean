import CFT.Foundations.HypothesisType
import CFT.Junction.RealFunctionJunction
import CFT.Quantum.MagneticChargeThermo
import CFT.Spherical.NeckDilatonEquation
import CFT.Unification.NonemptyYamabeNeckAssembly
import CFT.Unification.UnificationConsistencyChecks

/-!
# X.6 の行に名前がある定理（帽子・磁気・窓・接合の例の存在）自身の、仮定をみたす例
-/

open Real

namespace CFT.NonemptySelf

theorem half_pi : (0 : ℝ) < 1 * π / 2 := by linarith [pi_pos]
theorem half_pi_lt : 1 * π / 2 < (2 : ℝ) := by linarith [pi_lt_four]

theorem nv_Unify_nonempty_cap : hyp% CFT.Unify.nonempty_cap := ⟨⟨1, 0, trivial⟩, ⟨1, trivial⟩⟩
theorem nv_FixThermo_nonempty_magnetic : hyp% CFT.FixThermo.nonempty_magnetic := trivial
theorem nv_FixNeck_nonempty_window : hyp% CFT.FixNeck.nonempty_window := trivial
theorem nv_RJ_rj_color_nonempty : hyp% CFT.RJ.rj_color_nonempty := ⟨1, 1, 0, 2, trivial⟩
theorem nv_RJ_rj_slice_nonempty : hyp% CFT.RJ.rj_slice_nonempty := ⟨1, 0, 2, trivial⟩
theorem nv_RJ_rj_null_witness : hyp% CFT.RJ.rj_null_witness := ⟨1, one_ne_zero, 0, ⟨le_rfl, zero_le_one⟩, trivial⟩
theorem nv_NonemptyYamabeNeck_nonempty_color_explicit_witness : hyp% CFT.NonemptyYamabeNeck.nonempty_color_explicit_witness :=
  ⟨1, 1, 0, 2, one_pos, one_ne_zero, half_pi, half_pi_lt, trivial⟩
theorem nv_NonemptyYamabeNeck_nonempty_slice_explicit_witness : hyp% CFT.NonemptyYamabeNeck.nonempty_slice_explicit_witness :=
  ⟨1, 0, 2, one_pos, half_pi, half_pi_lt, trivial⟩

end CFT.NonemptySelf
