import CFT.Quantum.VII4Headline
import CFT.Foundations.HypothesisType

/-!
# VII.4 の定理の仮定をみたす例
-/

open Real

namespace CFT.NonemptyVII4

open CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV CFT.EllipsoidSphere

/-- 球面の点 -/
noncomputable def w0 : Metric.sphere (0 : Eu 10) 1 := ⟨eb 0, by rw [mem_sphere_zero_iff_norm]; exact norm_eb 0⟩

theorem one_pos' : ∀ _j : Fin 10, (0 : ℝ) < 1 := fun _ => one_pos

theorem nv_vii4_expansion : hyp% CFT.EllipsoidSphere.vii4_expansion := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨EuclideanSpace ℝ d, inferInstance, inferInstance, γ, inferInstance, inferInstance, hγ, trivial⟩
theorem nv_vii4_local_min : hyp% CFT.EllipsoidSphere.vii4_local_min := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨EuclideanSpace ℝ d, inferInstance, inferInstance, γ, inferInstance, inferInstance, hγ, trivial⟩
theorem nv_vii4_round : hyp% CFT.EllipsoidSphere.vii4_round := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨EuclideanSpace ℝ d, inferInstance, inferInstance, γ, inferInstance, inferInstance, hγ, 1, one_pos, trivial⟩
theorem nv_mu_expand : hyp% CFT.EllipsoidSphere.mu_expand := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, inferInstance, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, bb, inferInstance, inferInstance, hγ, by norm_num, bb_sum, trivial⟩
theorem nv_Lam_expand : hyp% CFT.EllipsoidSphere.Lam_expand := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, inferInstance, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, bb, inferInstance, inferInstance, hγ, by norm_num, bb_sum, trivial⟩
theorem nv_lower : hyp% CFT.EllipsoidSphere.lower := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, inferInstance, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, bb, inferInstance, hγ, by norm_num, bb_sum, trivial⟩
theorem nv_mu_eq : hyp% CFT.EllipsoidSphere.mu_eq := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, inferInstance, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, fun _ => 1, hγ, one_pos', trivial⟩
theorem nv_Lam_cm : hyp% CFT.EllipsoidSphere.Lam_cm := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, inferInstance, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, fun _ => 1, by norm_num, 1, one_pos, one_pos', trivial⟩
theorem nv_dirac_link : hyp% CFT.EllipsoidSphere.dirac_link := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  obtain ⟨c, hA⟩ := isEll_diag (n := 9) (fun j => (fun _ => (1 : ℝ)) j ^ 2) fun j => pow_pos one_pos 2
  exact ⟨10, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, fun _ => 1, inferInstance, hγ, one_pos', c, hA, 0, w0, trivial⟩
theorem nv_gap : hyp% CFT.SphereCalc.SV.gap := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, EuclideanSpace ℝ d, inferInstance, inferInstance, inferInstance, γ, inferInstance, hγ, by norm_num, 0, fun _ => inner_zero_left _,
    fun _ => inner_zero_left _, trivial⟩
theorem nv_int_d : hyp% CFT.SphereCalc.int_d := ⟨10, inferInstance, fun _ => 1, Sm.const 1, 0, trivial⟩
theorem nv_Gam_Ws : hyp% CFT.EllipsoidSphere.Gam_Ws := by
  obtain ⟨d, _, _, γ, hγ⟩ := exists_cliff 10
  exact ⟨10, EuclideanSpace ℝ d, inferInstance, inferInstance, γ, bb, hγ, by norm_num, bb_sum, 0, trivial⟩

end CFT.NonemptyVII4
