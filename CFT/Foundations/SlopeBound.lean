/-
  右の傾きの評価から増分の評価（道具）。

  f が [0, T] で連続で、各 t ∈ [0, T) で |f(t + h) − f(t)| ≤ Ch + M_t h²（h > 0 が小さいとき）なら |f(T) − f(0)| ≤ CT（`slope_bound`）。M_t は t によってよい。
-/
import Mathlib.Analysis.Calculus.MeanValue

namespace CFT.SlopeBound

open Set Filter Topology

theorem slope_bound {f : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hs : ∀ t ∈ Ico 0 T, ∃ M, ∀ᶠ z in 𝓝[>] t, |f z - f t| ≤ C * (z - t) + M * (z - t) ^ 2) : |f T - f 0| ≤ C * T := by
  have key : ∀ η : ℝ, 0 < η → |f T - f 0| ≤ (C + η) * T := fun η hη => by
    have h := image_norm_le_of_liminf_right_slope_norm_lt_deriv_boundary (f := fun t => f t - f 0) (f' := fun _ => C) (a := 0) (b := T)
      (hf.sub continuousOn_const) (fun t ht r hr => ?_) (B := fun t => (C + η) * t) (B' := fun _ => C + η) (by simp) (by fun_prop)
      (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (C + η)).hasDerivWithinAt) (fun t _ _ => lt_add_of_pos_right C hη) (right_mem_Icc.2 hT)
    · exact h
    · obtain ⟨M, hM⟩ := hs t ht
      refine Eventually.frequently ?_
      have l : Tendsto (fun z => C + M * (z - t)) (𝓝[>] t) (𝓝 C) :=
        ((by fun_prop : Continuous fun z => C + M * (z - t)).tendsto' t C (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [hM, l.eventually_lt_const hr, self_mem_nhdsWithin] with z h1 h2 h3
      have h4 : 0 < z - t := sub_pos.2 h3
      rw [slope_def_field]
      refine lt_of_le_of_lt ((div_le_iff₀ h4).2 ?_) h2
      show ‖f z - f 0‖ - ‖f t - f 0‖ ≤ (C + M * (z - t)) * (z - t)
      have h5 := norm_sub_norm_le (f z - f 0) (f t - f 0)
      rw [sub_sub_sub_cancel_right] at h5
      refine h5.trans ((Real.norm_eq_abs _).le.trans (h1.trans_eq ?_))
      ring
  have l : Tendsto (fun η : ℝ => (C + η) * T) (𝓝[>] 0) (𝓝 (C * T)) :=
    ((by fun_prop : Continuous fun η : ℝ => (C + η) * T).tendsto' 0 (C * T) (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto l (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)

end CFT.SlopeBound
