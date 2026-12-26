/-
  XIII.4-E（2）：四辺形の辺の貼り合わせ。

  面の辺を反時計回りに `side Φ i`（i = 0, 1, 2, 3、t ∈ [0, 1]）と書く。二つの辺が、同じ曲線を逆向きにたどる（x 方向の平行移動は許す）なら、
  測地的曲率の積分は打ち消す（`glue_cancel`）。
-/
import CFT.Geometry.NeckPatchGaussBonnet

namespace CFT.NeckPatch

open Set MeasureTheory

set_option maxHeartbeats 1000000

/-- 補題（軽）：同じ曲線を逆向きにたどると、測地的曲率の密度は符号が変わる -/
theorem kgd_reverse (z v a : ℂ) : kgd z (-v) a = -kgd z v a := by
  unfold kgd
  rw [div_neg, Complex.neg_im, Complex.neg_re]
  ring

/-- 面の四つの辺の曲率（反時計回り、定義） -/
noncomputable def sideK (Φ : ℝ × ℝ → ℂ) : Fin 4 → ℝ := ![kS Φ 0, kT Φ 1, -kS Φ 1, -kT Φ 0]

/-- 四つの辺の曲線、その速度と加速度（定義） -/
noncomputable def side (Φ : ℝ × ℝ → ℂ) (i : Fin 4) (t : ℝ) : ℂ := (![Φ (t, 0), Φ (1, t), Φ (1 - t, 1), Φ (0, 1 - t)] : Fin 4 → ℂ) i
noncomputable def sideV (Φ : ℝ × ℝ → ℂ) (i : Fin 4) (t : ℝ) : ℂ :=
  (![ds Φ (t, 0), dt Φ (1, t), -ds Φ (1 - t, 1), -dt Φ (0, 1 - t)] : Fin 4 → ℂ) i
noncomputable def sideA (Φ : ℝ × ℝ → ℂ) (i : Fin 4) (t : ℝ) : ℂ :=
  (![ds (ds Φ) (t, 0), dt (dt Φ) (1, t), ds (ds Φ) (1 - t, 1), dt (dt Φ) (0, 1 - t)] : Fin 4 → ℂ) i

theorem rev_deriv {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' (1 - t)) : HasDerivAt (fun t => g (1 - t)) (-g') t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id' t).const_sub 1
  exact (HasDerivAt.scomp t h h1).congr_deriv (by simp)

/-- 補題（中）：速度と加速度は、実際の微分 -/
theorem side_deriv {Φ : ℝ × ℝ → ℂ} (h : ContDiff ℝ 3 Φ) (i : Fin 4) (t : ℝ) :
    HasDerivAt (side Φ i) (sideV Φ i t) t ∧ HasDerivAt (sideV Φ i) (sideA Φ i t) t := by
  have d0 := h.differentiable (by norm_num)
  obtain ⟨c1, c2⟩ := smooth_ds (n := 2) h
  have d1 := c1.differentiable (by norm_num)
  have d2 := c2.differentiable (by norm_num)
  fin_cases i
  · exact ⟨(line_ds d0 t 0).1, (line_ds d1 t 0).1⟩
  · exact ⟨(line_ds d0 1 t).2, (line_ds d2 1 t).2⟩
  · exact ⟨rev_deriv (line_ds d0 (1 - t) 1).1, (rev_deriv (line_ds d1 (1 - t) 1).1).neg.congr_deriv (neg_neg _)⟩
  · exact ⟨rev_deriv (line_ds d0 0 (1 - t)).2, (rev_deriv (line_ds d2 0 (1 - t)).2).neg.congr_deriv (neg_neg _)⟩

theorem int_rev (f : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, f (1 - t) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => f t) 1]
  norm_num

/-- 補題（中）：辺の曲率は、曲線の速度と加速度からの積分 -/
theorem sideK_eq (Φ : ℝ × ℝ → ℂ) (i : Fin 4) : sideK Φ i = ∫ t in (0 : ℝ)..1, kgd (side Φ i t) (sideV Φ i t) (sideA Φ i t) := by
  fin_cases i
  · rfl
  · rfl
  · show -kS Φ 1 = ∫ t in (0 : ℝ)..1, kgd (Φ (1 - t, 1)) (-ds Φ (1 - t, 1)) (ds (ds Φ) (1 - t, 1))
    simp only [kgd_reverse]
    rw [intervalIntegral.integral_neg, int_rev fun t => kgd (Φ (t, 1)) (ds Φ (t, 1)) (ds (ds Φ) (t, 1))]
    rfl
  · show -kT Φ 0 = ∫ t in (0 : ℝ)..1, kgd (Φ (0, 1 - t)) (-dt Φ (0, 1 - t)) (dt (dt Φ) (0, 1 - t))
    simp only [kgd_reverse]
    rw [intervalIntegral.integral_neg, int_rev fun t => kgd (Φ (0, t)) (dt Φ (0, t)) (dt (dt Φ) (0, t))]
    rfl

/-- 定理（重）：貼り合わせた辺では、曲率が打ち消す -/
theorem glue_cancel {Φ Ψ : ℝ × ℝ → ℂ} (hΦ : ContDiff ℝ 3 Φ) (hΨ : ContDiff ℝ 3 Ψ) {i j : Fin 4} {a : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, side Φ i t = side Ψ j (1 - t) + a) : sideK Φ i + sideK Ψ j = 0 := by
  have v : ∀ t ∈ Ioo (0 : ℝ) 1, sideV Φ i t = -sideV Ψ j (1 - t) := fun t ht => by
    refine (side_deriv hΦ i t).1.unique (((rev_deriv (side_deriv hΨ j (1 - t)).1).add_const (a : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact h u ⟨hu.1.le, hu.2.le⟩
  have w : ∀ t ∈ Ioo (0 : ℝ) 1, sideA Φ i t = sideA Ψ j (1 - t) := fun t ht => by
    refine (side_deriv hΦ i t).2.unique
      (((rev_deriv (side_deriv hΨ j (1 - t)).2).neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact v u hu
  have e : ∫ t in (0 : ℝ)..1, kgd (side Φ i t) (sideV Φ i t) (sideA Φ i t)
      = ∫ t in (0 : ℝ)..1, -kgd (side Ψ j (1 - t)) (sideV Ψ j (1 - t)) (sideA Ψ j (1 - t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_not_mem volume] with t ht hm
    rw [uIoc_of_le zero_le_one] at hm
    have h1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 ht⟩
    rw [h t ⟨hm.1.le, hm.2⟩, v t h1, w t h1, ← kgd_reverse]
    unfold kgd
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [sideK_eq, sideK_eq, e, intervalIntegral.integral_neg, int_rev fun t => kgd (side Ψ j t) (sideV Ψ j t) (sideA Ψ j t)]
  ring

/-- 面の次の角（反時計回り、定義）。辺 i は角 i から角 i + 1 へ向かう -/
def nxt {F : Type} (x : F × Fin 4) : F × Fin 4 := (x.1, x.2 + 1)

/-- 辺の貼り合わせから生じる、角の同一視（定義）：辺 a と辺 c（≠ a）が貼り合わさるとき、a の始点と c の終点は同じ。その同値関係 -/
inductive VRel {F E : Type} (e : F × Fin 4 → E) : F × Fin 4 → F × Fin 4 → Prop
  | refl (a) : VRel e a a
  | step (a c) : c ≠ a → e c = e a → VRel e a (nxt c)
  | symm {a b} : VRel e a b → VRel e b a
  | trans {a b c} : VRel e a b → VRel e b c → VRel e a c

theorem VRel.eq_of {F E V : Type} {e : F × Fin 4 → E} {v : F × Fin 4 → V} (h : ∀ a c, c ≠ a → e c = e a → v a = v (nxt c)) {x y}
    (k : VRel e x y) : v x = v y := by
  induction k with
  | refl a => rfl
  | step a c h1 h2 => exact h a c h1 h2
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

end CFT.NeckPatch

