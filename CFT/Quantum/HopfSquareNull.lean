/-
  IX.34 の 2 段目:S³ の中では、2 次元以下の媒介変数の族を、値 1 の点を止めたまま 1 につぶせる(π₂(S³) = 0 の中身)

  E を次元 2 以下の実ベクトル空間、q : E → S³ ⊂ ℍ を連続とする。連続な H : ℝ × E → S³ で
    H(0, x) = q(x)、H(1, x) = 1、q(x) = 1 なら H(t, x) = 1(すべての t)
  となるものがある(`null_rel`)。正方形の縁で q = 1 なら、縁を止めた変形になる。

  作り方:q を滑らかな写像で近似し、小さい v を引いて、|p − q| < 1/2 で決して実数にならない p を作る(`exists_approx`)。
  (x, s) ↦ (近似の値) + s の像は 3 次元以下で ℍ は 4 次元だから、像の外の v が 0 のいくらでも近くにある。
  ρ = min(1, |1 − q|)、p' = (1 − ρ)·1 + ρ p とおくと |p' − q| < 1 で、q = 1 の点では p' = 1。
  H は線分 q → p' → 1 を長さで割ったもの。前半は |p' − q| < 1 = |q| から、後半は p が実数でないことから、0 を通らない。

  断り:
    * 次元の条件は dim E + 1 < 4 の所で効く。3 次元では一般に偽(S³ を 1 回覆う写像)
    * Mathlib のホモトピー群についての定理ではない。正方形の上の写像に使うには、正方形への射影で E 全体に延ばす。
      止まるのは q = 1 の点だけなので、縁の値が 1 になるようにしてから使う
-/
import CFT.Quantum.HopfLift
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Module

namespace CFT.HopfDeg

open Quaternion Set Module
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- 次元 2 以下の族の、誤差 1/2 未満で実数値をとらない近似 -/
theorem exists_approx (hE : finrank ℝ E ≤ 2) {q : E → ℍ[ℝ]} (hq : Continuous q) :
    ∃ p : E → ℍ[ℝ], Continuous p ∧ (∀ x, ‖p x - q x‖ < 1 / 2) ∧ ∀ x (s : ℝ), p x ≠ s • 1 := by
  obtain ⟨g, hg⟩ := exists_smooth_forall_mem_convex_of_local_const 𝓘(ℝ, E)
    (t := fun x => Metric.ball (q x) (1 / 4)) (fun x => convex_ball _ _) (fun x => ⟨q x, by
      have h : ∀ᶠ y in nhds x, dist (q y) (q x) < 1 / 4 :=
        (Metric.tendsto_nhds.mp hq.continuousAt) (1 / 4) (by norm_num)
      filter_upwards [h] with y hy
      rwa [Metric.mem_ball, dist_comm]⟩)
  have hgs : ContDiff ℝ 1 g := g.contMDiff.contDiff.of_le (mod_cast le_top)
  have hf : ContDiff ℝ 1 (fun z : E × ℝ => g z.1 + z.2 • (1 : ℍ[ℝ])) :=
    (hgs.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hd : finrank ℝ (E × ℝ) < finrank ℝ ℍ[ℝ] := by
    rw [Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]; omega
  obtain ⟨v, hv1, hv2⟩ := (hf.dense_compl_range_of_finrank_lt_finrank hd).exists_mem_open
    Metric.isOpen_ball ⟨(0 : ℍ[ℝ]), Metric.mem_ball_self (show (0 : ℝ) < 1 / 4 by norm_num)⟩
  refine ⟨fun x => g x - v, hgs.continuous.sub continuous_const, fun x => ?_, fun x s hs => ?_⟩
  · have h1 : ‖g x - q x‖ < 1 / 4 := by have := hg x; rwa [Metric.mem_ball, dist_eq_norm] at this
    have h2 : ‖v‖ < 1 / 4 := by rwa [Metric.mem_ball, dist_zero_right] at hv2
    calc ‖g x - v - q x‖ = ‖(g x - q x) - v‖ := by congr 1; abel
      _ ≤ ‖g x - q x‖ + ‖v‖ := norm_sub_le _ _
      _ < 1 / 2 := by linarith
  · refine hv1 ⟨(x, -s), ?_⟩
    have hs' : g x - v = s • 1 := hs
    have h : g x = s • 1 + v := by rw [← hs']; abel
    show g x + (-s) • (1 : ℍ[ℝ]) = v
    rw [h, neg_smul]; abel

/-- **S³ の中の 2 次元以下の族は、値 1 の点を止めて 1 につぶせる** -/
theorem null_rel (hE : finrank ℝ E ≤ 2) {q : E → ℍ[ℝ]} (hq : Continuous q)
    (h1 : ∀ x, ‖q x‖ = 1) :
    ∃ H : ℝ × E → ℍ[ℝ], Continuous H ∧ (∀ z, ‖H z‖ = 1) ∧ (∀ x, H (0, x) = q x)
      ∧ (∀ x, H (1, x) = 1) ∧ ∀ x, q x = 1 → ∀ t, H (t, x) = 1 := by
  obtain ⟨p, hp, hpq, hpr⟩ := exists_approx hE hq
  let ρ : E → ℝ := fun x => min 1 ‖1 - q x‖
  let a : ℝ → ℝ := fun t => min 1 (max 0 (2 * t))
  let b : ℝ → ℝ := fun t => max 0 (min 1 (2 * t - 1))
  let p' : E → ℍ[ℝ] := fun x => (1 - ρ x) • 1 + ρ x • p x
  let W : ℝ × E → ℍ[ℝ] := fun z =>
    (1 - b z.1) • ((1 - a z.1) • q z.2 + a z.1 • p' z.2) + b z.1 • 1
  have hρ : Continuous ρ := by fun_prop
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have hp' : Continuous p' := by fun_prop
  have hW : Continuous W := by fun_prop
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => le_min zero_le_one (norm_nonneg _)
  have hρ1 : ∀ x, ρ x ≤ 1 := fun x => min_le_left _ _
  have ha0 : ∀ t, 0 ≤ a t := fun t => le_min zero_le_one (le_max_left _ _)
  have ha1 : ∀ t, a t ≤ 1 := fun t => min_le_left _ _
  have hclose : ∀ x, ‖p' x - q x‖ < 1 := by
    intro x
    have e : p' x - q x = (1 - ρ x) • (1 - q x) + ρ x • (p x - q x) := by
      simp only [p', smul_sub, sub_smul, one_smul]; abel
    have h2 : ‖p' x - q x‖ ≤ (1 - ρ x) * ‖1 - q x‖ + ρ x * ‖p x - q x‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hρ0 x),
        Real.norm_of_nonneg (sub_nonneg.mpr (hρ1 x))]
    have h3 := hpq x
    have h4 := norm_nonneg (p x - q x)
    rcases le_total 1 ‖1 - q x‖ with h | h
    · have hr : ρ x = 1 := min_eq_left h
      rw [hr] at h2; linarith
    · have hr : ρ x = ‖1 - q x‖ := min_eq_right h
      rw [hr] at h2
      have h5 := norm_nonneg (1 - q x)
      nlinarith [sq_nonneg (‖1 - q x‖ - 1 / 2)]
  have hW0 : ∀ z, W z ≠ 0 := by
    rintro ⟨t, x⟩ h0
    rcases (ha1 t).lt_or_eq with hlt | heq
    · -- 前半:q と p' を結ぶ線分
      have h2t : 2 * t < 1 := by
        by_contra hc
        push_neg at hc
        have : a t = 1 := min_eq_left (hc.trans (le_max_right _ _))
        linarith
      have hb0 : b t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      have e : W (t, x) = q x + a t • (p' x - q x) := by
        simp only [W, hb0, sub_zero, one_smul, zero_smul, add_zero, smul_sub, sub_smul]; abel
      rw [e] at h0
      have h3 : q x = -(a t • (p' x - q x)) := eq_neg_of_add_eq_zero_left h0
      have h4 : ‖q x‖ = a t * ‖p' x - q x‖ := by
        rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg (ha0 t), ← h3]
      rw [h1] at h4
      have h5 := hclose x
      nlinarith [norm_nonneg (p' x - q x), ha0 t]
    · -- 後半:p' と 1 を結ぶ線分
      have e : W (t, x) = ((1 - b t) * (1 - ρ x) + b t) • (1 : ℍ[ℝ]) + ((1 - b t) * ρ x) • p x := by
        simp only [W, p', heq]
        module
      rw [e] at h0
      by_cases hc : (1 - b t) * ρ x = 0
      · rw [hc, zero_smul, add_zero] at h0
        have h2 : (1 - b t) * (1 - ρ x) + b t = 1 := by linear_combination -hc
        rw [h2, one_smul] at h0
        exact one_ne_zero h0
      · refine hpr x (-(((1 - b t) * ρ x)⁻¹ * ((1 - b t) * (1 - ρ x) + b t))) ?_
        have h2 : ((1 - b t) * ρ x) • p x = -(((1 - b t) * (1 - ρ x) + b t) • (1 : ℍ[ℝ])) :=
          eq_neg_of_add_eq_zero_right h0
        calc p x = ((1 - b t) * ρ x)⁻¹ • (((1 - b t) * ρ x) • p x) := by
              rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun z => ‖W z‖⁻¹ • W z, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hW.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hW0 z)).smul hW
  · intro z
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hW0 z))]
  · intro x
    have e : W (0, x) = q x := by simp [W, a, b]
    show ‖W (0, x)‖⁻¹ • W (0, x) = q x
    rw [e, h1, inv_one, one_smul]
  · intro x
    have hb1 : b 1 = 1 := by simp only [b]; norm_num
    have e : W (1, x) = 1 := by simp only [W, hb1, sub_self, zero_smul, zero_add, one_smul]
    show ‖W (1, x)‖⁻¹ • W (1, x) = 1
    rw [e, norm_one, inv_one, one_smul]
  · intro x hx t
    have hr : ρ x = 0 := by simp [ρ, hx]
    have e : W (t, x) = 1 := by
      simp only [W, p', hr, hx, sub_zero, one_smul, zero_smul, add_zero, ← add_smul, sub_add_cancel]
    show ‖W (t, x)‖⁻¹ • W (t, x) = 1
    rw [e, norm_one, inv_one, one_smul]

end CFT.HopfDeg
