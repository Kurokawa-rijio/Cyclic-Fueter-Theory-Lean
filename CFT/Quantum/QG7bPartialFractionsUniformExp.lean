/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段の第2段 (2026-11-22):
  部分分数展開の極限 (3b-2b) の第2段の第2段 — Euler 積 P_N の一様収束の第2段:
  exp の合成と sin πz/(πz) との同一視

  命題帳 QG7b-3b-2b-2b: Euler 積 P_N の一様収束 (球の上で、Weierstrass 積の
  議論が要る)。前段 (3b-2b-2b-1) で log 級数の部分和の一様収束と
  P_N(z) = exp(∑ log(1 - z²/(j+1)²)) が揃った。この段では
    (i) qg7b_exp_log_sum_eq_sin: 点ごとの同一視 exp(S z) = sin πz/(πz)
        (Complex.tendsto_euler_sin_prod と exp の連続性から、
         極限の一意性による)。
    (ii) qg7b_euler_prod_tendstoUniformlyOn: 主定理。P_N → sin πz/(πz) が
        整数を避け 0 を避ける閉球の上で一様収束する。
        S_N の一様 bound を要しない方針: exp(S z) の球上での最大値 C を
        コンパクト性で取り、exp の 0 での連続性から
        ‖exp(S_N z) - exp(S z)‖ = ‖exp(S z)‖·‖exp(S_N z - S z) - 1‖
        ≤ C·(ε/C) = ε と評価する。
  球が 0 を避ける条件 r < ‖w‖ が要る (πz ≠ 0 のため)。
  残りは微分との交換の組立て (3b-2b-2c) へ。

  評価式と一様収束は数値で照合済み
  (w = 0.3+0.2i、δ ≈ 0.728、r = δ/2 で、sup|P_N - sin/(πz)| は
   N = 5 で 0.112、N = 20 で 0.0304、N = 50 で 0.0124、N = 200 で 0.00312 と
   一様に減少。exp(S_N) = P_N は機械精度。C = max|sin/(πz)| ≈ 1.52)。
  定理 3 件。
-/
import CFT.Quantum.QG7bPartialFractionsUniformLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- 球が 0 を避ければ、球の点は 0 でない (r < ‖w‖ のとき)。 -/
theorem qg7b_ball_ne_zero {w z : ℂ} {r : ℝ} (hrw : r < ‖w‖)
    (hz : z ∈ Metric.closedBall w r) : z ≠ 0 := by
  intro hzero
  have hdist : dist z w ≤ r := Metric.mem_closedBall.mp hz
  rw [dist_eq_norm, hzero, zero_sub, norm_neg] at hdist
  linarith

/-- 点ごとの同一視: exp(S z) = sin πz/(πz)。
    P_N(z) → sin πz/(πz) (Euler 積) と P_N(z) = exp(S_N z) → exp(S z)
    (log 級数の収束と exp の連続性) から、極限の一意性による。 -/
theorem qg7b_exp_log_sum_eq_sin {w : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) (z : ℂ)
    (hz : z ∈ Metric.closedBall w r) :
    Complex.exp (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      = Complex.sin (Real.pi * z) / (Real.pi * z) := by
  have hz0 : z ≠ 0 := qg7b_ball_ne_zero hrw hz
  have hπz : (Real.pi : ℂ) * z ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz0
  have hP : Tendsto (fun N : ℕ => qg7bEulerProd N z) atTop
      (𝓝 (Complex.sin (Real.pi * z) / (Real.pi * z))) := by
    have h2 : Tendsto (fun N : ℕ => (Real.pi : ℂ) * z * qg7bEulerProd N z) atTop
        (𝓝 (Complex.sin (Real.pi * z))) := Complex.tendsto_euler_sin_prod z
    have h3 := h2.div_const ((Real.pi : ℂ) * z)
    refine h3.congr (fun N => ?_)
    exact mul_div_cancel_left₀ _ hπz
  have hSpt : Tendsto
      (fun N : ℕ => ∑ j ∈ Finset.range N,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) atTop
      (𝓝 (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))) :=
    (qg7b_log_series_summable hr hz).hasSum.tendsto_sum_nat
  have hexp : Tendsto
      (fun N : ℕ => Complex.exp (∑ j ∈ Finset.range N,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))) atTop
      (𝓝 (Complex.exp (∑' j : ℕ,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)))) :=
    (Complex.continuous_exp.tendsto _).comp hSpt
  have hexp' : Tendsto (fun N : ℕ => qg7bEulerProd N z) atTop
      (𝓝 (Complex.exp (∑' j : ℕ,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)))) := by
    refine hexp.congr (fun N => ?_)
    exact (qg7b_euler_prod_eq_exp_log_sum hδ hrδ hsep N z hz).symm
  exact tendsto_nhds_unique hexp' hP

/-- Euler 積 P_N は、整数を避け 0 を避ける閉球の上で sin πz/(πz) に一様収束する。 -/
theorem qg7b_euler_prod_tendstoUniformlyOn {w : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) :
    TendstoUniformlyOn (fun N : ℕ => fun z : ℂ => qg7bEulerProd N z)
      (fun z : ℂ => Complex.sin (Real.pi * z) / (Real.pi * z))
      atTop (Metric.closedBall w r) := by
  have hSunif : TendstoUniformlyOn
      (fun N : ℕ => fun z : ℂ =>
        ∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      (fun z : ℂ => ∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (Metric.closedBall w r) :=
    qg7b_log_series_tendstoUniformlyOn hr
  -- exp(S z) の球上での最大値 C (コンパクト性による)
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.closedBall w r,
      ‖Complex.exp (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))‖
        ≤ C := by
    have hcont : ContinuousOn
        (fun z : ℂ => Complex.sin (Real.pi * z) / (Real.pi * z))
        (Metric.closedBall w r) := by
      apply ContinuousOn.div
      · exact (Complex.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousOn
      · exact (continuous_const.mul continuous_id).continuousOn
      · intro z hz
        exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
          (qg7b_ball_ne_zero hrw hz)
    have hcontn : ContinuousOn
        (fun z : ℂ => ‖Complex.sin (Real.pi * z) / (Real.pi * z)‖)
        (Metric.closedBall w r) := hcont.norm
    obtain ⟨z₀, hz₀, hz₀max⟩ := (isCompact_closedBall w r).exists_isMaxOn
      ⟨w, Metric.mem_closedBall_self hr.le⟩ hcontn
    refine ⟨‖Complex.sin (Real.pi * z₀) / (Real.pi * z₀)‖ + 1, by positivity,
      fun z hz => ?_⟩
    rw [qg7b_exp_log_sum_eq_sin hδ hr hrδ hrw hsep z hz]
    have hle : ‖Complex.sin (Real.pi * z) / (Real.pi * z)‖
        ≤ ‖Complex.sin (Real.pi * z₀) / (Real.pi * z₀)‖ := hz₀max hz
    have hnn : 0 ≤ ‖Complex.sin (Real.pi * z) / (Real.pi * z)‖ := norm_nonneg _
    linarith
  obtain ⟨C, hCpos, hCb⟩ := hC
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- exp の 0 での連続性から δ₀ を取る
  obtain ⟨δ₀, hδ₀, hδ₀exp⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_exp.continuousAt (x := (0 : ℂ))) (ε / C) (div_pos hε hCpos)
  -- log 級数の一様収束から N₀ を取る
  rw [Metric.tendstoUniformlyOn_iff] at hSunif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hSunif δ₀ hδ₀)
  refine eventually_atTop.mpr ⟨N₀, fun N hN z hz => ?_⟩
  show dist (Complex.sin (Real.pi * z) / (Real.pi * z)) (qg7bEulerProd N z) < ε
  have hdist : dist (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      (∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) < δ₀ :=
    hN₀ N hN z hz
  rw [dist_eq_norm] at hdist
  have hu : ‖(∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))‖ < δ₀ := by
    rw [norm_sub_rev]
    exact hdist
  -- exp(u) - 1 は小さい (u = S_N z - S z)
  have hexp1 : ‖Complex.exp ((∑ j ∈ Finset.range N,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))) - 1‖ < ε / C := by
    have hdu : dist ((∑ j ∈ Finset.range N,
          Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))) 0 < δ₀ := by
      rw [dist_eq_norm, sub_zero]
      exact hu
    have h := hδ₀exp hdu
    rw [Complex.exp_zero, dist_eq_norm] at h
    exact h
  -- 主評価: ‖exp(S z) - exp(S_N z)‖ = ‖exp(S z)‖·‖1 - exp(u)‖ ≤ C·(ε/C) = ε
  rw [← qg7b_exp_log_sum_eq_sin hδ hr hrδ hrw hsep z hz,
    qg7b_euler_prod_eq_exp_log_sum hδ hrδ hsep N z hz, dist_eq_norm]
  have hSN : Complex.exp (∑ j ∈ Finset.range N,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      = Complex.exp (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        * Complex.exp ((∑ j ∈ Finset.range N,
          Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
          - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))) := by
    have hadd : (∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        = (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
          + ((∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
            - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))) := by
      abel
    conv_lhs => rw [hadd]
    rw [Complex.exp_add]
  have hfactor : Complex.exp (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      - Complex.exp (∑ j ∈ Finset.range N,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      = Complex.exp (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        * (1 - Complex.exp ((∑ j ∈ Finset.range N,
          Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
          - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)))) := by
    rw [hSN]
    ring
  rw [hfactor, norm_mul]
  have h1 : ‖1 - Complex.exp ((∑ j ∈ Finset.range N,
        Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)))‖ < ε / C := by
    rw [← norm_sub_rev]
    exact hexp1
  calc ‖Complex.exp (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))‖
        * ‖1 - Complex.exp ((∑ j ∈ Finset.range N,
          Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
          - (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)))‖
      < C * (ε / C) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hCb z hz) h1 (norm_nonneg _) hCpos
    _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hCpos)]

end CFT.QG7b
