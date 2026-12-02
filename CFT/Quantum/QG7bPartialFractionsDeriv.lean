/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段の第3段 (2026-11-22):
  部分分数展開の極限 (3b-2b) の第2段の第3段 — 微分との交換の組立て

  命題帳 QG7b-3b-2b-2c: 微分との交換。P_N → sin πz/(πz) の一様収束
  (3b-2b-2b-2) と P_N' = P_N·S_N の一様収束 (S_N は部分分数級数の部分和、
  3b-2b-2a) から、hasDerivAt_of_tendstoUniformlyOn (開球の上で) で
  g'(z) = g(z)·Σ_{j≥1} 2z/(z² - j²)。一方 g の直接の微分から
  g'(z)/g(z) = π cot πz - 1/z。よって

    π cot πz - 1/z = Σ_{j≥1} 2z/(z² - j²) (球の内点で)。

  注意 (方針の訂正): log 級数 L(z) = Σ log(1 - z²/j²) を微分する方針は
  取らない。主値の log は負の実軸で微分可能でないため、球の中に
  1 - z²/j² が負の実数になる点がある場合 (例: w = 2 + 0.01i の球は
  z = 2 を含み、1 - 4 = -3) に項別微分が使えない。log 級数の一様収束
  (3b-2b-2b-1) と exp による同一視 (3b-2b-2b-2) 自体は微分を使わない
  ので有効なままである。微分は有限積 P_N の側で行い、P_N' の一様収束
  には P_N の一様 bound ‖P_N‖ ≤ exp(2R²) (∏(1 + a_j) ≤ exp(Σ a_j) と
  伸縮和による) と tsum の球上での有界性を用いる。
  評価式と恒等式は数値で照合済み
  (z = 0.3+0.2i、0.7-1.1i、2.5+0.1i で、部分和 (j ≤ 20000) と
   π cot πz - 1/z の差は尾 ~2z/20000 と一致)。
  定理 8 件。
-/
import CFT.Quantum.QG7bPartialFractionsUniformExp
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- 有限 Euler 積の微分: P_N'(z) = P_N(z)·Σ_{j<N} 2z/(z² - (j+1)²) (球の上)。
    3b-2a の対数微分と部分分数の1項の恒等式から。 -/
theorem qg7b_euler_prod_hasDerivAt_mul_sum {w z : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hrδ : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz : z ∈ Metric.closedBall w r) (N : ℕ) :
    HasDerivAt (fun u : ℂ => qg7bEulerProd N u)
      (qg7bEulerProd N z * ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      z := by
  have hder := qg7b_euler_prod_hasDerivAt z N
    (fun j _ => qg7b_euler_factor_ne_zero hz hδ hrδ hsep j)
  apply hder.congr_deriv
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hn : ((j : ℂ) + 1) ≠ 0 := by
    have h2 : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h2]
    exact_mod_cast Nat.succ_ne_zero j
  exact qg7b_factor_logderiv hn (qg7b_euler_factor_ne_zero hz hδ hrδ hsep j)

/-- Euler 積の一様 bound: ‖P_N(z)‖ ≤ exp(2R²) (球の上、R = ‖w‖ + r)。
    ∏(1 + a_j) ≤ exp(Σ a_j) と伸縮和 Σ 1/(j+1)² ≤ 2 による。 -/
theorem qg7b_euler_prod_norm_le {w z : ℂ} {r : ℝ}
    (hz : z ∈ Metric.closedBall w r) (N : ℕ) :
    ‖qg7bEulerProd N z‖ ≤ Real.exp (2 * (‖w‖ + r) ^ 2) := by
  set R : ℝ := ‖w‖ + r with hRdef
  have hzR : ‖z‖ ≤ R := by
    have hdist := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hdist
    have h := norm_sub_norm_le z w
    simp only [hRdef]
    linarith
  have hnorm : ∀ n : ℕ, ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    intro n
    have e : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- 伸縮評価: Σ_{j<N} 1/(j+1)² ≤ 2
  have hsum : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
    have hterm : ∀ j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
        ≤ 2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2) := by
      intro j
      have h1 : (2 : ℝ) / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2)
          = 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
        field_simp
        ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith [hnn, sq_nonneg (j : ℝ)]
    calc ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.range N, (2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2)) :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = 2 - 2 / ((N : ℝ) + 1) := by
          have htele_sum : ∀ M : ℕ, ∑ j ∈ Finset.range M,
                (2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2))
              = 2 - 2 / ((M : ℝ) + 1) := by
            intro M
            induction M with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, ih]
              have h1 : ((M : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
              have h2 : ((M : ℝ) + 2) ≠ 0 := ne_of_gt (by positivity)
              have hcast : (((M + 1 : ℕ) : ℝ) + 1) = (M : ℝ) + 2 := by
                push_cast; ring
              rw [hcast]
              field_simp
              ring
          exact htele_sum N
      _ ≤ 2 := by
          have hpos : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
          linarith
  -- 帰納法で ‖P_M‖ ≤ exp(Σ_{j<M} R²/(j+1)²)
  have hprod : ∀ M : ℕ, ‖qg7bEulerProd M z‖
      ≤ Real.exp (∑ j ∈ Finset.range M, R ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    intro M
    induction M with
    | zero => simp [qg7bEulerProd]
    | succ M ih =>
      rw [qg7b_euler_prod_succ]
      have hfac : ‖(1 : ℂ) - z ^ 2 / ((M : ℂ) + 1) ^ 2‖
          ≤ 1 + R ^ 2 / ((M : ℝ) + 1) ^ 2 := by
        calc ‖(1 : ℂ) - z ^ 2 / ((M : ℂ) + 1) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((M : ℂ) + 1) ^ 2‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ ^ 2 / ((M : ℝ) + 1) ^ 2 := by
              rw [norm_one, norm_div, norm_pow, norm_pow, hnorm]
          _ ≤ 1 + R ^ 2 / ((M : ℝ) + 1) ^ 2 := by
              have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzR 2
              exact add_le_add_left (by gcongr) 1
      calc ‖qg7bEulerProd M z * (1 - z ^ 2 / ((M : ℂ) + 1) ^ 2)‖
          ≤ ‖qg7bEulerProd M z‖ * ‖1 - z ^ 2 / ((M : ℂ) + 1) ^ 2‖ :=
            norm_mul_le _ _
        _ ≤ Real.exp (∑ j ∈ Finset.range M, R ^ 2 / ((j : ℝ) + 1) ^ 2)
            * (1 + R ^ 2 / ((M : ℝ) + 1) ^ 2) :=
            mul_le_mul ih hfac (norm_nonneg _) (Real.exp_nonneg _)
        _ ≤ Real.exp (∑ j ∈ Finset.range M, R ^ 2 / ((j : ℝ) + 1) ^ 2)
            * Real.exp (R ^ 2 / ((M : ℝ) + 1) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            have hle := Real.add_one_le_exp (R ^ 2 / ((M : ℝ) + 1) ^ 2)
            linarith
        _ = Real.exp (∑ j ∈ Finset.range (M + 1), R ^ 2 / ((j : ℝ) + 1) ^ 2) := by
            rw [← Real.exp_add, Finset.sum_range_succ]
  calc ‖qg7bEulerProd N z‖
      ≤ Real.exp (∑ j ∈ Finset.range N, R ^ 2 / ((j : ℝ) + 1) ^ 2) := hprod N
    _ ≤ Real.exp (2 * R ^ 2) := by
        apply Real.exp_le_exp.mpr
        calc ∑ j ∈ Finset.range N, R ^ 2 / ((j : ℝ) + 1) ^ 2
            = R ^ 2 * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ ≤ R ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg R)
          _ = 2 * R ^ 2 := by ring

/-- 部分分数級数の tsum は球の上で有界 (一様収束による連続性とコンパクト性)。 -/
theorem qg7b_pf_tsum_bound {w : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.closedBall w r,
      ‖∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖ ≤ C := by
  have hcont : ContinuousOn
      (fun z : ℂ => ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      (Metric.closedBall w r) := by
    apply TendstoUniformlyOn.continuousOn
      (qg7b_pf_series_tendstoUniformlyOn hr hδ hrδ hsep)
    filter_upwards with N
    apply continuousOn_finset_sum
    intro j _
    apply ContinuousOn.div
    · exact (continuous_const.mul continuous_id).continuousOn
    · exact ((continuous_id.pow 2).sub continuous_const).continuousOn
    · intro z hz
      have h1 : z ≠ (j : ℂ) + 1 := by
        intro h
        have hsep1 := (qg7b_ball_sep hz hrδ hsep j).1
        rw [h, sub_self, norm_zero] at hsep1
        linarith
      have h2 : z ≠ -((j : ℂ) + 1) := by
        intro h
        have hsep2 := (qg7b_ball_sep hz hrδ hsep j).2
        rw [h, neg_add_cancel, norm_zero] at hsep2
        linarith
      intro hzero
      have hmul : (z - ((j : ℂ) + 1)) * (z + ((j : ℂ) + 1)) = 0 := by
        have h : (z - ((j : ℂ) + 1)) * (z + ((j : ℂ) + 1))
            = z ^ 2 - ((j : ℂ) + 1) ^ 2 := by
          rw [sq_sub_sq]; ring
        rw [h, hzero]
      rcases mul_eq_zero.mp hmul with h | h
      · exact h1 (sub_eq_zero.mp h)
      · exact h2 (eq_neg_of_add_eq_zero_left h)
  obtain ⟨z₀, hz₀, hz₀max⟩ := (isCompact_closedBall w r).exists_isMaxOn
    ⟨w, Metric.mem_closedBall_self hr.le⟩ hcont.norm
  exact ⟨‖∑' j : ℕ, 2 * z₀ / (z₀ ^ 2 - ((j : ℂ) + 1) ^ 2)‖ + 1, by positivity,
    fun z hz => by
      have hle : ‖∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖
          ≤ ‖∑' j : ℕ, 2 * z₀ / (z₀ ^ 2 - ((j : ℂ) + 1) ^ 2)‖ := hz₀max hz
      have hnn : 0 ≤ ‖∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖ := norm_nonneg _
      linarith⟩

/-- 微分の列 P_N' = P_N·S_N は g·S に球の上で一様収束する。 -/
theorem qg7b_euler_prod_deriv_tendstoUniformlyOn {w : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) :
    TendstoUniformlyOn
      (fun N : ℕ => fun z : ℂ => qg7bEulerProd N z
        * ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      (fun z : ℂ => (Complex.sin (Real.pi * z) / (Real.pi * z))
        * ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      atTop (Metric.closedBall w r) := by
  obtain ⟨CS, hCSpos, hCS⟩ := qg7b_pf_tsum_bound hr hδ hrδ hsep
  have hB : 0 < Real.exp (2 * (‖w‖ + r) ^ 2) := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hSunif := qg7b_pf_series_tendstoUniformlyOn hr hδ hrδ hsep
  rw [Metric.tendstoUniformlyOn_iff] at hSunif
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hSunif (ε / (2 * Real.exp (2 * (‖w‖ + r) ^ 2))) (by positivity))
  have hPunif := qg7b_euler_prod_tendstoUniformlyOn hδ hr hrδ hrw hsep
  rw [Metric.tendstoUniformlyOn_iff] at hPunif
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hPunif (ε / (2 * CS)) (by positivity))
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun N hN z hz => ?_⟩
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN2 : N₂ ≤ N := le_of_max_le_right hN
  have hS1 := hN₁ N hN1 z hz
  have hP1 := hN₂ N hN2 z hz
  rw [dist_eq_norm] at hS1 hP1
  have hbound : ‖qg7bEulerProd N z
        * ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
        - (Complex.sin (Real.pi * z) / (Real.pi * z))
          * ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖
      ≤ Real.exp (2 * (‖w‖ + r) ^ 2)
          * ‖∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
            - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖
        + CS * ‖qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z)‖ := by
    have hsplit : qg7bEulerProd N z
          * ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
          - (Complex.sin (Real.pi * z) / (Real.pi * z))
            * ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
        = qg7bEulerProd N z * (∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
            - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
          + (∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
            * (qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z)) := by ring
    rw [hsplit]
    calc ‖qg7bEulerProd N z * (∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
              - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
            + (∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
              * (qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z))‖
        ≤ ‖qg7bEulerProd N z * (∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
              - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))‖
          + ‖(∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
              * (qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z))‖ :=
          norm_add_le _ _
      _ ≤ Real.exp (2 * (‖w‖ + r) ^ 2)
            * ‖∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
              - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖
          + CS * ‖qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z)‖ := by
          apply add_le_add
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (qg7b_euler_prod_norm_le hz N)
              (norm_nonneg _)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hCS z hz) (norm_nonneg _)
  show dist ((Complex.sin (Real.pi * z) / (Real.pi * z))
        * ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      (qg7bEulerProd N z * ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      < ε
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : Real.exp (2 * (‖w‖ + r) ^ 2)
        * ‖∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
          - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖ < ε / 2 := by
    have hrev : ‖∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
          - ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖
        = ‖∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
          - ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖ :=
        norm_sub_rev _ _
    rw [hrev]
    have hlt := mul_lt_mul_of_pos_left hS1 hB
    have heq : Real.exp (2 * (‖w‖ + r) ^ 2)
        * (ε / (2 * Real.exp (2 * (‖w‖ + r) ^ 2))) = ε / 2 := by
      field_simp
      ring
    rw [heq] at hlt
    exact hlt
  have h2 : CS * ‖qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z)‖
      < ε / 2 := by
    have hrev : ‖qg7bEulerProd N z - Complex.sin (Real.pi * z) / (Real.pi * z)‖
        = ‖Complex.sin (Real.pi * z) / (Real.pi * z) - qg7bEulerProd N z‖ :=
        norm_sub_rev _ _
    rw [hrev]
    have hlt := mul_lt_mul_of_pos_left hP1 hCSpos
    have heq : CS * (ε / (2 * CS)) = ε / 2 := by
      field_simp
      ring
    rw [heq] at hlt
    exact hlt
  linarith [hbound, h1, h2]

/-- g(z) = sin πz/(πz) の微分: g'(z) = g(z)·Σ 2z/(z² - j²) (球の内点で)。
    P_N → g と P_N' → g·S の一様収束から微分との交換で。 -/
theorem qg7b_sin_div_hasDerivAt {w z : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz : z ∈ Metric.ball w r) :
    HasDerivAt (fun u : ℂ => Complex.sin (Real.pi * u) / (Real.pi * u))
      ((Complex.sin (Real.pi * z) / (Real.pi * z))
        * ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)) z := by
  refine hasDerivAt_of_tendstoUniformlyOn (s := Metric.ball w r) (l := atTop)
    (f := fun N : ℕ => fun u : ℂ => qg7bEulerProd N u)
    (f' := fun N : ℕ => fun u : ℂ => qg7bEulerProd N u
      * ∑ j ∈ Finset.range N, 2 * u / (u ^ 2 - ((j : ℂ) + 1) ^ 2))
    (g := fun u : ℂ => Complex.sin (Real.pi * u) / (Real.pi * u))
    (g' := fun u : ℂ => (Complex.sin (Real.pi * u) / (Real.pi * u))
      * ∑' j : ℕ, 2 * u / (u ^ 2 - ((j : ℂ) + 1) ^ 2))
    Metric.isOpen_ball ?_ ?_ ?_ hz
  · exact (qg7b_euler_prod_deriv_tendstoUniformlyOn hr hδ hrδ hrw hsep).mono
      Metric.ball_subset_closedBall
  · filter_upwards with N x hx
    exact qg7b_euler_prod_hasDerivAt_mul_sum hδ hrδ hsep
      (Metric.ball_subset_closedBall hx) N
  · intro x hx
    exact (qg7b_euler_prod_tendstoUniformlyOn hδ hr hrδ hrw hsep).tendsto_at
      (Metric.ball_subset_closedBall hx)

/-- sin πz ≠ 0 (球の内点で): z は 0 でも整数でもない。 -/
theorem qg7b_sin_pi_mul_ne_zero {w z : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz : z ∈ Metric.ball w r) :
    Complex.sin (Real.pi * z) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hzk : z = (k : ℂ) := by
    have h1 : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (k : ℂ) := by
      rw [hk]; ring
    exact mul_left_cancel₀ hπ h1
  have hz0 : z ≠ 0 := qg7b_ball_ne_zero hrw (Metric.ball_subset_closedBall hz)
  by_cases hk0 : k = 0
  · rw [hk0] at hzk
    simp at hzk
    exact hz0 hzk
  · have hsepk := hsep k hk0
    rw [← hzk] at hsepk
    have hdist : ‖w - z‖ ≤ r := by
      have h := Metric.mem_ball.mp hz
      rw [dist_eq_norm, norm_sub_rev] at h
      exact le_of_lt h
    linarith

/-- g(z) = sin πz/(πz) の直接の微分 (商の規則)。 -/
theorem qg7b_sin_div_deriv {z : ℂ} (hz0 : z ≠ 0) :
    HasDerivAt (fun u : ℂ => Complex.sin (Real.pi * u) / (Real.pi * u))
      ((Complex.cos (Real.pi * z) * Real.pi * (Real.pi * z)
        - Complex.sin (Real.pi * z) * Real.pi) / (Real.pi * z) ^ 2) z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hπz : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero hπ hz0
  have hmul : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * u) (Real.pi : ℂ) z := by
    simpa using HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id z)
  have hsin : HasDerivAt (fun u : ℂ => Complex.sin ((Real.pi : ℂ) * u))
      (Complex.cos ((Real.pi : ℂ) * z) * (Real.pi : ℂ)) z :=
    (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z)).comp z hmul
  exact hsin.div hmul hπz

/-- 部分分数展開: π cot πz - 1/z = Σ_{j≥1} 2z/(z² - j²) (球の内点で)。
    微分の二つの表示 (g·S と商の規則) の一致から。 -/
theorem qg7b_partial_fraction_cot {w z : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz : z ∈ Metric.ball w r) :
    (Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) - 1 / z
      = ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2) := by
  have hz0 : z ≠ 0 := qg7b_ball_ne_zero hrw (Metric.ball_subset_closedBall hz)
  have hsin : Complex.sin (Real.pi * z) ≠ 0 :=
    qg7b_sin_pi_mul_ne_zero hδ hrδ hrw hsep hz
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hπz : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero hπ hz0
  have h1 := qg7b_sin_div_hasDerivAt hr hδ hrδ hrw hsep hz
  have h2 := qg7b_sin_div_deriv hz0
  have heq : (Complex.sin (Real.pi * z) / (Real.pi * z))
        * ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)
      = (Complex.cos (Real.pi * z) * Real.pi * (Real.pi * z)
        - Complex.sin (Real.pi * z) * Real.pi) / (Real.pi * z) ^ 2 :=
    h1.deriv.symm.trans h2.deriv
  have hg : Complex.sin (Real.pi * z) / (Real.pi * z) ≠ 0 :=
    div_ne_zero hsin hπz
  have hS : (∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      = ((Complex.cos (Real.pi * z) * Real.pi * (Real.pi * z)
        - Complex.sin (Real.pi * z) * Real.pi) / (Real.pi * z) ^ 2)
        / (Complex.sin (Real.pi * z) / (Real.pi * z)) := by
    rw [eq_div_iff hg, mul_comm]
    exact heq
  rw [hS]
  field_simp
  ring

end CFT.QG7b
