/-
  XV.13 の部品（C1）：首の上の W の小さな揺れの方程式 f″ = (κ² + sech²η) f の厳密な解。

  w = e^{2η}/(1 + e^{2η}) を使うと f = e^{κη}F_κ(w)、F_κ は超幾何級数で、すべての実数 η で収束する（Re κ ≥ 0）。
  κ を 1 ずらす二つの関係（`ladder_up`、`ladder_down`）から、η = 0 での値と微分の積が
    f_κ(0) f_κ′(0) = Γ(κ+1)² / (Γ(κ + ½ + iμ) Γ(κ + ½ − iμ))、 μ = √3/2
  と厳密に求まる（`center_product`）。
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CFT.NeckS -- 再

open Filter Topology Finset

/-! ### べき級数 -/

/-- 係数の増え方が多項式の程度（定義） -/
def PG (a : ℕ → ℂ) : Prop := ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ p

/-- 級数（定義） -/
noncomputable def S (a : ℕ → ℂ) (w : ℝ) : ℂ := ∑' n, a n * (w : ℂ) ^ n

/-- 微分した級数の係数（定義） -/
def dc (a : ℕ → ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) * a (n + 1)

theorem nn (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem PG.der {a : ℕ → ℂ} (h : PG a) : PG (dc a) := by
  obtain ⟨C, p, hC, h⟩ := h
  refine ⟨C * 2 ^ p, p + 1, by positivity, fun n => ?_⟩
  unfold dc
  rw [norm_mul, nn]
  have h1 := h (n + 1)
  push_cast at h1
  have h2 : ((n : ℝ) + 1 + 1) ^ p ≤ (2 * ((n : ℝ) + 1)) ^ p := pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) p
  calc ((n : ℝ) + 1) * ‖a (n + 1)‖ ≤ ((n : ℝ) + 1) * (C * (2 * ((n : ℝ) + 1)) ^ p) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem geo (q : ℕ) {R : ℝ} (h0 : 0 < R) (h1 : R < 1) : Summable fun n : ℕ => ((n : ℝ) + 2) ^ q * R ^ n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) q (by rwa [Real.norm_of_nonneg h0.le] : ‖R‖ < 1)
  have h2 := ((summable_nat_add_iff 2).mpr h).mul_left ((R ^ 2)⁻¹)
  refine h2.congr fun n => ?_
  have : R ≠ 0 := h0.ne'
  push_cast
  field_simp
  ring

theorem S_sum {a : ℕ → ℂ} (h : PG a) {w : ℝ} (hw : |w| < 1) : Summable fun n => a n * (w : ℂ) ^ n := by
  obtain ⟨C, p, hC, h⟩ := h
  have hR0 : 0 < (|w| + 1) / 2 := by positivity
  refine Summable.of_norm_bounded _ ((geo p hR0 (by linarith : (|w| + 1) / 2 < 1)).mul_left C) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ C * ((n : ℝ) + 1) ^ p * |w| ^ n := mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ ≤ C * ((n : ℝ) + 2) ^ p * ((|w| + 1) / 2) ^ n := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) hC)
          (pow_le_pow_left₀ (abs_nonneg w) (by linarith) n) (by positivity) (by positivity)
    _ = _ := by ring

theorem S_deriv {a : ℕ → ℂ} (h : PG a) {w : ℝ} (hw : |w| < 1) : HasDerivAt (S a) (S (dc a) w) w := by
  have hs := S_sum h hw
  obtain ⟨C, p, hC, h'⟩ := id h
  obtain ⟨R, hR⟩ : ∃ R, R = (|w| + 1) / 2 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hR1 : R < 1 := by rw [hR]; linarith
  have hwR : |w| < R := by rw [hR]; linarith
  have su : Summable fun n : ℕ => ‖a n‖ * ((n : ℝ) * R ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((geo (p + 1) hR0 hR1).mul_left C)
    have h1 := h' (n + 1)
    push_cast at h1 ⊢
    try rw [Nat.add_sub_cancel]
    calc ‖a (n + 1)‖ * (((n : ℝ) + 1) * R ^ n) ≤ C * ((n : ℝ) + 1 + 1) ^ p * (((n : ℝ) + 2) * R ^ n) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; ring
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n (y : ℝ) => a n * (y : ℂ) ^ n)
    (g' := fun n (y : ℝ) => a n * ((n : ℂ) * (y : ℂ) ^ (n - 1))) (t := Metric.ball (0 : ℝ) R) (y₀ := w) (y := w) su
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun n y _ => ((hasDerivAt_pow n (y : ℂ)).comp_ofReal).const_mul (a n))
    (fun n y hy => by
      have hy' : |y| ≤ R := by
        have := Metric.mem_ball.mp hy
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
      gcongr)
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hwR) hs
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hwR)
  refine key.congr_deriv ?_
  have s2 : Summable fun n => a n * ((n : ℂ) * (w : ℂ) ^ (n - 1)) := by
    refine Summable.of_norm_bounded _ su fun n => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    gcongr
  rw [tsum_eq_zero_add s2]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  unfold S dc
  refine tsum_congr fun n => ?_
  push_cast
  ring

/-- w をかけると係数が一つずれる -/
theorem S_mul {a b : ℕ → ℂ} (h : PG b) {w : ℝ} (hw : |w| < 1) (h0 : b 0 = 0) (h1 : ∀ n, b (n + 1) = a n) :
    w * S a w = S b w := by
  unfold S
  rw [tsum_eq_zero_add (S_sum h hw), h0, zero_mul, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [h1]; ring

theorem PG.nmul {a : ℕ → ℂ} (h : PG a) : PG fun n => (n : ℂ) * a n := by
  obtain ⟨C, p, hC, h⟩ := h
  refine ⟨C, p + 1, hC, fun n => ?_⟩
  rw [norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖a n‖ ≤ ((n : ℝ) + 1) * (C * ((n : ℝ) + 1) ^ p) :=
        mul_le_mul (by linarith) (h n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem w_dc {a : ℕ → ℂ} (h : PG a) {w : ℝ} (hw : |w| < 1) : w * S (dc a) w = S (fun n => (n : ℂ) * a n) w :=
  S_mul h.nmul hw (by simp) fun n => by unfold dc; push_cast; rfl

theorem S_zero (a : ℕ → ℂ) : S a 0 = a 0 := by
  unfold S
  rw [tsum_eq_single 0 (fun n hn => by rw [Complex.ofReal_zero, zero_pow hn, mul_zero])]
  simp

/-! ### 超幾何級数 -/

/-- 係数（定義） -/
noncomputable def tc (κ : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => tc κ n * (((n : ℂ) ^ 2 + n + 1) / (((n : ℂ) + 1) * (n + 1 + κ)))

theorem ge_re {κ : ℂ} (hκ : 0 ≤ κ.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + κ‖ := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_abs ((n : ℂ) + 1 + κ))
  have e : ((n : ℂ) + 1 + κ).re = n + 1 + κ.re := by simp
  rw [e] at h
  exact le_trans (by linarith) h

theorem ne0 {κ : ℂ} (hκ : 0 ≤ κ.re) (n : ℕ) : (n : ℂ) + 1 + κ ≠ 0 := fun h => by
  have := ge_re hκ n
  rw [h, norm_zero] at this
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem n1 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

theorem ratio {κ : ℂ} (hκ : 0 ≤ κ.re) (n : ℕ) : ‖((n : ℂ) ^ 2 + n + 1) / (((n : ℂ) + 1) * (n + 1 + κ))‖ ≤ 1 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : ((n : ℂ) ^ 2 + n + 1) = (((n : ℝ) ^ 2 + n + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, norm_mul, nn, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := ge_re hκ n
  have h2 : 0 < ‖(n : ℂ) + 1 + κ‖ := lt_of_lt_of_le (by positivity) h1
  rw [div_le_one (mul_pos (by positivity) h2)]
  calc (n : ℝ) ^ 2 + n + 1 ≤ ((n : ℝ) + 1) * (n + 1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem tc_le {κ : ℂ} (hκ : 0 ≤ κ.re) : ∀ n, ‖tc κ n‖ ≤ 1
  | 0 => by simp [tc]
  | n + 1 => by
    rw [tc, norm_mul]
    exact mul_le_one₀ (tc_le hκ n) (norm_nonneg _) (ratio hκ n)

theorem tc_le' {κ : ℂ} (hκ : 0 ≤ κ.re) : ∀ n, ‖tc κ (n + 1)‖ ≤ 1 / ‖1 + κ‖
  | 0 => by simp [tc]
  | n + 1 => by
    rw [tc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ratio hκ (n + 1))).trans (tc_le' hκ n)

theorem tc_pg {κ : ℂ} (hκ : 0 ≤ κ.re) : PG (tc κ) := ⟨1, 0, zero_le_one, fun n => by simpa using tc_le hκ n⟩

theorem tc_rec {κ : ℂ} (hκ : 0 ≤ κ.re) (n : ℕ) :
    ((n : ℂ) + 1) * (n + 1 + κ) * tc κ (n + 1) = ((n : ℂ) ^ 2 + n + 1) * tc κ n := by
  have := ne0 hκ n
  have := n1 n
  rw [tc]
  field_simp
  ring

theorem k1 {κ : ℂ} (hκ : 0 ≤ κ.re) : κ + 1 ≠ 0 := by
  have := ne0 hκ 0
  simpa [add_comm] using this

theorem re1 {κ : ℂ} (hκ : 0 ≤ κ.re) : 0 ≤ (κ + 1).re := by simp; linarith

theorem tc_shift {κ : ℂ} (hκ : 0 ≤ κ.re) : ∀ n : ℕ, ((n : ℂ) + 1 + κ) * tc (κ + 1) n = (κ + 1) * tc κ n
  | 0 => by simp [tc]; ring
  | n + 1 => by
    have ih := tc_shift hκ n
    have a1 := ne0 hκ n
    have a2 := ne0 (re1 hκ) n
    have a3 := n1 n
    have r1 := tc_rec hκ n
    have r2 := tc_rec (re1 hκ) n
    have h : ((n : ℂ) + 1) * ((n : ℂ) + 1 + κ) * (((n : ℂ) + 1 + (κ + 1)) * tc (κ + 1) (n + 1))
        = ((n : ℂ) + 1) * ((n : ℂ) + 1 + κ) * ((κ + 1) * tc κ (n + 1)) := by
      linear_combination ((n : ℂ) + 1 + κ) * r2 + ((n : ℂ) ^ 2 + n + 1) * ih - (κ + 1) * r1
    have := mul_left_cancel₀ (mul_ne_zero a3 a1) h
    push_cast
    linear_combination this

/-- F_κ と、その 1 階・2 階の微分（定義） -/
noncomputable def F0 (κ : ℂ) (w : ℝ) : ℂ := S (tc κ) w
noncomputable def F1 (κ : ℂ) (w : ℝ) : ℂ := S (dc (tc κ)) w
noncomputable def F2 (κ : ℂ) (w : ℝ) : ℂ := S (dc (dc (tc κ))) w

theorem F0_d {κ : ℂ} (hκ : 0 ≤ κ.re) {w : ℝ} (hw : |w| < 1) : HasDerivAt (F0 κ) (F1 κ w) w := S_deriv (tc_pg hκ) hw
theorem F1_d {κ : ℂ} (hκ : 0 ≤ κ.re) {w : ℝ} (hw : |w| < 1) : HasDerivAt (F1 κ) (F2 κ w) w := S_deriv (tc_pg hκ).der hw

theorem PG.sub {a b : ℕ → ℂ} (ha : PG a) (hb : PG b) : PG fun n => a n - b n := by
  obtain ⟨C, q, hC, h⟩ := ha
  obtain ⟨C', q', hC', h'⟩ := hb
  refine ⟨C + C', q + q', by positivity, fun n => ?_⟩
  have b1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ‖a n - b n‖ ≤ C * ((n : ℝ) + 1) ^ q + C' * ((n : ℝ) + 1) ^ q' := (norm_sub_le _ _).trans (add_le_add (h n) (h' n))
    _ ≤ C * ((n : ℝ) + 1) ^ (q + q') + C' * ((n : ℝ) + 1) ^ (q + q') :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by omega)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by omega)) hC')
    _ = _ := by ring

theorem hs {a : ℕ → ℂ} (h : PG a) {w : ℝ} (hw : |w| < 1) : HasSum (fun n => a n * (w : ℂ) ^ n) (S a w) := (S_sum h hw).hasSum

theorem hcongr {f g : ℕ → ℂ} {a : ℂ} (h : HasSum g a) (e : ∀ n, f n = g n) : HasSum f a := by
  rw [show f = g from funext e]; exact h

/-- 超幾何の微分方程式 -/
theorem hyper {κ : ℂ} (hκ : 0 ≤ κ.re) {w : ℝ} (hw : |w| < 1) :
    w * (1 - w) * F2 κ w + (1 + κ - 2 * w) * F1 κ w - F0 κ w = 0 := by
  have p := tc_pg hκ
  have e1 : w * F1 κ w = S (fun n => (n : ℂ) * tc κ n) w := w_dc p hw
  have e2 : w * F2 κ w = S (fun n => (n : ℂ) * dc (tc κ) n) w := w_dc p.der hw
  have pp : PG fun n => (n : ℂ) * ((n : ℂ) * tc κ n) - (n : ℂ) * tc κ n := p.nmul.nmul.sub p.nmul
  have e3 : w * (w * F2 κ w) = S (fun n => (n : ℂ) * ((n : ℂ) * tc κ n) - (n : ℂ) * tc κ n) w := by
    rw [e2]
    exact S_mul pp hw (by simp) fun n => by unfold dc; push_cast; ring
  have h := (((((hs p.der.nmul hw).sub (hs pp hw)).add ((hs p.der hw).mul_left (1 + κ))).sub
    ((hs p.nmul hw).mul_left 2)).sub (hs p hw)).unique (hcongr (hasSum_zero (α := ℂ) (β := ℕ)) fun n => by
      have r := tc_rec hκ n
      beta_reduce
      unfold dc
      linear_combination ((w : ℂ) ^ n) * r)
  rw [← e1, ← e2, ← e3] at h
  simp only [F0, F1] at h ⊢
  linear_combination h

/-- κ² + κ + 1（定義） -/
def qk (κ : ℂ) : ℂ := κ ^ 2 + κ + 1

/-- はしご（上へ） -/
theorem ladder_up {κ : ℂ} (hκ : 0 ≤ κ.re) {w : ℝ} (hw : |w| < 1) :
    κ * F0 κ w + (1 - w) * F1 κ w = qk κ / (κ + 1) * F0 (κ + 1) w := by
  have p := tc_pg hκ
  have p' := tc_pg (re1 hκ)
  have hr : qk κ / (κ + 1) * (κ + 1) = qk κ := div_mul_cancel₀ _ (k1 hκ)
  have e1 : w * F1 κ w = S (fun n => (n : ℂ) * tc κ n) w := w_dc p hw
  have h := ((((hs p hw).mul_left κ).add (hs p.der hw)).sub (hs p.nmul hw)).unique
    (hcongr ((hs p' hw).mul_left (qk κ / (κ + 1))) fun n => by
      have r1 := tc_rec hκ n
      have r2 := tc_shift hκ n
      have : κ * tc κ n + dc (tc κ) n - n * tc κ n = qk κ / (κ + 1) * tc (κ + 1) n := by
        refine mul_left_cancel₀ (ne0 hκ n) ?_
        simp only [qk, dc] at hr ⊢
        linear_combination r1 - (κ ^ 2 + κ + 1) / (κ + 1) * r2 - tc κ n * hr
      beta_reduce
      linear_combination (w : ℂ) ^ n * this)
  rw [← e1] at h
  simp only [F0, F1] at h ⊢
  linear_combination h

/-- はしご（下へ） -/
theorem ladder_down {κ : ℂ} (hκ : 0 ≤ κ.re) {w : ℝ} (hw : |w| < 1) :
    (κ + 1) * F0 (κ + 1) w + w * F1 (κ + 1) w = (κ + 1) * F0 κ w := by
  have p := tc_pg hκ
  have p' := tc_pg (re1 hκ)
  have e1 : w * F1 (κ + 1) w = S (fun n => (n : ℂ) * tc (κ + 1) n) w := w_dc p' hw
  have h := (((hs p' hw).mul_left (κ + 1)).add (hs p'.nmul hw)).unique
    (hcongr ((hs p hw).mul_left (κ + 1)) fun n => by
      have r2 := tc_shift hκ n
      beta_reduce
      linear_combination (w : ℂ) ^ n * r2)
  rw [e1]
  exact h

/-! ### 真ん中での値 -/

/-- η = 0（w = ½）での値と微分（定義） -/
noncomputable def A (κ : ℂ) : ℂ := F0 κ (1 / 2)
noncomputable def B (κ : ℂ) : ℂ := κ * F0 κ (1 / 2) + 1 / 2 * F1 κ (1 / 2)

theorem half : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num

theorem B_up {κ : ℂ} (hκ : 0 ≤ κ.re) : B κ = qk κ / (κ + 1) * A (κ + 1) := by
  have := ladder_up hκ half
  unfold A B
  push_cast at this
  linear_combination this

theorem B_down {κ : ℂ} (hκ : 0 ≤ κ.re) : B (κ + 1) = (κ + 1) * A κ := by
  have := ladder_down hκ half
  unfold A B
  push_cast at this
  linear_combination this

theorem AB_rec {κ : ℂ} (hκ : 0 ≤ κ.re) : A κ * B κ = qk κ / (κ + 1) ^ 2 * (A (κ + 1) * B (κ + 1)) := by
  have := k1 hκ
  rw [B_up hκ, B_down hκ]
  field_simp
  ring

theorem re_n {κ : ℂ} (hκ : 0 ≤ κ.re) (n : ℕ) : 0 ≤ (κ + n).re := by
  simp only [Complex.add_re, Complex.natCast_re]; positivity

theorem AB_prod {κ : ℂ} (hκ : 0 ≤ κ.re) : ∀ N : ℕ,
    A κ * B κ = (∏ j ∈ range N, qk (κ + j) / (κ + j + 1) ^ 2) * (A (κ + N) * B (κ + N))
  | 0 => by simp
  | N + 1 => by
    rw [prod_range_succ, AB_prod hκ N, AB_rec (re_n hκ N)]
    push_cast
    rw [show κ + (N : ℂ) + 1 = κ + ((N : ℂ) + 1) by ring]
    ring

theorem A_near {κ : ℂ} (hκ : 0 ≤ κ.re) : ‖A κ - 1‖ ≤ 1 / ‖1 + κ‖ := by
  have hsum := hs (tc_pg hκ) half
  have h2 := hsum.summable
  have e : A κ - 1 = ∑' n, tc κ (n + 1) * (((1 / 2 : ℝ) : ℝ) : ℂ) ^ (n + 1) := by
    unfold A F0 S
    rw [tsum_eq_zero_add h2]
    simp [tc]
  rw [e]
  have g : HasSum (fun n : ℕ => 1 / ‖1 + κ‖ * (1 / 2 / 2 ^ n : ℝ)) (1 / ‖1 + κ‖ * 1) :=
    (hasSum_geometric_two' (1 : ℝ)).mul_left _
  rw [mul_one] at g
  refine tsum_of_norm_bounded g fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine mul_le_mul (tc_le' hκ n) (le_of_eq ?_) (by positivity) (by positivity)
  rw [pow_succ, one_div, inv_pow]
  ring

theorem norm_big {κ : ℂ} (hκ : 0 ≤ κ.re) (n : ℕ) : (n : ℝ) ≤ ‖1 + (κ + n)‖ := by
  have := ge_re hκ n
  rw [show 1 + (κ + (n : ℂ)) = n + 1 + κ by ring]
  linarith

theorem A_lim {κ : ℂ} (hκ : 0 ≤ κ.re) : Tendsto (fun n : ℕ => A (κ + n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (A_near (re_n hκ n)).trans (one_div_le_one_div_of_le (by exact_mod_cast hn) (norm_big hκ n))

theorem inv_n : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  simpa [Function.comp_def, one_div] using this

/-- D(κ+n+1)/n → 1 -/
theorem AB_lim {κ : ℂ} (hκ : 0 ≤ κ.re) :
    Tendsto (fun n : ℕ => A (κ + (n + 1 : ℕ)) * B (κ + (n + 1 : ℕ)) / n) atTop (𝓝 1) := by
  have a1 := (tendsto_add_atTop_iff_nat 1).mpr (A_lim hκ)
  have a0 := A_lim hκ
  have h := (a1.mul a0).mul ((inv_n.mul_const (κ + 1)).const_add 1)
  simp only [zero_mul, add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have := B_down (re_n hκ n)
  push_cast
  rw [← add_assoc, this]
  field_simp
  ring

/-- μ = √3/2（定義） -/
noncomputable def mu : ℝ := √3 / 2

theorem mu_sq : mu ^ 2 = 3 / 4 := by
  unfold mu; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem qk_fac (κ : ℂ) (j : ℕ) : qk (κ + j) = (κ + 1 / 2 + mu * Complex.I + j) * (κ + 1 / 2 - mu * Complex.I + j) := by
  have h : (mu : ℂ) ^ 2 = 3 / 4 := by rw [← Complex.ofReal_pow, mu_sq]; norm_num
  unfold qk
  linear_combination (-1 : ℂ) * h + (mu : ℂ) ^ 2 * Complex.I_sq

theorem fin_alg {P1 P2 P3 c1 c2 c3 ff n : ℂ} (h1 : P1 ≠ 0) (h2 : P2 ≠ 0) (h3 : P3 ≠ 0) (h4 : c1 ≠ 0) (h5 : c2 ≠ 0)
    (h6 : ff ≠ 0) (h7 : n ≠ 0) (d : ℂ) (cp : c3 * c3 = n * (c1 * c2)) :
    P1 * P2 / P3 ^ 2 * d = (c3 * ff / P3) ^ 2 / ((c1 * ff / P1) * (c2 * ff / P2)) * (d / n) := by
  have e3 : (c3 * ff / P3) ^ 2 = n * (c1 * c2) * ff ^ 2 / P3 ^ 2 := by rw [← cp]; ring
  rw [e3]
  have e4 : n * (c1 * c2) * ff ^ 2 / P3 ^ 2 / ((c1 * ff / P1) * (c2 * ff / P2)) * (d / n)
      = (n * n⁻¹) * (c1 * c1⁻¹) * (c2 * c2⁻¹) * (ff * ff⁻¹) ^ 2 * (P1 * P2 / P3 ^ 2 * d) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [e4, mul_inv_cancel₀ h7, mul_inv_cancel₀ h4, mul_inv_cancel₀ h5, mul_inv_cancel₀ h6]
  ring

/-- XV.13 の部品（C1）：首の真ん中での値と微分の積の厳密な式 -/
theorem center_product {κ : ℂ} (hκ : 0 ≤ κ.re) : A κ * B κ
    = Complex.Gamma (κ + 1) ^ 2 / (Complex.Gamma (κ + 1 / 2 + mu * Complex.I) * Complex.Gamma (κ + 1 / 2 - mu * Complex.I)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = κ + 1 / 2 + mu * Complex.I := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = κ + 1 / 2 - mu * Complex.I := ⟨_, rfl⟩
  have xr : 0 < x.re := by rw [hx]; simp; linarith
  have yr : 0 < y.re := by rw [hy]; simp; linarith
  have pos : ∀ {z : ℂ}, 0 < z.re → ∀ j : ℕ, z + j ≠ 0 := fun {z} hz j h => by
    have : (z + j).re = 0 := by rw [h]; rfl
    simp only [Complex.add_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have kr : 0 < (κ + 1).re := by simp; linarith
  rw [← hx, ← hy]
  have g := (((Complex.GammaSeq_tendsto_Gamma (κ + 1)).pow 2).div
    ((Complex.GammaSeq_tendsto_Gamma x).mul (Complex.GammaSeq_tendsto_Gamma y))
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos xr) (Complex.Gamma_ne_zero_of_re_pos yr))).mul (AB_lim hκ)
  rw [mul_one] at g
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) g
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have px : ∏ j ∈ range (n + 1), (x + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pos xr j
  have py : ∏ j ∈ range (n + 1), (y + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pos yr j
  have pk : ∏ j ∈ range (n + 1), (κ + 1 + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pos kr j
  have cx : (n : ℂ) ^ x ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn0 h.1
  have cy : (n : ℂ) ^ y ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn0 h.1
  have cp : (n : ℂ) ^ (κ + 1) * (n : ℂ) ^ (κ + 1) = n * ((n : ℂ) ^ x * (n : ℂ) ^ y) := by
    rw [← Complex.cpow_add _ _ hn0, ← Complex.cpow_add _ _ hn0, show κ + 1 + (κ + 1) = 1 + (x + y) by rw [hx, hy]; ring,
      Complex.cpow_add _ _ hn0, Complex.cpow_one]
  have pr : ∏ j ∈ range (n + 1), qk (κ + j) / (κ + j + 1) ^ 2
      = (∏ j ∈ range (n + 1), (x + j)) * (∏ j ∈ range (n + 1), (y + j)) / (∏ j ∈ range (n + 1), (κ + 1 + j)) ^ 2 := by
    rw [← prod_mul_distrib, ← prod_pow, ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [qk_fac, hx, hy, show κ + (j : ℂ) + 1 = κ + 1 + j by ring]
  rw [AB_prod hκ (n + 1), pr]
  unfold Complex.GammaSeq
  exact fin_alg px py pk cx cy hf hn0 _ cp

end CFT.NeckS
