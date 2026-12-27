/-
  XII.8：一様な YM のハミルトニアン H_K = p²/(4K) + K(1 − f²)²（p = −i d/df）の固有値と、Ω の準位 n + ½。

  弱結合の調和近似の数 2m + 1 は n + ½ と一致しない（`headline_weak_coupling_no_coincidence`。H_K の厳密な準位が K → ∞ で
  2m + 1 に近づくことは述べない）。しかし有限の結合では、厳密な準位が n + ½ に一致する：
  どの n ≥ 1 についても K > 0 と、f ∈ ℝ の全体で正の偶関数 ψ ∈ L²(ℝ) があって H_Kψ = (n + ½)ψ（`finite_coupling_coincidence`）。
  n + ½ は、Ω を全直線の振動子として量子化したときの準位。x > 0 と x → ∞ の減衰だけの条件（`CFT.UniformStates.uniform_states`）では
  一致は要求されず、結合定数は選ばれない。n = 0 は、どの K > 0 でも一致しない（`CFT.GroundLevel.ground_level`）。
  κ = 2K とおくと ψ″ = [κ²(1 − f²)² − (2n + 1)κ]ψ で、κ = 1 と κ = 1/(10⁴(2n + 1)³) のあいだで狙い撃ち法を使う。
-/
import CFT.Foundations.ShootingLevel
import CFT.Quantum.ModulatedBounds
import CFT.Quantum.NumericCertificationAssembly
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space

set_option maxHeartbeats 1000000

open Set Filter Topology MeasureTheory

namespace CFT.FiniteCoupling

open CFT.LinearOde CFT.Shooting

/-- ψ″ = pk·ψ の係数（定義）：κ²(1 − x²)² − mκ -/
def pk (m k x : ℝ) : ℝ := k ^ 2 * (1 - x ^ 2) ^ 2 - k * m

theorem pk_cont (m k : ℝ) : Continuous (pk m k) := by
  unfold pk
  fun_prop

/-- κ = 1 の解は負になる（補題・中）。cos(5x/4) との比較 -/
theorem neg_at_one {m : ℝ} (hm : 3 ≤ m) (v w : ℝ → ℝ) (hs : IsSol (pk m 1) v w) (v0 : v 0 = 1) (w0 : w 0 = 0) :
    ∃ x, 0 ≤ x ∧ v x < 0 := by
  by_contra hn
  push_neg at hn
  have hpos := pos_of_nonneg (pk_cont m 1) hs v0 w0 hn
  set b := 2 * Real.pi / 5 with hb
  have hb0 : 0 ≤ b := by have := Real.pi_pos; positivity
  have hb2 : b ≤ 1.3 := by have := Real.pi_lt_d2; rw [hb]; linarith
  have dl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 5 / 4 * x) (5 / 4 * 1) x := fun x => (hasDerivAt_id' x).const_mul _
  have hmo := mono_Icc (a := 0) (b := b)
    (f := fun x => v x * (-Real.sin (5 / 4 * x) * (5 / 4 * 1)) - w x * Real.cos (5 / 4 * x))
    (f' := fun x => w x * (-Real.sin (5 / 4 * x) * (5 / 4 * 1)) + v x * (-(Real.cos (5 / 4 * x) * (5 / 4 * 1)) * (5 / 4 * 1))
      - (pk m 1 x * v x * Real.cos (5 / 4 * x) + w x * (-Real.sin (5 / 4 * x) * (5 / 4 * 1))))
    (fun x _ => ((hs x).1.mul (((dl x).sin.neg).mul_const _)).sub ((hs x).2.mul (dl x).cos)) fun x hx => by
      have hc : 0 ≤ Real.cos (5 / 4 * x) := by
        refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
        · have := Real.pi_pos; linarith [hx.1]
        · have h := hx.2; rw [hb] at h; linarith
      have hx2 : x ^ 2 ≤ 2 := by nlinarith [hx.1, hx.2]
      have hq : pk m 1 x ≤ -2 := by
        unfold pk
        nlinarith [sq_nonneg x]
      have e : w x * (-Real.sin (5 / 4 * x) * (5 / 4 * 1)) + v x * (-(Real.cos (5 / 4 * x) * (5 / 4 * 1)) * (5 / 4 * 1))
          - (pk m 1 x * v x * Real.cos (5 / 4 * x) + w x * (-Real.sin (5 / 4 * x) * (5 / 4 * 1)))
          = (-(25 / 16) - pk m 1 x) * (v x * Real.cos (5 / 4 * x)) := by ring
      beta_reduce
      rw [e]
      exact mul_nonneg (by linarith) (mul_nonneg (hn x hx.1) hc)
  have h := hmo (left_mem_Icc.2 hb0) (right_mem_Icc.2 hb0) hb0
  have e1 : 5 / 4 * b = Real.pi / 2 := by rw [hb]; ring
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, w0, neg_zero, zero_mul, sub_zero, e1, Real.sin_pi_div_two,
    Real.cos_pi_div_two] at h
  linarith [hpos b hb0]

/-- 小さい κ = m/L²（L = 100m²）の解は正のまま（補題・中）。比較の関数は exp(−x²/(100L) + x⁴/(800L²)) -/
theorem pos_at_small {m L : ℝ} (hm : 3 ≤ m) (hL : L = 100 * m ^ 2) (v w : ℝ → ℝ) (hs : IsSol (pk m (m / L ^ 2)) v w)
    (v0 : v 0 = 1) (w0 : w 0 = 0) : ∀ x, 0 ≤ x → 0 ≤ v x := by
  have hL1 : 900 ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := by linarith
  have m2 : m ^ 2 = L / 100 := by rw [hL]; ring
  -- 係数を s = x²/L で書く
  have hp : ∀ x, pk m (m / L ^ 2) x = 1 / (100 * L) * ((1 / L - x ^ 2 / L) ^ 2 - 1) := fun x => by
    have e : pk m (m / L ^ 2) x = m ^ 2 * ((1 - x ^ 2) ^ 2 / L ^ 4 - 1 / L ^ 2) := by
      unfold pk
      field_simp
      ring
    rw [e, m2]
    field_simp
    ring
  set b := Real.sqrt (5 * L) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 5 * L := Real.sq_sqrt (by positivity)
  let r : ℝ → ℝ := fun x => -(2 * x) / (100 * L) + 4 * x ^ 3 / (800 * L ^ 2)
  let r1 : ℝ → ℝ := fun x => -2 / (100 * L) + 12 * x ^ 2 / (800 * L ^ 2)
  let g : ℝ → ℝ := fun x => -x ^ 2 / (100 * L) + x ^ 4 / (800 * L ^ 2)
  have dr : ∀ x, HasDerivAt r (r1 x) x := fun x =>
    ((((hasDerivAt_id' x).const_mul 2).neg.div_const _).add (((hasDerivAt_pow 3 x).const_mul 4).div_const _)).congr_deriv (by
      simp only [r1]
      push_cast
      ring)
  have dg : ∀ x, HasDerivAt g (r x) x := fun x =>
    (((hasDerivAt_pow 2 x).neg.div_const _).add ((hasDerivAt_pow 4 x).div_const _)).congr_deriv (by
      simp only [r]
      push_cast
      ring)
  have hh : ∀ x ∈ Icc 0 b, 0 ≤ pk m (m / L ^ 2) x - r1 x - r x ^ 2 := fun x hx => by
    set s := x ^ 2 / L with hsd
    have hx2 : x ^ 2 = L * s := by rw [hsd]; field_simp
    have s0 : 0 ≤ s := by positivity
    have s5 : s ≤ 5 := by
      rw [hsd, div_le_iff₀ hL0, ← hb2]
      exact pow_le_pow_left₀ hx.1 hx.2 2
    have e1 : r1 x = 1 / (100 * L) * (-2 + 3 / 2 * s) := by
      simp only [r1]
      rw [hx2]
      field_simp
      ring
    have e2 : r x ^ 2 = 1 / (100 * L) * (s / 100 * (s / 2 - 2) ^ 2) := by
      have : r x = x * (1 / (100 * L) * (s / 2 - 2)) := by
        simp only [r]
        rw [show x ^ 3 = x * x ^ 2 by ring, hx2]
        field_simp
        ring
      rw [this, mul_pow, hx2]
      field_simp
      ring
    rw [hp, e1, e2, ← hsd]
    have iL : 0 ≤ 1 / L ∧ 1 / L ≤ 1 / 900 := ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hL1⟩
    have key : 0 ≤ (1 / L - s) ^ 2 - 1 - (-2 + 3 / 2 * s) - s / 100 * (s / 2 - 2) ^ 2 := by
      have k1 : (s / 2 - 2) ^ 2 ≤ 4 := by nlinarith
      have k2 : s / 100 * (s / 2 - 2) ^ 2 ≤ s / 100 * 4 := mul_le_mul_of_nonneg_left k1 (by positivity)
      have k3 : 1 / L * s ≤ 1 / 900 * s := mul_le_mul_of_nonneg_right iL.2 s0
      nlinarith [sq_nonneg (s - 4 / 5), sq_nonneg (1 / L)]
    have : 1 / (100 * L) * ((1 / L - s) ^ 2 - 1) - 1 / (100 * L) * (-2 + 3 / 2 * s) - 1 / (100 * L) * (s / 100 * (s / 2 - 2) ^ 2)
        = 1 / (100 * L) * ((1 / L - s) ^ 2 - 1 - (-2 + 3 / 2 * s) - s / 100 * (s / 2 - 2) ^ 2) := by ring
    rw [this]
    exact mul_nonneg (by positivity) key
  have r0 : r 0 = 0 := by simp [r]
  have ee : ∀ x, Real.exp (g x) * Real.exp (-g x) = 1 := fun x => by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have key := pos_sys (a := 0) (b := b) (A := fun x => (w x - r x * v x) * Real.exp (g x)) (B := fun x => v x * Real.exp (-g x))
    (α := fun x => (pk m (m / L ^ 2) x - r1 x - r x ^ 2) * (Real.exp (g x) * Real.exp (g x)))
    (β := fun x => Real.exp (-g x) * Real.exp (-g x))
    (fun x _ => (((hs x).2.sub ((dr x).mul (hs x).1)).mul (dg x).exp).congr_deriv (by
      have := ee x
      calc (pk m (m / L ^ 2) x * v x - (r1 x * v x + r x * w x)) * Real.exp (g x) + (w x - r x * v x) * (Real.exp (g x) * r x)
          = (pk m (m / L ^ 2) x - r1 x - r x ^ 2) * v x * Real.exp (g x) * 1 := by ring
        _ = (pk m (m / L ^ 2) x - r1 x - r x ^ 2) * v x * Real.exp (g x) * (Real.exp (g x) * Real.exp (-g x)) := by rw [this]
        _ = _ := by ring))
    (fun x _ => ((hs x).1.mul (dg x).neg.exp).congr_deriv (by
      have := ee x
      calc w x * Real.exp (-g x) + v x * (Real.exp (-g x) * -r x) = (w x - r x * v x) * Real.exp (-g x) * 1 := by ring
        _ = (w x - r x * v x) * Real.exp (-g x) * (Real.exp (g x) * Real.exp (-g x)) := by rw [this]
        _ = _ := by ring))
    (fun x hx => mul_nonneg (hh x hx) (by positivity)) (fun x _ => by positivity)
    (by show 0 ≤ (w 0 - r 0 * v 0) * Real.exp (g 0); rw [w0, r0]; simp)
    (by show 0 < v 0 * Real.exp (-g 0); rw [v0]; positivity)
  have vpos : ∀ x ∈ Icc 0 b, 0 < v x := fun x hx => pos_of_mul_pos_left (key x hx).1 (Real.exp_pos _).le
  have hbI : b ∈ Icc 0 b := right_mem_Icc.2 hb0
  have wb : 0 ≤ w b := by
    have a1 : 0 ≤ w b - r b * v b := nonneg_of_mul_nonneg_left (key b hbI).2 (Real.exp_pos _)
    have a2 : r b = b * (1 / (200 * L)) := by
      simp only [r]
      rw [show b ^ 3 = b * b ^ 2 by ring, hb2]
      field_simp
      ring
    have a3 : 0 ≤ r b * v b := mul_nonneg (by rw [a2]; positivity) (vpos b hbI).le
    linarith
  intro x hx
  rcases le_total x b with h | h
  · exact (vpos x ⟨hx, h⟩).le
  · refine (stay_pos hs (fun y hy => ?_) (vpos b hbI) wb x h).le
    rw [hp]
    refine mul_nonneg (by positivity) ?_
    have a1 : 5 ≤ y ^ 2 / L := by
      rw [le_div_iff₀ hL0, ← hb2]
      exact pow_le_pow_left₀ hb0 hy 2
    have a2 : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
    nlinarith

/-- 偶関数の、遠方で v′ ≤ −v をみたす正の解は L² に入る（補題・中） -/
theorem mem_of_decay {q v w : ℝ → ℝ} (hs : IsSol q v w) (he : ∀ x, v (-x) = v x) {X : ℝ} (hX : 0 ≤ X)
    (hv : ∀ x, 0 ≤ x → 0 < v x) (hd : ∀ x, X ≤ x → w x ≤ -v x) : Memℒp v 2 (volume : Measure ℝ) := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hs x).1.continuousAt
  have hm := mono_Ici (f := fun x => -(v x * Real.exp x)) (f' := fun x => -(w x * Real.exp x + v x * Real.exp x)) (b := X)
    (fun x _ => ((hs x).1.mul (Real.hasDerivAt_exp x)).neg) fun x hx => by
      have := mul_nonneg (sub_nonneg.2 (hd x hx)) (Real.exp_pos x).le
      beta_reduce
      linarith [show (-v x - w x) * Real.exp x = -(w x * Real.exp x + v x * Real.exp x) by ring]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn (f := fun x => v x * Real.exp x)
    (cv.mul Real.continuous_exp).continuousOn
  have b1 : ∀ x, 0 ≤ x → v x * Real.exp x ≤ M := by
    intro x hx
    rcases le_total x X with h | h
    · exact (le_abs_self _).trans (hM x ⟨hx, h⟩)
    · have h1 : -(v X * Real.exp X) ≤ -(v x * Real.exp x) := hm (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
      have h2 := (le_abs_self _).trans (hM X ⟨hX, le_rfl⟩)
      linarith
  have b2 : ∀ x, 0 ≤ x → |v x| ≤ M * Real.exp (-x) := fun x hx => by
    rw [abs_of_pos (hv x hx)]
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc v x = v x * Real.exp x * Real.exp (-x) := by rw [mul_assoc, e, mul_one]
      _ ≤ M * Real.exp (-x) := mul_le_mul_of_nonneg_right (b1 x hx) (Real.exp_pos _).le
  have b3 : ∀ x, |v x| ≤ M * Real.exp (-|x|) := fun x => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact b2 x h
    · rw [abs_of_nonpos h, ← he x]
      exact b2 (-x) (by linarith)
  have hM0 : 0 ≤ M := by
    have := (abs_nonneg _).trans (b3 0)
    rw [abs_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact this
  rw [memℒp_two_iff_integrable_sq cv.aestronglyMeasurable]
  refine (CFT.ModEnergy.exp_abs_int.const_mul (M ^ 2)).mono' (cv.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have e0 := Real.exp_pos (-|x|)
  have e1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg x))
  calc |v x| ^ 2 ≤ (M * Real.exp (-|x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (b3 x) 2
    _ = M ^ 2 * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
    _ ≤ M ^ 2 * (Real.exp (-|x|) * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 e0.le) (sq_nonneg _)
    _ = M ^ 2 * Real.exp (-|x|) := by rw [mul_one]

/-- 見出し XII.8 の有限の結合の部分（定理・重）：どの n ≥ 1 についても、0 < K ≤ ½ と、正の偶関数 ψ ∈ L²(ℝ)（C² 級）があって
    −ψ″/(4K) + K(1 − f²)²ψ = (n + ½)ψ。K = 3π²/(ħg²) とおけば、有限の結合 ħg² = 3π²/K で YM の準位が Ω の準位 n + ½ に一致する -/
theorem finite_coupling_coincidence (n : ℕ) (hn : 1 ≤ n) : ∃ K : ℝ, 0 < K ∧ K ≤ 1 / 2 ∧ ∃ ψ ψ1 ψ2 : ℝ → ℝ,
    (∀ f, HasDerivAt ψ (ψ1 f) f) ∧ (∀ f, HasDerivAt ψ1 (ψ2 f) f) ∧ Continuous ψ2 ∧ (∀ f, 0 < ψ f) ∧ (∀ f, ψ (-f) = ψ f) ∧
    Memℒp ψ 2 (volume : Measure ℝ) ∧ ∀ f, -(ψ2 f) / (4 * K) + K * (1 - f ^ 2) ^ 2 * ψ f = ((n : ℝ) + 1 / 2) * ψ f := by
  set m : ℝ := 2 * n + 1 with hmd
  have hm : 3 ≤ m := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hmd]
    linarith
  set L : ℝ := 100 * m ^ 2 with hL
  have hL1 : 900 ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := by linarith
  set k0 := m / L ^ 2 with hk0
  have k0p : 0 < k0 := by positivity
  have k01 : k0 ≤ 1 := by
    rw [hk0, div_le_one (by positivity)]
    nlinarith
  set Y := (m + 1 / k0) / k0 with hY
  have hY0 : 0 ≤ Y := by positivity
  obtain ⟨k, hk, v, w, hs, v0, w0, hv, hd⟩ := shooting (p := pk m) (k0 := k0) (k1 := 1) (X := 2 + Y) k01 (by linarith) (pk_cont m)
    (fun R => ⟨2 * (1 + R ^ 2) ^ 2 + m, by positivity, fun k hk k' hk' x hx => by
      have e : pk m k x - pk m k' x = ((k + k') * (1 - x ^ 2) ^ 2 - m) * (k - k') := by unfold pk; ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have a1 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      have a2 : (1 - x ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
      have a3 : 0 ≤ k + k' := by linarith [hk.1, hk'.1]
      have a4 : k + k' ≤ 2 := by linarith [hk.2, hk'.2]
      have a5 : (k + k') * (1 - x ^ 2) ^ 2 ≤ 2 * (1 + R ^ 2) ^ 2 := mul_le_mul a4 a2 (sq_nonneg _) two_pos.le
      have a6 := mul_nonneg a3 (sq_nonneg (1 - x ^ 2))
      have a7 := sq_nonneg (1 + R ^ 2)
      exact abs_le.2 ⟨by linarith, by linarith⟩⟩)
    (fun k hk x hx => by
      have kp : 0 < k := k0p.trans_le hk.1
      have a1 : 1 + Y ≤ x ^ 2 - 1 := by nlinarith
      have a2 : 1 + Y ≤ (1 - x ^ 2) ^ 2 := by nlinarith
      have a3 : m + 1 / k0 ≤ k0 * (1 - x ^ 2) ^ 2 := by
        have : k0 * Y = m + 1 / k0 := mul_div_cancel₀ _ k0p.ne'
        nlinarith
      have a4 : 1 / k0 ≤ k * (1 - x ^ 2) ^ 2 - m := by
        have := mul_le_mul_of_nonneg_right hk.1 (sq_nonneg (1 - x ^ 2))
        linarith
      have a5 : 1 ≤ k * (1 / k0) := by rw [mul_one_div, le_div_iff₀ k0p, one_mul]; exact hk.1
      calc (1 : ℝ) ≤ k * (1 / k0) := a5
        _ ≤ k * (k * (1 - x ^ 2) ^ 2 - m) := mul_le_mul_of_nonneg_left a4 kp.le
        _ = pk m k x := by unfold pk; ring)
    (pos_at_small hm hL) (neg_at_one hm)
  have kp : 0 < k := k0p.trans_le hk.1
  -- 偶関数であること
  have hev : ∀ x, pk m k (-x) = pk m k x := fun x => by unfold pk; rw [neg_sq]
  have hr : IsSol (pk m k) (fun x => v (-x)) fun x => -w (-x) := fun x => by
    have h1 := (hs (-x)).1.comp x (hasDerivAt_neg' x)
    have h2 := ((hs (-x)).2.comp x (hasDerivAt_neg' x)).neg
    refine ⟨h1.congr_deriv (by ring), h2.congr_deriv ?_⟩
    rw [hev]
    ring
  have ev0 : ∀ x, 0 ≤ x → v (-x) = v x := fun x hx => by
    obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn (pk_cont m k).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn
      (f := v) fun y _ => (hs y).1.continuousAt.continuousWithinAt
    have c := sol_close hr hs (by simp) (by simp [w0]) (R := x) (P := P) (M := M) (δ := 0) (fun y hy => hP y hy) (fun y hy => hM y hy)
      (fun y _ => by simp) x ⟨hx, le_rfl⟩
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at c
    have c1 : (v (-x) - v x) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (-w (-x) - w x)]) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 c1)
  have ev : ∀ x, v (-x) = v x := fun x => by
    rcases le_total 0 x with h | h
    · exact ev0 x h
    · have := ev0 (-x) (by linarith)
      rw [neg_neg] at this
      exact this.symm
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hs x).1.continuousAt
  refine ⟨k / 2, by linarith, by linarith [hk.2], v, w, fun x => pk m k x * v x, fun x => (hs x).1, fun x => (hs x).2,
    (pk_cont m k).mul cv, fun x => ?_, ev, mem_of_decay hs ev (by linarith) hv hd, fun x => ?_⟩
  · rcases le_total 0 x with h | h
    · exact hv x h
    · rw [← ev x]
      exact hv (-x) (by linarith)
  · show -(pk m k x * v x) / (4 * (k / 2)) + k / 2 * (1 - x ^ 2) ^ 2 * v x = ((n : ℝ) + 1 / 2) * v x
    have hmn : (n : ℝ) + 1 / 2 = m / 2 := by rw [hmd]; ring
    rw [hmn]
    unfold pk
    field_simp
    ring

/-- 見出し XII.8（定理・重）。(1) 弱結合：井戸の振動数は 2 で、調和近似の数 2m + 1 はどの n + ½ とも ½ 以上離れている（厳密な準位の極限は含まない）。
    (2) 有限の結合：どの n ≥ 1 についても結合定数 g > 0 があって、K = 3π²/g² のハミルトニアン（ħ = 1）が準位 n + ½ をもつ。
    固有関数は f ∈ ℝ で正の偶関数で L² に入る。(3) その g では K ≤ ½ なので、候補の式 K = n + ½（α = 3π/(4n + 2)）の値ではない -/
theorem xii8_headline :
    (∀ K : ℝ, K ≠ 0 → Real.sqrt (K * (12 * 1 ^ 2 - 4) / (2 * K)) = 2 ∧ ∀ m : ℕ, 2 * ((m : ℝ) + 1 / 2) = 2 * (m : ℝ) + 1) ∧
    (∀ m n : ℕ, 1 / 2 ≤ |(2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2)|) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ g : ℝ, 0 < g ∧ 3 * Real.pi ^ 2 / g ^ 2 ≤ 1 / 2 ∧ 3 * Real.pi ^ 2 / g ^ 2 ≠ (n : ℝ) + 1 / 2 ∧
      g ^ 2 / (4 * Real.pi) ≠ 3 * Real.pi / (4 * n + 2) ∧ ∃ ψ ψ1 ψ2 : ℝ → ℝ,
      (∀ f, HasDerivAt ψ (ψ1 f) f) ∧ (∀ f, HasDerivAt ψ1 (ψ2 f) f) ∧ Continuous ψ2 ∧ (∀ f, 0 < ψ f) ∧ (∀ f, ψ (-f) = ψ f) ∧
      Memℒp ψ 2 (volume : Measure ℝ) ∧
      ∀ f, -(ψ2 f) / (4 * (3 * Real.pi ^ 2 / g ^ 2)) + 3 * Real.pi ^ 2 / g ^ 2 * (1 - f ^ 2) ^ 2 * ψ f = ((n : ℝ) + 1 / 2) * ψ f := by
  refine ⟨fun K hK => ⟨(CFT.NumericCertification.well_frequency K hK).2.1, (CFT.NumericCertification.well_frequency K hK).2.2⟩,
    fun m n => (CFT.NumericCertification.level_separation m n).1, fun n hn => ?_⟩
  obtain ⟨K, hK, hK2, h⟩ := finite_coupling_coincidence n hn
  have hπ := Real.pi_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < 3 * Real.pi ^ 2 / K := by positivity
  have hg : Real.sqrt (3 * Real.pi ^ 2 / K) ^ 2 = 3 * Real.pi ^ 2 / K := Real.sq_sqrt hq.le
  have e : 3 * Real.pi ^ 2 / Real.sqrt (3 * Real.pi ^ 2 / K) ^ 2 = K := by
    rw [hg]
    field_simp
  refine ⟨Real.sqrt (3 * Real.pi ^ 2 / K), Real.sqrt_pos.2 hq, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact hK2
  · rw [e]
    intro h1
    linarith
  · rw [hg]
    intro h1
    have h2 : (n : ℝ) + 1 / 2 = K := by
      have h3 : 0 < 4 * (n : ℝ) + 2 := by linarith
      rw [div_div, div_eq_div_iff (by positivity) h3.ne'] at h1
      have h4 : 3 * Real.pi ^ 2 * (4 * (n : ℝ) + 2) = 3 * Real.pi ^ 2 * (4 * K) := by rw [h1]; ring
      have h5 := mul_left_cancel₀ (by positivity : 3 * Real.pi ^ 2 ≠ 0) h4
      linarith
    linarith
  · rw [e]
    exact h

end CFT.FiniteCoupling
