/-
  首と帽子の滑らかなつなぎ目、3 段目:幅 → 0 の極限(e = 0)で、帽子に乗るこぶの大きさ λ がある

  伸ばした変数で、e = 0 の出発の解は ξ = X、X' = V、V' = S²、W = −e·w。
  後半 s ∈ [1, 1 + m] では、r(s) は出発の解のまま w だけを変え、長さの目盛り dl/ds を拘束から決める
  (後半の s は l/e ではない)。w を出発の解 ω から帽子の値 √(2X) へつなぎ、こぶ λχ(1 − χ) を足す:
    w = (1 − χ)ω + χ√(2X) + λχ(1 − χ)、 χ(s) = S((s − 1)/m)
  r(dr/dl)² = e²Z とおくと、e = 0 では Z' = (2w'²/V) Z。Z(1) = V(1)² から始めるので、終点の値は
    Z(1 + m) = V(1)² exp E(λ)、 E(λ) = ∫₁^{1+m} 2w'²/V
  帽子に乗る条件は Z(1 + m) = 2X(1 + m)。

  定理 limit_shoot:ある m ≥ 1(S' の上界にとる)で
    * λ = 0 では、終点の値は帽子の値より真に小さい(|w'| ≤ 1 と、V² < 2X から)
    * ある L > 0 では、真に大きい(E は λ の 2 次式で、λ² の係数が正)
    * 0 < λ < L で、ちょうど等しくなるものがある

  断り:Z の式と、終点の値が V(1)² exp E(λ) になることは、このファイルでは示していない(定理は
  V(1)² exp E(λ) について述べる)。e = 0 の極限だけで、小さい e > 0 の切り口への移行は次の段。
-/
import CFT.Junction.SmoothJunctionStart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-! ### 段の微分 -/

theorem st_hasDeriv (s : ℝ) : HasDerivAt st (deriv st s) s :=
  ((st_contDiff.differentiable (by simp)) s).hasDerivAt

theorem st'_continuous : Continuous (deriv st) := st_contDiff.continuous_deriv (by simp)

theorem st'_nonneg (s : ℝ) : 0 ≤ deriv st s := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (st_hasDeriv s)) (Eventually.of_forall fun y => ?_)
  rw [slope_def_field]
  rcases le_total s y with h | h
  · exact div_nonneg (sub_nonneg.mpr (st_mono h)) (sub_nonneg.mpr h)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (st_mono h)) (sub_nonpos.mpr h)

theorem st'_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ s, deriv st s ≤ M := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image st'_continuous.continuousOn
  refine ⟨max 1 K, le_max_left _ _, fun s => ?_⟩
  by_cases h : s ∈ Icc (0 : ℝ) 1
  · exact (hK (mem_image_of_mem _ h)).trans (le_max_right _ _)
  · have : deriv st s = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have k : st =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [gt_mem_nhds h] with y hy
          exact st_zero (le_of_lt hy)
        rw [k.deriv_eq, deriv_const]
      · have k : st =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
          filter_upwards [lt_mem_nhds h] with y hy
          exact st_one (le_of_lt hy)
        rw [k.deriv_eq, deriv_const]
    rw [this]; exact zero_le_one.trans (le_max_left _ _)

theorem st_pos {s : ℝ} (h : 0 < s) : 0 < st s := Real.smoothTransition.pos_of_pos h
theorem st_lt {s : ℝ} (h : s < 1) : st s < 1 := Real.smoothTransition.lt_one_of_lt_one h

/-! ### 積分の正値 -/

theorem I1_pos {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) {e s : ℝ} (h : ∀ t, 0 < t → 0 < g e t)
    (hs : 0 < s) : 0 < I1 g e s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((slice hg e).intervalIntegrable _ _) (fun t ht => h t ht.1) hs

theorem I2_pos {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) {e s : ℝ} (h : ∀ t, 0 < t → 0 < g e t)
    (hs : 0 < s) : 0 < I2 g e s := I1_pos (I1_continuous hg) (fun _ ht => I1_pos hg h ht) hs

/-! ### e = 0 の出発の解 -/

/-- e = 0 の ξ'' = S² -/
noncomputable def G0 (_ s : ℝ) : ℝ := st s ^ 2

theorem G0_continuous : Continuous fun q : ℝ × ℝ => G0 q.1 q.2 := (st_continuous.comp continuous_snd).pow 2

/-- e = 0 の ξ' -/
noncomputable def V (s : ℝ) : ℝ := I1 G0 0 s

/-- e = 0 の ξ -/
noncomputable def X (s : ℝ) : ℝ := I2 G0 0 s

theorem V_hasDeriv (s : ℝ) : HasDerivAt V (st s ^ 2) s := I1_hasDeriv G0_continuous 0 s
theorem X_hasDeriv (s : ℝ) : HasDerivAt X (V s) s := I2_hasDeriv G0_continuous 0 s
theorem V_continuous : Continuous V := continuous_iff_continuousAt.mpr fun s => (V_hasDeriv s).continuousAt
theorem X_continuous : Continuous X := continuous_iff_continuousAt.mpr fun s => (X_hasDeriv s).continuousAt
theorem V_pos {s : ℝ} (h : 0 < s) : 0 < V s := I1_pos G0_continuous (fun _ ht => pow_pos (st_pos ht) 2) h
theorem X_pos {s : ℝ} (h : 0 < s) : 0 < X s := I2_pos G0_continuous (fun _ ht => pow_pos (st_pos ht) 2) h
theorem V_zero : V 0 = 0 := I1_zero (fun s hs => by simp [G0, st_zero hs]) le_rfl
theorem X_zero : X 0 = 0 := I2_zero (fun s hs => by simp [G0, st_zero hs]) le_rfl

/-- 非負の微分をもつ関数は [a, ∞) で増える -/
theorem mono_of {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (h : ∀ s, a ≤ s → 0 ≤ f' s) {x y : ℝ}
    (hx : a ≤ x) (hxy : x ≤ y) : f x ≤ f y :=
  monotoneOn_of_deriv_nonneg (convex_Ici a) (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Ici] at hs; rw [(hf s).deriv]; exact h s (le_of_lt hs)) hx (hx.trans hxy) hxy

/-- V ≤ Sω -/
theorem V_le {s : ℝ} (h : 0 ≤ s) : V s ≤ st s * om s := by
  have k : ∫ t in (0 : ℝ)..s, st t ^ 2 ≤ ∫ t in (0 : ℝ)..s, st s * st t :=
    intervalIntegral.integral_mono_on h ((st_continuous.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul st_continuous).intervalIntegrable _ _) fun t ht => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (st_mono ht.2) (st_nonneg t)
  rw [intervalIntegral.integral_const_mul] at k
  exact k

/-- ω² ≥ 2X -/
theorem X_le {s : ℝ} (h : 0 ≤ s) : 2 * X s ≤ om s ^ 2 := by
  have k := mono_of (f := fun s => om s ^ 2 - 2 * X s) (f' := fun s => 2 * om s * st s - 2 * V s) (a := 0)
    (fun s => (((om_hasDeriv s).pow 2).sub ((X_hasDeriv s).const_mul 2)).congr_deriv (by simp))
    (fun s hs => by show 0 ≤ 2 * om s * st s - 2 * V s; nlinarith [V_le hs]) le_rfl h
  simp only [om_zero le_rfl, X_zero] at k
  linarith

/-- V² < 2X(帽子では等号) -/
theorem V_lt {s : ℝ} (h : 1 ≤ s) : V s ^ 2 < 2 * X s := by
  have d : ∀ s, HasDerivAt (fun s => 2 * X s - V s ^ 2) (2 * V s * (1 - st s ^ 2)) s := fun s =>
    (((X_hasDeriv s).const_mul 2).sub ((V_hasDeriv s).pow 2)).congr_deriv (by simp; ring)
  have a : (fun s => 2 * X s - V s ^ 2) 0 < (fun s => 2 * X s - V s ^ 2) 1 :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun s _ => (d s).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(d s).deriv]
        have := st_lt hs.2
        have p := st_nonneg s
        exact mul_pos (mul_pos two_pos (V_pos hs.1)) (by nlinarith))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have b := mono_of d (a := 1) (fun s hs => by simp [st_one hs]) le_rfl h
  simp only [X_zero, V_zero] at a b
  linarith

/-- s ≥ 1 では ω − V は 1 以下 -/
theorem om_sub_V {s : ℝ} (h : 1 ≤ s) : om s - V s ≤ 1 := by
  have b := mono_of (f := fun s => V s - om s) (f' := fun s => st s ^ 2 - st s) (a := 1)
    (fun s => (V_hasDeriv s).sub (om_hasDeriv s)) (fun s hs => by simp [st_one hs]) le_rfl h
  have o := om_le zero_le_one
  rw [st_one le_rfl] at o
  have v := V_pos zero_lt_one
  simp only at b
  linarith

/-- 帽子の値 √(2X) -/
noncomputable def Q (s : ℝ) : ℝ := √(2 * X s)

theorem Q_pos {s : ℝ} (h : 0 < s) : 0 < Q s := Real.sqrt_pos.mpr (by linarith [X_pos h])
theorem Q_sq {s : ℝ} (h : 0 < s) : Q s ^ 2 = 2 * X s := Real.sq_sqrt (by linarith [X_pos h])
theorem Q_continuous : Continuous Q := (continuous_const.mul X_continuous).sqrt
theorem Q_hasDeriv {s : ℝ} (h : 0 < s) : HasDerivAt Q (V s / Q s) s := by
  refine (((X_hasDeriv s).const_mul 2).sqrt (by linarith [X_pos h])).congr_deriv ?_
  exact mul_div_mul_left _ _ two_ne_zero
theorem V_le_Q {s : ℝ} (h : 1 ≤ s) : V s ≤ Q s := Real.le_sqrt_of_sq_le (V_lt h).le
theorem Q_le_om {s : ℝ} (h : 0 ≤ s) : Q s ≤ om s := Real.sqrt_le_iff.mpr ⟨om_nonneg h, X_le h⟩

/-! ### つなぎの w -/

/-- つなぎの段 -/
noncomputable def ch (m s : ℝ) : ℝ := st ((s - 1) / m)

/-- その微分 -/
noncomputable def ch' (m s : ℝ) : ℝ := deriv st ((s - 1) / m) / m

theorem ch_hasDeriv (m s : ℝ) : HasDerivAt (ch m) (ch' m s) s := by
  have h : HasDerivAt (fun s : ℝ => (s - 1) / m) (1 / m) s := ((hasDerivAt_id' s).sub_const 1).div_const m
  exact ((st_hasDeriv _).comp s h).congr_deriv (by rw [ch', mul_one_div])

theorem ch_continuous (m : ℝ) : Continuous (ch m) := st_continuous.comp ((continuous_id.sub continuous_const).div_const m)
theorem ch'_continuous (m : ℝ) : Continuous (ch' m) :=
  (st'_continuous.comp ((continuous_id.sub continuous_const).div_const m)).div_const m

theorem ch_start {m s : ℝ} (hm : 0 < m) (h : s ≤ 1) : ch m s = 0 :=
  st_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
theorem ch_end {m s : ℝ} (hm : 0 < m) (h : 1 + m ≤ s) : ch m s = 1 :=
  st_one ((one_le_div hm).mpr (by linarith))

/-- 出発の ω から、帽子の値 q へつなぎ、こぶ λχ(1 − χ) を足す -/
noncomputable def ww (m : ℝ) (q : ℝ → ℝ) (k s : ℝ) : ℝ :=
  (1 - ch m s) * om s + ch m s * q s + k * (ch m s * (1 - ch m s))

/-- その微分 -/
noncomputable def ww' (m : ℝ) (q q' : ℝ → ℝ) (k s : ℝ) : ℝ :=
  (1 - ch m s) * st s + ch m s * q' s - ch' m s * (om s - q s) + k * (ch' m s * (1 - 2 * ch m s))

theorem ww_hasDeriv {m : ℝ} {q q' : ℝ → ℝ} {k s : ℝ} (h : HasDerivAt q (q' s) s) :
    HasDerivAt (ww m q k) (ww' m q q' k s) s := by
  have c := ch_hasDeriv m s
  refine ((((c.const_sub 1).mul (om_hasDeriv s)).add (c.mul h)).add
    ((c.mul (c.const_sub 1)).const_mul k)).congr_deriv ?_
  unfold ww'; ring

theorem ww_start {m : ℝ} {q : ℝ → ℝ} {k s : ℝ} (hm : 0 < m) (h : s ≤ 1) : ww m q k s = om s := by
  simp [ww, ch_start hm h]
theorem ww_end {m : ℝ} {q : ℝ → ℝ} {k s : ℝ} (hm : 0 < m) (h : 1 + m ≤ s) : ww m q k s = q s := by
  simp [ww, ch_end hm h]

/-! ### 終点の値 -/

/-- e = 0 での w' -/
noncomputable def wL (m k s : ℝ) : ℝ := ww' m Q (fun s => V s / Q s) k s

theorem wL_hasDeriv {m k s : ℝ} (h : 0 < s) : HasDerivAt (ww m Q k) (wL m k s) s :=
  ww_hasDeriv (q' := fun s => V s / Q s) (Q_hasDeriv h)

/-- E(λ) = ∫₁^{1+m} 2w'²/V -/
noncomputable def E (m k : ℝ) : ℝ := ∫ s in (1 : ℝ)..(1 + m), 2 * wL m k s ^ 2 / V s

/-- こぶのないつなぎでは |w'| ≤ 1 -/
theorem wL_sq_le {m : ℝ} (hm : 1 ≤ m) (hM : ∀ s, deriv st s ≤ m) {s : ℝ} (h : 1 ≤ s) : wL m 0 s ^ 2 ≤ 1 := by
  have m0 : 0 < m := by linarith
  have q0 := Q_pos (zero_lt_one.trans_le h)
  have v0 := V_pos (zero_lt_one.trans_le h)
  have a0 : 0 ≤ V s / Q s := (div_pos v0 q0).le
  have a1 : V s / Q s ≤ 1 := (div_le_one q0).mpr (V_le_Q h)
  have c0 : 0 ≤ ch m s := st_nonneg _
  have c1 : ch m s ≤ 1 := st_le _
  have d0 : 0 ≤ ch' m s := div_nonneg (st'_nonneg _) m0.le
  have d1 : ch' m s ≤ 1 := (div_le_one m0).mpr (hM _)
  have o0 : 0 ≤ om s - Q s := sub_nonneg.mpr (Q_le_om (by linarith))
  have o1 : om s - Q s ≤ 1 := by linarith [om_sub_V h, V_le_Q h]
  have e : wL m 0 s = (1 - ch m s) + ch m s * (V s / Q s) - ch' m s * (om s - Q s) := by
    unfold wL ww'; rw [st_one h]; ring
  have p0 := mul_nonneg d0 o0
  have p1 : ch' m s * (om s - Q s) ≤ 1 := mul_le_one₀ d1 o0 o1
  have r0 := mul_nonneg c0 a0
  have r1 : ch m s * (V s / Q s) ≤ ch m s := mul_le_of_le_one_right c0 a1
  rw [sq_le_one_iff_abs_le_one, e, abs_le]
  constructor <;> linarith

theorem wL_continuousOn (m k : ℝ) : ContinuousOn (wL m k) (Ici 1) := by
  have c := (ch_continuous m).continuousOn (s := Ici (1 : ℝ))
  have c' := (ch'_continuous m).continuousOn (s := Ici (1 : ℝ))
  have q := Q_continuous.continuousOn (s := Ici (1 : ℝ))
  have r : ContinuousOn (fun s => V s / Q s) (Ici 1) :=
    V_continuous.continuousOn.div q fun s hs => (Q_pos (zero_lt_one.trans_le hs)).ne'
  exact (((((continuousOn_const.sub c).mul st_continuous.continuousOn).add (c.mul r)).sub
    (c'.mul (om_continuous.continuousOn.sub q))).add
      (continuousOn_const.mul (c'.mul (continuousOn_const.sub (continuousOn_const.mul c)))))

/-- E は λ の 2 次式で、λ² の係数は正 -/
theorem E_quadratic {m : ℝ} (hm : 0 < m) : ∃ B K : ℝ, 0 < K ∧ ∀ k, E m k = E m 0 + k * B + k ^ 2 * K := by
  have h1 : (1 : ℝ) ≤ 1 + m := by linarith
  have sub : uIcc (1 : ℝ) (1 + m) ⊆ Ici 1 := by rw [uIcc_of_le h1]; exact fun s hs => hs.1
  have v0 : ∀ s ∈ Ici (1 : ℝ), V s ≠ 0 := fun s hs => (V_pos (zero_lt_one.trans_le hs)).ne'
  let b : ℝ → ℝ := fun s => ch' m s * (1 - 2 * ch m s)
  have bc : Continuous b := (ch'_continuous m).mul (continuous_const.sub (continuous_const.mul (ch_continuous m)))
  have wc := wL_continuousOn m 0
  have f0 : ContinuousOn (fun s => 2 * wL m 0 s ^ 2 / V s) (Ici 1) :=
    (continuousOn_const.mul (wc.pow 2)).div V_continuous.continuousOn v0
  have f1 : ContinuousOn (fun s => 4 * (wL m 0 s * b s) / V s) (Ici 1) :=
    (continuousOn_const.mul (wc.mul bc.continuousOn)).div V_continuous.continuousOn v0
  have f2 : ContinuousOn (fun s => 2 * b s ^ 2 / V s) (Ici 1) :=
    (continuousOn_const.mul (bc.continuousOn.pow 2)).div V_continuous.continuousOn v0
  have i0 := (f0.mono sub).intervalIntegrable (μ := volume)
  have i1 := (f1.mono sub).intervalIntegrable (μ := volume)
  have i2 := (f2.mono sub).intervalIntegrable (μ := volume)
  refine ⟨∫ s in (1 : ℝ)..(1 + m), 4 * (wL m 0 s * b s) / V s, ∫ s in (1 : ℝ)..(1 + m), 2 * b s ^ 2 / V s, ?_, ?_⟩
  · -- こぶの微分は恒等的に 0 ではない
    let β : ℝ → ℝ := fun s => ch m s * (1 - ch m s)
    have dβ : ∀ s, HasDerivAt β (b s) s := fun s =>
      ((ch_hasDeriv m s).mul ((ch_hasDeriv m s).const_sub 1)).congr_deriv (by simp only [b]; ring)
    obtain ⟨c, hc, hbc⟩ := exists_hasDerivAt_eq_slope β b (show (1 : ℝ) < 1 + m / 2 by linarith)
      (fun s _ => (dβ s).continuousAt.continuousWithinAt) (fun s _ => dβ s)
    have e1 : β 1 = 0 := by simp [β, ch_start hm le_rfl]
    have e2 : 0 < β (1 + m / 2) := by
      have : (1 + m / 2 - 1) / m = 1 / 2 := by field_simp; ring
      simp only [β, ch, this]
      exact mul_pos (st_pos (by norm_num)) (sub_pos.mpr (st_lt (by norm_num)))
    have hb : 0 < b c := by rw [hbc, e1, sub_zero]; exact div_pos e2 (by linarith)
    refine intervalIntegral.integral_pos (by linarith) (f2.mono fun s hs => hs.1) (fun s hs => ?_)
      ⟨c, ⟨hc.1.le, by linarith [hc.2]⟩, ?_⟩
    · exact div_nonneg (by positivity) (V_pos (zero_lt_one.trans hs.1)).le
    · exact div_pos (by positivity) (V_pos (zero_lt_one.trans hc.1))
  · intro k
    unfold E
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i0 (i1.const_mul k),
      ← intervalIntegral.integral_add (i0.add (i1.const_mul k)) (i2.const_mul (k ^ 2))]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have e : wL m k s = wL m 0 s + k * b s := by simp only [wL, ww', b]; ring
    simp only [e]
    ring

/-- こぶがなければ、終点の値は V(1 + m)² 以下 -/
theorem end_le {m : ℝ} (hm : 1 ≤ m) (hM : ∀ s, deriv st s ≤ m) : V 1 ^ 2 * Real.exp (E m 0) ≤ V (1 + m) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + m := by linarith
  have v1 := V_pos zero_lt_one
  have v2 := V_pos (show 0 < 1 + m by linarith)
  have pos : ∀ s ∈ uIcc (1 : ℝ) (1 + m), 1 ≤ s := fun s hs => by rw [uIcc_of_le h1] at hs; exact hs.1
  have ic : IntervalIntegrable (fun s => 2 / V s) volume 1 (1 + m) :=
    ContinuousOn.intervalIntegrable fun s hs => (continuousAt_const.div V_continuous.continuousAt
      (V_pos (zero_lt_one.trans_le (pos s hs))).ne').continuousWithinAt
  have iw : IntervalIntegrable (fun s => 2 * wL m 0 s ^ 2 / V s) volume 1 (1 + m) :=
    ContinuousOn.intervalIntegrable (((continuousOn_const.mul ((wL_continuousOn m 0).pow 2)).div
      V_continuous.continuousOn fun s hs => (V_pos (zero_lt_one.trans_le hs)).ne').mono fun s hs => pos s hs)
  have a : E m 0 ≤ ∫ s in (1 : ℝ)..(1 + m), 2 / V s := by
    refine intervalIntegral.integral_mono_on h1 iw ic fun s hs => ?_
    exact div_le_div_of_nonneg_right (by linarith [wL_sq_le hm hM hs.1]) (V_pos (zero_lt_one.trans_le hs.1)).le
  have b : ∫ s in (1 : ℝ)..(1 + m), 2 / V s = 2 * Real.log (V (1 + m)) - 2 * Real.log (V 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => 2 * Real.log (V s)) (fun s hs => ?_) ic
    have h := pos s hs
    refine (((V_hasDeriv s).log (V_pos (zero_lt_one.trans_le h)).ne').const_mul 2).congr_deriv ?_
    rw [st_one h]; ring
  rw [b] at a
  calc V 1 ^ 2 * Real.exp (E m 0)
      ≤ V 1 ^ 2 * Real.exp (2 * Real.log (V (1 + m)) - 2 * Real.log (V 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (sq_nonneg _)
    _ = V (1 + m) ^ 2 := by
        rw [Real.exp_sub, two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_log v1, Real.exp_log v2]
        field_simp
        ring

/-- 極限 e = 0 で、終点の値は λ とともに帽子の値をまたぎ、ちょうど帽子に乗る λ がある -/
theorem limit_shoot : ∃ m : ℝ, 1 ≤ m ∧ V 1 ^ 2 * Real.exp (E m 0) < 2 * X (1 + m) ∧
    ∃ L : ℝ, 0 < L ∧ 2 * X (1 + m) < V 1 ^ 2 * Real.exp (E m L) ∧
      ∃ k, 0 < k ∧ k < L ∧ V 1 ^ 2 * Real.exp (E m k) = 2 * X (1 + m) := by
  obtain ⟨m, hm, hM⟩ := st'_bound
  have m0 : 0 < m := by linarith
  have lo : V 1 ^ 2 * Real.exp (E m 0) < 2 * X (1 + m) := (end_le hm hM).trans_lt (V_lt (by linarith))
  obtain ⟨B, K, K0, hE⟩ := E_quadratic m0
  have v1 : 0 < V 1 ^ 2 := pow_pos (V_pos zero_lt_one) 2
  -- 大きい λ
  obtain ⟨L, L0, hL⟩ : ∃ L : ℝ, 0 < L ∧ 2 * X (1 + m) / V 1 ^ 2 < E m L := by
    let c := 2 * X (1 + m) / V 1 ^ 2
    let L := (|c| + |E m 0| + |B| + 1) / K + 1
    have p : 0 < (|c| + |E m 0| + |B| + 1) / K := by positivity
    have L1 : 1 < L := by simp only [L]; linarith
    refine ⟨L, by linarith, ?_⟩
    rw [hE]
    have q : |c| + |E m 0| + |B| + 1 < L * K := by
      have : (|c| + |E m 0| + |B| + 1) / K < L := by simp only [L]; linarith
      exact (div_lt_iff₀ K0).mp this
    have a1 := le_abs_self c
    have a2 := neg_abs_le (E m 0)
    have a3 := neg_abs_le B
    have a4 := abs_nonneg c
    have a5 := abs_nonneg (E m 0)
    have a6 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ L)
    have a7 := mul_lt_mul_of_pos_left q (by linarith : 0 < L)
    show c < _
    nlinarith
  have hi : 2 * X (1 + m) < V 1 ^ 2 * Real.exp (E m L) := by
    have := (div_lt_iff₀ v1).mp (hL.trans ((lt_add_one _).trans_le (Real.add_one_le_exp (E m L))))
    linarith
  refine ⟨m, hm, lo, L, L0, hi, ?_⟩
  have c : Continuous fun k => V 1 ^ 2 * Real.exp (E m k) := by
    rw [show (fun k => V 1 ^ 2 * Real.exp (E m k)) = fun k => V 1 ^ 2 * Real.exp (E m 0 + k * B + k ^ 2 * K) from
      funext fun k => by rw [hE k]]
    exact continuous_const.mul (Real.continuous_exp.comp ((continuous_const.add (continuous_id.mul continuous_const)).add
      ((continuous_id.pow 2).mul continuous_const)))
  obtain ⟨k, hk, e⟩ := intermediate_value_Ioo L0.le c.continuousOn ⟨lo, hi⟩
  exact ⟨k, hk.1, hk.2, e⟩

end CFT.SmoothJunction
