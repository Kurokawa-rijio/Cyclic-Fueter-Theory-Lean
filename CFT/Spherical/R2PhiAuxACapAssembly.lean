import CFT.Spherical.R2PhiAuxAT3Decay

/-
  PHI-0.94-d2b1b1b5b1a2a1a3b・a1a3c: 新葉として残した2件を初等的に閉じる。
  a1a3a（3帯12個のプロファイル bound の区間認定）は OPEN・重いのまま。

  a1a3b（帽子 tan bound）: 0 ≤ u ≤ 177/200 で
  T3(u,0) = sin(u/√2)/(√2 cos(u/√2)) ≤ 103/200。
  Taylor 鎖（微分の単調性、x ≥ 0）:
    sin x ≥ x − x³/6、cos x ≤ 1 − x²/2 + x⁴/24、
    sin x ≤ x − x³/6 + x⁵/120、
    cos x ≥ 1 − x²/2 + x⁴/24 − x⁶/720。
  t = (u/√2)² = u²/2 ≤ 31329/80000 < 2/5 と置くと
  sin ≤ (u/2)·√2·N(t)、cos ≥ D(t)（N = 1 − t/6 + t²/120、
  D = 1 − t/2 + t²/24 − t³/720）で、206D − 177N は
  s = 2/5 − t の多項式として全係数非負
  （8089/11250 + 50963s/750 + 1353s²/200 + 103s³/360）ゆえ
  177N ≤ 206D、よって T3 ≤ (177/400)(206/177) = 103/200。

  a1a3c（減衰→積分の組立て）: T' ≤ −(5/4)T（[0,v]）、
  T(0) ≤ 103/200、v ≤ 177/200 なら ∫₀^v T ≤ 6901/25000。
  積分因子 T·e^{5t/4} の単調性と
  e^{−5v/4} ≥ 33/100（e^{177/160} = e·e^{17/160} < 100/33、
  Real.exp_bound' の有理数 bound と exp_one_lt_d9）による。
  あわせて e^{7/25} < 4/3（exp_bound'）から 7/25 ≤ log(4/3)。
  検証 検証記録 全 PASS
  （有理数厳密＋mpmath 50桁照合）。
-/

namespace CFT.R2PhiAuxACapAssembly

open Real intervalIntegral

/-- 補助: f(0) = 0 かつ f' ≥ 0（非負の引数）なら f(x) ≥ 0（x ≥ 0）。 -/
theorem nonneg_of_hasDerivAt_nonneg {f df : ℝ → ℝ}
    (hderiv : ∀ y, HasDerivAt f (df y) y) (h0 : f 0 = 0)
    (hdf : ∀ y, 0 ≤ y → 0 ≤ df y) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hderiv y).deriv]
        exact hdf y (by
          have := interior_subset hy
          exact this.1))
  have h := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rw [h0] at h
  exact h

/-- Taylor 鎖1: x ≥ 0 で x − x³/6 ≤ sin x。 -/
theorem sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y => Real.sin y - (y - y ^ 3 / 6))
    (df := fun y => Real.cos y - (1 - y ^ 2 / 2))
    (fun y => by
      convert (Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
      ring)
    (by simp)
    (fun y _ => by
      have h := Real.one_sub_sq_div_two_le_cos (x := y)
      linarith)
    hx
  simp only [] at h
  linarith

/-- Taylor 鎖2: x ≥ 0 で cos x ≤ 1 − x²/2 + x⁴/24。 -/
theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
    (df := fun y => Real.sin y - (y - y ^ 3 / 6))
    (fun y => by
      convert (((hasDerivAt_const y 1).sub
        ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub
        (Real.hasDerivAt_cos y) using 1
      ring)
    (by simp)
    (fun y hy => by
      have h := sub_cube_le_sin hy
      linarith)
    hx
  simp only [] at h
  linarith

/-- Taylor 鎖3: x ≥ 0 で sin x ≤ x − x³/6 + x⁵/120。 -/
theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
    (df := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
    (fun y => by
      convert (((hasDerivAt_id y).sub
        ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub
        (Real.hasDerivAt_sin y) using 1
      ring)
    (by simp)
    (fun y hy => by
      have h := cos_le_taylor4 hy
      linarith)
    hx
  simp only [] at h
  linarith

/-- Taylor 鎖4: x ≥ 0 で 1 − x²/2 + x⁴/24 − x⁶/720 ≤ cos x。 -/
theorem taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (df := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
    (fun y => by
      convert (Real.hasDerivAt_cos y).sub
        ((((hasDerivAt_const y 1).sub
          ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub
          ((hasDerivAt_pow 6 y).div_const 720)) using 1
      ring)
    (by simp)
    (fun y hy => by
      have h := sin_le_taylor5 hy
      linarith)
    hx
  simp only [] at h
  linarith

/-- a1a3b: 帽子の T3 bound。0 ≤ u ≤ 177/200 で
    sin(u/√2)/(√2 cos(u/√2)) ≤ 103/200。 -/
theorem t3_cap_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 177 / 200) :
    Real.sin (u / Real.sqrt 2) / (Real.sqrt 2 * Real.cos (u / Real.sqrt 2))
      ≤ 103 / 200 := by
  set a : ℝ := Real.sqrt 2 with ha_def
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha2 : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set θ : ℝ := u / a with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg hu0 ha.le
  have hθ : θ = (u / 2) * a := by
    rw [hθ_def, div_eq_iff ha.ne']
    nlinarith [ha2]
  set t : ℝ := θ ^ 2 with ht_def
  have ht_eq : t = u ^ 2 / 2 := by
    rw [ht_def, hθ]
    nlinarith [ha2]
  have ht0 : 0 ≤ t := sq_nonneg θ
  have ht : t ≤ 2 / 5 := by
    rw [ht_eq]
    nlinarith [hu0, hu]
  -- N, D とその性質
  set N : ℝ := 1 - t / 6 + t ^ 2 / 120 with hN_def
  set D : ℝ := 1 - t / 2 + t ^ 2 / 24 - t ^ 3 / 720 with hD_def
  have hN0 : 0 ≤ N := by
    rw [hN_def]
    nlinarith [ht0, ht, sq_nonneg t]
  have hD0 : 0 < D := by
    have h : D - 4537 / 5625
        = (2 / 5 - t) ^ 3 / 720 + (2 / 5 - t) ^ 2 / 25
          + 701 * (2 / 5 - t) / 1500 := by
      rw [hD_def]; ring
    have hs : 0 ≤ 2 / 5 - t := by linarith
    have h2 : (0:ℝ) ≤ (2 / 5 - t) ^ 2 := sq_nonneg _
    have h3 : (0:ℝ) ≤ (2 / 5 - t) ^ 3 := pow_nonneg hs 3
    clear_value N D t θ a
    linarith [h, hs, h2, h3]
  have hND : 177 * N ≤ 206 * D := by
    have h : 206 * D - 177 * N
        = 8089 / 11250 + 50963 * (2 / 5 - t) / 750
          + 1353 * (2 / 5 - t) ^ 2 / 200 + 103 * (2 / 5 - t) ^ 3 / 360 := by
      rw [hN_def, hD_def]; ring
    have hs : 0 ≤ 2 / 5 - t := by linarith
    have h2 : (0:ℝ) ≤ (2 / 5 - t) ^ 2 := sq_nonneg _
    have h3 : (0:ℝ) ≤ (2 / 5 - t) ^ 3 := pow_nonneg hs 3
    clear_value N D t θ a
    linarith [h, hs, h2, h3]
  -- sin, cos の Taylor bound を θ·N, D の形に
  have hsin : Real.sin θ ≤ θ * N := by
    have h := sin_le_taylor5 hθ0
    have hId : θ - θ ^ 3 / 6 + θ ^ 5 / 120 = θ * N := by
      rw [hN_def, ht_def]; ring
    rw [hId] at h
    exact h
  have hcos : D ≤ Real.cos θ := by
    have h := taylor6_le_cos hθ0
    have hId : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 = D := by
      rw [hD_def, ht_def]; ring
    rw [hId] at h
    exact h
  -- 組立て
  have hcos_pos : 0 < Real.cos θ := lt_of_lt_of_le hD0 hcos
  rw [div_le_iff₀ (mul_pos ha hcos_pos)]
  calc Real.sin θ ≤ θ * N := hsin
    _ = a * ((u / 2) * N) := by rw [hθ]; ring
    _ ≤ a * ((177 / 400) * N) := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        apply mul_le_mul_of_nonneg_right _ hN0
        linarith
    _ ≤ a * (103 / 200 * D) := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        have h' := mul_le_mul_of_nonneg_left hND
          (show (0:ℝ) ≤ 1 / 400 by norm_num)
        convert h' using 1 <;> ring
    _ ≤ 103 / 200 * (a * Real.cos θ) := by
        have h := mul_le_mul_of_nonneg_left hcos
          (show (0:ℝ) ≤ 103 / 200 * a by positivity)
        ring_nf at h ⊢
        linarith [h]

/-- e^{7/25} < 4/3（Real.exp_bound'、n = 4、有理数厳密）。 -/
theorem exp_seven_div_twentyfive_lt : Real.exp (7 / 25) < 4 / 3 := by
  have h := Real.exp_bound' (x := 7 / 25) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [h]

/-- 7/25 ≤ log(4/3)。 -/
theorem seven_div_twentyfive_le_log : 7 / 25 ≤ Real.log (4 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact exp_seven_div_twentyfive_lt.le

/-- v ≤ 177/200 で 33/100 ≤ e^{−5v/4}。
    e^{177/160} = e·e^{17/160} < 100/33 による。 -/
theorem exp_neg_five_fourths_ge {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 177 / 200) :
    33 / 100 ≤ Real.exp (-(5 * v / 4)) := by
  have h1 : Real.exp (17 / 160) ≤ 13993470017 / 12582912000 := by
    have h := Real.exp_bound' (x := 17 / 160) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [h]
  have h2 : Real.exp (177 / 160) < 100 / 33 := by
    have hsplit : (177 : ℝ) / 160 = 1 + 17 / 160 := by norm_num
    rw [hsplit, Real.exp_add]
    have he : Real.exp 1 < 27182818286 / 10000000000 := by
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    have hpos : (0:ℝ) < Real.exp (17 / 160) := Real.exp_pos _
    calc Real.exp 1 * Real.exp (17 / 160)
        < (27182818286 / 10000000000) * Real.exp (17 / 160) :=
          mul_lt_mul_of_pos_right he hpos
      _ ≤ (27182818286 / 10000000000) * (13993470017 / 12582912000) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ < 100 / 33 := by norm_num
  have h3 : Real.exp (5 * v / 4) ≤ 100 / 33 := by
    have hle : 5 * v / 4 ≤ 177 / 160 := by linarith
    exact le_trans (Real.exp_le_exp.mpr hle) h2.le
  have h4 : Real.exp (-(5 * v / 4)) = (Real.exp (5 * v / 4))⁻¹ := by
    rw [Real.exp_neg]
  rw [h4, show (33:ℝ) / 100 = (100 / 33)⁻¹ by norm_num]
  have hpos : (0:ℝ) < Real.exp (5 * v / 4) := Real.exp_pos _
  exact inv_anti₀ hpos h3

/-- a1a3c: 減衰 T' ≤ −(5/4)T と T(0) ≤ 103/200 から
    ∫₀^v T ≤ 6901/25000（v ≤ 177/200）。 -/
theorem integral_le_of_decay {T T' : ℝ → ℝ} {v : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ 177 / 200)
    (hderiv : ∀ t, HasDerivAt T (T' t) t)
    (hdecay : ∀ t ∈ Set.Icc 0 v, T' t ≤ -(5 / 4) * T t)
    (hT0 : T 0 ≤ 103 / 200) :
    ∫ t in (0:ℝ)..v, T t ≤ 6901 / 25000 := by
  -- 積分因子 G t = T t · e^{5t/4} は [0, v] で単調非増加
  set G : ℝ → ℝ := fun t => T t * Real.exp (5 * t / 4) with hG_def
  have hGderiv : ∀ t, HasDerivAt G
      ((T' t + 5 / 4 * T t) * Real.exp (5 * t / 4)) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (5 * s / 4))
        (5 / 4 * Real.exp (5 * t / 4)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 5 * s / 4) (5 / 4) t := by
        convert ((hasDerivAt_id t).const_mul (5:ℝ)).div_const (4:ℝ) using 1
        norm_num
      convert (Real.hasDerivAt_exp (5 * t / 4)).comp t h1 using 1
      ring
    convert (hderiv t).mul hexp using 1
    ring
  have hGanti : AntitoneOn G (Set.Icc 0 v) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 v)
      (fun t _ => (hGderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hGderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hGderiv t).deriv]
        have htIcc : t ∈ Set.Icc 0 v := interior_subset ht
        have h := hdecay t htIcc
        have hpos : (0:ℝ) < Real.exp (5 * t / 4) := Real.exp_pos _
        nlinarith [h, hpos])
  have hTbound : ∀ t ∈ Set.Icc 0 v,
      T t ≤ 103 / 200 * Real.exp (-(5 * t / 4)) := by
    intro t ht
    have h := hGanti (Set.left_mem_Icc.mpr hv0) ht ht.1
    simp only [hG_def] at h
    have hG0 : T 0 * Real.exp (5 * (0:ℝ) / 4) ≤ 103 / 200 := by
      simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      exact hT0
    have hGt : T t * Real.exp (5 * t / 4) ≤ 103 / 200 := le_trans h hG0
    have hpos : (0:ℝ) < Real.exp (5 * t / 4) := Real.exp_pos _
    have hexp : Real.exp (-(5 * t / 4)) * Real.exp (5 * t / 4) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [hGt, hpos, hexp, Real.exp_pos (-(5 * t / 4))]
  -- 積分の単調性と右辺の明示計算
  have hcontT : Continuous T :=
    continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have hcontE : Continuous (fun t => 103 / 200 * Real.exp (-(5 * t / 4))) := by
    fun_prop
  have hmono : ∫ t in (0:ℝ)..v, T t
      ≤ ∫ t in (0:ℝ)..v, 103 / 200 * Real.exp (-(5 * t / 4)) :=
    integral_mono_on hv0 (hcontT.intervalIntegrable 0 v)
      (hcontE.intervalIntegrable 0 v) hTbound
  have hInt : ∫ t in (0:ℝ)..v, 103 / 200 * Real.exp (-(5 * t / 4))
      = 103 / 250 * (1 - Real.exp (-(5 * v / 4))) := by
    rw [intervalIntegral.integral_const_mul]
    have hF : ∫ t in (0:ℝ)..v, Real.exp (-(5 * t / 4))
        = -(4 / 5) * Real.exp (-(5 * v / 4))
        - (-(4 / 5) * Real.exp (-(5 * (0:ℝ) / 4))) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t _
        have hexp : HasDerivAt (fun s => Real.exp (-(5 * s / 4)))
            (-(5 / 4) * Real.exp (-(5 * t / 4))) t := by
          have h1 : HasDerivAt (fun s : ℝ => -(5 * s / 4)) (-(5 / 4)) t := by
            convert (((hasDerivAt_id t).const_mul (5:ℝ)).div_const
              (4:ℝ)).neg using 1
            norm_num
          convert (Real.hasDerivAt_exp (-(5 * t / 4))).comp t h1 using 1
          ring
        convert hexp.const_mul (-(4 / 5) : ℝ) using 1
        ring
      · apply Continuous.intervalIntegrable
        fun_prop
    rw [hF]
    simp [Real.exp_zero]
    ring
  have hexp_ge : 33 / 100 ≤ Real.exp (-(5 * v / 4)) :=
    exp_neg_five_fourths_ge hv0 hv
  rw [hInt] at hmono
  linarith [hmono, hexp_ge]

end CFT.R2PhiAuxACapAssembly
