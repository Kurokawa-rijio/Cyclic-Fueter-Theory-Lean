import CFT.Quantum.DiracMode

/-!
# 質量のない Dirac 場の、帽子の時空の上のエネルギー密度と跡（V.7 の部品）

S³ の上の振動数 k = n + 1/2、重み 2(k² − 1/4)、1 モードのエネルギー −ω。断熱展開で引く項のうち、−1/4 は S³ の曲率から来て
2 次に数えるので、4 次までに残るのは x²(E₀ + E₂ + E₄) − ¼(E₀ + E₂)。スカラー場と同じ順の極限で
2π²a⁴ρ = 17/480 + (10a²a′² + 12a²a′a‴ − 6a²a″² − 24aa′²a″ + 11a′⁴)/(480a⁴)、跡は T = (6□R − (11/2)E)/(2880π²)。
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.DiracStressCap

open CFT.ScalarStressCap CFT.CasimirAbel

/-! ### 1. 零点エネルギー 17/480 -/

theorem cubic_choose (n : ℕ) : (n : ℝ) * (n + 1) * (2 * n + 1)
    = 12 * ((n + 3).choose 3 : ℝ) - 18 * ((n + 2).choose 2 : ℝ) + 6 * ((n + 1).choose 1 : ℝ) := by
  have h2 : (((n + 2).choose 2 : ℕ) : ℝ) = (n + 2) * (n + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have h3 : (((n + 3).choose 3 : ℕ) : ℝ) = (n + 3) * (n + 2) * (n + 1) / 6 := by
    have h := Nat.succ_mul_choose_eq (n + 2) 2
    have h' : ((n : ℝ) + 2 + 1) * ((n + 2).choose 2 : ℝ) = ((n + 3).choose 3 : ℝ) * (2 + 1) := by exact_mod_cast h
    rw [h2] at h'
    linarith
  rw [h2, h3, Nat.choose_one_right]
  push_cast
  ring

/-- 定理（中）：Σ 2(k² − 1/4)k e^(−yk) = (3/4)cosh(y/2)/sinh⁴(y/2)（k = n + 1/2） -/
theorem tsum_half {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, 2 * (((n : ℝ) + 1 / 2) ^ 2 - 1 / 4) * ((n : ℝ) + 1 / 2) * exp (-(y * ((n : ℝ) + 1 / 2)))
      = 3 / 4 * cosh (y / 2) / sinh (y / 2) ^ 4 := by
  have hq : 0 < exp (-(y / 2)) := exp_pos _
  have hq1 : exp (-(y / 2)) < 1 := by rw [exp_lt_one_iff]; linarith
  have he : exp (y / 2) = (exp (-(y / 2)))⁻¹ := by rw [exp_neg, inv_inv]
  have hr2 : exp (-y) = exp (-(y / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hr : ‖exp (-y)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith
  have hc : ∀ k : ℕ, HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * exp (-y) ^ n) ((1 - exp (-y))⁻¹ ^ (k + 1)) := fun k => by
    have := hasSum_choose_mul_geometric_of_norm_lt_one' k hr
    rwa [Ring.inverse_eq_inv] at this
  have h := ((((hc 3).mul_left 12).sub ((hc 2).mul_left 18)).add ((hc 1).mul_left 6)).mul_left (exp (-(y / 2)))
  have e : (fun n : ℕ => 2 * (((n : ℝ) + 1 / 2) ^ 2 - 1 / 4) * ((n : ℝ) + 1 / 2) * exp (-(y * ((n : ℝ) + 1 / 2))))
      = fun n : ℕ => exp (-(y / 2)) * (12 * (((n + 3).choose 3 : ℝ) * exp (-y) ^ n) - 18 * (((n + 2).choose 2 : ℝ) * exp (-y) ^ n)
        + 6 * (((n + 1).choose 1 : ℝ) * exp (-y) ^ n)) := by
    funext n
    have e1 : exp (-(y * ((n : ℝ) + 1 / 2))) = exp (-(y / 2)) * exp (-y) ^ n := by
      rw [← exp_nat_mul, ← exp_add]; congr 1; ring
    rw [e1]
    linear_combination (exp (-(y / 2)) * exp (-y) ^ n) * cubic_choose n
  rw [e, h.tsum_eq, cosh_eq, sinh_eq, he, hr2]
  generalize exp (-(y / 2)) = q at hq hq1
  have h1 : 1 - q ^ 2 ≠ 0 := by nlinarith
  have h3 : (q⁻¹ - q) / 2 = (1 - q ^ 2) / (2 * q) := by field_simp; ring
  rw [h3]
  field_simp
  ring

theorem integral_one {y : ℝ} (hy : 0 < y) : ∫ x in Ioi (0 : ℝ), x * exp (-(y * x)) = 1 / y ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := y) (by norm_num) hy
  rw [Real.Gamma_two] at h
  have e : ∀ x : ℝ, x ^ ((2 : ℝ) - 1) = x := fun x => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [e] at h
  rw [h, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

theorem cosh_v {y : ℝ} (hy : y ≠ 0) : cosh y - 1 = y ^ 2 / 2 * (1 + y ^ 2 / 12 + v y * y ^ 4) := by
  unfold v; field_simp; ring

/-- 定理（中）：和と平坦な値の差の厳密な形 -/
theorem half_exact {y : ℝ} (hy : 0 < y) :
    -(3 / 4 * cosh (y / 2) / sinh (y / 2) ^ 4) + 12 / y ^ 4 - 1 / (2 * y ^ 2)
      = (-1 / 16 + 48 * v y + y ^ 2 * (2 * v y - 3 / 16 * v (y / 2) - 1 / 144) + y ^ 4 * (24 * v y ^ 2 - v y / 6)
          - v y ^ 2 * y ^ 6) / (2 * (1 + y ^ 2 / 12 + v y * y ^ 4) ^ 2) := by
  have hh : (y / 2) ≠ 0 := by positivity
  have hs : sinh (y / 2) ^ 2 = y ^ 2 / 4 * (1 + y ^ 2 / 12 + v y * y ^ 4) := by
    have h1 := cosh_v hy.ne'
    have h2 := Real.cosh_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring, Real.cosh_sq'] at h2
    linear_combination (1 / 2) * h1 - (1 / 2) * h2
  have hc : cosh (y / 2) = 1 + y ^ 2 / 8 + y ^ 4 / 384 + v (y / 2) * y ^ 6 / 128 := by
    linear_combination cosh_v hh
  have hs0 : 0 < sinh (y / 2) ^ 2 := by
    have : 0 < sinh (y / 2) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  have hA : 1 + y ^ 2 / 12 + v y * y ^ 4 ≠ 0 := by
    intro h; rw [hs, h, mul_zero] at hs0; exact lt_irrefl _ hs0
  rw [show sinh (y / 2) ^ 4 = (sinh (y / 2) ^ 2) ^ 2 by ring, hs, hc]
  generalize v (y / 2) = w'
  have k : ∀ A C : ℝ, A ≠ 0 → -(3 / 4 * C / (y ^ 2 / 4 * A) ^ 2) + 12 / y ^ 4 - 1 / (2 * y ^ 2)
      = (-24 * C + 24 * A ^ 2 - y ^ 2 * A ^ 2) / (2 * y ^ 4 * A ^ 2) := fun A C hA => by
    field_simp
    ring
  rw [k _ _ hA, div_eq_div_iff (mul_ne_zero (by positivity) (pow_ne_zero 2 hA)) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hA))]
  ring

/-- 零点の和（定義）：k = n + 1/2、重み 2(k² − 1/4)、エネルギー −k -/
noncomputable def zsum (ε : ℝ) : ℝ :=
  ∑' n : ℕ, -(2 * (((n : ℝ) + 1 / 2) ^ 2 - 1 / 4) * ((n : ℝ) + 1 / 2) * exp (-(ε * ((n : ℝ) + 1 / 2))))

/-- 定理（中・主）：S³ の上の質量のない Dirac 場の零点エネルギーは 17/480 -/
theorem casimir_dirac : Tendsto (fun ε : ℝ => zsum ε
    - (-2 * (∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(ε * x))) + 1 / 2 * ∫ x in Ioi (0 : ℝ), x * exp (-(ε * x))))
    (𝓝[>] 0) (𝓝 (17 / 480)) := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv := v_lim
  have hv2 : Tendsto (fun y : ℝ => v (y / 2)) (𝓝[>] 0) (𝓝 (1 / 360)) := by
    refine v_lim.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have := hy.div_const 2
      rwa [zero_div] at this
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show (0 : ℝ) < y / 2
      have hy0 : (0 : ℝ) < y := hy
      linarith
  have h1 := (((tendsto_const_nhds (x := (-1 / 16 : ℝ))).add (hv.const_mul 48)).add
    ((hy.pow 2).mul (((hv.const_mul 2).sub (hv2.const_mul (3 / 16))).sub (tendsto_const_nhds (x := (1 / 144 : ℝ)))))).add
    ((hy.pow 4).mul (((hv.pow 2).const_mul 24).sub (hv.div_const 6))) |>.sub ((hv.pow 2).mul (hy.pow 6))
  have h2 := ((((tendsto_const_nhds (x := (1 : ℝ))).add ((hy.pow 2).div_const 12)).add (hv.mul (hy.pow 4))).pow 2).const_mul 2
  have h := h1.div h2 (by norm_num)
  have e : (-1 / 16 + 48 * (1 / 360) + 0 ^ 2 * (2 * (1 / 360) - 3 / 16 * (1 / 360) - 1 / 144)
      + 0 ^ 4 * (24 * (1 / 360) ^ 2 - 1 / 360 / 6) - (1 / 360) ^ 2 * 0 ^ 6)
      / (2 * (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) ^ 2) = (17 / 480 : ℝ) := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 < y := hy
  unfold zsum
  rw [tsum_neg, tsum_half hy0, integral_cube hy0, integral_one hy0]
  refine (half_exact hy0).symm.trans ?_
  field_simp
  ring

/-! ### 2. 積分 ∫ x^p (x² + μ²)^(−q/2) e^(−εx) dx の m → 0 -/

theorem nnp {μ : ℝ} (h : 0 < μ) (p q : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x ^ p * U μ x ^ q :=
  mul_nonneg (pow_nonneg hx p) (pow_nonneg (U_pos h x).le q)

theorem scaleG {μ ε : ℝ} (h : 0 < μ) (p r : ℕ) :
    μ ^ r * ∫ x in Ioi (0 : ℝ), x ^ p * U μ x ^ (r + p + 1) * exp (-(ε * x))
      = ∫ y in Ioi (0 : ℝ), y ^ p * U 1 y ^ (r + p + 1) * exp (-(ε * (μ * y))) := by
  have k := integral_comp_mul_left_Ioi (fun x => x ^ p * U μ x ^ (r + p + 1) * exp (-(ε * x))) 0 h
  rw [mul_zero, smul_eq_mul] at k
  have e : ∀ y : ℝ, U μ (μ * y) = μ⁻¹ * U 1 y := fun y => by
    unfold U
    rw [show (μ * y) ^ 2 + μ ^ 2 = μ ^ 2 * (y ^ 2 + 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq h.le, mul_inv]
  have k2 : ∫ x in Ioi (0 : ℝ), x ^ p * U μ x ^ (r + p + 1) * exp (-(ε * x))
      = μ * ∫ y in Ioi (0 : ℝ), (μ * y) ^ p * U μ (μ * y) ^ (r + p + 1) * exp (-(ε * (μ * y))) := by
    rw [k, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  rw [k2, ← mul_assoc, ← integral_mul_left]
  congr 1
  funext y
  rw [e, mul_pow, mul_pow]
  have hm : μ ^ r * μ * μ ^ p * (μ⁻¹) ^ (r + p + 1) = 1 := by
    rw [inv_pow, show μ ^ r * μ * μ ^ p = μ ^ (r + p + 1) by ring]
    exact mul_inv_cancel₀ (pow_ne_zero _ h.ne')
  linear_combination (y ^ p * U 1 y ^ (r + p + 1) * exp (-(ε * (μ * y)))) * hm

theorem limG {ε c : ℝ} (hε : 0 < ε) (p r : ℕ) (hI : IntegrableOn (fun x => x ^ p * U 1 x ^ (r + p + 1)) (Ioi 0))
    (hc : ∫ x in Ioi (0 : ℝ), x ^ p * U 1 x ^ (r + p + 1) = c) :
    Tendsto (fun μ => μ ^ r * ∫ x in Ioi (0 : ℝ), x ^ p * U μ x ^ (r + p + 1) * exp (-(ε * x))) (𝓝[>] 0) (𝓝 c) := by
  have h : Tendsto (fun μ : ℝ => ∫ y in Ioi (0 : ℝ), y ^ p * U 1 y ^ (r + p + 1) * exp (-(ε * (μ * y))))
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), y ^ p * U 1 y ^ (r + p + 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => y ^ p * U 1 y ^ (r + p + 1)) ?_ ?_ hI ?_
    · refine Eventually.of_forall fun μ => Continuous.aestronglyMeasurable ?_
      exact ((continuous_pow p).mul ((U_cont one_pos).pow _)).mul (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
      have hn := nnp one_pos p (r + p + 1) (le_of_lt hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (exp_pos _).le)]
      refine mul_le_of_le_one_right hn (exp_le_one_iff.mpr ?_)
      have : 0 ≤ ε * (μ * y) := mul_nonneg hε.le (mul_nonneg (le_of_lt hμ) (le_of_lt hy))
      linarith
    · refine Eventually.of_forall fun y => ?_
      have k : Tendsto (fun μ : ℝ => y ^ p * U 1 y ^ (r + p + 1) * exp (-(ε * (μ * y)))) (𝓝 0)
          (𝓝 (y ^ p * U 1 y ^ (r + p + 1) * exp (-(ε * (0 * y))))) :=
        (by fun_prop : Continuous fun μ : ℝ => y ^ p * U 1 y ^ (r + p + 1) * exp (-(ε * (μ * y)))).tendsto 0
      rw [zero_mul, mul_zero, neg_zero, exp_zero, mul_one] at k
      exact k.mono_left nhdsWithin_le_nhds
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact (scaleG hμ p r).symm

theorem K3 : IntegrableOn (fun x => x ^ 0 * U 1 x ^ 3) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 0 * U 1 x ^ 3 = 1 := by
  have k := int_of (μ := 1) one_pos (P := fun s => s) (P' := fun _ => 1) (f := fun x => x ^ 0 * U 1 x ^ 3)
    (fun s => hasDerivAt_id' s) (fun x => by ring) (fun x => by
      beta_reduce; rw [pow_zero, one_mul]; exact pow_nonneg (U_pos one_pos x).le 3)
  exact ⟨k.1, k.2.trans (by norm_num)⟩
theorem K5 : IntegrableOn (fun x => x ^ 0 * U 1 x ^ 5) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 0 * U 1 x ^ 5 = 2 / 3 := by
  have k := int_of (μ := 1) one_pos (P := fun s => s - s ^ 3 / 3) (P' := fun s => 1 - s ^ 2) (f := fun x => x ^ 0 * U 1 x ^ 5)
    (fun s => ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv (by norm_num))
    (fun x => by linear_combination (-(U 1 x ^ 3)) * U_sq one_pos x) (fun x => by
      beta_reduce; rw [pow_zero, one_mul]; exact pow_nonneg (U_pos one_pos x).le 5)
  exact ⟨k.1, k.2.trans (by norm_num)⟩

theorem intG {ε μ : ℝ} (hε : 0 < ε) (h : 0 < μ) (p q : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ p * U μ x ^ q * exp (-(ε * x))) (Ioi 0) := by
  refine Integrable.mono' ((int_pow_exp hε p).const_mul (μ⁻¹ ^ q))
    (((continuous_pow p).mul ((U_cont h).pow q)).mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  have hu : U μ x ≤ μ⁻¹ := by
    refine inv_anti₀ h ?_
    calc μ = √(μ ^ 2) := (Real.sqrt_sq h.le).symm
      _ ≤ √(x ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hp := pow_le_pow_left₀ (U_pos h x).le hu q
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nnp h p q hx0) (exp_pos _).le)]
  have := mul_le_mul_of_nonneg_left hp (show 0 ≤ x ^ p * exp (-(ε * x)) by positivity)
  linarith

/-- 補題（中）：m²∫ x²(x² + m²a²)^(−3/2) e^(−εx) dx → 0（積分は対数でしか増えない） -/
theorem log_lim {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun m => m ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 3 * exp (-(ε * x))) (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun m : ℝ => m * (a⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ 0 * exp (-(ε * x)))) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_mul_right (a⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ 0 * exp (-(ε * x)))).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [self_mem_nhdsWithin] with m hm
    have hμ : 0 < m * a := mul_pos hm ha
    exact mul_nonneg (sq_nonneg m) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (nnp hμ 2 3 (le_of_lt hx)) (exp_pos _).le)
  · filter_upwards [self_mem_nhdsWithin] with m hm
    have hm0 : 0 < m := hm
    have hμ : 0 < m * a := mul_pos hm ha
    have hle : ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 3 * exp (-(ε * x))
        ≤ ∫ x in Ioi (0 : ℝ), (m * a)⁻¹ * (x ^ 0 * exp (-(ε * x))) := by
      refine setIntegral_mono_on (intG hε hμ 2 3) ((int_pow_exp hε 0).const_mul _) measurableSet_Ioi fun x hx => ?_
      have hu : U (m * a) x ≤ (m * a)⁻¹ := by
        refine inv_anti₀ hμ ?_
        calc m * a = √((m * a) ^ 2) := (Real.sqrt_sq hμ.le).symm
          _ ≤ √(x ^ 2 + (m * a) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
      have h0 := U_pos hμ x
      have h1 : x ^ 2 * U (m * a) x ^ 2 ≤ 1 := by
        have := U_sq hμ x
        nlinarith [mul_nonneg (sq_nonneg (U (m * a) x)) (sq_nonneg (m * a))]
      have h2 : x ^ 2 * U (m * a) x ^ 3 ≤ (m * a)⁻¹ := by
        calc x ^ 2 * U (m * a) x ^ 3 = x ^ 2 * U (m * a) x ^ 2 * U (m * a) x := by ring
          _ ≤ 1 * U (m * a) x := mul_le_mul_of_nonneg_right h1 h0.le
          _ ≤ (m * a)⁻¹ := by rw [one_mul]; exact hu
      rw [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    rw [integral_mul_left] at hle
    calc _ ≤ m ^ 2 * ((m * a)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ 0 * exp (-(ε * x))) := mul_le_mul_of_nonneg_left hle (sq_nonneg m)
      _ = _ := by
        rw [mul_inv]
        field_simp
        ring

theorem int_om {ε μ : ℝ} (hε : 0 < ε) (h : 0 ≤ μ) : IntegrableOn (fun x : ℝ => √(x ^ 2 + μ ^ 2) * exp (-(ε * x))) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ 1 * exp (-(ε * x))) (Ioi 0) := int_pow_exp hε 1
  have h0 : IntegrableOn (fun x : ℝ => μ * (x ^ 0 * exp (-(ε * x)))) (Ioi 0) := (int_pow_exp hε 0).const_mul μ
  have hs : IntegrableOn (fun x : ℝ => x ^ 1 * exp (-(ε * x)) + μ * (x ^ 0 * exp (-(ε * x)))) (Ioi 0) := h1.add h0
  refine Integrable.mono' hs (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right (root_le h hx0) (exp_pos (-(ε * x))).le
  rw [pow_one, pow_zero]
  linarith

theorem om_lim {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun μ => ∫ x in Ioi (0 : ℝ), √(x ^ 2 + μ ^ 2) * exp (-(ε * x))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), x * exp (-(ε * x)))) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ 1 * exp (-(ε * x))) (Ioi 0) := int_pow_exp hε 1
  have h0 : IntegrableOn (fun x : ℝ => x ^ 0 * exp (-(ε * x))) (Ioi 0) := int_pow_exp hε 0
  have hs : IntegrableOn (fun x : ℝ => x ^ 1 * exp (-(ε * x)) + x ^ 0 * exp (-(ε * x))) (Ioi 0) := h1.add h0
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => x ^ 1 * exp (-(ε * x)) + x ^ 0 * exp (-(ε * x))) ?_ ?_ hs ?_
  · exact Eventually.of_forall fun μ => Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with μ hμ
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : √(x ^ 2 + μ ^ 2) ≤ x + 1 := (root_le hμ.1.le hx0).trans (by linarith [hμ.2])
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-(ε * x))).le
    rw [pow_one, pow_zero]
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have k : Tendsto (fun μ : ℝ => √(x ^ 2 + μ ^ 2) * exp (-(ε * x))) (𝓝 0) (𝓝 (√(x ^ 2 + 0 ^ 2) * exp (-(ε * x)))) :=
      (by fun_prop : Continuous fun μ : ℝ => √(x ^ 2 + μ ^ 2) * exp (-(ε * x))).tendsto 0
    rw [show x ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq (le_of_lt hx)] at k
    exact k.mono_left nhdsWithin_le_nhds

/-! ### 3. エネルギー密度 -/

/-- 引く項（定義）：2[x²(E₀ + E₂ + E₄) − ¼(E₀ + E₂)]、E₀ = −ω -/
noncomputable def sub (a a1 a2 a3 m x : ℝ) : ℝ :=
  2 * (x ^ 2 * (-√(x ^ 2 + (m * a) ^ 2) + DiracMode.E2 a a1 m (U (m * a) x) + DiracMode.E4 a a1 a2 a3 m (U (m * a) x))
    - 1 / 4 * (-√(x ^ 2 + (m * a) ^ 2) + DiracMode.E2 a a1 m (U (m * a) x)))

/-- ε だけ時間方向に離したエネルギー（2π²a⁴ρ、定義） -/
noncomputable def reg (a a1 a2 a3 ε m : ℝ) : ℝ :=
  zsum ε - ∫ x in Ioi (0 : ℝ), sub a a1 a2 a3 m x * exp (-(ε * x))

/-- アノマリーの項（定義） -/
noncomputable def anom (a a1 a2 a3 : ℝ) : ℝ :=
  (10 * a ^ 2 * a1 ^ 2 + 12 * a ^ 2 * a1 * a3 - 6 * a ^ 2 * a2 ^ 2 - 24 * a * a1 ^ 2 * a2 + 11 * a1 ^ 4) / (480 * a ^ 4)

/-- 補題（中）：引く項の積分を分ける -/
theorem sub_int {a a1 a2 a3 ε m : ℝ} (ha : 0 < a) (hε : 0 < ε) (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), sub a a1 a2 a3 m x * exp (-(ε * x))
      = -2 * (∫ x in Ioi (0 : ℝ), x ^ 2 * √(x ^ 2 + (m * a) ^ 2) * exp (-(ε * x)))
        + 1 / 2 * (∫ x in Ioi (0 : ℝ), √(x ^ 2 + (m * a) ^ 2) * exp (-(ε * x)))
        + a1 ^ 2 / 4 * (m ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 3 * exp (-(ε * x)))
        + -(a1 ^ 2 * m ^ 2) / 4 * ((m * a) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 5 * exp (-(ε * x)))
        + (-(a1 * a3) / 8 + a2 ^ 2 / 16) / a ^ 2 * ((m * a) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 5 * exp (-(ε * x)))
        + ((a ^ 2 * a1 * a3 / 8 - a ^ 2 * a2 ^ 2 / 16 + 7 * a * a1 ^ 2 * a2 / 8 + 21 * a1 ^ 4 / 64) / a ^ 4
          * ((m * a) ^ 4 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 7 * exp (-(ε * x)))
        + (-(7 * a ^ 3 * a1 ^ 2 * a2) / 8 - 63 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6
          * ((m * a) ^ 6 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 9 * exp (-(ε * x)))
        + 105 * a1 ^ 4 / (64 * a ^ 4)
          * ((m * a) ^ 8 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 11 * exp (-(ε * x)))
        + -(a1 ^ 2) / (16 * a ^ 2) * ((m * a) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 0 * U (m * a) x ^ 3 * exp (-(ε * x)))
        + a1 ^ 2 / (16 * a ^ 2) * ((m * a) ^ 4 * ∫ x in Ioi (0 : ℝ), x ^ 0 * U (m * a) x ^ 5 * exp (-(ε * x)))) := by
  have hμ : 0 < m * a := mul_pos hm ha
  have i1 := (int_zero hε hμ.le).const_mul (-2)
  have i2 := (int_om hε hμ.le).const_mul (1 / 2)
  have i3 := (intG hε hμ 2 3).const_mul (a1 ^ 2 / 4 * m ^ 2)
  have i4 := (intG hε hμ 2 5).const_mul (-(a1 ^ 2 * m ^ 2) / 4 * (m * a) ^ 2)
  have i5 := (intG hε hμ 2 5).const_mul ((-(a1 * a3) / 8 + a2 ^ 2 / 16) / a ^ 2 * (m * a) ^ 2)
  have i6 := (intG hε hμ 2 7).const_mul
    ((a ^ 2 * a1 * a3 / 8 - a ^ 2 * a2 ^ 2 / 16 + 7 * a * a1 ^ 2 * a2 / 8 + 21 * a1 ^ 4 / 64) / a ^ 4 * (m * a) ^ 4)
  have i7 := (intG hε hμ 2 9).const_mul ((-(7 * a ^ 3 * a1 ^ 2 * a2) / 8 - 63 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6 * (m * a) ^ 6)
  have i8 := (intG hε hμ 2 11).const_mul (105 * a1 ^ 4 / (64 * a ^ 4) * (m * a) ^ 8)
  have i9 := (intG hε hμ 0 3).const_mul (-(a1 ^ 2) / (16 * a ^ 2) * (m * a) ^ 2)
  have i10 := (intG hε hμ 0 5).const_mul (a1 ^ 2 / (16 * a ^ 2) * (m * a) ^ 4)
  have k1 := int5 i1 i2 i3 i4 i5
  have k2 := int5 i6 i7 i8 i9 i10
  have j1 := (((i1.add i2).add i3).add i4).add i5
  have j2 := (((i6.add i7).add i8).add i9).add i10
  have k := integral_add j1 j2
  simp only [Pi.add_apply] at k
  rw [k1, k2] at k
  simp only [integral_mul_left] at k
  simp only [← mul_assoc]
  simp only [← mul_assoc] at k
  rw [← k]
  congr 1
  funext x
  unfold sub DiracMode.E2 DiracMode.E4
  generalize U (m * a) x = u
  generalize √(x ^ 2 + (m * a) ^ 2) = w
  generalize exp (-(ε * x)) = z
  field_simp
  ring

/-- 定理（重）：m → +0 の極限 -/
theorem reg_lim {a a1 a2 a3 ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (reg a a1 a2 a3 ε) (𝓝[>] 0)
      (𝓝 ((zsum ε - (-2 * (∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(ε * x))) + 1 / 2 * ∫ x in Ioi (0 : ℝ), x * exp (-(ε * x))))
        + anom a a1 a2 a3)) := by
  have hμ : Tendsto (fun m : ℝ => m * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun m : ℝ => m * a) (𝓝 0) (𝓝 (0 * a)) := (continuous_mul_right a).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact mul_pos hm ha
  have hm0 : Tendsto (fun m : ℝ => -(a1 ^ 2 * m ^ 2) / 4) (𝓝[>] 0) (𝓝 (-(a1 ^ 2 * 0 ^ 2) / 4)) :=
    ((by fun_prop : Continuous fun m : ℝ => -(a1 ^ 2 * m ^ 2) / 4).tendsto 0).mono_left nhdsWithin_le_nhds
  have l1 := ((zero_lim hε).comp hμ).const_mul (-2)
  have l2 := ((om_lim hε).comp hμ).const_mul (1 / 2)
  have l3 := (log_lim ha hε).const_mul (a1 ^ 2 / 4)
  have t5 := (limG hε 2 2 J5.1 J5.2).comp hμ
  have l4 := hm0.mul t5
  have l5 := t5.const_mul ((-(a1 * a3) / 8 + a2 ^ 2 / 16) / a ^ 2)
  have l6 := ((limG hε 2 4 J7.1 J7.2).comp hμ).const_mul
    ((a ^ 2 * a1 * a3 / 8 - a ^ 2 * a2 ^ 2 / 16 + 7 * a * a1 ^ 2 * a2 / 8 + 21 * a1 ^ 4 / 64) / a ^ 4)
  have l7 := ((limG hε 2 6 J9.1 J9.2).comp hμ).const_mul ((-(7 * a ^ 3 * a1 ^ 2 * a2) / 8 - 63 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6)
  have l8 := ((limG hε 2 8 J11.1 J11.2).comp hμ).const_mul (105 * a1 ^ 4 / (64 * a ^ 4))
  have l9 := ((limG hε 0 2 K3.1 K3.2).comp hμ).const_mul (-(a1 ^ 2) / (16 * a ^ 2))
  have l10 := ((limG hε 0 4 K5.1 K5.2).comp hμ).const_mul (a1 ^ 2 / (16 * a ^ 2))
  have l := (tendsto_const_nhds (x := zsum ε)).sub
    (((((l1.add l2).add l3).add l4).add l5).add ((((l6.add l7).add l8).add l9).add l10))
  have hv : ∀ S I J : ℝ, S - (-2 * I + 1 / 2 * J + a1 ^ 2 / 4 * 0 + -(a1 ^ 2 * 0 ^ 2) / 4 * (1 / 3)
      + (-(a1 * a3) / 8 + a2 ^ 2 / 16) / a ^ 2 * (1 / 3)
      + ((a ^ 2 * a1 * a3 / 8 - a ^ 2 * a2 ^ 2 / 16 + 7 * a * a1 ^ 2 * a2 / 8 + 21 * a1 ^ 4 / 64) / a ^ 4 * (2 / 15)
      + (-(7 * a ^ 3 * a1 ^ 2 * a2) / 8 - 63 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6 * (8 / 105)
      + 105 * a1 ^ 4 / (64 * a ^ 4) * (16 / 315) + -(a1 ^ 2) / (16 * a ^ 2) * 1 + a1 ^ 2 / (16 * a ^ 2) * (2 / 3)))
      = S - (-2 * I + 1 / 2 * J) + anom a a1 a2 a3 := fun S I J => by
    unfold anom
    field_simp
    ring
  rw [hv] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  unfold reg
  rw [sub_int ha hε hm]
  rfl

/-- 定理（重・主）：帽子の時空の上の質量のない Dirac 場のエネルギー密度：
    2π²a⁴ρ = 17/480 + (10a²a′² + 12a²a′a‴ − 6a²a″² − 24aa′²a″ + 11a′⁴)/(480a⁴) -/
theorem dirac_energy {a a1 a2 a3 : ℝ} (ha : 0 < a) :
    ∃ R : ℝ → ℝ, (∀ ε, 0 < ε → Tendsto (reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
      Tendsto R (𝓝[>] 0) (𝓝 (17 / 480 + anom a a1 a2 a3)) :=
  ⟨_, fun _ hε => reg_lim ha hε, casimir_dirac.add_const _⟩

/-! ### 4. 跡と帽子 -/

/-- エネルギー密度 ρ（定義） -/
noncomputable def rho (a a1 a2 a3 : ℝ) : ℝ := (17 / 480 + anom a a1 a2 a3) / (2 * π ^ 2 * a ^ 4)

/-- 定理（中）：ρ はスカラー場と同じ二つの部分の和：
    ρ = 11X²/(960π²) + 6·(□R の部分)/(2880π²)、X = ((a′/a)² + 1)/a² -/
theorem rho_split {a : ℝ} (h : a ≠ 0) (a1 a2 a3 : ℝ) :
    rho a a1 a2 a3 = 11 * (((a1 / a) ^ 2 + 1) / a ^ 2) ^ 2 / (960 * π ^ 2)
      + 6 * ScalarTraceAnomaly.rhoB a a1 a2 a3 / (2880 * π ^ 2) := by
  have hp := pi_ne_zero
  unfold rho anom ScalarTraceAnomaly.rhoB
  field_simp
  ring

/-- 定理（中・主）：帽子 a = ℓ cos η では ρ = 11X²/(960π²)（X = ℓ²/a⁴）。R² の対項の係数によらない -/
theorem cap_density {l η : ℝ} (hl : 0 < l) (hc : 0 < cos η) :
    rho (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = 11 * (l ^ 2 / (l * cos η) ^ 4) ^ 2 / (960 * π ^ 2) := by
  have hp := pi_ne_zero
  have h2 := sin_sq_add_cos_sq η
  rw [rho_split (mul_pos hl hc).ne', (ScalarTraceAnomaly.cap_scheme_free 0 l η).1]
  have e : ((-(l * sin η) / (l * cos η)) ^ 2 + 1) / (l * cos η) ^ 2 = l ^ 2 / (l * cos η) ^ 4 := by
    field_simp
    linear_combination (l ^ 6 * cos η ^ 4) * h2
  rw [e, mul_zero, zero_div, add_zero]

end CFT.DiracStressCap
