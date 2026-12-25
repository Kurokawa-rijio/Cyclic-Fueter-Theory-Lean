import CFT.Quantum.AdiabaticMode

/-!
# 共形結合のスカラー場の、帽子の時空の上のエネルギー密度（V.7 の部品）

計量 a(η)²(−dη² + dΩ₃) の上で、モード n = 1, 2, …（重複度 n²）のエネルギー n/2 の和から、断熱展開の 0・2・4 次の項を
∫ x² dx で引く。質量 m を 0 にしても 4 次の項の積分は 0 にならず、a の微分の式が残る。これがアノマリーである。
時間方向に ε だけ離し（因子 e^{−εx}）、m → +0、ε → +0 の順に極限を取ると、
2π²a⁴ρ = 1/240 + (2a²a′a‴ − a²a″² − 4aa′²a″ + a′⁴)/(480a⁴)。
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.ScalarStressCap

open CFT.AdiabaticMode

/-! ### 1. ∫ x²(x² + μ²)^(−k/2) dx（k = 5, 7, 9, 11） -/

/-- 1/√(x² + μ²)（定義） -/
noncomputable def U (μ x : ℝ) : ℝ := (√(x ^ 2 + μ ^ 2))⁻¹

theorem U_pos {μ : ℝ} (h : 0 < μ) (x : ℝ) : 0 < U μ x := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
theorem U_sq {μ : ℝ} (h : 0 < μ) (x : ℝ) : U μ x ^ 2 * (x ^ 2 + μ ^ 2) = 1 := by
  have h0 : 0 < x ^ 2 + μ ^ 2 := by positivity
  unfold U
  rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
theorem U_cont {μ : ℝ} (h : 0 < μ) : Continuous (U μ) := by
  unfold U
  refine Continuous.inv₀ (by fun_prop) fun x => (Real.sqrt_pos.mpr (by positivity)).ne'

/-- 補題（中）：s = x/√(x² + μ²) の微分は μ²(x² + μ²)^(−3/2) -/
theorem s_deriv {μ : ℝ} (h : 0 < μ) (x : ℝ) : HasDerivAt (fun x => x * U μ x) (μ ^ 2 * U μ x ^ 3) x := by
  have h0 : 0 < x ^ 2 + μ ^ 2 := by positivity
  have hs : 0 < √(x ^ 2 + μ ^ 2) := Real.sqrt_pos.mpr h0
  have hq : √(x ^ 2 + μ ^ 2) ^ 2 = x ^ 2 + μ ^ 2 := Real.sq_sqrt h0.le
  have k := (hasDerivAt_id' x).mul ((((hasDerivAt_pow 2 x).add_const (μ ^ 2)).sqrt h0.ne').inv hs.ne')
  refine k.congr_deriv ?_
  unfold U
  have e : μ ^ 2 = √(x ^ 2 + μ ^ 2) ^ 2 - x ^ 2 := by rw [hq]; ring
  generalize √(x ^ 2 + μ ^ 2) = w at hs e
  rw [e]
  field_simp
  ring

/-- 補題（中）：s → 1（x → ∞） -/
theorem s_lim {μ : ℝ} (h : 0 < μ) : Tendsto (fun x => x * U μ x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 + μ ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun x : ℝ => √(1 - μ ^ 2 * (x ^ 2 + μ ^ 2)⁻¹)) atTop (𝓝 (√(1 - μ ^ 2 * 0))) :=
    (continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (h1.inv_tendsto_atTop.const_mul _))
  rw [mul_zero, sub_zero, Real.sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h0 : 0 < x ^ 2 + μ ^ 2 := by positivity
  have e : 1 - μ ^ 2 * (x ^ 2 + μ ^ 2)⁻¹ = (x * U μ x) ^ 2 := by
    unfold U
    rw [mul_pow, inv_pow, Real.sq_sqrt h0.le]
    field_simp
  rw [e, Real.sqrt_sq (mul_nonneg hx (U_pos h x).le)]

/-- 補題（中）：s の多項式の微分の形の積分 -/
theorem int_of {μ : ℝ} (h : 0 < μ) {P f : ℝ → ℝ} {P' : ℝ → ℝ} (hP : ∀ s, HasDerivAt P (P' s) s)
    (hf : ∀ x, P' (x * U μ x) * (μ ^ 2 * U μ x ^ 3) = f x) (h0 : ∀ x, 0 ≤ f x) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), f x = P 1 - P 0 := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => P (x * U μ x)) (f x) x := fun x _ => by
    rw [← hf x]; exact (hP _).comp x (s_deriv h x)
  have hl : Tendsto (fun x => P (x * U μ x)) atTop (𝓝 (P 1)) := ((hP 1).continuousAt.tendsto).comp (s_lim h)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => h0 x) hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => h0 x) hl, zero_mul]

theorem nn {μ : ℝ} (h : 0 < μ) (k : ℕ) (x : ℝ) : 0 ≤ x ^ 2 * U μ x ^ k :=
  mul_nonneg (sq_nonneg x) (pow_nonneg (U_pos h x).le k)

/-- 定理（中）：∫₀^∞ x²(x² + 1)^(−k/2) dx = 1/3, 2/15, 8/105, 16/315（k = 5, 7, 9, 11） -/
theorem J5 : IntegrableOn (fun x => x ^ 2 * U 1 x ^ 5) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * U 1 x ^ 5 = 1 / 3 := by
  have k := int_of (μ := 1) one_pos (P := fun s => s ^ 3 / 3) (P' := fun s => s ^ 2) (f := fun x => x ^ 2 * U 1 x ^ 5)
    (fun s => ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by norm_num))
    (fun x => by ring) (nn one_pos 5)
  exact ⟨k.1, k.2.trans (by norm_num)⟩
theorem J7 : IntegrableOn (fun x => x ^ 2 * U 1 x ^ 7) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * U 1 x ^ 7 = 2 / 15 := by
  have k := int_of (μ := 1) one_pos (P := fun s => s ^ 3 / 3 - s ^ 5 / 5) (P' := fun s => s ^ 2 - s ^ 4)
    (f := fun x => x ^ 2 * U 1 x ^ 7)
    (fun s => (((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 5 s).div_const 5)).congr_deriv (by norm_num))
    (fun x => by linear_combination (-(x ^ 2 * U 1 x ^ 5)) * U_sq one_pos x) (nn one_pos 7)
  exact ⟨k.1, k.2.trans (by norm_num)⟩
theorem J9 : IntegrableOn (fun x => x ^ 2 * U 1 x ^ 9) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * U 1 x ^ 9 = 8 / 105 := by
  have k := int_of (μ := 1) one_pos (P := fun s => s ^ 3 / 3 - 2 * (s ^ 5 / 5) + s ^ 7 / 7)
    (P' := fun s => s ^ 2 - 2 * s ^ 4 + s ^ 6) (f := fun x => x ^ 2 * U 1 x ^ 9)
    (fun s => ((((hasDerivAt_pow 3 s).div_const 3).sub (((hasDerivAt_pow 5 s).div_const 5).const_mul 2)).add
      ((hasDerivAt_pow 7 s).div_const 7)).congr_deriv (by norm_num))
    (fun x => by
      have e := U_sq one_pos x
      have e2 : 1 - x ^ 2 * U 1 x ^ 2 = U 1 x ^ 2 := by linear_combination -e
      calc _ = x ^ 2 * U 1 x ^ 5 * (1 - x ^ 2 * U 1 x ^ 2) ^ 2 := by ring
        _ = _ := by rw [e2]; ring) (nn one_pos 9)
  exact ⟨k.1, k.2.trans (by norm_num)⟩
theorem J11 : IntegrableOn (fun x => x ^ 2 * U 1 x ^ 11) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * U 1 x ^ 11 = 16 / 315 := by
  have k := int_of (μ := 1) one_pos (P := fun s => s ^ 3 / 3 - 3 * (s ^ 5 / 5) + 3 * (s ^ 7 / 7) - s ^ 9 / 9)
    (P' := fun s => s ^ 2 - 3 * s ^ 4 + 3 * s ^ 6 - s ^ 8) (f := fun x => x ^ 2 * U 1 x ^ 11)
    (fun s => (((((hasDerivAt_pow 3 s).div_const 3).sub (((hasDerivAt_pow 5 s).div_const 5).const_mul 3)).add
      (((hasDerivAt_pow 7 s).div_const 7).const_mul 3)).sub ((hasDerivAt_pow 9 s).div_const 9)).congr_deriv (by norm_num))
    (fun x => by
      have e := U_sq one_pos x
      have e2 : 1 - x ^ 2 * U 1 x ^ 2 = U 1 x ^ 2 := by linear_combination -e
      calc _ = x ^ 2 * U 1 x ^ 5 * (1 - x ^ 2 * U 1 x ^ 2) ^ 3 := by ring
        _ = _ := by rw [e2]; ring) (nn one_pos 11)
  exact ⟨k.1, k.2.trans (by norm_num)⟩

/-! ### 2. 因子 e^(−εx) をつけた積分と m → 0 -/

/-- 補題（中）：x = μy の置き換え -/
theorem scale {μ ε : ℝ} (h : 0 < μ) (j : ℕ) :
    μ ^ (2 * j + 2) * ∫ x in Ioi (0 : ℝ), x ^ 2 * U μ x ^ (2 * j + 5) * exp (-(ε * x))
      = ∫ y in Ioi (0 : ℝ), y ^ 2 * U 1 y ^ (2 * j + 5) * exp (-(ε * (μ * y))) := by
  have k := integral_comp_mul_left_Ioi (fun x => x ^ 2 * U μ x ^ (2 * j + 5) * exp (-(ε * x))) 0 h
  rw [mul_zero, smul_eq_mul] at k
  have e : ∀ y : ℝ, U μ (μ * y) = μ⁻¹ * U 1 y := fun y => by
    unfold U
    rw [show (μ * y) ^ 2 + μ ^ 2 = μ ^ 2 * (y ^ 2 + 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq h.le, mul_inv]
  have k2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * U μ x ^ (2 * j + 5) * exp (-(ε * x))
      = μ * ∫ y in Ioi (0 : ℝ), (μ * y) ^ 2 * U μ (μ * y) ^ (2 * j + 5) * exp (-(ε * (μ * y))) := by
    rw [k, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  rw [k2, ← mul_assoc, ← integral_mul_left]
  congr 1
  funext y
  rw [e, mul_pow, mul_pow]
  have hm : μ ^ (2 * j + 2) * μ * μ ^ 2 * (μ⁻¹) ^ (2 * j + 5) = 1 := by
    rw [inv_pow, show μ ^ (2 * j + 2) * μ * μ ^ 2 = μ ^ (2 * j + 5) by ring]
    exact mul_inv_cancel₀ (pow_ne_zero _ h.ne')
  linear_combination (y ^ 2 * U 1 y ^ (2 * j + 5) * exp (-(ε * (μ * y)))) * hm

/-- 補題（中）：μ → +0 の極限（優収束） -/
theorem scale_lim {ε c : ℝ} (hε : 0 < ε) (j : ℕ) (hI : IntegrableOn (fun x => x ^ 2 * U 1 x ^ (2 * j + 5)) (Ioi 0))
    (hc : ∫ x in Ioi (0 : ℝ), x ^ 2 * U 1 x ^ (2 * j + 5) = c) :
    Tendsto (fun μ => μ ^ (2 * j + 2) * ∫ x in Ioi (0 : ℝ), x ^ 2 * U μ x ^ (2 * j + 5) * exp (-(ε * x)))
      (𝓝[>] 0) (𝓝 c) := by
  have h : Tendsto (fun μ : ℝ => ∫ y in Ioi (0 : ℝ), y ^ 2 * U 1 y ^ (2 * j + 5) * exp (-(ε * (μ * y))))
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), y ^ 2 * U 1 y ^ (2 * j + 5))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => y ^ 2 * U 1 y ^ (2 * j + 5)) ?_ ?_ hI ?_
    · refine Eventually.of_forall fun μ => Continuous.aestronglyMeasurable ?_
      exact ((continuous_pow 2).mul ((U_cont one_pos).pow _)).mul (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nn one_pos _ y) (exp_pos _).le)]
      refine mul_le_of_le_one_right (nn one_pos _ y) (exp_le_one_iff.mpr ?_)
      have : 0 ≤ ε * (μ * y) := mul_nonneg hε.le (mul_nonneg (le_of_lt hμ) (le_of_lt hy))
      linarith
    · refine Eventually.of_forall fun y => ?_
      have k : Tendsto (fun μ : ℝ => y ^ 2 * U 1 y ^ (2 * j + 5) * exp (-(ε * (μ * y)))) (𝓝 0)
          (𝓝 (y ^ 2 * U 1 y ^ (2 * j + 5) * exp (-(ε * (0 * y))))) :=
        (by fun_prop : Continuous fun μ : ℝ => y ^ 2 * U 1 y ^ (2 * j + 5) * exp (-(ε * (μ * y)))).tendsto 0
      rw [zero_mul, mul_zero, neg_zero, exp_zero, mul_one] at k
      exact k.mono_left nhdsWithin_le_nhds
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact (scale hμ j).symm

/-- 補題（中）：x^k e^(−εx) は (0, ∞) で可積分 -/
theorem int_pow_exp {ε : ℝ} (hε : 0 < ε) (k : ℕ) : IntegrableOn (fun x : ℝ => x ^ k * exp (-(ε * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := ε)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith) le_rfl hε
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  beta_reduce
  rw [Real.rpow_one, Real.rpow_natCast, neg_mul]

/-- 補題（中）：μ ≤ x + μ の評価：√(x² + μ²) ≤ x + μ -/
theorem root_le {μ x : ℝ} (h : 0 ≤ μ) (hx : 0 ≤ x) : √(x ^ 2 + μ ^ 2) ≤ x + μ := by
  rw [Real.sqrt_le_left (add_nonneg hx h)]
  nlinarith [mul_nonneg hx h]

theorem int_zero {ε μ : ℝ} (hε : 0 < ε) (h : 0 ≤ μ) :
    IntegrableOn (fun x : ℝ => x ^ 2 * √(x ^ 2 + μ ^ 2) * exp (-(ε * x))) (Ioi 0) := by
  refine Integrable.mono' ((int_pow_exp hε 3).add ((int_pow_exp hε 2).const_mul μ))
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left (root_le h hx0) (show 0 ≤ x ^ 2 * exp (-(ε * x)) by positivity)
  simp only [Pi.add_apply]
  linarith

set_option maxHeartbeats 1000000 in
/-- 補題（中）：0 次の項は m → 0 で質量のない値になる -/
theorem zero_lim {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun μ => ∫ x in Ioi (0 : ℝ), x ^ 2 * √(x ^ 2 + μ ^ 2) * exp (-(ε * x))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(ε * x)))) := by
  have h3 : IntegrableOn (fun x : ℝ => x ^ 3 * exp (-(ε * x))) (Ioi 0) := int_pow_exp hε 3
  have h2 : IntegrableOn (fun x : ℝ => x ^ 2 * exp (-(ε * x))) (Ioi 0) := int_pow_exp hε 2
  have hb : IntegrableOn (fun x : ℝ => x ^ 3 * exp (-(ε * x)) + x ^ 2 * exp (-(ε * x))) (Ioi 0) := h3.add h2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => x ^ 3 * exp (-(ε * x)) + x ^ 2 * exp (-(ε * x))) ?_ ?_ hb ?_
  · exact Eventually.of_forall fun μ => Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with μ hμ
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : √(x ^ 2 + μ ^ 2) ≤ x + 1 := (root_le hμ.1.le hx0).trans (by linarith [hμ.2])
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x ^ 2 * exp (-(ε * x)) by positivity)
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have k : Tendsto (fun μ : ℝ => x ^ 2 * √(x ^ 2 + μ ^ 2) * exp (-(ε * x))) (𝓝 0)
        (𝓝 (x ^ 2 * √(x ^ 2 + 0 ^ 2) * exp (-(ε * x)))) :=
      (by fun_prop : Continuous fun μ : ℝ => x ^ 2 * √(x ^ 2 + μ ^ 2) * exp (-(ε * x))).tendsto 0
    rw [show x ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq (le_of_lt hx)] at k
    rw [show x ^ 3 * exp (-(ε * x)) = x ^ 2 * x * exp (-(ε * x)) by ring]
    exact k.mono_left nhdsWithin_le_nhds

/-! ### 3. エネルギー密度 -/

/-- 引く項：断熱展開の 0・2・4 次のエネルギー（質量 m、定義） -/
noncomputable def sub (a a1 a2 a3 m x : ℝ) : ℝ :=
  √(x ^ 2 + (m * a) ^ 2) / 2 + E2 a a1 (m ^ 2) (U (m * a) x) + E4 a a1 a2 a3 (m ^ 2) (U (m * a) x)

/-- ε だけ時間方向に離したエネルギー（2π²a⁴ρ、定義）：モードの和から、引く項の積分を引いたもの -/
noncomputable def reg (a a1 a2 a3 ε m : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 2 * (n / 2) * exp (-(ε * n)) - ∫ x in Ioi (0 : ℝ), x ^ 2 * sub a a1 a2 a3 m x * exp (-(ε * x))

/-- アノマリーの項（定義） -/
noncomputable def anom (a a1 a2 a3 : ℝ) : ℝ :=
  (2 * a ^ 2 * a1 * a3 - a ^ 2 * a2 ^ 2 - 4 * a * a1 ^ 2 * a2 + a1 ^ 4) / (480 * a ^ 4)

theorem int_U {ε μ : ℝ} (hε : 0 < ε) (h : 0 < μ) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ 2 * U μ x ^ k * exp (-(ε * x))) (Ioi 0) := by
  refine Integrable.mono' ((int_pow_exp hε 2).const_mul (μ⁻¹ ^ k))
    (((continuous_pow 2).mul ((U_cont h).pow k)).mul (by fun_prop)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have hu : U μ x ≤ μ⁻¹ := by
    refine inv_anti₀ h ?_
    calc μ = √(μ ^ 2) := (Real.sqrt_sq h.le).symm
      _ ≤ √(x ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hp := pow_le_pow_left₀ (U_pos h x).le hu k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nn h k x) (exp_pos _).le)]
  have := mul_le_mul_of_nonneg_left hp (show 0 ≤ x ^ 2 * exp (-(ε * x)) by positivity)
  linarith

theorem int5 {f0 f1 f2 f3 f4 : ℝ → ℝ} (h0 : IntegrableOn f0 (Ioi 0)) (h1 : IntegrableOn f1 (Ioi 0))
    (h2 : IntegrableOn f2 (Ioi 0)) (h3 : IntegrableOn f3 (Ioi 0)) (h4 : IntegrableOn f4 (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (f0 x + f1 x + f2 x + f3 x + f4 x)
      = (∫ x in Ioi (0 : ℝ), f0 x) + (∫ x in Ioi (0 : ℝ), f1 x) + (∫ x in Ioi (0 : ℝ), f2 x)
        + (∫ x in Ioi (0 : ℝ), f3 x) + ∫ x in Ioi (0 : ℝ), f4 x := by
  have k1 : IntegrableOn (fun x => f0 x + f1 x) (Ioi 0) := h0.add h1
  have k2 : IntegrableOn (fun x => f0 x + f1 x + f2 x) (Ioi 0) := k1.add h2
  have k3 : IntegrableOn (fun x => f0 x + f1 x + f2 x + f3 x) (Ioi 0) := k2.add h3
  rw [integral_add k3 h4, integral_add k2 h3, integral_add k1 h2, integral_add h0 h1]

/-- 補題（中）：引く項の積分を、U のべきの積分に分ける -/
theorem sub_int {a a1 a2 a3 ε m : ℝ} (ha : 0 < a) (hε : 0 < ε) (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * sub a a1 a2 a3 m x * exp (-(ε * x))
      = 1 / 2 * (∫ x in Ioi (0 : ℝ), x ^ 2 * √(x ^ 2 + (m * a) ^ 2) * exp (-(ε * x)))
        + a1 ^ 2 * m ^ 2 / 16 * ((m * a) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 5 * exp (-(ε * x)))
        + (-(a ^ 2 * a1 * a3) / 32 + a ^ 2 * a2 ^ 2 / 64 - a * a1 ^ 2 * a2 / 16 + a1 ^ 4 / 64) / a ^ 4
          * ((m * a) ^ 4 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 7 * exp (-(ε * x)))
        + (7 * a ^ 3 * a1 ^ 2 * a2 / 32 + 7 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6
          * ((m * a) ^ 6 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 9 * exp (-(ε * x)))
        + -(105 * a1 ^ 4) / (256 * a ^ 4)
          * ((m * a) ^ 8 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 11 * exp (-(ε * x))) := by
  have hμ : 0 < m * a := mul_pos hm ha
  have i0 := (int_zero hε hμ.le).const_mul (1 / 2)
  have i5 := (int_U hε hμ 5).const_mul (a1 ^ 2 * m ^ 2 / 16 * (m * a) ^ 2)
  have i7 := (int_U hε hμ 7).const_mul
    ((-(a ^ 2 * a1 * a3) / 32 + a ^ 2 * a2 ^ 2 / 64 - a * a1 ^ 2 * a2 / 16 + a1 ^ 4 / 64) / a ^ 4 * (m * a) ^ 4)
  have i9 := (int_U hε hμ 9).const_mul ((7 * a ^ 3 * a1 ^ 2 * a2 / 32 + 7 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6 * (m * a) ^ 6)
  have i11 := (int_U hε hμ 11).const_mul (-(105 * a1 ^ 4) / (256 * a ^ 4) * (m * a) ^ 8)
  have k := int5 i0 i5 i7 i9 i11
  simp only [integral_mul_left] at k
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← k]
  congr 1
  funext x
  unfold sub E2 E4
  generalize U (m * a) x = u
  generalize √(x ^ 2 + (m * a) ^ 2) = w
  generalize exp (-(ε * x)) = z
  field_simp
  ring

/-- 定理（重）：m → +0 の極限。4 次の項は質量を 0 にしても残る -/
theorem reg_lim {a a1 a2 a3 ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (reg a a1 a2 a3 ε) (𝓝[>] 0)
      (𝓝 ((∑' n : ℕ, (n : ℝ) ^ 2 * (n / 2) * exp (-(ε * n)) - ∫ x in Ioi (0 : ℝ), x ^ 2 * (x / 2) * exp (-(ε * x)))
        + anom a a1 a2 a3)) := by
  have hμ : Tendsto (fun m : ℝ => m * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun m : ℝ => m * a) (𝓝 0) (𝓝 (0 * a)) := (continuous_mul_right a).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact mul_pos hm ha
  have hm0 : Tendsto (fun m : ℝ => a1 ^ 2 * m ^ 2 / 16) (𝓝[>] 0) (𝓝 (a1 ^ 2 * 0 ^ 2 / 16)) :=
    ((by fun_prop : Continuous fun m : ℝ => a1 ^ 2 * m ^ 2 / 16).tendsto 0).mono_left nhdsWithin_le_nhds
  have l0 := ((zero_lim hε).comp hμ).const_mul (1 / 2)
  have l5 := hm0.mul ((scale_lim hε 0 J5.1 J5.2).comp hμ)
  have l7 := ((scale_lim hε 1 J7.1 J7.2).comp hμ).const_mul
    ((-(a ^ 2 * a1 * a3) / 32 + a ^ 2 * a2 ^ 2 / 64 - a * a1 ^ 2 * a2 / 16 + a1 ^ 4 / 64) / a ^ 4)
  have l9 := ((scale_lim hε 2 J9.1 J9.2).comp hμ).const_mul ((7 * a ^ 3 * a1 ^ 2 * a2 / 32 + 7 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6)
  have l11 := ((scale_lim hε 3 J11.1 J11.2).comp hμ).const_mul (-(105 * a1 ^ 4) / (256 * a ^ 4))
  have l := (tendsto_const_nhds (x := ∑' n : ℕ, (n : ℝ) ^ 2 * (n / 2) * exp (-(ε * n)))).sub
    ((((l0.add l5).add l7).add l9).add l11)
  have e : ∫ x in Ioi (0 : ℝ), x ^ 2 * (x / 2) * exp (-(ε * x)) = 1 / 2 * ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(ε * x)) := by
    rw [← integral_mul_left]
    congr 1; funext x; ring
  have hv : ∀ S I : ℝ, S - (1 / 2 * I + a1 ^ 2 * 0 ^ 2 / 16 * (1 / 3)
      + (-(a ^ 2 * a1 * a3) / 32 + a ^ 2 * a2 ^ 2 / 64 - a * a1 ^ 2 * a2 / 16 + a1 ^ 4 / 64) / a ^ 4 * (2 / 15)
      + (7 * a ^ 3 * a1 ^ 2 * a2 / 32 + 7 * a ^ 2 * a1 ^ 4 / 32) / a ^ 6 * (8 / 105)
      + -(105 * a1 ^ 4) / (256 * a ^ 4) * (16 / 315)) = S - 1 / 2 * I + anom a a1 a2 a3 := fun S I => by
    unfold anom
    field_simp
    ring
  rw [hv, ← e] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  unfold reg
  rw [sub_int ha hε hm]
  rfl

/-- 定理（重・主）：帽子の時空 a(η)²(−dη² + dΩ₃) の上の共形結合のスカラー場のエネルギー密度。
    m → +0、ε → +0 の順の極限で 2π²a⁴ρ = 1/240 + (2a²a′a‴ − a²a″² − 4aa′²a″ + a′⁴)/(480a⁴)。
    第 1 項は S³ の零点エネルギー、第 2 項はアノマリー -/
theorem scalar_energy {a a1 a2 a3 : ℝ} (ha : 0 < a) :
    ∃ R : ℝ → ℝ, (∀ ε, 0 < ε → Tendsto (reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
      Tendsto R (𝓝[>] 0) (𝓝 (1 / 240 + anom a a1 a2 a3)) :=
  ⟨_, fun _ hε => reg_lim ha hε, CFT.CasimirAbel.casimir_scalar.add_const _⟩

/-- 定理（軽）：de Sitter の帽子 a = 1/(H cos η) の η = 0（a = 1/H、a′ = 0、a″ = 1/H、a‴ = 0）では
    ρ = H⁴/(960π²)（知られた値） -/
theorem deSitter_value {H : ℝ} (hH : 0 < H) :
    (1 / 240 + anom H⁻¹ 0 H⁻¹ 0) / (2 * π ^ 2 * H⁻¹ ^ 4) = H ^ 4 / (960 * π ^ 2) := by
  have := pi_ne_zero
  unfold anom
  field_simp
  ring

/-- 定理（中）：帽子 a = ℓ cos η（閉じた輻射の宇宙）でのアノマリーの項の明示式 -/
theorem cap_value {l η : ℝ} (hl : 0 < l) (hc : 0 < cos η) :
    anom (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
      = (sin η ^ 4 + 2 * sin η ^ 2 * cos η ^ 2 - cos η ^ 4) / (480 * cos η ^ 4) := by
  unfold anom
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

end CFT.ScalarStressCap
