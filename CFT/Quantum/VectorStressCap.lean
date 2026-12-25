import CFT.Quantum.VectorMode

/-!
# 自由なゲージ場（1 本）の、帽子の時空の上のエネルギー密度（V.7 の部品）

質量 m のベクトル場の横波（重み 2(n² − 1)）と縦波（重み n²）から、縦の自由度の分の最小結合のスカラー場（重み n²）を引き、
m → 0 とする。縦波とスカラーの 0 次のエネルギーは等しいので、差で残るのは断熱展開の項だけである。
2π²a⁴ρ = 11/120 + (80a²a′² − 18a²a′a‴ + 9a²a″² + 36aa′²a″ + 31a′⁴)/(240a⁴)。
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.VectorStressCap -- 再

open CFT.ScalarStressCap CFT.CasimirAbel CFT.DiracStressCap

/-! ### 1. 零点エネルギー 11/120 -/

/-- 定理（中）：Σ n e^(−yn) = 1/(2(cosh y − 1)) -/
theorem tsum_id {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => (n : ℝ) * exp (-(y * n))) (1 / (2 * (cosh y - 1))) := by
  have hr0 : 0 < exp (-y) := exp_pos _
  have hr1 : exp (-y) < 1 := by rw [exp_lt_one_iff]; linarith
  have hr : ‖exp (-y)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have e : (fun n : ℕ => (n : ℝ) * exp (-(y * n))) = fun n : ℕ => (n : ℝ) * exp (-y) ^ n := by
    funext n; rw [← exp_nat_mul]; congr 2; ring
  have he : exp y = (exp (-y))⁻¹ := by rw [exp_neg, inv_inv]
  have hv : exp (-y) / (1 - exp (-y)) ^ 2 = 1 / (2 * (cosh y - 1)) := by
    rw [cosh_eq, he]
    generalize exp (-y) = r at hr0 hr1
    have h1 : 1 - r ≠ 0 := by linarith
    have h2 : (r⁻¹ + r) / 2 - 1 = (1 - r) ^ 2 / (2 * r) := by field_simp; ring
    rw [h2]
    field_simp
    ring
  rw [e, ← hv]
  exact h

/-- 零点の和（定義）：重み 2(n² − 1)、エネルギー n/2 -/
noncomputable def zsum (ε : ℝ) : ℝ := ∑' n : ℕ, 2 * ((n : ℝ) ^ 2 - 1) * (n / 2) * exp (-(ε * n))

/-- 定理（中・主）：S³ の上の自由なゲージ場の零点エネルギーは 11/120 -/
theorem casimir_vector : Tendsto (fun ε : ℝ => zsum ε
    - ((∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(ε * x))) - ∫ x in Ioi (0 : ℝ), x * exp (-(ε * x)))) (𝓝[>] 0) (𝓝 (11 / 120)) := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_const_nhds (x := (1 / 12 : ℝ))).add (v_lim.mul (hy.pow 2)))
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hy.pow 2).div_const 12)).add (v_lim.mul (hy.pow 4))
  have h := diff_lim.add (h1.div h2 (by norm_num))
  have e : (1 / 120 : ℝ) + (1 / 12 + 1 / 360 * 0 ^ 2) / (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) = 11 / 120 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 < y := hy
  have s3 := hasSum_cube (exp_pos (-y)).le (by rw [exp_lt_one_iff]; linarith)
  have e3 : (fun n : ℕ => (n : ℝ) ^ 3 * exp (-y) ^ n) = fun n : ℕ => (n : ℝ) ^ 3 * exp (-(y * n)) := by
    funext n; rw [← exp_nat_mul]; congr 2; ring
  rw [e3] at s3
  have s1 := tsum_id hy0
  have hz : zsum y = (∑' n : ℕ, (n : ℝ) ^ 3 * exp (-(y * n))) - 1 / (2 * (cosh y - 1)) := by
    unfold zsum
    rw [← s1.tsum_eq, ← tsum_sub s3.summable s1.summable]
    exact tsum_congr fun n => by ring
  have hc := cosh_v hy0.ne'
  have hp : 0 < cosh y - 1 := by linarith [Real.one_lt_cosh.mpr hy0.ne']
  have hA : 1 + y ^ 2 / 12 + v y * y ^ 4 ≠ 0 := by
    intro h; rw [hc, h, mul_zero] at hp; exact lt_irrefl _ hp
  rw [hz, integral_one hy0, hc]
  have k : (1 / 12 + v y * y ^ 2) / (1 + y ^ 2 / 12 + v y * y ^ 4)
      = 1 / y ^ 2 - 1 / (2 * (y ^ 2 / 2 * (1 + y ^ 2 / 12 + v y * y ^ 4))) := by
    have hk : ∀ A : ℝ, A ≠ 0 → 1 / y ^ 2 - 1 / (2 * (y ^ 2 / 2 * A)) = (A - 1) / (y ^ 2 * A) := fun A hA => by
      field_simp
    rw [hk _ hA, div_eq_div_iff hA (mul_ne_zero (by positivity) hA)]
    ring
  rw [Pi.div_apply, k]
  ring

/-! ### 2. エネルギー密度 -/

/-- 引く項（定義）：横波 2[x²(E₀ + E₂ + E₄) − (E₀ + E₂)] と、縦波 − スカラーの x²(d₂ + d₄)。E₀ = ω/2 -/
noncomputable def sub (a a1 a2 a3 m x : ℝ) : ℝ :=
  2 * (x ^ 2 * (√(x ^ 2 + (m * a) ^ 2) / 2 + AdiabaticMode.E2 a a1 (m ^ 2) (U (m * a) x)
      + AdiabaticMode.E4 a a1 a2 a3 (m ^ 2) (U (m * a) x))
    - (√(x ^ 2 + (m * a) ^ 2) / 2 + AdiabaticMode.E2 a a1 (m ^ 2) (U (m * a) x)))
  + x ^ 2 * (VectorMode.d2 a1 m (U (m * a) x) + VectorMode.d4 a a1 a2 a3 m (U (m * a) x))

/-- ε だけ時間方向に離したエネルギー（2π²a⁴ρ、定義） -/
noncomputable def reg (a a1 a2 a3 ε m : ℝ) : ℝ :=
  zsum ε - ∫ x in Ioi (0 : ℝ), sub a a1 a2 a3 m x * exp (-(ε * x))

/-- アノマリーの項（定義） -/
noncomputable def anom (a a1 a2 a3 : ℝ) : ℝ :=
  (80 * a ^ 2 * a1 ^ 2 - 18 * a ^ 2 * a1 * a3 + 9 * a ^ 2 * a2 ^ 2 + 36 * a * a1 ^ 2 * a2 + 31 * a1 ^ 4) / (240 * a ^ 4)

/-- 補題（中）：引く項の積分を分ける -/
theorem sub_int {a a1 a2 a3 ε m : ℝ} (ha : 0 < a) (hε : 0 < ε) (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), sub a a1 a2 a3 m x * exp (-(ε * x))
      = 1 * (∫ x in Ioi (0 : ℝ), x ^ 2 * √(x ^ 2 + (m * a) ^ 2) * exp (-(ε * x)))
        + (-1) * (∫ x in Ioi (0 : ℝ), √(x ^ 2 + (m * a) ^ 2) * exp (-(ε * x)))
        + -(a1 ^ 2) / 2 * (m ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 3 * exp (-(ε * x)))
        + a1 ^ 2 * m ^ 2 / 8 * ((m * a) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 5 * exp (-(ε * x)))
        + (-(3 * a1 ^ 2) / 4 + a1 * a3 / 4 - a2 ^ 2 / 8 - 3 * a1 ^ 4 / (8 * a ^ 2)) / a ^ 2 * ((m * a) ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 5 * exp (-(ε * x)))
        + ((-(a ^ 2 * a1 * a3) / 16 + a ^ 2 * a2 ^ 2 / 32 - a * a1 ^ 2 * a2 / 8 + a1 ^ 4 / 32) / a ^ 4 * ((m * a) ^ 4 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 7 * exp (-(ε * x)))
        + (-(5 * a * a1 ^ 2 * a2) / 4 - 5 * a1 ^ 4 / 4) / a ^ 4 * ((m * a) ^ 4 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 7 * exp (-(ε * x)))
        + (7 * a ^ 3 * a1 ^ 2 * a2 / 16 + 7 * a ^ 2 * a1 ^ 4 / 16 + 35 * a ^ 2 * a1 ^ 4 / 16) / a ^ 6 * ((m * a) ^ 6 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 9 * exp (-(ε * x)))
        + -(105 * a1 ^ 4) / (128 * a ^ 4) * ((m * a) ^ 8 * ∫ x in Ioi (0 : ℝ), x ^ 2 * U (m * a) x ^ 11 * exp (-(ε * x)))
        + -(a1 ^ 2) / (8 * a ^ 2) * ((m * a) ^ 4 * ∫ x in Ioi (0 : ℝ), x ^ 0 * U (m * a) x ^ 5 * exp (-(ε * x)))) := by
  have hμ : 0 < m * a := mul_pos hm ha
  have i1 := (int_zero hε hμ.le).const_mul (1)
  have i2 := (int_om hε hμ.le).const_mul (-1)
  have i3 := (intG hε hμ 2 3).const_mul (-(a1 ^ 2) / 2 * m ^ 2)
  have i4 := (intG hε hμ 2 5).const_mul (a1 ^ 2 * m ^ 2 / 8 * (m * a) ^ 2)
  have i5 := (intG hε hμ 2 5).const_mul ((-(3 * a1 ^ 2) / 4 + a1 * a3 / 4 - a2 ^ 2 / 8 - 3 * a1 ^ 4 / (8 * a ^ 2)) / a ^ 2 * (m * a) ^ 2)
  have i6 := (intG hε hμ 2 7).const_mul ((-(a ^ 2 * a1 * a3) / 16 + a ^ 2 * a2 ^ 2 / 32 - a * a1 ^ 2 * a2 / 8 + a1 ^ 4 / 32) / a ^ 4 * (m * a) ^ 4)
  have i7 := (intG hε hμ 2 7).const_mul ((-(5 * a * a1 ^ 2 * a2) / 4 - 5 * a1 ^ 4 / 4) / a ^ 4 * (m * a) ^ 4)
  have i8 := (intG hε hμ 2 9).const_mul ((7 * a ^ 3 * a1 ^ 2 * a2 / 16 + 7 * a ^ 2 * a1 ^ 4 / 16 + 35 * a ^ 2 * a1 ^ 4 / 16) / a ^ 6 * (m * a) ^ 6)
  have i9 := (intG hε hμ 2 11).const_mul (-(105 * a1 ^ 4) / (128 * a ^ 4) * (m * a) ^ 8)
  have i10 := (intG hε hμ 0 5).const_mul (-(a1 ^ 2) / (8 * a ^ 2) * (m * a) ^ 4)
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
  unfold sub AdiabaticMode.E2 AdiabaticMode.E4 VectorMode.d2 VectorMode.d4
  generalize U (m * a) x = u
  generalize √(x ^ 2 + (m * a) ^ 2) = w
  generalize exp (-(ε * x)) = z
  field_simp
  ring

/-- 定理（重）：m → +0 の極限 -/
theorem reg_lim {a a1 a2 a3 ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 ((zsum ε - ((∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(ε * x))) - ∫ x in Ioi (0 : ℝ), x * exp (-(ε * x)))) + anom a a1 a2 a3)) := by
  have hμ : Tendsto (fun m : ℝ => m * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun m : ℝ => m * a) (𝓝 0) (𝓝 (0 * a)) := (continuous_mul_right a).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact mul_pos hm ha
  have hm0 : Tendsto (fun m : ℝ => a1 ^ 2 * m ^ 2 / 8) (𝓝[>] 0) (𝓝 (a1 ^ 2 * 0 ^ 2 / 8)) :=
    ((by fun_prop : Continuous fun m : ℝ => a1 ^ 2 * m ^ 2 / 8).tendsto 0).mono_left nhdsWithin_le_nhds
  have l1 := ((zero_lim hε).comp hμ).const_mul 1
  have l2 := ((om_lim hε).comp hμ).const_mul (-1)
  have l3 := (log_lim ha hε).const_mul (-(a1 ^ 2) / 2)
  have t5 := (limG hε 2 2 J5.1 J5.2).comp hμ
  have l4 := hm0.mul t5
  have l5 := ((limG hε 2 2 J5.1 J5.2).comp hμ).const_mul ((-(3 * a1 ^ 2) / 4 + a1 * a3 / 4 - a2 ^ 2 / 8 - 3 * a1 ^ 4 / (8 * a ^ 2)) / a ^ 2)
  have l6 := ((limG hε 2 4 J7.1 J7.2).comp hμ).const_mul ((-(a ^ 2 * a1 * a3) / 16 + a ^ 2 * a2 ^ 2 / 32 - a * a1 ^ 2 * a2 / 8 + a1 ^ 4 / 32) / a ^ 4)
  have l7 := ((limG hε 2 4 J7.1 J7.2).comp hμ).const_mul ((-(5 * a * a1 ^ 2 * a2) / 4 - 5 * a1 ^ 4 / 4) / a ^ 4)
  have l8 := ((limG hε 2 6 J9.1 J9.2).comp hμ).const_mul ((7 * a ^ 3 * a1 ^ 2 * a2 / 16 + 7 * a ^ 2 * a1 ^ 4 / 16 + 35 * a ^ 2 * a1 ^ 4 / 16) / a ^ 6)
  have l9 := ((limG hε 2 8 J11.1 J11.2).comp hμ).const_mul (-(105 * a1 ^ 4) / (128 * a ^ 4))
  have l10 := ((limG hε 0 4 K5.1 K5.2).comp hμ).const_mul (-(a1 ^ 2) / (8 * a ^ 2))
  have l := (tendsto_const_nhds (x := zsum ε)).sub
    (((((l1.add l2).add l3).add l4).add l5).add ((((l6.add l7).add l8).add l9).add l10))
  have hv : ∀ S I J : ℝ, S - (1 * I
      + (-1) * J
      + -(a1 ^ 2) / 2 * 0
      + a1 ^ 2 * 0 ^ 2 / 8 * (1 / 3)
      + (-(3 * a1 ^ 2) / 4 + a1 * a3 / 4 - a2 ^ 2 / 8 - 3 * a1 ^ 4 / (8 * a ^ 2)) / a ^ 2 * (1 / 3)
      + ((-(a ^ 2 * a1 * a3) / 16 + a ^ 2 * a2 ^ 2 / 32 - a * a1 ^ 2 * a2 / 8 + a1 ^ 4 / 32) / a ^ 4 * (2 / 15)
      + (-(5 * a * a1 ^ 2 * a2) / 4 - 5 * a1 ^ 4 / 4) / a ^ 4 * (2 / 15)
      + (7 * a ^ 3 * a1 ^ 2 * a2 / 16 + 7 * a ^ 2 * a1 ^ 4 / 16 + 35 * a ^ 2 * a1 ^ 4 / 16) / a ^ 6 * (8 / 105)
      + -(105 * a1 ^ 4) / (128 * a ^ 4) * (16 / 315)
      + -(a1 ^ 2) / (8 * a ^ 2) * (2 / 3))) = S - (I - J) + anom a a1 a2 a3 := fun S I J => by
    unfold anom
    field_simp
    ring
  rw [hv] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  unfold reg
  rw [sub_int ha hε hm]
  rfl

/-- 定理（重・主）：帽子の時空の上の自由なゲージ場 1 本のエネルギー密度 -/
theorem vector_energy {a a1 a2 a3 : ℝ} (ha : 0 < a) :
    ∃ R : ℝ → ℝ, (∀ ε, 0 < ε → Tendsto (reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
      Tendsto R (𝓝[>] 0) (𝓝 (11 / 120 + anom a a1 a2 a3)) :=
  ⟨_, fun _ hε => reg_lim ha hε, casimir_vector.add_const _⟩

/-- エネルギー密度 ρ（定義） -/
noncomputable def rho (a a1 a2 a3 : ℝ) : ℝ := (11 / 120 + anom a a1 a2 a3) / (2 * π ^ 2 * a ^ 4)

end CFT.VectorStressCap
