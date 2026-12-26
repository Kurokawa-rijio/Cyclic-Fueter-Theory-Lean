import CFT.Quantum.NeckStress

/-!
# 首の上の三つの場の量子応力（V.7-N の部品）

T^μ_ν = diag(A, A, B, B)、単位 ħ/(16π²ℓ⁴)。σ は AdS₂ の方向の測地距離/ℓ、z = cosh σ。
* スカラー場（R = 0 なので共形結合の場の方程式は □φ = 0）：A = ½⟨∇_aφ∇^aφ⟩ − (1/6)⟨φ²⟩、⟨∇_aφ∇^aφ⟩ = −Σ(l(l+1))、跡 2A + 2B = −m²⟨φ²⟩。
* Dirac 場：S² の Dirac 作用素の固有値 ±n（n = 1, 2, …、それぞれ 2n 個）ごとに、AdS₂ の質量 n の Dirac 場。2A = −Σ n⟨ψ̄ψ⟩_n、跡 = m⟨ψ̄ψ⟩。
* ゲージ場：質量 m のベクトル場から最小結合のスカラー場 1 個を引いて m → 0（定義）。モードは場の強さ F ≠ 0 のものだけを取り、AdS₂ の規格化できる
  調和 1 形式（A = dΛ、F = 0）は除く（定義。入れたままだと、跡に −m²⟨A²⟩ から −2 が残る）。引く項は局所的な熱核の係数なので、そのまま残す。水準 l ≥ 1 では 2A の寄与は
  −[(λ+m²) + λ + (m²+λ) + m²] + (λ+m²)（λ = l(l+1)、順に電場、磁場、S² の縦、S² の横、スカラーの分）= −2(λ+m²)、l = 0 では −m² + m² = 0。
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.NeckStress -- 再

open CFT.NeckModes CFT.CasimirAbel CFT.DiracStressCap

/-! ### 1. モードの和 -/

theorem one_lt_cosh' {σ : ℝ} (h : 0 < σ) : 1 < cosh σ := Real.one_lt_cosh.mpr h.ne'

/-- Σ(2l+1)Q_l（定義） -/
noncomputable def S1 (σ : ℝ) : ℝ := ∑' l : ℕ, (2 * (l : ℝ) + 1) * Q l (cosh σ)
/-- Σ(2l+1)l(l+1)Q_l（定義） -/
noncomputable def S2 (σ : ℝ) : ℝ := ∑' l : ℕ, (2 * (l : ℝ) + 1) * (l * (l + 1)) * Q l (cosh σ)

theorem S1_val {σ : ℝ} (h : 0 < σ) : S1 σ = 1 / (cosh σ - 1) := (sum1 (one_lt_cosh' h)).tsum_eq
theorem S2_val {σ : ℝ} (h : 0 < σ) : S2 σ = 2 / (cosh σ - 1) ^ 2 := (sum2 (one_lt_cosh' h)).tsum_eq

/-- Dirac 場のモード関数（定義、n = l + 1）：f_n = (Q_{n−1} + Q_n)/(2cosh(σ/2))、s_n = −n(Q_{n−1} − Q_n)/(2sinh(σ/2)) -/
noncomputable def fD (l : ℕ) (σ : ℝ) : ℝ := (Q l (cosh σ) + Q (l + 1) (cosh σ)) / (2 * cosh (σ / 2))
noncomputable def sD (l : ℕ) (σ : ℝ) : ℝ := -((l + 1) * (Q l (cosh σ) - Q (l + 1) (cosh σ))) / (2 * sinh (σ / 2))

theorem half (σ : ℝ) : cosh σ = 1 + 2 * sinh (σ / 2) ^ 2 ∧ sinh σ = 2 * sinh (σ / 2) * cosh (σ / 2) ∧ cosh (σ / 2) ^ 2 = 1 + sinh (σ / 2) ^ 2 := by
  have h1 := cosh_two_mul (σ / 2)
  have h2 := sinh_two_mul (σ / 2)
  have h3 := cosh_sq (σ / 2)
  rw [show 2 * (σ / 2) = σ by ring] at h1 h2
  exact ⟨by linarith, h2, by linarith⟩

/-- 定理（重・主）：AdS₂ の質量 n の Dirac 方程式。(∂ + ½tanh(σ/2))f_n = s_n、(∂ + ½coth(σ/2))s_n = n²f_n（n = l + 1） -/
theorem dirac_modes (l : ℕ) {σ : ℝ} (h : 0 < σ) :
    HasDerivAt (fD l) (sD l σ - 1 / 2 * (sinh (σ / 2) / cosh (σ / 2)) * fD l σ) σ ∧
    HasDerivAt (sD l) (((l : ℝ) + 1) ^ 2 * fD l σ - 1 / 2 * (cosh (σ / 2) / sinh (σ / 2)) * sD l σ) σ := by
  obtain ⟨e1, e2, e3⟩ := half σ
  have hs : 0 < sinh (σ / 2) := sinh_pos_iff.mpr (by linarith)
  have hc : 0 < cosh (σ / 2) := cosh_pos _
  obtain ⟨d0, d1⟩ := Q_deriv l (cosh σ) (one_lt_cosh' h)
  have hz := hasDerivAt_cosh σ
  have k0 := d0.comp σ hz
  have k1 := d1.comp σ hz
  have c2 : HasDerivAt (fun x => 2 * cosh (x / 2)) (sinh (σ / 2)) σ := by
    have := (((hasDerivAt_id σ).div_const 2).cosh).const_mul 2
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have s2 : HasDerivAt (fun x => 2 * sinh (x / 2)) (cosh (σ / 2)) σ := by
    have := (((hasDerivAt_id σ).div_const 2).sinh).const_mul 2
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hd : cosh σ ^ 2 - 1 = 4 * sinh (σ / 2) ^ 2 * cosh (σ / 2) ^ 2 := by rw [e1, e3]; ring
  constructor
  · refine ((k0.add k1).div c2 (by positivity)).congr_deriv ?_
    simp only [Pi.add_apply, Function.comp_apply]
    unfold sD fD Qd
    rw [hd, e2]
    generalize Q l (cosh σ) = A
    generalize Q (l + 1) (cosh σ) = B
    rw [e1]
    generalize sinh (σ / 2) = u at *
    generalize cosh (σ / 2) = c at *
    have hu := hs.ne'
    have hc' := hc.ne'
    field_simp
    have e4 : u ^ 2 = c ^ 2 - 1 := by linarith
    ring_nf
    simp only [show u ^ 3 = (c ^ 2 - 1) * u by rw [← e4]; ring, show u ^ 4 = (c ^ 2 - 1) ^ 2 by rw [← e4]; ring, show u ^ 5 = (c ^ 2 - 1) ^ 2 * u by rw [← e4]; ring, e4]
    ring
  · refine ((((k0.sub k1).const_mul ((l : ℝ) + 1)).neg).div s2 (by positivity)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply]
    unfold sD fD Qd
    rw [hd, e2]
    generalize Q l (cosh σ) = A
    generalize Q (l + 1) (cosh σ) = B
    rw [e1]
    generalize sinh (σ / 2) = u at *
    generalize cosh (σ / 2) = c at *
    have hu := hs.ne'
    have hc' := hc.ne'
    field_simp
    ring

/-- 定理（重）：Σ_n 2n·n²f_n = cosh(σ/2)/(2sinh⁴(σ/2)) -/
theorem dirac_sum {σ : ℝ} (h : 0 < σ) :
    HasSum (fun l : ℕ => 2 * ((l : ℝ) + 1) * (((l : ℝ) + 1) ^ 2 * fD l σ)) (cosh (σ / 2) / (2 * sinh (σ / 2) ^ 4)) := by
  have hz := one_lt_cosh' h
  obtain ⟨e1, e2, e3⟩ := half σ
  have hs : 0 < sinh (σ / 2) := sinh_pos_iff.mpr (by linarith)
  have hc : 0 < cosh (σ / 2) := cosh_pos _
  have t := (sum2 hz).add (sum1 hz)
  have hq := Q_nonneg hz
  have sa : Summable fun l : ℕ => ((l : ℝ) + 1) ^ 3 * Q l (cosh σ) := by
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (hq l)) (fun l => ?_) t.summable
    have : ((l : ℝ) + 1) ^ 3 ≤ (2 * (l : ℝ) + 1) * (l * (l + 1)) + (2 * l + 1) := by
      have : (0 : ℝ) ≤ (l : ℝ) ^ 3 := by positivity
      nlinarith
    calc ((l : ℝ) + 1) ^ 3 * Q l (cosh σ) ≤ ((2 * (l : ℝ) + 1) * (l * (l + 1)) + (2 * l + 1)) * Q l (cosh σ) := mul_le_mul_of_nonneg_right this (hq l)
      _ = _ := by ring
  have sb : Summable fun l : ℕ => (l : ℝ) ^ 3 * Q l (cosh σ) := by
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (hq l)) (fun l => ?_) sa
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) (by linarith) 3) (hq l)
  have sb' : HasSum (fun l : ℕ => ((l : ℝ) + 1) ^ 3 * Q (l + 1) (cosh σ)) (∑' l : ℕ, (l : ℝ) ^ 3 * Q l (cosh σ)) := by
    have := (hasSum_nat_add_iff' 1).mpr sb.hasSum
    simpa using this
  have e : ∑' l : ℕ, ((l : ℝ) + 1) ^ 3 * Q l (cosh σ) + ∑' l : ℕ, (l : ℝ) ^ 3 * Q l (cosh σ) = 2 / (cosh σ - 1) ^ 2 + 1 / (cosh σ - 1) := by
    rw [← tsum_add sa sb, ← t.tsum_eq]
    exact tsum_congr fun l => by ring
  have r := ((sa.hasSum.add sb').div_const (cosh (σ / 2)))
  rw [e] at r
  convert r using 1
  · funext l; unfold fD; field_simp; ring
  · rw [show cosh σ - 1 = 2 * sinh (σ / 2) ^ 2 by rw [e1]; ring]
    have := hs.ne'
    rw [div_add_div _ _ (by positivity) (by positivity), div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (8 * sinh (σ / 2) ^ 6 * cosh (σ / 2) ^ 0) * e3

/-! ### 2. 引く項の積分 -/

/-- 引く項（定義）：∫ds s⁻²·(…)·e^{−σ²/4s − m²s} -/
noncomputable def subD (ν σ m : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * dker ν σ s * wt σ m s
noncomputable def subG (ν σ m : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * ker2 ν σ s * wt σ m s
noncomputable def subK (ν σ m : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * ker ν σ s * wt σ m s
/-- S² の 1 形式の核の跡 2K₀ − 2κs の、第 2 項の分（m²A_iA^i から、定義） -/
noncomputable def subL (σ m : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * (s * (1 + q2 (-1) 0 σ s)) * wt σ m s
/-- ベクトル場の跡の核 − スカラー場 2 個の核（4 次まで、定義）：2 次元の 1 形式の核の跡は 2(1 + κs/3 + …) − 2κs（κ の Euler 数の項） -/
noncomputable def kerV (σ s : ℝ) : ℝ := 2 * ker 0 σ s + 2 * s * (q2 1 0 0 s - q2 (-1) 0 σ s)
noncomputable def subV (σ m : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * kerV σ s * wt σ m s

theorem lin3 {σ : ℝ} (hσ : 0 < σ) (a b c : ℝ) {g : ℝ → ℝ} (hg : ∀ s, 0 < s → s⁻¹ ^ 2 * g s = a * s⁻¹ ^ 2 + b * s⁻¹ ^ 3 + c * s⁻¹ ^ 4) :
    Tendsto (fun m => ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * g s * wt σ m s) (𝓝[>] 0) (𝓝 (a * (4 / σ ^ 2) + b * (16 / σ ^ 4) + c * (128 / σ ^ 6))) := by
  have e : ∀ m, ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * g s * wt σ m s = a * J 0 σ m + b * J 1 σ m + c * J 2 σ m := fun m => by
    have i0 := (J_int 0 hσ m).const_mul a
    have i1 := (J_int 1 hσ m).const_mul b
    have i2 := (J_int 2 hσ m).const_mul c
    have i01 : Integrable (fun s => a * (s⁻¹ ^ (0 + 2) * wt σ m s) + b * (s⁻¹ ^ (1 + 2) * wt σ m s)) (volume.restrict (Ioi 0)) := i0.add i1
    unfold J
    rw [← integral_mul_left, ← integral_mul_left, ← integral_mul_left, ← integral_add i0 i1, ← integral_add i01 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hg s hs]; ring
  simp only [e]
  have t := (((J_lim 0 hσ).const_mul a).add ((J_lim 1 hσ).const_mul b)).add ((J_lim 2 hσ).const_mul c)
  convert t using 2
  have := hσ.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

theorem lin_trace {σ : ℝ} (hσ : 0 < σ) (p q a : ℝ) {g : ℝ → ℝ} (hg : ∀ s, 0 < s → s⁻¹ ^ 2 * g s = p + q * s⁻¹ + a * s⁻¹ ^ 2) :
    Tendsto (fun m => m ^ 2 * ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * g s * wt σ m s) (𝓝[>] 0) (𝓝 p) := by
  have hm : Tendsto (fun m : ℝ => m ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun m : ℝ => m ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t := (((edge0 hσ).2.const_mul p).add ((edge1 hσ).2.const_mul q)).add ((hm.mul (J_lim 0 hσ)).const_mul a)
  rw [mul_one, mul_zero, add_zero, zero_mul, mul_zero, add_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm0
  have i0 := ((edge0 hσ).1 m hm0).const_mul p
  have i1 := ((edge1 hσ).1 m hm0).const_mul q
  have i2 := (J_int 0 hσ m).const_mul a
  have i01 : Integrable (fun s => p * wt σ m s + q * (s⁻¹ * wt σ m s)) (volume.restrict (Ioi 0)) := i0.add i1
  have e : ∫ s in Ioi (0 : ℝ), s⁻¹ ^ 2 * g s * wt σ m s = p * (∫ s in Ioi (0 : ℝ), wt σ m s) + q * (∫ s in Ioi (0 : ℝ), s⁻¹ * wt σ m s) + a * J 0 σ m := by
    unfold J
    rw [← integral_mul_left, ← integral_mul_left, ← integral_mul_left, ← integral_add i0 i1, ← integral_add i01 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hg s hs]; ring
  rw [e]; ring

theorem subD0_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (subD 0 σ) (𝓝[>] 0) (𝓝 (16 / σ ^ 4 - 8 / (3 * σ ^ 2) + 23 / 90)) := by
  have t := lin3 hσ ((σ ^ 2 - 10) / 30) (-(7 * σ ^ 4 - 120 * σ ^ 2 + 1440) / 1440) (σ ^ 2 * (3 * σ ^ 4 - 40 * σ ^ 2 + 480) / 1920) (g := dker 0 σ)
    (fun s hs => by unfold dker dE q2 q4; have := hs.ne'; field_simp; ring)
  convert t using 2
  have := hσ.ne'; field_simp; ring

theorem subD1_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (subD 1 σ) (𝓝[>] 0) (𝓝 (16 / σ ^ 4 - 2 / (3 * σ ^ 2) - 7 / 90)) := by
  have t := lin3 hσ (-(7 * σ ^ 2 - 40) / 240) (-(29 * σ ^ 4 - 240 * σ ^ 2 + 2880) / 2880) (σ ^ 2 * (3 * σ ^ 4 - 40 * σ ^ 2 + 480) / 1920) (g := dker 1 σ)
    (fun s hs => by unfold dker dE q2 q4; have := hs.ne'; field_simp; ring)
  convert t using 2
  have := hσ.ne'; field_simp; ring

theorem subG_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (subG 0 σ) (𝓝[>] 0) (𝓝 (4 / σ ^ 2 - 1 / 3)) := by
  have t := lin3 hσ (1 - σ ^ 2 / 12) 0 0 (g := ker2 0 σ) (fun s hs => by unfold ker2 q2; have := hs.ne'; field_simp; ring)
  convert t using 2
  have := hσ.ne'; field_simp; ring

theorem subK0_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun m => m ^ 2 * subK 0 σ m) (𝓝[>] 0) (𝓝 (1 / 45)) :=
  lin_trace hσ (1 / 45) (σ ^ 2 / 180) (1 - σ ^ 2 / 12 + σ ^ 4 / 160) (fun s hs => by unfold ker q2 q4; have := hs.ne'; field_simp; ring)

theorem subK1_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun m => m ^ 2 * subK 1 σ m) (𝓝[>] 0) (𝓝 (-11 / 180)) :=
  lin_trace hσ (-11 / 180) (-11 * σ ^ 2 / 720) (1 - σ ^ 2 / 12 + σ ^ 4 / 160) (fun s hs => by unfold ker q2 q4; have := hs.ne'; field_simp; ring)

theorem subL_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun m => m ^ 2 * subL σ m) (𝓝[>] 0) (𝓝 (-1 / 3)) :=
  lin_trace hσ (-1 / 3) (1 - σ ^ 2 / 12) 0 (g := fun s => s * (1 + q2 (-1) 0 σ s)) (fun s hs => by unfold q2; have := hs.ne'; field_simp; ring)

theorem subV_lim {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun m => m ^ 2 * subV σ m) (𝓝[>] 0) (𝓝 (62 / 45)) :=
  lin_trace hσ (62 / 45) (8 * σ ^ 2 / 45) (2 - σ ^ 2 / 6 + σ ^ 4 / 80) (fun s hs => by unfold kerV ker q2 q4; have := hs.ne'; field_simp; ring)

/-! ### 3. 三つの場 -/

/-- スカラー場の A（σ、m を残したもの、定義） -/
noncomputable def aS (σ m : ℝ) : ℝ := 1 / 2 * (-2 * S2 σ + subD 0 σ m) - 1 / 6 * (2 * S1 σ - subG 0 σ m)
/-- Dirac 場の A（定義） -/
noncomputable def aD (σ m : ℝ) : ℝ := 2 * (2 * (∑' l : ℕ, 2 * ((l : ℝ) + 1) * (((l : ℝ) + 1) ^ 2 * fD l σ)) - subD 1 σ m)
/-- ゲージ場の A（定義） -/
noncomputable def aV (σ m : ℝ) : ℝ := -2 * S2 σ + subD 0 σ m - m ^ 2 * subL σ m
/-- 跡 2A + 2B（定義）。質量 0 のモードの和の跡は 0 とし（定義。ゲージ場では F = 0 の調和 1 形式を除く）、引く項の m²⟨φ²⟩ などが残る -/
noncomputable def tS (σ m : ℝ) : ℝ := m ^ 2 * subK 0 σ m
noncomputable def tD (σ m : ℝ) : ℝ := -4 * (m ^ 2 * subK 1 σ m)
noncomputable def tV (σ m : ℝ) : ℝ := m ^ 2 * subV σ m

theorem inv_expand {σ : ℝ} (h : 0 < σ) : 0 < 1 + σ ^ 2 / 12 + v σ * σ ^ 4 ∧ cosh σ - 1 = σ ^ 2 / 2 * (1 + σ ^ 2 / 12 + v σ * σ ^ 4) := by
  have e := cosh_v h.ne'
  have h1 : 0 < cosh σ - 1 := by linarith [one_lt_cosh' h]
  rw [e] at h1
  exact ⟨(pos_iff_pos_of_mul_pos h1).mp (by positivity), e⟩

theorem hσ0 : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

/-- 補題（重）：16/σ⁴ − 8/(3σ²) + 23/90 − 4/(cosh σ − 1)² → 1/90 -/
theorem lim_sq : Tendsto (fun σ : ℝ => -2 * S2 σ + (16 / σ ^ 4 - 8 / (3 * σ ^ 2) + 23 / 90)) (𝓝[>] 0) (𝓝 (1 / 90)) := by
  have hw := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hσ0.pow 2).div_const 12)).add (v_lim.mul (hσ0.pow 4))
  have hr := (((tendsto_const_nhds (x := (1 / 144 : ℝ))).add (v_lim.const_mul 2)).add ((hσ0.pow 2).mul (v_lim.div_const 6))).add ((v_lim.pow 2).mul (hσ0.pow 4))
  have h := ((((hr.const_mul 16).sub_const (4 / 9)).sub (((hσ0.pow 2).mul hr).const_mul (8 / 3))).add ((hw.pow 2).const_mul (23 / 90))).div (hw.pow 2) (by norm_num)
  have e : (16 * (1 / 144 + 2 * (1 / 360) + 0 ^ 2 * (1 / 360 / 6) + (1 / 360) ^ 2 * 0 ^ 4) - 4 / 9 - 8 / 3 * (0 ^ 2 * (1 / 144 + 2 * (1 / 360) + 0 ^ 2 * (1 / 360 / 6) + (1 / 360) ^ 2 * 0 ^ 4))
      + 23 / 90 * (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) ^ 2) / (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) ^ 2 = (1 / 90 : ℝ) := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  obtain ⟨p, e2⟩ := inv_expand hσ
  rw [S2_val hσ, e2]
  simp only [Pi.div_apply]
  have h1 := (show (0 : ℝ) < σ from hσ).ne'
  have h2 := p.ne'
  rw [div_eq_iff (pow_ne_zero 2 h2)]
  generalize hW : 1 + σ ^ 2 / 12 + v σ * σ ^ 4 = W at h2
  field_simp
  rw [← hW]
  ring

/-- 補題（中）：2/(cosh σ − 1) − 4/σ² + 1/3 → 0 -/
theorem lim_one : Tendsto (fun σ : ℝ => 2 * S1 σ - (4 / σ ^ 2 - 1 / 3)) (𝓝[>] 0) (𝓝 0) := by
  have hw := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hσ0.pow 2).div_const 12)).add (v_lim.mul (hσ0.pow 4))
  have h := ((hσ0.pow 2).mul (((v_lim.const_mul (-4)).add_const (1 / 36)).add ((v_lim.mul (hσ0.pow 2)).div_const 3))).div hw (by norm_num)
  have e : (0 ^ 2 * (-4 * (1 / 360) + 1 / 36 + 1 / 360 * 0 ^ 2 / 3)) / (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) = (0 : ℝ) := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  obtain ⟨p, e2⟩ := inv_expand hσ
  rw [S1_val hσ, e2]
  simp only [Pi.div_apply]
  have h1 := (show (0 : ℝ) < σ from hσ).ne'
  have h2 := p.ne'
  rw [div_eq_iff h2]
  generalize hW : 1 + σ ^ 2 / 12 + v σ * σ ^ 4 = W at h2
  field_simp
  rw [← hW]
  ring

/-- 補題（重）：cosh(σ/2)/sinh⁴(σ/2) − (16/σ⁴ − 2/(3σ²) − 7/90) → 11/360 -/
theorem lim_dirac : Tendsto (fun σ : ℝ => 2 * (∑' l : ℕ, 2 * ((l : ℝ) + 1) * (((l : ℝ) + 1) ^ 2 * fD l σ)) - (16 / σ ^ 4 - 2 / (3 * σ ^ 2) - 7 / 90))
    (𝓝[>] 0) (𝓝 (11 / 360)) := by
  have hhalf : Tendsto (fun σ : ℝ => σ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hσ0.div_const 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ using half_pos (show (0 : ℝ) < σ from hσ)
  have hv2 := v_lim.comp hhalf
  have hw := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hσ0.pow 2).div_const 12)).add (v_lim.mul (hσ0.pow 4))
  have hr := (((tendsto_const_nhds (x := (1 / 144 : ℝ))).add (v_lim.const_mul 2)).add ((hσ0.pow 2).mul (v_lim.div_const 6))).add ((v_lim.pow 2).mul (hσ0.pow 4))
  have h := (((((hv2.mul (hσ0.pow 2)).div_const 8).const_add (1 / 24 + 1 / 9)).sub (hr.const_mul 16)).add (((hσ0.pow 2).mul hr).const_mul (2 / 3))
    |>.add ((hw.pow 2).const_mul (7 / 90))).div (hw.pow 2) (by norm_num)
  have e : ((1 / 24 + 1 / 9 + 1 / 360 * 0 ^ 2 / 8 - 16 * (1 / 144 + 2 * (1 / 360) + 0 ^ 2 * (1 / 360 / 6) + (1 / 360) ^ 2 * 0 ^ 4)
      + 2 / 3 * (0 ^ 2 * (1 / 144 + 2 * (1 / 360) + 0 ^ 2 * (1 / 360 / 6) + (1 / 360) ^ 2 * 0 ^ 4))
      + 7 / 90 * (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) ^ 2)) / (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) ^ 2 = (11 / 360 : ℝ) := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (0 : ℝ) < σ := hσ
  obtain ⟨p, e2⟩ := inv_expand hσ'
  obtain ⟨-, e3⟩ := inv_expand (half_pos hσ')
  obtain ⟨k1, -, -⟩ := half σ
  have k2 : sinh (σ / 2) ^ 2 = σ ^ 2 / 4 * (1 + σ ^ 2 / 12 + v σ * σ ^ 4) := by linarith
  have k4 : sinh (σ / 2) ^ 4 = (σ ^ 2 / 4 * (1 + σ ^ 2 / 12 + v σ * σ ^ 4)) ^ 2 := by rw [← k2]; ring
  have k3 : cosh (σ / 2) = 1 + (σ / 2) ^ 2 / 2 * (1 + (σ / 2) ^ 2 / 12 + v (σ / 2) * (σ / 2) ^ 4) := by linarith
  rw [(dirac_sum hσ').tsum_eq, k4, k3]
  simp only [Pi.div_apply, Function.comp_apply]
  have h1 := hσ'.ne'
  have h2 := p.ne'
  rw [div_eq_iff (pow_ne_zero 2 h2)]
  generalize v (σ / 2) = v2
  generalize hW : 1 + σ ^ 2 / 12 + v σ * σ ^ 4 = W at h2
  field_simp
  rw [← hW]
  ring

/-- 定理（重・主）：三つの場の A と跡。m → +0、σ → +0 の順の極限は、スカラー (1/180, 1/45)、Dirac (11/180, 11/45)、ゲージ場 (62/180, 62/45)。
    だから 2B = 跡 − 2A = 2A で、T^μ_ν = (α/180)δ^μ_ν（単位 ħ/(16π²ℓ⁴)）、α = 1, 11, 62 -/
theorem three_fields :
    ((∃ R : ℝ → ℝ, (∀ σ, 0 < σ → Tendsto (aS σ) (𝓝[>] 0) (𝓝 (R σ))) ∧ Tendsto R (𝓝[>] 0) (𝓝 (1 / 180))) ∧
      ∀ σ, 0 < σ → Tendsto (tS σ) (𝓝[>] 0) (𝓝 (4 * (1 / 180)))) ∧
    ((∃ R : ℝ → ℝ, (∀ σ, 0 < σ → Tendsto (aD σ) (𝓝[>] 0) (𝓝 (R σ))) ∧ Tendsto R (𝓝[>] 0) (𝓝 (11 / 180))) ∧
      ∀ σ, 0 < σ → Tendsto (tD σ) (𝓝[>] 0) (𝓝 (4 * (11 / 180)))) ∧
    ((∃ R : ℝ → ℝ, (∀ σ, 0 < σ → Tendsto (aV σ) (𝓝[>] 0) (𝓝 (R σ))) ∧ Tendsto R (𝓝[>] 0) (𝓝 (62 / 180))) ∧
      ∀ σ, 0 < σ → Tendsto (tV σ) (𝓝[>] 0) (𝓝 (4 * (62 / 180)))) := by
  refine ⟨⟨⟨_, fun σ hσ => (((subD0_lim hσ).const_add (-2 * S2 σ)).const_mul (1 / 2)).sub (((subG_lim hσ).const_sub (2 * S1 σ)).const_mul (1 / 6)), ?_⟩, fun σ hσ => ?_⟩,
    ⟨⟨_, fun σ hσ => ((subD1_lim hσ).const_sub (2 * (∑' l : ℕ, 2 * ((l : ℝ) + 1) * (((l : ℝ) + 1) ^ 2 * fD l σ)))).const_mul 2, ?_⟩, fun σ hσ => ?_⟩,
    ⟨⟨_, fun σ hσ => ((subD0_lim hσ).const_add (-2 * S2 σ)).sub (subL_lim hσ), ?_⟩, fun σ hσ => ?_⟩⟩
  · have := (lim_sq.const_mul (1 / 2)).sub (lim_one.const_mul (1 / 6))
    rwa [show (1 / 2 * (1 / 90) - 1 / 6 * 0 : ℝ) = 1 / 180 by norm_num] at this
  · rw [show (4 * (1 / 180) : ℝ) = 1 / 45 by norm_num]; exact subK0_lim hσ
  · have := lim_dirac.const_mul 2
    rwa [show (2 * (11 / 360) : ℝ) = 11 / 180 by norm_num] at this
  · have := (subK1_lim hσ).const_mul (-4)
    rwa [show (-4 * (-11 / 180) : ℝ) = 4 * (11 / 180) by norm_num] at this
  · have := lim_sq.sub_const (-1 / 3)
    rwa [show (1 / 90 - -1 / 3 : ℝ) = 62 / 180 by norm_num] at this
  · rw [show (4 * (62 / 180) : ℝ) = 62 / 45 by norm_num]; exact subV_lim hσ

end CFT.NeckStress
