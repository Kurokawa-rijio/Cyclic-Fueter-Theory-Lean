import CFT.Quantum.NeckModes
import CFT.Quantum.VectorStressCap

/-!
# 首 AdS₂ × S² の上の共形場の量子応力（V.7-N の部品）

不変な真空では T^μ_ν = diag(A, A, B, B)（前の二つが AdS₂、後の二つが S²）。単位は ħ/(16π²ℓ⁴)。
* モードの和：S² の水準 l（Dirac 場では n）ごとの AdS₂ の場の 2 点関数（`NeckModes.Q`）を、AdS₂ の方向に測地距離 σ だけ離して足す。
* 引く項：質量 m の場の熱核の短距離の展開を、計量の微分の数で 4 次まで取ったもの（σ も 1 と数える、定義）。AdS₂（曲率 κ = −1）と S²（κ = +1）の
  熱核の展開は、同じ熱方程式の解（`heat_orders`）。質量 0 のモードの和から質量 m の引く項を引き、m → +0、σ → +0 の順に極限を取る。
* 場：最小結合と同じ共形結合のスカラー場（R = 0）、Dirac 場（ν = 1）、自由なゲージ場（質量 m のベクトル場 − 最小結合のスカラー場 1 個）。
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.NeckStress

open CFT.NeckModes

/-! ### 1. 熱核の展開 -/

/-- 平らな熱核（4π をのぞく、定義） -/
noncomputable def E (σ s : ℝ) : ℝ := s⁻¹ * exp (-(σ ^ 2 / (4 * s)))
/-- 2 次の係数（定義）。κ は 2 次元の曲率、ν = 0 はスカラー、ν = 1 はスピノル -/
noncomputable def q2 (κ ν σ s : ℝ) : ℝ := κ * (σ ^ 2 + (4 - 6 * ν) * s) / 12
/-- 4 次の係数（定義） -/
noncomputable def q4 (κ ν σ s : ℝ) : ℝ := κ ^ 2 * (σ ^ 4 / 160 + (8 - 15 * ν) / 240 * σ ^ 2 * s + (15 * ν ^ 2 - 25 * ν + 8) / 120 * s ^ 2)

/-- 補題（中）：E·p の σ についての微分 -/
theorem E_dσ {p : ℝ → ℝ} {p' σ s : ℝ} (hs : s ≠ 0) (hp : HasDerivAt p p' σ) :
    HasDerivAt (fun x => E x s * p x) (E σ s * (p' - σ / (2 * s) * p σ)) σ := by
  have h1 : HasDerivAt (fun x => E x s) (E σ s * (-(σ / (2 * s)))) σ := by
    have h := ((((hasDerivAt_id σ).pow 2).div_const (4 * s)).neg.exp).const_mul s⁻¹
    refine h.congr_deriv ?_
    unfold E
    simp only [id_eq]
    push_cast
    field_simp
    ring
  exact (h1.mul hp).congr_deriv (by ring)

/-- 補題（中）：E·p の s についての微分 -/
theorem E_ds {p : ℝ → ℝ} {p' σ s : ℝ} (hs : s ≠ 0) (hp : HasDerivAt p p' s) :
    HasDerivAt (fun x => E σ x * p x) (E σ s * (p' + (-1 / s + σ ^ 2 / (4 * s ^ 2)) * p s)) s := by
  have h1 : HasDerivAt (fun x => E σ x) (E σ s * (-1 / s + σ ^ 2 / (4 * s ^ 2))) s := by
    have h2 : HasDerivAt (fun x => -(σ ^ 2 / (4 * x))) (σ ^ 2 / (4 * s ^ 2)) s := by
      have := (((hasDerivAt_id s).const_mul 4).inv (mul_ne_zero four_ne_zero hs)).const_mul (-σ ^ 2)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [id_eq]; rw [div_eq_mul_inv]; ring
      · simp only [id_eq]; field_simp; ring
    refine ((hasDerivAt_inv hs).mul h2.exp).congr_deriv ?_
    unfold E
    field_simp
    ring
  exact (h1.mul hp).congr_deriv (by ring)

set_option maxHeartbeats 2000000 in
/-- 定理（重・主）：熱方程式 ∂_sK = K″ + (√κ cot √κσ)K′ − V K を、次数ごとにみたす。√κ cot √κσ = 1/σ − κσ/3 − κ²σ³/45 − …、
    V = ν(κ/2 + (κ/4)tan²(√κσ/2)) = ν(κ/2 + κ²σ²/16 + …)（κ = −1 では coth σ、V = −½ + ¼tanh²(σ/2)）。
    K = E(1 + q₂ + q₄)、E は平らな核 -/
theorem heat_orders (κ ν : ℝ) {σ s : ℝ} (hσ : σ ≠ 0) (hs : s ≠ 0) :
    deriv (fun x => E σ x) s = deriv (deriv fun x => E x s) σ + σ⁻¹ * deriv (fun x => E x s) σ ∧
    deriv (fun x => E σ x * q2 κ ν σ x) s = deriv (deriv fun x => E x s * q2 κ ν x s) σ + σ⁻¹ * deriv (fun x => E x s * q2 κ ν x s) σ
      + (-(κ * σ / 3) * deriv (fun x => E x s) σ - ν * κ / 2 * E σ s) ∧
    deriv (fun x => E σ x * q4 κ ν σ x) s = deriv (deriv fun x => E x s * q4 κ ν x s) σ + σ⁻¹ * deriv (fun x => E x s * q4 κ ν x s) σ
      + (-(κ * σ / 3) * deriv (fun x => E x s * q2 κ ν x s) σ - ν * κ / 2 * (E σ s * q2 κ ν σ s)
        + (-(κ ^ 2 * σ ^ 3 / 45) * deriv (fun x => E x s) σ - ν * κ ^ 2 * σ ^ 2 / 16 * E σ s)) := by
  -- 一般の多項式 p についての式
  have gσ : ∀ (p p' p'' : ℝ → ℝ), (∀ x, HasDerivAt p (p' x) x) → (∀ x, HasDerivAt p' (p'' x) x) → ∀ x,
      deriv (fun x => E x s * p x) x = E x s * (p' x - x / (2 * s) * p x) ∧
      deriv (deriv fun x => E x s * p x) x = E x s * ((p'' x - (1 / (2 * s) * p x + x / (2 * s) * p' x)) - x / (2 * s) * (p' x - x / (2 * s) * p x)) := by
    intro p p' p'' h1 h2 x
    have e : (deriv fun x => E x s * p x) = fun x => E x s * (p' x - x / (2 * s) * p x) := funext fun x => (E_dσ hs (h1 x)).deriv
    refine ⟨(E_dσ hs (h1 x)).deriv, ?_⟩
    rw [e]
    have d : HasDerivAt (fun x => p' x - x / (2 * s) * p x) (p'' x - (1 / (2 * s) * p x + x / (2 * s) * p' x)) x :=
      (h2 x).sub (((hasDerivAt_id x).div_const (2 * s)).mul (h1 x))
    exact (E_dσ hs d).deriv
  have g0 := gσ (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun x => hasDerivAt_const x 1) (fun x => hasDerivAt_const x 0) σ
  have g2 := gσ (fun x => q2 κ ν x s) (fun x => κ * x / 6) (fun _ => κ / 6)
    (fun x => by
      have := ((((hasDerivAt_id x).pow 2).add_const ((4 - 6 * ν) * s)).const_mul κ).div_const 12
      refine this.congr_deriv ?_
      simp only [id_eq]; push_cast; ring)
    (fun x => (((hasDerivAt_id x).const_mul κ).div_const 6).congr_deriv (by ring)) σ
  have g4 := gσ (fun x => q4 κ ν x s) (fun x => κ ^ 2 * (x ^ 3 / 40 + (8 - 15 * ν) / 120 * x * s)) (fun x => κ ^ 2 * (3 * x ^ 2 / 40 + (8 - 15 * ν) / 120 * s))
    (fun x => by
      have := (((((hasDerivAt_id x).pow 4).div_const 160).add ((((hasDerivAt_id x).pow 2).const_mul ((8 - 15 * ν) / 240)).mul_const s)).add_const
        ((15 * ν ^ 2 - 25 * ν + 8) / 120 * s ^ 2)).const_mul (κ ^ 2)
      refine this.congr_deriv ?_
      simp only [id_eq]; push_cast; ring)
    (fun x => by
      have := ((((hasDerivAt_id x).pow 3).div_const 40).add (((hasDerivAt_id x).const_mul ((8 - 15 * ν) / 120)).mul_const s)).const_mul (κ ^ 2)
      refine this.congr_deriv ?_
      simp only [id_eq]; push_cast; ring) σ
  simp only [mul_one] at g0
  have t0 := (E_ds (σ := σ) hs (hasDerivAt_const s (1 : ℝ))).deriv
  simp only [mul_one] at t0
  have t2 := (E_ds (σ := σ) hs (p := fun x => q2 κ ν σ x) (p' := κ * (4 - 6 * ν) / 12) (by
    have := ((((hasDerivAt_id s).const_mul (4 - 6 * ν)).const_add (σ ^ 2)).const_mul κ).div_const 12
    refine this.congr_deriv (by ring))).deriv
  have t4 := (E_ds (σ := σ) hs (p := fun x => q4 κ ν σ x) (p' := κ ^ 2 * ((8 - 15 * ν) / 240 * σ ^ 2 + (15 * ν ^ 2 - 25 * ν + 8) / 60 * s)) (by
    have := ((((hasDerivAt_id s).const_mul ((8 - 15 * ν) / 240 * σ ^ 2)).const_add (σ ^ 4 / 160)).add
      (((hasDerivAt_id s).pow 2).const_mul ((15 * ν ^ 2 - 25 * ν + 8) / 120))).const_mul (κ ^ 2)
    refine this.congr_deriv ?_
    simp only [id_eq]; push_cast; ring)).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [t0, g0.2, g0.1]; field_simp; ring
  · rw [t2, g2.2, g2.1, g0.1]; unfold q2; field_simp; ring
  · rw [t4, g4.2, g4.1, g2.1, g0.1]; unfold q4 q2; field_simp; ring

/-! ### 2. 引く項 -/

/-- 質量 m の重み（定義） -/
noncomputable def wt (σ m s : ℝ) : ℝ := exp (-(σ ^ 2 / (4 * s)) - m ^ 2 * s)

/-- 4 次までの熱核の積 K_AdS₂(σ, s)·K_S²(0, s)（(4πs)² と平らな指数をのぞく、定義） -/
noncomputable def ker (ν σ s : ℝ) : ℝ := 1 + (q2 (-1) ν σ s + q2 1 ν 0 s) + (q4 (-1) ν σ s + q2 (-1) ν σ s * q2 1 ν 0 s + q4 1 ν 0 s)
/-- 2 次まで（定義） -/
noncomputable def ker2 (ν σ s : ℝ) : ℝ := 1 + (q2 (-1) ν σ s + q2 1 ν 0 s)

/-- ∂_s(E p) = E·dE p の形（定義） -/
noncomputable def dE (σ s p' p : ℝ) : ℝ := p' + (-1 / s + σ ^ 2 / (4 * s ^ 2)) * p

/-- 4 次までの K_S²(0, s)·∂_sK_AdS₂(σ, s)（定義）。∂_sK は、熱方程式で、K に AdS₂ の □（Dirac 場では −D̸²）をかけたもの -/
noncomputable def dker (ν σ s : ℝ) : ℝ :=
  dE σ s 0 1 + (dE σ s (-(4 - 6 * ν) / 12) (q2 (-1) ν σ s) + q2 1 ν 0 s * dE σ s 0 1)
    + (dE σ s ((8 - 15 * ν) / 240 * σ ^ 2 + (15 * ν ^ 2 - 25 * ν + 8) / 60 * s) (q4 (-1) ν σ s)
      + q2 1 ν 0 s * dE σ s (-(4 - 6 * ν) / 12) (q2 (-1) ν σ s) + q4 1 ν 0 s * dE σ s 0 1)

/-- 補題（中）：`dker` の中の微分は `heat_orders` の ∂_s と同じ -/
theorem dker_deriv (ν : ℝ) {σ s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x => E σ x) (E σ s * dE σ s 0 1) s ∧
    HasDerivAt (fun x => E σ x * q2 (-1) ν σ x) (E σ s * dE σ s (-(4 - 6 * ν) / 12) (q2 (-1) ν σ s)) s ∧
    HasDerivAt (fun x => E σ x * q4 (-1) ν σ x) (E σ s * dE σ s ((8 - 15 * ν) / 240 * σ ^ 2 + (15 * ν ^ 2 - 25 * ν + 8) / 60 * s) (q4 (-1) ν σ s)) s := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one, dE] using E_ds (σ := σ) hs (hasDerivAt_const s (1 : ℝ))
  · refine E_ds (σ := σ) hs (p := fun x => q2 (-1) ν σ x) ?_
    have := ((((hasDerivAt_id s).const_mul (4 - 6 * ν)).const_add (σ ^ 2)).const_mul (-1)).div_const 12
    exact this.congr_deriv (by ring)
  · refine E_ds (σ := σ) hs (p := fun x => q4 (-1) ν σ x) ?_
    have := ((((hasDerivAt_id s).const_mul ((8 - 15 * ν) / 240 * σ ^ 2)).const_add (σ ^ 4 / 160)).add
      (((hasDerivAt_id s).pow 2).const_mul ((15 * ν ^ 2 - 25 * ν + 8) / 120))).const_mul ((-1 : ℝ) ^ 2)
    refine this.congr_deriv ?_
    simp only [id_eq]; push_cast; ring

/-! ### 3. 積分 -/

/-- 補題（中）：∫₀^∞ s^{−k−2} e^{−b/s} ds = k!/b^{k+1} -/
theorem J_val (k : ℕ) {b : ℝ} (hb : 0 < b) : IntegrableOn (fun s : ℝ => s⁻¹ ^ (k + 2) * exp (-(b / s))) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), s⁻¹ ^ (k + 2) * exp (-(b / s)) = k.factorial / b ^ (k + 1) := by
  let g : ℝ → ℝ := fun y => y ^ k * exp (-(b * y))
  have hv : ∫ y in Ioi (0 : ℝ), g y = k.factorial / b ^ (k + 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := b) (by positivity) hb
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
    have e : ∫ y in Ioi (0 : ℝ), g y = ∫ y in Ioi (0 : ℝ), y ^ (k : ℝ) * exp (-(b * y)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp only [g, rpow_natCast]
    rw [e, h, one_div, inv_rpow hb.le, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    ring
  have hi : IntegrableOn g (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at hv
    have : (0 : ℝ) < k.factorial / b ^ (k + 1) := by positivity
    linarith
  have ptw : ∀ s ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) • g (s ^ (-1 : ℝ)) = s⁻¹ ^ (k + 2) * exp (-(b / s)) := fun s hs => by
    have hs0 : (0 : ℝ) < s := hs
    have e1 : s ^ ((-1 : ℝ) - 1) = s⁻¹ ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by push_cast; ring, rpow_neg hs0.le, rpow_natCast, inv_pow]
    rw [e1, rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul]
    simp only [g]
    rw [div_eq_mul_inv]; ring
  constructor
  · have := (integrableOn_Ioi_comp_rpow_iff g (p := (-1 : ℝ)) (by norm_num)).mpr hi
    exact this.congr_fun ptw measurableSet_Ioi
  · rw [← hv, ← integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)]
    exact (setIntegral_congr_fun measurableSet_Ioi ptw).symm

/-- 引く項の基本の積分（定義） -/
noncomputable def J (k : ℕ) (σ m : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s⁻¹ ^ (k + 2) * wt σ m s

theorem wt_pos (σ m s : ℝ) : 0 < wt σ m s := exp_pos _

theorem wt_le {σ m s : ℝ} (hs : 0 < s) : wt σ m s ≤ exp (-(σ ^ 2 / 4 / s)) := by
  unfold wt
  refine exp_le_exp.mpr ?_
  have : σ ^ 2 / (4 * s) = σ ^ 2 / 4 / s := by rw [div_div]
  nlinarith [mul_nonneg (sq_nonneg m) hs.le]

theorem wt_meas (σ m : ℝ) : Measurable (wt σ m) := by unfold wt; fun_prop

theorem J_int (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (m : ℝ) : IntegrableOn (fun s => s⁻¹ ^ (k + 2) * wt σ m s) (Ioi 0) := by
  refine Integrable.mono' (J_val k (b := σ ^ 2 / 4) (by positivity)).1 ((measurable_inv.pow_const _).mul (wt_meas σ m)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
  have hs0 : (0 : ℝ) < s := hs
  have h0 : 0 < s⁻¹ ^ (k + 2) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos h0 (wt_pos σ m s))]
  exact mul_le_mul_of_nonneg_left (wt_le hs0) h0.le

/-- 補題（中）：m → 0 で J_k → k!(4/σ²)^{k+1} -/
theorem J_lim (k : ℕ) {σ : ℝ} (hσ : 0 < σ) : Tendsto (J k σ) (𝓝[>] 0) (𝓝 (k.factorial / (σ ^ 2 / 4) ^ (k + 1))) := by
  rw [← (J_val k (b := σ ^ 2 / 4) (by positivity)).2]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => s⁻¹ ^ (k + 2) * exp (-(σ ^ 2 / 4 / s)))
    (Eventually.of_forall fun m => ((measurable_inv.pow_const _).mul (wt_meas σ m)).aestronglyMeasurable) (Eventually.of_forall fun m => ?_)
    (J_val k (by positivity)).1 (Eventually.of_forall fun s => ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    have hs0 : (0 : ℝ) < s := hs
    have h0 : 0 < s⁻¹ ^ (k + 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos h0 (wt_pos σ m s))]
    exact mul_le_mul_of_nonneg_left (wt_le hs0) h0.le
  · have hc : Continuous fun m : ℝ => s⁻¹ ^ (k + 2) * wt σ m s := by unfold wt; fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : s⁻¹ ^ (k + 2) * wt σ 0 s = s⁻¹ ^ (k + 2) * exp (-(σ ^ 2 / 4 / s)) := by
      unfold wt; congr 2; rw [div_div]; ring
    rwa [e] at h

/-- 補題（中）：m²∫₀^∞ wt ds → 1、m²∫₀^∞ s⁻¹ wt ds → 0 -/
theorem edge0 {σ : ℝ} (hσ : 0 < σ) : (∀ m, 0 < m → IntegrableOn (wt σ m) (Ioi 0)) ∧
    Tendsto (fun m => m ^ 2 * ∫ s in Ioi (0 : ℝ), wt σ m s) (𝓝[>] 0) (𝓝 1) := by
  have hexp : ∀ m : ℝ, 0 < m → IntegrableOn (fun s : ℝ => exp (-(m ^ 2 * s))) (Ioi 0) := fun m hm => by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 (b := m ^ 2) (by positivity)
  have hle : ∀ m s : ℝ, 0 < s → wt σ m s ≤ exp (-(m ^ 2 * s)) := fun m s hs => by
    unfold wt; refine exp_le_exp.mpr ?_
    have : 0 ≤ σ ^ 2 / (4 * s) := by positivity
    linarith
  have hint : ∀ m, 0 < m → IntegrableOn (wt σ m) (Ioi 0) := fun m hm => by
    refine Integrable.mono' (hexp m hm) (wt_meas σ m).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (wt_pos σ m s)]
    exact hle m s hs
  refine ⟨hint, ?_⟩
  -- s = y/m²
  have hsub : ∀ m : ℝ, 0 < m → m ^ 2 * ∫ s in Ioi (0 : ℝ), wt σ m s = ∫ y in Ioi (0 : ℝ), exp (-(m ^ 2 * (σ ^ 2 / 4) / y) - y) := fun m hm => by
    have hm2 : 0 < m ^ 2 := by positivity
    have h := integral_comp_mul_left_Ioi (fun y => exp (-(m ^ 2 * (σ ^ 2 / 4) / y) - y)) 0 hm2
    rw [mul_zero, smul_eq_mul] at h
    rw [← mul_inv_cancel_left₀ hm2.ne' (∫ y in Ioi (0 : ℝ), exp (-(m ^ 2 * (σ ^ 2 / 4) / y) - y)), ← h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    unfold wt
    congr 2
    field_simp
    ring
  have h1 : (∫ y in Ioi (0 : ℝ), exp (-y)) = 1 := by simpa using integral_exp_neg_Ioi 0
  rw [← h1]
  refine (tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ)) (F := fun m y => exp (-(m ^ 2 * (σ ^ 2 / 4) / y) - y)) (fun y => exp (-y))
    (Eventually.of_forall fun m => (by fun_prop : Measurable fun y : ℝ => exp (-(m ^ 2 * (σ ^ 2 / 4) / y) - y)).aestronglyMeasurable)
    (Eventually.of_forall fun m => ?_) (by simpa using hexp 1 one_pos) ?_).congr' ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    have : 0 ≤ m ^ 2 * (σ ^ 2 / 4) / y := by positivity
    linarith
  · refine Eventually.of_forall fun y => ?_
    have hc : Continuous fun m : ℝ => exp (-(m ^ 2 * (σ ^ 2 / 4) / y) - y) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with m hm using (hsub m hm).symm

theorem edge1 {σ : ℝ} (hσ : 0 < σ) : (∀ m, 0 < m → IntegrableOn (fun s => s⁻¹ * wt σ m s) (Ioi 0)) ∧
    Tendsto (fun m => m ^ 2 * ∫ s in Ioi (0 : ℝ), s⁻¹ * wt σ m s) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < σ ^ 2 / 4 := by positivity
  -- s⁻¹ e^{−b/s} ≤ b^{−1/2} s^{−1/2}
  have key : ∀ m s : ℝ, 0 < s → s⁻¹ * wt σ m s ≤ 2 / σ * (s ^ (-(1 / 2) : ℝ) * exp (-(m ^ 2 * s))) := fun m s hs => by
    have h1 : wt σ m s = exp (-(σ ^ 2 / 4 / s)) * exp (-(m ^ 2 * s)) := by unfold wt; rw [← exp_add, div_div]; congr 1
    set y := √(σ ^ 2 / 4 / s) with hy
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hy2 : y ^ 2 = σ ^ 2 / 4 / s := Real.sq_sqrt (by positivity)
    have h2 : y * exp (-(σ ^ 2 / 4 / s)) ≤ 1 := by
      rw [← hy2, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      have := Real.add_one_le_exp (y ^ 2)
      nlinarith [sq_nonneg (y - 1 / 2)]
    have h3 : y = σ / 2 * s ^ (-(1 / 2) : ℝ) := by
      rw [hy, Real.sqrt_div' _ hs.le, rpow_neg hs.le, ← Real.sqrt_eq_rpow, show σ ^ 2 / 4 = (σ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity), div_eq_mul_inv]
    have h4 : s⁻¹ = s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) := by rw [← rpow_add hs, ← rpow_neg_one]; norm_num
    have h5 : 0 < s ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos hs _
    rw [h1, h4]
    have h6 : s ^ (-(1 / 2) : ℝ) * exp (-(σ ^ 2 / 4 / s)) ≤ 2 / σ := by
      rw [h3] at h2
      rw [le_div_iff₀ hσ]
      linarith
    calc s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) * (exp (-(σ ^ 2 / 4 / s)) * exp (-(m ^ 2 * s)))
        = (s ^ (-(1 / 2) : ℝ) * exp (-(σ ^ 2 / 4 / s))) * (s ^ (-(1 / 2) : ℝ) * exp (-(m ^ 2 * s))) := by ring
      _ ≤ 2 / σ * (s ^ (-(1 / 2) : ℝ) * exp (-(m ^ 2 * s))) := mul_le_mul_of_nonneg_right h6 (by positivity)
  have gv : ∀ m : ℝ, 0 < m → ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * exp (-(m ^ 2 * s)) = √π / m := fun m hm => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := m ^ 2) (by norm_num) (by positivity)
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.Gamma_one_half_eq] at h
    rw [h, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, Real.sqrt_sq hm.le]; ring
  have gi : ∀ m : ℝ, 0 < m → IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * exp (-(m ^ 2 * s))) (Ioi 0) := fun m hm => by
    by_contra hn
    have := gv m hm
    rw [integral_undef hn] at this
    have : 0 < √π / m := by positivity
    linarith
  have hint : ∀ m, 0 < m → IntegrableOn (fun s => s⁻¹ * wt σ m s) (Ioi 0) := fun m hm => by
    refine Integrable.mono' ((gi m hm).const_mul (2 / σ)) (measurable_inv.mul (wt_meas σ m)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    have hs0 : (0 : ℝ) < s := hs
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hs0) (wt_pos σ m s))]
    exact key m s hs0
  refine ⟨hint, ?_⟩
  have hz : Tendsto (fun m : ℝ => m * (2 / σ * √π)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun m : ℝ => m * (2 / σ * √π) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact mul_nonneg (sq_nonneg m) (setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (inv_pos.mpr hs).le (exp_pos _).le)
  · filter_upwards [self_mem_nhdsWithin] with m hm
    have hm0 : (0 : ℝ) < m := hm
    have h1 : ∫ s in Ioi (0 : ℝ), s⁻¹ * wt σ m s ≤ 2 / σ * (√π / m) := by
      rw [← gv m hm0, ← integral_mul_left]
      exact setIntegral_mono_on (hint m hm0) ((gi m hm0).const_mul _) measurableSet_Ioi fun s hs => key m s hs
    calc m ^ 2 * ∫ s in Ioi (0 : ℝ), s⁻¹ * wt σ m s ≤ m ^ 2 * (2 / σ * (√π / m)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg m)
      _ = m * (2 / σ * √π) := by field_simp; ring

end CFT.NeckStress
