/-
  XV.13 の部品（C1）：首の上の W の量子の生成。

  首（r = ℓ, W = 0、計量 ℓ²(−dt² + cos²t dx²)、共形時間 η）では、W の小さな揺れ e^{ikx}f(η) は
    f″ = (−k² + sech²η) f
  をみたす（`neck_force` は U の W についての力とその一次の係数）。k > 0 について次を示す（`neck_bogoliubov`）。
  * η → −∞ で e^{−ikη} に近づく解 f が、すべての実数 η で存在する。
  * η → +∞ では αe^{−ikη} + βe^{ikη} に近づき、|α|² − |β|² = 1、
      |β|² = cosh²(√3π/2)/sinh²(πk)。
  * はじめの真空で、あとの粒子の数の作用素の期待値にあたる係数は |β|² である（`number_created`）。
  範囲：W の揺れの 2 次まで（重力の揺れは止める）。k は一つずつ、cos kx と sin kx の実モードについて扱う
  （e^{ikx} で書けば b_k = αa_k + β̄a†_{−k} と、k と −k の対になる）。`number_created` は真空の成分の係数で、内積は使っていない。
-/
import CFT.Quantum.NeckSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxHeartbeats 1000000

namespace CFT.NeckB -- 再++++

open Filter Topology CFT.NeckS

/-! ### 解 -/

/-- w(η) = e^{2η}/(1 + e^{2η})（定義） -/
noncomputable def Wd (η : ℝ) : ℝ := Real.exp (2 * η) / (1 + Real.exp (2 * η))

theorem Wd_pos (η : ℝ) : 0 < Wd η := by unfold Wd; positivity
theorem Wd_lt (η : ℝ) : Wd η < 1 := by
  unfold Wd
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (2 * η)]
theorem Wd_abs (η : ℝ) : |Wd η| < 1 := by rw [abs_of_pos (Wd_pos η)]; exact Wd_lt η

theorem Wd_zero : Wd 0 = 1 / 2 := by unfold Wd; norm_num

theorem Wd_d (η : ℝ) : HasDerivAt Wd (2 * Wd η * (1 - Wd η)) η := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * η)) η := by
    have := ((hasDerivAt_id' η).const_mul 2).exp
    refine this.congr_deriv ?_
    ring
  have h0 : 1 + Real.exp (2 * η) ≠ 0 := by positivity
  refine (h1.div (h1.const_add 1) h0).congr_deriv ?_
  unfold Wd
  field_simp
  ring

theorem sech (η : ℝ) : 1 / Real.cosh η ^ 2 = 4 * Wd η * (1 - Wd η) := by
  have h : Real.exp (2 * η) = Real.exp η * Real.exp η := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-η) = (Real.exp η)⁻¹ := Real.exp_neg η
  have h3 := Real.exp_pos η
  have h4 : 1 + Real.exp η * Real.exp η ≠ 0 := by positivity
  unfold Wd
  rw [Real.cosh_eq, h, h2]
  field_simp
  ring

/-- 解と、その微分（定義） -/
noncomputable def f (κ : ℂ) (η : ℝ) : ℂ := Complex.exp (κ * η) * F0 κ (Wd η)
noncomputable def g (κ : ℂ) (η : ℝ) : ℂ :=
  Complex.exp (κ * η) * (κ * F0 κ (Wd η) + 2 * Wd η * (1 - Wd η) * F1 κ (Wd η))

theorem or_d (x : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp

theorem ex_d (κ : ℂ) (η : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (κ * s)) (κ * Complex.exp (κ * η)) η := by
  refine (((or_d η).const_mul κ).cexp).congr_deriv ?_
  ring

theorem f_d {κ : ℂ} (hκ : 0 ≤ κ.re) (η : ℝ) : HasDerivAt (f κ) (g κ η) η := by
  have h := (F0_d hκ (Wd_abs η)).scomp η (Wd_d η)
  refine ((ex_d κ η).mul h).congr_deriv ?_
  unfold g
  simp only [Function.comp, Complex.real_smul]
  push_cast
  ring

theorem g_d {κ : ℂ} (hκ : 0 ≤ κ.re) (η : ℝ) :
    HasDerivAt (g κ) ((κ ^ 2 + ((1 / Real.cosh η ^ 2 : ℝ) : ℂ)) * f κ η) η := by
  have h0 := (F0_d hκ (Wd_abs η)).scomp η (Wd_d η)
  have h1 := (F1_d hκ (Wd_abs η)).scomp η (Wd_d η)
  have hw := (Wd_d η).ofReal_comp
  have hh := hyper hκ (Wd_abs η)
  have hp : HasDerivAt (fun s => 2 * (Wd s : ℂ) * (1 - Wd s)) (2 * (1 - 2 * Wd η) * ((2 * Wd η * (1 - Wd η) : ℝ) : ℂ)) η := by
    refine ((hw.const_mul 2).mul (hw.const_sub 1)).congr_deriv ?_
    ring
  refine ((ex_d κ η).mul ((h0.const_mul κ).add (hp.mul h1))).congr_deriv ?_
  rw [sech]
  unfold f
  simp only [Function.comp, Complex.real_smul]
  push_cast
  linear_combination (4 * (Wd η : ℂ) * (1 - Wd η) * Complex.exp (κ * η)) * hh

theorem f_zero (κ : ℂ) : f κ 0 = A κ := by unfold f A; rw [Wd_zero]; simp
theorem g_zero (κ : ℂ) : g κ 0 = B κ := by
  unfold g B
  rw [Wd_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  push_cast
  ring

/-! ### 端での形 -/

theorem Wd_lim : Tendsto Wd atBot (𝓝 0) := by
  have h : Tendsto (fun η : ℝ => Real.exp (2 * η)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
  have := h.div (h.const_add 1) (by norm_num)
  simpa [Wd] using this

theorem F0_lim {κ : ℂ} (hκ : 0 ≤ κ.re) : Tendsto (fun η => F0 κ (Wd η)) atBot (𝓝 1) := by
  have h := (F0_d hκ (w := 0) (by simp)).continuousAt.tendsto.comp Wd_lim
  have e : F0 κ 0 = 1 := by unfold F0; rw [S_zero]; rfl
  rw [e] at h
  exact h

theorem H_lim {κ : ℂ} (hκ : 0 ≤ κ.re) :
    Tendsto (fun η => κ * F0 κ (Wd η) + 2 * Wd η * (1 - Wd η) * F1 κ (Wd η)) atBot (𝓝 κ) := by
  have h1 := (F1_d hκ (w := 0) (by simp)).continuousAt.tendsto.comp Wd_lim
  have hw := (Complex.continuous_ofReal.tendsto 0).comp Wd_lim
  have := ((F0_lim hκ).const_mul κ).add (((hw.const_mul 2).mul (hw.const_sub 1)).mul h1)
  simpa [Function.comp_def] using this

theorem ex_norm (k η : ℝ) : ‖Complex.exp (-(Complex.I * k) * η)‖ = 1 := by
  rw [show -(Complex.I * k) * (η : ℂ) = ((-(k * η) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ke (k : ℝ) : 0 ≤ (-(Complex.I * k) : ℂ).re := by simp

theorem small {u v : ℝ → ℂ} {l : Filter ℝ} (hu : ∀ η, ‖u η‖ = 1) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun η => u η * v η) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
  refine hv.congr fun η => ?_
  rw [norm_mul, hu, one_mul]

theorem f_bot (k : ℝ) : Tendsto (fun η => f (-(Complex.I * k)) η - Complex.exp (-(Complex.I * k) * η)) atBot (𝓝 0) := by
  have h := small (ex_norm k) (by simpa using (F0_lim (ke k)).sub_const 1)
  refine h.congr fun η => ?_
  unfold f; ring

theorem g_bot (k : ℝ) : Tendsto (fun η => g (-(Complex.I * k)) η - -(Complex.I * k) * Complex.exp (-(Complex.I * k) * η))
    atBot (𝓝 0) := by
  have h := small (ex_norm k) (by simpa using (H_lim (ke k)).sub_const (-(Complex.I * k)))
  refine h.congr fun η => ?_
  unfold g; ring

/-! ### Wronskian -/

open ComplexConjugate

theorem conj_d {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (h : HasDerivAt u u' x) : HasDerivAt (fun s => conj (u s)) (conj u') x :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := u x)).comp_hasDerivAt x h

/-- 同じ方程式の解の Wronskian は一定 -/
theorem wron {V u u1 v v1 : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u1 x) x) (hu1 : ∀ x, HasDerivAt u1 (V x * u x) x)
    (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (V x * v x) x) (x y : ℝ) :
    u x * v1 x - u1 x * v x = u y * v1 y - u1 y * v y := by
  have h : ∀ x, HasDerivAt (fun s => u s * v1 s - u1 s * v s) 0 x := fun x => by
    refine (((hu x).mul (hv1 x)).sub ((hu1 x).mul (hv x))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) x y

/-- ポテンシャル（定義） -/
noncomputable def Vn (k η : ℝ) : ℂ := ((-k ^ 2 + 1 / Real.cosh η ^ 2 : ℝ) : ℂ)

theorem Vn_eq (k η : ℝ) : (-(Complex.I * k)) ^ 2 + ((1 / Real.cosh η ^ 2 : ℝ) : ℂ) = Vn k η := by
  unfold Vn
  push_cast
  linear_combination (k : ℂ) ^ 2 * Complex.I_sq

theorem Vn_even (k η : ℝ) : Vn k (-η) = Vn k η := by unfold Vn; rw [Real.cosh_neg]

theorem Vn_conj (k η : ℝ) : conj (Vn k η) = Vn k η := Complex.conj_ofReal _

theorem fd (k η : ℝ) : HasDerivAt (f (-(Complex.I * k))) (g (-(Complex.I * k)) η) η := f_d (ke k) η
theorem gd (k η : ℝ) : HasDerivAt (g (-(Complex.I * k))) (Vn k η * f (-(Complex.I * k)) η) η := by
  rw [← Vn_eq]; exact g_d (ke k) η

theorem fcd (k η : ℝ) : HasDerivAt (fun s => conj (f (-(Complex.I * k)) s)) (conj (g (-(Complex.I * k)) η)) η := conj_d (fd k η)
theorem gcd' (k η : ℝ) : HasDerivAt (fun s => conj (g (-(Complex.I * k)) s)) (Vn k η * conj (f (-(Complex.I * k)) η)) η := by
  have := conj_d (gd k η)
  rwa [map_mul, Vn_conj] at this

/-- η → −∞ の形から決まる Wronskian の値 -/
theorem wron_value (k : ℝ) : conj (A (-(Complex.I * k))) * B (-(Complex.I * k)) - conj (B (-(Complex.I * k))) * A (-(Complex.I * k))
    = -(2 * Complex.I * k) := by
  have h0 := wron (V := Vn k) (fcd k) (gcd' k) (fd k) (gd k)
  have lim : Tendsto (fun η => conj (f (-(Complex.I * k)) η) * g (-(Complex.I * k)) η
      - conj (g (-(Complex.I * k)) η) * f (-(Complex.I * k)) η) atBot (𝓝 (-(2 * Complex.I * k))) := by
    have a := F0_lim (ke k)
    have b := H_lim (ke k)
    have ca := (Complex.continuous_conj.tendsto _).comp a
    have cb := (Complex.continuous_conj.tendsto _).comp b
    have h := (ca.mul b).sub (cb.mul a)
    have e : conj (1 : ℂ) * -(Complex.I * k) - conj (-(Complex.I * k)) * 1 = -(2 * Complex.I * k) := by
      simp only [map_one, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [e] at h
    refine h.congr fun η => ?_
    have hn : conj (Complex.exp (-(Complex.I * k) * η)) * Complex.exp (-(Complex.I * k) * η) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ex_norm]; norm_num
    simp only [Function.comp, f, g, map_mul]
    linear_combination (-(conj (F0 (-(Complex.I * k)) (Wd η)) * (-(Complex.I * k) * F0 (-(Complex.I * k)) (Wd η)
      + 2 * Wd η * (1 - Wd η) * F1 (-(Complex.I * k)) (Wd η))
      - conj (-(Complex.I * k) * F0 (-(Complex.I * k)) (Wd η) + 2 * Wd η * (1 - Wd η) * F1 (-(Complex.I * k)) (Wd η))
        * F0 (-(Complex.I * k)) (Wd η))) * hn
  have c : ∀ η, conj (f (-(Complex.I * k)) η) * g (-(Complex.I * k)) η - conj (g (-(Complex.I * k)) η) * f (-(Complex.I * k)) η
      = conj (A (-(Complex.I * k))) * B (-(Complex.I * k)) - conj (B (-(Complex.I * k))) * A (-(Complex.I * k)) := fun η => by
    have := h0 η 0
    beta_reduce at this
    rwa [f_zero, g_zero] at this
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun η => (c η).symm) lim

/-! ### |A B|² の値 -/

theorem gam_one {k : ℝ} (hk : k ≠ 0) : ‖Complex.Gamma (-(Complex.I * k) + 1)‖ ^ 2 = Real.pi * k / Real.sinh (Real.pi * k) := by
  have hz : (Complex.I * k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have e1 : conj (Complex.Gamma (-(Complex.I * k) + 1)) = Complex.I * k * Complex.Gamma (Complex.I * k) := by
    rw [← Complex.Gamma_conj, ← Complex.Gamma_add_one _ hz]
    congr 1
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]; ring
  have e2 := Complex.Gamma_mul_Gamma_one_sub (Complex.I * k)
  have e3 : Complex.sin (Real.pi * (Complex.I * k)) = Real.sinh (Real.pi * k) * Complex.I := by
    rw [show (Real.pi : ℂ) * (Complex.I * k) = ((Real.pi * k : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.sin_mul_I,
      Complex.ofReal_sinh]
  have hs : (Real.sinh (Real.pi * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hk))
  have : ((‖Complex.Gamma (-(Complex.I * k) + 1)‖ ^ 2 : ℝ) : ℂ) = ((Real.pi * k / Real.sinh (Real.pi * k) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, e1]
    rw [show (1 : ℂ) - Complex.I * k = -(Complex.I * k) + 1 by ring, e3] at e2
    calc _ = Complex.I * k * (Complex.Gamma (Complex.I * k) * Complex.Gamma (-(Complex.I * k) + 1)) := by ring
      _ = _ := by
        rw [e2]
        push_cast at hs ⊢
        have := Complex.I_ne_zero
        field_simp <;> ring
  exact_mod_cast this

theorem gam_half (y : ℝ) : ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  have e1 : conj (Complex.Gamma (1 / 2 + y * Complex.I)) = Complex.Gamma (1 - (1 / 2 + y * Complex.I)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h2]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have e2 := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * Complex.I)
  have e3 : Complex.sin (Real.pi * (1 / 2 + y * Complex.I)) = Real.cosh (Real.pi * y) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + y * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I + Real.pi / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have : ((‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 : ℝ) : ℂ) = ((Real.pi / Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, e1, e2, e3]
    push_cast; rfl
  exact_mod_cast this

theorem cosh_prod (a b : ℝ) : Real.cosh (a - b) * Real.cosh (a + b) = Real.sinh b ^ 2 + Real.cosh a ^ 2 := by
  rw [Real.cosh_sub, Real.cosh_add]
  have h1 := Real.cosh_sq a
  have h2 := Real.cosh_sq b
  linear_combination (Real.cosh a ^ 2) * h2 + (Real.sinh b ^ 2) * h1

/-- |A B|² = k²(1 + cosh²(πμ)/sinh²(πk)) -/
theorem AB_norm {k : ℝ} (hk : k ≠ 0) : ‖A (-(Complex.I * k)) * B (-(Complex.I * k))‖ ^ 2
    = k ^ 2 * (1 + Real.cosh (Real.pi * mu) ^ 2 / Real.sinh (Real.pi * k) ^ 2) := by
  have hs : Real.sinh (Real.pi * k) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hk)
  have h1 := gam_one hk
  have h2 := gam_half (mu - k)
  have h3 := gam_half (-(mu + k))
  rw [mul_neg, Real.cosh_neg] at h3
  have hpi := Real.pi_ne_zero
  have c1 := (Real.cosh_pos (Real.pi * (mu - k))).ne'
  have c2 := (Real.cosh_pos (Real.pi * (mu + k))).ne'
  have hc := cosh_prod (Real.pi * mu) (Real.pi * k)
  rw [← mul_sub, ← mul_add] at hc
  rw [center_product (ke k), show -(Complex.I * k) + 1 / 2 + mu * Complex.I = 1 / 2 + ((mu - k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(Complex.I * k) + 1 / 2 - mu * Complex.I = 1 / 2 + ((-(mu + k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_div, norm_mul, norm_pow, div_pow, mul_pow, h2, h3, h1]
  have : (Real.pi * k / Real.sinh (Real.pi * k)) ^ 2 / (Real.pi / Real.cosh (Real.pi * (mu - k)) * (Real.pi / Real.cosh (Real.pi * (mu + k))))
      = k ^ 2 * (Real.cosh (Real.pi * (mu - k)) * Real.cosh (Real.pi * (mu + k))) / Real.sinh (Real.pi * k) ^ 2 := by
    field_simp
    ring
  rw [this, hc]
  field_simp <;> ring

/-! ### まとめ -/

/-- 二つの解が 0 で値も微分も一致すれば、いつも一致する -/
theorem unique_sol {V u u1 a a1 b b1 : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u1 x) x) (hu1 : ∀ x, HasDerivAt u1 (V x * u x) x)
    (ha : ∀ x, HasDerivAt a (a1 x) x) (ha1 : ∀ x, HasDerivAt a1 (V x * a x) x)
    (hb : ∀ x, HasDerivAt b (b1 x) x) (hb1 : ∀ x, HasDerivAt b1 (V x * b x) x)
    (h0 : u 0 = 0) (h1 : u1 0 = 0) (hW : a 0 * b1 0 - a1 0 * b 0 ≠ 0) (x : ℝ) : u x = 0 := by
  have e1 := wron hu hu1 ha ha1 x 0
  have e2 := wron hu hu1 hb hb1 x 0
  have e3 := wron ha ha1 hb hb1 x 0
  rw [h0, h1, zero_mul, zero_mul, sub_zero] at e1 e2
  refine (mul_eq_zero.mp ?_).resolve_right hW
  rw [← e3]
  linear_combination a x * e2 - b x * e1

/-- XV.13 の部品（C1）：首の上の W の揺れの、厳密な散乱と量子の生成 -/
theorem neck_bogoliubov {k : ℝ} (hk : 0 < k) : ∃ (u u1 : ℝ → ℂ) (α β : ℂ),
    (∀ η, HasDerivAt u (u1 η) η) ∧ (∀ η, HasDerivAt u1 (((-k ^ 2 + 1 / Real.cosh η ^ 2 : ℝ) : ℂ) * u η) η) ∧
    Tendsto (fun η => u η - Complex.exp (-(Complex.I * k) * η)) atBot (𝓝 0) ∧
    Tendsto (fun η => u1 η - -(Complex.I * k) * Complex.exp (-(Complex.I * k) * η)) atBot (𝓝 0) ∧
    Tendsto (fun η => u η - (α * Complex.exp (-(Complex.I * k) * η) + β * Complex.exp (Complex.I * k * η))) atTop (𝓝 0) ∧
    ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧ ‖β‖ ^ 2 = Real.cosh (√3 * Real.pi / 2) ^ 2 / Real.sinh (Real.pi * k) ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = -(Complex.I * k) := ⟨_, rfl⟩
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hkk : (k : ℂ) * (k : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hkc
  have hW := wron_value k
  have hN := AB_norm hk.ne'
  rw [← hκ] at hW hN
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (conj (A κ) * B κ).re := ⟨_, rfl⟩
  have hZ : conj (A κ) * B κ = R - Complex.I * k := by
    have h2 : conj (conj (A κ) * B κ) = conj (B κ) * A κ := by rw [map_mul, Complex.conj_conj, mul_comm]
    have h3 := Complex.add_conj (conj (A κ) * B κ)
    rw [h2, ← hR] at h3
    push_cast at h3
    linear_combination (1 / 2 : ℂ) * hW + (1 / 2 : ℂ) * h3
  have hZ' : conj (B κ) * A κ = R + Complex.I * k := by linear_combination hZ - hW
  have hR2 : R ^ 2 + k ^ 2 = ‖A κ * B κ‖ ^ 2 := by
    have h4 : ((‖A κ * B κ‖ ^ 2 : ℝ) : ℂ) = ((R ^ 2 + k ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_mul]
      push_cast
      linear_combination (conj (B κ) * A κ) * hZ + (R - Complex.I * k) * hZ' - (k : ℂ) ^ 2 * Complex.I_sq
    exact_mod_cast h4.symm
  obtain ⟨α, hα⟩ : ∃ α, α = Complex.I * A κ * B κ / k := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -(Complex.I * R / k) := ⟨_, rfl⟩
  have nα : ‖α‖ ^ 2 = ‖A κ * B κ‖ ^ 2 / k ^ 2 := by
    rw [hα, norm_div, mul_assoc, norm_mul Complex.I, Complex.norm_I, one_mul, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nβ : ‖β‖ ^ 2 = R ^ 2 / k ^ 2 := by
    rw [hβ, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, div_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
  have f1 : ∀ x, HasDerivAt (f κ) (g κ x) x := fun x => by rw [hκ]; exact fd k x
  have f2 : ∀ x, HasDerivAt (g κ) (Vn k x * f κ x) x := fun x => by rw [hκ]; exact gd k x
  have r1 : ∀ x, HasDerivAt (fun s => f κ (-s)) (-g κ (-x)) x := fun x => by
    have := (f1 (-x)).scomp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using this
  have r2 : ∀ x, HasDerivAt (fun s => -g κ (-s)) (Vn k x * f κ (-x)) x := fun x => by
    have := ((f2 (-x)).scomp x (hasDerivAt_neg x)).neg
    rw [Vn_even] at this
    simpa [Function.comp_def] using this
  have c1 : ∀ x, HasDerivAt (fun s => conj (f κ (-s))) (conj (-g κ (-x))) x := fun x => conj_d (r1 x)
  have c2 : ∀ x, HasDerivAt (fun s => conj (-g κ (-s))) (Vn k x * conj (f κ (-x))) x := fun x => by
    have := conj_d (r2 x)
    rwa [map_mul, Vn_conj] at this
  have eq : ∀ x, f κ x - (α * conj (f κ (-x)) + β * f κ (-x)) = 0 := by
    refine unique_sol (V := Vn k) (u1 := fun x => g κ x - (α * conj (-g κ (-x)) + β * -g κ (-x)))
      (a := fun s => conj (f κ (-s))) (a1 := fun s => conj (-g κ (-s))) (b := fun s => f κ (-s))
      (b1 := fun s => -g κ (-s))
      (fun x => (f1 x).sub (((c1 x).const_mul α).add ((r1 x).const_mul β)))
      (fun x => ((f2 x).sub (((c2 x).const_mul α).add ((r2 x).const_mul β))).congr_deriv (by ring)) c1 c2 r1 r2 ?_ ?_ ?_
    · beta_reduce
      rw [neg_zero, hκ, f_zero, ← hκ, hα, hβ]
      linear_combination (-(Complex.I * A κ / k)) * hZ + A κ * Complex.I_sq + (Complex.I ^ 2 * A κ) * hkk
    · beta_reduce
      rw [neg_zero, hκ, g_zero, ← hκ, hα, hβ, map_neg]
      linear_combination (Complex.I * B κ / k) * hZ' + B κ * Complex.I_sq + (Complex.I ^ 2 * B κ) * hkk
    · beta_reduce
      rw [neg_zero, hκ, f_zero, g_zero, ← hκ, map_neg]
      intro h
      have : (2 * Complex.I * k : ℂ) = 0 := by linear_combination h + hW
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hkc this
  refine ⟨f κ, g κ, α, β, f1, f2, by rw [hκ]; exact f_bot k, by rw [hκ]; exact g_bot k, ?_, ?_, ?_⟩
  · have h := (f_bot k).comp tendsto_neg_atTop_atBot
    have hc := (Complex.continuous_conj.tendsto 0).comp h
    rw [map_zero] at hc
    have := (hc.const_mul α).add (h.const_mul β)
    rw [mul_zero, mul_zero, add_zero] at this
    refine this.congr fun η => ?_
    have e1 : conj (Complex.exp (-(Complex.I * k) * ((-η : ℝ) : ℂ))) = Complex.exp (-(Complex.I * k) * η) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    have e2 : Complex.exp (-(Complex.I * k) * ((-η : ℝ) : ℂ)) = Complex.exp (Complex.I * k * η) := by
      congr 1; push_cast; ring
    simp only [Function.comp, map_sub]
    rw [e1, e2, ← hκ]
    linear_combination (-1 : ℂ) * eq η
  · rw [nα, nβ, ← hR2]
    field_simp
  · have e : Real.pi * mu = √3 * Real.pi / 2 := by unfold mu; ring
    have h5 : R ^ 2 = k ^ 2 * (Real.cosh (Real.pi * mu) ^ 2 / Real.sinh (Real.pi * k) ^ 2) := by
      linear_combination hR2 + hN
    rw [nβ, h5, e, mul_div_cancel_left₀ _ hk2]

/-! ### 量子の数と、首の上の方程式 -/

/-- あとの消滅演算子 b = αa + β̄a†、b† = ᾱa† + βa について、[b, b†] = 1 で、はじめの真空 v の上では
    b†b v = |β|² v + ᾱβ̄ a†a†v。真空の成分の係数が |β|² -/
theorem number_created {V : Type*} [AddCommGroup V] [Module ℂ V] (a ad : Module.End ℂ V) (hc : a * ad = ad * a + 1) (v : V)
    (hv : a v = 0) {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) :
    (α • a + conj β • ad) * (conj α • ad + β • a) = (conj α • ad + β • a) * (α • a + conj β • ad) + 1 ∧
    ((conj α • ad + β • a) * (α • a + conj β • ad)) v = ((‖β‖ ^ 2 : ℝ) : ℂ) • v + (conj α * conj β) • ad (ad v) := by
  have h1 : α * conj α - β * conj β = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  have h2 : ((‖β‖ ^ 2 : ℝ) : ℂ) = β * conj β := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : a (ad v) = v := by
    have := LinearMap.congr_fun hc v
    simpa [hv] using this
  constructor
  · have key : (α • a + conj β • ad) * (conj α • ad + β • a)
        = (conj α • ad + β • a) * (α • a + conj β • ad) + (α * conj α - β * conj β) • (1 : Module.End ℂ V) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc]
      module
    rw [key, h1, one_smul]
  · rw [h2]
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hv, h3, smul_zero, zero_add]
    module

/-- 首の上の U = Λ²(1 − W²)²/2 の W についての力は 2Λ²W(1 − W²) で、W = 0 のまわりの一次の係数は 2Λ²。
    運動項 P²/(4ℓ²) + ℓ²W′² とあわせると、一次の方程式は W_ηη = W″ + (Λ/ℓ)²W、Λ = ℓ sech η -/
theorem neck_force (Λ : ℝ) : (∀ W, HasDerivAt (fun W => Λ ^ 2 * (1 - W ^ 2) ^ 2 / 2) (-(2 * Λ ^ 2 * W * (1 - W ^ 2))) W) ∧
    HasDerivAt (fun W => 2 * Λ ^ 2 * W * (1 - W ^ 2)) (2 * Λ ^ 2) 0 := by
  constructor
  · intro W
    have h : HasDerivAt (fun W : ℝ => 1 - W ^ 2) (-(2 * W)) W := by simpa using (hasDerivAt_pow 2 W).const_sub 1
    refine (((h.pow 2).const_mul (Λ ^ 2)).div_const 2).congr_deriv ?_
    push_cast
    ring
  · have h : HasDerivAt (fun W : ℝ => 1 - W ^ 2) (-(2 * 0)) 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
    refine (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Λ ^ 2)).mul h).congr_deriv ?_
    ring

end CFT.NeckB
