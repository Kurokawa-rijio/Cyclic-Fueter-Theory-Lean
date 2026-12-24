/-
  XV.26：断面積が一定（r = r₀）の時間対称な初期データ。

  1. 計量 −dt² + A²dx² + R²dΩ² の拘束から W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)（′ は固有の長さの微分）を出す。
     運動量拘束は自動。発展方程式から R R_tt = −2ℓ²W′² ≤ 0。
  2. r₀ が時間がたっても一定なのは、首 W = 0、r₀ = ℓ だけ。
  3. r₀ ≠ ℓ では定数でない周期解がある。k = r₀/ℓ、k² − (1 − W²)² = (k + 1 − W²)(k − 1 + W²) を使い、
       k < 1：W = √(1 − k sin β)、β′ = (√2/r₀)√(1 − k sin β)
       k > 1：W = √(1 + k) sin β、β′ = √(k − 1 + (1 + k) sin²β)/(√2 r₀)
     と角度 β で表すと、β′ は 0 にならない周期関数なので、β は一周ごとに同じ長さだけ進む。
-/
import CFT.Quantum.ReducedFirstVariation
import CFT.Spherical.XV25XV26ValidRange
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.FundThmCalculus

namespace CFT.ConstantArea

set_option maxHeartbeats 3000000

open Real Set Filter Topology CFT.ReducedAction CFT.DAlembert CFT.XV2526

/-! ### 1. 角度の方程式 β′ = g(β)（g は正の周期関数）の解 -/

/-- 定理（重）：g が C¹ 級の正の T 周期関数なら、β′ = g(β)、β(0) = 0 の解が ℝ 全体にあり、
    ある P > 0 で β(t + P) = β(t) + T。解は C² 級 -/
theorem angle_flow {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h0 : ∀ y, 0 < g y) {T : ℝ} (hT : 0 < T)
    (hp : ∀ y, g (y + T) = g y) :
    ∃ (β : ℝ → ℝ) (P : ℝ), 0 < P ∧ β 0 = 0 ∧ (∀ t, HasDerivAt β (g (β t)) t) ∧
      (∀ t, β (t + P) = β t + T) ∧ ContDiff ℝ 2 β := by
  have hc : Continuous fun y => (g y)⁻¹ := hg.continuous.inv₀ fun y => (h0 y).ne'
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ → ℝ, G 0 = 0 ∧ ∀ y, HasDerivAt G (g y)⁻¹ y :=
    ⟨fun u => ∫ b in (0 : ℝ)..u, (g b)⁻¹, intervalIntegral.integral_same,
      fun y => (hc.integral_hasStrictDerivAt 0 y).hasDerivAt⟩
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  have hmono : StrictMono G := strictMono_of_deriv_pos fun y => by
    rw [(hG y).deriv]
    exact inv_pos.2 (h0 y)
  have hP : 0 < G T := by
    have := hmono hT
    rwa [hG0] at this
  have hshift : ∀ y, G (y + T) = G y + G T := by
    intro y
    have hd : ∀ y, HasDerivAt (fun y => G (y + T) - G y) 0 y := by
      intro y
      have h1 : HasDerivAt (fun y => G (y + T)) (g (y + T))⁻¹ y := (hG (y + T)).comp_add_const y T
      refine (h1.sub (hG y)).congr_deriv ?_
      rw [hp, sub_self]
    have h2 := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) y 0
    simp only [zero_add, hG0, sub_zero] at h2
    linarith
  have hn : ∀ n : ℕ, G (n * T) = n * G T ∧ G (-(n * T)) = -(n * G T) := by
    intro n
    induction n with
    | zero => simp [hG0]
    | succ n ih =>
      constructor
      · have h1 := hshift (n * T)
        rw [ih.1] at h1
        push_cast
        rw [add_mul, one_mul, h1]
        ring
      · have h1 := hshift (-((n + 1 : ℝ) * T))
        have e : -((n + 1 : ℝ) * T) + T = -(n * T) := by ring
        rw [e, ih.2] at h1
        push_cast
        linarith
  have htop : Tendsto G atTop atTop := tendsto_atTop_atTop_of_monotone hmono.monotone fun b => by
    obtain ⟨n, h⟩ := exists_nat_gt (b / G T)
    exact ⟨n * T, by rw [(hn n).1]; exact ((div_lt_iff₀ hP).1 h).le⟩
  have hbot : Tendsto G atBot atBot := tendsto_atBot_atBot_of_monotone hmono.monotone fun b => by
    obtain ⟨n, h⟩ := exists_nat_gt (-b / G T)
    have h2 := (div_lt_iff₀ hP).1 h
    exact ⟨-(n * T), by rw [(hn n).2]; linarith⟩
  have hsurj : Function.Surjective G := hGc.surjective htop hbot
  let e := hmono.orderIsoOfSurjective G hsurj
  have e1 : ∀ t, G (e.symm t) = t := fun t => e.apply_symm_apply t
  have hβ : ∀ t, HasDerivAt (fun t => e.symm t) (g (e.symm t)) t := by
    intro t
    have h := HasDerivAt.of_local_left_inverse (f := G) (g := fun t => e.symm t) (a := t)
      e.symm.continuous.continuousAt (hG (e.symm t)) (inv_ne_zero (h0 _).ne') (Eventually.of_forall e1)
    rwa [inv_inv] at h
  refine ⟨fun t => e.symm t, G T, hP, hmono.injective ?_, hβ, fun t => hmono.injective ?_, ?_⟩
  · show G (e.symm 0) = G 0
    rw [e1, hG0]
  · show G (e.symm (t + G T)) = G (e.symm t + T)
    rw [e1, hshift, e1]
  · have hd : (deriv fun t => e.symm t) = fun t => g (e.symm t) := funext fun t => (hβ t).deriv
    have hdiff : Differentiable ℝ fun t => e.symm t := fun t => (hβ t).differentiableAt
    have h1 : ContDiff ℝ 1 fun t => e.symm t := contDiff_one_iff_deriv.2 ⟨hdiff, by
      rw [hd]; exact hg.continuous.comp e.symm.continuous⟩
    rw [← one_add_one_eq_two]
    refine contDiff_succ_iff_deriv.2 ⟨hdiff, fun h => absurd h WithTop.one_ne_top, ?_⟩
    rw [hd]
    exact hg.comp h1

/-! ### 2. 定数でない周期解 -/

/-- 計算（中）：拘束の右辺の因数分解。(1 − ℓ²(1 − w²)²/r₀²)/(2ℓ²) = (k + 1 − w²)(k − 1 + w²)/(2r₀²)、k = r₀/ℓ -/
theorem rhs26_factor {r0 l : ℝ} (hr : r0 ≠ 0) (hl : l ≠ 0) (w : ℝ) :
    rhs26 r0 l w = (r0 / l + 1 - w ^ 2) * (r0 / l - 1 + w ^ 2) / (2 * r0 ^ 2) := by
  unfold rhs26
  field_simp
  ring

/-- 定理（重）：r₀ ≠ ℓ なら、拘束 W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²) に、定数でない C² 級の周期解がある -/
theorem periodic_profile {r0 l : ℝ} (hr : 0 < r0) (hl : 0 < l) (hne : r0 ≠ l) :
    ∃ (W : ℝ → ℝ) (P : ℝ), 0 < P ∧ ContDiff ℝ 2 W ∧ (∀ s, deriv W s ^ 2 = rhs26 r0 l (W s)) ∧
      Function.Periodic W P ∧ deriv W 0 ≠ 0 := by
  have hk : 0 < r0 / l := div_pos hr hl
  have hr' := hr.ne'
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := sqrt_pos.2 (by norm_num)
  have hF := rhs26_factor hr' hl.ne'
  rcases lt_or_gt_of_ne hne with h | h
  · -- k < 1
    have hk1 : r0 / l < 1 := (div_lt_one hl).2 h
    generalize r0 / l = k at hk hk1 hF
    have hq : ∀ y, 0 < 1 - k * sin y := by
      intro y
      have h1 : k * sin y ≤ k * 1 := mul_le_mul_of_nonneg_left (sin_le_one y) hk.le
      linarith
    have hS : ContDiff ℝ 2 fun y => √(1 - k * sin y) :=
      (contDiff_const.sub (contDiff_const.mul contDiff_sin)).sqrt fun y => (hq y).ne'
    obtain ⟨β, P, hP, hβ0, hβ, hβP, hβ2⟩ := angle_flow (g := fun y => √2 / r0 * √(1 - k * sin y))
      (contDiff_const.mul (hS.of_le (by norm_num))) (fun y => mul_pos (div_pos hs0 hr) (sqrt_pos.2 (hq y)))
      (T := 2 * π) (by positivity) (fun y => by beta_reduce; rw [sin_add_two_pi])
    have hd : ∀ t, HasDerivAt (fun t => √(1 - k * sin (β t))) (-(k * cos (β t)) * √2 / (2 * r0)) t := by
      intro t
      have h1 := (((hβ t).sin.const_mul k).const_sub 1).sqrt (hq (β t)).ne'
      refine h1.congr_deriv ?_
      have h2 := (sqrt_pos.2 (hq (β t))).ne'
      generalize √(1 - k * sin (β t)) = q at h2 ⊢
      field_simp
      ring
    refine ⟨fun t => √(1 - k * sin (β t)), P, hP, hS.comp hβ2, fun t => ?_, fun t => ?_, ?_⟩
    · rw [(hd t).deriv, hF, sq_sqrt (hq (β t)).le]
      have hc := sin_sq_add_cos_sq (β t)
      rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2 * r0 ^ 2 * k ^ 2 * cos (β t) ^ 2) * hs2 + (4 * r0 ^ 2 * k ^ 2) * hc
    · show √(1 - k * sin (β (t + P))) = √(1 - k * sin (β t))
      rw [hβP, sin_add_two_pi]
    · rw [(hd 0).deriv, hβ0, cos_zero, mul_one]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hk.ne') hs0.ne') (mul_ne_zero two_ne_zero hr')
  · -- k > 1
    have hk1 : 1 < r0 / l := (one_lt_div hl).2 h
    generalize r0 / l = k at hk hk1 hF
    have ha : 0 < 1 + k := by linarith
    have ha2 : √(1 + k) ^ 2 = 1 + k := sq_sqrt ha.le
    have hq : ∀ y, 0 < k - 1 + (1 + k) * sin y ^ 2 := by
      intro y
      have h1 := mul_nonneg ha.le (sq_nonneg (sin y))
      linarith
    have hS : ContDiff ℝ 2 fun y => √(k - 1 + (1 + k) * sin y ^ 2) :=
      (contDiff_const.add (contDiff_const.mul (contDiff_sin.pow 2))).sqrt fun y => (hq y).ne'
    obtain ⟨β, P, hP, hβ0, hβ, hβP, hβ2⟩ := angle_flow
      (g := fun y => (√2 * r0)⁻¹ * √(k - 1 + (1 + k) * sin y ^ 2))
      (contDiff_const.mul (hS.of_le (by norm_num)))
      (fun y => mul_pos (inv_pos.2 (mul_pos hs0 hr)) (sqrt_pos.2 (hq y)))
      (T := 2 * π) (by positivity) (fun y => by beta_reduce; rw [sin_add_two_pi])
    have hd : ∀ t, HasDerivAt (fun t => √(1 + k) * sin (β t))
        (√(1 + k) * (cos (β t) * ((√2 * r0)⁻¹ * √(k - 1 + (1 + k) * sin (β t) ^ 2)))) t :=
      fun t => (hβ t).sin.const_mul _
    have hi : (√2 * r0)⁻¹ ^ 2 = 1 / (2 * r0 ^ 2) := by rw [inv_pow, mul_pow, hs2, one_div]
    refine ⟨fun t => √(1 + k) * sin (β t), P, hP, contDiff_const.mul (contDiff_sin.comp hβ2), fun t => ?_,
      fun t => ?_, ?_⟩
    · rw [(hd t).deriv, hF, mul_pow, mul_pow, mul_pow, mul_pow, hi, ha2, sq_sqrt (hq (β t)).le]
      have hc := sin_sq_add_cos_sq (β t)
      rw [div_eq_mul_one_div]
      linear_combination ((1 + k) * (k - 1 + (1 + k) * sin (β t) ^ 2) * (1 / (2 * r0 ^ 2))) * hc
    · show √(1 + k) * sin (β (t + P)) = √(1 + k) * sin (β t)
      rw [hβP, sin_add_two_pi]
    · rw [(hd 0).deriv, hβ0, cos_zero, sin_zero]
      have h1 : 0 < k - 1 + (1 + k) * (0 : ℝ) ^ 2 := by norm_num; linarith
      exact (mul_pos (sqrt_pos.2 ha) (mul_pos one_pos (mul_pos (inv_pos.2 (mul_pos hs0 hr)) (sqrt_pos.2 h1)))).ne'

/-! ### 3. 場の方程式からの導出 -/

variable {U : Set (ℝ × ℝ)}

/-- 補題（軽）：開集合の上で定数なら偏微分は 0 -/
theorem partials_const (hU : IsOpen U) {f : ℝ × ℝ → ℝ} {c : ℝ} (h : ∀ q ∈ U, f q = c) :
    ∀ q ∈ U, pE f q = 0 ∧ pC f q = 0 := by
  intro q hq
  have e : f =ᶠ[𝓝 q] fun _ => c := by
    filter_upwards [hU.mem_nhds hq] with y hy
    exact h y hy
  constructor
  · unfold pE
    rw [e.fderiv_eq, fderiv_const_apply]
    rfl
  · unfold pC
    rw [e.fderiv_eq, fderiv_const_apply]
    rfl

/-- 拘束の導出（定理・重）：計量 −dt² + A²dx² + R²dΩ² と磁気的な W の、時刻 t₀ で時間対称
    （A_t = R_t = W_t = 0）で R = r₀ の初期データについて、
    (1) Hamilton 拘束 ⇔ (W_x/A)² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。(2) 運動量拘束は自動。
    (3) 発展方程式の下で R R_tt = −(1 − ℓ²(1 − W²)²/r₀²)、拘束も使えば −2ℓ²(W_x/A)² ≤ 0。
    仮定：A, R, W は開集合 U で C² 級、A, R > 0、ℓ ≠ 0。条件は点 x の近くで置く -/
theorem slice_constraint (hU : IsOpen U) {l r0 t0 x : ℝ} (hl : l ≠ 0) {A R W : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U)
    (hp : (t0, x) ∈ U) (hA0 : 0 < A (t0, x)) (hr0 : 0 < r0)
    (hRc : ∀ᶠ y in 𝓝 x, R (t0, y) = r0) (hRt : ∀ᶠ y in 𝓝 x, pE R (t0, y) = 0)
    (hAt : pE A (t0, x) = 0) (hWt : pE W (t0, x) = 0) :
    (aH l A R W (t0, x) = 0 ↔ (pC W (t0, x) / A (t0, x)) ^ 2 = rhs26 r0 l (W (t0, x))) ∧
    aM l A R W (t0, x) = 0 ∧
    (aT l A R W (t0, x) = 0 → R (t0, x) * pE (pE R) (t0, x) = -(2 * l ^ 2 * rhs26 r0 l (W (t0, x)))) ∧
    (aH l A R W (t0, x) = 0 → aT l A R W (t0, x) = 0 →
      R (t0, x) * pE (pE R) (t0, x) = -(2 * l ^ 2 * (pC W (t0, x) / A (t0, x)) ^ 2)) := by
  have hnear : ∀ᶠ y in 𝓝 x, (t0, y) ∈ U :=
    (Continuous.Prod.mk t0).continuousAt.eventually (hU.mem_nhds hp)
  have hdR : ∀ q ∈ U, DifferentiableAt ℝ R q := fun q hq =>
    (hR.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  have hRx : ∀ᶠ y in 𝓝 x, pC R (t0, y) = 0 := by
    filter_upwards [hRc.eventually_nhds, hnear] with y hy hyU
    exact (line_pC (hdR _ hyU)).unique ((hasDerivAt_const y r0).congr_of_eventuallyEq hy)
  have hR1 : R (t0, x) = r0 := hRc.self_of_nhds
  have hR2 := hRt.self_of_nhds
  have hR3 := hRx.self_of_nhds
  have hxx : pC (pC R) (t0, x) = 0 :=
    (line_pC (((pC_C1 hU hR).contDiffAt (hU.mem_nhds hp)).differentiableAt le_rfl)).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hRx)
  have htx : pE (pC R) (t0, x) = 0 := by
    rw [mixed_symm_open hU hR hp]
    exact (line_pC (((pE_C1 hU hR).contDiffAt (hU.mem_nhds hp)).differentiableAt le_rfl)).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hRt)
  obtain ⟨v1, v2, _, _, v5⟩ := alpha_values hU l hA hR hW hp hA0.ne' (by rw [hR1]; exact hr0.ne')
  rw [hWt] at v1
  rw [hAt, hR1, hR2, hR3, hxx] at v1 v5
  rw [hAt, hWt, hR3, htx] at v2
  have hi : r0 * r0⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hl2 : (2 * l ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)
  have hrh : 2 * l ^ 2 * rhs26 r0 l (W (t0, x)) = 1 - l ^ 2 * (1 - W (t0, x) ^ 2) ^ 2 * r0⁻¹ ^ 2 := by
    unfold rhs26
    rw [mul_div_cancel₀ _ hl2, div_eq_mul_inv, inv_pow]
  have hH : aH l A R W (t0, x) = 2 * r0⁻¹ ^ 2 * (2 * l ^ 2 * rhs26 r0 l (W (t0, x))
      - 2 * l ^ 2 * (pC W (t0, x) / A (t0, x)) ^ 2) := by
    rw [v1, hrh, div_eq_mul_inv]
    ring
  have hHiff : aH l A R W (t0, x) = 0 ↔ (pC W (t0, x) / A (t0, x)) ^ 2 = rhs26 r0 l (W (t0, x)) := by
    rw [hH, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 (inv_ne_zero hr0.ne'))),
      ← mul_sub, mul_eq_zero, or_iff_right hl2, sub_eq_zero]
    exact eq_comm
  have hTT : aT l A R W (t0, x) = 0 →
      R (t0, x) * pE (pE R) (t0, x) = -(2 * l ^ 2 * rhs26 r0 l (W (t0, x))) := by
    intro h
    rw [v5] at h
    rw [hrh, hR1]
    generalize pE (pE R) (t0, x) = q at h ⊢
    generalize W (t0, x) = w at h ⊢
    generalize r0⁻¹ = i at h hi ⊢
    linear_combination (-(r0 ^ 2)) * h + (-(r0 * q) + (r0 * i + 1) * (l ^ 2 * (1 - w ^ 2) ^ 2 * i ^ 2 - 1)) * hi
  refine ⟨hHiff, ?_, hTT, fun h1 h2 => ?_⟩
  · rw [v2]
    ring
  · rw [hTT h2, hHiff.1 h1]

/-- 面積が一定のまま続くのは首だけ（定理・重）：開集合 U の上で R ≡ r₀ が五つの方程式をみたすなら、
    U の上で W = 0 で、U が空でなければ r₀² = ℓ²。仮定：A, W は C² 級、A > 0、r₀ > 0、ℓ ≠ 0 -/
theorem constant_area_only_neck (hU : IsOpen U) {l r0 : ℝ} (hl : l ≠ 0) (hr0 : 0 < r0) {A W : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 2 A U) (hW : ContDiffOn ℝ 2 W U) (hA0 : ∀ p ∈ U, 0 < A p)
    (h : ∀ p ∈ U, AlphaEqs l A (fun _ => r0) W p) : ∀ p ∈ U, W p = 0 ∧ r0 ^ 2 = l ^ 2 := by
  have hR : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => r0) U := contDiffOn_const
  have hRd := partials_const hU (f := fun _ => r0) (c := r0) fun _ _ => rfl
  have hR1 := partials_const hU (f := pC fun _ => r0) (c := 0) fun q hq => (hRd q hq).2
  have hR2 := partials_const hU (f := pE fun _ => r0) (c := 0) fun q hq => (hRd q hq).1
  have hi : r0 * r0⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hi0 : r0⁻¹ ≠ 0 := inv_ne_zero hr0.ne'
  have key : ∀ p ∈ U, l ^ 2 * (1 - W p ^ 2) ^ 2 * r0⁻¹ ^ 2 = 1 ∧ pE W p = 0 ∧ pC W p = 0 := by
    intro p hp
    have hAp := hA0 p hp
    obtain ⟨v1, _, _, _, v5⟩ := alpha_values hU l hA hR hW hp hAp.ne' hr0.ne'
    obtain ⟨h1, _, _, _, h5⟩ := h p hp
    rw [h1, (hRd p hp).1, (hRd p hp).2, (hR1 p hp).2] at v1
    rw [h5, (hRd p hp).1, (hRd p hp).2, (hR1 p hp).2, (hR2 p hp).1] at v5
    have hj : A p * (A p)⁻¹ = 1 := mul_inv_cancel₀ hAp.ne'
    have hj0 : (A p)⁻¹ ≠ 0 := inv_ne_zero hAp.ne'
    generalize pE W p = a at v1 v5 ⊢
    generalize pC W p = b at v1 v5 ⊢
    generalize W p = w at v1 v5 ⊢
    generalize (A p)⁻¹ = j at v1 v5 hj hj0
    generalize A p = α at v1 v5 hj
    generalize r0⁻¹ = i at v1 v5 hi hi0 ⊢
    have k1 : l ^ 2 * (1 - w ^ 2) ^ 2 * i ^ 2 = 1 := by
      have e : i ^ 2 * (l ^ 2 * (1 - w ^ 2) ^ 2 * i ^ 2 - 1) = 0 := by linear_combination -v5
      have := (mul_eq_zero.1 e).resolve_left (pow_ne_zero 2 hi0)
      linarith
    have k2 : a ^ 2 + (b * j) ^ 2 = 0 := by
      have e : (4 * i ^ 2 * l ^ 2) * (a ^ 2 + (b * j) ^ 2) = 0 := by
        linear_combination v1 - 2 * i ^ 2 * k1 - (4 * i ^ 2 * l ^ 2 * a ^ 2 * (α * j + 1)) * hj
      exact (mul_eq_zero.1 e).resolve_left
        (mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 hi0)) (pow_ne_zero 2 hl))
    have k3 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (b * j)]
    have k4 : b * j = 0 := by nlinarith [sq_nonneg a, sq_nonneg (b * j)]
    exact ⟨k1, k3, (mul_eq_zero.1 k4).resolve_right hj0⟩
  have hW1 := partials_const hU (f := pE W) (c := 0) fun q hq => (key q hq).2.1
  have hW2 := partials_const hU (f := pC W) (c := 0) fun q hq => (key q hq).2.2
  intro p hp
  have hAp := hA0 p hp
  obtain ⟨_, _, v3, _, _⟩ := alpha_values hU l hA hR hW hp hAp.ne' hr0.ne'
  obtain ⟨_, _, h3, _, _⟩ := h p hp
  obtain ⟨k1, k2, k3⟩ := key p hp
  rw [h3, k2, k3, (hW1 p hp).1, (hW2 p hp).2] at v3
  have e : (A p * r0⁻¹ ^ 2) * (W p * (1 - W p ^ 2)) = 0 := by linear_combination v3
  have e2 := (mul_eq_zero.1 e).resolve_left (mul_ne_zero hAp.ne' (pow_ne_zero 2 hi0))
  have hw : W p = 0 := by
    refine (mul_eq_zero.1 e2).resolve_right fun h0 => ?_
    rw [h0] at k1
    norm_num at k1
  refine ⟨hw, ?_⟩
  rw [hw] at k1
  linear_combination (-(r0 ^ 2)) * k1 + (l ^ 2 * (r0 * r0⁻¹ + 1)) * hi

/-- 面積が縮み始めること（定理・重）：時刻 t₀ で時間対称、R = r₀ の初期データが拘束 H と発展方程式をみたし、
    W が軸に沿って変わる点（W_x ≠ 0）では、t₀ の直後に R(t, x) < r₀。時間反転で t₀ の直前も同じ形。
    仮定は `slice_constraint` と同じ -/
theorem area_starts_shrinking (hU : IsOpen U) {l r0 t0 x : ℝ} (hl : l ≠ 0) {A R W : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U)
    (hp : (t0, x) ∈ U) (hA0 : 0 < A (t0, x)) (hr0 : 0 < r0)
    (hRc : ∀ᶠ y in 𝓝 x, R (t0, y) = r0) (hRt : ∀ᶠ y in 𝓝 x, pE R (t0, y) = 0)
    (hAt : pE A (t0, x) = 0) (hWt : pE W (t0, x) = 0)
    (hH : aH l A R W (t0, x) = 0) (hT : aT l A R W (t0, x) = 0) (hWx : pC W (t0, x) ≠ 0) :
    pE (pE R) (t0, x) < 0 ∧ ∀ᶠ t in 𝓝[>] t0, R (t, x) < r0 := by
  have h2 := (slice_constraint hU hl hA hR hW hp hA0 hr0 hRc hRt hAt hWt).2.2.2 hH hT
  have hR1 : R (t0, x) = r0 := hRc.self_of_nhds
  have hR2 : pE R (t0, x) = 0 := hRt.self_of_nhds
  have hpos : 0 < 2 * l ^ 2 * (pC W (t0, x) / A (t0, x)) ^ 2 :=
    mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hl)) (sq_pos_of_ne_zero (div_ne_zero hWx hA0.ne'))
  have hneg : pE (pE R) (t0, x) < 0 := by
    by_contra h
    have h3 := mul_nonneg hr0.le (not_lt.1 h)
    rw [hR1] at h2
    linarith
  refine ⟨hneg, ?_⟩
  have hdd : HasDerivAt (fun s => pE R (s, x)) (pE (pE R) (t0, x)) t0 :=
    line_pE (((pE_C1 hU hR).contDiffAt (hU.mem_nhds hp)).differentiableAt le_rfl)
  have hs : ∀ᶠ s in 𝓝[>] t0, pE R (s, x) < 0 := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 hdd).mono_left
      (nhdsWithin_mono t0 (show Ioi t0 ⊆ {t0}ᶜ from fun s hs => ne_of_gt hs))
    filter_upwards [h3.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s h4 h5
    have h6 : 0 < s - t0 := sub_pos.2 h5
    rw [slope_def_field, hR2, sub_zero, div_lt_iff₀ h6, zero_mul] at h4
    exact h4
  have hin : ∀ᶠ s in 𝓝[>] t0, (s, x) ∈ U :=
    ((Continuous.Prod.mk_left x).continuousAt.eventually (hU.mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs.and hin)
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  have hd : ∀ s ∈ Icc t0 t, HasDerivAt (fun s => R (s, x)) (pE R (s, x)) s := by
    intro s hs1
    have hsU : (s, x) ∈ U := by
      rcases eq_or_lt_of_le hs1.1 with h7 | h7
      · rw [← h7]; exact hp
      · exact (hbs ⟨h7, lt_of_le_of_lt hs1.2 ht.2⟩).2
    exact line_pE ((hR.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by norm_num))
  have hanti : StrictAntiOn (fun s => R (s, x)) (Icc t0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t0 t)
      (fun s hs1 => (hd s hs1).continuousAt.continuousWithinAt) fun s hs1 => ?_
    rw [interior_Icc] at hs1
    rw [(hd s (Ioo_subset_Icc_self hs1)).deriv]
    exact (hbs ⟨hs1.1, lt_trans hs1.2 ht.2⟩).1
  have h8 := hanti (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1
  simpa only [hR1] using h8

/-- 初期データの構成（定理・中）：拘束の式をみたす C² 級の W はどれも、A = 1、R = r₀ と合わせて、
    全部の点で二つの拘束をみたす時間対称な初期データになる -/
theorem profile_data {r0 l : ℝ} (hr : 0 < r0) (hl : 0 < l) {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hWd : ∀ s, deriv W s ^ 2 = rhs26 r0 l (W s)) (p : ℝ × ℝ) :
    aH l (fun _ => 1) (fun _ => r0) (fun q => W q.2) p = 0 ∧
      aM l (fun _ => 1) (fun _ => r0) (fun q => W q.2) p = 0 := by
  obtain ⟨t0, x⟩ := p
  have hWU : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => W q.2) univ := (hW.comp contDiff_snd).contDiffOn
  have hdW : DifferentiableAt ℝ (fun q : ℝ × ℝ => W q.2) (t0, x) :=
    (hWU.contDiffAt univ_mem).differentiableAt (by norm_num)
  have c1 := partials_const isOpen_univ (f := fun _ : ℝ × ℝ => (1 : ℝ)) (c := 1) fun _ _ => rfl
  have c2 := partials_const isOpen_univ (f := fun _ : ℝ × ℝ => r0) (c := r0) fun _ _ => rfl
  have w1 : pE (fun q : ℝ × ℝ => W q.2) (t0, x) = 0 := (line_pE hdW).unique (hasDerivAt_const t0 (W x))
  have w2 : pC (fun q : ℝ × ℝ => W q.2) (t0, x) = deriv W x :=
    (line_pC hdW).unique (hW.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨s1, s2, _⟩ := slice_constraint isOpen_univ (l := l) (r0 := r0) (t0 := t0) (x := x) hl.ne'
    (A := fun _ => 1) (R := fun _ => r0) (W := fun q => W q.2) contDiffOn_const contDiffOn_const hWU
    (mem_univ _) one_pos hr (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun y => (c2 (t0, y) (mem_univ _)).1) (c1 _ (mem_univ _)).1 w1
  refine ⟨s1.2 ?_, s2⟩
  rw [w2, div_one]
  exact hWd x

/-- XV.26 の見出し（組立て・重）：断面積が一定 r₀ > 0 の時間対称な初期データ（ℓ > 0）。
    (1) 許される W の範囲、折り返し W² = 1 ± r₀/ℓ。
    (2) r₀ ≠ ℓ では、定数でない周期的な W があり、A = 1、R = r₀ と合わせて二つの拘束を全部の点でみたす初期データになる。
    (3) r₀ = ℓ では孤立した山 √2/cosh(s/ℓ) があり（W = 0 も初期データになることは `soliton_data`）、定数でない周期解はない。
    拘束の導出と面積の 2 階微分は `slice_constraint`、一定のままでいられるのが首だけなのは `constant_area_only_neck`、
    面積が縮み始めることは `area_starts_shrinking`、山と首の初期データは `soliton_data` -/
theorem xv26_headline {r0 l : ℝ} (hr : 0 < r0) (hl : 0 < l) :
    (∀ w, (0 ≤ rhs26 r0 l w ↔ 1 - r0 / l ≤ w ^ 2 ∧ w ^ 2 ≤ 1 + r0 / l) ∧
      (rhs26 r0 l w = 0 ↔ w ^ 2 = 1 + r0 / l ∨ w ^ 2 = 1 - r0 / l)) ∧
    (r0 ≠ l → ∃ (W : ℝ → ℝ) (P : ℝ), 0 < P ∧ ContDiff ℝ 2 W ∧ Function.Periodic W P ∧ deriv W 0 ≠ 0 ∧
      (∀ s, deriv W s ^ 2 = rhs26 r0 l (W s)) ∧
      ∀ p : ℝ × ℝ, aH l (fun _ => 1) (fun _ => r0) (fun q => W q.2) p = 0 ∧
        aM l (fun _ => 1) (fun _ => r0) (fun q => W q.2) p = 0) ∧
    ((∀ x, deriv (fun y => √2 * (cosh (y / l))⁻¹) x ^ 2 = rhs26 l l (√2 * (cosh (x / l))⁻¹)) ∧
      ∀ (W : ℝ → ℝ) (T : ℝ), 0 < T → Differentiable ℝ W → (∀ x, deriv W x ^ 2 = rhs26 l l (W x)) →
        Function.Periodic W T → ∃ c, (∀ x, W x = c) ∧ (c = 0 ∨ c ^ 2 = 2)) := by
  obtain ⟨a1, a2, _⟩ := xv26_headline_assembly r0 l hr hl
  obtain ⟨_, _, _, _, b5, _, b7⟩ := xv26_headline_assembly l l hl hl
  refine ⟨fun w => ⟨a1 w, a2 w⟩, fun hne => ?_, b5, b7⟩
  obtain ⟨W, P, hP, hW, hWd, hWP, hW0⟩ := periodic_profile hr hl hne
  exact ⟨W, P, hP, hW, hWP, hW0, hWd, profile_data hr hl hW hWd⟩

/-- 山の初期データ（定理・中）：r₀ = ℓ の孤立した山 W = √2/cosh(s/ℓ) も、首 W = 0 も、全部の点で二つの拘束をみたす -/
theorem soliton_data {l : ℝ} (hl : 0 < l) (p : ℝ × ℝ) :
    (aH l (fun _ => 1) (fun _ => l) (fun q => √2 * (cosh (q.2 / l))⁻¹) p = 0 ∧
      aM l (fun _ => 1) (fun _ => l) (fun q => √2 * (cosh (q.2 / l))⁻¹) p = 0) ∧
    (aH l (fun _ => 1) (fun _ => l) (fun _ => 0) p = 0 ∧ aM l (fun _ => 1) (fun _ => l) (fun _ => 0) p = 0) := by
  obtain ⟨_, _, _, b4, b5, _, _⟩ := xv26_headline_assembly l l hl hl
  refine ⟨profile_data hl hl (W := fun y => √2 * (cosh (y / l))⁻¹) ?_ b5 p,
    profile_data hl hl (W := fun _ => 0) contDiff_const (b4.2 rfl) p⟩
  exact contDiff_const.mul ((contDiff_cosh.comp (contDiff_id.div_const l)).inv
    fun y => (cosh_pos _).ne')

end CFT.ConstantArea
