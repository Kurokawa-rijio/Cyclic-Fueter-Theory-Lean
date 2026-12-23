/-
  鍵 K5（IX.33）：磁荷を固定した正準集団での枝の選択と、W の凝縮の流れ。G = 1。

  * 温度 T(r) = (r − Q²/r)/(4πr²) が T₀ になる r > 0 は、0 < 6√3πQT₀ < 1 ならちょうど二つ
    （r₁ < √3Q < r₂）。小さい枝は r₁² − Q² ≤ 4πT₀(√3Q)³ なので、T₀ → 0 で極限 r = Q（首）につながる。
  * 二つの鞍点の重み e^{−I/ħ} の和で状態和を書くと、小さい枝の割合は ħ → 0 で 1 に近づく。
  * 首の上の一様な W の磁気のエネルギー（応力の tt 成分を球面で積分したもの）は (4π/(g²r²))F(W)、
    F(W) = (1 − W²)²/2。
  * エネルギーを下げる流れ Ẇ = −κF′(W) の解は
    W²(1 + W₀²(e^{4κt} − 1)) = W₀²e^{4κt} をみたし、W₀ ≠ 0 なら W → ±1（符号は W₀ と同じ）。
-/
import CFT.Quantum.MagneticCanonicalWeights
import CFT.Quantum.NeckDensityPhaseDegreeAssembly
import CFT.Quantum.YangMillsAnsatzStress
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace CFT.PhaseSelection

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.YMAnsatz Real Set Filter Topology

/-! ### 同じ温度の二つの枝 -/

/-- 磁荷 Q の RN の温度 T(r) = (r − Q²/r)/(4πr²)（定義） -/
noncomputable def tRN (Q r : ℝ) : ℝ := (r - Q ^ 2 / r) / (4 * π * r ^ 2)

/-- 計算（軽）：r > 0 で T(r) = T₀ ⇔ r² − Q² = 4πT₀r³ -/
theorem tRN_iff (Q T0 : ℝ) {r : ℝ} (hr : 0 < r) :
    tRN Q r = T0 ↔ r ^ 2 - Q ^ 2 = 4 * π * T0 * r ^ 3 := by
  have hr' := hr.ne'
  have h4 : 4 * π * r ^ 2 ≠ 0 := by positivity
  have e : (r - Q ^ 2 / r) * r = r ^ 2 - Q ^ 2 := by
    rw [sub_mul, div_mul_cancel₀ _ hr']; ring1
  unfold tRN
  rw [div_eq_iff h4]
  constructor
  · intro h; rw [← e, h]; ring1
  · intro h
    refine mul_right_cancel₀ hr' ?_
    rw [e, h]; ring1

/-- 鞍点は二つまで（定理・中）：同じ温度をもつ相異なる r₁, r₂ > 0 があれば、三つ目はない。仮定：正の半径 -/
theorem at_most_two (Q T0 : ℝ) {r1 r2 r3 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3)
    (h12 : r1 ≠ r2) (e1 : tRN Q r1 = T0) (e2 : tRN Q r2 = T0) (e3 : tRN Q r3 = T0) :
    r3 = r1 ∨ r3 = r2 := by
  rw [tRN_iff Q T0 h1] at e1
  rw [tRN_iff Q T0 h2] at e2
  rw [tRN_iff Q T0 h3] at e3
  generalize 4 * π * T0 = τ at e1 e2 e3
  by_contra hne
  push_neg at hne
  have a12 : τ * (r1 ^ 2 + r1 * r2 + r2 ^ 2) = r1 + r2 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 h12) ?_
    linear_combination e2 - e1
  have a13 : τ * (r1 ^ 2 + r1 * r3 + r3 ^ 2) = r1 + r3 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hne.1) ?_
    linear_combination e1 - e3
  have a : τ * (r1 + r2 + r3) = 1 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hne.2) ?_
    linear_combination a13 - a12
  have b : r1 * r2 + r1 * r3 + r2 * r3 = 0 := by
    linear_combination (r1 ^ 2 + r1 * r2 + r2 ^ 2) * a - (r1 + r2 + r3) * a12
  have : 0 < r1 * r2 + r1 * r3 + r2 * r3 := by positivity
  exact this.ne' b

/-- 二つの枝の存在（定理・中）：0 < T₀、6√3πQT₀ < 1 なら、温度 T₀ の半径が
    r₁ < √3Q < r₂ に一つずつあり、r₁ > Q。仮定：Q > 0 -/
theorem two_branches {Q T0 : ℝ} (hQ : 0 < Q) (hT : 0 < T0) (hmax : 6 * √3 * π * Q * T0 < 1) :
    ∃ r1 r2, Q < r1 ∧ r1 < √3 * Q ∧ √3 * Q < r2 ∧ tRN Q r1 = T0 ∧ tRN Q r2 = T0 := by
  have hπ := pi_pos
  have hs : 0 < √3 := sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs1 : 1 < √3 := by
    by_contra h
    push_neg at h
    have h2 : √3 ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs.le h 2
    rw [hs2] at h2
    norm_num at h2
  generalize √3 = s at hs hs2 hs1 hmax ⊢
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 4 * π * T0 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτm : 3 * s * Q * τ < 2 := by
    have e : 3 * s * Q * τ = 2 * (6 * s * π * Q * T0) := by rw [hτ]; ring1
    rw [e]; linarith
  have hc : ∀ a b : ℝ, ContinuousOn (fun r : ℝ => τ * r ^ 3 - r ^ 2 + Q ^ 2) (Icc a b) := fun a b => by
    fun_prop
  have hsQ : 0 < s * Q := mul_pos hs hQ
  have hmid : τ * (s * Q) ^ 3 - (s * Q) ^ 2 + Q ^ 2 < 0 := by
    have e : τ * (s * Q) ^ 3 - (s * Q) ^ 2 + Q ^ 2 = Q ^ 2 * (3 * s * Q * τ - 2) := by
      linear_combination (τ * s * Q ^ 3 - Q ^ 2) * hs2
    rw [e]; exact mul_neg_of_pos_of_neg (pow_pos hQ 2) (by linarith)
  have hQQ : 0 < τ * Q ^ 3 - Q ^ 2 + Q ^ 2 := by
    have : 0 < τ * Q ^ 3 := by positivity
    linarith
  have hlt1 : Q < s * Q := by
    have := mul_lt_mul_of_pos_right hs1 hQ
    linarith
  have hb : s * Q < 1 / τ := by
    rw [lt_div_iff₀ hτ0]
    have : 0 < s * Q * τ := mul_pos hsQ hτ0
    linarith
  have hend : 0 < τ * (1 / τ) ^ 3 - (1 / τ) ^ 2 + Q ^ 2 := by
    have e : τ * (1 / τ) ^ 3 - (1 / τ) ^ 2 + Q ^ 2 = Q ^ 2 := by
      have := hτ0.ne'
      field_simp
      ring1
    rw [e]; positivity
  obtain ⟨r1, hr1, e1⟩ := intermediate_value_Icc' hlt1.le (hc Q (s * Q)) ⟨hmid.le, hQQ.le⟩
  obtain ⟨r2, hr2, e2⟩ := intermediate_value_Icc hb.le (hc (s * Q) (1 / τ)) ⟨hmid.le, hend.le⟩
  beta_reduce at e1 e2
  have h1Q : Q ≠ r1 := fun h => by rw [← h] at e1; linarith
  have h1s : r1 ≠ s * Q := fun h => by rw [h] at e1; linarith
  have h2s : s * Q ≠ r2 := fun h => by rw [← h] at e2; linarith
  have p1 : 0 < r1 := lt_of_lt_of_le hQ hr1.1
  have p2 : 0 < r2 := lt_of_lt_of_le hsQ hr2.1
  refine ⟨r1, r2, lt_of_le_of_ne hr1.1 h1Q, lt_of_le_of_ne hr1.2 h1s, lt_of_le_of_ne hr2.1 h2s, ?_, ?_⟩
  · rw [tRN_iff Q T0 p1, ← hτ]; linear_combination -e1
  · rw [tRN_iff Q T0 p2, ← hτ]; linear_combination -e2

/-- 小さい枝は首につながる（計算・軽）：0 < r₁² − Q² ≤ 4πT₀(√3Q)³。仮定：Q, T₀ > 0、Q < r₁ < √3Q -/
theorem small_branch_to_neck {Q T0 r1 : ℝ} (hQ : 0 < Q) (hT : 0 < T0) (h1 : Q < r1)
    (h2 : r1 < √3 * Q) (e : tRN Q r1 = T0) :
    0 < r1 ^ 2 - Q ^ 2 ∧ r1 ^ 2 - Q ^ 2 ≤ 4 * π * T0 * (√3 * Q) ^ 3 := by
  have hπ := pi_pos
  have p1 : 0 < r1 := hQ.trans h1
  rw [tRN_iff Q T0 p1] at e
  rw [e]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p1.le h2.le 3) (by positivity)⟩

/-- 鞍点の割合（定義）：重み e^{−I₁/ħ}, e^{−I₂/ħ} の和に占める一つ目の割合 -/
noncomputable def saddleShare (I1 I2 hb : ℝ) : ℝ :=
  exp (-I1 / hb) / (exp (-I1 / hb) + exp (-I2 / hb))

/-- 鞍点支配（定理・中）：I₁ < I₂ なら、ħ → 0+ で一つ目の割合は 1 に近づく -/
theorem saddle_dominance {I1 I2 : ℝ} (h : I1 < I2) :
    Tendsto (saddleShare I1 I2) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun hb : ℝ => (I2 - I1) * hb⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_zero_atTop.const_mul_atTop (sub_pos.2 h)
  have h2 : Tendsto (fun hb : ℝ => exp (-((I2 - I1) * hb⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 : Tendsto (fun hb : ℝ => (1 + exp (-((I2 - I1) * hb⁻¹)))⁻¹) (𝓝[>] 0) (𝓝 (1 + 0)⁻¹) :=
    (h2.const_add 1).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h3
  refine h3.congr fun hb => ?_
  have e : exp (-I2 / hb) = exp (-I1 / hb) * exp (-((I2 - I1) * hb⁻¹)) := by
    rw [← exp_add]; congr 1; rw [div_eq_mul_inv, div_eq_mul_inv]; ring1
  unfold saddleShare
  rw [e]
  have hp := (exp_pos (-I1 / hb)).ne'
  have hq : 1 + exp (-((I2 - I1) * hb⁻¹)) ≠ 0 := by positivity
  rw [eq_div_iff (by rw [← mul_one_add]; exact mul_ne_zero hp hq), inv_mul_eq_iff_eq_mul₀ hq]
  ring1

/-! ### W の磁気のエネルギー -/

/-- F(W) = (1 − W²)²/2（定義） -/
noncomputable def fW (W : ℝ) : ℝ := (1 - W ^ 2) ^ 2 / 2

/-- 計算（軽）：F′(W) = −2W(1 − W²) -/
theorem fW_deriv (W : ℝ) : HasDerivAt fW (-2 * W * (1 - W ^ 2)) W := by
  have h := (((hasDerivAt_pow 2 W).const_sub 1).pow 2).div_const 2
  refine h.congr_deriv ?_
  norm_num
  ring1

/-- F(W) の同定（定理・中）：半径 r の首の上の一様な W について、Yang–Mills のエネルギー密度
    (1/g²)T_tt/N² を球面で積分すると (4π/(g²r²))F(W)。T はゲージ場から計算したもの。仮定：N, r ≠ 0 -/
theorem magnetic_energy (g N r W : ℝ) (hN : N ≠ 0) (hr : r ≠ 0) :
    2 * π * ∫ θ in (0 : ℝ)..π, 1 / g ^ 2 * (ymT (diagMetric (sphH N N r (sin θ)))
        (diagInv (sphH N N r (sin θ))) (ymF W 0 0 (sin θ) (cos θ)) 0 0 / N ^ 2) * (r ^ 2 * sin θ)
      = 4 * π / (g ^ 2 * r ^ 2) * fW W := by
  have h1 : ∀ θ : ℝ, 1 / g ^ 2 * (ymT (diagMetric (sphH N N r (sin θ)))
        (diagInv (sphH N N r (sin θ))) (ymF W 0 0 (sin θ) (cos θ)) 0 0 / N ^ 2) * (r ^ 2 * sin θ)
      = 1 / (g ^ 2 * r ^ 2) * fW W * sin θ := by
    intro θ
    by_cases hs : sin θ = 0
    · rw [hs, mul_zero, mul_zero, mul_zero]
    · rw [ymT_ansatz N r W 0 0 (sin θ) (cos θ) hN hr hs 0 0]
      have e : ((0 : ℝ) ^ 2 + 0 ^ 2) / r ^ 2 + N ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 4)
          = N ^ 2 * (fW W / r ^ 4) := by
        unfold fW
        field_simp
      have e2 : tTab N r W 0 0 (sin θ) 0 0 = N ^ 2 * (fW W / r ^ 4) := e
      rw [e2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
      have h4 : r ^ 2 * (r ^ 4)⁻¹ = (r ^ 2)⁻¹ := by
        have h5 : (r ^ 4)⁻¹ = (r ^ 2)⁻¹ * (r ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
        rw [h5, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr), one_mul]
      rw [div_eq_mul_inv (fW W), one_div, one_div, mul_inv]
      linear_combination ((g ^ 2)⁻¹ * fW W * sin θ) * h4
  have h3 : ∫ θ in (0 : ℝ)..π, sin θ = 2 := by
    rw [integral_sin, cos_zero, cos_pi]; norm_num
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, h3]
  ring1

/-! ### 凝縮の流れ -/

/-- エネルギーを下げる流れ Ẇ = −κF′(W)（t ≥ 0、定義） -/
def Flow (κ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt W (-κ * (-2 * W t * (1 - W t ^ 2))) (Ici 0) t

/-- 流れの保存則（定理・重）：どの解も W²(1 + W₀²(e^{4κt} − 1)) = W₀²e^{4κt}（t ≥ 0）。
    差 D は D′ = 4κ(1 − W²)D、D(0) = 0 をみたすので 0 -/
theorem flow_exact {κ : ℝ} {W : ℝ → ℝ} (hW : Flow κ W) {T : ℝ} (hT : 0 ≤ T) :
    W T ^ 2 * (1 + W 0 ^ 2 * (exp (4 * κ * T) - 1)) = W 0 ^ 2 * exp (4 * κ * T) := by
  have hWc : ContinuousOn W (Ici 0) := fun t ht => (hW t ht).continuousWithinAt
  have hgc : Continuous (fun s : ℝ => 4 * κ * (1 - W (max s 0) ^ 2)) := by
    have h1 : Continuous (fun s : ℝ => W (max s 0)) :=
      hWc.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    exact continuous_const.mul (continuous_const.sub (h1.pow 2))
  have hG : ∀ t, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, 4 * κ * (1 - W (max s 0) ^ 2))
      (4 * κ * (1 - W (max t 0) ^ 2)) t := fun t => (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE : ∀ t : ℝ, HasDerivAt (fun x : ℝ => exp (4 * κ * x)) (exp (4 * κ * t) * (4 * κ * 1)) t :=
    fun t => ((hasDerivAt_id' t).const_mul (4 * κ)).exp
  have hD : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun x => (W x * W x * (1 + W 0 ^ 2 * (exp (4 * κ * x) - 1)) - W 0 ^ 2 * exp (4 * κ * x))
        * exp (-∫ s in (0 : ℝ)..x, 4 * κ * (1 - W (max s 0) ^ 2))) 0 (Ici 0) t := by
    intro t ht
    have a1 := (hW t ht).mul (hW t ht)
    have a2 := ((((hE t).sub_const 1).const_mul (W 0 ^ 2)).const_add 1).hasDerivWithinAt (s := Ici 0)
    have a3 := ((hE t).const_mul (W 0 ^ 2)).hasDerivWithinAt (s := Ici 0)
    have a4 := ((hG t).neg.exp).hasDerivWithinAt (s := Ici 0)
    refine (((a1.mul a2).sub a3).mul a4).congr_deriv ?_
    rw [max_eq_left ht]
    ring1
  have hconst := constant_of_has_deriv_right_zero
    (f := fun x => (W x * W x * (1 + W 0 ^ 2 * (exp (4 * κ * x) - 1)) - W 0 ^ 2 * exp (4 * κ * x))
        * exp (-∫ s in (0 : ℝ)..x, 4 * κ * (1 - W (max s 0) ^ 2))) (a := 0) (b := T)
    (fun t ht => ((hD t ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (hD t ht.1).mono (Ici_subset_Ici.2 ht.1)) T ⟨hT, le_rfl⟩
  beta_reduce at hconst
  have h0 : (W 0 * W 0 * (1 + W 0 ^ 2 * (exp (4 * κ * 0) - 1)) - W 0 ^ 2 * exp (4 * κ * 0)) = 0 := by
    rw [mul_zero, exp_zero]; ring1
  rw [h0, zero_mul] at hconst
  have h1 := (mul_eq_zero.1 hconst).resolve_right (exp_pos _).ne'
  linear_combination h1

/-- 補題（中）：W₀ > 0 なら、流れの上でずっと W > 0 -/
theorem flow_pos {κ : ℝ} {W : ℝ → ℝ} (hW : Flow κ W) (h0 : 0 < W 0) {T : ℝ} (hT : 0 ≤ T) :
    0 < W T := by
  by_contra hneg
  push_neg at hneg
  have hWc : ContinuousOn W (Icc 0 T) := fun t ht =>
    ((hW t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT hWc ⟨hneg, h0.le⟩
  have h := flow_exact hW hs.1
  rw [hs0, zero_pow two_ne_zero, zero_mul] at h
  have : 0 < W 0 ^ 2 * exp (4 * κ * s) := by positivity
  exact this.ne h

/-- 凝縮（定理・重）：κ > 0、W₀ > 0 なら、流れのどの解も t → ∞ で W → 1 -/
theorem flow_condenses {κ : ℝ} (hκ : 0 < κ) {W : ℝ → ℝ} (hW : Flow κ W) (h0 : 0 < W 0) :
    Tendsto W atTop (𝓝 1) := by
  have hu : 0 < W 0 ^ 2 := pow_pos h0 2
  have h1 : Tendsto (fun t : ℝ => exp (-(4 * κ * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  have h2 : Tendsto (fun t : ℝ => W 0 ^ 2 / (exp (-(4 * κ * t)) + W 0 ^ 2 * (1 - exp (-(4 * κ * t)))))
      atTop (𝓝 (W 0 ^ 2 / (0 + W 0 ^ 2 * (1 - 0)))) :=
    tendsto_const_nhds.div (h1.add ((h1.const_sub 1).const_mul _)) (by
      rw [zero_add, sub_zero, mul_one]; exact hu.ne')
  have hv : W 0 ^ 2 / (0 + W 0 ^ 2 * (1 - 0)) = 1 := by
    rw [zero_add, sub_zero, mul_one, div_self hu.ne']
  rw [hv] at h2
  have h3 := (continuous_sqrt.tendsto 1).comp h2
  rw [sqrt_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hp := flow_pos hW h0 ht
  have he := flow_exact hW ht
  have hee : exp (4 * κ * t) * exp (-(4 * κ * t)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hle : exp (-(4 * κ * t)) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ 4 * κ * t := by positivity
    linarith
  have hden : 0 < exp (-(4 * κ * t)) + W 0 ^ 2 * (1 - exp (-(4 * κ * t))) :=
    add_pos_of_pos_of_nonneg (exp_pos _) (mul_nonneg hu.le (sub_nonneg.2 hle))
  have e : W 0 ^ 2 / (exp (-(4 * κ * t)) + W 0 ^ 2 * (1 - exp (-(4 * κ * t)))) = W t ^ 2 := by
    rw [div_eq_iff hden.ne']
    linear_combination -(exp (-(4 * κ * t))) * he + (W t ^ 2 * W 0 ^ 2 - W 0 ^ 2) * hee
  show √(W 0 ^ 2 / (exp (-(4 * κ * t)) + W 0 ^ 2 * (1 - exp (-(4 * κ * t))))) = W t
  rw [e, sqrt_sq hp.le]

/-- 補題（軽）：流れは W ↦ −W で不変 -/
theorem flow_neg {κ : ℝ} {W : ℝ → ℝ} (hW : Flow κ W) : Flow κ (fun t => -W t) := fun t ht =>
  (hW t ht).neg.congr_deriv (by ring1)

/-- 流れの解の存在（計算・中）：W = W₀e^{2κt}/√(1 + W₀²(e^{4κt} − 1)) は W(0) = W₀ の解。仮定：κ ≥ 0 -/
theorem flow_exists {κ : ℝ} (hκ : 0 ≤ κ) (W0 : ℝ) : ∃ W : ℝ → ℝ, W 0 = W0 ∧ Flow κ W := by
  refine ⟨fun t => W0 * exp (2 * κ * t) * (√(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)))⁻¹, ?_, ?_⟩
  · show W0 * exp (2 * κ * 0) * (√(1 + W0 ^ 2 * (exp (4 * κ * 0) - 1)))⁻¹ = W0
    rw [mul_zero, mul_zero, exp_zero, sub_self, mul_zero, add_zero, sqrt_one, inv_one, mul_one, mul_one]
  · intro t ht
    have ha : 0 < 1 + W0 ^ 2 * (exp (4 * κ * t) - 1) := by
      have : 1 ≤ exp (4 * κ * t) := one_le_exp (by positivity)
      have := mul_nonneg (sq_nonneg W0) (sub_nonneg.2 this)
      linarith
    have hs := (sqrt_pos.2 ha).ne'
    have hsq := sq_sqrt ha.le
    have h1 : HasDerivAt (fun x : ℝ => W0 * exp (2 * κ * x)) (W0 * (exp (2 * κ * t) * (2 * κ * 1))) t :=
      (((hasDerivAt_id' t).const_mul (2 * κ)).exp).const_mul W0
    have h2 : HasDerivAt (fun x : ℝ => 1 + W0 ^ 2 * (exp (4 * κ * x) - 1))
        (W0 ^ 2 * (exp (4 * κ * t) * (4 * κ * 1))) t :=
      ((((hasDerivAt_id' t).const_mul (4 * κ)).exp.sub_const 1).const_mul (W0 ^ 2)).const_add 1
    have h3 := (h1.mul ((h2.sqrt ha.ne').inv hs)).hasDerivWithinAt (s := Ici 0)
    refine h3.congr_deriv ?_
    have he : exp (4 * κ * t) = exp (2 * κ * t) ^ 2 := by
      rw [pow_two, ← exp_add]; congr 1; ring1
    show W0 * (exp (2 * κ * t) * (2 * κ * 1)) * (√(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)))⁻¹
        + W0 * exp (2 * κ * t) * (-(W0 ^ 2 * (exp (4 * κ * t) * (4 * κ * 1))
          / (2 * √(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)))) / √(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)) ^ 2)
      = -κ * (-2 * (W0 * exp (2 * κ * t) * (√(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)))⁻¹)
          * (1 - (W0 * exp (2 * κ * t) * (√(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)))⁻¹) ^ 2))
    generalize √(1 + W0 ^ 2 * (exp (4 * κ * t) - 1)) = z at hs
    rw [he]
    generalize exp (2 * κ * t) = x
    field_simp
    ring1

/-- 計算（軽）：流れの上でエネルギーは dF/dt = −κF′(W)² ≤ 0 で減る -/
theorem flow_energy {κ : ℝ} {W : ℝ → ℝ} (hW : Flow κ W) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x => fW (W x)) (-κ * (-2 * W t * (1 - W t ^ 2)) ^ 2) (Ici 0) t :=
  ((fW_deriv (W t)).comp_hasDerivWithinAt t (hW t ht)).congr_deriv (by ring1)

/-- IX.33 の組立て（定理・重）：G = 1、Q > 0、0 < T₀、6√3πQT₀ < 1 のとき
    (1) 温度 T₀ の半径はちょうど二つ、Q < r₁ < √3Q < r₂。
    (2) 小さい枝の Euclid 作用が小さく（β = 1/T₀）、二つの鞍点の重みの和に占める割合は ħ → 0 で 1。
        小さい枝は比熱が正、大きい枝は負。
    (3) 小さい枝は T₀ → 0 で首 r = Q につながる：0 < r₁² − Q² ≤ 4πT₀(√3Q)³。
    (4) 首の一様な W の磁気のエネルギーは (4π/(g²r²))F(W)、F = (1 − W²)²/2 で、最小は W = ±1 だけ。
    (5) エネルギーを下げる流れ Ẇ = −κF′(W)（κ > 0）の解は、どの初期値にもあり、エネルギーは減り、
        W₀ > 0 なら W → 1、W₀ < 0 なら W → −1。W₀ = 0 なら W = 0 のまま。
    状態和を二つの鞍点の重みの和で書くことと、緩和の流れを凝縮の力学にとることは定義 -/
theorem ix33_headline {Q T0 : ℝ} (hQ : 0 < Q) (hT : 0 < T0) (hmax : 6 * √3 * π * Q * T0 < 1) :
    (∃ r1 r2, Q < r1 ∧ r1 < √3 * Q ∧ √3 * Q < r2 ∧
      (∀ r, 0 < r → (tRN Q r = T0 ↔ r = r1 ∨ r = r2)) ∧
      CFT.FixThermo.Imag (1 / T0) r1 Q < CFT.FixThermo.Imag (1 / T0) r2 Q ∧
      Tendsto (saddleShare (CFT.FixThermo.Imag (1 / T0) r1 Q) (CFT.FixThermo.Imag (1 / T0) r2 Q))
        (𝓝[>] 0) (𝓝 1) ∧
      0 < -1 / r1 ^ 2 + 3 * Q ^ 2 / r1 ^ 4 ∧ -1 / r2 ^ 2 + 3 * Q ^ 2 / r2 ^ 4 < 0 ∧
      0 < r1 ^ 2 - Q ^ 2 ∧ r1 ^ 2 - Q ^ 2 ≤ 4 * π * T0 * (√3 * Q) ^ 3) ∧
    (∀ g N r W : ℝ, N ≠ 0 → r ≠ 0 →
      2 * π * ∫ θ in (0 : ℝ)..π, 1 / g ^ 2 * (ymT (diagMetric (sphH N N r (sin θ)))
        (diagInv (sphH N N r (sin θ))) (ymF W 0 0 (sin θ) (cos θ)) 0 0 / N ^ 2) * (r ^ 2 * sin θ)
      = 4 * π / (g ^ 2 * r ^ 2) * fW W) ∧
    (∀ W, 0 ≤ fW W ∧ (fW W = 0 ↔ W = 1 ∨ W = -1)) ∧
    ∀ κ, 0 < κ →
      (∀ W0, ∃ W : ℝ → ℝ, W 0 = W0 ∧ Flow κ W) ∧
      ∀ W, Flow κ W →
        (∀ t, 0 ≤ t →
          HasDerivWithinAt (fun x => fW (W x)) (-κ * (-2 * W t * (1 - W t ^ 2)) ^ 2) (Ici 0) t) ∧
        (0 < W 0 → Tendsto W atTop (𝓝 1)) ∧ (W 0 < 0 → Tendsto W atTop (𝓝 (-1))) ∧
        (W 0 = 0 → ∀ t, 0 ≤ t → W t = 0) := by
  refine ⟨?_, fun g N r W hN hr => magnetic_energy g N r W hN hr,
    fun W => CFT.IXAssembly.ix33_landau_global_minima.1 W, fun κ hκ => ⟨flow_exists hκ.le, fun W hW =>
      ⟨fun t ht => flow_energy hW ht, flow_condenses hκ hW, fun h0 => ?_, fun h0 t ht => ?_⟩⟩⟩
  · obtain ⟨r1, r2, a1, a2, a3, e1, e2⟩ := two_branches hQ hT hmax
    have p1 : 0 < r1 := hQ.trans a1
    have h12 : r1 < r2 := a2.trans a3
    have p2 : 0 < r2 := p1.trans h12
    have heq : (r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2) = (r2 - Q ^ 2 / r2) / (4 * π * r2 ^ 2) :=
      e1.trans e2.symm
    have hst := CFT.IXAssembly.ix33_small_branch_preferred_and_stable r1 r2 Q p1 h12 hQ.ne' heq
    have hw := (CFT.MagneticCanonical.ix33_canonical_and_condensation r1 r2 Q (1 / T0) 1 p1 h12 hQ.ne'
      heq (one_div_pos.2 hT) (by
        have : (r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2) = T0 := e1
        rw [this]; exact one_div_mul_cancel hT.ne') one_pos).1
    have hI : CFT.FixThermo.Imag (1 / T0) r1 Q < CFT.FixThermo.Imag (1 / T0) r2 Q := by
      have := exp_lt_exp.1 hw
      linarith
    have hn := small_branch_to_neck hQ hT a1 a2 e1
    refine ⟨r1, r2, a1, a2, a3, fun r hr => ⟨fun h => ?_, ?_⟩, hI, saddle_dominance hI,
      hst.2.2.2.1, hst.2.2.2.2, hn.1, hn.2⟩
    · exact at_most_two Q T0 p1 p2 hr h12.ne e1 e2 h
    · rintro (h | h)
      · rw [h]; exact e1
      · rw [h]; exact e2
  · have h := (flow_condenses hκ (flow_neg hW) (by linarith : 0 < -W 0)).neg
    simpa only [neg_neg] using h
  · have h := flow_exact hW ht
    rw [h0, zero_pow two_ne_zero, zero_mul, zero_mul, add_zero, mul_one] at h
    exact (pow_eq_zero_iff two_ne_zero).1 h

end CFT.PhaseSelection
