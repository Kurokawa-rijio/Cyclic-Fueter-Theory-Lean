/-
  IX.14 の段 2：円板を一周する閉じた曲線と、境界の作用の極限。

  周期 β の関数 σ で ∫₀^β e^σ = 2π となるもの（θ′ = e^σ、θ は円周の向きを保つ取り直し）をとる。
  * `closing`：ε²M² < 1 のとき、定数 0 ≤ c ≤ −½log(1 − ε²M²)（M は |σ′| の上界）があって、σ + c からつくる曲線の角度は
    ちょうど 2π 進む。`closed_curve`：この曲線は (θ, ρ) ↦ (θ + 2π, ρ) を除いて周期 β をもつ（閉じている）。
  * `Kd_limit`：c(ε) → 0 なら (K − 1)/ε² → sg = σ″ − σ′²/2 + e^{2σ}/2。
  * `theta_limit`：始点をそろえると、各点で θ_ε → θ。
  * `sch_tan`：cos(θ/2) ≠ 0 の点で sg = Sch(tan(θ/2))。cos(θ/2) = 0 の点では tan が発散するので、極限は sg で述べる。
  * `disk_action_limit`：φ_b = φ_r/ε、ds = √g(γ′, γ′) du として ∫₀^β φ_b(K − 1)ds → φ_r∫₀^β sg du。
  * `saddle_value`：σ = log(2π/β)（定数。θ = 2πu/β にあたる）では φ_r∫₀^β sg du = 2π²φ_r/β。
  c(ε) → 0 となる選び方と、全体のまとめは `SchwarzianReparam`。
  範囲：σ は 2 階まで連続に微分できる。φ_r は定数。作用の符号と係数、バルクの項、位相の項（S₀）、停留点であることは含まない。
-/
import CFT.Quantum.SchwarzianDiskCurve
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace CFT.SchwDisk

open Real Filter Topology CFT.SchwBdy CFT.SchwClassical

variable {σ σ1 σ2 θ : ℝ → ℝ}

/-! ### 連続性 -/

theorem cont_qqinv (h : Continuous σ) : Continuous fun p : (ℝ × ℝ) × ℝ => (qq p.1.1 (fun t => σ t + p.1.2) p.2)⁻¹ := by
  refine Continuous.inv₀ ?_ fun p => (qq_pos _ _ _).ne'
  unfold qq
  fun_prop

theorem cont_ww (h : Continuous σ) (h1 : Continuous σ1) :
    Continuous fun p : (ℝ × ℝ) × ℝ => ww p.1.1 (fun t => σ t + p.1.2) σ1 p.2 := by
  have a := (cont_qqinv h).pow 2
  have b : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2 * σ1 p.2 ^ 2 := by fun_prop
  have d : Continuous fun p : (ℝ × ℝ) × ℝ => 1 - p.1.1 ^ 2 * σ1 p.2 ^ 2 * (qq p.1.1 (fun t => σ t + p.1.2) p.2)⁻¹ ^ 2 :=
    continuous_const.sub (b.mul a)
  unfold ww
  exact d.sqrt

theorem cont_ww_u (h : Continuous σ) (h1 : Continuous σ1) (ε c : ℝ) : Continuous fun u => ww ε (fun t => σ t + c) σ1 u := by
  have a : Continuous fun u => (qq ε (fun t => σ t + c) u)⁻¹ := by
    refine Continuous.inv₀ ?_ fun u => (qq_pos _ _ _).ne'
    unfold qq
    fun_prop
  have b : Continuous fun u => ε ^ 2 * σ1 u ^ 2 := by fun_prop
  exact (continuous_const.sub (b.mul (a.pow 2))).sqrt

theorem cont_integrand (h : Continuous σ) (h1 : Continuous σ1) (ε c : ℝ) :
    Continuous fun u => rexp (σ u + c) * ww ε (fun t => σ t + c) σ1 u := by
  have a : Continuous fun u => rexp (σ u + c) := Real.continuous_exp.comp (h.add continuous_const)
  exact a.mul (cont_ww_u h h1 ε c)

/-- 角度の進み（定義） -/
noncomputable def adv (σ σ1 : ℝ → ℝ) (v : ℝ) (p : ℝ × ℝ) : ℝ := ∫ u in (0 : ℝ)..v, rexp (σ u + p.2) * ww p.1 (fun t => σ t + p.2) σ1 u

theorem cont_adv (h : Continuous σ) (h1 : Continuous σ1) (v : ℝ) : Continuous (adv σ σ1 v) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : ℝ × ℝ) (u : ℝ) =>
    rexp (σ u + p.2) * ww p.1 (fun t => σ t + p.2) σ1 u) ?_ 0 v
  have a : Continuous fun p : (ℝ × ℝ) × ℝ => rexp (σ p.2 + p.1.2) := by fun_prop
  exact a.mul (cont_ww h h1)

theorem ww_zero (σ σ1 : ℝ → ℝ) (u : ℝ) : ww 0 σ σ1 u = 1 := by simp [ww]

theorem qq_zero (σ : ℝ → ℝ) (u : ℝ) : qq 0 σ u = 1 := by simp [qq]

theorem adv_zero (σ σ1 : ℝ → ℝ) (v : ℝ) : adv σ σ1 v (0, 0) = ∫ u in (0 : ℝ)..v, rexp (σ u) := by
  unfold adv
  refine intervalIntegral.integral_congr fun u _ => ?_
  show rexp (σ u + 0) * ww 0 (fun t => σ t + 0) σ1 u = rexp (σ u)
  rw [ww_zero, add_zero, mul_one]

/-! ### 閉じた曲線 -/

theorem ww_le_one (ε : ℝ) (σ σ1 : ℝ → ℝ) (u : ℝ) : ww ε σ σ1 u ≤ 1 := by
  have h : 0 ≤ ε ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 2 := by positivity
  calc ww ε σ σ1 u ≤ √1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

theorem le_ww {ε M u : ℝ} (hM : |σ1 u| ≤ M) : √(1 - ε ^ 2 * M ^ 2) ≤ ww ε σ σ1 u := by
  unfold ww
  refine Real.sqrt_le_sqrt ?_
  have a : (qq ε σ u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_qq ε σ u)
  have b : 0 < (qq ε σ u)⁻¹ := inv_pos.mpr (qq_pos ε σ u)
  have c : (qq ε σ u)⁻¹ ^ 2 ≤ 1 := by nlinarith
  have d : σ1 u ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM 2
  have e : ε ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 2 ≤ ε ^ 2 * σ1 u ^ 2 := mul_le_of_le_one_right (by positivity) c
  have f : ε ^ 2 * σ1 u ^ 2 ≤ ε ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left d (sq_nonneg ε)
  linarith

/-- 角度がちょうど 2π 進むように σ をずらす定数 -/
theorem closing {β ε M : ℝ} (hβ : 0 < β) (h : Continuous σ) (h1 : Continuous σ1) (hM : ∀ u, |σ1 u| ≤ M) (hs : ε ^ 2 * M ^ 2 < 1)
    (hn : ∫ u in (0 : ℝ)..β, rexp (σ u) = 2 * π) :
    ∃ c, 0 ≤ c ∧ c ≤ -(Real.log (1 - ε ^ 2 * M ^ 2) / 2) ∧ adv σ σ1 β (ε, c) = 2 * π := by
  have k0 : 0 < 1 - ε ^ 2 * M ^ 2 := by linarith
  have k1 : 1 - ε ^ 2 * M ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ε * M)]
  set C : ℝ := -(Real.log (1 - ε ^ 2 * M ^ 2) / 2) with hC
  have C0 : 0 ≤ C := by
    have := Real.log_nonpos k0.le k1
    rw [hC]
    linarith
  have eC : rexp C * √(1 - ε ^ 2 * M ^ 2) = 1 := by
    have : √(1 - ε ^ 2 * M ^ 2) = rexp (Real.log (1 - ε ^ 2 * M ^ 2) / 2) := by
      rw [← Real.log_sqrt k0.le, Real.exp_log (Real.sqrt_pos.mpr k0)]
    rw [this, ← Real.exp_add, hC, neg_add_cancel, Real.exp_zero]
  have cp : Continuous fun c : ℝ => ((ε, c) : ℝ × ℝ) := by fun_prop
  have cf : Continuous fun c => adv σ σ1 β (ε, c) := (cont_adv h h1 β).comp cp
  have ci := cont_integrand h h1 ε
  have ce : Continuous fun u => rexp (σ u) := Real.continuous_exp.comp h
  have lo : adv σ σ1 β (ε, 0) ≤ 2 * π := by
    rw [← hn]
    refine intervalIntegral.integral_mono_on hβ.le ((ci 0).intervalIntegrable _ _) (ce.intervalIntegrable _ _) fun u _ => ?_
    beta_reduce
    rw [add_zero]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (ww_le_one _ _ _ _)
  have hi : 2 * π ≤ adv σ σ1 β (ε, C) := by
    rw [← hn]
    refine intervalIntegral.integral_mono_on hβ.le (ce.intervalIntegrable _ _) ((ci C).intervalIntegrable _ _) fun u _ => ?_
    beta_reduce
    have a := mul_le_mul_of_nonneg_left (le_ww (σ := fun t => σ t + C) (ε := ε) (hM u)) (Real.exp_pos (σ u + C)).le
    refine le_trans (le_of_eq ?_) a
    rw [Real.exp_add, mul_assoc, eC, mul_one]
  obtain ⟨c, hc, e⟩ := intermediate_value_Icc C0 cf.continuousOn ⟨lo, hi⟩
  exact ⟨c, hc.1, hc.2, e⟩

/-- σ が周期 β をもち、角度がちょうど 2π 進むなら、曲線は閉じている：ρ は周期 β、θ は一周で 2π 増える -/
theorem closed_curve {β ε : ℝ} (h : Continuous σ) (h1 : Continuous σ1) (hp : ∀ u, σ (u + β) = σ u) (hp1 : ∀ u, σ1 (u + β) = σ1 u)
    (hθ : ∀ t, HasDerivAt θ (rexp (σ t) * ww ε σ σ1 t) t) (ha : adv σ σ1 β (ε, 0) = 2 * π) (u : ℝ) :
    rho ε σ (u + β) = rho ε σ u ∧ θ (u + β) = θ u + 2 * π := by
  refine ⟨by unfold rho; rw [hp], ?_⟩
  have per : ∀ t, rexp (σ (t + β)) * ww ε σ σ1 (t + β) = rexp (σ t) * ww ε σ σ1 t := fun t => by
    unfold ww qq
    rw [hp, hp1]
  have hd : ∀ t, HasDerivAt (fun s => θ (s + β) - θ s) 0 t := fun t => by
    have a := (hθ (t + β)).comp_add_const t β
    refine (a.sub (hθ t)).congr_deriv ?_
    rw [per, sub_self]
  have c := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) u 0
  have i : ∫ s in (0 : ℝ)..β, rexp (σ s) * ww ε σ σ1 s = θ β - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hθ t)
      (((Real.continuous_exp.comp h).mul ((cont_ww h h1).comp (by fun_prop : Continuous fun u : ℝ => (((ε, 0), u) : (ℝ × ℝ) × ℝ)) |>.congr
        fun u => by show ww ε (fun t => σ t + 0) σ1 u = ww ε σ σ1 u; simp only [add_zero])).intervalIntegrable _ _)
  have j : adv σ σ1 β (ε, 0) = θ β - θ 0 := by
    rw [← i]
    unfold adv
    simp only [add_zero]
  beta_reduce at c
  rw [zero_add] at c
  linarith

/-! ### 極限 -/

/-- 極限の密度 σ″ − σ′²/2 + e^{2σ}/2（定義） -/
noncomputable def sg (σ σ1 σ2 : ℝ → ℝ) (u : ℝ) : ℝ := σ2 u - σ1 u ^ 2 / 2 + rexp (σ u) ^ 2 / 2

theorem kd_tendsto (h : Continuous σ) (h1 : Continuous σ1) (σ2 : ℝ → ℝ) (u : ℝ) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => kd ε (fun t => σ t + c ε) σ1 σ2 u) (𝓝[>] 0) (𝓝 (sg σ σ1 σ2 u)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun ε : ℝ => (((ε, c ε), u) : (ℝ × ℝ) × ℝ)) (𝓝[>] 0) (𝓝 ((0, 0), u)) :=
    (he.prod_mk_nhds hc).prod_mk_nhds tendsto_const_nhds
  have q : Tendsto (fun ε => (qq ε (fun t => σ t + c ε) u)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have := ((cont_qqinv h).tendsto ((0, 0), u)).comp hp
    simp only [qq_zero, inv_one] at this
    exact this
  have w : Tendsto (fun ε => ww ε (fun t => σ t + c ε) σ1 u) (𝓝[>] 0) (𝓝 1) := by
    have := ((cont_ww h h1).tendsto ((0, 0), u)).comp hp
    simp only [ww_zero] at this
    exact this
  have q' : Tendsto (fun ε => qq ε (fun t => σ t + c ε) u) (𝓝[>] 0) (𝓝 1) := by
    have := q.inv₀ one_ne_zero
    simp only [inv_inv, inv_one] at this
    exact this
  have E : Tendsto (fun ε => rexp (σ u + c ε)) (𝓝[>] 0) (𝓝 (rexp (σ u))) := by
    have := (Real.continuous_exp.tendsto (σ u + 0)).comp (tendsto_const_nhds.add hc)
    rw [add_zero] at this
    exact this
  have a := ((E.pow 2).sub (tendsto_const_nhds (x := σ1 u ^ 2))).div ((w.mul q').add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  have b := (((tendsto_const_nhds (x := σ2 u)).mul q).sub ((((he.pow 2).mul (E.pow 2)).mul (tendsto_const_nhds (x := σ1 u ^ 2))).mul (q.pow 3))).mul
    (w.inv₀ one_ne_zero)
  have r := a.add b
  have e : (rexp (σ u) ^ 2 - σ1 u ^ 2) / (1 * 1 + 1) + (σ2 u * 1 - 0 ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * 1 ^ 3) * 1⁻¹ = sg σ σ1 σ2 u := by
    unfold sg
    norm_num
    ring
  rw [e] at r
  exact r

theorem small_pt {M : ℝ} (hM : ∀ u, |σ1 u| ≤ M) {ε : ℝ} (hs : ε ^ 2 * M ^ 2 < 3 / 4) (u : ℝ) : ε ^ 2 * σ1 u ^ 2 < 1 := by
  have d : σ1 u ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM u) 2
  nlinarith [sq_nonneg ε]

theorem small_ev (M : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * M ^ 2 < 3 / 4 := by
  have h : Continuous fun ε : ℝ => ε ^ 2 * M ^ 2 := by fun_prop
  have h2 := h.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
  exact (h2.eventually (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds

/-- (K − 1)/ε² → σ″ − σ′²/2 + e^{2σ}/2 -/
theorem Kd_limit {M : ℝ} (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) (hM : ∀ u, |σ1 u| ≤ M)
    {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (TT : ℝ → ℝ → ℝ)
    (hT : ∀ ε t, HasDerivAt (TT ε) (rexp (σ t + c ε) * ww ε (fun s => σ s + c ε) σ1 t) t) (u : ℝ) :
    Tendsto (fun ε => (Kd (curve (TT ε) (rho ε fun s => σ s + c ε)) u - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (sg σ σ1 σ2 u)) := by
  have c0 : Continuous σ := continuous_iff_continuousAt.mpr fun t => (h0 t).continuousAt
  have c1 : Continuous σ1 := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  refine (kd_tendsto c0 c1 σ2 u hc).congr' ?_
  filter_upwards [small_ev M, self_mem_nhdsWithin] with ε hs hε
  exact (Kd_sub_one (σ := fun s => σ s + c ε) hε (fun t => (h0 t).add_const (c ε)) h1 (hT ε) (small_pt hM hs u)).symm

/-- 角度の極限 θ_ε → θ -/
theorem theta_limit (h0 : Continuous σ) (h1 : Continuous σ1) (hθ : ∀ t, HasDerivAt θ (rexp (σ t)) t)
    {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (TT : ℝ → ℝ → ℝ)
    (hT : ∀ ε t, HasDerivAt (TT ε) (rexp (σ t + c ε) * ww ε (fun s => σ s + c ε) σ1 t) t) (hT0 : ∀ ε, TT ε 0 = θ 0) (u : ℝ) :
    Tendsto (fun ε => TT ε u) (𝓝[>] 0) (𝓝 (θ u)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have a := ((cont_adv h0 h1 u).tendsto (0, 0)).comp (he.prod_mk_nhds hc)
  rw [adv_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hθ t) ((Real.continuous_exp.comp h0).intervalIntegrable _ _)] at a
  have b := a.add_const (θ 0)
  rw [sub_add_cancel] at b
  refine b.congr fun ε => ?_
  have ci := cont_integrand h0 h1 ε (c ε)
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u) (fun t _ => hT ε t) (ci.intervalIntegrable _ _)
  show adv σ σ1 u (ε, c ε) + θ 0 = TT ε u
  unfold adv
  rw [i, hT0]
  ring

/-- cos(θ/2) ≠ 0 の点では、極限の密度は tan(θ/2) の Schwarz 微分 -/
theorem sch_tan (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) (hθ : ∀ t, HasDerivAt θ (rexp (σ t)) t)
    {u : ℝ} (hu : cos (θ u / 2) ≠ 0) : sch (fun t => tan (θ t / 2)) u = sg σ σ1 σ2 u := by
  have cθ : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hθ t).continuousAt
  have ev : ∀ᶠ t in 𝓝 u, cos (θ t / 2) ≠ 0 :=
    ((Real.continuous_cos.comp (cθ.div_const 2)).continuousAt.eventually_ne hu)
  have d1 : ∀ t, cos (θ t / 2) ≠ 0 → HasDerivAt (fun s => tan (θ s / 2)) (rexp (σ t) * (1 + tan (θ t / 2) ^ 2) / 2) t := fun t ht => by
    refine ((Real.hasDerivAt_tan ht).comp t ((hθ t).div_const 2)).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have d2 : ∀ t, cos (θ t / 2) ≠ 0 → HasDerivAt (fun s => rexp (σ s) * (1 + tan (θ s / 2) ^ 2) / 2)
      (rexp (σ t) * (1 + tan (θ t / 2) ^ 2) / 2 * (σ1 t + rexp (σ t) * tan (θ t / 2))) t := fun t ht => by
    refine (((h0 t).exp.mul (((d1 t ht).pow 2).const_add 1)).div_const 2).congr_deriv ?_
    push_cast
    ring
  have d3 : HasDerivAt (fun s => rexp (σ s) * (1 + tan (θ s / 2) ^ 2) / 2 * (σ1 s + rexp (σ s) * tan (θ s / 2)))
      (rexp (σ u) * (1 + tan (θ u / 2) ^ 2) / 2 * (σ1 u + rexp (σ u) * tan (θ u / 2)) * (σ1 u + rexp (σ u) * tan (θ u / 2))
        + rexp (σ u) * (1 + tan (θ u / 2) ^ 2) / 2 * (σ2 u + (rexp (σ u) * σ1 u * tan (θ u / 2)
          + rexp (σ u) * (rexp (σ u) * (1 + tan (θ u / 2) ^ 2) / 2)))) u :=
    (d2 u hu).mul ((h1 u).add ((h0 u).exp.mul (d1 u hu)))
  have e1 : deriv (fun t => tan (θ t / 2)) =ᶠ[𝓝 u] fun s => rexp (σ s) * (1 + tan (θ s / 2) ^ 2) / 2 := ev.mono fun t ht => (d1 t ht).deriv
  have e2 : deriv (deriv fun t => tan (θ t / 2)) =ᶠ[𝓝 u] fun s => rexp (σ s) * (1 + tan (θ s / 2) ^ 2) / 2 * (σ1 s + rexp (σ s) * tan (θ s / 2)) := by
    filter_upwards [e1.eventually_nhds, ev] with t ht hc
    exact (Filter.EventuallyEq.deriv_eq ht).trans (d2 t hc).deriv
  unfold sch
  rw [e2.deriv_eq, d3.deriv, e2.self_of_nhds, e1.self_of_nhds]
  beta_reduce
  unfold sg
  have p1 : rexp (σ u) ≠ 0 := (Real.exp_pos _).ne'
  have p2 : 1 + tan (θ u / 2) ^ 2 ≠ 0 := by positivity
  generalize tan (θ u / 2) = x at p2 ⊢
  generalize rexp (σ u) = E at p1 ⊢
  have p3 : E * (1 + x ^ 2) / 2 ≠ 0 := div_ne_zero (mul_ne_zero p1 p2) two_ne_zero
  have q1 : E * (1 + x ^ 2) / 2 * (σ1 u + E * x) / (E * (1 + x ^ 2) / 2) = σ1 u + E * x := mul_div_cancel_left₀ _ p3
  have q2 : (E * (1 + x ^ 2) / 2 * (σ1 u + E * x) * (σ1 u + E * x) + E * (1 + x ^ 2) / 2 * (σ2 u + (E * σ1 u * x + E * (E * (1 + x ^ 2) / 2))))
      / (E * (1 + x ^ 2) / 2) = (σ1 u + E * x) * (σ1 u + E * x) + (σ2 u + (E * σ1 u * x + E * (E * (1 + x ^ 2) / 2))) := by
    rw [mul_assoc, ← mul_add, mul_div_cancel_left₀ _ p3]
  rw [q1, q2]
  ring

/-- 境界の作用の極限：φ_b = φ_r/ε、ds = √g(γ′, γ′) du -/
theorem disk_action_limit {M : ℝ} (φr β : ℝ) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) (h2 : Continuous σ2)
    (hM : ∀ u, |σ1 u| ≤ M) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (TT : ℝ → ℝ → ℝ)
    (hT : ∀ ε t, HasDerivAt (TT ε) (rexp (σ t + c ε) * ww ε (fun s => σ s + c ε) σ1 t) t) :
    Tendsto (fun ε => ∫ u in (0 : ℝ)..β, φr / ε * (Kd (curve (TT ε) (rho ε fun s => σ s + c ε)) u - 1)
        * √(gIp dg (curve (TT ε) (rho ε fun s => σ s + c ε) u) (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) u)
          (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) u))) (𝓝[>] 0)
      (𝓝 (φr * ∫ u in (0 : ℝ)..β, sg σ σ1 σ2 u)) := by
  have c0 : Continuous σ := continuous_iff_continuousAt.mpr fun t => (h0 t).continuousAt
  have c1 : Continuous σ1 := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  have hc1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ε < 1 := hc.eventually (gt_mem_nhds one_pos)
  have main : Tendsto (fun ε => ∫ u in (0 : ℝ)..β, φr * kd ε (fun s => σ s + c ε) σ1 σ2 u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..β, φr * sg σ σ1 σ2 u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u => |φr| * (rexp (σ u + 1) ^ 2 + σ1 u ^ 2 + (|σ2 u| + σ1 u ^ 2) * 2)) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      have ip : Continuous fun u : ℝ => (((ε, c ε), u) : (ℝ × ℝ) × ℝ) := by fun_prop
      have mw : Measurable fun u => ww ε (fun s => σ s + c ε) σ1 u := ((cont_ww c0 c1).comp ip).measurable
      have mqi : Measurable fun u => (qq ε (fun s => σ s + c ε) u)⁻¹ := ((cont_qqinv c0).comp ip).measurable
      have mq : Measurable fun u => qq ε (fun s => σ s + c ε) u := by simpa only [inv_inv] using mqi.inv
      have mE : Measurable fun u => rexp (σ u + c ε) := (Real.continuous_exp.comp (c0.add continuous_const)).measurable
      exact (measurable_const.mul ((((mE.pow_const 2).sub (c1.measurable.pow_const 2)).div ((mw.mul mq).add measurable_const)).add
        (((h2.measurable.mul mqi).sub (((measurable_const.mul (mE.pow_const 2)).mul (c1.measurable.pow_const 2)).mul (mqi.pow_const 3))).mul
          mw.inv))).aestronglyMeasurable
    · filter_upwards [small_ev M, hc1] with ε hs hcε
      filter_upwards with u _
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hw : 1 / 2 ≤ ww ε (fun s => σ s + c ε) σ1 u :=
        (Real.le_sqrt_of_sq_le (by linarith)).trans (le_ww (σ := fun s => σ s + c ε) (ε := ε) (hM u))
      have hq := qq_pos ε (fun s => σ s + c ε) u
      have hi1 : (qq ε (fun s => σ s + c ε) u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_qq _ _ _)
      have hi0 : 0 < (qq ε (fun s => σ s + c ε) u)⁻¹ := inv_pos.mpr hq
      have hE : rexp (σ u + c ε) ^ 2 ≤ rexp (σ u + 1) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) 2
      have hA : ε ^ 2 * rexp (σ u + c ε) ^ 2 * (qq ε (fun s => σ s + c ε) u)⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity), qq_sq]
        linarith
      have hA0 : 0 ≤ ε ^ 2 * rexp (σ u + c ε) ^ 2 * (qq ε (fun s => σ s + c ε) u)⁻¹ ^ 2 := by positivity
      unfold kd
      refine (abs_add _ _).trans (add_le_add ?_ ?_)
      · have hd : 1 ≤ ww ε (fun s => σ s + c ε) σ1 u * qq ε (fun s => σ s + c ε) u + 1 := by
          have := mul_pos (lt_of_lt_of_le (by norm_num) hw) hq
          linarith
        rw [abs_div, abs_of_pos (by linarith : 0 < ww ε (fun s => σ s + c ε) σ1 u * qq ε (fun s => σ s + c ε) u + 1)]
        refine (div_le_self (abs_nonneg _) hd).trans ((abs_sub _ _).trans ?_)
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        linarith
      · rw [abs_mul]
        have hwi : |(ww ε (fun s => σ s + c ε) σ1 u)⁻¹| ≤ 2 := by
          rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hw))]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hw
          norm_num at this ⊢
          exact this
        refine mul_le_mul ?_ hwi (abs_nonneg _) (by positivity)
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hi0]
          exact mul_le_of_le_one_right (abs_nonneg _) hi1
        · have e : ε ^ 2 * rexp (σ u + c ε) ^ 2 * σ1 u ^ 2 * (qq ε (fun s => σ s + c ε) u)⁻¹ ^ 3
              = σ1 u ^ 2 * (ε ^ 2 * rexp (σ u + c ε) ^ 2 * (qq ε (fun s => σ s + c ε) u)⁻¹ ^ 2 * (qq ε (fun s => σ s + c ε) u)⁻¹) := by ring
          show |ε ^ 2 * rexp (σ u + c ε) ^ 2 * σ1 u ^ 2 * (qq ε (fun s => σ s + c ε) u)⁻¹ ^ 3| ≤ σ1 u ^ 2
          rw [e, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (sq_nonneg _) (mul_le_one₀ hA hi0.le hi1)
    · have : Continuous fun u => |φr| * (rexp (σ u + 1) ^ 2 + σ1 u ^ 2 + (|σ2 u| + σ1 u ^ 2) * 2) := by fun_prop
      exact this.intervalIntegrable _ _
    · filter_upwards with u _
      exact (kd_tendsto c0 c1 σ2 u hc).const_mul φr
  rw [← intervalIntegral.integral_const_mul]
  refine main.congr' ?_
  filter_upwards [small_ev M, self_mem_nhdsWithin] with ε hs hε
  have hε0 : (0 : ℝ) < ε := hε
  refine intervalIntegral.integral_congr fun u _ => ?_
  beta_reduce
  have a := (disk_curve (σ := fun s => σ s + c ε) hε0 (fun t => (h0 t).add_const (c ε)) h1 (hT ε) (small_pt hM hs u)).1
  have b := Kd_sub_one (σ := fun s => σ s + c ε) hε0 (fun t => (h0 t).add_const (c ε)) h1 (hT ε) (small_pt hM hs u)
  rw [a, Real.sqrt_sq (inv_pos.mpr hε0).le, ← b]
  ring

/-- θ = 2πu/β（σ = log(2π/β)）での値：2π²φ_r/β -/
theorem saddle_value (φr : ℝ) {β : ℝ} (hβ : 0 < β) :
    (∫ u in (0 : ℝ)..β, rexp (Real.log (2 * π / β))) = 2 * π ∧
    φr * ∫ u in (0 : ℝ)..β, sg (fun _ => Real.log (2 * π / β)) (fun _ => 0) (fun _ => 0) u = 2 * π ^ 2 * φr / β := by
  have h : 0 < 2 * π / β := div_pos (mul_pos two_pos Real.pi_pos) hβ
  have hb := hβ.ne'
  unfold sg
  simp only [intervalIntegral.integral_const, smul_eq_mul, Real.exp_log h]
  constructor
  · field_simp
  · field_simp
    ring

end CFT.SchwDisk
