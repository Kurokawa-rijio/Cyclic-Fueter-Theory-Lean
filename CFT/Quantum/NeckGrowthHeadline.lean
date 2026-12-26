/-
  XI.1（2）：首の不安定性の時間スケール。見出しの組立て。

  首 Ω = ℓ/sin χ の線形化した Yang–Mills の方程式（X.11 の残差 `wRes` の、W = 0 での実際の微分）をみたし、接合 χ = u_c、π − u_c で 0 になる
  モード W(η, χ) = e^{λη}v(χ − π/2) が実際にあり、λ² ≥ (3/4 − π²/16)e^{2(L/ℓ − 4)}/π²。L/ℓ ≥ 13/2 なら λ ≥ 1。
  時計（X.9）：共通なのは初期の断面からのガウス時間で、共形時間 η ではない。首の中心 χ = π/2 では Ω = ℓ なのでガウス時間は t = ℓη、帽子では t = ℓ sin η で、
  帽子がつぶれるのは t = ∫₀^{π/2} ℓ cos η dη = ℓ。その間に首の η は 1 だけ進むので、首の中心で見たモードは e^λ ≥ e 倍になる。
  範囲：線形のゆらぎ。接合で W のゆらぎが 0 という境界条件は、モードの選び方として課している。
-/
import CFT.Quantum.NeckGrowthMode
import CFT.Quantum.NeckLinearModes
import CFT.Quantum.NumericCertificationAssembly

set_option maxHeartbeats 1000000

namespace CFT.NeckGrowth

open Real Set Filter Topology CFT.LinearOde CFT.DAlembert CFT.Residual CFT.NeckIsometry CFT.ConformalEinstein
open CFT.CapLinear (wRes eymRes)

/-- 補題（中）：変数分離した関数の偏微分 -/
theorem sep_partials {f g : ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ} (hf : HasDerivAt f a p.1) (hg : HasDerivAt g b p.2) :
    pE (fun q => f q.1 * g q.2) p = a * g p.2 ∧ pC (fun q => f q.1 * g q.2) p = f p.1 * b := by
  have F1 : HasFDerivAt (fun q : ℝ × ℝ => f q.1) _ p :=
    hf.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have F2 : HasFDerivAt (fun q : ℝ × ℝ => g q.2) _ p :=
    hg.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have F : HasFDerivAt (fun q : ℝ × ℝ => f q.1 * g q.2) _ p := F1.mul F2
  unfold pE pC
  rw [F.fderiv]
  constructor
  · show f p.1 • ((0 : ℝ) • b) + g p.2 • ((1 : ℝ) • a) = _
    simp only [smul_eq_mul]
    ring
  · show f p.1 • ((1 : ℝ) • b) + g p.2 • ((0 : ℝ) • a) = _
    simp only [smul_eq_mul]
    ring

/-- モードの場 W(η, χ) = e^{λη} v(χ − π/2)（定義） -/
noncomputable def modeW (lam : ℝ) (v : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := exp (lam * q.1) * v (q.2 - π / 2)

theorem exp_d (lam t : ℝ) : HasDerivAt (fun η => exp (lam * η)) (lam * exp (lam * t)) t :=
  (((hasDerivAt_id' t).const_mul lam).exp).congr_deriv (by ring)

/-- 定理（重）：モードの場は C² 級で、w_ηη − w_χχ = (λ² − q(χ − π/2))w をみたす -/
theorem modeW_eq {q v w : ℝ → ℝ} (hq : Continuous q) (hs : IsSol q v w) (lam : ℝ) :
    ContDiff ℝ 2 (modeW lam v) ∧ ∀ p : ℝ × ℝ, pE (pE (modeW lam v)) p - pC (pC (modeW lam v)) p
      = (lam ^ 2 - q (p.2 - π / 2)) * modeW lam v p := by
  have ev : deriv v = w := funext fun x => (hs x).1.deriv
  have ew : deriv w = fun x => q x * v x := funext fun x => (hs x).2.deriv
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hs x).1.continuousAt
  have w1 : ContDiff ℝ 1 w := contDiff_one_iff_deriv.2 ⟨fun x => (hs x).2.differentiableAt, by rw [ew]; exact hq.mul cv⟩
  have v2 : ContDiff ℝ 2 v := by
    have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f₂ := v)).2 ⟨fun x => (hs x).1.differentiableAt, by simp, by rw [ev]; exact w1⟩
    rwa [one_add_one_eq_two] at this
  have dv : ∀ t : ℝ, HasDerivAt (fun χ : ℝ => v (χ - π / 2)) (w (t - π / 2)) t := fun t =>
    ((hs (t - π / 2)).1.comp t ((hasDerivAt_id' t).sub_const (π / 2))).congr_deriv (mul_one _)
  have dw : ∀ t : ℝ, HasDerivAt (fun χ : ℝ => w (χ - π / 2)) (q (t - π / 2) * v (t - π / 2)) t := fun t =>
    ((hs (t - π / 2)).2.comp t ((hasDerivAt_id' t).sub_const (π / 2))).congr_deriv (mul_one _)
  refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul (v2.comp (contDiff_snd.sub contDiff_const)), fun p => ?_⟩
  have a1 : pE (modeW lam v) = fun q => lam * exp (lam * q.1) * v (q.2 - π / 2) :=
    funext fun p => (sep_partials (f := fun η => exp (lam * η)) (g := fun χ => v (χ - π / 2)) (exp_d lam p.1) (dv p.2)).1
  have a2 : pC (modeW lam v) = fun q => exp (lam * q.1) * w (q.2 - π / 2) :=
    funext fun p => (sep_partials (f := fun η => exp (lam * η)) (g := fun χ => v (χ - π / 2)) (exp_d lam p.1) (dv p.2)).2
  rw [a1, a2, (sep_partials (f := fun η => lam * exp (lam * η)) (g := fun χ => v (χ - π / 2))
      ((exp_d lam p.1).const_mul lam) (dv p.2)).1,
    (sep_partials (f := fun η => exp (lam * η)) (g := fun χ => w (χ - π / 2)) (exp_d lam p.1) (dw p.2)).2]
  unfold modeW
  ring

/-- 見出し XI.1（定理・重）。首の半分の固有の長さ L、接合 sin u_c = 1/cosh(L/ℓ)、L/ℓ ≥ 5。次をみたす λ > 0 と W がある。
    (1) (3/4 − π²/16)e^{2(L/ℓ − 4)}/π² ≤ λ² ≤ cosh²(L/ℓ)
    (2) W は帯で C² 級、接合の内側で正、接合で 0、W(η + δ, χ) = e^{λδ}W(η, χ)
    (3) 接合の内側で、W は首のまわりの線形化した Einstein–Yang–Mills の方程式の解：残差の、ε = 0 での実際の微分がすべて 0
    (4) 時計の材料：首の中心で Ω = ℓ、帽子の η = 0 から π/2 までの ∫Ω dη = ℓ（固有時間としての読みは X.9）
    (5) L/ℓ ≥ 13/2 なら λ ≥ 1 で、τ = ℓη が ℓ だけ進む間に W は e 倍以上になる -/
theorem xi1_headline {L l uc : ℝ} (hl : 0 < l) (huc : 0 < uc) (huc2 : uc ≤ π / 2) (hjoin : sin uc = 1 / cosh (L / l))
    (hL : 5 ≤ L / l) :
    ∃ (lam : ℝ) (W : ℝ × ℝ → ℝ), 0 < lam ∧
      ((3 / 4 - π ^ 2 / 16) * exp (2 * (L / l - 4)) / π ^ 2 ≤ lam ^ 2 ∧ lam ^ 2 ≤ cosh (L / l) ^ 2) ∧
      (ContDiffOn ℝ 2 W strip ∧ (∀ p : ℝ × ℝ, uc < p.2 → p.2 < π - uc → 0 < W p) ∧
        (∀ η, W (η, uc) = 0 ∧ W (η, π - uc) = 0) ∧ ∀ η δ χ, W (η + δ, χ) = exp (lam * δ) * W (η, χ)) ∧
      (∀ p : ℝ × ℝ, uc < p.2 → p.2 < π - uc →
        (∀ θ : ℝ, sin θ ≠ 0 → ∀ i j, HasDerivAt (fun ε => eymRes l (neckO l) (fun q => ε * W q) p θ i j) 0 0) ∧
          HasDerivAt (fun ε => wRes (fun q => ε * W q) p) 0 0) ∧
      ((∀ η, neckO l (η, π / 2) = l) ∧ ∫ η in (0 : ℝ)..(π / 2), l * cos η = l) ∧
      (13 / 2 ≤ L / l → 1 ≤ lam ∧ ∀ τ χ, uc < χ → χ < π - uc → exp 1 * W (τ / l, χ) ≤ W ((τ + l) / l, χ)) := by
  have hpi := pi_pos
  have hb := CFT.FixNeck.junction_near_boundary L l uc huc huc2 hjoin
  have hc : 0 < 3 / 4 - π ^ 2 / 16 := by nlinarith [pi_lt_d2]
  have hU : uc * exp 4 ≤ π * exp (4 - L / l) := by
    rw [show 4 - L / l = -(L / l) + 4 by ring, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (exp_pos 4).le
  have h1 : uc * exp 4 ≤ π / 2 := by
    refine hU.trans ?_
    have a1 : exp (4 - L / l) ≤ exp (-1) := exp_le_exp.2 (by linarith)
    have a2 : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
    nlinarith
  obtain ⟨κ, k1, k2, v, w, hs, v0, ev, hp, hz⟩ := neck_mode huc h1
  have sc : 0 < sin uc := sin_pos_of_pos_of_lt_pi huc (by linarith)
  have kl : (3 / 4 - π ^ 2 / 16) * exp (2 * (L / l - 4)) / π ^ 2 ≤ κ := by
    refine le_trans ?_ k1
    have e : (3 / 4 - π ^ 2 / 16) * exp (2 * (L / l - 4)) / π ^ 2 = (3 / 4 - (π / 4) ^ 2) / (π * exp (4 - L / l)) ^ 2 := by
      have e1 : exp (2 * (L / l - 4)) * exp (4 - L / l) ^ 2 = 1 := by
        rw [← exp_nat_mul, ← exp_add]
        convert exp_zero using 2
        push_cast
        ring
      have p0 := exp_pos (4 - L / l)
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (3 / 4 - π ^ 2 / 16) * π ^ 2 * e1
    rw [e]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ (by positivity) hU 2)
  have kp : 0 < κ := lt_of_lt_of_le (by positivity) kl
  have lsq : √κ ^ 2 = κ := sq_sqrt kp.le
  obtain ⟨cW, eW⟩ := modeW_eq (qN_cont sc κ) hs (√κ)
  have pos : ∀ p : ℝ × ℝ, uc < p.2 → p.2 < π - uc → 0 < modeW (√κ) v p := fun p a b =>
    mul_pos (exp_pos _) (hp _ (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hsh : ∀ η δ χ, modeW (√κ) v (η + δ, χ) = exp (√κ * δ) * modeW (√κ) v (η, χ) := fun η δ χ => by
    show exp (√κ * (η + δ)) * v (χ - π / 2) = exp (√κ * δ) * (exp (√κ * η) * v (χ - π / 2))
    rw [mul_add, exp_add]
    ring
  refine ⟨√κ, modeW (√κ) v, sqrt_pos.2 kp, ⟨by rw [lsq]; exact kl, ?_⟩, ⟨cW.contDiffOn, pos, fun η => ⟨?_, ?_⟩, hsh⟩, fun p a b => ?_,
    ⟨fun η => ?_, CFT.FixNeck.cap_collapse_time l⟩, fun hr => ?_⟩
  · rw [lsq]
    refine k2.trans (le_of_eq ?_)
    rw [hjoin, one_div, inv_inv]
  · show exp (√κ * η) * v (uc - π / 2) = 0
    rw [show uc - π / 2 = -(π / 2 - uc) by ring, ev, hz, mul_zero]
  · show exp (√κ * η) * v (π - uc - π / 2) = 0
    rw [show π - uc - π / 2 = π / 2 - uc by ring, hz, mul_zero]
  · have hp0 : p ∈ strip := ⟨huc.trans a, by linarith⟩
    obtain ⟨h1, h2⟩ := neck_linearized hl.ne' cW.contDiffOn hp0
    refine ⟨h1, h2.congr_deriv ?_⟩
    have mx : max (cos (p.2 - π / 2)) (sin uc) = sin p.2 := by
      rw [cos_sub_pi_div_two]
      refine max_eq_left ?_
      rcases le_total p.2 (π / 2) with h | h
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h a.le
      · rw [← sin_pi_sub p.2]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [eW p, lsq]
    unfold qN
    rw [mx]
    ring
  · show l / sin (π / 2) = l
    rw [sin_pi_div_two, div_one]
  · have o1 : 1 ≤ √κ := by
      rw [one_le_sqrt]
      exact (CFT.NumericCertification.growth_bound_one_at hr).trans kl
    refine ⟨o1, fun τ χ a b => ?_⟩
    rw [add_div, div_self hl.ne', hsh, mul_one]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 o1) (pos _ a b).le

end CFT.NeckGrowth

