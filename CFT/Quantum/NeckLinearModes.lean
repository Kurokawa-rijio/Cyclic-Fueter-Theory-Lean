/-
  鍵 K3（XV.6）：首のまわりの線形化した方程式には、ゲージでない解がある。

  首 Ω = ℓ/sin χ、W = 0 のまわりで、Ω を動かさず W = εw とする。Einstein の残差 16 成分は ε の偶関数なので、
  ε = 0 での微分は 0。Yang–Mills の残差の微分は w_ηη − w_χχ − w/sin²χ（`neck_linearized`）。
  k = √3/2 として
      w = e^{−kη + ½ log sin χ} cos(η/2 + k log sin χ)
  は帯の全体で w_ηη − w_χχ = w/sin²χ をみたし、0 でない（`neckMode_eq`）。
  したがって、帽子のまわりの剛性（X.11）は首のまわりでは成り立たない（`neck_not_rigid`）。
  種類：定理。微分は実際の偏微分で、残差は X.11 の `eymRes`・`wRes`。
-/
import CFT.Quantum.ConstraintUniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 1000000

namespace CFT.Residual

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein CFT.ReducedAction CFT.NeckIsometry
  CFT.CapLinear CFT.TraceKey

theorem even_deriv (a b d : ℝ) : HasDerivAt (fun ε : ℝ => a + b * (ε * ε) + d * (ε * ε * (ε * ε))) 0 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  refine (((h.mul h).const_mul b).const_add a |>.add (((h.mul h).mul (h.mul h)).const_mul d)).congr_deriv ?_
  ring

/-- 種類：定理（重）。首のまわりで W = εw とした残差の、ε = 0 での微分。Einstein の 16 成分は 0、
    Yang–Mills は w_ηη − w_χχ − w/sin²χ。仮定：ℓ ≠ 0、w は帯で C² 級 -/
theorem neck_linearized {l : ℝ} (hl : l ≠ 0) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w strip) {p : ℝ × ℝ}
    (hp : p ∈ strip) :
    (∀ θ : ℝ, sin θ ≠ 0 → ∀ i j, HasDerivAt (fun ε => eymRes l (neckO l) (fun q => ε * w q) p θ i j) 0 0) ∧
    HasDerivAt (fun ε => wRes (fun q => ε * w q) p)
      (pE (pE w) p - pC (pC w) p - w p * (sin p.2)⁻¹ ^ 2) 0 := by
  obtain ⟨η, χ⟩ := p
  have hO := isOpen_strip'
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  have hC2 : ContDiffOn ℝ 2 (neckO l) strip :=
    contDiffOn_const.div (Real.contDiff_sin.comp contDiff_snd).contDiffOn
      fun p hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  have hne : neckO l (η, χ) ≠ 0 := div_ne_zero hl hs
  have f := fun ε => const_first (diff_of_C2 hO hw hp) ε
  constructor
  · intro θ hθ i j
    have e : (fun ε => eymRes l (neckO l) (fun q => ε * w q) (η, χ) θ i j) = fun ε =>
        resT l (sin χ) (cos χ) (neckO l (η, χ)) (pE (neckO l) (η, χ)) (pC (neckO l) (η, χ))
          (pE (pE (neckO l)) (η, χ)) (pE (pC (neckO l)) (η, χ)) (pC (pC (neckO l)) (η, χ)) (ε * w (η, χ))
          (ε * pE w (η, χ)) (ε * pC w (η, χ)) (sin θ) i j := by
      funext ε
      rw [eymRes_eq hO l hC2 hp hs hθ hne, (f ε).1, (f ε).2]
    rw [e]
    generalize neckO l (η, χ) = O
    generalize pE (neckO l) (η, χ) = Oe
    generalize pC (neckO l) (η, χ) = Oc
    generalize pE (pE (neckO l)) (η, χ) = Oee
    generalize pE (pC (neckO l)) (η, χ) = Oec
    generalize pC (pC (neckO l)) (η, χ) = Occ
    generalize w (η, χ) = x
    generalize pE w (η, χ) = a
    generalize pC w (η, χ) = b
    generalize sin χ = S
    generalize cos χ = C
    generalize sin θ = u
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
    have h00 : HasDerivAt (fun ε => num00 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) 0 0 := by
      have q : (fun ε => num00 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) = fun ε =>
          num00 l S C O Oe Oc Oee Oec Occ 0 0 0 * O⁻¹ ^ 2
            + (-2 * (l * l) * ((a * a + b * b) * (S⁻¹ * S⁻¹) - x * x * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹)) * O⁻¹ ^ 2) * (ε * ε)
            + (-(l * l) * (x * x * (x * x)) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * O⁻¹ ^ 2) * (ε * ε * (ε * ε)) := by
        funext ε; unfold num00; ring
      rw [q]; exact even_deriv _ _ _
    have h01 : HasDerivAt (fun ε => num01 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) 0 0 := by
      have q : (fun ε => num01 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) = fun ε =>
          num01 l S C O Oe Oc Oee Oec Occ 0 0 0 * O⁻¹ ^ 2
            + (-4 * (l * l) * (a * b) * (S⁻¹ * S⁻¹) * O⁻¹ ^ 2) * (ε * ε) + 0 * (ε * ε * (ε * ε)) := by
        funext ε; unfold num01; ring
      rw [q]; exact even_deriv _ _ _
    have h11 : HasDerivAt (fun ε => num11 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) 0 0 := by
      have q : (fun ε => num11 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) = fun ε =>
          num11 l S C O Oe Oc Oee Oec Occ 0 0 0 * O⁻¹ ^ 2
            + (-2 * (l * l) * ((a * a + b * b) * (S⁻¹ * S⁻¹) + x * x * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹)) * O⁻¹ ^ 2) * (ε * ε)
            + ((l * l) * (x * x * (x * x)) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * O⁻¹ ^ 2) * (ε * ε * (ε * ε)) := by
        funext ε; unfold num11; ring
      rw [q]; exact even_deriv _ _ _
    have h22 : HasDerivAt (fun ε => num22 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) 0 0 := by
      have q : (fun ε => num22 l S C O Oe Oc Oee Oec Occ (ε * x) (ε * a) (ε * b) * O⁻¹ ^ 2) = fun ε =>
          num22 l S C O Oe Oc Oee Oec Occ 0 0 0 * O⁻¹ ^ 2
            + (2 * (l * l) * (x * x) * (S⁻¹ * S⁻¹) * O⁻¹ ^ 2) * (ε * ε)
            + (-(l * l) * (x * x * (x * x)) * (S⁻¹ * S⁻¹) * O⁻¹ ^ 2) * (ε * ε * (ε * ε)) := by
        funext ε; unfold num22; ring
      rw [q]; exact even_deriv _ _ _
    have h33 := (h22.const_mul (u ^ 2)).congr_deriv (mul_zero (u ^ 2))
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h0, h0, h01, h11, h0, h0, h0, h0, h22, h0, h0, h0, h0, h33]
  · have e : (fun ε => wRes (fun q => ε * w q) (η, χ)) = fun ε =>
        ε * (pE (pE w) (η, χ) - pC (pC w) (η, χ) - w (η, χ) * (sin χ)⁻¹ ^ 2)
          + ε * (ε * ε) * (w (η, χ) * (w (η, χ) * w (η, χ)) * (sin χ)⁻¹ ^ 2) := by
      funext ε
      obtain ⟨s1, -, s3⟩ := const_second hO hw hp ε
      unfold wRes
      rw [s1, s3]
      ring
    rw [e]
    have h := hasDerivAt_id' (0 : ℝ)
    refine ((h.mul_const _).add ((h.mul (h.mul h)).mul_const _)).congr_deriv ?_
    show 1 * _ + _ = pE (pE w) (η, χ) - pC (pC w) (η, χ) - w (η, χ) * (sin χ)⁻¹ ^ 2
    ring

/-- k = √3/2（定義） -/
noncomputable def kk : ℝ := √3 / 2

theorem kk_sq : kk * kk = 3 / 4 := by
  have h : √3 * √3 = (3 : ℝ) := mul_self_sqrt (by norm_num)
  unfold kk
  linear_combination (1 / 4 : ℝ) * h

/-- 包絡 e^{−kη + ½ log sin χ}（定義） -/
noncomputable def amp (q : ℝ × ℝ) : ℝ := exp (-(kk * q.1) + 1 / 2 * log (sin q.2))
/-- 位相 η/2 + k log sin χ（定義） -/
noncomputable def phs (q : ℝ × ℝ) : ℝ := q.1 / 2 + kk * log (sin q.2)
/-- 首の線形のモード（定義） -/
noncomputable def nP (q : ℝ × ℝ) : ℝ := amp q * cos (phs q)
/-- 相方（定義） -/
noncomputable def nQ (q : ℝ × ℝ) : ℝ := amp q * sin (phs q)

theorem log_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => log (sin q.2)) strip :=
  ContDiffOn.log (Real.contDiff_sin.comp contDiff_snd).contDiffOn
    fun _ hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'

theorem amp_smooth : ContDiffOn ℝ 2 amp strip :=
  Real.contDiff_exp.comp_contDiffOn
    ((contDiff_const.mul contDiff_fst).neg.contDiffOn.add (contDiffOn_const.mul log_smooth))

theorem phs_smooth : ContDiffOn ℝ 2 phs strip :=
  (contDiff_fst.div_const 2).contDiffOn.add (contDiffOn_const.mul log_smooth)

theorem nP_smooth : ContDiffOn ℝ 2 nP strip := amp_smooth.mul (Real.contDiff_cos.comp_contDiffOn phs_smooth)
theorem nQ_smooth : ContDiffOn ℝ 2 nQ strip := amp_smooth.mul (Real.contDiff_sin.comp_contDiffOn phs_smooth)

/-- 計算（中）：nP, nQ の 1 階の偏微分 -/
theorem mode_first {q : ℝ × ℝ} (hq : q ∈ strip) :
    pE nP q = -(kk * nP q) - 1 / 2 * nQ q ∧ pE nQ q = -(kk * nQ q) + 1 / 2 * nP q ∧
    pC nP q = cos q.2 * (sin q.2)⁻¹ * (1 / 2 * nP q - kk * nQ q) ∧
    pC nQ q = cos q.2 * (sin q.2)⁻¹ * (1 / 2 * nQ q + kk * nP q) := by
  obtain ⟨η, χ⟩ := q
  have hO := isOpen_strip'
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hq.1 hq.2).ne'
  have dP := diff_of_C2 hO nP_smooth hq
  have dQ := diff_of_C2 hO nQ_smooth hq
  have aE : HasDerivAt (fun t => amp (t, χ)) (amp (η, χ) * -kk) η :=
    ((((hasDerivAt_id' η).const_mul kk).neg.add_const (1 / 2 * log (sin χ))).exp).congr_deriv (by
      show exp (-(kk * η) + 1 / 2 * log (sin χ)) * -(kk * 1) = exp (-(kk * η) + 1 / 2 * log (sin χ)) * -kk
      ring)
  have pE' : HasDerivAt (fun t => phs (t, χ)) (1 / 2) η :=
    ((hasDerivAt_id' η).div_const 2).add_const (kk * log (sin χ))
  have lC : HasDerivAt (fun t => log (sin t)) (cos χ * (sin χ)⁻¹) χ :=
    ((hasDerivAt_sin χ).log hs).congr_deriv (by ring)
  have aC : HasDerivAt (fun t => amp (η, t)) (amp (η, χ) * (1 / 2 * (cos χ * (sin χ)⁻¹))) χ :=
    ((lC.const_mul (1 / 2)).const_add (-(kk * η))).exp
  have pC' : HasDerivAt (fun t => phs (η, t)) (kk * (cos χ * (sin χ)⁻¹)) χ :=
    (lC.const_mul kk).const_add (η / 2)
  refine ⟨(line_pE dP).unique ((aE.mul pE'.cos).congr_deriv ?_), (line_pE dQ).unique ((aE.mul pE'.sin).congr_deriv ?_),
    (line_pC dP).unique ((aC.mul pC'.cos).congr_deriv ?_), (line_pC dQ).unique ((aC.mul pC'.sin).congr_deriv ?_)⟩
  · unfold nP nQ; ring
  · unfold nP nQ; ring
  · show _ = cos χ * (sin χ)⁻¹ * (1 / 2 * nP (η, χ) - kk * nQ (η, χ))
    unfold nP nQ; ring
  · show _ = cos χ * (sin χ)⁻¹ * (1 / 2 * nQ (η, χ) + kk * nP (η, χ))
    unfold nP nQ; ring

/-- 種類：定理。nP は帯の全体で w_ηη − w_χχ = w/sin²χ をみたす -/
theorem neckMode_eq {p : ℝ × ℝ} (hp : p ∈ strip) :
    pE (pE nP) p - pC (pC nP) p - nP p * (sin p.2)⁻¹ ^ 2 = 0 := by
  have hO := isOpen_strip'
  obtain ⟨a1, a2, a3, a4⟩ := mode_first hp
  have e1 : pE nP =ᶠ[𝓝 p] fun q => -(kk * nP q) - 1 / 2 * nQ q := by
    filter_upwards [hO.mem_nhds hp] with q hq using (mode_first hq).1
  have e2 : pC nP =ᶠ[𝓝 p] fun q => cos q.2 * (sin q.2)⁻¹ * (1 / 2 * nP q - kk * nQ q) := by
    filter_upwards [hO.mem_nhds hp] with q hq using (mode_first hq).2.2.1
  rw [pE_congr e1, pC_congr e2]
  obtain ⟨η, χ⟩ := p
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  have dP := diff_of_C2 hO nP_smooth hp
  have dQ := diff_of_C2 hO nQ_smooth hp
  have b1 : pE (fun q => -(kk * nP q) - 1 / 2 * nQ q) (η, χ)
      = -(kk * pE nP (η, χ)) - 1 / 2 * pE nQ (η, χ) := by
    have d : DifferentiableAt ℝ (fun q => -(kk * nP q) - 1 / 2 * nQ q) (η, χ) :=
      (dP.const_mul kk).neg.sub (dQ.const_mul (1 / 2))
    exact (line_pE d).unique (((line_pE dP).const_mul kk).neg.sub ((line_pE dQ).const_mul (1 / 2)))
  have ct : HasDerivAt (fun y : ℝ => cos y * (sin y)⁻¹) (-((sin χ)⁻¹ * (sin χ)⁻¹)) χ := by
    refine ((hasDerivAt_cos χ).mul ((hasDerivAt_sin χ).inv hs)).congr_deriv ?_
    have h := sin_sq_add_cos_sq χ
    field_simp
    linear_combination (-(sin χ ^ 2)) * h
  have b2 : pC (fun q : ℝ × ℝ => cos q.2 * (sin q.2)⁻¹ * (1 / 2 * nP q - kk * nQ q)) (η, χ)
      = -((sin χ)⁻¹ * (sin χ)⁻¹) * (1 / 2 * nP (η, χ) - kk * nQ (η, χ))
        + cos χ * (sin χ)⁻¹ * (1 / 2 * pC nP (η, χ) - kk * pC nQ (η, χ)) := by
    have d1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => cos q.2 * (sin q.2)⁻¹) (η, χ) :=
      DifferentiableAt.comp (g := fun y : ℝ => cos y * (sin y)⁻¹) (f := fun q : ℝ × ℝ => q.2) (η, χ)
        ct.differentiableAt differentiableAt_snd
    have d : DifferentiableAt ℝ (fun q : ℝ × ℝ => cos q.2 * (sin q.2)⁻¹ * (1 / 2 * nP q - kk * nQ q)) (η, χ) :=
      d1.mul ((dP.const_mul (1 / 2)).sub (dQ.const_mul kk))
    exact (line_pC d).unique (ct.mul (((line_pC dP).const_mul (1 / 2)).sub ((line_pC dQ).const_mul kk)))
  rw [b1, b2, a1, a2, a3, a4]
  show -(kk * (-(kk * nP (η, χ)) - 1 / 2 * nQ (η, χ))) - 1 / 2 * (-(kk * nQ (η, χ)) + 1 / 2 * nP (η, χ))
    - (-((sin χ)⁻¹ * (sin χ)⁻¹) * (1 / 2 * nP (η, χ) - kk * nQ (η, χ))
      + cos χ * (sin χ)⁻¹ * (1 / 2 * (cos χ * (sin χ)⁻¹ * (1 / 2 * nP (η, χ) - kk * nQ (η, χ)))
        - kk * (cos χ * (sin χ)⁻¹ * (1 / 2 * nQ (η, χ) + kk * nP (η, χ)))))
    - nP (η, χ) * (sin χ)⁻¹ ^ 2 = 0
  have hk := kk_sq
  have hx := sin_sq_add_cos_sq χ
  have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
  generalize (sin χ)⁻¹ = g at hi ⊢
  generalize nP (η, χ) = P
  generalize nQ (η, χ) = Q
  linear_combination (P + cos χ ^ 2 * g ^ 2 * P) * hk + (g ^ 2 * (1 / 2 * P + kk * Q)) * hx
    - ((1 / 2 * P + kk * Q) * (sin χ * g + 1)) * hi

/-- 種類：定理。首のまわりでは線形の剛性は成り立たない：Ω を動かさず、帯の全体で C² 級の 0 でない w で、
    線形化した方程式（16 成分と Yang–Mills）をみたすものがある。仮定：ℓ ≠ 0 -/
theorem neck_not_rigid {l : ℝ} (hl : l ≠ 0) :
    ∃ w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 w strip ∧ (∃ p ∈ strip, w p ≠ 0) ∧ ∀ p ∈ strip,
      (∀ θ : ℝ, sin θ ≠ 0 → ∀ i j, HasDerivAt (fun ε => eymRes l (neckO l) (fun q => ε * w q) p θ i j) 0 0) ∧
        HasDerivAt (fun ε => wRes (fun q => ε * w q) p) 0 0 := by
  have hpi := pi_pos
  refine ⟨nP, nP_smooth, ⟨(0, π / 2), ⟨by show 0 < π / 2; linarith, by show π / 2 < π; linarith⟩, ?_⟩, fun p hp => ?_⟩
  · have h : nP (0, π / 2) = 1 := by
      show exp (-(kk * 0) + 1 / 2 * log (sin (π / 2))) * cos (0 / 2 + kk * log (sin (π / 2))) = 1
      rw [sin_pi_div_two, log_one, mul_zero, mul_zero, mul_zero, neg_zero, zero_add, zero_div, zero_add, exp_zero,
        cos_zero, mul_one]
    rw [h]
    exact one_ne_zero
  · obtain ⟨h1, h2⟩ := neck_linearized hl nP_smooth hp
    exact ⟨h1, h2.congr_deriv (neckMode_eq hp)⟩

end CFT.Residual
