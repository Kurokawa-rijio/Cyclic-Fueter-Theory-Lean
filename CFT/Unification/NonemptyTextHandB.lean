import CFT.Foundations.HeadlineAssemblyYangMillsMassBackreaction
import CFT.Foundations.HypothesisType
import CFT.Foundations.TrigFunctionField
import CFT.FrontFlatAssembly
import CFT.Junction.IsraelNormalStressWeakFormAssembly
import CFT.Junction.JunctionClassificationAssembly
import CFT.Quantum.HjWkbSigmaExistence
import CFT.Quantum.JuttnerMaxwell
import CFT.Quantum.LiftingSteps
import CFT.Quantum.MixingSelection
import CFT.Quantum.NeckExactAssembly
import CFT.Spherical.HjWkbFunctionLevel
import CFT.Spherical.IV5CollapseHeadlineAssembly
import CFT.Unification.GaugeConnectionFullAssembly
import CFT.Unification.LovelockFourDimAssembly
import CFT.Unification.MixingLevelEndpointAssembly

/-!
# 台帳の本文に名前のある定理の仮定をみたす例（ゲージ接続・有限時間でのつぶれ・接合・Lovelock・端点、手で作るもの）
-/

namespace CFT.NonemptyTextHandB

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000

/-! ### 部品 -/

/-! 首の光の前面 T = gd z -/
theorem gd_d (z : ℝ) : HasDerivAt CFT.AlphaIV.gd (Real.cos (CFT.AlphaIV.gd z / 1)) z :=
  (CFT.AlphaIV.gd_deriv z).congr_deriv (by
    rw [div_one, show Real.cos (CFT.AlphaIV.gd z) = Real.cos (Real.arctan (Real.sinh z)) from rfl, Real.cos_arctan,
      ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos z).le])
theorem gd_b (z : ℝ) : |CFT.AlphaIV.gd z| < Real.pi * 1 / 2 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (Real.sinh z)
  have h2 := Real.arctan_lt_pi_div_two (Real.sinh z)
  unfold CFT.AlphaIV.gd
  exact abs_lt.2 ⟨by linarith, by linarith⟩
theorem gd_0 : CFT.AlphaIV.gd 0 = 0 := by simp [CFT.AlphaIV.gd]
theorem cosh1 : 0 < Real.cos (1 / 2 / 1) := by rw [div_one]; exact CFT.HypothesisType.cos_half_pos
theorem abs1 : |(1 / 2 : ℝ)| < Real.pi * 1 / 2 := by
  rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three]

/-! 行列の接続 A₁ = iσ₃、A₂ = iσ₁ -/
noncomputable def m3 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
noncomputable def m1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
theorem m3_h : m3.conjTranspose = -m3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3, Matrix.conjTranspose_apply]
theorem m1_h : m1.conjTranspose = -m1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m1, Matrix.conjTranspose_apply]

theorem dcos0 : HasDerivAt Real.cos 0 0 := (Real.hasDerivAt_cos 0).congr_deriv (by simp)
theorem fr0 : (0 : ℝ) ^ 2 + 1 = 8 * Real.pi / 3 * (3 / (8 * Real.pi)) * Real.cos 0 ^ 2 := by
  have := Real.pi_ne_zero
  rw [Real.cos_zero]
  field_simp <;> ring

/-! 閉じた宇宙の切り口：r = cos χ、W = sin χ -/
theorem sc : 1 - Real.sin 1 ^ 2 = Real.cos 1 ^ 2 := by linarith [Real.sin_sq_add_cos_sq 1]
theorem c1 : Real.cos 1 ≠ 0 := CFT.HypothesisType.cos_one_pos.ne'
theorem q1 : 1 - Real.sin 1 ^ 2 ≠ 0 := by rw [sc]; exact pow_ne_zero 2 c1
theorem q2 : -4 * Real.cos 1 * -Real.cos 1 + 2 * (1 - (-Real.sin 1) ^ 2)
    = 4 * 1 ^ 2 * (Real.cos 1 ^ 2 + (1 - Real.sin 1 ^ 2) ^ 2 / (2 * Real.cos 1 ^ 2)) := by
  have h := c1
  rw [neg_sq, sc]
  field_simp <;> ring
theorem q3 : 2 * (Real.cos 1 / 2 * (1 - (-Real.sin 1) ^ 2)) * Real.cos 1 = 1 ^ 2 * (1 - Real.sin 1 ^ 2) ^ 2 := by
  rw [neg_sq, sc]; ring
theorem q4 : 2 * (-Real.sin 1 * (1 - (-Real.sin 1) ^ 2) / 2 - Real.cos 1 * -Real.sin 1 * -Real.cos 1) * Real.cos 1
      + 2 * (Real.cos 1 / 2 * (1 - (-Real.sin 1) ^ 2)) * -Real.sin 1
    = -4 * 1 ^ 2 * Real.sin 1 * Real.cos 1 * (1 - Real.sin 1 ^ 2) := by
  rw [neg_sq, sc]; ring

/-! 有限時間でつぶれる r = 1 − τ²（0 ≤ τ ≤ 1/2） -/
noncomputable def w0 (τ : ℝ) : ℝ := 3 / 2 - 4 * (τ * τ) + 1 / (2 * (1 - τ * τ) ^ 2)
theorem r_pos {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 < 1 - τ * τ := by nlinarith [h.1, h.2]
theorem k_nn {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ 3 / 2 - 4 * (τ * τ) := by nlinarith [h.1, h.2]
theorem w_sq {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) (1 / 2)) : √(w0 τ) ^ 2 = w0 τ := by
  apply Real.sq_sqrt
  have h1 := k_nn h
  have h2 : 0 ≤ 1 / (2 * (1 - τ * τ) ^ 2) := by positivity
  unfold w0
  linarith
theorem acc_eq {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) (1 / 2)) : CFT.Z9.acc 1 (1 - τ * τ) (-2 * τ) (√(w0 τ)) = -2 := by
  have hr := (r_pos h).ne'
  unfold CFT.Z9.acc
  rw [w_sq h]
  unfold w0
  field_simp <;> ring
theorem hr1 (τ : ℝ) : HasDerivAt (fun τ : ℝ => 1 - τ * τ) (-2 * τ) τ :=
  (((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).const_sub 1).congr_deriv (by ring)
theorem hr2 {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun τ : ℝ => -2 * τ) (CFT.Z9.acc 1 (1 - τ * τ) (-2 * τ) (√(w0 τ))) τ :=
  ((hasDerivAt_id' τ).const_mul (-2)).congr_deriv (by rw [acc_eq h]; norm_num)
theorem hW {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) (1 / 2)) : 1 / 2 ≤ √(w0 τ) ^ 2 * (1 - τ * τ) ^ 2 := by
  have hr := (r_pos h).ne'
  have e : w0 τ * (1 - τ * τ) ^ 2 = (3 / 2 - 4 * (τ * τ)) * (1 - τ * τ) ^ 2 + 1 / 2 := by
    unfold w0
    rw [add_mul]
    congr 1
    field_simp <;> ring
  have h1 : 0 ≤ (3 / 2 - 4 * (τ * τ)) * (1 - τ * τ) ^ 2 := mul_nonneg (k_nn h) (sq_nonneg _)
  rw [w_sq h, e]
  linarith
theorem dsin (x : ℝ) : HasDerivAt (fun x => -Real.sin x) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg

/-! 値が一定の流れの弱い形（飛びは m = cp − cm） -/
theorem weakc (cm cp m a u b : ℝ) (hm : m = cp - cm) (φ φ' : ℝ → ℝ) (h : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (ha : φ a = 0) (hb : φ b = 0) :
    -((∫ x in a..u, cm * φ' x) + ∫ x in u..b, cp * φ' x)
      = (∫ x in a..u, (0 : ℝ) * φ x) + (∫ x in u..b, (0 : ℝ) * φ x) + m * φ u := by
  have e1 : ∫ x in a..u, φ' x = φ u - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)
  have e2 : ∫ x in u..b, φ' x = φ b - φ u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e1, e2, ha, hb, hm]
  ring
theorem dcw (c x : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun _ : ℝ => c) 0 s x := (hasDerivAt_const _ _).hasDerivWithinAt
theorem drw (x : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun v : ℝ => v + 1) 1 s x :=
  ((hasDerivAt_id' x).add_const 1).hasDerivWithinAt
theorem diw (x : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun v : ℝ => v) 1 s x := (hasDerivAt_id' x).hasDerivWithinAt
theorem v1ne (v : ℝ) (h : v ∈ Set.Icc (0 : ℝ) 1) : v + 1 ≠ 0 := (by linarith [h.1] : (0 : ℝ) < v + 1).ne'
theorem shellE : 8 * Real.pi * 1 * (1 / (4 * Real.pi)) = -2 / 1 * (-1) := by
  have := Real.pi_ne_zero
  field_simp <;> ring

/-! 帽子と首の足し合わせ（最後の拘束だけを外す） -/
def U1 : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1
noncomputable def kF (p : ℝ × ℝ) : ℝ := Real.sin p.2 ^ 4
  * (2 * 1 ^ 2 + 4 * 1 * 1 * Real.cos p.1 * (1 / Real.sin p.2) ^ 3 + 2 * 1 ^ 2 * (1 / Real.sin p.2) ^ 4) / 2
noncomputable def kW (p : ℝ × ℝ) : ℝ := √(1 + √(kF p))
theorem kF_pos (p : ℝ × ℝ) (h : p ∈ U1) : 0 < kF p := by
  have h1 : 0 < Real.cos p.1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h.1.1, Real.pi_gt_three], by linarith [h.1.2, Real.pi_gt_three]⟩
  have h2 : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi h.2.1 (by linarith [h.2.2, Real.pi_gt_three])
  unfold kF
  positivity
theorem kW_sq (p : ℝ × ℝ) : kW p ^ 2 = 1 + √(kF p) := Real.sq_sqrt (by positivity)
theorem kW_kl (p : ℝ × ℝ) (h : p ∈ U1) : (1 - kW p ^ 2) ^ 2 = kF p := by
  rw [kW_sq]
  linear_combination Real.sq_sqrt (kF_pos p h).le
theorem kD_ne (p : ℝ × ℝ) (h : p ∈ U1) : -4 * (kW p * (1 - kW p ^ 2)) ≠ 0 := by
  have h1 : 0 < √(kF p) := Real.sqrt_pos.2 (kF_pos p h)
  have h2 : 0 < kW p := Real.sqrt_pos.2 (by positivity)
  rw [kW_sq]
  refine mul_ne_zero (by norm_num) (mul_ne_zero h2.ne' ?_)
  intro h3
  linarith
noncomputable def kE (p : ℝ × ℝ) : ℝ := (-2 * 1 * 1 * Real.sin p.1 * Real.sin p.2) / (-4 * (kW p * (1 - kW p ^ 2)))
noncomputable def kU (p : ℝ × ℝ) : ℝ :=
  (4 * 1 ^ 2 * Real.sin p.2 ^ 3 * Real.cos p.2 + 2 * 1 * 1 * Real.cos p.1 * Real.cos p.2) / (-4 * (kW p * (1 - kW p ^ 2)))
theorem mdc {a b : ℝ} (h : a ≠ 0) : a * (b / a) = b := by rw [mul_comm]; exact div_mul_cancel₀ _ h

/-! Lovelock：h₀₀ が (x¹)³ による計量の 3 階微分 -/
noncomputable def gE (x y : Fin 4) : ℝ := if x = y then 1 else 0
noncomputable def hE (x y u v w : Fin 4) : ℝ := if (x = 0 ∧ y = 0) ∧ (u = 1 ∧ v = 1 ∧ w = 1) then 1 else 0
theorem gE_s (a b : Fin 4) : gE a b = gE b a := by unfold gE; exact if_congr eq_comm rfl rfl
theorem hE_1 (x y u v w : Fin 4) : hE x y u v w = hE y x u v w := by unfold hE; exact if_congr (by tauto) rfl rfl
theorem hE_2 (x y u v w : Fin 4) : hE x y u v w = hE x y v u w := by unfold hE; exact if_congr (by tauto) rfl rfl
theorem hE_3 (x y u v w : Fin 4) : hE x y u v w = hE x y u w v := by unfold hE; exact if_congr (by tauto) rfl rfl
theorem dRicE (b a d : Fin 4) : CFT.ContractedBianchi.dRic gE hE b a d
    = ∑ c, ((1 / 2 : ℝ) * (hE c a d b c + hE c d a b c - hE d a c b c)
      - (1 / 2 : ℝ) * (hE c a c b d + hE c c a b d - hE c a c b d)) := by
  unfold CFT.ContractedBianchi.dRic CFT.ContractedBianchi.ddchr2 CFT.ContractedBianchi.ddchr1
  simp only [gE, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem gradE : CFT.LovelockFourD.gradR gE hE 1 = -1 := by
  unfold CFT.LovelockFourD.gradR
  simp only [dRicE, gE, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Fin.sum_univ_four, hE]
  norm_num [show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide]
theorem divE (d : Fin 4) : CFT.LovelockLinear.linDiv 1 (-1 / 2) (CFT.LovelockFourD.divRic gE hE)
    (CFT.LovelockFourD.gradR gE hE) d = 0 := by
  unfold CFT.LovelockLinear.linDiv
  rw [CFT.LovelockFourD.divRic_eq_half_gradR gE hE gE_s hE_1 hE_2 hE_3]
  ring

/-! スピン 1/2 ⊗ スピン 0 -/
abbrev V2 := ℂ × ℂ
noncomputable def sA : V2 →ₗ[ℂ] V2 where
  toFun v := (v.2, -v.1)
  map_add' u v := Prod.ext rfl (by show -(u.1 + v.1) = -u.1 + -v.1; ring)
  map_smul' c v := Prod.ext rfl (by show -(c * v.1) = c * -v.1; ring)
noncomputable def sB : V2 →ₗ[ℂ] V2 where
  toFun v := (v.2, v.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def sH : V2 →ₗ[ℂ] V2 where
  toFun v := (v.1, -v.2)
  map_add' u v := Prod.ext rfl (by show -(u.2 + v.2) = -u.2 + -v.2; ring)
  map_smul' c v := Prod.ext rfl (by show -(c * v.2) = c * -v.2; ring)
noncomputable def sb (u v : V2) : ℂ := u.1 * (starRingEnd ℂ) v.1 + u.2 * (starRingEnd ℂ) v.2
theorem t1 : CFT.Sl2Mult.Triple (CFT.Sl2Mult.eOp sA sB) (CFT.Sl2Mult.fOp sA sB) sH 1 :=
  CFT.Sl2Mult.triple_of
    (fun v => Prod.ext (by show v.1 - -v.1 = 2 * v.1; ring) (by show -v.2 - v.2 = 2 * -v.2; ring))
    (fun v => Prod.ext (by show -v.2 - v.2 = -2 * v.2; ring) (by show v.1 - -v.1 = -2 * -v.1; ring))
    (fun v => Prod.ext (by show v.2 - -v.2 = 2 * v.2; ring) (by show - -v.1 - -v.1 = 2 * v.1; ring))
    (fun v => Prod.ext
      (by show -v.1 - v.1 - v.1 = -(((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + 2)) * v.1; push_cast; ring)
      (by show -v.2 - v.2 - - -v.2 = -(((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + 2)) * v.2; push_cast; ring))
theorem t0 : CFT.Sl2Mult.Triple (CFT.Sl2Mult.eOp (0 : V2 →ₗ[ℂ] V2) 0) (CFT.Sl2Mult.fOp (0 : V2 →ₗ[ℂ] V2) 0) 0 0 :=
  CFT.Sl2Mult.triple_of (fun v => by simp) (fun v => by simp) (fun v => by simp) (fun v => by simp)
theorem sbF : CFT.Sl2Mult.HForm sb where
  add_left u v w := by
    show (u.1 + v.1) * _ + (u.2 + v.2) * _ = _
    unfold sb; ring
  smul_left t u v := by
    show (t * u.1) * _ + (t * u.2) * _ = _
    unfold sb; ring
  add_right u v w := by
    show u.1 * (starRingEnd ℂ) (v.1 + w.1) + u.2 * (starRingEnd ℂ) (v.2 + w.2) = _
    rw [map_add, map_add]; unfold sb; ring
  smul_right t u v := by
    show u.1 * (starRingEnd ℂ) (t * v.1) + u.2 * (starRingEnd ℂ) (t * v.2) = _
    rw [map_mul, map_mul]; unfold sb; ring
  pos v h := by
    unfold sb at h
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
    have h1 := Complex.normSq_nonneg v.1
    have h2 := Complex.normSq_nonneg v.2
    exact Prod.ext (Complex.normSq_eq_zero.1 (by linarith)) (Complex.normSq_eq_zero.1 (by linarith))
theorem sA_h (u v : V2) : sb (sA u) v = -sb u (sA v) := by
  show u.2 * (starRingEnd ℂ) v.1 + -u.1 * (starRingEnd ℂ) v.2
    = -(u.1 * (starRingEnd ℂ) v.2 + u.2 * (starRingEnd ℂ) (-v.1))
  rw [map_neg]; ring
theorem sB_h (u v : V2) : sb (sB u) v = sb u (sB v) := by
  show u.2 * (starRingEnd ℂ) v.1 + u.1 * (starRingEnd ℂ) v.2 = u.1 * (starRingEnd ℂ) v.2 + u.2 * (starRingEnd ℂ) v.1
  ring

/-! 端点の近くの解 F = 1/s、G = 0（κ = 1） -/
theorem dinv (s : ℝ) (h : s ∈ Set.Ioc (0 : ℝ) 1) : HasDerivAt (fun s : ℝ => s⁻¹) (-(1 / s) * s⁻¹) s :=
  (hasDerivAt_inv h.1.ne').congr_deriv (by ring)

/-! 三角関数の体の中の首 -/
abbrev K := FractionRing CFT.TrigField.P
theorem neckD : CFT.S5.NeckData (CFT.TrigField.d K) (CFT.TrigField.co K 0) (CFT.TrigField.si K 0) 1 (CFT.TrigField.si K 2)
    (CFT.TrigField.co K 2) := by
  constructor
  case hC => exact CFT.TrigField.co_ne K 0
  case hl => exact one_ne_zero
  case hs => exact CFT.TrigField.si_ne K 2
  case comm => exact CFT.TrigField.d_comm K
  all_goals simp [CFT.TrigField.d_co, CFT.TrigField.d_si]

/-! ### 例 -/

theorem nv_FrontFlatAssembly_iv7_gd_neck_front_assembly : hyp% CFT.FrontFlatAssembly.iv7_gd_neck_front_assembly := by
  nonvac_split
  · exact ⟨1, 1 / 2, 0, one_pos, cosh1, abs1, CFT.AlphaIV.gd, fun z => Real.cos (CFT.AlphaIV.gd z / 1), gd_d, fun _ => rfl, gd_b, gd_0, trivial⟩
  · exact ⟨1, 1 / 2, 0, one_pos, cosh1, abs1, CFT.AlphaIV.gd, fun z => Real.cos (CFT.AlphaIV.gd z / 1), gd_d, fun _ => rfl, gd_b, gd_0, 0, trivial⟩

theorem nv_GaugeConnectionFull_gauge_field_connection_force_curvature_full : hyp% CFT.GaugeConnectionFull.gauge_field_connection_force_curvature_full := by
  nonvac_split
  all_goals refine ⟨Fin 4, 2, 0, 0, by simp, by simp, by simp, 1, CFT.GaugeConnectionSU2LC.isSU2_one, m3, m1, m3_h, m1_h, by simp, by simp,
    by simp, by simp, fun _ _ _ => 0, fun _ _ _ => 0, by simp, by simp, fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ => 0, fun _ _ => 0,
    1, 1, fun _ => 0, fun _ _ => 0, by simp, fun _ _ => rfl, ?_⟩
  · exact trivial
  · exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, 0, 0, by simp, by simp, by simp, 1, 1, m3, m1, by simp, by simp, trivial⟩
  · exact ⟨0, 0, by simp, by simp, by simp, 1, 1, m3, m1, by simp, by simp, trivial⟩
  · exact ⟨fun _ => 0, 0, 0, 0, trivial⟩
  · exact ⟨4, 2, 0, 1, 1, 1, 0, 0, by simp, by simp, trivial⟩
  · exact ⟨2, fun _ _ _ => 0, fun _ _ _ _ => 0, 0, 0, 0, 0, trivial⟩
  · exact ⟨Fin 4, ℝ, inferInstance, fun _ => 0, fun _ _ => 0, 1, 1, fun _ => 0, fun _ _ => 0, by simp, fun _ _ => rfl, 0, 0, trivial⟩
  · exact ⟨0, 0, 0, trivial⟩
  · exact ⟨0, 0, 0, 0, trivial⟩
  · exact ⟨0, 0, trivial⟩

theorem nv_HeadlineAssemblyYangMillsMassBackreaction_x11c_backreaction_assembly : hyp% CFT.HeadlineAssemblyYangMillsMassBackreaction.x11c_backreaction_assembly := by
  nonvac_split
  · exact ⟨1, 0, 0, _, 1, 0, 0, _, 1 / 2, _, 1, 0, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, by norm_num, rfl, rfl, rfl,
    by norm_num, trivial⟩

theorem nv_HeadlineAssemblyYangMillsMassBackreaction_x4_mass_assembly : hyp% CFT.HeadlineAssemblyYangMillsMassBackreaction.x4_mass_assembly := by
  nonvac_split
  · exact ⟨Real.cos, 0, 1, 1, 0, 3 / (8 * Real.pi), 1, 1, 1, 0, 1, 1, 1, 0, 1, dcos0, by simp, fr0, rfl, rfl, rfl, rfl, trivial⟩

theorem nv_HeadlineAssemblyYangMillsMassBackreaction_xiii4d_spin_connection_saturation_assembly : hyp% CFT.HeadlineAssemblyYangMillsMassBackreaction.xiii4d_spin_connection_saturation_assembly := by
  nonvac_split
  · exact ⟨Real.cos 1, -Real.sin 1, -Real.cos 1, Real.sin 1, Real.cos 1, 1, _, _, 0, 1, c1, one_ne_zero, q1, q2, rfl, rfl, q3, q4,
    (one_mul _).symm, rfl, trivial⟩
  · exact ⟨Real.cos 1, -Real.sin 1, -Real.cos 1, Real.sin 1, Real.cos 1, 1, _, _, 0, 1, c1, one_ne_zero, q1, q2, rfl, rfl, q3, q4,
    (one_mul _).symm, rfl, (neg_sq _).symm, trivial⟩

theorem nv_HjWkbFunction_hj_wkb_wdw_function : hyp% CFT.HjWkbFunction.hj_wkb_wdw_function := by
  obtain ⟨σ, σ', h1, h2, h3, h4⟩ := CFT.HjWkbSigma.exists_sigma 1 (1 / 2) 1 3 (by norm_num)
  nonvac_split
  · exact ⟨σ, 1, 1, 1 / 2, 1, 3, σ', one_ne_zero, by norm_num, h2, h1, h3, h4, trivial⟩

theorem nv_HjWkbSigma_exists_sigma : hyp% CFT.HjWkbSigma.exists_sigma := by
  nonvac_split
  · exact ⟨1, 1 / 2, 1, 3, by norm_num, trivial⟩

theorem nv_HjWkbSigma_hj_wkb_wdw_with_sigma_exists : hyp% CFT.HjWkbSigma.hj_wkb_wdw_with_sigma_exists := by
  nonvac_split
  · exact ⟨1, 1, 1 / 2, 1, 3, one_ne_zero, by norm_num, by norm_num, trivial⟩

theorem nv_IV5CollapseHeadline_iv5_finite_collapse_headline_assembly : hyp% CFT.IV5CollapseHeadline.iv5_finite_collapse_headline_assembly := by
  nonvac_split
  · exact ⟨fun τ => 1 - τ * τ, fun τ => -2 * τ, fun τ => √(w0 τ), Real.cos, fun η => -Real.sin η, 1, 1 / 2, 0, 1 / 2, _, by norm_num,
    fun _ h => r_pos h, fun τ _ => hr1 τ, fun _ h => hr2 h, by norm_num, fun _ h => hW h, by norm_num, rfl, one_pos, Real.hasDerivAt_cos, dsin,
    Real.cos_zero, by simp, trivial⟩
  · exact ⟨fun τ => 1 - τ * τ, fun τ => -2 * τ, fun τ => √(w0 τ), Real.cos, fun η => -Real.sin η, 1, 1 / 2, 0, 1 / 2, _, by norm_num,
    fun _ h => r_pos h, fun τ _ => hr1 τ, fun _ h => hr2 h, by norm_num, fun _ h => hW h, by norm_num, rfl, one_pos, Real.hasDerivAt_cos, dsin,
    Real.cos_zero, by simp, 0, trivial⟩

theorem nv_IsraelWeakAssembly_slice_weak_shell_density : hyp% CFT.IsraelWeakAssembly.slice_weak_shell_density := by
  nonvac_split
  · exact ⟨0, 1, 2, 1, 1, -1, 1 / (4 * Real.pi), one_pos, by norm_num, one_ne_zero, one_ne_zero, fun _ => 1, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => dcw _ _ _, fun _ _ => dcw _ _ _, continuousOn_const, continuousOn_const,
    fun _ _ => rfl, fun _ _ => rfl, fun φ φ' h hc ha hb => weakc 1 0 (-1) 0 1 2 (by norm_num) φ φ' h hc ha hb, shellE, trivial⟩

theorem nv_IsraelWeakAssembly_timelike_obstructions_identified : hyp% CFT.IsraelWeakAssembly.timelike_obstructions_identified := by
  nonvac_split
  · exact ⟨1, 1, 1, 1, 0, 2, _, _, one_pos, one_pos, one_ne_zero, one_ne_zero, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_lt_four],
    rfl, rfl, trivial⟩

theorem nv_JunctionClassificationAssembly_junction_classification_assembly : hyp% CFT.JunctionClassificationAssembly.junction_classification_assembly := by
  nonvac_split
  all_goals refine ⟨1, 1, 0, 2, 1, 1, _, _, 0, 1, -1, 0, 1, fun _ _ => -1, fun _ _ => -1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
    fun v => v + 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => -1, fun _ => 0, 
    fun v => v, fun v => v, fun _ => 1, fun _ => 1, one_pos, one_ne_zero, one_pos, by linarith [Real.pi_pos], by linarith [Real.pi_lt_four],
    one_ne_zero, one_ne_zero, by norm_num, rfl, rfl, by norm_num, by norm_num, fun _ _ _ _ => dcw _ _ _, fun _ _ _ _ => dcw _ _ _, fun _ _ => continuousOn_const, fun _ _ => continuousOn_const,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ φ φ' h hc ha hb => weakc (-1) (-1) 0 (-1) 0 1 (by norm_num) φ φ' h hc ha hb,
    fun v _ => drw v _, fun v _ => dcw _ _ _, fun v _ => dcw _ _ _, fun v _ => by beta_reduce; ring, fun v _ => by beta_reduce; ring, rfl, v1ne,
    fun v _ => by beta_reduce; ring, one_pos,
    fun _ _ => rfl, fun v _ => diw v _, fun v _ => diw v _, ?_⟩
  · exact trivial
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, trivial⟩

theorem nv_Juttner_boost_measure : hyp% CFT.Juttner.boost_measure := by
  nonvac_split
  · exact ⟨1, 5 / 4, 3 / 4, one_ne_zero, by norm_num, by norm_num, 0, trivial⟩

theorem nv_LiftingSteps_no_superposition_open : hypExcept% CFT.LiftingSteps.no_superposition_open 13 := by
  exact ⟨1, 1, 1, kW, kE, kU, U1, 1 / 2, 1 / 2, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, CFT.HypothesisType.sin_half_pos.ne', CFT.HypothesisType.sin_half_pos.ne',
    CFT.HypothesisType.cos_half_pos.ne', kW_kl, fun p h => mdc (kD_ne p h), fun p h => mdc (kD_ne p h), trivial⟩

theorem nv_LovelockFourD_lovelock_4d_unique : hyp% CFT.LovelockFourD.lovelock_4d_unique := by
  nonvac_split
  · exact ⟨gE, hE, gE_s, hE_1, hE_2, hE_3, 1, -1 / 2, 0, 0, fun _ _ => 0, gE, 2, fun _ => 1, fun _ _ _ => 1, divE,
    ⟨1, by rw [gradE]; norm_num⟩, 0, 0, trivial⟩

theorem nv_Mixing_invariant_top : hyp% CFT.Mixing.invariant_top := by
  nonvac_split
  · exact ⟨V2, inferInstance, inferInstance, inferInstance, sb, sA, sB, sH, 0, 0, 0, 1, 0, t1, t0, sbF, sA_h, sB_h, fun u v => by simp [sb],
    fun u v => by simp [sb], fun v => by simp, fun v => by simp, fun v => by simp, fun v => by simp, fun v => by simp, fun v => by simp,
    by simp [Module.finrank_prod], ⊤, fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top,
    fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top, (1, 0), Submodule.mem_top,
    fun h => one_ne_zero (congrArg Prod.fst h), trivial⟩

theorem nv_MixingLevelEndpoint_endpoint_limit_point_assembly : hyp% CFT.MixingLevelEndpoint.endpoint_limit_point_assembly := by
  nonvac_split
  · exact ⟨∃ F₀ : ℝ → ℝ, Filter.Tendsto (fun ε => ∫ s in ε..(1 : ℝ), F₀ s ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop, 1, 0, 1,
    fun s => s⁻¹, fun _ => 0, fun _ => 0, fun _ => 0, by norm_num, one_pos, le_rfl, by simp, by simp, fun s => -(1 / s) * s⁻¹, fun _ => 0,
    dinv, fun _ _ => hasDerivAt_const _ _, fun s _ => by beta_reduce; ring, fun s _ => by beta_reduce; ring, by norm_num,
    by simp [CFT.Endpoint.xf], by simp [CFT.Endpoint.xf], fun h => h, trivial⟩
  · exact ⟨∃ F₀ : ℝ → ℝ, Filter.Tendsto (fun ε => ∫ s in ε..(1 : ℝ), F₀ s ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop, 1, 0, 1,
    fun s => s⁻¹, fun _ => 0, fun _ => 0, fun _ => 0, by norm_num, one_pos, le_rfl, by simp, by simp, fun s => -(1 / s) * s⁻¹, fun _ => 0,
    dinv, fun _ _ => hasDerivAt_const _ _, fun s _ => by beta_reduce; ring, fun s _ => by beta_reduce; ring, by norm_num,
    by simp [CFT.Endpoint.xf], by simp [CFT.Endpoint.xf], fun h => h, 1, ⟨one_pos, le_rfl⟩, trivial⟩

theorem nv_NeckExactAssembly_neck_eym_components : hyp% CFT.NeckExactAssembly.neck_eym_components := by
  nonvac_split
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, CFT.TrigField.co K 0, CFT.TrigField.si K 0, 1, CFT.TrigField.si K 2,
    CFT.TrigField.co K 2, neckD, trivial⟩

end CFT.NonemptyTextHandB
