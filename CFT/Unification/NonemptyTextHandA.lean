import CFT.Foundations.BerryWignerNotGauge
import CFT.Foundations.ClosedMassInversionEntry
import CFT.Foundations.HypothesisType
import CFT.FrontFlatAssembly
import CFT.Junction.ClosedSliceMass
import CFT.Quantum.BerryWignerConnectionDerivation
import CFT.Quantum.BerryWignerHeadlineAssembly
import CFT.Quantum.CapArealRadiusExpansionAssembly
import CFT.Quantum.CapDiracPartnerAssembly
import CFT.Quantum.CapLinearizedEquations
import CFT.Quantum.ConformalKillingSecondAngular
import CFT.Quantum.DiracEigenvalueIdentification
import CFT.Spherical.CapNeckConformalBridge
import CFT.Spherical.CapNeckFullAssembly
import CFT.Spherical.ConformalScalarCurvatureDerivation
import CFT.Unification.ConvexWzwDensityBridges

/-!
# 台帳の本文に名前のある定理の仮定をみたす例（Berry–Wigner・帽子と首の貼り合わせ・閉じた切り口・光の前面、手で作るもの）
-/

namespace CFT.NonemptyTextHandA

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000

/-! ### 部品 -/

theorem s3 : CFT.BerryWignerSmooth.s ![0, 0, 4] = 5 ^ 2 - 3 ^ 2 := by
  show (0 : ℝ) ^ 2 + 0 ^ 2 + 4 ^ 2 = 5 ^ 2 - 3 ^ 2
  norm_num

/-! m = 3、E = 5、p = (0, 0, 4) での Wigner と Berry の曲率を、定数の接続で実現する -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def W1 : M2 := !![0, Complex.I / 6; Complex.I / 6, 0]
noncomputable def W2 : M2 := !![0, 1 / 6; -1 / 6, 0]
noncomputable def W3 : M2 := !![Complex.I / 10, 0; 0, -Complex.I / 10]
noncomputable def B1 : M2 := !![0, 1 / 10; 1 / 10, 0]
noncomputable def B2 : M2 := !![0, -Complex.I / 10; Complex.I / 10, 0]
noncomputable def B3 : M2 := !![3 / 50, 0; 0, -3 / 50]
noncomputable def AW : Fin 3 → M2 := ![W1, W2, W3]
noncomputable def AB : Fin 3 → M2 := ![B1, B2, B3]
noncomputable def p4 : Fin 3 → ℂ := ![0, 0, 4]

theorem sdp : CFT.AlphaI_AW.sd p4 = !![4, 0; 0, -4] := by
  have h : CFT.AlphaI_AW.sd p4
      = (0 : ℂ) • CFT.AlphaI_AW.σ1 + (0 : ℂ) • CFT.AlphaI_AW.σ2 + (4 : ℂ) • CFT.AlphaI_AW.σ3 := by
    unfold CFT.AlphaI_AW.sd
    rw [Fin.sum_univ_three]
    rfl
  rw [h, zero_smul, zero_smul, zero_add, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CFT.AlphaI_AW.σ3]

theorem FW_eq (k : Fin 3) : CFT.BerryWignerGauge.FWc 3 5 p4 k
    = Complex.I • ((-1 / 30 : ℂ) • CFT.AlphaI_AW.σ k + ((-1 / 720 : ℂ) * p4 k) • !![4, 0; 0, -4]) := by
  have h1 : ((-1 / (2 * 3 * 5) : ℝ) : ℂ) = -1 / 30 := by push_cast; norm_num
  have h2 : ((-1 / (2 * 3 ^ 2 * 5 * (5 + 3)) : ℝ) : ℂ) = -1 / 720 := by push_cast; norm_num
  show Complex.I • (((-1 / (2 * 3 * 5) : ℝ) : ℂ) • CFT.AlphaI_AW.σ k
    + (((-1 / (2 * 3 ^ 2 * 5 * (5 + 3)) : ℝ) : ℂ) * p4 k) • CFT.AlphaI_AW.sd p4 + (0 : ℂ) • CFT.AlphaI_AW.pxs p4 k) = _
  rw [h1, h2, sdp, zero_smul, add_zero]

theorem FB_eq (k : Fin 3) : CFT.BerryWignerGauge.FBc 3 5 p4 k
    = Complex.I • ((3 / 250 : ℂ) • CFT.AlphaI_AW.σ k + ((1 / 2000 : ℂ) * p4 k) • !![4, 0; 0, -4]) := by
  have h1 : ((3 / (2 * 5 ^ 3) : ℝ) : ℂ) = 3 / 250 := by push_cast; norm_num
  have h2 : ((1 / (2 * 5 ^ 3 * (5 + 3)) : ℝ) : ℂ) = 1 / 2000 := by push_cast; norm_num
  show Complex.I • (((3 / (2 * 5 ^ 3) : ℝ) : ℂ) • CFT.AlphaI_AW.σ k
    + (((1 / (2 * 5 ^ 3 * (5 + 3)) : ℝ) : ℂ) * p4 k) • CFT.AlphaI_AW.sd p4 + (0 : ℂ) • CFT.AlphaI_AW.pxs p4 k) = _
  rw [h1, h2, sdp, zero_smul, add_zero]

noncomputable def d0 : Fin 3 → (M2 →+ M2) := fun _ => 0
theorem curv0 (A : Fin 3 → M2) (i j : Fin 3) :
    (RingHom.id M2) (CFT.BerryWignerGauge.curv d0 A i j) = A i * A j - A j * A i := by
  simp [CFT.BerryWignerGauge.curv, d0]

/-- 2×2 行列の等式を成分の等式にする -/
theorem ext2 {A B : M2} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11
theorem m2 (A B : M2) (i j : Fin 2) : (A * B - B * A) i j
    = (A i 0 * B 0 j + A i 1 * B 1 j) - (B i 0 * A 0 j + B i 1 * A 1 j) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]

local macro "ent" : tactic => `(tactic| (rw [m2]; first
  | (simp only [W1, W2, W3, B1, B2, B3, CFT.AlphaI_AW.σ1, CFT.AlphaI_AW.σ2, CFT.AlphaI_AW.σ3, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
     first
      | (ring; done)
      | (linear_combination (3 / 250 : ℂ) * Complex.I_mul_I; done)
      | (linear_combination (-3 / 250 : ℂ) * Complex.I_mul_I; done))
  | (simp [W1, W2, W3, B1, B2, B3, CFT.AlphaI_AW.σ1, CFT.AlphaI_AW.σ2, CFT.AlphaI_AW.σ3]; done)
  | (simp [W1, W2, W3, B1, B2, B3, CFT.AlphaI_AW.σ1, CFT.AlphaI_AW.σ2, CFT.AlphaI_AW.σ3]
     ring_nf
     first | done | (simp [Complex.I_sq]; done) | (simp [Complex.I_sq]; norm_num))))

theorem hW : ∀ k : Fin 3, (RingHom.id M2) (CFT.BerryWignerGauge.curv d0 AW (k + 1) (k + 2))
    = CFT.BerryWignerGauge.FWc 3 5 p4 k := by
  intro k
  rw [curv0, FW_eq]
  match k with
  | 0 =>
    show W2 * W3 - W3 * W2 = Complex.I • ((-1 / 30 : ℂ) • CFT.AlphaI_AW.σ1 + ((-1 / 720 : ℂ) * 0) • !![4, 0; 0, -4])
    apply ext2 <;> ent
  | 1 =>
    show W3 * W1 - W1 * W3 = Complex.I • ((-1 / 30 : ℂ) • CFT.AlphaI_AW.σ2 + ((-1 / 720 : ℂ) * 0) • !![4, 0; 0, -4])
    apply ext2 <;> ent
  | 2 =>
    show W1 * W2 - W2 * W1 = Complex.I • ((-1 / 30 : ℂ) • CFT.AlphaI_AW.σ3 + ((-1 / 720 : ℂ) * 4) • !![4, 0; 0, -4])
    apply ext2 <;> ent

theorem hB : ∀ k : Fin 3, (RingHom.id M2) (CFT.BerryWignerGauge.curv d0 AB (k + 1) (k + 2))
    = CFT.BerryWignerGauge.FBc 3 5 p4 k := by
  intro k
  rw [curv0, FB_eq]
  match k with
  | 0 =>
    show B2 * B3 - B3 * B2 = Complex.I • ((3 / 250 : ℂ) • CFT.AlphaI_AW.σ1 + ((1 / 2000 : ℂ) * 0) • !![4, 0; 0, -4])
    apply ext2 <;> ent
  | 1 =>
    show B3 * B1 - B1 * B3 = Complex.I • ((3 / 250 : ℂ) • CFT.AlphaI_AW.σ2 + ((1 / 2000 : ℂ) * 0) • !![4, 0; 0, -4])
    apply ext2 <;> ent
  | 2 =>
    show B1 * B2 - B2 * B1 = Complex.I • ((3 / 250 : ℂ) • CFT.AlphaI_AW.σ3 + ((1 / 2000 : ℂ) * 4) • !![4, 0; 0, -4])
    apply ext2 <;> ent

theorem hp4 : p4 0 ^ 2 + p4 1 ^ 2 + p4 2 ^ 2 = ((5 ^ 2 - 3 ^ 2 : ℝ) : ℂ) := by
  show (0 : ℂ) ^ 2 + 0 ^ 2 + 4 ^ 2 = ((5 ^ 2 - 3 ^ 2 : ℝ) : ℂ)
  push_cast
  norm_num

theorem capD : ((0, 1) : ℝ × ℝ) ∈ CFT.CapLinear.capDom :=
  ⟨⟨by show -(Real.pi / 2) < (0 : ℝ); linarith [Real.pi_pos], by show (0 : ℝ) < Real.pi / 2; linarith [Real.pi_pos]⟩,
    ⟨one_pos, CFT.HypothesisType.one_lt_pi⟩⟩

/-! 帽子 η = 0 と、首の喉 u = π/2 -/
theorem capE : (1 * Real.cos 0) ^ 3 * 0
    = 1 * Real.cos 0 * 6 - 6 * CFT.CapNeckAssembly.boxValue (-(1 * Real.cos 0)) 0 0
      (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) := by
  norm_num [CFT.CapNeckAssembly.boxValue, Real.cos_pi_div_two, Real.sin_pi_div_two]
theorem neckE : (1 / Real.sin (Real.pi / 2)) ^ 3 * 0
    = 1 / Real.sin (Real.pi / 2) * 6 - 6 * CFT.CapNeckAssembly.boxValue 0
      (1 * (1 + Real.cos (Real.pi / 2) ^ 2) / Real.sin (Real.pi / 2) ^ 3)
      (-(1 * Real.cos (Real.pi / 2)) / Real.sin (Real.pi / 2) ^ 2)
      (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) := by
  norm_num [CFT.CapNeckAssembly.boxValue, Real.cos_pi_div_two, Real.sin_pi_div_two]
theorem cos00 : Real.cos 0 ≠ 0 := by simp
theorem sinh1 : Real.sin (Real.pi / 2) ≠ 0 := by simp

theorem G4 : 8 * Real.pi * (1 / (4 * Real.pi)) = 2 := by
  have := Real.pi_ne_zero
  field_simp <;> ring
theorem scaleE : 3 * (1 : ℝ) ^ 2 = 8 * Real.pi * (1 / (4 * Real.pi)) * (3 / (2 * 1 ^ 2)) := by
  rw [G4]; norm_num

/-! 閉じた宇宙 a = cos t の時刻 0 -/
theorem fr0 : (0 : ℝ) ^ 2 + 1 = 8 * Real.pi / 3 * (3 / (8 * Real.pi)) * Real.cos 0 ^ 2 := by
  have := Real.pi_ne_zero
  rw [Real.cos_zero]
  field_simp <;> ring
theorem dcos0 : HasDerivAt Real.cos 0 0 := (Real.hasDerivAt_cos 0).congr_deriv (by simp)
theorem icc0 : Nonempty (Set.Icc (0 : ℝ) Real.pi) := ⟨⟨0, le_rfl, Real.pi_pos.le⟩⟩
theorem sinC : Continuous fun x : Set.Icc (0 : ℝ) Real.pi => Real.sin x.1 := Real.continuous_sin.comp continuous_subtype_val

/-! 閉じた切り口 S³：R = sin x -/
theorem s3scal (x : ℝ) (hx : Real.sin x ≠ 0) :
    CFT.Junction.scalR (Real.sin x) (Real.cos x) (-Real.sin x) = 16 * Real.pi * 1 * (3 / (8 * Real.pi)) := by
  have hp := Real.pi_ne_zero
  unfold CFT.Junction.scalR
  rw [show 2 * (1 - Real.cos x ^ 2 - 2 * Real.sin x * -Real.sin x) = 6 * Real.sin x ^ 2 by
    linear_combination (-2) * Real.sin_sq_add_cos_sq x, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  field_simp <;> ring
theorem s3pole (x : ℝ) (hx : Real.sin x = 0) : Real.cos x * (1 - Real.cos x * Real.cos x) = 0 := by
  have h := Real.sin_sq_add_cos_sq x
  rw [hx] at h
  linear_combination (-Real.cos x) * h
theorem s3cont : Continuous fun x : ℝ => 4 * Real.pi * Real.sin x ^ 2 * (3 / (8 * Real.pi)) * Real.cos x :=
  ((continuous_const.mul (Real.continuous_sin.pow 2)).mul continuous_const).mul Real.continuous_cos
theorem dsin (x : ℝ) : HasDerivAt (fun x => -Real.sin x) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg

/-! 共形 Killing ベクトル ∂_η + ∂_φ -/
theorem ck0 : CFT.ConformalKilling.IsGeneralConformalKilling4 (fun _ _ _ _ => 1) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ _ => 1) := by
  constructor <;> intros <;> first
    | (simp; done)
    | exact (show Continuous fun _ : ℝ => (0 : ℝ) from continuous_const).congr fun _ => by simp
    | fun_prop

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

/-! ### 例 -/

theorem nv_BerryWignerDerivation_not_gaugeTransform_wignerFrame_berryFrame : hyp% CFT.BerryWignerDerivation.not_gaugeTransform_wignerFrame_berryFrame := by
  nonvac_split
  · exact ⟨3, 5, by norm_num, by norm_num, ![0, 0, 4], s3, trivial⟩

theorem nv_BerryWignerGauge_berry_wigner_not_gauge_equivalent : hyp% CFT.BerryWignerGauge.berry_wigner_not_gauge_equivalent := by
  nonvac_split
  · exact ⟨M2, inferInstance, d0, fun _ _ _ => by simp [d0], fun _ _ _ => by simp [d0], RingHom.id M2, 3, 5, by norm_num, by norm_num,
    p4, hp4, AW, AB, hW, hB, trivial⟩

theorem nv_BerryWignerHeadline_berry_wigner_headline_assembly : hyp% CFT.BerryWignerHeadline.berry_wigner_headline_assembly := by
  nonvac_split
  · exact ⟨3, 5, by norm_num, by norm_num, ![0, 0, 4], s3, 0, 0, trivial⟩
  · exact ⟨3, 5, by norm_num, by norm_num, ![0, 0, 4], s3, trivial⟩
  · exact ⟨3, 5, by norm_num, by norm_num, ![0, 0, 4], s3, 0, 0, trivial⟩

theorem nv_CapDiracPartner_neck_zero_mode_and_energy : hyp% CFT.CapDiracPartner.neck_zero_mode_and_energy := by
  nonvac_split
  · exact ⟨1, 0, 2, √3, by rw [Real.sq_sqrt (by norm_num)]; norm_num, rfl, trivial⟩

theorem nv_CapExpansion_xi3_marginally_trapped_front_before_collapse : hyp% CFT.CapExpansion.xi3_marginally_trapped_front_before_collapse := by
  nonvac_split
  · exact ⟨Real.pi / 4, 1, by linarith [Real.pi_pos], by linarith [Real.pi_pos], one_ne_zero, Real.pi / 4, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; exact sub_self _, trivial⟩

theorem nv_CapLinear_wRes_deriv : hyp% CFT.CapLinear.wRes_deriv := by
  nonvac_split
  · exact ⟨fun q => Real.cos q.2, (Real.contDiff_cos.comp contDiff_snd).contDiffOn, 0, 1, capD, trivial⟩

theorem nv_CapNeckBridge_xiii1_box_iff_scalar_flat : hyp% CFT.CapNeckBridge.xiii1_box_iff_scalar_flat := by
  nonvac_split
  · exact ⟨Real.cos 1, Real.cos 1, 0, CFT.HypothesisType.cos_one_pos.ne', by ring, trivial⟩

theorem nv_CapNeckBridge_xiii1_box_of_traceless : hyp% CFT.CapNeckBridge.xiii1_box_of_traceless := by
  nonvac_split
  · exact ⟨Real.cos 1, Real.cos 1, 0, 1, 0, CFT.HypothesisType.cos_one_pos.ne', by ring, by norm_num, rfl, trivial⟩

theorem nv_CapNeckBridge_xiii1_cap_neck_scalar_flat : hyp% CFT.CapNeckBridge.xiii1_cap_neck_scalar_flat := by
  nonvac_split
  · exact ⟨1, 0, Real.pi / 2, 0, 0, one_ne_zero, cos00, sinh1, capE, neckE, trivial⟩

theorem nv_CapNeckBridge_xiii3_cap_determines_scale_and_G : hyp% CFT.CapNeckBridge.xiii3_cap_determines_scale_and_G := by
  nonvac_split
  · exact ⟨1, 1, 1, 1 / (4 * Real.pi), 1 / (4 * Real.pi), 1 / (4 * Real.pi), one_ne_zero, one_pos, one_pos, scaleE, scaleE, scaleE, scaleE,
    trivial⟩

theorem nv_CapNeckFullAssembly_xiii1_full : hyp% CFT.CapNeckFullAssembly.xiii1_full := by
  nonvac_split
  · exact ⟨1, 0, Real.pi / 2, 1, 1, 0, 0, Real.cos 1, Real.cos 1, 0, 1, 0, one_pos, by linarith [Real.pi_pos], by linarith [Real.pi_pos], cos00,
    capE, neckE, CFT.HypothesisType.cos_one_pos.ne', by ring, by norm_num, rfl, trivial⟩

theorem nv_ClosedMassInversionEntry_no_spatial_infinity_end_of_compact : hyp% CFT.ClosedMassInversionEntry.no_spatial_infinity_end_of_compact := by
  nonvac_split
  · exact ⟨Set.Icc (0 : ℝ) Real.pi, inferInstance, icc0, fun x => Real.sin x.1, isCompact_univ, sinC, trivial⟩

theorem nv_ClosedMassInversionEntry_x4_closed_mass_assembly : hyp% CFT.ClosedMassInversionEntry.x4_closed_mass_assembly := by
  nonvac_split
  · exact ⟨Set.Icc (0 : ℝ) Real.pi, inferInstance, icc0, fun x => Real.sin x.1, isCompact_univ, sinC,
    Real.cos, 0, 1, 1, 0, 3 / (8 * Real.pi), 1, 1, 1, 0, 1, 1, 1, 0, 1, dcos0, cos00, fr0, rfl, rfl, rfl, rfl, trivial⟩

theorem nv_ClosedSliceMass_closed_dumbbell_total_energy_zero : hyp% CFT.ClosedSliceMass.closed_dumbbell_total_energy_zero := by
  nonvac_split
  · exact ⟨Real.sin, Real.cos, fun x => -Real.sin x, fun _ => 3 / (8 * Real.pi), 1, Real.pi, 1, Real.hasDerivAt_sin, Real.hasDerivAt_cos,
    s3cont, Real.sin_zero, Real.sin_pi, one_ne_zero, s3scal, s3pole, trivial⟩
  · exact ⟨Real.sin, Real.cos, fun x => -Real.sin x, fun _ => 3 / (8 * Real.pi), 1, Real.pi, 1, Real.hasDerivAt_sin, Real.hasDerivAt_cos,
    s3cont, Real.sin_zero, Real.sin_pi, one_ne_zero, s3scal, s3pole, 1, CFT.HypothesisType.sin_one_pos.ne', trivial⟩

theorem nv_ConformalKilling_exists_ck_and_const_D_of_deriv_eq_zero : hyp% CFT.ConformalKilling.exists_ck_and_const_D_of_deriv_eq_zero := by
  nonvac_split
  · exact ⟨_, _, _, _, ck0, by intros; simp, by intros; simp, by intros; simp, by intros; simp, trivial⟩

theorem nv_ConformalScalarCurvature_eh_density_conformal_frame_derived : hyp% CFT.ConformalScalarCurvature.eh_density_conformal_frame_derived := by
  nonvac_split
  · exact ⟨Real.cos 1, -Real.cos 1 ^ 8, ![-Real.sin 1, 0, 0, 0], fun i j => if i = 0 ∧ j = 0 then -Real.cos 1 else 0, Real.sin 1, Real.cos 1,
    Real.sin 1, Real.cos 1, CFT.HypothesisType.cos_one_pos, rfl, Real.sin_sq_add_cos_sq 1, CFT.HypothesisType.sin_one_pos.ne',
    CFT.HypothesisType.sin_one_pos.ne', trivial⟩

theorem nv_ConvexWzwDensity_convex_weighted_no_massless : hyp% CFT.ConvexWzwDensity.convex_weighted_no_massless := by
  nonvac_split
  · exact ⟨1, 2, fun _ _ => 1, fun _ => 1, fun _ => 0, le_rfl, fun _ _ => one_pos, fun _ => zero_le_one, fun _ => le_rfl, 0, 0, le_rfl,
    by simp, rfl, 0, one_pos, trivial⟩

theorem nv_DiracEigenId_xv20_hedgehog_of_identification : hyp% CFT.DiracEigenId.xv20_hedgehog_of_identification := by
  nonvac_split
  · exact ⟨fun lam => 2 * lam * (0 - 3 / 4 - 3 / 4) + 3 / 2, fun _ => rfl, 1 / 2, trivial⟩

theorem nv_FrontFlatAssembly_iii2_null_front_assembly : hyp% CFT.FrontFlatAssembly.iii2_null_front_assembly := by
  nonvac_split
  all_goals refine ⟨0, 1, -1, 0, 1, 1, by norm_num, by norm_num, one_ne_zero, one_pos, fun _ _ => -1, fun _ _ => -1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
    fun v => v + 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => -1, fun _ => 0, 
    fun _ _ _ _ => dcw _ _ _, fun _ _ _ _ => dcw _ _ _, fun _ _ => continuousOn_const, fun _ _ => continuousOn_const,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ φ φ' h hc ha hb => weakc (-1) (-1) 0 (-1) 0 1 (by norm_num) φ φ' h hc ha hb,
    fun v _ => drw v _, fun v _ => dcw _ _ _, fun v _ => dcw _ _ _, fun v _ => by beta_reduce; ring, fun v _ => by beta_reduce; ring, rfl, v1ne,
    fun v _ => by beta_reduce; ring, fun v => v, fun v => v, fun _ => 1, fun _ => 1, fun _ _ => rfl, fun v _ => diw v _, fun v _ => diw v _,
    1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, by norm_num, by norm_num, ?_⟩
  · exact trivial
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, trivial⟩

theorem nv_FrontFlatAssembly_iv2_jump_transport_assembly : hyp% CFT.FrontFlatAssembly.iv2_jump_transport_assembly := by
  nonvac_split
  all_goals refine ⟨0, 1, 1, one_ne_zero, fun _ => 1 / (√2 * 1), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun v => v + 1, fun _ => 1,
    fun _ => -1, fun _ => -1, fun _ => 0, fun _ => 0, fun _ => -1, fun _ _ => dcw _ _ _, fun _ _ => dcw _ _ _, fun _ _ => rfl,
    fun _ _ => rfl, fun v _ => drw v _, fun _ _ => dcw _ _ _, fun _ _ => dcw _ _ _, fun v _ => by beta_reduce; ring,
    fun v _ => by beta_reduce; ring, rfl, v1ne, rfl, rfl, 0, -(2 * 1 ^ 2 * (1 / (√2 * 1)) ^ 2 / 1), 0, by beta_reduce; ring,
    by beta_reduce; ring, ?_⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, trivial⟩
  · exact trivial

end CFT.NonemptyTextHandA
