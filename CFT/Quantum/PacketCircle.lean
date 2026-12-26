/-
  x の側の波束 X_η = (πε)^{−1/4}e^{−R²/4ε}a((R/2)e^{−iη}; x)（VI.8-B の道具）。

  （1）X_η は、中心 R cos η、運動量 −R sin η の Gauss 型の波束に、絶対値 1 の定数を掛けたもの（`Xw_eq`）。
  （2）∫conj(X_η′)X_η dx = exp((R²/2ε)(e^{−i(η−η′)} − 1))（`Xw_inner`）。
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import CFT.Quantum.PacketGauss
import CFT.Quantum.CoherentCircle

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent

variable {ε R : ℝ}

/-- 規格化の定数（定義） -/
noncomputable def Nx (ε R : ℝ) : ℝ := gN ε * Real.exp (-(R ^ 2 / (4 * ε)))
/-- x の側の波束（定義） -/
noncomputable def Xw (ε R η x : ℝ) : ℂ := Nx ε R * ck ε (zc (R / 2) η) x
/-- 絶対値 1 の定数（定義） -/
noncomputable def ps (ε R η : ℝ) : ℂ := cexp ((-(R ^ 2 * Real.cos η * Real.sin η / (2 * ε)) : ℝ) * I)

theorem ps_norm (ε R η : ℝ) : ‖ps ε R η‖ = 1 := by unfold ps; rw [Complex.norm_eq_abs, abs_exp_ofReal_mul_I]

theorem zc_eq (r η : ℝ) : zc r η = (r * Real.cos η : ℝ) + (-(r * Real.sin η) : ℝ) * I := by
  unfold zc
  have e : cexp (-(η * I)) = Real.cos η - Real.sin η * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  first
    | rw [e]; push_cast; ring
    | (rw [show -((η : ℂ) * I) = -(η * I) from rfl, e]; push_cast; ring)

theorem gw_eq (c P x : ℝ) : gw ε c P x = gN ε * (cexp ((-((x - c) ^ 2 / (2 * ε)) : ℝ)) * cexp ((P * (x - c) / ε : ℝ) * I)) := by
  unfold gw cx ga gb gE
  rw [exp_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  push_cast
  ring

/-- 定理（中・主） -/
theorem Xw_eq (hε : ε ≠ 0) (η x : ℝ) : Xw ε R η x = ps ε R η * gw ε (R * Real.cos η) (-(R * Real.sin η)) x := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  rw [gw_eq]
  unfold Xw Nx ps ck
  rw [zc_eq, ofReal_mul, ofReal_exp]
  have e : cexp ((-(R ^ 2 / (4 * ε)) : ℝ)) * cexp ((-((x : ℂ) * x) / 2 + 2 * x * ((R / 2 * Real.cos η : ℝ) + (-(R / 2 * Real.sin η) : ℝ) * I)
        - ((R / 2 * Real.cos η : ℝ) + (-(R / 2 * Real.sin η) : ℝ) * I) * ((R / 2 * Real.cos η : ℝ) + (-(R / 2 * Real.sin η) : ℝ) * I)) / ε)
      = cexp ((-(R ^ 2 * Real.cos η * Real.sin η / (2 * ε)) : ℝ) * I)
        * (cexp ((-((x - R * Real.cos η) ^ 2 / (2 * ε)) : ℝ)) * cexp ((-(R * Real.sin η) * (x - R * Real.cos η) / ε : ℝ) * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have t : (Real.sin η : ℂ) ^ 2 + (Real.cos η : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq η
    generalize Real.sin η = s at *
    generalize Real.cos η = c at *
    push_cast
    field_simp
    linear_combination (norm := skip) (0 : ℂ) * t
    ring_nf
    simp only [I_sq]
    have t2 : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by linear_combination t
    ring_nf
    first
      | done
      | (rw [t2]; ring)
  calc _ = (gN ε : ℂ) * (cexp ((-(R ^ 2 / (4 * ε)) : ℝ)) * _) := by rw [mul_assoc]
    _ = _ := by rw [e]; ring

/-- 補題（軽）：絶対値 1 の定数を掛けても `Loc` のまま -/
theorem Loc.phase {C K x0 P : ℝ} {w w1 : ℝ → ℂ} (h : Loc C ε K x0 P w w1) {z : ℂ} (hz : ‖z‖ = 1) : Loc C ε K x0 P (fun x => z * w x) fun x => z * w1 x where
  C0 := h.C0
  d x := (h.d x).const_mul z
  c1 := continuous_const.mul h.c1
  b0 x := by rw [norm_mul, hz, one_mul]; exact h.b0 x
  b1 x := by rw [norm_mul, hz, one_mul]; exact h.b1 x
  m0 := by simp only [norm_mul, hz, one_mul]; exact h.m0
  m1 := by simp only [norm_mul, hz, one_mul]; exact h.m1
  m2 := by
    have e : ∀ x, ‖ε * (z * w1 x) - I * P * (z * w x)‖ = ‖ε * w1 x - I * P * w x‖ := fun x => by
      rw [show ε * (z * w1 x) - I * P * (z * w x) = z * (ε * w1 x - I * P * w x) by ring, norm_mul, hz, one_mul]
    simp only [e]
    exact h.m2

/-- 定理（中）：X_η は (R cos η, −R sin η) に集まっている -/
theorem Xw_loc (hε : 0 < ε) (η : ℝ) : ∃ (C : ℝ) (w1 : ℝ → ℂ), Loc C ε 4 (R * Real.cos η) (-(R * Real.sin η)) (Xw ε R η) w1 := by
  obtain ⟨C, h⟩ := gw_loc (ε := ε) (R * Real.cos η) (-(R * Real.sin η)) hε
  have e : Xw ε R η = fun x => ps ε R η * gw ε (R * Real.cos η) (-(R * Real.sin η)) x := funext fun x => Xw_eq hε.ne' η x
  exact ⟨C, _, by rw [e]; exact h.phase (ps_norm ε R η)⟩

/-- 補題（中）：η によらない評価 -/
theorem Xw_le (hε : 0 < ε) (hR : 0 ≤ R) (η x : ℝ) : ‖Xw ε R η x‖ ≤ 2 * (gN ε * Real.exp (2 * ε + 2 * R)) * Real.exp (-|x|) := by
  rw [Xw_eq hε.ne', norm_mul, ps_norm, one_mul]
  refine gw_le _ _ hε ?_ x
  rw [abs_mul, _root_.abs_of_nonneg hR]
  exact mul_le_of_le_one_right hR (Real.abs_cos_le_one η)

end CFT.WavePacket
