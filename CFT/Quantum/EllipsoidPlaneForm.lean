/-
  近似の固有空間の上の評価を、L² の内積 B の形にする（VII.4 の道具）。

  B(Kz − λJz, Kz − λJz) ≤ (C't²)²B(z, z)（`res_B`）、B(Kz, Kz) ≥ (λ² − C'|t|³)B(z, z)（`low_B`）。
-/
import CFT.Quantum.EllipsoidPlaneEst
import CFT.Quantum.EllipsoidWeightBounds

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 補題（中）：近似の固有空間の上の、残りの B での大きさ -/
theorem res_B (hγ : IsCliff γ) {t C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hr : ∀ s s' : S, ‖KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (TU γ b t (s, -s'))‖
      ≤ C * |t| ^ 2 * (‖s‖ + ‖s'‖))
    (hl : ∀ s : S, c * ‖s‖ ^ 2 ≤ Bt (mt b t) (mt_pos b t) (Tt γ b t s) (Tt γ b t s)) (hw : ∀ w : sphere (0 : Eu N) 1, 1 / 2 ≤ wF (mt b t) w) (s s' : S) :
    Bt (mt b t) (mt_pos b t) (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s'))
        (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s'))
      ≤ (2 * C / √c * |t| ^ 2) ^ 2 * Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s')) := by
  have e : Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s')
      = mulF (fun x => (wF (mt b t) x)⁻¹) (wi_sm (mt_pos b t))
        (KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (TU γ b t (s, -s'))) := by
    rw [map_sub, map_smul, wi_w, Kt_apply]
  rw [e]
  refine (Bt_wi_le (mt_pos b t) hw _).trans ?_
  have a1 := pow_le_pow_left (norm_nonneg _) (hr s s') 2
  have a2 : (‖s‖ + ‖s'‖) ^ 2 ≤ 2 * (‖s‖ ^ 2 + ‖s'‖ ^ 2) := by nlinarith [sq_nonneg (‖s‖ - ‖s'‖)]
  have a3 : ‖s‖ ^ 2 + ‖s'‖ ^ 2 ≤ Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s')) / c := by
    rw [le_div_iff₀ hc, Bt_TU hγ]
    linarith [hl s, hl s']
  calc 2 * _ ≤ 2 * (C * |t| ^ 2 * (‖s‖ + ‖s'‖)) ^ 2 := by linarith
    _ = 2 * (C * |t| ^ 2) ^ 2 * (‖s‖ + ‖s'‖) ^ 2 := by ring
    _ ≤ 2 * (C * |t| ^ 2) ^ 2 * (2 * (‖s‖ ^ 2 + ‖s'‖ ^ 2)) := mul_le_mul_of_nonneg_left a2 (by positivity)
    _ ≤ 2 * (C * |t| ^ 2) ^ 2 * (2 * (Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s')) / c)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by
        have hs : √c ^ 2 = c := Real.sq_sqrt hc.le
        have hs0 : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
        rw [mul_pow, div_pow, hs]
        ring

/-- 補題（中）：近似の固有空間の上の B(Kz, Kz) の下からの評価 -/
theorem low_B (hγ : IsCliff γ) {t C c L : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (h0 : 0 ≤ lam b t) (hL : lam b t ≤ L)
    (hJ : ∀ s s' : S, |⟪TU γ b t (s, -s'), KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))⟫
      - lam b t * Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s'))| ≤ C * |t| ^ 3 * (‖s‖ ^ 2 + ‖s'‖ ^ 2))
    (hl : ∀ s : S, c * ‖s‖ ^ 2 ≤ Bt (mt b t) (mt_pos b t) (Tt γ b t s) (Tt γ b t s)) (s s' : S) :
    (lam b t ^ 2 - 2 * L * C / c * |t| ^ 3) * Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s'))
      ≤ Bt (mt b t) (mt_pos b t) (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) := by
  set β := Bt (S := S) (mt b t) (mt_pos b t)
  have hJ' := hJ s s'
  have hv : β (TU γ b t (s, -s')) (TU γ b t (s, -s')) = β (TU γ b t (s, s')) (TU γ b t (s, s')) := Bt_J hγ t s s'
  have hz : c * (‖s‖ ^ 2 + ‖s'‖ ^ 2) ≤ β (TU γ b t (s, s')) (TU γ b t (s, s')) := by
    have : β (TU γ b t (s, s')) (TU γ b t (s, s')) = _ := Bt_TU hγ t s s'
    rw [this]
    linarith [hl s, hl s']
  have hk : β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) (TU γ b t (s, -s'))
      = ⟪TU γ b t (s, -s'), KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))⟫ := by
    rw [real_inner_comm]
    exact Bt_K _ _ _
  have hn : 0 ≤ β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s'))
      (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s')) := Bt_nonneg _ _
  have hx : β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s'))
      (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • TU γ b t (s, -s'))
      = β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s')))
        - 2 * lam b t * β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) (TU γ b t (s, -s')) + lam b t ^ 2 * β (TU γ b t (s, -s')) (TU γ b t (s, -s')) := by
    have hcm : β (TU γ b t (s, -s')) (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) = β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) (TU γ b t (s, -s')) := Bt_comm _ _ _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hcm]
    ring
  rw [hx, hv, hk] at hn
  generalize β (TU γ b t (s, s')) (TU γ b t (s, s')) = X at *
  generalize β (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) (Kt γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))) = Y at *
  generalize ⟪TU γ b t (s, -s'), KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))⟫ = J at *
  have hX : 0 ≤ X := le_trans (by positivity) hz
  have h1 : ‖s‖ ^ 2 + ‖s'‖ ^ 2 ≤ X / c := by rw [le_div_iff₀ hc]; linarith
  have h2 : lam b t * X - J ≤ C * |t| ^ 3 * (X / c) := by
    have := (abs_le.mp hJ').1
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * |t| ^ 3)
    linarith
  have h4 : lam b t * (lam b t * X - J) ≤ L * (C * |t| ^ 3 * (X / c)) :=
    (mul_le_mul_of_nonneg_left h2 h0).trans (mul_le_mul_of_nonneg_right hL (by positivity))
  have h5 : 2 * L * C / c * |t| ^ 3 * X = 2 * (L * (C * |t| ^ 3 * (X / c))) := by ring
  have h6 : (lam b t ^ 2 - 2 * L * C / c * |t| ^ 3) * X = lam b t ^ 2 * X - 2 * (L * (C * |t| ^ 3 * (X / c))) := by rw [← h5]; ring
  rw [h6]
  linarith

end CFT.EllipsoidSphere
