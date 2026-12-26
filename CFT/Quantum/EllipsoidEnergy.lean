/-
  近似の固有スピノルのエネルギー（VII.4 の道具）：⟨u, KE u⟩ − λ∫w|u|² = O(t³)|s|²（`J_est`）。
-/
import CFT.Quantum.EllipsoidValues
import CFT.Quantum.EllipsoidEnergyIntegral

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 補題（中）：⟨u, KE u⟩ − λ∫w|u|² = (∫Φ)|s|² + t²⟨W s, (KE − K)W s⟩ -/
theorem J_eq (hγ : IsCliff γ) (hN : N ≠ 0) (hb : ∑ j, b j = 0) {t : ℝ} (hm : ∀ j, 0 < mt b t j) (s : S) :
    ⟪Tt γ b t s, KE γ (mt b t) hm (Tt γ b t s)⟫ - lam b t * ⟪mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s), Tt γ b t s⟫
      = (∫ w, Phi b t (w : Eu N) ∂sg N) * ‖s‖ ^ 2 + t ^ 2 * ⟪Ws γ b s, KE γ (mt b t) hm (Ws γ b s) - Kr γ (Ws γ b s)⟫ := by
  have k1 : ⟪Tt γ b t s, KE γ (mt b t) hm (Tt γ b t s)⟫ = ⟪co s, KE γ (mt b t) hm (co s)⟫ + 2 * t * ⟪Ws γ b s, KE γ (mt b t) hm (co s)⟫
      + t ^ 2 * ⟪Ws γ b s, KE γ (mt b t) hm (Ws γ b s)⟫ := by
    have e' : ⟪(co s : SV N S), KE γ (mt b t) hm (Ws γ b s)⟫ = ⟪Ws γ b s, KE γ (mt b t) hm (co s)⟫ := by
      rw [← KE_symm hγ hm, real_inner_comm]
    rw [Tt_apply, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, e']
    ring
  have s1 : Sm (fun x : Eu N => 1 / 2 * hF (mt b t) x) := (Sm.const _).mul (hF_sm hm)
  have s2 : Sm (fun x : Eu N => 1 / 2 * hF (mt b t) x * o1 b x) := s1.mul (o1_sm b)
  have s4 : Sm (fun x : Eu N => wF (mt b t) x * (1 + 2 * t * o1 b x + t ^ 2 * o2 b x)) :=
    (wF_sm hm).mul (((Sm.const 1).add ((Sm.const (2 * t)).mul (o1_sm b))).add ((Sm.const (t ^ 2)).mul (o2_sm b)))
  have i2 := ((Sm.const (2 * t)).mul s2).int
  have i3 := ((Sm.const (t ^ 2)).mul (g2_sm b)).int
  have i12 := (s1.add ((Sm.const (2 * t)).mul s2)).int
  have i123 := ((s1.add ((Sm.const (2 * t)).mul s2)).add ((Sm.const (t ^ 2)).mul (g2_sm b))).int
  have i4 := ((Sm.const (lam b t)).mul s4).int
  have j5 : ∫ w, Phi b t (w : Eu N) ∂sg N = ∫ w, 1 / 2 * hF (mt b t) (w : Eu N) ∂sg N + 2 * t * ∫ w, 1 / 2 * hF (mt b t) (w : Eu N) * o1 b w ∂sg N
      + t ^ 2 * ∫ w, g2 b (w : Eu N) ∂sg N - lam b t * ∫ w, wF (mt b t) (w : Eu N) * (1 + 2 * t * o1 b w + t ^ 2 * o2 b w) ∂sg N := by
    rw [← MeasureTheory.integral_mul_left, ← MeasureTheory.integral_mul_left, ← MeasureTheory.integral_mul_left,
      ← MeasureTheory.integral_add s1.int i2, ← MeasureTheory.integral_add i12 i3, ← MeasureTheory.integral_sub i123 i4]
    rfl
  have j3 := ip_Ws_Kr hγ hN hb s
  rw [k1, ip_co_KE hm, ip_Ws_KE hγ hm, ip_wTt hγ hm, inner_sub_right, j3, j5]
  unfold g2
  ring

/-- 定理（中・主）：⟨u, KE u⟩ − λ∫w|u|² = O(t³)|s|² -/
theorem J_est (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    |⟪Tt γ b t s, KE γ (mt b t) (mt_pos b t) (Tt γ b t s)⟫ - lam b t * ⟪mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s), Tt γ b t s⟫|
      ≤ C * |t| ^ 3 * ‖s‖ ^ 2 := by
  obtain ⟨C, τ, hC0, hτ, hC⟩ := int_Phi hb (show N ≠ 0 by omega)
  obtain ⟨D, σ, hD, hσ, hDt⟩ := KE_Ws hγ hN hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨C + w0 * D, min τ σ, by positivity, lt_min hτ hσ, fun t ht s => ?_⟩
  have h1 := hC t (ht.trans (min_le_left _ _))
  have a1 := hDt t (ht.trans (min_le_right _ _)) s
  rw [J_eq hγ (by omega) hb]
  have h2 : |t ^ 2 * ⟪Ws γ b s, KE γ (mt b t) (mt_pos b t) (Ws γ b s) - Kr γ (Ws γ b s)⟫| ≤ w0 * D * |t| ^ 3 * ‖s‖ ^ 2 := by
    rw [abs_mul, abs_pow]
    calc |t| ^ 2 * |⟪Ws γ b s, KE γ (mt b t) (mt_pos b t) (Ws γ b s) - Kr γ (Ws γ b s)⟫| ≤ |t| ^ 2 * ((w0 * ‖s‖) * (D * |t| * ‖s‖)) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hW s) a1 (norm_nonneg _) (by positivity))) (by positivity)
      _ = w0 * D * |t| ^ 3 * ‖s‖ ^ 2 := by ring
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖s‖)]
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖s‖)
  calc _ ≤ C * |t| ^ 3 * ‖s‖ ^ 2 + w0 * D * |t| ^ 3 * ‖s‖ ^ 2 := add_le_add this h2
    _ = (C + w0 * D) * |t| ^ 3 * ‖s‖ ^ 2 := by ring

end CFT.EllipsoidSphere
