/-
  面積の密度 w が 1 に近いときの、L² の内積 B と ∫⟨·,·⟩ の比較（VII.4 の道具）。
-/
import CFT.Quantum.EllipsoidForm

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {m : Fin N → ℝ}

/-- 補題（軽）：w ≤ 1 + ε なら B(f, f) ≤ (1 + ε)‖f‖² -/
theorem Bt_le (hm : ∀ j, 0 < m j) {ε : ℝ} (h : ∀ w : sphere (0 : Eu N) 1, wF m w ≤ 1 + ε) (f : SV N S) : Bt m hm f f ≤ (1 + ε) * ‖f‖ ^ 2 := by
  rw [norm_pt, ← MeasureTheory.integral_mul_left]
  have i1 : MeasureTheory.Integrable (fun w => ‖f.at' w‖ ^ 2) (sg N) := by simpa only [real_inner_self_eq_norm_sq] using ip_int f f
  refine MeasureTheory.integral_mono (ip_int _ _) (i1.const_mul _) fun w => ?_
  show ⟪(mulF (wF m) (wF_sm hm) f).at' w, f.at' w⟫ ≤ (1 + ε) * ‖f.at' w‖ ^ 2
  rw [mulF_at, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (h w) (sq_nonneg _)

theorem Bt_wi (hm : ∀ j, 0 < m j) (f : SV N S) :
    Bt m hm (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) = ∫ w, (wF m (w : Eu N))⁻¹ * ‖f.at' w‖ ^ 2 ∂sg N := by
  rw [Bt_apply, w_wi hm]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ⟪f.at' w, (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f).at' w⟫ = _
  rw [mulF_at, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem wi_int (hm : ∀ j, 0 < m j) (f : SV N S) : MeasureTheory.Integrable (fun w : sphere (0 : Eu N) 1 => (wF m (w : Eu N))⁻¹ * ‖f.at' w‖ ^ 2) (sg N) := by
  have h := ip_int f (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f)
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  show ⟪f.at' w, (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f).at' w⟫ = _
  rw [mulF_at, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- 補題（軽）：w ≤ 1 + ε なら ‖f‖² ≤ (1 + ε)B(w⁻¹f, w⁻¹f) -/
theorem le_Bt_wi (hm : ∀ j, 0 < m j) {ε : ℝ} (h : ∀ w : sphere (0 : Eu N) 1, wF m w ≤ 1 + ε) (f : SV N S) :
    ‖f‖ ^ 2 ≤ (1 + ε) * Bt m hm (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) := by
  rw [Bt_wi, norm_pt, ← MeasureTheory.integral_mul_left]
  have i1 : MeasureTheory.Integrable (fun w => ‖f.at' w‖ ^ 2) (sg N) := by simpa only [real_inner_self_eq_norm_sq] using ip_int f f
  refine MeasureTheory.integral_mono i1 ((wi_int hm f).const_mul _) fun w => ?_
  show ‖f.at' w‖ ^ 2 ≤ (1 + ε) * ((wF m (w : Eu N))⁻¹ * ‖f.at' w‖ ^ 2)
  have p := wF_pos hm (sph_ne w)
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [← div_eq_mul_inv, one_le_div p]
  exact h w

/-- 補題（軽）：w ≥ 1/2 なら B(w⁻¹f, w⁻¹f) ≤ 2‖f‖² -/
theorem Bt_wi_le (hm : ∀ j, 0 < m j) (h : ∀ w : sphere (0 : Eu N) 1, 1 / 2 ≤ wF m w) (f : SV N S) :
    Bt m hm (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) ≤ 2 * ‖f‖ ^ 2 := by
  rw [Bt_wi, norm_pt, ← MeasureTheory.integral_mul_left]
  have i1 : MeasureTheory.Integrable (fun w => ‖f.at' w‖ ^ 2) (sg N) := by simpa only [real_inner_self_eq_norm_sq] using ip_int f f
  refine MeasureTheory.integral_mono (wi_int hm f) (i1.const_mul 2) fun w => ?_
  have p := wF_pos hm (sph_ne w)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [inv_le_comm₀ p two_pos]
  have := h w
  linarith

/-- 補題（中）：‖KE χ‖ ≥ g'‖χ‖ と w ≤ 1 + ε、g(1 + ε) ≤ g' から、g²B(χ, χ) ≤ B(Kχ, Kχ) -/
theorem gap_form (hm : ∀ j, 0 < m j) {ε g g' : ℝ} (hε : 0 ≤ ε) (hg : 0 ≤ g) (h : ∀ w : sphere (0 : Eu N) 1, wF m w ≤ 1 + ε)
    (hgg : g * (1 + ε) ≤ g') {χ : SV N S} (hχ : g' * ‖χ‖ ≤ ‖KE γ m hm χ‖) : g ^ 2 * Bt m hm χ χ ≤ Bt m hm (Kt γ m hm χ) (Kt γ m hm χ) := by
  have a1 := Bt_le hm h χ
  have a2 := le_Bt_wi hm h (KE γ m hm χ)
  have h1 : 0 < 1 + ε := by linarith
  have a3 : (g * (1 + ε) * ‖χ‖) ^ 2 ≤ ‖KE γ m hm χ‖ ^ 2 :=
    pow_le_pow_left (by positivity) ((mul_le_mul_of_nonneg_right hgg (norm_nonneg _)).trans hχ) 2
  have a4 : (1 + ε) * (g ^ 2 * Bt m hm χ χ) ≤ (1 + ε) * Bt m hm (Kt γ m hm χ) (Kt γ m hm χ) := by
    refine le_trans ?_ (a3.trans a2)
    calc (1 + ε) * (g ^ 2 * Bt m hm χ χ) ≤ (1 + ε) * (g ^ 2 * ((1 + ε) * ‖χ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 (sq_nonneg _)) h1.le
      _ = (g * (1 + ε) * ‖χ‖) ^ 2 := by ring
  exact le_of_mul_le_mul_left a4 h1

end CFT.EllipsoidSphere
