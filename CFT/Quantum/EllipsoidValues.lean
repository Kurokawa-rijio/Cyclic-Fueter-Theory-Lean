/-
  楕円体の Dirac 作用素の近似の固有スピノル：作用素の値（VII.4 の道具）。

  KE s = ½hs（定数スピノル）、K(W s) = ((N − 1)/2)W s − ((N + 1)/2)qs、‖(KE − K)W s‖ = O(t)|s|。
  近似の固有スピノルどうしの内積は、|s|² × 球面の上の関数の積分になる（`ip_co_KE` など）。
-/
import CFT.Quantum.EllipsoidWeights

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-! ### KE の値 -/

theorem KE_co {t : ℝ} (hm : ∀ j, 0 < mt b t j) (s : S) : KE γ (mt b t) hm (co s) = (1 / 2 : ℝ) • mulF (hF (mt b t)) (hF_sm hm) (co s) := by
  have h : rs γ (fun k j => mt b t k * mt b t j / 2) (co s : SV N S) = 0 := by
    rw [rs_apply]
    have : ∀ k j : Fin N, Rot k j (co s : SV N S) = 0 := fun k j => by
      rw [Rot_apply, D_co, D_co, map_zero, map_zero, sub_zero]
    simp only [this, map_zero, smul_zero, sum_const_zero, neg_zero]
  show KW γ _ _ _ _ = _
  rw [KW_apply, h, add_zero]

theorem Kr_Ws (hγ : IsCliff γ) (hN : N ≠ 0) (hb : ∑ j, b j = 0) (s : S) :
    Kr γ (Ws γ b s) = (((N : ℝ) - 1) / 2) • Ws γ b s - (((N : ℝ) + 1) / 2) • mulF (qF b) (qF_sm b) (co s) := by
  rw [Kr_apply, Gam_Ws hγ hN hb]
  module

/-- 補題（中）：‖(KE − K)W s‖ ≤ C|t||s| -/
theorem KE_Ws (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    ‖KE γ (mt b t) (mt_pos b t) (Ws γ b s) - Kr γ (Ws γ b s)‖ ≤ C * |t| * ‖s‖ := by
  obtain ⟨c, τ, hc, hτ, -, h⟩ := coef_est (N := N) hb
  obtain ⟨w, hw, hW⟩ := norm_Ws hγ b
  obtain ⟨q, hq⟩ := sm_bdd (qF_sm b)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set k := ((N : ℝ) - 1) / 2 * w + ((N : ℝ) + 1) / 2 * (|q| * √(vol0 N))
  have hk : 0 ≤ k := by
    have : 0 ≤ ((N : ℝ) - 1) / 2 := by linarith
    positivity
  refine ⟨c * (2 * N ^ 2 * k + (1 + 4 * N ^ 3) * w), τ, by positivity, hτ, fun t ht s => ?_⟩
  obtain ⟨h1, -, h3, -, -⟩ := h t ht
  have e := KW_sub hγ hN (hF_sm (mt_pos b t)) (c := fun k j => mt b t k * mt b t j / 2) (by positivity) h1 h3 (Ws γ b s)
  have kr : ‖Kr γ (Ws γ b s)‖ ≤ k * ‖s‖ := by
    rw [Kr_Ws hγ (by omega) hb]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ((N : ℝ) - 1) / 2), Real.norm_of_nonneg (by positivity)]
    have a1 := mul_le_mul_of_nonneg_left (hW s) (by linarith : 0 ≤ ((N : ℝ) - 1) / 2)
    have a2 : ‖mulF (qF b) (qF_sm b) (co s : SV N S)‖ ≤ |q| * (√(vol0 N) * ‖s‖) :=
      (norm_mulF _ (abs_nonneg q) (fun w => (hq w).trans (le_abs_self _)) _).trans (mul_le_mul_of_nonneg_left (norm_co s) (abs_nonneg _))
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ ((N : ℝ) + 1) / 2)
    simp only [k]
    linarith
  refine e.trans ?_
  calc c * |t| * (2 * N ^ 2 * ‖Kr γ (Ws γ b s)‖ + (1 + 4 * N ^ 3) * ‖Ws γ b s‖)
      ≤ c * |t| * (2 * N ^ 2 * (k * ‖s‖) + (1 + 4 * N ^ 3) * (w * ‖s‖)) := by
        have := hW s
        gcongr
    _ = c * (2 * N ^ 2 * k + (1 + 4 * N ^ 3) * w) * |t| * ‖s‖ := by ring

/-! ### 内積の値 -/

/-- 補題（軽）：各点の内積が F(w)|s|² なら、内積は (∫F)|s|² -/
theorem ip_pt {f g : SV N S} (F : Eu N → ℝ) (s : S) (h : ∀ w : sphere (0 : Eu N) 1, ⟪f.at' w, g.at' w⟫ = F w * ‖s‖ ^ 2) :
    ⟪f, g⟫ = (∫ w, F (w : Eu N) ∂sg N) * ‖s‖ ^ 2 := by
  rw [← MeasureTheory.integral_mul_right]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)

theorem ip_co_KE {t : ℝ} (hm : ∀ j, 0 < mt b t j) (s : S) :
    ⟪(co s : SV N S), KE γ (mt b t) hm (co s)⟫ = (∫ w, 1 / 2 * hF (mt b t) (w : Eu N) ∂sg N) * ‖s‖ ^ 2 :=
  ip_pt (fun x => 1 / 2 * hF (mt b t) x) s fun w => by
    rw [KE_co, smul_at, mulF_at, co_at, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring

theorem ip_Ws_KE (hγ : IsCliff γ) {t : ℝ} (hm : ∀ j, 0 < mt b t j) (s : S) :
    ⟪Ws γ b s, KE γ (mt b t) hm (co s)⟫ = (∫ w, 1 / 2 * hF (mt b t) (w : Eu N) * o1 b w ∂sg N) * ‖s‖ ^ 2 :=
  ip_pt (fun x => 1 / 2 * hF (mt b t) x * o1 b x) s fun w => by
    rw [KE_co, smul_at, mulF_at, co_at, real_inner_smul_right, real_inner_smul_right, Ws_inner hγ]
    unfold o1
    ring

theorem ip_Ws_Kr (hγ : IsCliff γ) (hN : N ≠ 0) (hb : ∑ j, b j = 0) (s : S) :
    ⟪Ws γ b s, Kr γ (Ws γ b s)⟫
      = (∫ w, (((N : ℝ) - 1) / 2 * o2 b (w : Eu N) + -(((N : ℝ) + 1) / 2) * (qF b w * o1 b w)) ∂sg N) * ‖s‖ ^ 2 :=
  ip_pt (fun x => ((N : ℝ) - 1) / 2 * o2 b x + -(((N : ℝ) + 1) / 2) * (qF b x * o1 b x)) s fun w => by
    rw [Kr_Ws hγ hN hb, sub_at, smul_at, smul_at, mulF_at, co_at, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, Ws_inner hγ, Ws_norm hγ]
    unfold o1 o2
    ring

theorem ip_wTt (hγ : IsCliff γ) {t : ℝ} (hm : ∀ j, 0 < mt b t j) (s : S) :
    ⟪mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s), Tt γ b t s⟫
      = (∫ w, wF (mt b t) (w : Eu N) * (1 + 2 * t * o1 b w + t ^ 2 * o2 b w) ∂sg N) * ‖s‖ ^ 2 :=
  ip_pt (fun x => wF (mt b t) x * (1 + 2 * t * o1 b x + t ^ 2 * o2 b x)) s fun w => by
    rw [mulF_at, real_inner_smul_left, Tt_at hγ]
    ring

end CFT.EllipsoidSphere
