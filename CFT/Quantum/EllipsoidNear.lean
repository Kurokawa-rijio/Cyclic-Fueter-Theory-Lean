/-
  近似の固有スピノルと、丸い球の固有スピノルの近さ（VII.4 の道具）。

  ‖s − wu‖ = O(t)|s|（`near1`）、‖νs − wν_tu‖ = O(t)|s|（`near2`）。
-/
import CFT.Quantum.EllipsoidValues

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 補題（軽）：|w| ≤ 2 -/
theorem wF_le {t c : ℝ} (h2 : ∀ w : sphere (0 : Eu N) 1, |wF (mt b t) w - 1| ≤ c * |t|) (h5 : c * |t| ≤ 1 / 2) (w : sphere (0 : Eu N) 1) :
    |wF (mt b t) w| ≤ 2 := by
  have := (abs_le.mp (h2 w)).2
  rw [abs_of_pos (wF_pos (mt_pos b t) (sph_ne w))]
  linarith

/-- 定理（中）：‖s − wu‖ = O(t)|s| -/
theorem near1 (hγ : IsCliff γ) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    ‖co s - mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)‖ ≤ C * |t| * ‖s‖ := by
  obtain ⟨c, τ, hc, hτ, -, h⟩ := coef_est (N := N) hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨c * √(vol0 N) + 2 * w0, τ, by positivity, hτ, fun t ht s => ?_⟩
  obtain ⟨-, h2, -, -, h5⟩ := h t ht
  have t0 := abs_nonneg t
  have hw := wF_sm (mt_pos b t)
  have e : co s - mulF (wF (mt b t)) hw (Tt γ b t s)
      = mulF (fun x => 1 + -1 * wF (mt b t) x) ((Sm.const _).add ((Sm.const _).mul hw)) (co s) - t • mulF (wF (mt b t)) hw (Ws γ b s) := by
    refine ext' fun w => ?_
    simp only [Tt_apply, sub_at, add_at, smul_at, mulF_at, co_at]
    module
  have b1 := norm_mulF ((Sm.const (N := N) (1 : ℝ)).add ((Sm.const (-1 : ℝ)).mul hw)) (c := c * |t|) (by positivity)
    (fun w => by rw [show (1 : ℝ) + -1 * wF (mt b t) w = -(wF (mt b t) w - 1) by ring, abs_neg]; exact h2 w) (co s : SV N S)
  have b2 := norm_mulF hw zero_le_two (wF_le h2 h5) (Ws γ b s)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have a1 := mul_le_mul_of_nonneg_left (norm_co (N := N) s) (by positivity : 0 ≤ c * |t|)
  have a2 := mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left (hW s) zero_le_two)) t0
  linarith

theorem norm_eb (j : Fin N) : ‖(eb j : Eu N)‖ = 1 := by
  have h := inner_eb_eb j j
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq (norm_nonneg _) zero_le_one).mp (by rw [h, one_pow])

/-- 補題（中）：|x − w·n(x)| ≤ Nc|t| -/
theorem nd_near {t c : ℝ} (h4 : ∀ j, |mt b t j - 1| ≤ c * |t|) (hc : 0 ≤ c * |t|) (w : sphere (0 : Eu N) 1) :
    ‖(w : Eu N) - wF (mt b t) w • nd (mt b t) w‖ ≤ N * (c * |t|) := by
  have e : (w : Eu N) - wF (mt b t) w • nd (mt b t) w = ∑ j, ((1 - mt b t j) * u j w) • (eb j : Eu N) := by
    have h1 : (w : Eu N) = ∑ j, u j (w : Eu N) • (eb j : Eu N) :=
      (eq_sum_eb (w : Eu N)).trans (sum_congr rfl fun j _ => by rw [u_sp])
    have h2 : wF (mt b t) w • nd (mt b t) w = ∑ j, (mt b t j * u j w) • (eb j : Eu N) := by
      unfold nd
      rw [smul_smul, mul_inv_cancel₀ (wF_pos (mt_pos b t) (sph_ne w)).ne', one_smul]
    rw [h2]
    refine (congrArg (fun v => v - ∑ j, (mt b t j * u j w) • (eb j : Eu N)) h1).trans ?_
    show ∑ j, u j (w : Eu N) • (eb j : Eu N) - ∑ j, (mt b t j * u j w) • (eb j : Eu N) = _
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    module
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin N, ‖((1 - mt b t j) * u j w) • (eb j : Eu N)‖ ≤ ∑ _j : Fin N, c * |t| := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul, norm_eb, mul_one, Real.norm_eq_abs, abs_mul, abs_sub_comm]
        calc |mt b t j - 1| * |u j w| ≤ c * |t| * 1 := mul_le_mul (h4 j) (abs_u j w) (abs_nonneg _) hc
          _ = c * |t| := mul_one _
    _ = N * (c * |t|) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem norm_cliff (hγ : IsCliff γ) (v : Eu N) (s : S) : ‖γ v s‖ = ‖v‖ * ‖s‖ := by
  have := cliff_norm hγ v s
  rw [← mul_pow] at this
  exact (sq_eq_sq (norm_nonneg _) (by positivity)).mp this

theorem norm_nuE (hγ : IsCliff γ) {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) (f : SV N S) : ‖nuE γ m hm f‖ = ‖f‖ := by
  have : ‖nuE γ m hm f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_nuE hγ, nuE_nuE hγ]
  exact (sq_eq_sq (norm_nonneg _) (norm_nonneg _)).mp this

/-- 定理（中）：‖νs − wν_tu‖ = O(t)|s| -/
theorem near2 (hγ : IsCliff γ) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    ‖cu γ (co s) - mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (nuE γ (mt b t) (mt_pos b t) (Tt γ b t s))‖ ≤ C * |t| * ‖s‖ := by
  obtain ⟨c, τ, hc, hτ, -, h⟩ := coef_est (N := N) hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨N * c * √(vol0 N) + 2 * w0, τ, by positivity, hτ, fun t ht s => ?_⟩
  obtain ⟨-, h2, -, h4, h5⟩ := h t ht
  have t0 := abs_nonneg t
  have hm := mt_pos b t
  have hw := wF_sm hm
  have b1 : ‖cu γ (co s) - mulF (wF (mt b t)) hw (nuE γ (mt b t) hm (co s))‖ ≤ N * (c * |t|) * ‖s‖ * √(vol0 N) := by
    refine norm_le_pt (by positivity) fun w => ?_
    have e : (cu γ (co s) - mulF (wF (mt b t)) hw (nuE γ (mt b t) hm (co s)) : SV N S).at' w = γ ((w : Eu N) - wF (mt b t) w • nd (mt b t) w) s := by
      rw [sub_at, cu_at, mulF_at, nuE_at, co_at, map_sub, _root_.map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [e, norm_cliff hγ]
    exact mul_le_mul_of_nonneg_right (nd_near h4 (by positivity) w) (norm_nonneg _)
  have e : cu γ (co s) - mulF (wF (mt b t)) hw (nuE γ (mt b t) hm (Tt γ b t s))
      = (cu γ (co s) - mulF (wF (mt b t)) hw (nuE γ (mt b t) hm (co s))) - t • mulF (wF (mt b t)) hw (nuE γ (mt b t) hm (Ws γ b s)) := by
    rw [Tt_apply, map_add, map_add, map_smul, map_smul]
    module
  have b2 := norm_mulF hw zero_le_two (wF_le h2 h5) (nuE γ (mt b t) hm (Ws γ b s))
  rw [norm_nuE hγ] at b2
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have a2 := mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left (hW s) zero_le_two)) t0
  linarith

end CFT.EllipsoidSphere
