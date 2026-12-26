/-
  近似の固有空間の上の評価（VII.4 の道具）。

  U = {u + ν_tu'}（u = Tt s、u' = Tt s'）、J(u + ν_tu') = u − ν_tu'。
    B(Jz, Jz) = B(z, z)（`Bt_J`）、B(z, z) ≥ c(|s|² + |s'|²)（`Bt_low`）
-/
import CFT.Quantum.EllipsoidForm
import CFT.Quantum.EllipsoidEnergy
import CFT.Quantum.EllipsoidResidual

namespace CFT.EllipsoidSphere -- 再

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 近似の固有空間への写像 (s, s') ↦ u + ν_tu'（定義） -/
noncomputable def TU (γ : Eu N →L[ℝ] S →L[ℝ] S) (b : Fin N → ℝ) (t : ℝ) : S × S →ₗ[ℝ] SV N S :=
  Tt γ b t ∘ₗ LinearMap.fst ℝ S S + nuE γ (mt b t) (mt_pos b t) ∘ₗ Tt γ b t ∘ₗ LinearMap.snd ℝ S S

theorem TU_apply (t : ℝ) (s s' : S) : TU γ b t (s, s') = Tt γ b t s + nuE γ (mt b t) (mt_pos b t) (Tt γ b t s') := rfl

theorem TU_neg (t : ℝ) (s s' : S) : TU γ b t (s, -s') = Tt γ b t s - nuE γ (mt b t) (mt_pos b t) (Tt γ b t s') := by
  rw [TU_apply, map_neg, map_neg, sub_eq_add_neg]

theorem Bt_cross (t : ℝ) (s s' : S) : Bt (mt b t) (mt_pos b t) (Tt γ b t s) (nuE γ (mt b t) (mt_pos b t) (Tt γ b t s')) = 0 := cross_zero _ s s'

theorem Bt_nu (hγ : IsCliff γ) (t : ℝ) (f g : SV N S) :
    Bt (mt b t) (mt_pos b t) (nuE γ (mt b t) (mt_pos b t) f) (nuE γ (mt b t) (mt_pos b t) g) = Bt (mt b t) (mt_pos b t) f g := by
  rw [Bt_apply, Bt_apply, ← nuE_mulF, inner_nuE hγ, nuE_nuE hγ]

/-- 補題（中）：B(z, z) = B(u, u) + B(u', u') -/
theorem Bt_TU (hγ : IsCliff γ) (t : ℝ) (s s' : S) : Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s'))
    = Bt (mt b t) (mt_pos b t) (Tt γ b t s) (Tt γ b t s) + Bt (mt b t) (mt_pos b t) (Tt γ b t s') (Tt γ b t s') := by
  rw [TU_apply]
  simp only [map_add, LinearMap.add_apply]
  rw [Bt_cross, Bt_comm _ (nuE γ (mt b t) (mt_pos b t) (Tt γ b t s')) (Tt γ b t s),
    Bt_cross, Bt_nu hγ]
  ring

theorem Bt_J (hγ : IsCliff γ) (t : ℝ) (s s' : S) : Bt (mt b t) (mt_pos b t) (TU γ b t (s, -s')) (TU γ b t (s, -s'))
    = Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s')) := by
  rw [Bt_TU hγ, Bt_TU hγ, map_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- 補題（中）：B(u, u) ≥ c|s|² -/
theorem Bt_low (hγ : IsCliff γ) (hb : ∑ j, b j = 0) : ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    c * ‖s‖ ^ 2 ≤ Bt (mt b t) (mt_pos b t) (Tt γ b t s) (Tt γ b t s) := by
  obtain ⟨C, τ, hC, hτ, h⟩ := near1 hγ hb
  have hV := vol0_pos (N := N)
  -- ⟨s, s⟩ = ⟨s, s − wu⟩ + B(u, s) と Cauchy–Schwarz の代わりに、‖s‖ ≤ ‖wu‖ + ‖s − wu‖ を使う
  obtain ⟨c0, σ, hc0, hσ, -, hw⟩ := coef_est (N := N) hb
  have hsV : 0 < √(vol0 N) := Real.sqrt_pos.mpr hV
  refine ⟨vol0 N / 8, min (min τ σ) (√(vol0 N) / (2 * (C + 1))), by positivity, lt_min (lt_min hτ hσ) (by positivity), fun t ht s => ?_⟩
  have a1 := h t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) s
  obtain ⟨-, h2, -, -, h5⟩ := hw t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a3 : |t| ≤ √(vol0 N) / (2 * (C + 1)) := ht.trans (min_le_right _ _)
  set X := mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)
  have nco : ‖(co s : SV N S)‖ = √(vol0 N) * ‖s‖ := by
    have : ‖(co s : SV N S)‖ ^ 2 = (√(vol0 N) * ‖s‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_co, real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt hV.le]
    exact (sq_eq_sq (norm_nonneg _) (by positivity)).mp this
  have a4 : C * |t| * ‖s‖ ≤ √(vol0 N) / 2 * ‖s‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc C * |t| ≤ (C + 1) * (√(vol0 N) / (2 * (C + 1))) := mul_le_mul (by linarith) a3 (abs_nonneg _) (by positivity)
      _ = √(vol0 N) / 2 := by field_simp; ring
  have a5 : √(vol0 N) / 2 * ‖s‖ ≤ ‖X‖ := by
    have := norm_le_norm_add_norm_sub' (co s : SV N S) X
    rw [nco] at this
    linarith
  have a6 : ‖X‖ ^ 2 ≤ 2 * Bt (mt b t) (mt_pos b t) (Tt γ b t s) (Tt γ b t s) := by
    rw [norm_pt, Bt_apply]
    have e : ⟪X, Tt γ b t s⟫ = ∫ w, ⟪X.at' w, (Tt γ b t s).at' w⟫ ∂sg N := rfl
    rw [e, ← MeasureTheory.integral_mul_left]
    have i1 : MeasureTheory.Integrable (fun w => ‖X.at' w‖ ^ 2) (sg N) := by
      simpa only [real_inner_self_eq_norm_sq] using ip_int X X
    refine MeasureTheory.integral_mono i1 ((ip_int _ _).const_mul 2) fun w => ?_
    show ‖(mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)).at' w‖ ^ 2 ≤ 2 * ⟪(mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)).at' w, (Tt γ b t s).at' w⟫
    rw [mulF_at, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have p := wF_pos (mt_pos b t) (sph_ne w)
    have q := (le_abs_self _).trans (wF_le h2 h5 w)
    have r : wF (mt b t) (w : Eu N) ^ 2 ≤ 2 * wF (mt b t) w := by nlinarith
    calc _ ≤ 2 * wF (mt b t) (w : Eu N) * ‖(Tt γ b t s).at' w‖ ^ 2 := mul_le_mul_of_nonneg_right r (sq_nonneg _)
      _ = _ := by ring
  have a7 : (√(vol0 N) / 2 * ‖s‖) ^ 2 ≤ ‖X‖ ^ 2 := pow_le_pow_left (by positivity) a5 2
  have a8 : (√(vol0 N) / 2 * ‖s‖) ^ 2 = vol0 N / 4 * ‖s‖ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hV.le]
    ring
  rw [a8] at a7
  linarith

end CFT.EllipsoidSphere

