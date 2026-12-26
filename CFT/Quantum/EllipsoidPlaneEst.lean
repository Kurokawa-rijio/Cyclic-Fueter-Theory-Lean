/-
  近似の固有空間の上の、残りとエネルギーの評価（VII.4 の道具）。

  z = u + ν_tu'、Jz = u − ν_tu'。
    ‖KE z − λwJz‖ ≤ Ct²(|s| + |s'|)（`res_U`）、|⟨Jz, KE z⟩ − λB(z, z)| ≤ C|t|³(|s|² + |s'|²)（`J_U`）
-/
import CFT.Quantum.EllipsoidPlane

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 残り r(s) = KE u − λwu（定義） -/
noncomputable def rr (γ : Eu N →L[ℝ] S →L[ℝ] S) (b : Fin N → ℝ) (t : ℝ) (s : S) : SV N S :=
  KE γ (mt b t) (mt_pos b t) (Tt γ b t s) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)

theorem rr_U (hγ : IsCliff γ) (t : ℝ) (s s' : S) :
    KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (TU γ b t (s, -s'))
      = rr γ b t s - nuE γ (mt b t) (mt_pos b t) (rr γ b t s') := by
  rw [TU_apply, TU_neg, map_add, KE_nuE hγ, map_sub, ← nuE_mulF]
  unfold rr
  rw [map_sub, map_smul]
  module

/-- 定理（中）：‖KE z − λwJz‖ ≤ Ct²(|s| + |s'|) -/
theorem res_U (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s s' : S,
    ‖KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s')) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (TU γ b t (s, -s'))‖
      ≤ C * |t| ^ 2 * (‖s‖ + ‖s'‖) := by
  obtain ⟨C, τ, hC, hτ, h⟩ := res_est hγ hN hb
  refine ⟨C, τ, hC, hτ, fun t ht s s' => ?_⟩
  rw [rr_U hγ]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_nuE hγ, mul_add]
  exact add_le_add (h t ht s) (h t ht s')

/-- 補題（中）：⟨Jz, KE z⟩ = ⟨u, KE u⟩ + ⟨u', KE u'⟩（交差の項は打ち消し合う） -/
theorem J_split (hγ : IsCliff γ) (t : ℝ) (s s' : S) :
    ⟪TU γ b t (s, -s'), KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))⟫
      = ⟪Tt γ b t s, KE γ (mt b t) (mt_pos b t) (Tt γ b t s)⟫ + ⟪Tt γ b t s', KE γ (mt b t) (mt_pos b t) (Tt γ b t s')⟫ := by
  have hm := mt_pos b t
  rw [TU_neg, TU_apply]
  generalize Tt γ b t s = u
  generalize Tt γ b t s' = u'
  have c1 : ⟪u, nuE γ (mt b t) hm (KE γ (mt b t) hm u')⟫ = -⟪nuE γ (mt b t) hm u', KE γ (mt b t) hm u⟫ := by
    have e : nuE γ (mt b t) hm (KE γ (mt b t) hm u') = -KE γ (mt b t) hm (nuE γ (mt b t) hm u') := by rw [KE_nuE hγ, neg_neg]
    rw [e, inner_neg_right, ← KE_symm hγ hm, real_inner_comm]
  have c2 : ⟪nuE γ (mt b t) hm u', nuE γ (mt b t) hm (KE γ (mt b t) hm u')⟫ = ⟪u', KE γ (mt b t) hm u'⟫ := by
    rw [inner_nuE hγ, nuE_nuE hγ]
  rw [map_add, KE_nuE hγ, inner_add_right, inner_sub_left, inner_sub_left, inner_neg_right, inner_neg_right, c1, c2]
  ring

/-- 定理（中）：|⟨Jz, KE z⟩ − λB(z, z)| ≤ C|t|³(|s|² + |s'|²) -/
theorem J_U (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s s' : S,
    |⟪TU γ b t (s, -s'), KE γ (mt b t) (mt_pos b t) (TU γ b t (s, s'))⟫ - lam b t * Bt (mt b t) (mt_pos b t) (TU γ b t (s, s')) (TU γ b t (s, s'))|
      ≤ C * |t| ^ 3 * (‖s‖ ^ 2 + ‖s'‖ ^ 2) := by
  obtain ⟨C, τ, hC, hτ, h⟩ := J_est hγ hN hb
  refine ⟨C, τ, hC, hτ, fun t ht s s' => ?_⟩
  rw [J_split hγ, Bt_TU hγ]
  have a := h t ht s
  have a' := h t ht s'
  have e : ∀ x y p q l : ℝ, x + y - l * (p + q) = (x - l * p) + (y - l * q) := fun x y p q l => by ring
  rw [e, mul_add]
  exact (abs_add _ _).trans (add_le_add a a')

end CFT.EllipsoidSphere
