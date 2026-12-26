/-
  近似の固有スピノルの残り（VII.4 の道具）：‖KE u − λwu‖ = O(t²)|s|（`res_est`）。
-/
import CFT.Quantum.EllipsoidValues

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- ½h − λw − t((N + 1)/2)q（定義） -/
noncomputable def R1 (b : Fin N → ℝ) (t : ℝ) (x : Eu N) : ℝ :=
  1 / 2 * hF (mt b t) x + -1 * (lam b t * wF (mt b t) x) + t * (-(((N : ℝ) + 1) / 2) * qF b x)

/-- (N − 1)/2 − λw（定義） -/
noncomputable def R2 (b : Fin N → ℝ) (t : ℝ) (x : Eu N) : ℝ := ((N : ℝ) - 1) / 2 + -1 * (lam b t * wF (mt b t) x)

theorem R1_sm (b : Fin N → ℝ) (t : ℝ) : Sm (R1 b t) :=
  (((Sm.const _).mul (hF_sm (mt_pos b t))).add ((Sm.const _).mul ((Sm.const _).mul (wF_sm (mt_pos b t))))).add
    ((Sm.const t).mul ((Sm.const _).mul (qF_sm b)))

theorem R2_sm (b : Fin N → ℝ) (t : ℝ) : Sm (R2 b t) :=
  (Sm.const _).add ((Sm.const _).mul ((Sm.const _).mul (wF_sm (mt_pos b t))))

theorem R1_est (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ w : sphere (0 : Eu N) 1, |R1 b t w| ≤ C * |t| ^ 2 := by
  have x1 := (((ex_h hb).smul (1 / 2)).add (((ex_lam b).mul (ex_w b)).smul (-1))).add
    (Ex.id.mul (Ex.const (sm_bdd ((Sm.const (-(((N : ℝ) + 1) / 2))).mul (qF_sm b)))))
  obtain ⟨c, τ, k, l, -, h⟩ := Ex.quad x1 (fun w => by ring) (fun w => by ring)
  exact ⟨c, τ, k, l, h⟩

theorem R2_est (b : Fin N → ℝ) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ w : sphere (0 : Eu N) 1, |R2 b t w| ≤ C * |t| := by
  have x2 := (Ex.num (X := sphere (0 : Eu N) 1) (((N : ℝ) - 1) / 2)).add (((ex_lam b).mul (ex_w b)).smul (-1))
  obtain ⟨c, τ, k, l, -, h⟩ := Ex.lin x2
  refine ⟨c, τ, k, l, fun t ht w => ?_⟩
  have := h t ht w
  have e : ((N : ℝ) - 1) / 2 + -1 * (((N : ℝ) - 1) / 2 * 1) = 0 := by ring
  rw [e, sub_zero] at this
  exact this

/-- 補題（中）：残りの分解 -/
theorem res_eq (hγ : IsCliff γ) (hN : N ≠ 0) (hb : ∑ j, b j = 0) (t : ℝ) (s : S) :
    KE γ (mt b t) (mt_pos b t) (Tt γ b t s) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)
      = mulF (R1 b t) (R1_sm b t) (co s) + t • (KE γ (mt b t) (mt_pos b t) (Ws γ b s) - Kr γ (Ws γ b s))
        + t • mulF (R2 b t) (R2_sm b t) (Ws γ b s) := by
  have e1 : KE γ (mt b t) (mt_pos b t) (Tt γ b t s) = KE γ (mt b t) (mt_pos b t) (co s)
      + t • (KE γ (mt b t) (mt_pos b t) (Ws γ b s) - Kr γ (Ws γ b s)) + t • Kr γ (Ws γ b s) := by
    rw [Tt_apply, map_add, map_smul]
    module
  have e2 : (KE γ (mt b t) (mt_pos b t) (co s) + t • Kr γ (Ws γ b s)) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)
      = mulF (R1 b t) (R1_sm b t) (co s) + t • mulF (R2 b t) (R2_sm b t) (Ws γ b s) := by
    rw [KE_co, Kr_Ws hγ hN hb, Tt_apply]
    refine ext' fun w => ?_
    simp only [sub_at, add_at, smul_at, mulF_at, co_at, R1, R2]
    module
  rw [e1, add_right_comm _ _ (t • mulF (R2 b t) (R2_sm b t) (Ws γ b s)), ← e2]
  abel

/-- 定理（中・主）：残り ‖KE u − λwu‖ = O(t²)|s| -/
theorem res_est (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    ‖KE γ (mt b t) (mt_pos b t) (Tt γ b t s) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)‖ ≤ C * |t| ^ 2 * ‖s‖ := by
  obtain ⟨c1, τ1, k1, l1, h1⟩ := R1_est hb
  obtain ⟨c2, τ2, k2, l2, h2⟩ := R2_est b
  obtain ⟨D, σ, hD, hσ, hDt⟩ := KE_Ws hγ hN hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨c1 * √(vol0 N) + D + c2 * w0, min (min τ1 τ2) σ, by positivity, lt_min (lt_min l1 l2) hσ, fun t ht s => ?_⟩
  have h1' := h1 t (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h2' := h2 t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h3 := hDt t (ht.trans (min_le_right _ _)) s
  have t0 := abs_nonneg t
  have b1 : ‖mulF (R1 b t) (R1_sm b t) (co s : SV N S)‖ ≤ c1 * |t| ^ 2 * (√(vol0 N) * ‖s‖) :=
    (norm_mulF _ (by positivity) h1' _).trans (mul_le_mul_of_nonneg_left (norm_co s) (by positivity))
  have b2 : ‖t • (KE γ (mt b t) (mt_pos b t) (Ws γ b s) - Kr γ (Ws γ b s))‖ ≤ |t| * (D * |t| * ‖s‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h3 t0
  have b3 : ‖t • mulF (R2 b t) (R2_sm b t) (Ws γ b s)‖ ≤ |t| * (c2 * |t| * (w0 * ‖s‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_mulF _ (by positivity) h2' _).trans (mul_le_mul_of_nonneg_left (hW s) (by positivity))) t0
  rw [res_eq hγ (by omega) hb]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans (le_of_eq ?_))
  ring

end CFT.EllipsoidSphere
