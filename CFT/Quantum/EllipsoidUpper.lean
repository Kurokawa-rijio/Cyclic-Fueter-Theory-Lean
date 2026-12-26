/-
  楕円体の Dirac 作用素の最低固有値（絶対値）の定義と、上からの評価（VII.4 の道具）。

  定義（`mu`）：μ(t) = inf_φ √(B(Kφ, Kφ)/B(φ, φ))（φ は 0 でない滑らかなスピノル）。自己共役な作用素では、スペクトルの絶対値の下限に等しい
  （下限が固有値として達することは Lean の外。標準の楕円型の理論）。
  上からの評価（`upper`）：近似の固有スピノル u で B(Ku, Ku) ≤ (λ(t)² + C|t|³)B(u, u)。
-/
import CFT.Quantum.EllipsoidLower

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- Rayleigh 商 B(Kφ, Kφ)/B(φ, φ) の値の集合（定義） -/
def RQ (γ : Eu N →L[ℝ] S →L[ℝ] S) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) : Set ℝ :=
  {r | ∃ φ : SV N S, φ ≠ 0 ∧ r = Bt m hm (Kt γ m hm φ) (Kt γ m hm φ) / Bt m hm φ φ}

/-- 絶対値が最小の固有値 μ = √inf B(Kφ, Kφ)/B(φ, φ)（定義） -/
noncomputable def mu (γ : Eu N →L[ℝ] S →L[ℝ] S) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) : ℝ := √(sInf (RQ γ m hm))

theorem Bt_pos {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) {φ : SV N S} (h : φ ≠ 0) : 0 < Bt m hm φ φ := by
  refine (Bt_nonneg hm φ).lt_of_ne fun h0 => h ?_
  have h1 : ∫ w, wF m (w : Eu N) * ⟪ex φ.at' (w : Eu N), ex φ.at' (w : Eu N)⟫ ∂sg N = 0 := by
    refine Eq.trans ?_ h0.symm
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show _ = ⟪(mulF (wF m) (wF_sm hm) φ).at' w, φ.at' w⟫
    simp only [mulF_at, real_inner_smul_left, ex_apply]
  refine ext' fun w => ?_
  have := zero_of_int ((wF_sm hm).mul (ip_sm φ φ)) (fun x => mul_nonneg (Real.sqrt_nonneg _) real_inner_self_nonneg) h1 w
  simp only [ex_apply] at this
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (wF_pos hm (sph_ne w)).ne')

/-- 補題（中）：上からの評価。近似の固有スピノルを代入する -/
theorem upper [Nontrivial S] (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∃ φ : SV N S, φ ≠ 0 ∧
    Bt (mt b t) (mt_pos b t) (Kt γ (mt b t) (mt_pos b t) φ) (Kt γ (mt b t) (mt_pos b t) φ) ≤ (lam b t ^ 2 + C * |t| ^ 3) * Bt (mt b t) (mt_pos b t) φ φ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, τ1, hc, l1, hl⟩ := Bt_low (N := N) hγ hb
  obtain ⟨C1, τ2, k1, l2, hr⟩ := res_U hγ hN hb
  obtain ⟨C2, τ3, k2, l3, hJ⟩ := J_U hγ hN hb
  obtain ⟨τ5, l5, hla⟩ := lam_near hN b
  obtain ⟨c0, τ6, k6, l6, l6', hw⟩ := coef_est (N := N) hb
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  refine ⟨(2 * C1 / √c) ^ 2 + 2 * N * C2 / c, min (min τ1 τ2) (min τ3 (min τ5 τ6)), by positivity,
    lt_min (lt_min l1 l2) (lt_min l3 (lt_min l5 l6)), fun t ht => ?_⟩
  have b1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b3 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b5 := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b6 := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have t0 := abs_nonneg t
  obtain ⟨h0, hL⟩ := hla t b5
  obtain ⟨-, r2, -, -, r5⟩ := hw t b6
  have hw2 : ∀ w : sphere (0 : Eu N) 1, 1 / 2 ≤ wF (mt b t) w := fun w => by
    have := (abs_le.mp (r2 w)).1
    linarith
  have hm := mt_pos b t
  have hsn : 0 < ‖s‖ ^ 2 := by have := norm_pos_iff.mpr hs; positivity
  have e0 : TU γ b t (s, 0) = Tt γ b t s := by rw [TU_apply, map_zero, map_zero, add_zero]
  have hB := hl t b1 s
  have hBp : 0 < Bt (mt b t) hm (Tt γ b t s) (Tt γ b t s) := lt_of_lt_of_le (by positivity) hB
  refine ⟨Tt γ b t s, fun h => ?_, ?_⟩
  · rw [h, map_zero] at hBp
    exact lt_irrefl _ hBp
  have R := res_B hγ hc k1 (hr t b2) (hl t b1) hw2 s 0
  have J := hJ t b3 s 0
  rw [neg_zero, e0] at R J
  rw [norm_zero, zero_pow two_ne_zero, add_zero, real_inner_comm, ← Bt_K hm] at J
  have hx : Bt (mt b t) hm (Kt γ (mt b t) hm (Tt γ b t s) - lam b t • Tt γ b t s) (Kt γ (mt b t) hm (Tt γ b t s) - lam b t • Tt γ b t s)
      = Bt (mt b t) hm (Kt γ (mt b t) hm (Tt γ b t s)) (Kt γ (mt b t) hm (Tt γ b t s))
        - 2 * lam b t * Bt (mt b t) hm (Kt γ (mt b t) hm (Tt γ b t s)) (Tt γ b t s) + lam b t ^ 2 * Bt (mt b t) hm (Tt γ b t s) (Tt γ b t s) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Bt_comm hm (Tt γ b t s) (Kt γ (mt b t) hm (Tt γ b t s))]
    ring
  rw [hx] at R
  generalize Bt (mt b t) hm (Tt γ b t s) (Tt γ b t s) = X at *
  generalize Bt (mt b t) hm (Kt γ (mt b t) hm (Tt γ b t s)) (Kt γ (mt b t) hm (Tt γ b t s)) = Y at *
  generalize Bt (mt b t) hm (Kt γ (mt b t) hm (Tt γ b t s)) (Tt γ b t s) = Z at *
  have h1 : ‖s‖ ^ 2 ≤ X / c := by rw [le_div_iff₀ hc]; linarith
  have h2 : Z - lam b t * X ≤ C2 * |t| ^ 3 * (X / c) :=
    (abs_le.mp J).2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h4 : lam b t * (Z - lam b t * X) ≤ N * (C2 * |t| ^ 3 * (X / c)) :=
    (mul_le_mul_of_nonneg_left h2 h0).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have t4 : (2 * C1 / √c * |t| ^ 2) ^ 2 * X ≤ (2 * C1 / √c) ^ 2 * |t| ^ 3 * X := by
    refine mul_le_mul_of_nonneg_right ?_ hBp.le
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc (|t| ^ 2) ^ 2 = |t| ^ 4 := by ring
      _ ≤ |t| ^ 3 := pow_le_pow_of_le_one t0 (b6.trans l6') (by norm_num)
  have h6 : (lam b t ^ 2 + ((2 * C1 / √c) ^ 2 + 2 * N * C2 / c) * |t| ^ 3) * X
      = lam b t ^ 2 * X + (2 * C1 / √c) ^ 2 * |t| ^ 3 * X + 2 * (N * (C2 * |t| ^ 3 * (X / c))) := by ring
  rw [h6]
  linarith

end CFT.EllipsoidSphere
