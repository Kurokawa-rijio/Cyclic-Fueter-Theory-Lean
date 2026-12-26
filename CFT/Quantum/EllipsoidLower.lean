/-
  定理（VII.4 の主な部品、`lower`）：楕円体の Dirac 作用素の、最低固有値の下からの評価。

  t が小さいとき、すべての滑らかなスピノル φ について B(Kφ, Kφ) ≥ (λ(t)² − C|t|³)B(φ, φ)、λ(t) = (N − 1)/2 + λ₂t²。
  出し方：φ = z + χ（z は近似の固有空間、χ はその直交補空間）と分け、`QuasiMode.lower_bound` を使う。
-/
import CFT.Quantum.EllipsoidPlaneForm

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 補題（中）：直交補空間の上の隙間。t が小さいとき (N/2)²B(χ, χ) ≤ B(Kχ, Kχ) -/
theorem gap_perp [FiniteDimensional ℝ S] (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ τ : ℝ, 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ χ : SV N S,
    (∀ z, Bt (mt b t) (mt_pos b t) χ (TU γ b t z) = 0) →
    ((N : ℝ) / 2) ^ 2 * Bt (mt b t) (mt_pos b t) χ χ ≤ Bt (mt b t) (mt_pos b t) (Kt γ (mt b t) (mt_pos b t) χ) (Kt γ (mt b t) (mt_pos b t) χ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨δ, hδ, hgap⟩ := gap_near (N := N) hγ hN (g := (N : ℝ) / 2 + 1 / 4) (by linarith)
  obtain ⟨C1, τ1, k1, l1, h1⟩ := almost_orth (N := N) hγ hb
  obtain ⟨C2, τ2, k2, l2, -, h2⟩ := coef_est (N := N) hb
  refine ⟨min (min τ1 τ2) (min (δ / (C1 + C2 + 1)) (1 / (2 * N * (C2 + 1)))), by positivity, fun t ht χ ho => ?_⟩
  have t0 := abs_nonneg t
  have a3 : |t| ≤ δ / (C1 + C2 + 1) := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : |t| ≤ 1 / (2 * N * (C2 + 1)) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at a3 a4
  have q1 : C1 * |t| ≤ δ := by nlinarith
  have q2 : C2 * |t| ≤ δ := by nlinarith
  obtain ⟨r1, r2, r3, -, -⟩ := h2 t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hm := mt_pos b t
  have o1 : ∀ s, ⟪χ, mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s)⟫ = 0 := fun s => by
    have := ho (s, 0)
    rw [TU_apply, map_zero, map_zero, add_zero, Bt_apply, inner_mulF] at this
    exact this
  have o2 : ∀ s, ⟪χ, mulF (wF (mt b t)) (wF_sm hm) (nuE γ (mt b t) hm (Tt γ b t s))⟫ = 0 := fun s => by
    have := ho (0, s)
    rw [TU_apply, map_zero, zero_add, Bt_apply, inner_mulF] at this
    exact this
  have ao := h1 t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) χ o1 o2
  have g := hgap (hF (mt b t)) (hF_sm hm) (fun k j => mt b t k * mt b t j / 2) χ (fun w => (r1 w).trans q2) (fun k j => (r3 k j).trans q2)
    fun e he => (ao e he).trans (by gcongr)
  refine gap_form hm (ε := C2 * |t|) (by positivity) (by positivity) (fun w => ?_) ?_ g
  · have := (abs_le.mp (r2 w)).2
    linarith
  · have : (N : ℝ) * (C2 * |t|) ≤ 1 / 2 := by nlinarith
    nlinarith

/-- 補題（軽）：t が小さいとき、λ(t) は (N − 1)/2 に近い -/
theorem lam_near (hN : 2 ≤ N) (b : Fin N → ℝ) : ∃ τ : ℝ, 0 < τ ∧ ∀ t, |t| ≤ τ → 0 ≤ lam b t ∧ lam b t ≤ ((N : ℝ) - 1) / 2 + 1 / 16 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set L := lam2 N (∑ j, b j ^ 2)
  refine ⟨min 1 (1 / (16 * (|L| + 1))), by positivity, fun t ht => ?_⟩
  have t1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have t2 : |t| ≤ 1 / (16 * (|L| + 1)) := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at t2
  have t0 := abs_nonneg t
  have h : |L * t ^ 2| ≤ 1 / 16 := by
    rw [abs_mul, abs_pow]
    have : |L| * |t| ^ 2 ≤ |L| * |t| := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have e : lam b t = ((N : ℝ) - 1) / 2 + L * t ^ 2 := rfl
  rw [e]
  constructor <;> linarith

/-- 定理（重・主）：最低固有値の下からの評価。t が小さいとき、すべての滑らかなスピノル φ について B(Kφ, Kφ) ≥ (λ(t)² − C|t|³)B(φ, φ) -/
theorem lower [FiniteDimensional ℝ S] (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ φ : SV N S,
    (lam b t ^ 2 - C * |t| ^ 3) * Bt (mt b t) (mt_pos b t) φ φ
      ≤ Bt (mt b t) (mt_pos b t) (Kt γ (mt b t) (mt_pos b t) φ) (Kt γ (mt b t) (mt_pos b t) φ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, τ1, hc, l1, hl⟩ := Bt_low (N := N) hγ hb
  obtain ⟨C1, τ2, k1, l2, hr⟩ := res_U hγ hN hb
  obtain ⟨C2, τ3, k2, l3, hJ⟩ := J_U hγ hN hb
  obtain ⟨τ4, l4, hg⟩ := gap_perp hγ hN hb
  obtain ⟨τ5, l5, hla⟩ := lam_near hN b
  obtain ⟨c0, τ6, k6, l6, l6', hw⟩ := coef_est (N := N) hb
  refine ⟨2 * N * C2 / c + 8 * N * (2 * C1 / √c) ^ 2, min (min (min τ1 τ2) (min τ3 τ4)) (min τ5 τ6), by positivity,
    lt_min (lt_min (lt_min l1 l2) (lt_min l3 l4)) (lt_min l5 l6), fun t ht φ => ?_⟩
  have b1 := ht.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have b2 := ht.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have b3 := ht.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b4 := ht.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have b5 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b6 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have t0 := abs_nonneg t
  have t1 : |t| ≤ 1 := b6.trans l6'
  obtain ⟨h0, hL⟩ := hla t b5
  obtain ⟨-, r2, -, -, r5⟩ := hw t b6
  have hw2 : ∀ w : sphere (0 : Eu N) 1, 1 / 2 ≤ wF (mt b t) w := fun w => by
    have := (abs_le.mp (r2 w)).1
    linarith
  have hm := mt_pos b t
  obtain ⟨⟨s, s'⟩, hz⟩ := decomp hm (TU γ b t) φ
  have key := QuasiMode.lower_bound (B := Bt (S := S) (mt b t) hm) (K := Kt γ (mt b t) hm) (Bt_comm hm) (Bt_nonneg hm)
    (u := TU γ b t (s, s')) (v := TU γ b t (s, -s')) (w := TU γ b t (s, s')) (χ := φ - TU γ b t (s, s'))
    (l := lam b t) (c := 2 * C1 / √c * |t| ^ 2) (d := 2 * N * C2 / c * |t| ^ 3) (g := (N : ℝ) / 2) (θ := 1 / (2 * N))
    (Kt_symm hγ hm _ _) h0 (by positivity) (by positivity) (by positivity)
    ((Bt_comm hm _ _).trans (hz _)) ((Bt_comm hm _ _).trans (hz _))
    (res_B hγ hc k1 (hr t b2) (hl t b1) hw2 s s')
    (by
      have := res_B hγ hc k1 (hr t b2) (hl t b1) hw2 s (-s')
      rw [neg_neg, Bt_J hγ] at this
      exact this)
    (low_B hγ hc k2 h0 (hL.trans (by linarith)) (hJ t b3) (hl t b1) s s')
    (hg t b4 _ hz)
    (by
      have h1 : lam b t ^ 2 ≤ (((N : ℝ) - 1) / 2 + 1 / 16) ^ 2 := pow_le_pow_left h0 hL 2
      have h2 : (1 - 1 / (2 * (N : ℝ))) * ((N : ℝ) / 2) ^ 2 = N ^ 2 / 4 - N / 8 := by field_simp; ring
      rw [h2]
      nlinarith)
    (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
  rw [add_sub_cancel] at key
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Bt_nonneg hm φ)) key
  have h1 : (lam b t / (N / 2) + 1) ^ 2 ≤ 4 := by
    have : lam b t / (N / 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 : 0 ≤ lam b t / (N / 2) := by positivity
    nlinarith
  have h2 : (lam b t / (N / 2) + 1) ^ 2 * (2 * C1 / √c * |t| ^ 2) ^ 2 / (1 / (2 * N)) ≤ 8 * N * (2 * C1 / √c) ^ 2 * |t| ^ 3 := by
    have e : (lam b t / (N / 2) + 1) ^ 2 * (2 * C1 / √c * |t| ^ 2) ^ 2 / (1 / (2 * N)) = (lam b t / (N / 2) + 1) ^ 2 * (2 * N * (2 * C1 / √c) ^ 2 * |t| ^ 4) := by
      rw [div_div_eq_mul_div, div_one]
      ring
    rw [e]
    have t4 : |t| ^ 4 ≤ |t| ^ 3 := pow_le_pow_of_le_one t0 t1 (by norm_num)
    calc _ ≤ 4 * (2 * N * (2 * C1 / √c) ^ 2 * |t| ^ 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 4 * (2 * N * (2 * C1 / √c) ^ 2 * |t| ^ 3) := by gcongr
      _ = _ := by ring
  rw [add_mul]
  linarith

end CFT.EllipsoidSphere
