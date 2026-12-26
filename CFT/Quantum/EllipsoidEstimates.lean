/-
  楕円体の Dirac 作用素の近似の固有スピノル：評価（VII.4 の道具）。

  u = s + tW s、λ(t) = (N − 1)/2 + λ₂t²、λ₂ = `lam2`。t が小さいとき、s について一様に
    ⟨u, KE u⟩ − λ∫w|u|² = O(t³)|s|²（`J_est`）、 ‖KE u − λwu‖ = O(t²)|s|（`res_est`）
    ‖s − wu‖ = O(t)|s|、‖νs − wν_tu‖ = O(t)|s|（`near1`・`near2`）
-/
import CFT.Quantum.EllipsoidNormal

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-! ### 展開の補題 -/

theorem Ex.lin {X : Type*} {F : ℝ → X → ℝ} {F0 F1 F2 : X → ℝ} (h : Ex F F0 F1 F2) :
    ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ → ∀ x, |F t x - F0 x| ≤ C * |t| := by
  obtain ⟨c1, h1⟩ := h.b1
  obtain ⟨c2, h2⟩ := h.b2
  obtain ⟨c, τ, ht, ht', he⟩ := h.err
  refine ⟨|c1| + |c2| + |c|, τ, by positivity, ht, ht', fun t hτ x => ?_⟩
  have t1 : |t| ≤ 1 := hτ.trans ht'
  have t0 := abs_nonneg t
  have k1 : |t * F1 x| ≤ |c1| * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((h1 x).trans (le_abs_self _)) t0
  have k2 : |t ^ 2 * F2 x| ≤ |c2| * |t| := by
    rw [abs_mul, abs_pow, mul_comm]
    refine mul_le_mul ((h2 x).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
    nlinarith
  have k3 : |F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)| ≤ |c| * |t| := by
    refine (he t hτ x).trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ t0 t1) t0
      _ = |t| := mul_one _
  have e : F t x - F0 x = t * F1 x + t ^ 2 * F2 x + (F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) := by ring
  rw [e]
  refine (abs_add _ _).trans ((add_le_add ((abs_add _ _).trans (add_le_add k1 k2)) k3).trans (le_of_eq (by ring)))

theorem Ex.quad {X : Type*} {F : ℝ → X → ℝ} {F0 F1 F2 : X → ℝ} (h : Ex F F0 F1 F2) (z0 : ∀ x, F0 x = 0) (z1 : ∀ x, F1 x = 0) :
    ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ → ∀ x, |F t x| ≤ C * |t| ^ 2 := by
  obtain ⟨c2, h2⟩ := h.b2
  obtain ⟨c, τ, ht, ht', he⟩ := h.err
  refine ⟨|c2| + |c|, τ, by positivity, ht, ht', fun t hτ x => ?_⟩
  have t1 : |t| ≤ 1 := hτ.trans ht'
  have k2 : |t ^ 2 * F2 x| ≤ |c2| * |t| ^ 2 := by
    rw [abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((h2 x).trans (le_abs_self _)) (by positivity)
  have k3 : |F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)| ≤ |c| * |t| ^ 2 := by
    refine (he t hτ x).trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
    calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
      _ ≤ |t| ^ 2 * 1 := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = |t| ^ 2 := mul_one _
  have e : F t x = t ^ 2 * F2 x + (F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) := by rw [z0, z1]; ring
  rw [e]
  exact (abs_add _ _).trans ((add_le_add k2 k3).trans (le_of_eq (by ring)))

theorem Ex.id {X : Type*} : Ex (fun t (_ : X) => t) (fun _ => 0) (fun _ => 1) (fun _ => 0) :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, 0, 1, one_pos, le_rfl, by simp⟩

/-! ### λ(t) と重み -/

/-- λ₂（定義） -/
noncomputable def lam2 (N : ℕ) (T : ℝ) : ℝ :=
  T * (1 - 3 / N + 4 / (N * (N + 2)) + (al N + be N) * (N + 1) / (N * (N + 2)) - ((N : ℝ) - 1) / 2 * (1 / N - 1 / (N * (N + 2))))

/-- λ(t) = (N − 1)/2 + λ₂t²（定義） -/
noncomputable def lam (b : Fin N → ℝ) (t : ℝ) : ℝ := ((N : ℝ) - 1) / 2 + lam2 N (∑ j, b j ^ 2) * t ^ 2

theorem ex_lam (b : Fin N → ℝ) {X : Type*} : Ex (fun t (_ : X) => lam b t) (fun _ => ((N : ℝ) - 1) / 2) (fun _ => 0) (fun _ => lam2 N (∑ j, b j ^ 2)) :=
  ⟨⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩, 0, 1, one_pos, le_rfl, fun t _ x => by
    unfold lam
    rw [mul_zero, add_zero, mul_comm (t ^ 2), sub_self, abs_zero, zero_mul]⟩

/-- ω₁ = (α + β)q（定義） -/
noncomputable def o1 (b : Fin N → ℝ) (x : Eu N) : ℝ := (al N + be N) * qF b x
/-- ω₂ = (α² + 2αβ)q² + β²p（定義） -/
noncomputable def o2 (b : Fin N → ℝ) (x : Eu N) : ℝ := (al N ^ 2 + 2 * al N * be N) * (qF b x * qF b x) + be N ^ 2 * pF b x

theorem o1_sm (b : Fin N → ℝ) : Sm (o1 b) := (Sm.const _).mul (qF_sm b)
theorem o2_sm (b : Fin N → ℝ) : Sm (o2 b) := ((Sm.const _).mul ((qF_sm b).mul (qF_sm b))).add ((Sm.const _).mul (pF_sm b))

/-- 近似の固有スピノル u = s + tW s（定義） -/
noncomputable def Tt (γ : Eu N →L[ℝ] S →L[ℝ] S) (b : Fin N → ℝ) (t : ℝ) : S →ₗ[ℝ] SV N S := co + t • Ws γ b

theorem Tt_apply (t : ℝ) (s : S) : Tt γ b t s = co s + t • Ws γ b s := rfl

theorem Tt_at (hγ : IsCliff γ) (t : ℝ) (s : S) (w : sphere (0 : Eu N) 1) :
    ⟪(Tt γ b t s).at' w, (Tt γ b t s).at' w⟫ = (1 + 2 * t * o1 b w + t ^ 2 * o2 b w) * ‖s‖ ^ 2 := by
  rw [Tt_apply, add_at, smul_at, co_at]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [Ws_norm hγ, real_inner_comm, Ws_inner hγ, real_inner_self_eq_norm_sq]
  unfold o1 o2
  ring

variable [Nontrivial (Eu N)]

theorem norm_pt (f : SV N S) : ‖f‖ ^ 2 = ∫ w, ‖f.at' w‖ ^ 2 ∂sg N := by
  rw [norm_sq]
  unfold ip
  simp only [real_inner_self_eq_norm_sq]

/-- 補題（軽）：各点で ‖f(w)‖ ≤ c なら ‖f‖ ≤ c√Vol -/
theorem norm_le_pt {f : SV N S} {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, ‖f.at' w‖ ≤ c) : ‖f‖ ≤ c * √(vol0 N) := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_sq, mul_pow, Real.sq_sqrt vol0_pos.le]
  have : c ^ 2 * vol0 N = ∫ _w, c ^ 2 ∂sg N := by
    unfold vol0
    rw [← MeasureTheory.integral_mul_left]
    simp only [mul_one]
  rw [this]
  refine MeasureTheory.integral_mono (ip_int f f) (MeasureTheory.integrable_const _) fun w => ?_
  show ⟪f.at' w, f.at' w⟫ ≤ c ^ 2
  rw [real_inner_self_eq_norm_sq]
  exact pow_le_pow_left (norm_nonneg _) (h w) 2

theorem norm_co (s : S) : ‖(co s : SV N S)‖ ≤ √(vol0 N) * ‖s‖ := by
  rw [mul_comm]
  exact norm_le_pt (norm_nonneg s) fun w => le_rfl

/-- 補題（中）：‖W s‖ ≤ C|s| -/
theorem norm_Ws (hγ : IsCliff γ) (b : Fin N → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖Ws γ b s‖ ≤ C * ‖s‖ := by
  obtain ⟨c, hc⟩ := sm_bdd (o2_sm b)
  refine ⟨√|c| * √(vol0 N), by positivity, fun s => ?_⟩
  have h : ∀ w, ‖(Ws γ b s).at' w‖ ≤ √|c| * ‖s‖ := fun w => by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [← real_inner_self_eq_norm_sq, Ws_norm hγ, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans (hc w)).trans (le_abs_self c)) (sq_nonneg _)
  refine (norm_le_pt (by positivity) h).trans (le_of_eq (by ring))

/-- 補題（中）：係数の 1 次の評価 -/
theorem coef_est (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ →
    (∀ w : sphere (0 : Eu N) 1, |hF (mt b t) w - ((N : ℝ) - 1)| ≤ C * |t|) ∧ (∀ w : sphere (0 : Eu N) 1, |wF (mt b t) w - 1| ≤ C * |t|) ∧
    (∀ k j, |mt b t k * mt b t j / 2 - 1 / 2| ≤ C * |t|) ∧ (∀ j, |mt b t j - 1| ≤ C * |t|) ∧ C * |t| ≤ 1 / 2 := by
  obtain ⟨c1, τ1, k1, l1, l1', h1⟩ := Ex.lin (ex_h hb)
  obtain ⟨c2, τ2, k2, l2, -, h2⟩ := Ex.lin (ex_w b)
  have e3 : ∀ p : Fin N × Fin N, ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ → ∀ _x : Unit, |mt b t p.1 * mt b t p.2 - 1 * 1| ≤ C * |t| :=
    fun p => Ex.lin ((ex_mt b p.1).mul (ex_mt b p.2))
  have e4 : ∀ j : Fin N, ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ → ∀ _x : Unit, |mt b t j - 1| ≤ C * |t| := fun j => Ex.lin (ex_mt b j)
  choose c3 τ3 k3 l3 l3' h3 using e3
  choose c4 τ4 k4 l4 l4' h4 using e4
  have hne : Nonempty (Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton (Eu N) inferInstance
  obtain ⟨p0, -, hp0⟩ := exists_min_image univ τ3 univ_nonempty
  obtain ⟨j0, -, hj0⟩ := exists_min_image univ τ4 univ_nonempty
  set C := c1 + c2 + ∑ p, c3 p + ∑ j, c4 j
  have s3 : 0 ≤ ∑ p, c3 p := sum_nonneg fun p _ => k3 p
  have s4 : 0 ≤ ∑ j, c4 j := sum_nonneg fun p _ => k4 p
  have hC : 0 ≤ C := by positivity
  refine ⟨C, min (min τ1 τ2) (min (min (τ3 p0) (τ4 j0)) (1 / (2 * (1 + C)))), hC,
    lt_min (lt_min l1 l2) (lt_min (lt_min (l3 _) (l4 _)) (by positivity)), ((min_le_left _ _).trans (min_le_left _ _)).trans l1', fun t ht => ?_⟩
  have t0 := abs_nonneg t
  have a1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := ht.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have a4 := ht.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a5 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun w => (h1 t a1 w).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) t0),
    fun w => (h2 t a2 w).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) t0), fun k j => ?_, fun j => ?_, ?_⟩
  · have q := h3 (k, j) t (a3.trans (hp0 _ (mem_univ _))) ()
    have q1 : c3 (k, j) ≤ C := by
      have := single_le_sum (fun p _ => k3 p) (mem_univ (k, j))
      simp only [C]; linarith
    have q2 : c3 (k, j) * |t| ≤ C * |t| := mul_le_mul_of_nonneg_right q1 t0
    have e : mt b t k * mt b t j / 2 - 1 / 2 = (mt b t k * mt b t j - 1 * 1) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_nonneg (mt b t k * mt b t j - 1 * 1)
    linarith
  · have q := h4 j t (a4.trans (hj0 _ (mem_univ _))) ()
    have q1 : c4 j ≤ C := by
      have := single_le_sum (fun p _ => k4 p) (mem_univ j)
      simp only [C]; linarith
    exact q.trans (mul_le_mul_of_nonneg_right q1 t0)
  · calc C * |t| ≤ (1 + C) * (1 / (2 * (1 + C))) := mul_le_mul (by linarith) a5 t0 (by positivity)
      _ = 1 / 2 := by field_simp; ring

/-! ### KE の値 -/

theorem KE_co (hm : ∀ j, 0 < mt b t j) (s : S) : KE γ (mt b t) hm (co s) = (1 / 2 : ℝ) • mulF (hF (mt b t)) (hF_sm hm) (co s) := by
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

/-! ### 主な評価 -/

/-- 定理（中・主）：⟨u, KE u⟩ − λ∫w|u|² = O(t³)|s|² -/
theorem J_est (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    |⟪Tt γ b t s, KE γ (mt b t) (mt_pos b t) (Tt γ b t s)⟫ - lam b t * ⟪mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s), Tt γ b t s⟫|
      ≤ C * |t| ^ 3 * ‖s‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  set l0 := ((N : ℝ) - 1) / 2
  set T := ∑ j, b j ^ 2
  -- 被積分関数の展開
  let Φ : ℝ → sphere (0 : Eu N) 1 → ℝ := fun t w => 1 / 2 * (hF (mt b t) w * (1 + 2 * (t * o1 b w)))
    + -1 * (lam b t * (wF (mt b t) w * (1 + 2 * (t * o1 b w) + t * (t * o2 b w)))) + t * (t * (l0 * o2 b w - ((N : ℝ) + 1) / 2 * (qF b w * o1 b w)))
  let c2 : sphere (0 : Eu N) 1 → ℝ := fun w => T + (-3 - l0) * pF b w + (2 + l0 / 2 + (al N + be N) * ((N : ℝ) + 1) / 2) * (qF b w * qF b w) + -lam2 N T
  have eo1 : Ex (fun t (w : sphere (0 : Eu N) 1) => t * o1 b w) (fun _ => 0) (fun w => o1 b w) (fun _ => 0) :=
    (Ex.id.mul (Ex.const (sm_bdd (o1_sm b)))).congr (fun _ => by ring) (fun _ => by ring) fun _ => by ring
  have sq2 : ∀ {f : Eu N → ℝ}, Sm f → Ex (fun t (w : sphere (0 : Eu N) 1) => t * (t * f w)) (fun _ => 0) (fun _ => 0) (fun w => f w) := fun hf =>
    (Ex.id.mul (Ex.id.mul (Ex.const (sm_bdd hf)))).congr (fun _ => by ring) (fun _ => by ring) fun _ => by ring
  have sm3 : Sm (fun x => l0 * o2 b x + -(((N : ℝ) + 1) / 2) * (qF b x * o1 b x)) :=
    ((Sm.const _).mul (o2_sm b)).add ((Sm.const _).mul ((qF_sm b).mul (o1_sm b)))
  have eΦ : Ex Φ (fun _ => 0) (fun w => ((N : ℝ) + 1) / 2 * qF b w) c2 := by
    have a1 := ((ex_h hb).mul ((Ex.num 1).add (eo1.smul 2))).smul (1 / 2)
    have a2 := ((ex_lam b).mul ((ex_w b).mul (((Ex.num 1).add (eo1.smul 2)).add (sq2 (o2_sm b))))).smul (-1)
    refine (((a1.add a2).add (sq2 sm3)).congrF fun t w => by simp only [Φ]; ring).congr (fun w => ?_) (fun w => ?_) fun w => ?_
    · simp only [l0]; ring
    · unfold o1; ring
    · simp only [c2, l0, T]; unfold o1 o2; ring
  have hsmΦ : ∀ t, MeasureTheory.Integrable (Φ t) (sg N) := fun t => by
    have s1 : Sm (fun x : Eu N => 1 + 2 * (t * o1 b x)) := (Sm.const 1).add ((Sm.const 2).mul ((Sm.const t).mul (o1_sm b)))
    have s2 : Sm (fun x : Eu N => t * (t * o2 b x)) := (Sm.const t).mul ((Sm.const t).mul (o2_sm b))
    have := (((Sm.const (1 / 2 : ℝ)).mul ((hF_sm (mt_pos b t)).mul s1)).add ((Sm.const (-1 : ℝ)).mul ((Sm.const (lam b t)).mul
      ((wF_sm (mt_pos b t)).mul (s1.add s2))))).add ((Sm.const t).mul ((Sm.const t).mul sm3))
    refine this.int.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Φ]
    ring
  have i2 : MeasureTheory.Integrable c2 (sg N) :=
    (((Sm.const T).add ((Sm.const (-3 - l0)).mul (pF_sm b))).add ((Sm.const (2 + l0 / 2 + (al N + be N) * ((N : ℝ) + 1) / 2)).mul
      ((qF_sm b).mul (qF_sm b)))).add (Sm.const (-lam2 N T)) |>.int
  have z1 : ∫ w, ((N : ℝ) + 1) / 2 * qF b (w : Eu N) ∂sg N = 0 := by rw [MeasureTheory.integral_mul_left, int_q hb, mul_zero]
  have z2 : ∫ w, c2 w ∂sg N = 0 := by
    have p1 := int_p (N := N) b
    have p2 := int_qq hb
    have cc : ∀ c : ℝ, ∫ _w, c ∂sg N = c * vol0 N := fun c => by
      unfold vol0
      rw [← MeasureTheory.integral_mul_left]
      simp only [mul_one]
    have i1 := (Sm.const (N := N) T).int
    have i3 := ((Sm.const (-3 - l0)).mul (pF_sm b)).int
    have i4 := ((Sm.const (2 + l0 / 2 + (al N + be N) * ((N : ℝ) + 1) / 2)).mul ((qF_sm b).mul (qF_sm b))).int
    have i5 := (Sm.const (N := N) (-lam2 N T)).int
    have e : ∫ w, c2 w ∂sg N = T * vol0 N + (-3 - l0) * ∫ w, pF b w ∂sg N
        + (2 + l0 / 2 + (al N + be N) * ((N : ℝ) + 1) / 2) * ∫ w, qF b w * qF b w ∂sg N + -lam2 N T * vol0 N := by
      rw [← MeasureTheory.integral_mul_left, ← MeasureTheory.integral_mul_left, ← cc T, ← cc (-lam2 N T), ← MeasureTheory.integral_add i1 i3,
        ← MeasureTheory.integral_add (i1.add i3) i4, ← MeasureTheory.integral_add ((i1.add i3).add i4) i5]
      rfl
    have q1 : ∫ w, pF b w ∂sg N = T * vol0 N / N := by rw [eq_div_iff hN0, mul_comm]; exact p1
    have q2 : ∫ w, qF b w * qF b w ∂sg N = 2 * (T * vol0 N / N) / (N + 2) := by rw [eq_div_iff hN2, mul_comm, p2, q1]
    rw [e, q1, q2]
    unfold lam2
    simp only [l0]
    field_simp
    ring
  obtain ⟨C, τ, hτ, hτ1, hC⟩ := (eΦ.integral (sg N) hsmΦ (Sm.const (0 : ℝ)).int ((Sm.const _).mul (qF_sm b)).int i2).err
  obtain ⟨D, σ, hD, hσ, hDt⟩ := KE_Ws hγ hN hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨|C| + w0 * D, min τ σ, by positivity, lt_min hτ hσ, fun t ht s => ?_⟩
  have h1 := hC t (ht.trans (min_le_left _ _)) ()
  rw [z1, z2] at h1
  have h1' : |∫ w, Φ t w ∂sg N| ≤ |C| * |t| ^ 3 := by
    have e : ∫ w, Φ t w ∂sg N - (∫ _w : sphere (0 : Eu N) 1, (0 : ℝ) ∂sg N + t * 0 + t ^ 2 * 0) = ∫ w, Φ t w ∂sg N := by
      rw [MeasureTheory.integral_zero]; ring
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  set hm := mt_pos b t
  set R := KE γ (mt b t) hm (Ws γ b s) - Kr γ (Ws γ b s)
  have key : ⟪Tt γ b t s, KE γ (mt b t) hm (Tt γ b t s)⟫ - lam b t * ⟪mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s), Tt γ b t s⟫
      = (∫ w, Φ t w ∂sg N) * ‖s‖ ^ 2 + t ^ 2 * ⟪Ws γ b s, R⟫ := by
    have k1 : ⟪Tt γ b t s, KE γ (mt b t) hm (Tt γ b t s)⟫ = ⟪co s, KE γ (mt b t) hm (co s)⟫ + 2 * t * ⟪Ws γ b s, KE γ (mt b t) hm (co s)⟫
        + t ^ 2 * ⟪Ws γ b s, Kr γ (Ws γ b s)⟫ + t ^ 2 * ⟪Ws γ b s, R⟫ := by
      have e : KE γ (mt b t) hm (Ws γ b s) = Kr γ (Ws γ b s) + R := by simp only [R]; abel
      have e' : ⟪(co s : SV N S), KE γ (mt b t) hm (Ws γ b s)⟫ = ⟪Ws γ b s, KE γ (mt b t) hm (co s)⟫ := by
        rw [← KE_symm hγ, real_inner_comm]
      rw [Tt_apply, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, e', e, inner_add_right]
      ring
    have pi : ∀ {f g : SV N S} {F : Eu N → ℝ}, (∀ w : sphere (0 : Eu N) 1, ⟪f.at' w, g.at' w⟫ = F w * ‖s‖ ^ 2) → ⟪f, g⟫ = (∫ w, F (w : Eu N) ∂sg N) * ‖s‖ ^ 2 :=
      fun {f g F} h => by
        rw [← MeasureTheory.integral_mul_right]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)
    have j1 : ⟪(co s : SV N S), KE γ (mt b t) hm (co s)⟫ = (∫ w, 1 / 2 * hF (mt b t) (w : Eu N) ∂sg N) * ‖s‖ ^ 2 := pi fun w => by
      rw [KE_co, smul_at, mulF_at, co_at, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have j2 : ⟪Ws γ b s, KE γ (mt b t) hm (co s)⟫ = (∫ w, 1 / 2 * hF (mt b t) (w : Eu N) * o1 b w ∂sg N) * ‖s‖ ^ 2 :=
      pi (F := fun x => 1 / 2 * hF (mt b t) x * o1 b x) fun w => by
        rw [KE_co, smul_at, mulF_at, co_at, real_inner_smul_right, real_inner_smul_right, Ws_inner hγ]
        unfold o1
        ring
    have j3 : ⟪Ws γ b s, Kr γ (Ws γ b s)⟫ = (∫ w, (l0 * o2 b w + -(((N : ℝ) + 1) / 2) * (qF b w * o1 b w)) ∂sg N) * ‖s‖ ^ 2 :=
      pi (F := fun x => l0 * o2 b x + -(((N : ℝ) + 1) / 2) * (qF b x * o1 b x)) fun w => by
        rw [Kr_Ws hγ (by omega) hb, sub_at, smul_at, smul_at, mulF_at, co_at, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, Ws_inner hγ, Ws_norm hγ]
        unfold o1 o2
        ring
    have j4 : ⟪mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s), Tt γ b t s⟫ = (∫ w, wF (mt b t) (w : Eu N) * (1 + 2 * t * o1 b w + t ^ 2 * o2 b w) ∂sg N) * ‖s‖ ^ 2 :=
      pi (F := fun x => wF (mt b t) x * (1 + 2 * t * o1 b x + t ^ 2 * o2 b x)) fun w => by
        rw [mulF_at, real_inner_smul_left, Tt_at hγ]
        ring
    have s1 : Sm (fun x : Eu N => 1 / 2 * hF (mt b t) x) := (Sm.const _).mul (hF_sm hm)
    have s2 : Sm (fun x : Eu N => 1 / 2 * hF (mt b t) x * o1 b x) := s1.mul (o1_sm b)
    have s4 : Sm (fun x : Eu N => wF (mt b t) x * (1 + 2 * t * o1 b x + t ^ 2 * o2 b x)) :=
      (wF_sm hm).mul (((Sm.const 1).add ((Sm.const (2 * t)).mul (o1_sm b))).add ((Sm.const (t ^ 2)).mul (o2_sm b)))
    have j5 : ∫ w, Φ t w ∂sg N = ∫ w, 1 / 2 * hF (mt b t) (w : Eu N) ∂sg N + 2 * t * ∫ w, 1 / 2 * hF (mt b t) (w : Eu N) * o1 b w ∂sg N
        + t ^ 2 * ∫ w, (l0 * o2 b w + -(((N : ℝ) + 1) / 2) * (qF b w * o1 b w)) ∂sg N
        - lam b t * ∫ w, wF (mt b t) (w : Eu N) * (1 + 2 * t * o1 b w + t ^ 2 * o2 b w) ∂sg N := by
      rw [← MeasureTheory.integral_mul_left, ← MeasureTheory.integral_mul_left, ← MeasureTheory.integral_mul_left,
        ← MeasureTheory.integral_add s1.int (s2.int.const_mul _), ← MeasureTheory.integral_add (s1.int.add (s2.int.const_mul _)) (sm3.int.const_mul _),
        ← MeasureTheory.integral_sub ((s1.int.add (s2.int.const_mul _)).add (sm3.int.const_mul _)) (s4.int.const_mul _)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [Φ, Pi.add_apply]
      ring
    rw [k1, j1, j2, j3, j4, j5]
    ring
  have h2 : |t ^ 2 * ⟪Ws γ b s, R⟫| ≤ w0 * D * |t| ^ 3 * ‖s‖ ^ 2 := by
    rw [abs_mul, abs_pow]
    have a1 := hDt t (ht.trans (min_le_right _ _)) s
    calc |t| ^ 2 * |⟪Ws γ b s, R⟫| ≤ |t| ^ 2 * ((w0 * ‖s‖) * (D * |t| * ‖s‖)) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hW s) a1 (norm_nonneg _) (by positivity))) (by positivity)
      _ = w0 * D * |t| ^ 3 * ‖s‖ ^ 2 := by ring
  rw [key]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖s‖)]
  have := mul_le_mul_of_nonneg_right h1' (sq_nonneg ‖s‖)
  calc |∫ w, Φ t w ∂sg N| * ‖s‖ ^ 2 + |t ^ 2 * ⟪Ws γ b s, R⟫| ≤ |C| * |t| ^ 3 * ‖s‖ ^ 2 + w0 * D * |t| ^ 3 * ‖s‖ ^ 2 := add_le_add this h2
    _ = (|C| + w0 * D) * |t| ^ 3 * ‖s‖ ^ 2 := by ring

/-- 定理（中・主）：残り ‖KE u − λwu‖ = O(t²)|s| -/
theorem res_est (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    ‖KE γ (mt b t) (mt_pos b t) (Tt γ b t s) - lam b t • mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)‖ ≤ C * |t| ^ 2 * ‖s‖ := by
  set l0 := ((N : ℝ) - 1) / 2
  let R1 : ℝ → Eu N → ℝ := fun t x => 1 / 2 * hF (mt b t) x + -1 * (lam b t * wF (mt b t) x) + t * (-(((N : ℝ) + 1) / 2) * qF b x)
  let R2 : ℝ → Eu N → ℝ := fun t x => l0 + -1 * (lam b t * wF (mt b t) x)
  have r1 : ∀ t, Sm (R1 t) := fun t => (((Sm.const _).mul (hF_sm (mt_pos b t))).add ((Sm.const _).mul ((Sm.const _).mul (wF_sm (mt_pos b t))))).add
    ((Sm.const t).mul ((Sm.const _).mul (qF_sm b)))
  have r2 : ∀ t, Sm (R2 t) := fun t => (Sm.const _).add ((Sm.const _).mul ((Sm.const _).mul (wF_sm (mt_pos b t))))
  have x1 := (((ex_h hb).smul (1 / 2)).add (((ex_lam b).mul (ex_w b)).smul (-1))).add
    (Ex.id.mul (Ex.const (sm_bdd ((Sm.const (-(((N : ℝ) + 1) / 2))).mul (qF_sm b)))))
  have x2 := (Ex.num (X := sphere (0 : Eu N) 1) l0).add (((ex_lam b).mul (ex_w b)).smul (-1))
  obtain ⟨c1, τ1, k1, l1, l1', h1⟩ := Ex.quad x1 (fun w => by ring) (fun w => by ring)
  obtain ⟨c2, τ2, k2, l2, -, h2⟩ := Ex.lin x2
  obtain ⟨D, σ, hD, hσ, hDt⟩ := KE_Ws hγ hN hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨c1 * √(vol0 N) + D + c2 * w0, min (min τ1 τ2) σ, by positivity, lt_min (lt_min l1 l2) hσ, fun t ht s => ?_⟩
  have h1' : ∀ w : sphere (0 : Eu N) 1, |R1 t w| ≤ c1 * |t| ^ 2 := fun w => h1 t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) w
  have h2' : ∀ w : sphere (0 : Eu N) 1, |R2 t w| ≤ c2 * |t| := fun w => by
    have := h2 t (ht.trans ((min_le_left _ _).trans (min_le_right _ _))) w
    have e : l0 + -1 * (((N : ℝ) - 1) / 2 * 1) = 0 := by simp only [l0]; ring
    rw [e, sub_zero] at this
    exact this
  have h3 := hDt t (ht.trans (min_le_right _ _)) s
  set hm := mt_pos b t
  have e : KE γ (mt b t) hm (Tt γ b t s) - lam b t • mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s)
      = mulF (R1 t) (r1 t) (co s) + t • (KE γ (mt b t) hm (Ws γ b s) - Kr γ (Ws γ b s)) + t • mulF (R2 t) (r2 t) (Ws γ b s) := by
    have e1 : KE γ (mt b t) hm (Tt γ b t s) = KE γ (mt b t) hm (co s) + t • (KE γ (mt b t) hm (Ws γ b s) - Kr γ (Ws γ b s)) + t • Kr γ (Ws γ b s) := by
      rw [Tt_apply, map_add, map_smul]
      module
    rw [e1, KE_co, Kr_Ws hγ (by omega) hb, Tt_apply]
    have e2 : ∀ X Y Z W : SV N S, X + Y + Z - W = (X + Z - W) + Y := fun X Y Z W => by abel
    have e3 : ∀ X Y Z : SV N S, X + Y + Z = (X + Z) + Y := fun X Y Z => by abel
    rw [e2, e3 (mulF (R1 t) (r1 t) (co s))]
    congr 1
    refine ext' fun w => ?_
    simp only [sub_at, add_at, smul_at, mulF_at, co_at, R1, R2, l0]
    module
  have t0 := abs_nonneg t
  have b1 : ‖mulF (R1 t) (r1 t) (co s : SV N S)‖ ≤ c1 * |t| ^ 2 * (√(vol0 N) * ‖s‖) :=
    (norm_mulF _ (by positivity) h1' _).trans (mul_le_mul_of_nonneg_left (norm_co s) (by positivity))
  have b2 : ‖t • (KE γ (mt b t) hm (Ws γ b s) - Kr γ (Ws γ b s))‖ ≤ |t| * (D * |t| * ‖s‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h3 t0
  have b3 : ‖t • mulF (R2 t) (r2 t) (Ws γ b s)‖ ≤ |t| * (c2 * |t| * (w0 * ‖s‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_mulF _ (by positivity) h2' _).trans (mul_le_mul_of_nonneg_left (hW s) (by positivity))) t0
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans (le_of_eq ?_))
  ring

/-- 補題（中）：‖s − wu‖ = O(t)|s| と ‖νs − wν_tu‖ = O(t)|s| -/
theorem near_est (hγ : IsCliff γ) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ s : S,
    ‖co s - mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)‖ ≤ C * |t| * ‖s‖ ∧
    ‖cu γ (co s) - mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (nuE γ (mt b t) (mt_pos b t) (Tt γ b t s))‖ ≤ C * |t| * ‖s‖ := by
  obtain ⟨c, τ, hc, hτ, -, h⟩ := coef_est (N := N) hb
  obtain ⟨w0, hw0, hW⟩ := norm_Ws hγ b
  refine ⟨(1 + N) * c * √(vol0 N) + 2 * w0, τ, by positivity, hτ, fun t ht s => ?_⟩
  obtain ⟨-, h2, -, h4, h5⟩ := h t ht
  set hm := mt_pos b t
  have t0 := abs_nonneg t
  have wb : ∀ w : sphere (0 : Eu N) 1, |wF (mt b t) w| ≤ 2 := fun w => by
    have := abs_le.mp (h2 w)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [this.2]
  constructor
  · have e : co s - mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s)
        = mulF (fun x => 1 + -1 * wF (mt b t) x) ((Sm.const _).add ((Sm.const _).mul (wF_sm hm))) (co s) - t • mulF (wF (mt b t)) (wF_sm hm) (Ws γ b s) := by
      refine ext' fun w => ?_
      simp only [Tt_apply, sub_at, add_at, smul_at, mulF_at, co_at]
      module
    have b1 := norm_mulF ((Sm.const (N := N) (1 : ℝ)).add ((Sm.const (-1 : ℝ)).mul (wF_sm hm))) (c := c * |t|) (by positivity)
      (fun w => by rw [show (1 : ℝ) + -1 * wF (mt b t) w = -(wF (mt b t) w - 1) by ring, abs_neg]; exact h2 w) (co s : SV N S)
    have b2 := norm_mulF (wF_sm hm) zero_le_two wb (Ws γ b s)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have a1 := mul_le_mul_of_nonneg_left (norm_co (N := N) s) (by positivity : 0 ≤ c * |t|)
    have a2 := mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left (hW s) zero_le_two)) t0
    have a3 : 0 ≤ N * c * √(vol0 N) * |t| * ‖s‖ := by positivity
    linarith
  · have pt : ∀ w : sphere (0 : Eu N) 1, ‖(w : Eu N) - wF (mt b t) w • nd (mt b t) w‖ ≤ N * (c * |t|) := fun w => by
      have e : (w : Eu N) - wF (mt b t) w • nd (mt b t) w = ∑ j, ((1 - mt b t j) * u j w) • (eb j : Eu N) := by
        unfold nd
        rw [smul_smul, mul_inv_cancel₀ (wF_pos hm (sph_ne w)).ne', one_smul]
        conv_lhs => rw [eq_sum_eb (w : Eu N)]
        rw [← eq_sum_eb (w : Eu N), ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [u_sp]
        module
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin N, ‖((1 - mt b t j) * u j w) • (eb j : Eu N)‖ ≤ ∑ _j : Fin N, c * |t| := by
            refine sum_le_sum fun j _ => ?_
            have n1 : ‖(eb j : Eu N)‖ = 1 := by unfold eb; rw [EuclideanSpace.norm_single, norm_one]
            rw [norm_smul, n1, mul_one, Real.norm_eq_abs, abs_mul, abs_sub_comm]
            calc |mt b t j - 1| * |u j w| ≤ c * |t| * 1 := mul_le_mul (h4 j) (abs_u j w) (abs_nonneg _) (by positivity)
              _ = c * |t| := mul_one _
        _ = N * (c * |t|) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have b1 : ‖cu γ (co s) - mulF (wF (mt b t)) (wF_sm hm) (nuE γ (mt b t) hm (co s))‖ ≤ N * (c * |t|) * ‖s‖ * √(vol0 N) := by
      refine norm_le_pt (by positivity) fun w => ?_
      have e : (cu γ (co s) - mulF (wF (mt b t)) (wF_sm hm) (nuE γ (mt b t) hm (co s)) : SV N S).at' w = γ ((w : Eu N) - wF (mt b t) w • nd (mt b t) w) s := by
        rw [sub_at, cu_at, mulF_at, nuE_at, co_at, map_sub, _root_.map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
      rw [e]
      have n2 : ‖γ ((w : Eu N) - wF (mt b t) w • nd (mt b t) w) s‖ = ‖(w : Eu N) - wF (mt b t) w • nd (mt b t) w‖ * ‖s‖ := by
        have := cliff_norm hγ ((w : Eu N) - wF (mt b t) w • nd (mt b t) w) s
        rw [← mul_pow] at this
        exact (sq_eq_sq (norm_nonneg _) (by positivity)).mp this
      rw [n2]
      exact mul_le_mul_of_nonneg_right (pt w) (norm_nonneg _)
    have e : cu γ (co s) - mulF (wF (mt b t)) (wF_sm hm) (nuE γ (mt b t) hm (Tt γ b t s))
        = (cu γ (co s) - mulF (wF (mt b t)) (wF_sm hm) (nuE γ (mt b t) hm (co s))) - t • mulF (wF (mt b t)) (wF_sm hm) (nuE γ (mt b t) hm (Ws γ b s)) := by
      rw [Tt_apply, map_add, map_add, map_smul, map_smul]
      module
    have nn : ‖nuE γ (mt b t) hm (Ws γ b s)‖ = ‖Ws γ b s‖ := by
      have : ‖nuE γ (mt b t) hm (Ws γ b s)‖ ^ 2 = ‖Ws γ b s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_nuE hγ, nuE_nuE hγ]
      exact (sq_eq_sq (norm_nonneg _) (norm_nonneg _)).mp this
    have b2 := norm_mulF (wF_sm hm) zero_le_two wb (nuE γ (mt b t) hm (Ws γ b s))
    rw [nn] at b2
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have a2 := mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left (hW s) zero_le_two)) t0
    have a3 : 0 ≤ c * √(vol0 N) * |t| * ‖s‖ := by positivity
    linarith

end CFT.EllipsoidSphere
