/-
  楕円体の Dirac 作用素の近似の固有スピノル：重みと展開（VII.4 の道具）。

  u = s + tW s、λ(t) = (N − 1)/2 + λ₂t²、λ₂ = `lam2`。t が小さいとき、s について一様に
    h・w・m_km_j の 1 次の評価（`coef_est`）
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
  rw [Ws_norm hγ, real_inner_comm ((Ws γ b s).at' w) s, Ws_inner hγ, real_inner_self_eq_norm_sq]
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
  have s3 : 0 ≤ ∑ p, c3 p := sum_nonneg fun p _ => k3 p
  have s4 : 0 ≤ ∑ j, c4 j := sum_nonneg fun p _ => k4 p
  obtain ⟨C, hCd⟩ : ∃ C, C = c1 + c2 + ∑ p, c3 p + ∑ j, c4 j := ⟨_, rfl⟩
  have hC : 0 ≤ C := by linarith
  refine ⟨C, min (min τ1 τ2) (min (min (τ3 p0) (τ4 j0)) (1 / (2 * (1 + C)))), hC,
    lt_min (lt_min l1 l2) (lt_min (lt_min (l3 _) (l4 _)) (by positivity)), ((min_le_left _ _).trans (min_le_left _ _)).trans l1', fun t ht => ?_⟩
  have t0 := abs_nonneg t
  have a1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := ht.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have a4 := ht.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a5 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun w => (h1 t a1 w).trans (mul_le_mul_of_nonneg_right (by linarith) t0),
    fun w => (h2 t a2 w).trans (mul_le_mul_of_nonneg_right (by linarith) t0), fun k j => ?_, fun j => ?_, ?_⟩
  · have q : |mt b t k * mt b t j - 1 * 1| ≤ c3 (k, j) * |t| := h3 (k, j) t (a3.trans (hp0 _ (mem_univ _))) ()
    have q1 : c3 (k, j) ≤ C := by
      have := single_le_sum (f := c3) (fun p _ => k3 p) (mem_univ (k, j))
      linarith
    have q2 : c3 (k, j) * |t| ≤ C * |t| := mul_le_mul_of_nonneg_right q1 t0
    have e : mt b t k * mt b t j / 2 - 1 / 2 = (mt b t k * mt b t j - 1 * 1) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_nonneg (mt b t k * mt b t j - 1 * 1)
    linarith
  · have q := h4 j t (a4.trans (hj0 _ (mem_univ _))) ()
    have q1 : c4 j ≤ C := by
      have := single_le_sum (f := c4) (fun p _ => k4 p) (mem_univ j)
      linarith
    exact q.trans (mul_le_mul_of_nonneg_right q1 t0)
  · calc C * |t| ≤ (1 + C) * (1 / (2 * (1 + C))) := mul_le_mul (by linarith) a5 t0 (by positivity)
      _ = 1 / 2 := by field_simp; ring

end CFT.EllipsoidSphere
