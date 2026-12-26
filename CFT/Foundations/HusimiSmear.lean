/-
  ぼかした二点関数と、もとの二点関数の差（VI.8 の測度表示の道具）。

  F は連続でコンパクト台、g は連続で台が半径 1 の球の中、∫g² = 1。
    Jv(v) = ∫_y∫_u g(u + σy)g(u)∫_z b(z − σu, y + v)F(z + εy)conjF(z)
    W0 = ∫_y∫_z b(z + (ε/2)y, y)F(z + εy)conjF(z)
  ‖Jv(v) − Jv(0)‖ ≤ 2L‖v‖·m·‖F‖²（`J_diff`）、‖Jv(0) − W0‖ ≤ m(L(σ + εY) + Mω)‖F‖²（`J_zero`）。
-/
import CFT.Foundations.HusimiKernel

namespace CFT.Husimi

open MeasureTheory Complex Function Module Set
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- 窓（定義） -/
structure Wd (μ : Measure E) (g : E → ℝ) : Prop where
  c : Continuous g
  nn : ∀ u, 0 ≤ g u
  s : ∀ u, 1 < ‖u‖ → g u = 0
  one : ∫ u, g u ^ 2 ∂μ = 1

/-- 記号（定義） -/
structure Sb (b : E × E → ℂ) (M L Y : ℝ) : Prop where
  c : Continuous b
  M0 : 0 ≤ M
  L0 : 0 ≤ L
  Y0 : 0 ≤ Y
  bd : ∀ p, ‖b p‖ ≤ M
  lip : ∀ p p', ‖b p - b p'‖ ≤ L * ‖p - p'‖
  s : ∀ q y, Y < ‖y‖ → b (q, y) = 0

variable {g : E → ℝ} {b : E × E → ℂ} {M L Y ε σ : ℝ} {F : E → ℂ}

theorem Wd.cpt (h : Wd μ g) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun u hu => h.s u (by rw [mem_closedBall_zero_iff] at hu; exact not_le.1 hu)

theorem Wd.i2 (h : Wd μ g) : Integrable (fun u => g u ^ 2) μ :=
  (h.c.pow 2).integrable_of_hasCompactSupport (h.cpt.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))

/-- 補題（中）：∫g(u + a)g(u)du ≤ 1 -/
theorem Wd.corr (h : Wd μ g) (a : E) : Integrable (fun u => g (u + a) * g u) μ ∧ ∫ u, g (u + a) * g u ∂μ ≤ 1 := by
  have c1 : Continuous fun u => g (u + a) := h.c.comp (continuous_id.add continuous_const)
  have i1 : Integrable (fun u => g (u + a) * g u) μ := (c1.mul h.c).integrable_of_hasCompactSupport h.cpt.mul_left
  have i3 : Integrable (fun u => g (u + a) ^ 2) μ := h.i2.comp_add_right a
  refine ⟨i1, ?_⟩
  have le : ∀ u, g (u + a) * g u ≤ 1 / 2 * g (u + a) ^ 2 + 1 / 2 * g u ^ 2 := fun u => by nlinarith [sq_nonneg (g (u + a) - g u)]
  refine (integral_mono i1 ((i3.const_mul _).add (h.i2.const_mul _)) le).trans (le_of_eq ?_)
  rw [integral_add' (i3.const_mul _) (h.i2.const_mul _), integral_mul_left, integral_mul_left, integral_add_right_eq_self (fun u => g u ^ 2), h.one]
  norm_num

/-- 連続でコンパクト台（定義） -/
structure Cc (F : E → ℂ) : Prop where
  c : Continuous F
  s : HasCompactSupport F

theorem Cc.i2 (h : Cc F) : Integrable (fun z => ‖F z‖ ^ 2) μ :=
  (h.c.norm.pow 2).integrable_of_hasCompactSupport (h.s.norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))

/-- 補題（中）：重みつきの相関 -/
theorem Cc.corr (h : Cc F) {a : E → ℂ} (ca : Continuous a) {K : ℝ} (ha : ∀ z, ‖a z‖ ≤ K) (w : E) :
    Integrable (fun z => a z * (F (z + w) * conj (F z))) μ ∧ ‖∫ z, a z * (F (z + w) * conj (F z)) ∂μ‖ ≤ K * ∫ z, ‖F z‖ ^ 2 ∂μ := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (ha 0)
  have c1 : Continuous fun z => F (z + w) := h.c.comp (continuous_id.add continuous_const)
  have cc : HasCompactSupport fun z => conj (F z) := h.s.comp_left (g := conj) (map_zero _)
  have i1 : Integrable (fun z => a z * (F (z + w) * conj (F z))) μ :=
    (ca.mul (c1.mul (continuous_conj.comp h.c))).integrable_of_hasCompactSupport (cc.mul_left.mul_left)
  refine ⟨i1, ?_⟩
  have i3 : Integrable (fun z => ‖F (z + w)‖ ^ 2) μ := (h.i2 (μ := μ)).comp_add_right w
  have iB : Integrable (fun z => K * (1 / 2 * ‖F (z + w)‖ ^ 2 + 1 / 2 * ‖F z‖ ^ 2)) μ := ((i3.const_mul _).add (h.i2.const_mul _)).const_mul K
  refine (norm_integral_le_of_norm_le iB (Filter.Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    refine mul_le_mul (ha z) ?_ (by positivity) K0
    nlinarith [sq_nonneg (‖F (z + w)‖ - ‖F z‖)]
  · rw [integral_mul_left, integral_add (i3.const_mul _) (h.i2.const_mul _), integral_mul_left, integral_mul_left, integral_add_right_eq_self (fun z => ‖F z‖ ^ 2)]
    ring

/-- z の積分（定義） -/
noncomputable def Cz (μ : Measure E) (ε σ : ℝ) (b : E × E → ℂ) (F : E → ℂ) (v y u : E) : ℂ := ∫ z, b (z - σ • u, y + v) * (F (z + ε • y) * conj (F z)) ∂μ
/-- u の積分（定義） -/
noncomputable def Cu (μ : Measure E) (ε σ : ℝ) (g : E → ℝ) (b : E × E → ℂ) (F : E → ℂ) (v y : E) : ℂ := ∫ u, ((g (u + σ • y) * g u : ℝ) : ℂ) * Cz μ ε σ b F v y u ∂μ
/-- ぼかした二点関数（定義） -/
noncomputable def Jv (μ : Measure E) (ε σ : ℝ) (g : E → ℝ) (b : E × E → ℂ) (F : E → ℂ) (v : E) : ℂ := ∫ y, Cu μ ε σ g b F v y ∂μ
/-- もとの二点関数、y を止めたもの（定義） -/
noncomputable def Wy (μ : Measure E) (ε : ℝ) (b : E × E → ℂ) (F : E → ℂ) (y : E) : ℂ := ∫ z, b (z + (ε / 2) • y, y) * (F (z + ε • y) * conj (F z)) ∂μ

theorem Sb.cz (hb : Sb b M L Y) (σ : ℝ) (v y u : E) : Continuous fun z => b (z - σ • u, y + v) := hb.c.comp (by fun_prop)

theorem Cz_bd (hb : Sb b M L Y) (hF : Cc F) (v y u : E) : ‖Cz μ ε σ b F v y u‖ ≤ M * ∫ z, ‖F z‖ ^ 2 ∂μ := (hF.corr (hb.cz σ v y u) (fun _ => hb.bd _) _).2

theorem Cz_zero (hb : Sb b M L Y) {v y : E} (h : Y < ‖y + v‖) (u : E) : Cz μ ε σ b F v y u = 0 := by
  unfold Cz
  simp only [hb.s _ _ h, zero_mul, integral_zero]

/-- 補題（中）：v についての Lipschitz 評価 -/
theorem Cz_diff (hb : Sb b M L Y) (hF : Cc F) (v y u : E) : ‖Cz μ ε σ b F v y u - Cz μ ε σ b F 0 y u‖ ≤ L * ‖v‖ * ∫ z, ‖F z‖ ^ 2 ∂μ := by
  have k1 := (hF.corr (μ := μ) (hb.cz σ v y u) (fun _ => hb.bd _) (ε • y)).1
  have k2 := (hF.corr (μ := μ) (hb.cz σ 0 y u) (fun _ => hb.bd _) (ε • y)).1
  have k3 := (hF.corr (μ := μ) ((hb.cz σ v y u).sub (hb.cz σ 0 y u)) (K := L * ‖v‖) (fun z => ?_) (ε • y)).2
  · refine le_trans (le_of_eq ?_) k3
    unfold Cz
    rw [← integral_sub k1 k2]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  · refine (hb.lip _ _).trans (le_of_eq ?_)
    congr 1
    rw [Prod.mk_sub_mk, sub_self, add_zero, add_sub_cancel_left, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

/-- 補題（中）：もとの二点関数との差 -/
theorem Cz_W (hb : Sb b M L Y) (hF : Cc F) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) {y u : E} (hy : ‖y‖ ≤ Y) (hu : ‖u‖ ≤ 1) :
    ‖Cz μ ε σ b F 0 y u - Wy μ ε b F y‖ ≤ L * (σ + ε * Y) * ∫ z, ‖F z‖ ^ 2 ∂μ := by
  have cW : Continuous fun z => b (z + (ε / 2) • y, y) := hb.c.comp (by fun_prop)
  have k1 := (hF.corr (μ := μ) (hb.cz σ 0 y u) (fun _ => hb.bd _) (ε • y)).1
  have k2 := (hF.corr (μ := μ) cW (fun _ => hb.bd _) (ε • y)).1
  have k3 := (hF.corr (μ := μ) ((hb.cz σ 0 y u).sub cW) (K := L * (σ + ε * Y)) (fun z => ?_) (ε • y)).2
  · refine le_trans (le_of_eq ?_) k3
    unfold Cz Wy
    rw [← integral_sub k1 k2]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  · refine (hb.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hb.L0)
    rw [Prod.mk_sub_mk, add_zero, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), show z - σ • u - (z + (ε / 2) • y) = -(σ • u) - (ε / 2) • y by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hσ, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
    have h1 := mul_le_mul_of_nonneg_left hu hσ
    have h2 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ε / 2)
    have h3 := mul_nonneg hε hb.Y0
    linarith

end CFT.Husimi
