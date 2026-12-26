/-
  はじめの波束の変調エネルギーと、エネルギーの広がり（VI.8-B の道具）。

  （1）g(u₀) = (y² + W)|u₀|² なので ∫g(u₀) ≤ 40(1 + B²)ε（`packet_dens`）
  （2）(h_f − R²)u₀ = (V(f) − V(c) − y² + ε + 2iPy)u₀、R² = P² + V(c)。だから ‖(h_f − R²)u₀‖² ≤ K(B)ε（`packet_var`）
-/
import CFT.Quantum.GaussMoments
import CFT.Quantum.EigenEnergyTail

namespace CFT.ModEnergy

open MeasureTheory

variable {ε B : ℝ} (c P : ℝ)

/-- y^{2k}|u₀|²（定義） -/
noncomputable def gM (ε c P : ℝ) (k : ℕ) (f : ℝ) : ℝ := ((f - c) ^ 2) ^ k * gR ε c P f

theorem gR_nonneg (ε c P f : ℝ) : 0 ≤ gR ε c P f := by unfold gR; positivity

/-- 補題（中）：多項式 × |u₀|² で押さえられる関数の積分 -/
theorem mom5 (hε : 0 < ε) {F : ℝ → ℝ} (hF : Continuous F) {a0 a1 a2 a3 a4 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (nn : ∀ f, 0 ≤ F f) (le : ∀ f, F f ≤ (a0 + a1 * (f - c) ^ 2 + a2 * ((f - c) ^ 2) ^ 2 + a3 * ((f - c) ^ 2) ^ 3 + a4 * ((f - c) ^ 2) ^ 4) * gR ε c P f) :
    Integrable F ∧ ∫ f, F f ≤ 2 * a0 + 4 * a1 * ε + 16 * a2 * ε ^ 2 + 96 * a3 * ε ^ 3 + 768 * a4 * ε ^ 4 := by
  have M : ∀ k, Integrable (gM ε c P k) ∧ ∫ f, gM ε c P k f ≤ 2 * ((2 * ε) ^ k * k.factorial) := fun k => mom c P hε k
  have i0 : Integrable fun f => a0 * gM ε c P 0 f := (M 0).1.const_mul a0
  have i1 : Integrable fun f => a1 * gM ε c P 1 f := (M 1).1.const_mul a1
  have i2 : Integrable fun f => a2 * gM ε c P 2 f := (M 2).1.const_mul a2
  have i3 : Integrable fun f => a3 * gM ε c P 3 f := (M 3).1.const_mul a3
  have i4 : Integrable fun f => a4 * gM ε c P 4 f := (M 4).1.const_mul a4
  have j1 : Integrable fun f => a0 * gM ε c P 0 f + a1 * gM ε c P 1 f := i0.add i1
  have j2 : Integrable fun f => a0 * gM ε c P 0 f + a1 * gM ε c P 1 f + a2 * gM ε c P 2 f := j1.add i2
  have j3 : Integrable fun f => a0 * gM ε c P 0 f + a1 * gM ε c P 1 f + a2 * gM ε c P 2 f + a3 * gM ε c P 3 f := j2.add i3
  have j4 : Integrable fun f => a0 * gM ε c P 0 f + a1 * gM ε c P 1 f + a2 * gM ε c P 2 f + a3 * gM ε c P 3 f + a4 * gM ε c P 4 f := j3.add i4
  have le' : ∀ f, F f ≤ a0 * gM ε c P 0 f + a1 * gM ε c P 1 f + a2 * gM ε c P 2 f + a3 * gM ε c P 3 f + a4 * gM ε c P 4 f := fun f => by
    refine (le f).trans (le_of_eq ?_)
    unfold gM
    ring
  have iF : Integrable F := Integrable.mono' j4 hF.aestronglyMeasurable (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs, abs_of_nonneg (nn f)]; exact le' f)
  refine ⟨iF, (integral_mono iF j4 le').trans ?_⟩
  rw [integral_add j3 i4, integral_add j2 i3, integral_add j1 i2, integral_add i0 i1]
  simp only [integral_mul_left]
  have m0 := mul_le_mul_of_nonneg_left (M 0).2 h0
  have m1 := mul_le_mul_of_nonneg_left (M 1).2 h1
  have m2 := mul_le_mul_of_nonneg_left (M 2).2 h2
  have m3 := mul_le_mul_of_nonneg_left (M 3).2 h3
  have m4 := mul_le_mul_of_nonneg_left (M 4).2 h4
  norm_num [Nat.factorial] at m0 m1 m2 m3 m4
  linarith

/-- はじめの波束の変調エネルギーの密度（定義） -/
noncomputable def gD (ε c P f : ℝ) : ℝ := dens ε c P (ga ε c P f) (gb ε c P f) (ga1 ε c P f) (gb1 ε c P f) f

theorem gD_eq (hε : ε ≠ 0) (f : ℝ) : gD ε c P f = ((f - c) ^ 2 + W c f) * gR ε c P f := by
  unfold gD
  rw [dens_sq]
  have e1 : ε * gb1 ε c P f - P * ga ε c P f = -((f - c) * gb ε c P f) := by unfold gb1; field_simp
  have e2 : ε * ga1 ε c P f + P * gb ε c P f = -((f - c) * ga ε c P f) := by unfold ga1; field_simp
  rw [e1, e2]
  unfold gR
  ring

theorem gD_cont : Continuous (gD ε c P) := by
  obtain ⟨h1, h2⟩ := g_cont (ε := ε) c P
  obtain ⟨h3, h4⟩ := g1_cont (ε := ε) c P
  unfold gD dens W
  fun_prop

/-- 定理（中・主）：∫g(u₀) ≤ 40(1 + B²)ε -/
theorem packet_dens (hε : 0 < ε) (h1 : ε ≤ 1) (hc : |c| ≤ B) : Integrable (gD ε c P) ∧ ∫ f, gD ε c P f ≤ 40 * (1 + B ^ 2) * ε := by
  have hB : c ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
  obtain ⟨i, b⟩ := mom5 c P hε (gD_cont c P) le_rfl (by positivity : 0 ≤ 2 + 10 * B ^ 2) zero_le_two le_rfl le_rfl
    (fun f => dens_nonneg _ _ _ _ _ _ _ _) (fun f => by
      rw [gD_eq c P hε.ne']
      refine mul_le_mul_of_nonneg_right ?_ (gR_nonneg _ _ _ _)
      have e : (0 + (2 + 10 * B ^ 2) * (f - c) ^ 2 + 2 * ((f - c) ^ 2) ^ 2 + 0 * ((f - c) ^ 2) ^ 3 + 0 * ((f - c) ^ 2) ^ 4) - ((f - c) ^ 2 + W c f)
          = (f - c) ^ 2 * (10 * (B ^ 2 - c ^ 2) + (f - c - 2 * c) ^ 2) := by unfold W; ring
      have : 0 ≤ (f - c) ^ 2 * (10 * (B ^ 2 - c ^ 2) + (f - c - 2 * c) ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (f - c - 2 * c)])
      linarith)
  refine ⟨i, b.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]

/-- (h_f − R²)u₀ の大きさの 2 乗（定義） -/
noncomputable def gH (ε c P f : ℝ) : ℝ :=
  (hh ε (ga ε c P) (ga2 ε c P) f - (P ^ 2 + V c) * ga ε c P f) ^ 2 + (hh ε (gb ε c P) (gb2 ε c P) f - (P ^ 2 + V c) * gb ε c P f) ^ 2

theorem gH_eq (hε : ε ≠ 0) (f : ℝ) : gH ε c P f = ((V f - V c - (f - c) ^ 2 + ε) ^ 2 + 4 * P ^ 2 * (f - c) ^ 2) * gR ε c P f := by
  have e1 : ε ^ 2 * ga2 ε c P f = ((f - c) ^ 2 - P ^ 2 - ε) * ga ε c P f + 2 * P * (f - c) * gb ε c P f := by
    unfold ga2 ga1 gb1; field_simp; ring
  have e2 : ε ^ 2 * gb2 ε c P f = ((f - c) ^ 2 - P ^ 2 - ε) * gb ε c P f - 2 * P * (f - c) * ga ε c P f := by
    unfold gb2 ga1 gb1; field_simp; ring
  unfold gH hh
  rw [e1, e2]
  unfold gR
  ring

theorem gH_cont : Continuous (gH ε c P) := by
  obtain ⟨h1, h2⟩ := g_cont (ε := ε) c P
  obtain ⟨h3, h4⟩ := g2_cont (ε := ε) c P
  have := V_cont
  unfold gH hh
  fun_prop

/-- エネルギーの広がりの定数（定義） -/
def KH (B : ℝ) : ℝ := 4 + 32 * (4 * B ^ 3 + 4 * B) ^ 2 + 16 * B ^ 2 + 128 * (6 * B ^ 2 + 3) ^ 2 + 768 * (16 * B ^ 2) + 6144

/-- 定理（中・主）：‖(h_f − R²)u₀‖² ≤ K(B)ε -/
theorem packet_var (hε : 0 < ε) (h1 : ε ≤ 1) (hc : |c| ≤ B) (hP : |P| ≤ B) : Integrable (gH ε c P) ∧ ∫ f, gH ε c P f ≤ KH B * ε := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hc
  have hB : c ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
  have hP2 : P ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hP).1 (abs_le.1 hP).2
  have ka : (4 * c ^ 3 - 4 * c) ^ 2 ≤ (4 * B ^ 3 + 4 * B) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;>
    · have h3 : |c ^ 3| ≤ B ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 3
      have := abs_le.1 h3
      have := abs_le.1 hc
      linarith
  have kb : (6 * c ^ 2 - 3) ^ 2 ≤ (6 * B ^ 2 + 3) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith [sq_nonneg c]
  have kd : (4 * c) ^ 2 ≤ 16 * B ^ 2 := by linarith [mul_pow 4 c 2]
  obtain ⟨i, b⟩ := mom5 c P hε (gH_cont c P) (by positivity : 0 ≤ 2 * ε ^ 2) (by positivity : 0 ≤ 8 * (4 * B ^ 3 + 4 * B) ^ 2 + 4 * B ^ 2)
    (by positivity : 0 ≤ 8 * (6 * B ^ 2 + 3) ^ 2) (by positivity : 0 ≤ 8 * (16 * B ^ 2)) (by norm_num : (0 : ℝ) ≤ 8)
    (fun f => by unfold gH; positivity) (fun f => by
      rw [gH_eq c P hε.ne']
      refine mul_le_mul_of_nonneg_right ?_ (gR_nonneg _ _ _ _)
      generalize hy : f - c = y
      have hf : f = c + y := by linarith
      have e : V f - V c - y ^ 2 = (4 * c ^ 3 - 4 * c) * y + (6 * c ^ 2 - 3) * y ^ 2 + 4 * c * y ^ 3 + y ^ 4 := by rw [hf]; unfold V; ring
      rw [e]
      have q : ∀ x1 x2 x3 x4 : ℝ, (x1 + x2 + x3 + x4 + ε) ^ 2 ≤ 2 * ε ^ 2 + 8 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := fun x1 x2 x3 x4 => by
        nlinarith [sq_nonneg (x1 + x2 + x3 + x4 - ε), sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
      have := q ((4 * c ^ 3 - 4 * c) * y) ((6 * c ^ 2 - 3) * y ^ 2) (4 * c * y ^ 3) (y ^ 4)
      have t1 := mul_le_mul_of_nonneg_right ka (sq_nonneg y)
      have t2 := mul_le_mul_of_nonneg_right kb (sq_nonneg (y ^ 2))
      have t3 := mul_le_mul_of_nonneg_right kd (sq_nonneg (y ^ 3))
      have t4 := mul_le_mul_of_nonneg_right hP2 (sq_nonneg y)
      rw [mul_pow, mul_pow (6 * c ^ 2 - 3), mul_pow (4 * c)] at this
      have r3 : (y ^ 2) ^ 3 = (y ^ 3) ^ 2 := by ring
      have r4 : (y ^ 2) ^ 4 = (y ^ 4) ^ 2 := by ring
      rw [r3, r4]
      linarith)
  refine ⟨i, b.trans ?_⟩
  have p2 : ε ^ 2 ≤ ε := by nlinarith
  have p3 : ε ^ 3 ≤ ε := by nlinarith
  have p4 : ε ^ 4 ≤ ε := by nlinarith [sq_nonneg (ε ^ 2)]
  have g2 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 128 * (6 * B ^ 2 + 3) ^ 2)
  have g3 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ 768 * (16 * B ^ 2))
  unfold KH
  linarith

end CFT.ModEnergy
