/-
  磨きの核（VI.8、流れによる不変の道具）。

  （1）試験関数の Fourier 変換は、どの次数でも減衰する：(1 + |P|)^N|b̂(q, P)| ≤ C（`bT_poly`）
  （2）W = φ ⋆ φ（φ は偶関数の山）に対し κ(P) = ∫W(y)e^{iP·y}dy は実数、κ ≥ 0、|κ|(1 + |P|)^N ≤ C、∫κ > 0（`kap_*`）
-/
import CFT.Quantum.MeasurePositive
import CFT.Quantum.MeasureSymbol
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O : Set E} {b : E × E → ℂ}

/-- 補題（中）：座標の方向の微分 -/
theorem bT_coord (h : Test O b) (i : Fin (Module.finrank ℝ E)) (q : E) (P : Vn E) :
    |P i| * ‖bT μ b q P‖ = ‖bT μ (dd (0, (Te E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)) b) q P‖ := by
  set bs := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  rw [bT_hat, bT_hat, hat_dy h, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  congr 2
  show P i = inner P (Te E ((Te E).symm (bs i)))
  rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
  exact bs.repr_apply_apply P i

theorem norm_coord (P : Vn E) : ‖P‖ ≤ ∑ i, |P i| := by
  set bs := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have e : P = ∑ i, P i • bs i := by
    conv_lhs => rw [← bs.sum_repr P]
    rfl
  calc ‖P‖ = ‖∑ i, P i • bs i‖ := by rw [← e]
    _ ≤ ∑ i, ‖P i • bs i‖ := norm_sum_le _ _
    _ = ∑ i, |P i| := Finset.sum_congr rfl fun i _ => by rw [norm_smul, bs.orthonormal.1 i, mul_one, Real.norm_eq_abs]

/-- 定理（重・主）：どの次数の減衰も -/
theorem bT_poly (N : ℕ) : ∀ {b : E × E → ℂ}, Test O b → ∃ C : ℝ, 0 ≤ C ∧ ∀ q (P : Vn E), (1 + ‖P‖) ^ N * ‖bT μ b q P‖ ≤ C := by
  induction N with
  | zero =>
    intro b h
    obtain ⟨M, L, Y, Q, hb, -⟩ := test_sb h
    exact ⟨M * mb μ Y, mul_nonneg hb.M0 ENNReal.toReal_nonneg, fun q P => by rw [pow_zero, one_mul]; exact bT_bd hb q P⟩
  | succ N ih =>
    intro b h
    obtain ⟨C, C0, hC⟩ := ih h
    choose D D0 hD using fun i => ih (h.dd (0, (Te E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)))
    refine ⟨C + ∑ i, D i, add_nonneg C0 (Finset.sum_nonneg fun i _ => D0 i), fun q P => ?_⟩
    have p0 : 0 ≤ (1 + ‖P‖) ^ N := by positivity
    have s : (1 + ‖P‖) ^ N * (‖P‖ * ‖bT μ b q P‖) ≤ ∑ i, D i := by
      have h1 : ‖P‖ * ‖bT μ b q P‖ ≤ ∑ i, |P i| * ‖bT μ b q P‖ := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (norm_coord P) (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 p0).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [bT_coord h]; exact hD i q P
    have e : (1 + ‖P‖) ^ (N + 1) * ‖bT μ b q P‖ = (1 + ‖P‖) ^ N * ‖bT μ b q P‖ + (1 + ‖P‖) ^ N * (‖P‖ * ‖bT μ b q P‖) := by ring
    rw [e]
    exact add_le_add (hC q P) s

/-- 核 κ（定義） -/
noncomputable def kap (μ : Measure E) (P : Vn E) : ℝ := (Jp μ 0 (dl P)).re ^ 2

theorem kap_nn (P : Vn E) : 0 ≤ kap μ P := sq_nonneg _

/-- 定理（中）：κ は W の Fourier 変換 -/
theorem kap_eq (P : Vn E) : ((kap μ P : ℝ) : ℂ) = ∫ y, wc μ 0 y * ex P y ∂μ := by
  have h : ∫ y, wc μ 0 y * Complex.exp (Complex.I * dl P y) ∂μ = Jp μ 0 (dl P) ^ 2 := w_hat
  have e : ∀ y : E, wc μ 0 y * ex P y = wc μ 0 y * Complex.exp (Complex.I * dl P y) := fun y => by
    unfold ex
    rw [mul_comm Complex.I]
    rfl
  simp only [e]
  rw [h, J_real]
  unfold kap
  push_cast
  rfl

theorem kap_cont : Continuous (kap (E := E) μ) := (Complex.continuous_re.comp (J_cont.comp dl_cont)).pow 2

/-- 定理（中）：減衰 -/
theorem kap_poly (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Vn E, (1 + ‖P‖) ^ N * kap μ P ≤ C := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, C0, hC⟩ := bT_poly (μ := μ) N (b1_test (μ := μ) (P0 := 0) χ (subset_univ _))
  refine ⟨C, C0, fun P => ?_⟩
  have h := hC 0 P
  rw [bT_hat, b1_hat, Complex.norm_real, χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one), one_mul, Real.norm_of_nonneg (sq_nonneg _)] at h
  exact h

/-- 定理（中）：モーメントつきで可積分 -/
theorem kap_int (k : ℕ) : Integrable fun P : Vn E => (1 + ‖P‖) ^ k * kap μ P := by
  set n := Module.finrank ℝ (Vn E)
  obtain ⟨C, C0, hC⟩ := kap_poly (μ := μ) (k + (n + 1))
  have i : Integrable fun P : Vn E => C * (1 + ‖P‖) ^ (-((n + 1 : ℕ) : ℝ)) := (integrable_one_add_norm (by push_cast; linarith)).const_mul C
  have c : Continuous fun P : Vn E => (1 + ‖P‖) ^ k * kap μ P := ((continuous_const.add continuous_norm).pow k).mul kap_cont
  refine i.mono' c.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
  have p1 : 0 < 1 + ‖P‖ := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (kap_nn P)), Real.rpow_neg p1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos p1 _)]
  calc (1 + ‖P‖) ^ k * kap μ P * (1 + ‖P‖) ^ (n + 1) = (1 + ‖P‖) ^ (k + (n + 1)) * kap μ P := by rw [pow_add]; ring
    _ ≤ C := hC P

theorem kap_pos : 0 < ∫ P, kap (E := E) μ P := by
  have i : Integrable (kap (E := E) μ) := by simpa using kap_int (μ := μ) 0
  refine (integral_pos_iff_support_of_nonneg (fun P => kap_nn P) i).2 ?_
  have o : IsOpen (Function.support (kap (E := E) μ)) := kap_cont.isOpen_support
  refine o.measure_pos _ ⟨0, ?_⟩
  have h0 : dl (0 : Vn E) = 0 := by ext v; simp [dl]
  show kap μ (0 : Vn E) ≠ 0
  unfold kap
  rw [h0]
  exact pow_ne_zero 2 fun h => J_pos (μ := μ) (P0 := 0) (by rw [J_real, h, Complex.ofReal_zero])

end CFT.Semiclassical
