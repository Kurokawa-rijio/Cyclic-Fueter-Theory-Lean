/-
  XV.13 の部品（B）：実際の相互作用 U（W² と W⁴ の部分も含む）の量子補正を、ħ について厳密に作る。

  `EntropyPole` では、指数関数の成分 e^{−bX} の補正が u = ħb/(2π) = 1 で壊れ、実際の U はすべての b > 0 の
  重ね合わせなので、必ずこの極をまたいだ。ここでは積分路を複素平面の半直線 b = (1 + i)y² にずらす。
  極 u = 1 は実軸の上だけにあるので、積分路は極を通らない。実部をとったもの（`Uq`）は、任意の ħ > 0 と物質の分 c について
    (∂_ρ + α∂_X)U + (ħ/4π)(2∂_ρ∂_X − ∂_φ²)U = 2U、  α = (c − 24)ħ/(24π)
  を、すべての ρ, φ と X > 0 で厳密にみたし（`quantum_weight`）、ħ → 0 で、もとの U に戻る（`classical_limit`）。φ = √2ℓW。

  u = 1 は指数の極（被積分関数の真性特異点）である。積分路を上にずらしても下にずらしても実部は同じ（複素共役による。Lean では示していない）。

  範囲：U の 1 次（重みの式）だけ。解は一意ではない。ħ × 同じ式の解を足せるので、ħ の 1 次の項もこの二つの条件だけでは決まらない。
  X > 0 だけを扱う。被積分関数の各成分とモードの代数の関係は `ContourComponent` にある。
-/
import CFT.Quantum.EntropyPole
import CFT.Quantum.FreeFieldForm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CFT.QPot

open MeasureTheory Filter Topology Complex

/-- 積分路 b = (1 + i)y²（定義） -/
noncomputable def bb (y : ℝ) : ℂ := (1 + I) * (y : ℂ) ^ 2

/-- 1/(1 − u)、u = v b、v = ħ/(2π)（定義） -/
noncomputable def qq (v y : ℝ) : ℂ := (1 - v * bb y)⁻¹

/-- ρ の指数 2 + (c/12)u/(1 − u)（定義） -/
noncomputable def aa (c v y : ℝ) : ℂ := 2 + (c / 12) * (qq v y - 1)

theorem bb_eq (y : ℝ) : bb y = ((y ^ 2 : ℝ) : ℂ) + ((y ^ 2 : ℝ) : ℂ) * I := by
  unfold bb; push_cast; ring

theorem bb_re (y : ℝ) : (bb y).re = y ^ 2 := by
  rw [bb_eq, add_re, ofReal_re, mul_I_re, ofReal_im]; ring

theorem bb_norm (y : ℝ) : ‖bb y‖ ≤ 2 * y ^ 2 := by
  rw [bb_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y)]
  linarith

theorem bb_cont : Continuous bb := by unfold bb; fun_prop

theorem one_sub_norm {v : ℝ} (y : ℝ) : 1 / 2 ≤ ‖1 - (v : ℂ) * bb y‖ := by
  by_contra h
  push_neg at h
  have e : 1 - (v : ℂ) * bb y = ((1 - v * y ^ 2 : ℝ) : ℂ) + ((-(v * y ^ 2) : ℝ) : ℂ) * I := by
    unfold bb; push_cast; ring
  have h1 := (abs_re_le_abs (1 - (v : ℂ) * bb y)).trans_lt h
  have h2 := (abs_im_le_abs (1 - (v : ℂ) * bb y)).trans_lt h
  rw [e, add_re, ofReal_re, mul_I_re, ofReal_im] at h1
  rw [e, add_im, ofReal_im, mul_I_im, ofReal_re] at h2
  have := (abs_lt.mp h1).2
  have := (abs_lt.mp h2).1
  linarith

theorem one_sub_ne {v : ℝ} (y : ℝ) : 1 - (v : ℂ) * bb y ≠ 0 := fun h => by
  have := one_sub_norm (v := v) y
  rw [h, norm_zero] at this
  linarith

theorem qq_mul (v y : ℝ) : qq v y * (1 - v * bb y) = 1 := inv_mul_cancel₀ (one_sub_ne y)

theorem qq_norm (v y : ℝ) : ‖qq v y‖ ≤ 2 := by
  unfold qq
  rw [norm_inv]
  exact (inv_le_comm₀ (lt_of_lt_of_le (by norm_num) (one_sub_norm y)) (by norm_num)).mpr
    (le_trans (by norm_num) (one_sub_norm y))

theorem qq_cont (v : ℝ) : Continuous (qq v) := by
  unfold qq
  exact (continuous_const.sub (continuous_const.mul bb_cont)).inv₀ fun y => one_sub_ne y

theorem aa_cont (c v : ℝ) : Continuous (aa c v) := by
  unfold aa
  exact continuous_const.add (continuous_const.mul ((qq_cont v).sub continuous_const))

theorem aa_norm (c v y : ℝ) : ‖aa c v y‖ ≤ 2 + |c| := by
  unfold aa
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖qq v y - 1‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [qq_norm v y])
  have h2 : ‖(c : ℂ) / 12‖ = |c| / 12 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [norm_mul, h2]
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h3]
  have := mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 12))
  linarith [abs_nonneg c]

/-! ### 使ってよい重み -/

/-- 連続で、どんな Gauss 関数をかけても積分できる（定義） -/
def Adm (m : ℝ → ℂ) : Prop := Continuous m ∧ ∀ ε : ℝ, 0 < ε → Integrable fun y : ℝ => ‖m y‖ * Real.exp (-ε * y ^ 2)

theorem adm_const (z : ℂ) : Adm fun _ => z :=
  ⟨continuous_const, fun _ h => (integrable_exp_neg_mul_sq h).const_mul _⟩

theorem expc (ε : ℝ) : Continuous fun y : ℝ => Real.exp (-ε * y ^ 2) := by fun_prop

theorem Adm.bdd {m f : ℝ → ℂ} (h : Adm m) (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    Adm fun y => f y * m y := by
  refine ⟨hf.mul h.1, fun ε he => ((h.2 ε he).const_mul C).mono' ?_ (Eventually.of_forall fun y => ?_)⟩
  · exact ((hf.mul h.1).norm.mul (expc ε)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC y) (by positivity)

theorem Adm.bmul {m : ℝ → ℂ} (h : Adm m) : Adm fun y => bb y * m y := by
  refine ⟨bb_cont.mul h.1, fun ε he => ((h.2 (ε / 2) (by linarith)).const_mul (4 / ε)).mono' ?_
    (Eventually.of_forall fun y => ?_)⟩
  · exact ((bb_cont.mul h.1).norm.mul (expc ε)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), norm_mul]
    have e1 : Real.exp (-ε * y ^ 2) = Real.exp (-(ε / 2) * y ^ 2) * Real.exp (-(ε / 2 * y ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : ε / 2 * y ^ 2 * Real.exp (-(ε / 2 * y ^ 2)) ≤ 1 := by
      have h1 : ε / 2 * y ^ 2 ≤ Real.exp (ε / 2 * y ^ 2) := by linarith [Real.add_one_le_exp (ε / 2 * y ^ 2)]
      calc _ ≤ Real.exp (ε / 2 * y ^ 2) * Real.exp (-(ε / 2 * y ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e3 : 2 * y ^ 2 * Real.exp (-(ε / 2 * y ^ 2)) ≤ 4 / ε := by
      rw [le_div_iff₀ he]
      calc _ = 4 * (ε / 2 * y ^ 2 * Real.exp (-(ε / 2 * y ^ 2))) := by ring
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left e2 (by norm_num)
        _ = 4 := by ring
    calc ‖bb y‖ * ‖m y‖ * Real.exp (-ε * y ^ 2)
        ≤ 2 * y ^ 2 * ‖m y‖ * Real.exp (-ε * y ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bb_norm y) (norm_nonneg _)) (Real.exp_pos _).le
      _ = (2 * y ^ 2 * Real.exp (-(ε / 2 * y ^ 2))) * (‖m y‖ * Real.exp (-(ε / 2) * y ^ 2)) := by rw [e1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)

/-! ### 積分とその微分 -/

/-- 核 e^{aρ − bX}（定義） -/
noncomputable def ker (c v ρ X y : ℝ) : ℂ := cexp (aa c v y * ρ - bb y * X)

/-- 積分（定義） -/
noncomputable def J (c v : ℝ) (m : ℝ → ℂ) (ρ X : ℝ) : ℂ := ∫ y : ℝ, m y * ker c v ρ X y

theorem ker_cont (c v ρ X : ℝ) : Continuous (ker c v ρ X) := by
  unfold ker
  exact Complex.continuous_exp.comp (((aa_cont c v).mul continuous_const).sub (bb_cont.mul continuous_const))

theorem ker_norm (c v ρ X y : ℝ) : ‖ker c v ρ X y‖ ≤ Real.exp ((2 + |c|) * |ρ|) * Real.exp (-X * y ^ 2) := by
  unfold ker
  rw [Complex.norm_eq_abs, Complex.abs_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [sub_re, re_mul_ofReal, re_mul_ofReal, bb_re]
  have h1 : (aa c v y).re * ρ ≤ (2 + |c|) * |ρ| := by
    calc _ ≤ |(aa c v y).re * ρ| := le_abs_self _
      _ = |(aa c v y).re| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((abs_re_le_abs _).trans (aa_norm c v y)) (abs_nonneg _)
  linarith

theorem J_int (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) : Integrable fun y => m y * ker c v ρ X y := by
  refine ((h.2 X hX).const_mul (Real.exp ((2 + |c|) * |ρ|))).mono' (h.1.mul (ker_cont c v ρ X)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  calc _ ≤ ‖m y‖ * (Real.exp ((2 + |c|) * |ρ|) * Real.exp (-X * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (ker_norm c v ρ X y) (norm_nonneg _)
    _ = _ := by ring

theorem or_d (x : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

theorem J_rho (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    HasDerivAt (fun s => J c v m s X) (J c v (fun y => aa c v y * m y) ρ X) ρ := by
  have hA : 0 ≤ 2 + |c| := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (ε := 1) one_pos
    (F := fun s y => m y * ker c v s X y) (F' := fun s y => aa c v y * m y * ker c v s X y)
    (bound := fun y => ((2 + |c|) * Real.exp ((2 + |c|) * (|ρ| + 1))) * (‖m y‖ * Real.exp (-X * y ^ 2)))
    (Eventually.of_forall fun s => (h.1.mul (ker_cont c v s X)).aestronglyMeasurable) (J_int c v ρ hX h)
    (((aa_cont c v).mul h.1).mul (ker_cont c v ρ X)).aestronglyMeasurable
    (Eventually.of_forall fun y s hs => ?_) ((h.2 X hX).const_mul _) (Eventually.of_forall fun y s _ => ?_)).2
  · have hs' : |s| ≤ |ρ| + 1 := by
      have h1 : |s - ρ| < 1 := by simpa [Real.dist_eq] using hs
      have h2 := abs_add (s - ρ) ρ
      rw [sub_add_cancel] at h2
      linarith
    have h3 : ‖ker c v s X y‖ ≤ Real.exp ((2 + |c|) * (|ρ| + 1)) * Real.exp (-X * y ^ 2) :=
      (ker_norm c v s X y).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' hA)) (Real.exp_pos _).le)
    rw [norm_mul, norm_mul]
    calc _ ≤ (2 + |c|) * ‖m y‖ * (Real.exp ((2 + |c|) * (|ρ| + 1)) * Real.exp (-X * y ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (aa_norm c v y) (norm_nonneg _)) h3 (norm_nonneg _)
            (mul_nonneg hA (norm_nonneg _))
      _ = _ := by ring
  · have := ((((or_d s).const_mul (aa c v y)).sub_const (bb y * X)).cexp).const_mul (m y)
    refine this.congr_deriv ?_
    unfold ker
    ring

theorem J_X (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    HasDerivAt (fun s => J c v m ρ s) (-J c v (fun y => bb y * m y) ρ X) X := by
  have hb := h.bmul
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (ε := X / 2) (by linarith)
    (F := fun s y => m y * ker c v ρ s y) (F' := fun s y => -(bb y * m y * ker c v ρ s y)) (x₀ := X)
    (bound := fun y => Real.exp ((2 + |c|) * |ρ|) * (‖bb y * m y‖ * Real.exp (-(X / 2) * y ^ 2)))
    (Eventually.of_forall fun s => (h.1.mul (ker_cont c v ρ s)).aestronglyMeasurable) (J_int c v ρ hX h)
    ((bb_cont.mul h.1).mul (ker_cont c v ρ X)).neg.aestronglyMeasurable
    (Eventually.of_forall fun y s hs => ?_) ((hb.2 (X / 2) (by linarith)).const_mul _)
    (Eventually.of_forall fun y s _ => ?_)).2
  · rw [integral_neg] at key
    exact key
  · have hs' : X / 2 ≤ s := by
      have h1 : |s - X| < X / 2 := by simpa [Real.dist_eq] using hs
      linarith [(abs_lt.mp h1).1]
    have h3 : ‖ker c v ρ s y‖ ≤ Real.exp ((2 + |c|) * |ρ|) * Real.exp (-(X / 2) * y ^ 2) :=
      (ker_norm c v ρ s y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])) (Real.exp_pos _).le)
    rw [norm_neg, norm_mul]
    calc _ ≤ ‖bb y * m y‖ * (Real.exp ((2 + |c|) * |ρ|) * Real.exp (-(X / 2) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := by ring
  · have := ((((or_d s).const_mul (bb y)).const_sub (aa c v y * ρ)).cexp).const_mul (m y)
    refine this.congr_deriv ?_
    unfold ker
    ring

/-- τ/ρ = (v/2)/(1 − u)（定義） -/
noncomputable def tt (v y : ℝ) : ℂ := v / 2 * qq v y

theorem tt_cont (v : ℝ) : Continuous (tt v) := continuous_const.mul (qq_cont v)

theorem tt_norm (v y : ℝ) : ‖tt v y‖ ≤ |v| := by
  unfold tt
  have h2 : ‖(v : ℂ) / 2‖ = |v| / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [norm_mul, h2]
  have := mul_le_mul_of_nonneg_left (qq_norm v y) (div_nonneg (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 2))
  linarith

theorem Adm.amul {m : ℝ → ℂ} (h : Adm m) (c v : ℝ) : Adm fun y => aa c v y * m y := h.bdd (aa_cont c v) (aa_norm c v)
theorem Adm.tmul {m : ℝ → ℂ} (h : Adm m) (v : ℝ) : Adm fun y => tt v y * m y := h.bdd (tt_cont v) (tt_norm v)

theorem rel_a (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    J c v (fun y => aa c v y * m y) ρ X = v * J c v (fun y => bb y * (aa c v y * m y)) ρ X
      + (2 * J c v m ρ X + ((c - 24) / 12 * v) * J c v (fun y => bb y * m y) ρ X) := by
  have e : ∀ y, aa c v y * m y * ker c v ρ X y = v * (bb y * (aa c v y * m y) * ker c v ρ X y)
      + (2 * (m y * ker c v ρ X y) + ((c - 24) / 12 * v) * (bb y * m y * ker c v ρ X y)) := fun y => by
    have hq := qq_mul v y
    unfold aa at *
    linear_combination (c / 12 * m y * ker c v ρ X y) * hq
  have i1 := (J_int c v ρ hX (h.amul c v).bmul).const_mul (v : ℂ)
  have i2 := (J_int c v ρ hX h).const_mul (2 : ℂ)
  have i3 := (J_int c v ρ hX h.bmul).const_mul (((c : ℂ) - 24) / 12 * v)
  have i23 : Integrable fun y => 2 * (m y * ker c v ρ X y) + ((c - 24) / 12 * v) * (bb y * m y * ker c v ρ X y) := i2.add i3
  unfold J
  rw [integral_congr_ae (Eventually.of_forall e), integral_add i1 i23, integral_add i2 i3, integral_mul_left,
    integral_mul_left, integral_mul_left]

theorem rel_t (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    J c v (fun y => tt v y * m y) ρ X = v * J c v (fun y => bb y * (tt v y * m y)) ρ X + v / 2 * J c v m ρ X := by
  have e : ∀ y, tt v y * m y * ker c v ρ X y = v * (bb y * (tt v y * m y) * ker c v ρ X y)
      + v / 2 * (m y * ker c v ρ X y) := fun y => by
    have hq := qq_mul v y
    unfold tt
    linear_combination (v / 2 * m y * ker c v ρ X y) * hq
  have i1 := (J_int c v ρ hX (h.tmul v).bmul).const_mul (v : ℂ)
  have i2 := (J_int c v ρ hX h).const_mul ((v : ℂ) / 2)
  unfold J
  rw [integral_congr_ae (Eventually.of_forall e), integral_add i1 i2, integral_mul_left, integral_mul_left]

/-! ### 実部 -/

/-- 実部（定義） -/
noncomputable def JR (c v : ℝ) (m : ℝ → ℂ) (ρ X : ℝ) : ℝ := (J c v m ρ X).re

theorem re_d {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun s => (f s).re) f'.re x :=
  (reCLM.hasFDerivAt (x := f x)).comp_hasDerivAt x h

theorem JR_rho (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    HasDerivAt (fun s => JR c v m s X) (JR c v (fun y => aa c v y * m y) ρ X) ρ := re_d (J_rho c v ρ hX h)

theorem JR_X (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    HasDerivAt (fun s => JR c v m ρ s) (-JR c v (fun y => bb y * m y) ρ X) X := by
  have := re_d (J_X c v ρ hX h)
  rw [neg_re] at this
  exact this

theorem relR_a (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    JR c v (fun y => aa c v y * m y) ρ X = v * JR c v (fun y => bb y * (aa c v y * m y)) ρ X
      + (2 * JR c v m ρ X + ((c - 24) / 12 * v) * JR c v (fun y => bb y * m y) ρ X) := by
  have e1 : ((c : ℂ) - 24) / 12 * v = (((c - 24) / 12 * v : ℝ) : ℂ) := by push_cast; ring
  have e2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  unfold JR
  rw [rel_a c v ρ hX h, e1, e2, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]

theorem relR_t (c v ρ : ℝ) {X : ℝ} (hX : 0 < X) {m : ℝ → ℂ} (h : Adm m) :
    JR c v (fun y => tt v y * m y) ρ X = v * JR c v (fun y => bb y * (tt v y * m y)) ρ X + v / 2 * JR c v m ρ X := by
  have e1 : (v : ℂ) / 2 = ((v / 2 : ℝ) : ℂ) := by push_cast; ring
  unfold JR
  rw [rel_t c v ρ hX h, e1, add_re, re_ofReal_mul, re_ofReal_mul]

/-! ### 量子補正つきの U -/

/-- K = ∫e^{−(1+i)y²}dy（定義） -/
noncomputable def K : ℂ := ∫ y : ℝ, cexp (-bb y)

/-- 規格化 1/(2√2 K)（定義） -/
noncomputable def ka : ℂ := ((1 / (2 * √2) : ℝ) : ℂ) / K

/-- 二つの重み（定義） -/
noncomputable def m0 : ℝ → ℂ := fun _ => -ka
noncomputable def m1 : ℝ → ℂ := fun y => bb y * ka

theorem adm0 : Adm m0 := adm_const _
theorem adm1 : Adm m1 := (adm_const ka).bmul

/-- φ についての多項式と、その 2 階・4 階の微分（定義） -/
noncomputable def Q0 (l φ : ℝ) : ℝ := l ^ 2 - φ ^ 2 + φ ^ 4 / (4 * l ^ 2)
noncomputable def Q2 (l φ : ℝ) : ℝ := -2 + 3 * φ ^ 2 / l ^ 2

/-- 1 階と 2 階の τ つきの重み（定義） -/
noncomputable def mt (v : ℝ) : ℝ → ℂ := fun y => tt v y * m1 y
noncomputable def mtt (v : ℝ) : ℝ → ℂ := fun y => tt v y * mt v y

theorem admt (v : ℝ) : Adm (mt v) := adm1.tmul v
theorem admtt (v : ℝ) : Adm (mtt v) := (admt v).tmul v

/-- v = ħ/(2π) での U（定義） -/
noncomputable def Uv (c v l ρ X φ : ℝ) : ℝ :=
  JR c v m0 ρ X + Q0 l φ * JR c v m1 ρ X + ρ * (Q2 l φ * JR c v (mt v) ρ X) + ρ ^ 2 * (3 / l ^ 2 * JR c v (mtt v) ρ X)

/-- 量子補正つきの相互作用（定義） -/
noncomputable def Uq (c hb l ρ X φ : ℝ) : ℝ := Uv c (hb / (2 * Real.pi)) l ρ X φ

/-- ∂_ρ U（定義） -/
noncomputable def Ur (c v l ρ X φ : ℝ) : ℝ :=
  JR c v (fun y => aa c v y * m0 y) ρ X + Q0 l φ * JR c v (fun y => aa c v y * m1 y) ρ X
    + (1 * (Q2 l φ * JR c v (mt v) ρ X) + ρ * (Q2 l φ * JR c v (fun y => aa c v y * mt v y) ρ X))
    + (2 * ρ * (3 / l ^ 2 * JR c v (mtt v) ρ X) + ρ ^ 2 * (3 / l ^ 2 * JR c v (fun y => aa c v y * mtt v y) ρ X))

theorem Uv_rho (c v l ρ φ : ℝ) {X : ℝ} (hX : 0 < X) : HasDerivAt (fun s => Uv c v l s X φ) (Ur c v l ρ X φ) ρ := by
  have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  exact (((JR_rho c v ρ hX adm0).add ((JR_rho c v ρ hX adm1).const_mul (Q0 l φ))).add
    ((hasDerivAt_id' ρ).mul ((JR_rho c v ρ hX (admt v)).const_mul (Q2 l φ)))).add
    (hp.mul ((JR_rho c v ρ hX (admtt v)).const_mul (3 / l ^ 2)))

theorem Uv_X (c v l ρ φ : ℝ) {X : ℝ} (hX : 0 < X) : HasDerivAt (fun s => Uv c v l ρ s φ)
    (-JR c v (fun y => bb y * m0 y) ρ X + Q0 l φ * -JR c v (fun y => bb y * m1 y) ρ X
      + ρ * (Q2 l φ * -JR c v (fun y => bb y * mt v y) ρ X)
      + ρ ^ 2 * (3 / l ^ 2 * -JR c v (fun y => bb y * mtt v y) ρ X)) X :=
  (((JR_X c v ρ hX adm0).add ((JR_X c v ρ hX adm1).const_mul (Q0 l φ))).add
    (((JR_X c v ρ hX (admt v)).const_mul (Q2 l φ)).const_mul ρ)).add
    (((JR_X c v ρ hX (admtt v)).const_mul (3 / l ^ 2)).const_mul (ρ ^ 2))

theorem Ur_X (c v l ρ φ : ℝ) {X : ℝ} (hX : 0 < X) : HasDerivAt (fun s => Ur c v l ρ s φ)
    (-JR c v (fun y => bb y * (aa c v y * m0 y)) ρ X + Q0 l φ * -JR c v (fun y => bb y * (aa c v y * m1 y)) ρ X
      + (1 * (Q2 l φ * -JR c v (fun y => bb y * mt v y) ρ X)
        + ρ * (Q2 l φ * -JR c v (fun y => bb y * (aa c v y * mt v y)) ρ X))
      + (2 * ρ * (3 / l ^ 2 * -JR c v (fun y => bb y * mtt v y) ρ X)
        + ρ ^ 2 * (3 / l ^ 2 * -JR c v (fun y => bb y * (aa c v y * mtt v y)) ρ X))) X :=
  (((JR_X c v ρ hX (adm0.amul c v)).add ((JR_X c v ρ hX (adm1.amul c v)).const_mul (Q0 l φ))).add
    ((((JR_X c v ρ hX (admt v)).const_mul (Q2 l φ)).const_mul 1).add
      (((JR_X c v ρ hX ((admt v).amul c v)).const_mul (Q2 l φ)).const_mul ρ))).add
    ((((JR_X c v ρ hX (admtt v)).const_mul (3 / l ^ 2)).const_mul (2 * ρ)).add
      (((JR_X c v ρ hX ((admtt v).amul c v)).const_mul (3 / l ^ 2)).const_mul (ρ ^ 2)))

theorem Q0_d (l φ : ℝ) : HasDerivAt (Q0 l) (-(2 * φ) + φ ^ 3 / l ^ 2) φ := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * φ) φ := by simpa using hasDerivAt_pow 2 φ
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * φ ^ 3) φ := by simpa using hasDerivAt_pow 4 φ
  refine ((h2.const_sub (l ^ 2)).add (h4.div_const (4 * l ^ 2))).congr_deriv ?_
  ring

theorem Q0_dd (l φ : ℝ) : HasDerivAt (fun s => -(2 * s) + s ^ 3 / l ^ 2) (Q2 l φ) φ := by
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * φ ^ 2) φ := by simpa using hasDerivAt_pow 3 φ
  refine ((((hasDerivAt_id' φ).const_mul 2).neg).add (h3.div_const (l ^ 2))).congr_deriv ?_
  unfold Q2
  ring

theorem Q2_d (l φ : ℝ) : HasDerivAt (Q2 l) (6 * φ / l ^ 2) φ := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * φ) φ := by simpa using hasDerivAt_pow 2 φ
  refine (((h2.const_mul 3).div_const (l ^ 2)).const_add (-2)).congr_deriv ?_
  ring

theorem Uv_phi (c v l ρ X φ : ℝ) : HasDerivAt (fun s => Uv c v l ρ X s)
    ((-(2 * φ) + φ ^ 3 / l ^ 2) * JR c v m1 ρ X + ρ * (6 * φ / l ^ 2 * JR c v (mt v) ρ X)) φ := by
  refine ((((Q0_d l φ).mul_const (JR c v m1 ρ X)).const_add (JR c v m0 ρ X)).add
    (((Q2_d l φ).mul_const (JR c v (mt v) ρ X)).const_mul ρ)).add_const _

theorem Uv_phi2 (c v l ρ X φ : ℝ) : HasDerivAt
    (fun φ => (-(2 * φ) + φ ^ 3 / l ^ 2) * JR c v m1 ρ X + ρ * (6 * φ / l ^ 2 * JR c v (mt v) ρ X))
    (Q2 l φ * JR c v m1 ρ X + ρ * (6 / l ^ 2 * JR c v (mt v) ρ X)) φ := by
  refine (((Q0_dd l φ).mul_const _).add
    (((((hasDerivAt_id' φ).const_mul 6).div_const (l ^ 2)).mul_const _).const_mul ρ)).congr_deriv ?_
  ring

/-- XV.13 の部品：量子補正つきの U は、重みの式を厳密にみたす -/
theorem quantum_weight (c hb l ρ φ : ℝ) {X : ℝ} (hX : 0 < X) :
    EntropyPole.WeightEq ((c - 24) * hb / (24 * Real.pi)) hb (Uq c hb l) ρ X φ := by
  have hpi := Real.pi_ne_zero
  obtain ⟨v, hv⟩ : ∃ v, v = hb / (2 * Real.pi) := ⟨_, rfl⟩
  have e1 : (fun y => deriv (fun s => Uv c v l s y φ) ρ) =ᶠ[𝓝 X] fun y => Ur c v l ρ y φ :=
    (eventually_gt_nhds hX).mono fun y hy => (Uv_rho c v l ρ φ hy).deriv
  have e2 : (fun p => deriv (fun s => Uv c v l ρ X s) p) = fun φ =>
      (-(2 * φ) + φ ^ 3 / l ^ 2) * JR c v m1 ρ X + ρ * (6 * φ / l ^ 2 * JR c v (mt v) ρ X) :=
    funext fun p => (Uv_phi c v l ρ X p).deriv
  have c1 : hb / (4 * Real.pi) = v / 2 := by rw [hv]; ring
  have c2 : (c - 24) * hb / (24 * Real.pi) = (c - 24) / 12 * v := by rw [hv]; ring
  unfold EntropyPole.WeightEq Uq
  rw [← hv, c1, c2, e1.deriv_eq, e2, (Uv_rho c v l ρ φ hX).deriv, (Uv_X c v l ρ φ hX).deriv, (Ur_X c v l ρ φ hX).deriv,
    (Uv_phi2 c v l ρ X φ).deriv]
  have a0 := relR_a c v ρ hX adm0
  have a1 := relR_a c v ρ hX adm1
  have a2 := relR_a c v ρ hX (admt v)
  have a3 := relR_a c v ρ hX (admtt v)
  have t1 : JR c v (mt v) ρ X = v * JR c v (fun y => bb y * mt v y) ρ X + v / 2 * JR c v m1 ρ X := relR_t c v ρ hX adm1
  have t2 : JR c v (mtt v) ρ X = v * JR c v (fun y => bb y * mtt v y) ρ X + v / 2 * JR c v (mt v) ρ X :=
    relR_t c v ρ hX (admt v)
  unfold Ur Uv
  linear_combination a0 + Q0 l φ * a1 + ρ * Q2 l φ * a2 + ρ ^ 2 * (3 / l ^ 2) * a3 + Q2 l φ * t1
    + ρ * (6 / l ^ 2) * t2

/-! ### 古典極限 -/

theorem K_ne : K ≠ 0 := by
  have h1 : 0 < (1 + I : ℂ).re := by simp
  have e : K = (Real.pi / (1 + I : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [← integral_gaussian_complex h1]
    unfold K bb
    congr 1
    funext y
    rw [neg_mul]
  rw [e]
  intro h
  rw [cpow_eq_zero_iff] at h
  exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (fun h0 => by rw [h0] at h1; simp at h1) h.1

theorem aa00 (y : ℝ) : aa 0 0 y = 2 := by unfold aa; simp

theorem J00_const (z : ℂ) (ρ : ℝ) {X : ℝ} (hX : 0 < X) :
    J 0 0 (fun _ => z) ρ X = z * cexp (2 * ρ) * K * (((√X)⁻¹ : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt hX.le
  have e : ∀ y : ℝ, z * ker 0 0 ρ X y = z * cexp (2 * ρ) * cexp (-bb (√X * y)) := fun y => by
    unfold ker
    rw [aa00]
    have : bb (√X * y) = bb y * X := by
      unfold bb
      have h : ((√X : ℝ) : ℂ) ^ 2 = (X : ℂ) := by exact_mod_cast hs
      push_cast
      linear_combination (1 + I) * (y : ℂ) ^ 2 * h
    rw [this, sub_eq_add_neg, Complex.exp_add]
    ring
  have hc : ∫ x : ℝ, cexp (-bb (√X * x)) = |(√X)⁻¹| • ∫ y : ℝ, cexp (-bb y) :=
    Measure.integral_comp_mul_left (fun y : ℝ => cexp (-bb y)) (√X)
  unfold J
  rw [integral_congr_ae (Eventually.of_forall e), integral_mul_left, hc,
    _root_.abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg X)), real_smul]
  unfold K
  ring

theorem inv_sqrt_d {X : ℝ} (hX : 0 < X) : HasDerivAt (fun x => (√x)⁻¹) (-((√X)⁻¹ / (2 * X))) X := by
  have hs := Real.sq_sqrt hX.le
  have h0 : √X ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  refine ((Real.hasDerivAt_sqrt hX.ne').inv h0).congr_deriv ?_
  rw [hs]
  field_simp
  ring

theorem J00_b (z : ℂ) (ρ : ℝ) {X : ℝ} (hX : 0 < X) :
    J 0 0 (fun y => bb y * z) ρ X = z * cexp (2 * ρ) * K * (((√X)⁻¹ / (2 * X) : ℝ) : ℂ) := by
  have h1 := J_X 0 0 ρ hX (adm_const z)
  have h2 := ((inv_sqrt_d hX).ofReal_comp).const_mul (z * cexp (2 * ρ) * K)
  have h3 : (fun s => J 0 0 (fun _ => z) ρ s) =ᶠ[𝓝 X] fun s => z * cexp (2 * ρ) * K * (((√s)⁻¹ : ℝ) : ℂ) :=
    (eventually_gt_nhds hX).mono fun s hs => J00_const z ρ hs
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [ofReal_neg, mul_neg] at h4
  exact neg_injective h4

theorem qq_lim (y : ℝ) : Tendsto (fun v : ℝ => qq v y) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun v : ℝ => (1 - (v : ℂ) * bb y)⁻¹) (𝓝 0) (𝓝 ((1 - ((0 : ℝ) : ℂ) * bb y)⁻¹)) :=
    ((tendsto_const_nhds.sub ((continuous_ofReal.tendsto 0).mul tendsto_const_nhds)).inv₀ (one_sub_ne y))
  simp only [ofReal_zero, zero_mul, sub_zero, inv_one] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem J_lim (c ρ : ℝ) {X : ℝ} (hX : 0 < X) {m n0 : ℝ → ℂ} (hm : Adm m) (n : ℝ → ℝ → ℂ) (hn : ∀ v, Continuous (n v))
    (hb : ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ y, ‖n v y‖ ≤ ‖m y‖) (hl : ∀ y, Tendsto (fun v => n v y) (𝓝[>] 0) (𝓝 (n0 y))) :
    Tendsto (fun v => J c v (n v) ρ X) (𝓝[>] 0) (𝓝 (J 0 0 n0 ρ X)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => Real.exp ((2 + |c|) * |ρ|) * (‖m y‖ * Real.exp (-X * y ^ 2)))
    (Eventually.of_forall fun v => ((hn v).mul (ker_cont c v ρ X)).aestronglyMeasurable) ?_ ((hm.2 X hX).const_mul _)
    (Eventually.of_forall fun y => ?_)
  · filter_upwards [Ioo_mem_nhdsGT_of_mem (show (0 : ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl, one_pos⟩)] with v hv
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    calc _ ≤ ‖m y‖ * (Real.exp ((2 + |c|) * |ρ|) * Real.exp (-X * y ^ 2)) :=
          mul_le_mul (hb v hv y) (ker_norm c v ρ X y) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  · refine (hl y).mul ?_
    have ha : Tendsto (fun v => aa c v y) (𝓝[>] 0) (𝓝 (aa 0 0 y)) := by
      rw [aa00]
      have := (((qq_lim y).sub_const 1).const_mul ((c : ℂ) / 12)).const_add 2
      simpa [aa] using this
    exact (Complex.continuous_exp.tendsto _).comp ((ha.mul_const _).sub_const _)

theorem tt_lim (y : ℝ) : Tendsto (fun v : ℝ => tt v y) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => (v : ℂ) / 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_ofReal.tendsto 0).div_const (2 : ℂ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  simpa [tt] using h1.mul (qq_lim y)

theorem tt_le_one {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) : ‖tt v y‖ ≤ 1 :=
  (tt_norm v y).trans (by rw [abs_of_pos hv.1]; exact hv.2.le)

theorem J00_zero (ρ X : ℝ) : J 0 0 (fun _ => 0) ρ X = 0 := by unfold J; simp

/-- 古典の U と同じ値 -/
theorem classical_value (l ρ φ : ℝ) (hl : l ≠ 0) {X : ℝ} (hX : 0 < X) :
    (J 0 0 m0 ρ X).re + Q0 l φ * (J 0 0 m1 ρ X).re = FreeField.Upot l ρ X (φ / (√2 * l)) := by
  have hk : ka * K = ((1 / (2 * √2) : ℝ) : ℂ) := by unfold ka; exact div_mul_cancel₀ _ K_ne
  have h2 : √2 ≠ 0 := by positivity
  have hsX : √X ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  have hX0 := hX.ne'
  have e0 : J 0 0 m0 ρ X = ((-(1 / (2 * √2)) * Real.exp (2 * ρ) * (√X)⁻¹ : ℝ) : ℂ) := by
    have h := J00_const (-ka) ρ hX
    unfold m0
    rw [h]
    push_cast at hk ⊢
    linear_combination (-(cexp (2 * ρ)) * (((√X : ℝ) : ℂ))⁻¹) * hk
  have e1 : J 0 0 m1 ρ X = ((1 / (2 * √2) * Real.exp (2 * ρ) * ((√X)⁻¹ / (2 * X)) : ℝ) : ℂ) := by
    have h := J00_b ka ρ hX
    unfold m1
    rw [h]
    push_cast at hk ⊢
    linear_combination (cexp (2 * ρ) * ((((√X : ℝ) : ℂ))⁻¹ / (2 * X))) * hk
  have hW : l ^ 2 * (1 - (φ / (√2 * l)) ^ 2) ^ 2 = Q0 l φ := by
    have h2s : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, h2s]
    unfold Q0
    field_simp
    ring
  rw [e0, e1, ofReal_re, ofReal_re]
  unfold FreeField.Upot
  rw [hW, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

/-- XV.13 の部品：ħ → 0 で、もとの相互作用 U に戻る（φ = √2ℓW） -/
theorem classical_limit (c l ρ φ : ℝ) (hl : l ≠ 0) {X : ℝ} (hX : 0 < X) :
    Tendsto (fun hb => Uq c hb l ρ X φ) (𝓝[>] 0) (𝓝 (FreeField.Upot l ρ X (φ / (√2 * l)))) := by
  have r : ∀ {f : ℝ → ℂ} {z : ℂ}, Tendsto f (𝓝[>] 0) (𝓝 z) → Tendsto (fun v => (f v).re) (𝓝[>] 0) (𝓝 z.re) :=
    fun h => (continuous_re.tendsto _).comp h
  have l0 := r (J_lim c ρ hX adm0 (fun _ => m0) (fun _ => adm0.1) (fun _ _ _ => le_rfl) (fun _ => tendsto_const_nhds))
  have l1 := r (J_lim c ρ hX adm1 (fun _ => m1) (fun _ => adm1.1) (fun _ _ _ => le_rfl) (fun _ => tendsto_const_nhds))
  have b1 : ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ y, ‖mt v y‖ ≤ ‖m1 y‖ := fun v hv y => by
    unfold mt
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (tt_le_one hv y)
  have b2 : ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ y, ‖mtt v y‖ ≤ ‖m1 y‖ := fun v hv y => by
    unfold mtt
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tt_le_one hv y)).trans (b1 v hv y)
  have p1 : ∀ y, Tendsto (fun v => mt v y) (𝓝[>] 0) (𝓝 0) := fun y => by
    simpa [mt] using (tt_lim y).mul_const (m1 y)
  have p2 : ∀ y, Tendsto (fun v => mtt v y) (𝓝[>] 0) (𝓝 0) := fun y => by
    simpa [mtt] using (tt_lim y).mul (p1 y)
  have l2 := r (J_lim c ρ hX adm1 mt (fun v => (admt v).1) b1 (n0 := fun _ => 0) p1)
  have l3 := r (J_lim c ρ hX adm1 mtt (fun v => (admtt v).1) b2 (n0 := fun _ => 0) p2)
  rw [J00_zero, zero_re] at l2 l3
  have lv := ((l0.add (l1.const_mul (Q0 l φ))).add ((l2.const_mul (Q2 l φ)).const_mul ρ)).add
    ((l3.const_mul (3 / l ^ 2)).const_mul (ρ ^ 2))
  rw [mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, classical_value l ρ φ hl hX] at lv
  have hv : Tendsto (fun hb : ℝ => hb / (2 * Real.pi)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := ((continuous_id.div_const (2 * Real.pi)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with hb h
      have h' : 0 < hb := h
      show 0 < hb / (2 * Real.pi)
      positivity
  exact lv.comp hv

/-- 式に現れる微分は、すべて本当の微分である（X > 0） -/
theorem quantum_differentiable (c hb l ρ φ : ℝ) {X : ℝ} (hX : 0 < X) :
    DifferentiableAt ℝ (fun s => Uq c hb l s X φ) ρ ∧ DifferentiableAt ℝ (fun s => Uq c hb l ρ s φ) X ∧
    DifferentiableAt ℝ (fun s => Uq c hb l ρ X s) φ ∧
    DifferentiableAt ℝ (fun y => deriv (fun s => Uq c hb l s y φ) ρ) X ∧
    DifferentiableAt ℝ (fun p => deriv (fun s => Uq c hb l ρ X s) p) φ := by
  have e1 : (fun y => deriv (fun s => Uq c hb l s y φ) ρ) =ᶠ[𝓝 X] fun y => Ur c (hb / (2 * Real.pi)) l ρ y φ :=
    (eventually_gt_nhds hX).mono fun y hy => (Uv_rho c _ l ρ φ hy).deriv
  have e2 : (fun p => deriv (fun s => Uq c hb l ρ X s) p) = _ := funext fun p => (Uv_phi c (hb / (2 * Real.pi)) l ρ X p).deriv
  refine ⟨(Uv_rho c _ l ρ φ hX).differentiableAt, (Uv_X c _ l ρ φ hX).differentiableAt,
    (Uv_phi c _ l ρ X φ).differentiableAt, ?_, ?_⟩
  · exact e1.differentiableAt_iff.mpr (Ur_X c _ l ρ φ hX).differentiableAt
  · rw [e2]
    exact (Uv_phi2 c _ l ρ X φ).differentiableAt

/-- まとめ：物質が W だけ（c = 1）のとき、`Uq` は α = −23ħ/(24π) の重みの式をみたし、式の微分はすべて存在し、
    ħ → 0 で古典の U に戻る。解は一意ではない（ħ × 同じ式の解を足せるので、ħ の 1 次の項もこれだけでは決まらない） -/
theorem quantum_potential_headline (l : ℝ) (hl : l ≠ 0) :
    (∀ hb ρ X φ, 0 < X → EntropyPole.WeightEq (-(23 * hb / (24 * Real.pi))) hb (Uq 1 hb l) ρ X φ ∧
      DifferentiableAt ℝ (fun s => Uq 1 hb l s X φ) ρ ∧ DifferentiableAt ℝ (fun s => Uq 1 hb l ρ s φ) X ∧
      DifferentiableAt ℝ (fun s => Uq 1 hb l ρ X s) φ ∧
      DifferentiableAt ℝ (fun y => deriv (fun s => Uq 1 hb l s y φ) ρ) X ∧
      DifferentiableAt ℝ (fun p => deriv (fun s => Uq 1 hb l ρ X s) p) φ) ∧
    ∀ ρ X W, 0 < X → Tendsto (fun hb => Uq 1 hb l ρ X (√2 * l * W)) (𝓝[>] 0) (𝓝 (FreeField.Upot l ρ X W)) := by
  refine ⟨fun hb ρ X φ hX => ⟨?_, quantum_differentiable 1 hb l ρ φ hX⟩, fun ρ X W hX => ?_⟩
  · have := quantum_weight 1 hb l ρ φ hX
    rwa [show (1 - 24) * hb / (24 * Real.pi) = -(23 * hb / (24 * Real.pi)) by ring] at this
  · have := classical_limit 1 l ρ (√2 * l * W) hl hX
    have h2 : √2 * l ≠ 0 := mul_ne_zero (by positivity) hl
    rwa [mul_div_cancel_left₀ W h2] at this

end CFT.QPot
