/-
  XV.8 (b) の量子の部分：互いに可換な一次の拘束を位置の演算子 x₁, x₂, x₃ とする表現での、Dirac の手続き。

  * 試験関数 𝒟 = C_c^∞(ℝ³; ℂ)。拘束の演算子は x_i を掛ける演算子。
  * 物理の状態：𝒟 の上の線形汎関数 T で、すべての i, φ について T(x_i φ) = 0。連続性は仮定しない。
    結論：T(φ) = c·φ(0)。つまり T は δ³ の定数倍（`physical_state_unique`）。
  * 群平均の内積 ∫_{ℝ³}d³λ ⟨φ, e^{iλ·x}ψ⟩ = (2π)³ conj φ(0) ψ(0)。階数 1、正値（`group_average`）。
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MeasureTheory Set Metric
open scoped FourierTransform

namespace CFT.PhysState -- 再

/-- ℝ³（定義） -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- 何回でも微分できる（定義） -/
def Sm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop :=
  ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) f

/-! ### 1. Hadamard の補題 -/

/-- ∫₀¹ t^k f(tx) dt（定義） -/
noncomputable def radI {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (x : E) : F := ∫ t in (0 : ℝ)..1, t ^ k • f (t • x)

theorem Sm.fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Sm f) : Sm (fderiv ℝ f) := fun n => by
  have h := hf (n + 1)
  push_cast at h
  exact (contDiff_succ_iff_fderiv.1 h).2.2

/-- 補題（重）：積分の下での微分 -/
theorem radI_hasFDerivAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} (hf : Sm f) (k : ℕ) (x : E) :
    HasFDerivAt (radI k f) (radI (k + 1) (_root_.fderiv ℝ f) x) x := by
  have cf : Continuous f := (hf 0).continuous
  have cd : Continuous (_root_.fderiv ℝ f) := (hf.fderiv 0).continuous
  have dd : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (‖x‖ + 1)).exists_bound_of_continuousOn cd.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun y t => t ^ k • f (t • y)) (F' := fun y t => t ^ (k + 1) • _root_.fderiv ℝ f (t • y))
    (bound := fun _ => C) one_pos ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun t ht y hy => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      have h1 := norm_sub_norm_le y x
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have h2 : t • y ∈ closedBall (0 : E) (‖x‖ + 1) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
        _ ≤ _ := by rw [one_mul]; exact hy'
    have h3 := hC _ h2
    have h4 : |t ^ (k + 1)| ≤ 1 := by
      rw [abs_of_pos (pow_pos ht.1 _)]
      exact pow_le_one₀ ht.1.le ht.2
    show ‖t ^ (k + 1) • _root_.fderiv ℝ f (t • y)‖ ≤ C
    refine (norm_smul_le (t ^ (k + 1)) (_root_.fderiv ℝ f (t • y))).trans ?_
    rw [Real.norm_eq_abs]
    calc |t ^ (k + 1)| * ‖_root_.fderiv ℝ f (t • y)‖ ≤ 1 * ‖_root_.fderiv ℝ f (t • y)‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ C := by rw [one_mul]; exact h3
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ y _ => ?_
    have h1 : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).const_smul t
    have h2 := ((dd (t • y)).hasFDerivAt.comp y h1).const_smul (t ^ k)
    refine h2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, _root_.map_smul,
      smul_smul, pow_succ]

/-- 補題（重）：`radI` は何回でも微分できる -/
theorem radI_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}, Sm f →
      ∀ k : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (radI k f) := by
  induction n with
  | zero =>
    intro F _ _ _ f hf k
    have h : Continuous (radI k f) := continuous_iff_continuousAt.2 fun x => (radI_hasFDerivAt hf k x).continuousAt
    exact_mod_cast contDiff_zero.2 h
  | succ n ih =>
    intro F _ _ _ f hf k
    push_cast
    have e : _root_.fderiv ℝ (radI k f) = radI (k + 1) (_root_.fderiv ℝ f) := funext fun x => (radI_hasFDerivAt hf k x).fderiv
    refine contDiff_succ_iff_fderiv.2 ⟨fun x => (radI_hasFDerivAt hf k x).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by exact_mod_cast WithTop.coe_ne_top)
    · rw [e]
      exact ih hf.fderiv (k + 1)

/-- Hadamard の補題（定理・重）：f(0) = 0 なら f(x) = (∫₀¹ f′(tx)dt)(x) -/
theorem hadamard {f : E3 → ℂ} (hf : Sm f) (h0 : f 0 = 0) (x : E3) : f x = radI 0 (_root_.fderiv ℝ f) x x := by
  have dd : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
  have cd : Continuous (_root_.fderiv ℝ f) := (hf.fderiv 0).continuous
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (t • x)) (_root_.fderiv ℝ f (t • x) x) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t • x) ((1 : ℝ) • x) t := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at h1
    exact (dd (t • x)).hasFDerivAt.comp_hasDerivAt t h1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [one_smul, zero_smul, h0, sub_zero] at h2
  rw [← h2]
  unfold radI
  rw [ContinuousLinearMap.intervalIntegral_apply (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show _ = (t ^ 0 • _root_.fderiv ℝ f (t • x)) x
  rw [pow_zero, one_smul]

/-! ### 2. 試験関数と拘束 -/

/-- 試験関数の空間 𝒟 = C_c^∞(ℝ³; ℂ)（定義） -/
noncomputable def D3 : Submodule ℂ (E3 → ℂ) where
  carrier := {f | Sm f ∧ HasCompactSupport f}
  zero_mem' := ⟨fun _ => contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨fun n => (hf.1 n).add (hg.1 n), hf.2.add hg.2⟩
  smul_mem' := fun c f hf => ⟨fun n => (contDiff_const (c := c)).mul (hf.1 n), HasCompactSupport.mul_left (f := fun _ => c) hf.2⟩

theorem coord_smooth (i : Fin 3) : Sm fun x : E3 => ((x i : ℝ) : ℂ) := fun _ =>
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- 拘束の演算子 x_i（定義） -/
noncomputable def mulX (i : Fin 3) : D3 →ₗ[ℂ] D3 where
  toFun f := ⟨fun x => ((x i : ℝ) : ℂ) * f.1 x, fun n => (coord_smooth i n).mul (f.2.1 n), f.2.2.mul_left⟩
  map_add' f g := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun x => by
    show ((x i : ℝ) : ℂ) * (c * f.1 x) = c * (((x i : ℝ) : ℂ) * f.1 x)
    ring)

/-- 共役な演算子 −iħ∂_i（定義） -/
noncomputable def momD (h : ℝ) (i : Fin 3) : D3 →ₗ[ℂ] D3 where
  toFun f := ⟨fun x => -(Complex.I * h) * _root_.fderiv ℝ f.1 x (EuclideanSpace.single i 1),
    fun n => contDiff_const.mul ((f.2.1.fderiv n).clm_apply contDiff_const),
    ((f.2.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) rfl).mul_left⟩
  map_add' f g := Subtype.ext (funext fun x => by
    have hf := (f.2.1 1).differentiable (by norm_num) x
    have hg := (g.2.1 1).differentiable (by norm_num) x
    show -(Complex.I * h) * _root_.fderiv ℝ (fun y => f.1 y + g.1 y) x _ = _ + _
    rw [fderiv_add hf hg, ContinuousLinearMap.add_apply, mul_add])
  map_smul' c f := Subtype.ext (funext fun x => by
    have hf := (f.2.1 1).differentiable (by norm_num) x
    show -(Complex.I * h) * _root_.fderiv ℝ (fun y => c • f.1 y) x _ = c * (-(Complex.I * h) * _root_.fderiv ℝ f.1 x _)
    rw [fderiv_const_smul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring)

/-- 正準交換関係（定理・中）：[x_i, −iħ∂_j] = iħδ_ij、[x_i, x_j] = 0 -/
theorem ccr (h : ℝ) (i j : Fin 3) (f : D3) :
    mulX i (momD h j f) - momD h j (mulX i f) = (Complex.I * h * if i = j then 1 else 0) • f ∧
    mulX i (mulX j f) = mulX j (mulX i f) := by
  constructor
  · refine Subtype.ext (funext fun x => ?_)
    have hf := (f.2.1 1).differentiable (by norm_num) x
    have hc : HasFDerivAt (fun x : E3 => ((x i : ℝ) : ℂ)) (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).hasFDerivAt
    show ((x i : ℝ) : ℂ) * (-(Complex.I * h) * _root_.fderiv ℝ f.1 x (EuclideanSpace.single j 1))
      - -(Complex.I * h) * _root_.fderiv ℝ (fun x : E3 => ((x i : ℝ) : ℂ) * f.1 x) x (EuclideanSpace.single j 1)
      = (Complex.I * h * if i = j then 1 else 0) * f.1 x
    rw [(hc.mul hf.hasFDerivAt).fderiv]
    have e : (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
      show (EuclideanSpace.single j (1 : ℝ)) i = _
      rw [EuclideanSpace.single_apply]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e,
      Complex.ofRealCLM_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · refine Subtype.ext (funext fun x => ?_)
    show ((x i : ℝ) : ℂ) * (((x j : ℝ) : ℂ) * f.1 x) = ((x j : ℝ) : ℂ) * (((x i : ℝ) : ℂ) * f.1 x)
    ring

/-- 補題（中）：コンパクトな台の上で 1 になる試験関数 -/
theorem cutoff (f : E3 → ℂ) (hf : HasCompactSupport f) :
    ∃ χ : E3 → ℂ, Sm χ ∧ HasCompactSupport χ ∧ χ 0 = 1 ∧ ∀ x, χ x * f x = f x := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E3)
  let b : ContDiffBump (0 : E3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun x => ((b x : ℝ) : ℂ), fun n => Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero, ?_, fun x => ?_⟩
  · show ((b 0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (mem_closedBall_self (by positivity)), Complex.ofReal_one]
  · by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have h1 := hR (subset_tsupport f hx)
      have h2 : x ∈ closedBall (0 : E3) (|R| + 1) :=
        closedBall_subset_closedBall (by linarith [le_abs_self R]) h1
      show ((b x : ℝ) : ℂ) * f x = f x
      rw [b.one_of_mem_closedBall h2, Complex.ofReal_one, one_mul]

/-- 定理（重）：0 で消える試験関数は x₁, x₂, x₃ の倍の和 -/
theorem vanish_decomp (f : D3) (h0 : f.1 0 = 0) : ∃ g : Fin 3 → D3, f = ∑ i, mulX i (g i) := by
  obtain ⟨χ, h1, h2, -, h4⟩ := cutoff f.1 f.2.2
  refine ⟨fun i => ⟨fun x => χ x * radI 0 (_root_.fderiv ℝ f.1) x (EuclideanSpace.single i 1),
    fun n => (h1 n).mul ((radI_smooth n f.2.1.fderiv 0).clm_apply contDiff_const), h2.mul_right⟩, ?_⟩
  refine Subtype.ext (funext fun x => ?_)
  rw [← h4 x, hadamard f.2.1 h0 x]
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    refine PiLp.ext fun j => ?_
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [EuclideanSpace.single_apply]
  have e : radI 0 (_root_.fderiv ℝ f.1) x x
      = ∑ i, ((x i : ℝ) : ℂ) * radI 0 (_root_.fderiv ℝ f.1) x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hx, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hx, _root_.map_smul, Complex.real_smul]
  rw [e, Fin.sum_univ_three, Fin.sum_univ_three]
  show _ = ((x 0 : ℝ) : ℂ) * (χ x * _) + ((x 1 : ℝ) : ℂ) * (χ x * _) + ((x 2 : ℝ) : ℂ) * (χ x * _)
  ring

/-- 物理の状態は一つ（定理・重）：𝒟 の上の線形汎関数 T が、三つの拘束 T∘x_i = 0 をみたす ⇔ T = c·δ³。
    δ³ は 0 でないので、物理の状態の空間はちょうど 1 次元。T の連続性は仮定しない -/
theorem physical_state_unique :
    (∀ T : D3 →ₗ[ℂ] ℂ, (∀ i f, T (mulX i f) = 0) ↔ ∃ c : ℂ, ∀ f, T f = c * f.1 0) ∧
    ∃ e : D3, e.1 0 = 1 := by
  obtain ⟨χ, h1, h2, h3, -⟩ := cutoff (fun _ => 0) HasCompactSupport.zero
  refine ⟨fun T => ⟨fun h => ⟨T ⟨χ, h1, h2⟩, fun f => ?_⟩, ?_⟩, ⟨χ, h1, h2⟩, h3⟩
  · obtain ⟨g, hg⟩ := vanish_decomp (f - f.1 0 • ⟨χ, h1, h2⟩) (by
      show f.1 0 - f.1 0 * χ 0 = 0
      rw [h3, mul_one, sub_self])
    have k : T (f - f.1 0 • ⟨χ, h1, h2⟩) = 0 := by
      rw [hg, _root_.map_sum]
      exact Finset.sum_eq_zero fun i _ => h i _
    rw [_root_.map_sub, _root_.map_smul, sub_eq_zero, smul_eq_mul] at k
    rw [k, mul_comm]
  · rintro ⟨c, hc⟩ i f
    rw [hc]
    show c * ((((0 : E3) i : ℝ) : ℂ) * f.1 0) = 0
    simp

/-! ### 3. 群平均の内積 -/

/-- 補題（中）：試験関数は急減少関数 -/
noncomputable def toS (f : D3) : SchwartzMap E3 ℂ where
  toFun := f.1
  smooth' := contDiff_infty.2 f.2.1
  decay' k n := by
    have hc : Continuous fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f.1 x‖ :=
      (continuous_norm.pow k).mul ((f.2.1 n).continuous_iteratedFDeriv le_rfl).norm
    have hs : HasCompactSupport fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f.1 x‖ :=
      ((f.2.2.iteratedFDeriv (𝕜 := ℝ) n).norm).mul_left
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun x => (Real.le_norm_self _).trans (hC x)⟩

/-- 積 conj φ · ψ（定義） -/
noncomputable def cmul (f g : D3) : D3 :=
  ⟨fun x => (starRingEnd ℂ) (f.1 x) * g.1 x, fun n => (Complex.conjCLE.contDiff.comp (f.2.1 n)).mul (g.2.1 n), g.2.2.mul_left⟩

/-- ⟨φ, e^{iλ·x}ψ⟩ = ∫ conj φ(x) e^{iλ·x} ψ(x) dx（定義） -/
noncomputable def matEl (f g : D3) (k : E3) : ℂ :=
  ∫ x : E3, (starRingEnd ℂ) (f.1 x) * (Complex.exp (((inner k x : ℝ) : ℂ) * Complex.I) * g.1 x)

/-- 群平均（定理・重）：λ ↦ ⟨φ, e^{iλ·x}ψ⟩ は可積分で、∫_{ℝ³}d³λ ⟨φ, e^{iλ·x}ψ⟩ = (2π)³ conj φ(0) ψ(0) -/
theorem group_average (f g : D3) :
    Integrable (matEl f g) ∧ ∫ k : E3, matEl f g k = (((2 * Real.pi) ^ 3 : ℝ) : ℂ) * ((starRingEnd ℂ) (f.1 0) * g.1 0) := by
  let u : SchwartzMap E3 ℂ := toS (cmul f g)
  have hF : ∀ w : E3, matEl f g ((-(2 * Real.pi)) • w) = 𝓕 (cmul f g).1 w := by
    intro w
    unfold matEl
    rw [Real.fourierIntegral_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (starRingEnd ℂ) (f.1 x) * (Complex.exp (((inner ((-(2 * Real.pi)) • w) x : ℝ) : ℂ) * Complex.I) * g.1 x)
      = Complex.exp (((-2 * Real.pi * inner x w : ℝ) : ℂ) * Complex.I) • ((starRingEnd ℂ) (f.1 x) * g.1 x)
    rw [real_inner_smul_left, real_inner_comm, smul_eq_mul, show -(2 * Real.pi) * (inner x w : ℝ) = -2 * Real.pi * inner x w by ring]
    ring
  have iu : Integrable (cmul f g).1 := u.integrable
  have iF : Integrable (𝓕 (cmul f g).1) := (SchwartzMap.fourierTransformCLM ℂ u).integrable
  have cu : Continuous (cmul f g).1 := ((cmul f g).2.1 0).continuous
  have hne : (-(2 * Real.pi)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hcomp : (fun w => matEl f g ((-(2 * Real.pi)) • w)) = 𝓕 (cmul f g).1 := funext hF
  have im : Integrable (matEl f g) := by
    refine (integrable_comp_smul_iff volume (matEl f g) hne).1 ?_
    rw [hcomp]
    exact iF
  refine ⟨im, ?_⟩
  have h1 := Measure.integral_comp_smul (volume : Measure E3) (matEl f g) (-(2 * Real.pi))
  rw [hcomp] at h1
  have h2 : ∫ w : E3, 𝓕 (cmul f g).1 w = (cmul f g).1 0 := by
    have h3 := congrFun (cu.fourier_inversion iu iF) 0
    rw [Real.fourierIntegralInv_eq'] at h3
    rw [← h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show 𝓕 (cmul f g).1 w = Complex.exp (((2 * Real.pi * inner w 0 : ℝ) : ℂ) * Complex.I) • 𝓕 (cmul f g).1 w
    rw [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have h4 : |((-(2 * Real.pi)) ^ Module.finrank ℝ E3)⁻¹| = ((2 * Real.pi) ^ 3)⁻¹ := by
    rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_of_pos (by positivity)]
  rw [h2, h4] at h1
  have hp : (((2 * Real.pi) ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h5 : (cmul f g).1 0 = (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * ∫ k : E3, matEl f g k := by
    rw [h1, Complex.real_smul, Complex.ofReal_inv]
  have h6 : (starRingEnd ℂ) (f.1 0) * g.1 0 = (cmul f g).1 0 := rfl
  rw [h6, h5, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- 群平均の内積の階数は 1、正値（定理・中）：⟨φ, φ⟩_phys = (2π)³|φ(0)|² ≥ 0、0 になるのは φ(0) = 0 のときだけ -/
theorem group_average_pos (f : D3) :
    ∫ k : E3, matEl f f k = (((2 * Real.pi) ^ 3 * Complex.normSq (f.1 0) : ℝ) : ℂ) ∧
    (∫ k : E3, matEl f f k = 0 ↔ f.1 0 = 0) := by
  have h : ∫ k : E3, matEl f f k = (((2 * Real.pi) ^ 3 * Complex.normSq (f.1 0) : ℝ) : ℂ) := by
    rw [(group_average f f).2, Complex.ofReal_mul, mul_comm ((starRingEnd ℂ) (f.1 0)), Complex.mul_conj]
  refine ⟨h, ?_⟩
  rw [h, Complex.ofReal_eq_zero, mul_eq_zero, Complex.normSq_eq_zero]
  exact or_iff_right (by positivity)

end CFT.PhysState
