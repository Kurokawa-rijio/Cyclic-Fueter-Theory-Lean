/-
  楕円体の変形（k = 2）の二次の係数が方向を選ばないこと（X.10-B）。

  * 山辺の汎関数と宇宙項つきの作用は、球面の回転で不変（`yamabe_rot`・`ehLam_rot`）
  * 二次形式の積の積分 ∫⟨x,Ax⟩⟨x,A′x⟩dσ は A ↦ RARᵀ で不変（`hess_invariant`）
  * 対称性だけからの理由：対称でトレースのない行列の上の、SO(N) で不変な双線形形式 B は、
    対角の上で B(A,A) = c·tr(A²) の形に限る（`so_invariant_form`）
  * 定数の値：∫⟨x,Ax⟩²dσ = 2 tr(A²)·Vol/(N(N+2))（`sint_quad_sq`、発散定理から）
-/
import CFT.Unification.SphereDivergence
import CFT.Unification.SphereHarmonics
import CFT.Unification.SphereYamabe
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace CFT.SphereVar -- 二次の係数の等方性（X.10-B）。

open Finset MeasureTheory Metric

section rot

open scoped Pointwise

variable {N : ℕ}

/-- 補題（中）：等長変換との合成の微分 -/
theorem fderiv_comp_iso (R : V N ≃ₗᵢ[ℝ] V N) (w : V N → ℝ) (x v : V N) :
    fderiv ℝ (fun y => w (R y)) x v = fderiv ℝ w (R x) (R v) := by
  have h : fderiv ℝ (w ∘ R.toContinuousLinearEquiv) x
      = (fderiv ℝ w (R.toContinuousLinearEquiv x)).comp (R.toContinuousLinearEquiv : V N →L[ℝ] V N) :=
    R.toContinuousLinearEquiv.comp_right_fderiv
  exact congrArg (fun L : V N →L[ℝ] ℝ => L v) h

/-- 補題（中）：Σ_i (L(R e_i))² は R によらない -/
theorem sum_sq_iso (R : V N ≃ₗᵢ[ℝ] V N) (L : V N →L[ℝ] ℝ) : ∑ i, L (R (e i)) ^ 2 = ∑ i, L (e i) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : V N, ∀ y, L y = ip c y :=
    ⟨(InnerProductSpace.toDual ℝ (V N)).symm L, fun y => (InnerProductSpace.toDual_symm_apply).symm⟩
  have h1 : ∀ i, L (R (e i)) = (R.symm c) i := by
    intro i
    rw [hc, ← ip_e i (R.symm c)]
    unfold ip
    rw [real_inner_comm, ← R.inner_map_map (e i) (R.symm c), R.apply_symm_apply]
  have h2 : ∀ i, L (e i) = c i := by
    intro i
    rw [hc, ← ip_e i c]
    unfold ip
    rw [real_inner_comm]
  simp only [h1, h2, pow_two]
  rw [sum_sq, sum_sq, R.symm.norm_map]

/-- 定理（中）：|∇_S(w∘R)|²(x) = |∇_S w|²(Rx) -/
theorem gradSq_rot (R : V N ≃ₗᵢ[ℝ] V N) (w : V N → ℝ) (x : V N) :
    gradSq (fun y => w (R y)) x = gradSq w (R x) := by
  unfold gradSq
  simp only [fderiv_comp_iso]
  rw [sum_sq_iso]

/-- 定理（中）：山辺の汎関数の分子は回転で不変 -/
theorem yamNum_rot {n : ℕ} (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (w : V (n + 1) → ℝ) :
    yamNum n (fun y => w (R y)) = yamNum n w := by
  unfold yamNum
  simp only [gradSq_rot]
  exact sint_rot R fun x => ya n * gradSq w x + (n : ℝ) * ((n : ℝ) - 1) * w x ^ 2

/-- 定理（中）：体積は回転で不変 -/
theorem yamVol_rot {n : ℕ} (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (w : V (n + 1) → ℝ) :
    yamVol n (fun y => w (R y)) = yamVol n w := sint_rot R fun x => w x ^ yp n

/-- 定理（中）：規格化した山辺の汎関数は回転で不変 -/
theorem yamabe_rot {n : ℕ} (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (w : V (n + 1) → ℝ) :
    yamabe n (fun y => w (R y)) = yamabe n w := by
  unfold yamabe
  rw [yamNum_rot, yamVol_rot]

/-- 定理（中）：宇宙項つきの作用は回転で不変 -/
theorem ehLam_rot {n : ℕ} (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (w : V (n + 1) → ℝ) :
    ehLam n (fun y => w (R y)) = ehLam n w := by
  unfold ehLam
  rw [yamNum_rot, yamVol_rot]

/-- 定理（重）：0 でない斉次連続関数の二乗の積分は正 -/
theorem sint_sq_pos {k : ℕ} {f : V N → ℝ} (hc : Continuous f) (hh : ∀ (c : ℝ) (x : V N), f (c • x) = c ^ k * f x)
    {ω₀ : V N} (h1 : ‖ω₀‖ = 1) (h0 : f ω₀ ≠ 0) : 0 < sint fun x => f x ^ 2 := by
  have hcs : CS fun x => f x ^ 2 := CS.of (hc.pow 2)
  unfold sint
  rw [integral_pos_iff_support_of_nonneg (fun ω => sq_nonneg _) hcs.int]
  have hS : (Function.support fun ω : Sph N => f ω ^ 2) = {ω : Sph N | f ω ≠ 0} := by
    ext ω
    simp
  have ho : IsOpen {ω : Sph N | f ω ≠ 0} := (isOpen_ne_fun (CS.of hc) continuous_const)
  rw [hS]
  show 0 < (volume : Measure (V N)).toSphere {ω : Sph N | f ω ≠ 0}
  rw [Measure.toSphere_apply' _ ho.measurableSet]
  have hO : IsOpen (ball (0 : V N) 1 ∩ {x | f x ≠ 0}) := isOpen_ball.inter (isOpen_ne_fun hc continuous_const)
  have hne : (ball (0 : V N) 1 ∩ {x | f x ≠ 0}).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • ω₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      norm_num
    · show f ((1 / 2 : ℝ) • ω₀) ≠ 0
      rw [hh]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
  have hsub : ball (0 : V N) 1 ∩ {x | f x ≠ 0} ⊆
      (Set.Ioo (0 : ℝ) 1 • ((↑) '' {ω : Sph N | f ω ≠ 0} : Set (V N))) ∪ {0} := by
    rintro x ⟨hx1, hx2⟩
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      refine ⟨‖x‖, ⟨hn, mem_ball_zero_iff.mp hx1⟩, ‖x‖⁻¹ • x,
        ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr hu⟩, ?_, rfl⟩, ?_⟩
      · show f (‖x‖⁻¹ • x) ≠ 0
        rw [hh]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn.ne')) hx2
      · show ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : ω₀ = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at h1
      exact absurd h1 zero_ne_one
    · exact h
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hv : (volume : Measure (V N)) (Set.Ioo (0 : ℝ) 1 • ((↑) '' {ω : Sph N | f ω ≠ 0} : Set (V N))) ≠ 0 := by
    intro hz
    have h2 := (measure_mono hsub).trans (measure_union_le (μ := (volume : Measure (V N))) _ _)
    rw [hz, measure_singleton, add_zero] at h2
    exact (hO.measure_pos volume hne).ne' (le_antisymm h2 (zero_le _))
  rw [finrank_euclideanSpace, Fintype.card_fin]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') hv)

end rot

section quadratic

variable {N : ℕ}

/-- 補題（軽）：対称な行列の双線形形式は対称 -/
theorem bil_symm {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = A) (u v : V N) : bil A u v = bil A v u := by
  rw [bil_apply, bil_apply, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : A j i = A i j := congrFun (congrFun hA i) j
  rw [h]
  ring

/-- 補題（軽）：Σ_b x_b (Ax)_b = ⟨x, Ax⟩ -/
theorem sum_bil_row (A : Matrix (Fin N) (Fin N) ℝ) (x : V N) : ∑ b, x b * bil A (e b) x = quad A x := by
  have h := clm_sum ((bil A).flip x) x
  simp only [ContinuousLinearMap.flip_apply] at h
  rw [h, quad_eq]

/-- 定理（重）：∫ ⟨x, Mx⟩ dσ = tr M·Vol/N -/
theorem sint_quad (M : Matrix (Fin N) (Fin N) ℝ) : (N : ℝ) * sint (quad M) = M.trace * vol N := by
  have hd := sint_div (g := fun b y => bil M (e b) y) fun b => (bil M (e b)).contDiff
  have h : sint (fun x => M.trace * 1 - (N : ℝ) * quad M x) = 0 := by
    refine Eq.trans (sint_congr fun x _ => ?_) hd
    have hD : ∀ b w, fderiv ℝ (fun y => bil M (e b) y) x w = bil M (e b) w := fun b w => by
      have : fderiv ℝ (fun y => bil M (e b) y) x = bil M (e b) := (bil M (e b)).hasFDerivAt.fderiv
      rw [this]
    simp only [hD, bil_e]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_bil_row]
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    ring
  rw [sint_sub (CS.of continuous_const) (CS.of (continuous_const.mul (contDiff_quad M (m := 0)).continuous)),
    sint_cmul, sint_cmul] at h
  unfold vol
  linarith

/-- 行列の作用 x ↦ Rx（定義） -/
noncomputable def matMul (R : Matrix (Fin N) (Fin N) ℝ) (x : V N) : V N :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm (R.mulVec x)

/-- 補題（軽）：行列の作用の成分 -/
theorem matMul_apply (R : Matrix (Fin N) (Fin N) ℝ) (x : V N) (i : Fin N) : matMul R x i = ∑ j, R i j * x j := rfl

/-- 補題（軽）：二次形式を dotProduct で書く -/
theorem quad_dot (M : Matrix (Fin N) (Fin N) ℝ) (x : V N) :
    quad M x = dotProduct (x : Fin N → ℝ) (M.mulVec x) := by
  show ∑ i, ∑ j, M i j * (x i * x j) = ∑ i, x i * ∑ j, M i j * x j
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- 定理（中）：⟨Rx, M Rx⟩ = ⟨x, RᵀMR x⟩ -/
theorem quad_matMul (M R : Matrix (Fin N) (Fin N) ℝ) (x : V N) :
    quad M (matMul R x) = quad (R.transpose * M * R) x := by
  rw [quad_dot, quad_dot]
  show dotProduct (R.mulVec x) (M.mulVec (R.mulVec x)) = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (x : Fin N → ℝ),
    Matrix.vecMul_transpose]

/-- 補題（軽）：単位行列の二次形式は長さの二乗 -/
theorem quad_one (x : V N) : quad (1 : Matrix (Fin N) (Fin N) ℝ) x = ∑ i, x i * x i := by
  unfold quad
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply]

/-- 補題（中）：Σ_b ((Ax)_b)² = ⟨x, A²x⟩（A は対称） -/
theorem sum_row_sq {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = A) (x : V N) :
    ∑ b, bil A (e b) x * bil A (e b) x = quad (A * A) x := by
  have h1 : ∀ b, bil A (e b) x = matMul A x b := by
    intro b
    have h := clm_sum (bil A (e b)) x
    simp only [bil_e] at h
    rw [← h, matMul_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have h2 := quad_matMul 1 A x
  rw [quad_one, hA, Matrix.mul_one] at h2
  simp only [h1]
  exact h2

/-- 補題（中）：対称な行列の二次形式の微分 -/
theorem fderiv_quad {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = A) (x w : V N) :
    fderiv ℝ (quad A) x w = 2 * bil A w x := by
  rw [quad_eq, (hasFDerivAt_diag (bil A) x).fderiv]
  show bil A x w + bil A w x = _
  rw [bil_symm hA x w]
  ring

/-- 定理（重）：対称でトレースのない A で ∫⟨x,Ax⟩² dσ = 2 tr(A²)·Vol/(N(N+2)) -/
theorem sint_quad_sq {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = A) (ht : A.trace = 0) :
    (N : ℝ) * ((N : ℝ) + 2) * sint (fun x => quad A x ^ 2) = 2 * (A * A).trace * vol N := by
  have hq : ContDiff ℝ 1 (quad A) := contDiff_quad A
  have hd := sint_div (g := fun b y => bil A (e b) y * quad A y) fun b => ((bil A (e b)).contDiff).mul hq
  have h : sint (fun x => 2 * quad (A * A) x - ((N : ℝ) + 2) * quad A x ^ 2) = 0 := by
    refine Eq.trans (sint_congr fun x _ => ?_) hd
    have hD : ∀ b w, fderiv ℝ (fun y => bil A (e b) y * quad A y) x w
        = bil A (e b) x * (2 * bil A w x) + quad A x * bil A (e b) w := by
      intro b w
      have k := (bil A (e b)).hasFDerivAt (x := x) |>.mul ((hq.differentiable le_rfl) x).hasFDerivAt
      rw [k.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
        fderiv_quad hA, smul_eq_mul, smul_eq_mul]
    have hxx : bil A x x = quad A x := by rw [quad_eq]
    have hR : ∀ b, fderiv ℝ (fun y => bil A (e b) y * quad A y) x (e b)
          - ((N : ℝ) - 1) * (x b * (bil A (e b) x * quad A x))
          - x b * fderiv ℝ (fun y => bil A (e b) y * quad A y) x x
        = 2 * (bil A (e b) x * bil A (e b) x) + quad A x * A b b
          - ((N : ℝ) + 2) * quad A x * (x b * bil A (e b) x) := by
      intro b
      rw [hD, hD, bil_e, hxx]
      ring
    have ht' : ∑ b, A b b = 0 := ht
    rw [sum_congr rfl fun b _ => hR b, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_row_sq hA, sum_bil_row, ht']
    ring
  have hc : ∀ M : Matrix (Fin N) (Fin N) ℝ, Continuous (quad M) := fun M => (contDiff_quad M (m := 0)).continuous
  rw [sint_sub (CS.of (continuous_const.mul (hc _))) (CS.of (continuous_const.mul ((hc A).pow 2))),
    sint_cmul, sint_cmul] at h
  have h2 := sint_quad (A * A)
  linear_combination -(N : ℝ) * h + 2 * h2

/-- 直交行列の作用（等長な線形同値、定義） -/
noncomputable def isoMat {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.transpose * R = 1) : V N ≃ₗᵢ[ℝ] V N :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := matMul R
      map_add' := by
        intro x y
        ext i
        show ∑ j, R i j * (x j + y j) = ∑ j, R i j * x j + ∑ j, R i j * y j
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      map_smul' := by
        intro c x
        ext i
        show ∑ j, R i j * (c * x j) = c * ∑ j, R i j * x j
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      norm_map' := by
        intro x
        show ‖matMul R x‖ = ‖x‖
        have h : ‖matMul R x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← sum_sq, ← sum_sq, ← quad_one, ← quad_one, quad_matMul, Matrix.mul_one, hR]
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h } rfl

/-- 二次形式の積の積分（双線形形式、定義） -/
noncomputable def hessB (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
  have hc : ∀ M M' : Matrix (Fin N) (Fin N) ℝ, CS fun x => quad M x * quad M' x := fun M M' =>
    CS.of ((contDiff_quad M (m := 0)).continuous.mul (contDiff_quad M' (m := 0)).continuous)
  LinearMap.mk₂ ℝ (fun A A' => sint fun x => quad A x * quad A' x)
    (fun A B A' => by
      rw [← sint_add (hc _ _) (hc _ _)]
      refine sint_congr fun x _ => ?_
      rw [quad_add, Pi.add_apply]
      ring)
    (fun c A A' => by
      rw [smul_eq_mul, ← sint_cmul]
      refine sint_congr fun x _ => ?_
      rw [quad_smul, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun A B A' => by
      rw [← sint_add (hc _ _) (hc _ _)]
      refine sint_congr fun x _ => ?_
      rw [quad_add, Pi.add_apply]
      ring)
    (fun c A A' => by
      rw [smul_eq_mul, ← sint_cmul]
      refine sint_congr fun x _ => ?_
      rw [quad_smul, Pi.smul_apply, smul_eq_mul]
      ring)

/-- 補題（軽）：その値 -/
theorem hessB_apply (A A' : Matrix (Fin N) (Fin N) ℝ) : hessB N A A' = sint fun x => quad A x * quad A' x := rfl

/-- 定理（中）：二次形式の積の積分は A ↦ RARᵀ で不変 -/
theorem hess_invariant {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * R.transpose = 1) (A A' : Matrix (Fin N) (Fin N) ℝ) :
    hessB N (R * A * R.transpose) (R * A' * R.transpose) = hessB N A A' := by
  have hR' : R.transpose.transpose * R.transpose = 1 := by rw [Matrix.transpose_transpose, hR]
  have h : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (x : V N), quad (R * M * R.transpose) x = quad M (isoMat hR' x) := by
    intro M x
    have := quad_matMul M R.transpose x
    rw [Matrix.transpose_transpose] at this
    exact this.symm
  rw [hessB_apply, hessB_apply]
  simp only [h]
  exact sint_rot (isoMat hR') fun x => quad A x * quad A' x

end quadratic

section invariant

variable {N : ℕ}

/-- 補題（重）：直交行列 U は、対角行列への作用を変えずに行列式 1 の直交行列に取り替えられる -/
theorem fix_det (i₀ : Fin N) {U : Matrix (Fin N) (Fin N) ℝ} (hU : U * U.transpose = 1) :
    ∃ W : Matrix (Fin N) (Fin N) ℝ, W * W.transpose = 1 ∧ W.det = 1 ∧
      ∀ d : Fin N → ℝ, W * Matrix.diagonal d * W.transpose = U * Matrix.diagonal d * U.transpose := by
  have hdet : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  set s : Fin N → ℝ := fun i => if i = i₀ then U.det else 1 with hs
  have hss : ∀ i, s i * s i = 1 := by
    intro i
    simp only [hs]
    split_ifs
    · exact hdet
    · exact one_mul 1
  have key : ∀ d : Fin N → ℝ, U * Matrix.diagonal s * Matrix.diagonal d * (U * Matrix.diagonal s).transpose
      = U * Matrix.diagonal d * U.transpose := by
    intro d
    have h1 : Matrix.diagonal s * Matrix.diagonal d * Matrix.diagonal s = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      show s i * d i * s i = d i
      calc s i * d i * s i = d i * (s i * s i) := by ring
        _ = d i := by rw [hss i, mul_one]
    calc U * Matrix.diagonal s * Matrix.diagonal d * (U * Matrix.diagonal s).transpose
        = U * (Matrix.diagonal s * Matrix.diagonal d * Matrix.diagonal s) * U.transpose := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  have hps : ∏ i, s i = U.det := by
    simp only [hs]
    rw [prod_ite_eq' univ i₀, if_pos (mem_univ i₀)]
  refine ⟨U * Matrix.diagonal s, ?_, ?_, key⟩
  · have h := key fun _ => 1
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_one, hU] at h
    exact h
  · rw [Matrix.det_mul, Matrix.det_diagonal, hps, hdet]

/-- 補題（中）：実対称行列の対角化 A = U diag(d) Uᵀ（Mathlib のスペクトル定理から） -/
theorem exists_diag {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = A) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ), U * U.transpose = 1 ∧ A = U * Matrix.diagonal d * U.transpose := by
  have hH : A.IsHermitian := by
    show A.conjTranspose = A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hst : star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      = (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨hH.eigenvectorUnitary, RCLike.ofReal ∘ hH.eigenvalues, ?_, ?_⟩
  · rw [← hst]
    exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  · rw [← hst]
    exact hH.spectral_theorem

/-- 対角成分 δ_{ai} − 1/N（定義） -/
noncomputable def pv (i : Fin N) (a : Fin N) : ℝ := (if a = i then 1 else 0) - 1 / (N : ℝ)

/-- 補題（中）：置換 σ の直交行列による対角行列の共役 -/
theorem perm_conj (σ : Equiv.Perm (Fin N)) : ∃ U : Matrix (Fin N) (Fin N) ℝ, U * U.transpose = 1 ∧
    ∀ i, U * Matrix.diagonal (pv i) * U.transpose = Matrix.diagonal (pv (σ i)) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ).submatrix σ.symm id
  have h : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N),
      (U * M * U.transpose) a b = M (σ.symm a) (σ.symm b) := by
    intro M a b
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_mul,
      mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  refine ⟨U, ?_, fun i => ?_⟩
  · ext a b
    have h1 := h 1 a b
    rw [Matrix.mul_one] at h1
    rw [h1, Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · ext a b
    rw [h, Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    unfold pv
    simp only [Equiv.symm_apply_eq]

/-- 補題（中）：i ≠ j、k ≠ l なら i ↦ k、j ↦ l となる置換がある -/
theorem exists_perm {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin N), σ i = k ∧ σ j = l := by
  refine ⟨(Equiv.swap i k).trans (Equiv.swap (Equiv.swap i k j) l), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hij ?_) hkl
    have h2 : Equiv.swap i k i = Equiv.swap i k j := by rw [Equiv.swap_apply_left]; exact h
    exact (Equiv.swap i k).injective h2
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- 定理（重）：対称性だけからの理由。対称でトレースのない N×N 行列（N ≥ 2）の上で、SO(N) の作用 A ↦ RARᵀ で不変な
    双線形形式 B は、対角の上で B(A,A) = c·tr(A²) の形に限る。N = 10 では 54 個の成分の係数がすべて等しい。 -/
theorem so_invariant_form (hN : 2 ≤ N)
    (B : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ)
    (hB : ∀ R : Matrix (Fin N) (Fin N) ℝ, R * R.transpose = 1 → R.det = 1 →
      ∀ A A' : Matrix (Fin N) (Fin N) ℝ, A.transpose = A → A.trace = 0 → A'.transpose = A' → A'.trace = 0 →
        B (R * A * R.transpose) (R * A' * R.transpose) = B A A') :
    ∃ c : ℝ, ∀ A : Matrix (Fin N) (Fin N) ℝ, A.transpose = A → A.trace = 0 → B A A = c * (A * A).trace := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ j₀ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have hPs : ∀ d : Fin N → ℝ, (Matrix.diagonal d).transpose = Matrix.diagonal d := fun d => Matrix.diagonal_transpose d
  have hPt : ∀ i : Fin N, (Matrix.diagonal (pv i)).trace = 0 := by
    intro i
    rw [Matrix.trace_diagonal]
    unfold pv
    rw [sum_sub_distrib, sum_ite_eq' univ i, if_pos (mem_univ i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hN0, sub_self]
  have hσ : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      B (Matrix.diagonal (pv (σ i))) (Matrix.diagonal (pv (σ j))) = B (Matrix.diagonal (pv i)) (Matrix.diagonal (pv j)) := by
    intro σ i j
    obtain ⟨U, hU, hUd⟩ := perm_conj σ
    obtain ⟨W, hW, hWd, hWU⟩ := fix_det i₀ hU
    rw [← hUd i, ← hUd j, ← hWU, ← hWU]
    exact hB W hW hWd _ _ (hPs _) (hPt i) (hPs _) (hPt j)
  set α := B (Matrix.diagonal (pv i₀)) (Matrix.diagonal (pv i₀)) with hα
  set β := B (Matrix.diagonal (pv i₀)) (Matrix.diagonal (pv j₀)) with hβ
  have hval : ∀ i j : Fin N, B (Matrix.diagonal (pv i)) (Matrix.diagonal (pv j)) = (if i = j then α - β else 0) + β := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h := hσ (Equiv.swap i₀ i) i₀ i₀
      rw [Equiv.swap_apply_left] at h
      rw [if_pos rfl, h, hα]
      ring
    · obtain ⟨σ, h1, h2⟩ := exists_perm h01 hij
      have h := hσ σ i₀ j₀
      rw [h1, h2] at h
      rw [if_neg hij, h, zero_add]
  refine ⟨α - β, fun A hA htA => ?_⟩
  obtain ⟨U, d, hU, hAU⟩ := exists_diag hA
  obtain ⟨W, hW, hWd, hWU⟩ := fix_det i₀ hU
  have hW' : W.transpose * W = 1 := Matrix.mul_eq_one_comm.mp hW
  have hAW : A = W * Matrix.diagonal d * W.transpose := by rw [hWU, ← hAU]
  have htr : ∀ M : Matrix (Fin N) (Fin N) ℝ, (W * M * W.transpose).trace = M.trace := by
    intro M
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  have hd0 : ∑ i, d i = 0 := by
    rw [hAW, htr, Matrix.trace_diagonal] at htA
    exact htA
  have hAA : (A * A).trace = ∑ i, d i * d i := by
    have h : A * A = W * Matrix.diagonal (fun i => d i * d i) * W.transpose := by
      calc A * A = W * Matrix.diagonal d * (W.transpose * W) * Matrix.diagonal d * W.transpose := by
            conv_lhs => rw [hAW]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hW', Matrix.mul_one, Matrix.mul_assoc W, Matrix.diagonal_mul_diagonal]
    rw [h, htr, Matrix.trace_diagonal]
  have hD : Matrix.diagonal d = ∑ i, d i • Matrix.diagonal (pv i) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      unfold pv
      have h : ∀ i, d i * ((if a = i then (1 : ℝ) else 0) - 1 / (N : ℝ)) = (if a = i then d i else 0) - d i * (1 / (N : ℝ)) := by
        intro i
        split_ifs <;> ring
      rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ a), ← sum_mul, hd0, zero_mul,
        sub_zero]
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hab, smul_zero, sum_const_zero]
  have k1 : ∀ X, B (∑ i, d i • Matrix.diagonal (pv i)) X = ∑ i, d i * B (Matrix.diagonal (pv i)) X := by
    intro X
    rw [map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => by rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
  have k2 : ∀ Y, B Y (∑ i, d i • Matrix.diagonal (pv i)) = ∑ i, d i * B Y (Matrix.diagonal (pv i)) := by
    intro Y
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [_root_.map_smul, smul_eq_mul]
  have h1 : B A A = B (Matrix.diagonal d) (Matrix.diagonal d) := by
    have h := hB W hW hWd (Matrix.diagonal d) (Matrix.diagonal d) (hPs d) ?_ (hPs d) ?_
    · rw [← hAW] at h
      exact h
    · rw [Matrix.trace_diagonal, hd0]
    · rw [Matrix.trace_diagonal, hd0]
  have h2 : ∀ i, ∑ j, d j * ((if i = j then α - β else 0) + β) = d i * (α - β) := by
    intro i
    have h : ∀ j, d j * ((if i = j then α - β else 0) + β) = (if i = j then d j * (α - β) else 0) + d j * β := by
      intro j
      split_ifs <;> ring
    rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_ite_eq, if_pos (mem_univ i), ← sum_mul, hd0, zero_mul,
      add_zero]
  rw [h1, hD, k1]
  simp only [k2, hval, h2]
  rw [hAA, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end invariant

end CFT.SphereVar
