/-
  球面調和関数の次数と固有値（X.10-B）。

  ℝ^N の k 次の斉次調和関数 f（`Harm k f`：C²、f(cx) = c^k f(x)、Δf = 0）について
  * Euler の関係 Df(x)x = k f、D²f(x,x) = k(k−1) f（`Harm.euler1`・`Harm.euler2`）
  * 球面への制限は −Δ_S の固有値 k(k + N − 2) をもつ（`Harm.eigen`。N = n + 1 なら k(k + n − 1)）
  * k = 1 は一次式 ⟨c, x⟩ だけ（`harm1_iff`）、k = 2 は対称でトレースのない行列の二次形式だけ（`harm2_iff`）
  * k = 2 の空間の次元は N(N+1)/2 − 1、N = 10 で 54（`finrank_harm2`・`finrank_harm2_ten`）
  * どの次数 k にも 0 でない例がある（`exists_harm`、Re (x_a + i x_b)^k）
-/
import CFT.Unification.SphereBasics
import CFT.Unification.Ellipsoid54Decomposition
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

namespace CFT.SphereVar -- 球面調和関数の次数と固有値（X.10-B）。

open Finset

/-- k 次の斉次調和関数（定義）：C²、f(cx) = c^k f(x)、Δf = 0 -/
structure Harm {N : ℕ} (k : ℕ) (f : V N → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  homog : ∀ (c : ℝ) (x : V N), f (c • x) = c ^ k * f x
  harm : ∀ x, lapE f x = 0

section

variable {N : ℕ}

/-- 補題（中）：f(sx) の s についての微分 -/
theorem hasDerivAt_ray {f : V N → ℝ} (hf : Differentiable ℝ f) (x : V N) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (r • x)) (fderiv ℝ f (s • x) x) s := by
  have h1 : HasDerivAt (fun r : ℝ => r • x) ((1 : ℝ) • x) s := (hasDerivAt_id s).smul_const x
  rw [one_smul] at h1
  exact (hf _).hasFDerivAt.comp_hasDerivAt s h1

/-- 補題（中）：Df(sx)x = k s^{k−1} f(x) -/
theorem Harm.ray {k : ℕ} {f : V N → ℝ} (hf : Harm k f) (x : V N) (s : ℝ) :
    fderiv ℝ f (s • x) x = (k : ℝ) * s ^ (k - 1) * f x := by
  have h1 := hasDerivAt_ray (hf.smooth.differentiable (by norm_num)) x s
  have h2 : HasDerivAt (fun r : ℝ => f (r • x)) ((k : ℝ) * s ^ (k - 1) * f x) s := by
    have : (fun r : ℝ => f (r • x)) = fun r => r ^ k * f x := funext fun r => hf.homog r x
    rw [this]
    exact (hasDerivAt_pow k s).mul_const (f x)
  exact h1.unique h2

/-- 定理（中）：Euler の関係 Df(x)x = k f(x) -/
theorem Harm.euler1 {k : ℕ} {f : V N → ℝ} (hf : Harm k f) (x : V N) : fderiv ℝ f x x = (k : ℝ) * f x := by
  have h := hf.ray x 1
  rw [one_smul, one_pow, mul_one] at h
  exact h

/-- 定理（中）：Euler の関係 D²f(x,x) = k(k−1) f(x) -/
theorem Harm.euler2 {k : ℕ} {f : V N → ℝ} (hf : Harm k f) (x : V N) :
    D2 f x x x = (k : ℝ) * ((k : ℝ) - 1) * f x := by
  have h1 := (hasFDerivAt_D1 hf.smooth x).clm_apply (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (id y)) ((k : ℝ) • fderiv ℝ f x) x := by
    have : (fun y => fderiv ℝ f y (id y)) = fun y => (k : ℝ) * f y := funext fun y => hf.euler1 y
    rw [this]
    exact ((hf.smooth.differentiable (by norm_num)) x).hasFDerivAt.const_mul (k : ℝ)
  have h3 := congrArg (fun L : V N →L[ℝ] ℝ => L x) (h1.unique h2)
  have h4 : fderiv ℝ f x x + D2 f x x x = (k : ℝ) * fderiv ℝ f x x := h3
  rw [hf.euler1] at h4
  linear_combination h4

/-- 定理（重）：k 次の斉次調和関数の球面への制限は Δ_S f = −k(k + N − 2) f をみたす -/
theorem Harm.eigen {k : ℕ} {f : V N → ℝ} (hf : Harm k f) (x : V N) :
    sphLap f x = -((k : ℝ) * ((k : ℝ) + (N : ℝ) - 2)) * f x := by
  unfold sphLap
  rw [hf.harm, hf.euler1, hf.euler2]
  ring

/-- 双線形形式 B から作る二次形式の微分 -/
theorem hasFDerivAt_diag (B : V N →L[ℝ] V N →L[ℝ] ℝ) (x : V N) :
    HasFDerivAt (fun y => B y y) ((B + B.flip) x) x := by
  have h := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  exact h

/-- 補題（中）：二次形式の二階微分 -/
theorem D2_diag (B : V N →L[ℝ] V N →L[ℝ] ℝ) (x u v : V N) : D2 (fun y => B y y) x u v = B u v + B v u := by
  have h1 : fderiv ℝ (fun y => B y y) = fun x => (B + B.flip) x := funext fun x => (hasFDerivAt_diag B x).fderiv
  unfold D2
  rw [h1, (B + B.flip).hasFDerivAt.fderiv]
  rfl

/-- 補題（中）：二次形式は滑らか -/
theorem contDiff_diag (B : V N →L[ℝ] V N →L[ℝ] ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun y => B y y :=
  B.contDiff.clm_apply contDiff_id

/-- 行列 A の双線形形式 Σ A_ij u_i v_j（定義） -/
noncomputable def bil (A : Matrix (Fin N) (Fin N) ℝ) : V N →L[ℝ] V N →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • (EuclideanSpace.proj i : V N →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : V N →L[ℝ] ℝ)

/-- 行列 A の二次形式 ⟨x, Ax⟩ = Σ A_ij x_i x_j（定義） -/
noncomputable def quad (A : Matrix (Fin N) (Fin N) ℝ) (x : V N) : ℝ := ∑ i, ∑ j, A i j * (x i * x j)

/-- 補題（軽）：双線形形式の値 -/
theorem bil_apply (A : Matrix (Fin N) (Fin N) ℝ) (u v : V N) : bil A u v = ∑ i, ∑ j, A i j * (u i * v j) := by
  unfold bil
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    proj_val, smul_eq_mul]

/-- 補題（軽）：二次形式は双線形形式の対角 -/
theorem quad_eq (A : Matrix (Fin N) (Fin N) ℝ) : quad A = fun x => bil A x x :=
  funext fun x => (bil_apply A x x).symm

/-- 補題（軽）：基底での値は行列の成分 -/
theorem bil_e (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : bil A (e i) (e j) = A i j := by
  rw [bil_apply]
  simp only [e_apply]
  rw [sum_eq_single i, sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_univ j) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_univ i) h

/-- 補題（軽）：二次形式は滑らか -/
theorem contDiff_quad (A : Matrix (Fin N) (Fin N) ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (quad A) := by
  rw [quad_eq]
  exact contDiff_diag _

/-- 補題（中）：二次形式の二階微分 -/
theorem D2_quad (A : Matrix (Fin N) (Fin N) ℝ) (x : V N) (i j : Fin N) :
    D2 (quad A) x (e i) (e j) = A i j + A j i := by
  rw [quad_eq, D2_diag, bil_e, bil_e]

/-- 定理（中）：Δ⟨x, Ax⟩ = 2 tr A -/
theorem lapE_quad (A : Matrix (Fin N) (Fin N) ℝ) (x : V N) : lapE (quad A) x = 2 * A.trace := by
  unfold lapE
  simp only [D2_quad]
  unfold Matrix.trace
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply]
    ring

/-- 定理（中）：トレースのない行列の二次形式は 2 次の斉次調和関数 -/
theorem harm_quad {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.trace = 0) : Harm 2 (quad A) where
  smooth := contDiff_quad A
  homog c x := by
    unfold quad
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  harm x := by rw [lapE_quad, hA, mul_zero]

/-- 定理（重）：2 次の斉次調和関数は f(x) = ½D²f(0)(x,x) -/
theorem Harm.two_eq {f : V N → ℝ} (hf : Harm 2 f) (x : V N) : D2 f 0 x x = 2 * f x := by
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • x) x) (2 * f x) 0 := by
    have : (fun s : ℝ => fderiv ℝ f (s • x) x) = fun s => s * (2 * f x) := by
      funext s
      rw [hf.ray x s]
      norm_num
      ring
    rw [this]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 * f x)
  have hc : HasDerivAt (fun r : ℝ => r • x) ((1 : ℝ) • x) 0 := (hasDerivAt_id (0 : ℝ)).smul_const x
  have h2 := ((hasFDerivAt_D1 hf.smooth ((0 : ℝ) • x)).comp_hasDerivAt (0 : ℝ) hc).clm_apply
    (hasDerivAt_const (0 : ℝ) x)
  have h3 := h2.unique h1
  rw [map_zero, add_zero, one_smul, zero_smul] at h3
  exact h3

/-- 定理（重）：2 次の斉次調和関数は、対称でトレースのない行列の二次形式だけである -/
theorem harm2_iff (f : V N → ℝ) :
    Harm 2 f ↔ ∃ A : Matrix (Fin N) (Fin N) ℝ, A.transpose = A ∧ A.trace = 0 ∧ f = quad A := by
  constructor
  · intro hf
    refine ⟨fun i j => D2 f 0 (e i) (e j) / 2, ?_, ?_, ?_⟩
    · ext i j
      have hs : IsSymmSndFDerivAt ℝ f 0 := hf.smooth.contDiffAt.isSymmSndFDerivAt (by simp)
      have := hs (e j) (e i)
      show D2 f 0 (e j) (e i) / 2 = D2 f 0 (e i) (e j) / 2
      unfold D2
      rw [this]
    · show ∑ i, D2 f 0 (e i) (e i) / 2 = 0
      rw [← sum_div]
      have := hf.harm 0
      unfold lapE at this
      rw [this, zero_div]
    · funext x
      have h1 : ∀ i, ∑ j, x j * D2 f 0 (e i) (e j) = D2 f 0 (e i) x := fun i =>
        clm_sum (fderiv ℝ (fderiv ℝ f) 0 (e i)) x
      have h2 : ∑ i, x i * D2 f 0 (e i) x = D2 f 0 x x := by
        have := clm_sum ((fderiv ℝ (fderiv ℝ f) 0).flip x) x
        simp only [ContinuousLinearMap.flip_apply] at this
        exact this
      have h3 : quad (fun i j => D2 f 0 (e i) (e j) / 2) x = (∑ i, x i * ∑ j, x j * D2 f 0 (e i) (e j)) / 2 := by
        unfold quad
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [h3]
      simp only [h1]
      rw [h2, hf.two_eq]
      ring
  · rintro ⟨A, _, hA, rfl⟩
    exact harm_quad hA

/-- 補題（中）：対称な行列は二次形式で決まる -/
theorem quad_injective {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.transpose = A) (hB : B.transpose = B)
    (h : quad A = quad B) : A = B := by
  ext i j
  have h1 := D2_quad A 0 i j
  have h2 := D2_quad B 0 i j
  have h3 : A j i = A i j := congrFun (congrFun hA i) j
  have h4 : B j i = B i j := congrFun (congrFun hB i) j
  rw [h, h2, h3, h4] at h1
  linarith

/-- 定理（中）：1 次の斉次調和関数は一次式 ⟨c, x⟩ だけである -/
theorem harm1_iff (f : V N → ℝ) : Harm 1 f ↔ ∃ c : V N, f = ip c := by
  constructor
  · intro hf
    refine ⟨(InnerProductSpace.toDual ℝ (V N)).symm (fderiv ℝ f 0), ?_⟩
    funext x
    have h := hf.ray x 0
    rw [zero_smul] at h
    unfold ip
    rw [InnerProductSpace.toDual_symm_apply, h]
    simp
  · rintro ⟨c, rfl⟩
    have h0 : ip c = fun x => innerSL ℝ c x := rfl
    have h1 : fderiv ℝ (ip c) = fun _ => innerSL ℝ c := funext fun x => (innerSL ℝ c).hasFDerivAt.fderiv
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]
      exact (innerSL ℝ c).contDiff
    · intro s x
      rw [pow_one]
      exact real_inner_smul_right _ _ _
    · intro x
      have h2 : fderiv ℝ (fderiv ℝ (ip c)) x = 0 := by
        rw [h1]
        exact (hasFDerivAt_const (innerSL ℝ c) x).fderiv
      unfold lapE D2
      rw [h2]
      simp

/-- 補題（軽）：0 次の斉次調和関数は定数だけである -/
theorem harm0_iff (f : V N → ℝ) : Harm 0 f ↔ ∃ c : ℝ, f = fun _ => c := by
  constructor
  · intro hf
    refine ⟨f 0, funext fun x => ?_⟩
    have := hf.homog 0 x
    rw [zero_smul, pow_zero, one_mul] at this
    exact this.symm
  · rintro ⟨c, rfl⟩
    have h1 : fderiv ℝ (fun _ : V N => c) = fun _ => 0 := funext fun x => (hasFDerivAt_const c x).fderiv
    refine ⟨contDiff_const, fun s x => by rw [pow_zero, one_mul], fun x => ?_⟩
    have h2 : fderiv ℝ (fderiv ℝ (fun _ : V N => c)) x = 0 := by
      rw [h1]
      exact (hasFDerivAt_const (0 : V N →L[ℝ] ℝ) x).fderiv
    unfold lapE D2
    rw [h2]
    simp

/-- 補題（軽）：二次形式の和 -/
theorem quad_add (A B : Matrix (Fin N) (Fin N) ℝ) : quad (A + B) = quad A + quad B := by
  funext x
  show quad (A + B) x = quad A x + quad B x
  unfold quad
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    rw [Matrix.add_apply]
    ring

/-- 補題（軽）：二次形式の定数倍 -/
theorem quad_smul (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : quad (c • A) = c • quad A := by
  funext x
  show quad (c • A) x = c * quad A x
  unfold quad
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    ring

/-- 対称でトレースのない行列から二次形式への線形写像（定義） -/
noncomputable def quadLin (N : ℕ) : ↥(CFT.Ellipsoid54.symmTracelessSubmodule (Fin N)) →ₗ[ℝ] (V N → ℝ) where
  toFun A := quad A.1
  map_add' A B := quad_add A.1 B.1
  map_smul' c A := quad_smul c A.1

/-- 補題（中）：その写像は単射 -/
theorem quadLin_injective (N : ℕ) : Function.Injective (quadLin N) := fun A B h =>
  Subtype.ext (quad_injective A.2.1 B.2.1 h)

/-- 定理（中）：像はちょうど 2 次の斉次調和関数の全体 -/
theorem mem_range_quadLin (f : V N → ℝ) : f ∈ LinearMap.range (quadLin N) ↔ Harm 2 f := by
  rw [harm2_iff]
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.1, A.2.1, A.2.2, rfl⟩
  · rintro ⟨A, h1, h2, rfl⟩
    exact ⟨⟨A, h1, h2⟩, rfl⟩

/-- 2 次の斉次調和関数の空間（定義、`mem_harm2`） -/
noncomputable def harm2 (N : ℕ) : Submodule ℝ (V N → ℝ) := LinearMap.range (quadLin N)

/-- 補題（軽）：その要素 -/
theorem mem_harm2 (f : V N → ℝ) : f ∈ harm2 N ↔ Harm 2 f := mem_range_quadLin f

/-- 定理（中）：2 次の斉次調和関数の空間の次元は N(N+1)/2 − 1 -/
theorem finrank_harm2 (hN : 1 ≤ N) : Module.finrank ℝ ↥(harm2 N) = N * (N + 1) / 2 - 1 := by
  rw [← CFT.Ellipsoid54.finrank_symmTraceless_fin N hN]
  exact LinearMap.finrank_range_of_inj (quadLin_injective N)

/-- 定理（軽）：ℝ¹⁰（S⁹）では 54 次元 -/
theorem finrank_harm2_ten : Module.finrank ℝ ↥(harm2 10) = 54 := by rw [finrank_harm2 (by norm_num)]

/-- 複素座標 x_a + i x_b（定義） -/
noncomputable def cz (a b : Fin N) : V N →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj a : V N →L[ℝ] ℝ)
    + Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj b : V N →L[ℝ] ℝ)

/-- 補題（軽）：複素座標の値 -/
theorem cz_apply (a b : Fin N) (x : V N) : cz a b x = (x a : ℂ) + Complex.I * (x b : ℂ) := rfl

/-- 補題（中）：c·z^k の実部の微分 -/
theorem hasFDerivAt_czpow (a b : Fin N) (k : ℕ) (c : ℂ) (x : V N) :
    HasFDerivAt (fun y => (c * cz a b y ^ k).re)
      (Complex.reCLM.comp ((c * ((k : ℂ) * cz a b x ^ (k - 1))) • cz a b)) x := by
  have h1 := (((hasDerivAt_pow k (cz a b x)).const_mul c).hasFDerivAt.restrictScalars ℝ).comp x
    (cz a b).hasFDerivAt
  have h2 := Complex.reCLM.hasFDerivAt.comp x h1
  convert h2 using 1
  ext v
  simp
  ring

/-- 補題（中）：Σ_i z(e_i)² = 1 + i² = 0 -/
theorem cz_null {a b : Fin N} (hab : a ≠ b) : ∑ i, cz a b (e i) * cz a b (e i) = 0 := by
  have h : ∀ i, cz a b (e i) * cz a b (e i) = (if a = i then (1 : ℂ) else 0) - (if b = i then (1 : ℂ) else 0) := by
    intro i
    rw [cz_apply, e_apply, e_apply]
    by_cases h1 : a = i
    · have h2 : b ≠ i := fun h => hab (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : b = i
      · simp [h1, h2]
      · simp [h1, h2]
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ a),
    if_pos (mem_univ b), sub_self]

/-- 定理（重）：Re (x_a + i x_b)^k は k 次の斉次調和関数 -/
theorem harm_czpow {a b : Fin N} (hab : a ≠ b) (k : ℕ) : Harm k fun x : V N => (cz a b x ^ k).re := by
  have hs : ContDiff ℝ 2 fun x : V N => (cz a b x ^ k).re :=
    Complex.reCLM.contDiff.comp ((cz a b).contDiff.pow k)
  have h1 : ∀ v : V N, (fun y => fderiv ℝ (fun x : V N => (cz a b x ^ k).re) y v)
      = fun y => (((k : ℂ) * cz a b v) * cz a b y ^ (k - 1)).re := by
    intro v
    funext y
    have h := hasFDerivAt_czpow a b k 1 y
    simp only [one_mul] at h
    rw [h.fderiv]
    show (((k : ℂ) * cz a b y ^ (k - 1)) * cz a b v).re = _
    congr 1
    ring
  refine ⟨hs, ?_, ?_⟩
  · intro c x
    show (cz a b (c • x) ^ k).re = c ^ k * (cz a b x ^ k).re
    rw [map_smul, smul_pow, Complex.real_smul, Complex.re_ofReal_mul]
  · intro x
    unfold lapE
    have h2 : ∀ i, D2 (fun x : V N => (cz a b x ^ k).re) x (e i) (e i)
        = ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * cz a b x ^ (k - 1 - 1)) * (cz a b (e i) * cz a b (e i))).re := by
      intro i
      rw [← fderiv_partial hs, h1, (hasFDerivAt_czpow a b (k - 1) _ x).fderiv]
      show ((((k : ℂ) * cz a b (e i)) * (((k - 1 : ℕ) : ℂ) * cz a b x ^ (k - 1 - 1))) * cz a b (e i)).re = _
      congr 1
      ring
    simp only [h2]
    rw [← Complex.re_sum, ← mul_sum, cz_null hab, mul_zero, Complex.zero_re]

/-- 定理（中）：N ≥ 2 なら、どの次数 k にも球面の上で 0 でない斉次調和関数がある -/
theorem exists_harm (hN : 2 ≤ N) (k : ℕ) : ∃ f : V N → ℝ, Harm k f ∧ ∃ ω : V N, ‖ω‖ = 1 ∧ f ω ≠ 0 := by
  have hab : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    intro h
    simp at h
  refine ⟨_, harm_czpow hab k, e ⟨0, by omega⟩, ?_, ?_⟩
  · unfold e
    rw [EuclideanSpace.norm_single, norm_one]
  · have h1 : cz (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ (e ⟨0, by omega⟩) = 1 := by
      rw [cz_apply, e_apply, e_apply, if_pos rfl, if_neg hab.symm]
      simp
    show (cz (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ (e ⟨0, by omega⟩) ^ k).re ≠ 0
    rw [h1, one_pow, Complex.one_re]
    exact one_ne_zero

end

end CFT.SphereVar
