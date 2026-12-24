/-
  単位球面 S^{N−1} ⊂ ℝ^N の上の微積分の土台（X.10-B）。

  * ℝ^N の関数 f の球面への制限について、球面のラプラシアン `sphLap f` と接方向の勾配の二乗 `gradSq f` を、
    全空間の微分から動径の方向を引いて定義する。
  * この定義が内在的なこと：ω に直交する空間のどの正規直交基底 b でも、
    `sphLap f ω = Σ_i d²/dt²|₀ f(cos t·ω + sin t·b_i)`（大円に沿う二階微分の和、`sphLap_eq_geodesic`）、
    `gradSq f ω = Σ_i (d/dt|₀ f(cos t·ω + sin t·b_i))²`（`gradSq_eq_geodesic`）。
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.SphereVar -- 球面の上の微積分（X.10-B）。

open Finset

/-- ℝ^N（定義） -/
abbrev V (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- 標準基底（定義） -/
noncomputable def e {N : ℕ} (i : Fin N) : V N := EuclideanSpace.single i (1 : ℝ)

/-- 内積（定義、記号を短くするため） -/
noncomputable def ip {N : ℕ} (x y : V N) : ℝ := @inner ℝ (V N) _ x y

/-- 二階微分 D²f(x)(u, v)（定義） -/
noncomputable def D2 {N : ℕ} (f : V N → ℝ) (x u v : V N) : ℝ := fderiv ℝ (fderiv ℝ f) x u v

/-- 全空間のラプラシアン Σ_i ∂_i²f（定義） -/
noncomputable def lapE {N : ℕ} (f : V N → ℝ) (x : V N) : ℝ := ∑ i, D2 f x (e i) (e i)

/-- 単位球面のラプラシアン Δ_S f = Δf − D²f(x,x) − (N−1)Df(x)x（定義。内在的なことは `sphLap_eq_geodesic`） -/
noncomputable def sphLap {N : ℕ} (f : V N → ℝ) (x : V N) : ℝ :=
  lapE f x - D2 f x x x - ((N : ℝ) - 1) * fderiv ℝ f x x

/-- 接方向の勾配の二乗 |∇_S f|² = Σ_i(∂_i f)² − (Df(x)x)²（定義。内在的なことは `gradSq_eq_geodesic`） -/
noncomputable def gradSq {N : ℕ} (f : V N → ℝ) (x : V N) : ℝ :=
  ∑ i, (fderiv ℝ f x (e i)) ^ 2 - (fderiv ℝ f x x) ^ 2

section basics

variable {N : ℕ}

/-- 補題（軽）：基底の成分 -/
theorem e_apply (i j : Fin N) : (e i : V N) j = if j = i then 1 else 0 := by
  unfold e
  exact EuclideanSpace.single_apply i 1 j

/-- 補題（軽）：⟨e_i, x⟩ = x_i -/
theorem ip_e (i : Fin N) (x : V N) : ip (e i) x = x i := by
  unfold ip e
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- 補題（軽）：x = Σ x_i e_i -/
theorem vec_sum (x : V N) : ∑ i, x i • (e i : V N) = x := by
  have h := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  exact h

/-- 補題（軽）：線形写像の値 L x = Σ x_i L e_i -/
theorem clm_sum (L : V N →L[ℝ] ℝ) (x : V N) : ∑ i, x i * L (e i) = L x := by
  conv_rhs => rw [← vec_sum x, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- 補題（軽）：⟨x, x⟩ = Σ x_i² -/
theorem ip_self (x : V N) : ip x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

/-- 補題（軽）：内積の成分 -/
theorem ip_eq (x y : V N) : ip x y = ∑ i, x i * y i := by
  have h := clm_sum (innerSL ℝ y) x
  have k : ∀ i, innerSL ℝ y (e i) = y i := by
    intro i
    rw [innerSL_apply]
    have := ip_e i y
    unfold ip at this
    rw [real_inner_comm]
    exact this
  simp only [k] at h
  rw [h, innerSL_apply]
  unfold ip
  exact real_inner_comm _ _

/-- 補題（軽）：Σ x_i² = ‖x‖² -/
theorem sum_sq (x : V N) : ∑ i, x i * x i = ‖x‖ ^ 2 := by rw [← ip_eq, ip_self]

/-- 補題（軽）：座標は連続 -/
theorem cont_coord (i : Fin N) : Continuous fun x : V N => x i :=
  (EuclideanSpace.proj i : V N →L[ℝ] ℝ).continuous

/-- 補題（軽）：座標は滑らか -/
theorem smooth_coord (i : Fin N) {m : WithTop ℕ∞} : ContDiff ℝ m fun x : V N => x i :=
  (EuclideanSpace.proj i : V N →L[ℝ] ℝ).contDiff

/-- 補題（軽）：座標の微分 -/
theorem hasFDerivAt_coord (i : Fin N) (x : V N) :
    HasFDerivAt (fun y : V N => y i) (EuclideanSpace.proj i : V N →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : V N →L[ℝ] ℝ).hasFDerivAt

/-- 補題（軽）：座標の射影の値 -/
theorem proj_val (i : Fin N) (w : V N) : (EuclideanSpace.proj i : V N →L[ℝ] ℝ) w = w i := rfl

/-- 補題（軽）：一階微分の微分 -/
theorem hasFDerivAt_D1 {f : V N → ℝ} (hf : ContDiff ℝ 2 f) (x : V N) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt

/-- 補題（軽）：一方の引数を止めた一階微分は滑らか -/
theorem contDiff_partial {f : V N → ℝ} (hf : ContDiff ℝ 2 f) (v : V N) :
    ContDiff ℝ 1 fun y => fderiv ℝ f y v :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- 補題（軽）：その微分は二階微分 -/
theorem fderiv_partial {f : V N → ℝ} (hf : ContDiff ℝ 2 f) (v x w : V N) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = D2 f x w v := by
  have h := (hasFDerivAt_D1 hf x).clm_apply (hasFDerivAt_const v x)
  rw [h.fderiv]
  simp [D2]

/-- 補題（中）：f(cos t·ω + sin t·u) の一階微分（すべての t） -/
theorem hasDerivAt_circle {f : V N → ℝ} (hf : Differentiable ℝ f) (ω u : V N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (Real.cos s • ω + Real.sin s • u))
      (fderiv ℝ f (Real.cos t • ω + Real.sin t • u) (-Real.sin t • ω + Real.cos t • u)) t := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos s • ω + Real.sin s • u)
      (-Real.sin t • ω + Real.cos t • u) t :=
    ((Real.hasDerivAt_cos t).smul_const ω).add ((Real.hasDerivAt_sin t).smul_const u)
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hc

/-- 補題（中）：大円に沿う一階微分は Df(ω)u -/
theorem deriv_circle {f : V N → ℝ} (hf : Differentiable ℝ f) (ω u : V N) :
    deriv (fun s : ℝ => f (Real.cos s • ω + Real.sin s • u)) 0 = fderiv ℝ f ω u := by
  rw [(hasDerivAt_circle hf ω u 0).deriv]
  simp

/-- 補題（重）：大円に沿う二階微分は D²f(u,u) − Df(ω)ω -/
theorem deriv2_circle {f : V N → ℝ} (hf : ContDiff ℝ 2 f) (ω u : V N) :
    deriv (deriv fun s : ℝ => f (Real.cos s • ω + Real.sin s • u)) 0 = D2 f ω u u - fderiv ℝ f ω ω := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : (deriv fun s : ℝ => f (Real.cos s • ω + Real.sin s • u)) = fun t =>
      fderiv ℝ f (Real.cos t • ω + Real.sin t • u) (-Real.sin t • ω + Real.cos t • u) :=
    funext fun t => (hasDerivAt_circle hd ω u t).deriv
  rw [h1]
  have hc : HasDerivAt (fun s : ℝ => Real.cos s • ω + Real.sin s • u)
      (-Real.sin 0 • ω + Real.cos 0 • u) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const ω).add ((Real.hasDerivAt_sin 0).smul_const u)
  have hv : HasDerivAt (fun s : ℝ => -Real.sin s • ω + Real.cos s • u)
      (-Real.cos 0 • ω + -Real.sin 0 • u) 0 :=
    ((Real.hasDerivAt_sin 0).neg.smul_const ω).add ((Real.hasDerivAt_cos 0).smul_const u)
  have hL := (hasFDerivAt_D1 hf (Real.cos 0 • ω + Real.sin 0 • u)).comp_hasDerivAt (0 : ℝ) hc
  have h2 := hL.clm_apply hv
  refine Eq.trans (HasDerivAt.deriv h2) ?_
  simp [D2]
  ring

/-- 補題（中）：ω の長さが 1 のとき、直交する空間の正規直交基底 b で x = ⟨ω,x⟩ω + Σ⟨b_i,x⟩b_i -/
theorem decomp {ι : Type*} [Fintype ι] {ω : V N} (hω : ‖ω‖ = 1) (b : OrthonormalBasis ι ℝ (ℝ ∙ ω)ᗮ) (x : V N) :
    ip ω x • ω + ∑ i, ip (b i : V N) x • (b i : V N) = x := by
  have hs : x - ip ω x • ω ∈ (ℝ ∙ ω)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hω]
    unfold ip
    ring
  have h := congrArg (Subtype.val) (b.sum_repr ⟨x - ip ω x • ω, hs⟩)
  have h1 : ((∑ i, b.repr ⟨x - ip ω x • ω, hs⟩ i • b i : (ℝ ∙ ω)ᗮ) : V N)
      = ∑ i, b.repr ⟨x - ip ω x • ω, hs⟩ i • (b i : V N) := by
    rw [Submodule.coe_sum]
    rfl
  have h2 : ∀ i, b.repr ⟨x - ip ω x • ω, hs⟩ i = ip (b i : V N) x := by
    intro i
    rw [b.repr_apply_apply]
    show @inner ℝ (V N) _ (b i : V N) (x - ip ω x • ω) = _
    have h3 : @inner ℝ (V N) _ (b i : V N) ω = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2
    rw [inner_sub_right, inner_smul_right, h3, mul_zero, sub_zero]
    rfl
  rw [h1] at h
  simp only [h2] at h
  rw [h]
  show ip ω x • ω + (x - ip ω x • ω) = x
  abel

/-- 補題（重）：双線形形式のトレースを ω と直交する空間の基底で計算する -/
theorem trace_decomp {ι : Type*} [Fintype ι] {ω : V N} (hω : ‖ω‖ = 1) (b : OrthonormalBasis ι ℝ (ℝ ∙ ω)ᗮ)
    (B : V N →L[ℝ] V N →L[ℝ] ℝ) :
    ∑ k, B (e k) (e k) = B ω ω + ∑ i, B (b i : V N) (b i : V N) := by
  have key : ∀ u : V N, ∑ k, ip u (e k) * B (e k) u = B u u := by
    intro u
    have h := clm_sum (B.flip u) u
    rw [ContinuousLinearMap.flip_apply] at h
    rw [← h]
    refine sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.flip_apply, ← ip_e k u]
    unfold ip
    rw [real_inner_comm]
  have h1 : ∀ k, B (e k) (e k) = ip ω (e k) * B (e k) ω + ∑ i, ip (b i : V N) (e k) * B (e k) (b i : V N) := by
    intro k
    conv_lhs => rw [show B (e k) (e k) = B (e k) (ip ω (e k) • ω + ∑ i, ip (b i : V N) (e k) • (b i : V N)) from
      by rw [decomp hω b (e k)]]
    rw [map_add, map_smul, map_sum, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [sum_congr rfl fun k _ => h1 k, sum_add_distrib, key ω, sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => key _

/-- 定理（中）：Δ_S は大円に沿う二階微分の和（ω に直交する空間のどの正規直交基底でも） -/
theorem sphLap_eq_geodesic {n : ℕ} {f : V (n + 1) → ℝ} (hf : ContDiff ℝ 2 f) {ω : V (n + 1)} (hω : ‖ω‖ = 1)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ ω)ᗮ) :
    sphLap f ω = ∑ i, deriv (deriv fun s : ℝ => f (Real.cos s • ω + Real.sin s • (b i : V (n + 1)))) 0 := by
  have h := trace_decomp hω b (fderiv ℝ (fderiv ℝ f) ω)
  simp only [deriv2_circle hf, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold sphLap lapE D2
  rw [h]
  push_cast
  ring

/-- 定理（中）：|∇_S f|² は大円に沿う一階微分の二乗の和 -/
theorem gradSq_eq_geodesic {n : ℕ} {f : V (n + 1) → ℝ} (hf : ContDiff ℝ 2 f) {ω : V (n + 1)} (hω : ‖ω‖ = 1)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ ω)ᗮ) :
    gradSq f ω = ∑ i, (deriv (fun s : ℝ => f (Real.cos s • ω + Real.sin s • (b i : V (n + 1)))) 0) ^ 2 := by
  have h := trace_decomp hω b ((fderiv ℝ f ω).smulRight (fderiv ℝ f ω))
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
  simp only [deriv_circle (hf.differentiable (by norm_num))]
  unfold gradSq
  simp only [pow_two]
  rw [h]
  ring

end basics

end CFT.SphereVar
