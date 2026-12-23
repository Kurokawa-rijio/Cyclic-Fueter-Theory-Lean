/-
  鍵 K2（XV.20 とスピノルの項目の土台）：Lorentz 計量（一般の符号）の正規直交枠の Dirac 作用素と、その共形共変性。

  `ConformalDiracFrame` は Riemann 計量（γ² = +1）用なので、枠の符号 s_a = g(e_a, e_a) = ±1 を入れて同じことを示す。
    構造関数 c_ab^k = θ^k([e_a, e_b])（`FrameDirac.strc`、実際の微分）、添字を下げて c_abk = s_k c_ab^k
    接続 ω_abk = ½(c_abk − c_bka + c_kab) = g(∇_{e_a} e_b, e_k)（Koszul の公式）
    Dψ = Σ_a γ^a (e_a ψ − ¼ Σ_bk ω_abk γ^b γ^k ψ + A(e_a) ψ)、 γ^aγ^b + γ^bγ^a = 2 s_a δ_ab（γ は上の添字、s_a = s^a）
  A はゲージ場（V の自己準同型に値をとる 1-形式）。ψ の空間 V は任意の実ノルム空間（スピノル ⊗ 内部空間）。
  約束：i は掛けていない。質量のない Dirac 方程式は Dψ = 0。

  示すこと：
  1. ω は b, k について反対称で、捩れがない（`lconn_antisymm`・`lconn_torsion_free`）。
  2. g̃ = Ω²g（枠 e_a/Ω、双対 Ωθ、ゲージ場は同じ 1-形式）で D̃(Ω^{−(n−1)/2} ψ) = Ω^{−(n+1)/2} Dψ（`ldirac_conformal`）。
     n = 4 では D̃(Ω^{−3/2} ψ) = Ω^{−5/2} Dψ。
-/
import CFT.Quantum.ConformalDiracFrame

namespace CFT.LorentzDirac -- 一般の符号の枠の Dirac 作用素（K2）

open Finset CFT.FrameDirac

variable {X V ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι]

/-- 正規直交枠の Levi-Civita 接続 ω_abk = ½(s_k c_ab^k − s_a c_bk^a + s_b c_ka^b)（定義、Koszul の公式、s は枠の符号） -/
noncomputable def lconn (s : ι → ℝ) (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) : ℝ :=
  1 / 2 * (s k * strc e θ a b k x - s a * strc e θ b k a x + s b * strc e θ k a b x)

/-- Dirac 作用素 Dψ = Σ_a γ^a (e_a ψ − ¼ Σ_bk ω_abk γ^b γ^k ψ + A(e_a) ψ)（定義、符号 s の計量） -/
noncomputable def ldirac (s : ι → ℝ) (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (γ : ι → V →ₗ[ℝ] V)
    (A : X → X →ₗ[ℝ] V →ₗ[ℝ] V) (ψ : X → V) (x : X) : V :=
  ∑ a, γ a (fderiv ℝ ψ x (e a x) - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn s e θ a b k x • γ b (γ k (ψ x)) + A x (e a x) (ψ x))

omit [Fintype ι] [DecidableEq ι] in
/-- 定理（中）：接続は計量を保つ（ω_abk = −ω_akb） -/
theorem lconn_antisymm (s : ι → ℝ) (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) :
    lconn s e θ a b k x = -lconn s e θ a k b x := by
  unfold lconn
  rw [strc_antisymm e θ a k b x, strc_antisymm e θ k b a x, strc_antisymm e θ b a k x]
  ring1

omit [Fintype ι] [DecidableEq ι] in
/-- 定理（中）：接続に捩れはない（ω_abk − ω_bak = s_k c_ab^k） -/
theorem lconn_torsion_free (s : ι → ℝ) (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) :
    lconn s e θ a b k x - lconn s e θ b a k x = s k * strc e θ a b k x := by
  unfold lconn
  rw [strc_antisymm e θ b a k x, strc_antisymm e θ a k b x, strc_antisymm e θ k b a x]
  ring1

omit [Fintype ι] in
/-- 補題（軽）：s_a δ_ab = s_b δ_ab -/
theorem s_dl (s : ι → ℝ) (a b : ι) : s a * dl a b = s b * dl a b := by
  by_cases h : a = b
  · rw [h]
  · have h0 : dl a b = 0 := if_neg h
    rw [h0, mul_zero, mul_zero]

omit [Fintype ι] in
/-- 定理（中）：ω̃_abk = Ω⁻¹ω_abk + s_a(e_k(Ω⁻¹)δ_ab − e_b(Ω⁻¹)δ_ak)。
    仮定：Ω(x) ≠ 0、枠と Ω⁻¹ は x で微分可能、θ^k(e_a) = δ_ka -/
theorem lconn_rescale (s : ι → ℝ) {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {Ω : X → ℝ} {x : X}
    (hd : ∀ k a, θ k x (e a x) = dl k a) (he : ∀ a, DifferentiableAt ℝ (e a) x)
    (hΩ : DifferentiableAt ℝ (fun y => (Ω y)⁻¹) x) (h0 : Ω x ≠ 0) (a b k : ι) :
    lconn s (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x
      = (Ω x)⁻¹ * lconn s e θ a b k x + (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * (s a * dl a b)
        - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * (s a * dl a k)) := by
  unfold lconn
  rw [strc_rescale hd he hΩ h0 a b k, strc_rescale hd he hΩ h0 b k a, strc_rescale hd he hΩ h0 k a b, dl_comm k b,
    dl_comm k a, dl_comm b a]
  linear_combination (-(1 / 2) * fderiv ℝ (fun y => (Ω y)⁻¹) x (e a x)) * s_dl s b k
    + (1 / 2 * fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x)) * s_dl s a k
    - (1 / 2 * fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x)) * s_dl s a b

/-! ### Clifford の恒等式（符号つき） -/

omit [Fintype ι] in
/-- 補題（軽）：γ^aγ^a = s_a -/
theorem lgamma_sq {s : ι → ℝ} {γ : ι → V →ₗ[ℝ] V}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * (s a * dl a b)) • v) (a : ι) (v : V) :
    γ a (γ a v) = s a • v := by
  have h := hγ a a v
  have h1 : dl a a = 1 := if_pos rfl
  rw [h1] at h
  have h2 : γ a (γ a v) = (1 / 2 : ℝ) • (γ a (γ a v) + γ a (γ a v)) := by module
  rw [h2, h]
  module

/-- 補題（中）：Σ_a s_a γ^aγ^bγ^a = (2 − n)γ^b -/
theorem lgamma_sandwich {s : ι → ℝ} (hs : ∀ a, s a * s a = 1) {γ : ι → V →ₗ[ℝ] V}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * (s a * dl a b)) • v) (b : ι) (v : V) :
    ∑ a, s a • γ a (γ b (γ a v)) = (2 - (Fintype.card ι : ℝ)) • γ b v := by
  have h : ∀ a, s a • γ a (γ b (γ a v)) = (2 * dl b a) • γ a v - γ b v := by
    intro a
    have k := hγ a b (γ a v)
    rw [lgamma_sq hγ a v, dl_comm a b, map_smul] at k
    rw [eq_sub_of_add_eq k, smul_sub, smul_smul, smul_smul, hs a, one_smul]
    congr 2
    linear_combination (2 * dl b a) * hs a
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, sum_dl b 2 fun a => γ a v, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, sub_smul]

/-- 補題（重）：Σ_abk s_a(d_k δ_ab − d_b δ_ak) γ^aγ^bγ^k = 2(n − 1) Σ_k d_k γ^k -/
theorem lgamma_triple {s : ι → ℝ} (hs : ∀ a, s a * s a = 1) {γ : ι → V →ₗ[ℝ] V}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * (s a * dl a b)) • v) (d : ι → ℝ) (v : V) :
    ∑ a, ∑ b, ∑ k, (d k * (s a * dl a b) - d b * (s a * dl a k)) • γ a (γ b (γ k v))
      = (2 * ((Fintype.card ι : ℝ) - 1)) • ∑ k, d k • γ k v := by
  have h1 : ∀ a, ∑ b, ∑ k, (d k * (s a * dl a b)) • γ a (γ b (γ k v)) = ∑ k, d k • γ k v := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have t := sum_dl a (d k * s a) fun b => γ a (γ b (γ k v))
    rw [lgamma_sq hγ a, smul_smul, mul_assoc, hs a, mul_one] at t
    rw [← t]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc]
  have h2 : ∀ a, ∑ b, ∑ k, (d b * (s a * dl a k)) • γ a (γ b (γ k v)) = ∑ b, d b • (s a • γ a (γ b (γ a v))) := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    have t := sum_dl a (d b * s a) fun k => γ a (γ b (γ k v))
    rw [smul_smul, ← t]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  have h3 : ∑ a, ∑ b, d b • (s a • γ a (γ b (γ a v))) = (2 - (Fintype.card ι : ℝ)) • ∑ k, d k • γ k v := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum, lgamma_sandwich hs hγ b v, smul_comm]
  have h4 : ∀ a, ∑ b, ∑ k, (d k * (s a * dl a b) - d b * (s a * dl a k)) • γ a (γ b (γ k v))
      = ∑ k, d k • γ k v - ∑ b, d b • (s a • γ a (γ b (γ a v))) := by
    intro a
    rw [← h1 a, ← h2 a, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_smul _ _ _
  rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_sub_distrib, h3, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-! ### 共形共変性 -/

/-- 定理（重）：D̃χ = Ω⁻¹Dχ − ((n − 1)/2) Σ_k e_k(Ω⁻¹) γ^k χ（ゲージ場は同じ 1-形式 A） -/
theorem ldirac_rescale {s : ι → ℝ} (hs : ∀ a, s a * s a = 1) {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ}
    {γ : ι → V →ₗ[ℝ] V} (A : X → X →ₗ[ℝ] V →ₗ[ℝ] V) {Ω : X → ℝ} {x : X}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * (s a * dl a b)) • v) (hd : ∀ k a, θ k x (e a x) = dl k a)
    (he : ∀ a, DifferentiableAt ℝ (e a) x) (hΩ : DifferentiableAt ℝ (fun y => (Ω y)⁻¹) x) (h0 : Ω x ≠ 0) (χ : X → V) :
    ldirac s (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) γ A χ x
      = (Ω x)⁻¹ • ldirac s e θ γ A χ x
        - (((Fintype.card ι : ℝ) - 1) / 2) • ∑ k, fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) • γ k (χ x) := by
  have term : ∀ a, γ a (fderiv ℝ χ x ((Ω x)⁻¹ • e a x) - (1 / 4 : ℝ) • ∑ b, ∑ k,
        lconn s (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x • γ b (γ k (χ x))
        + A x ((Ω x)⁻¹ • e a x) (χ x))
      = (Ω x)⁻¹ • γ a (fderiv ℝ χ x (e a x) - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn s e θ a b k x • γ b (γ k (χ x))
          + A x (e a x) (χ x))
        - (1 / 4 : ℝ) • ∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * (s a * dl a b)
          - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * (s a * dl a k)) • γ a (γ b (γ k (χ x))) := by
    intro a
    have s1 : ∑ b, ∑ k, lconn s (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x • γ b (γ k (χ x))
        = (Ω x)⁻¹ • ∑ b, ∑ k, lconn s e θ a b k x • γ b (γ k (χ x))
          + ∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * (s a * dl a b)
            - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * (s a * dl a k)) • γ b (γ k (χ x)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lconn_rescale s hd he hΩ h0 a b k, add_smul, mul_smul]
    have s2 : γ a (∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * (s a * dl a b)
            - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * (s a * dl a k)) • γ b (γ k (χ x)))
        = ∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * (s a * dl a b)
            - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * (s a * dl a k)) • γ a (γ b (γ k (χ x))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    rw [s1, ← s2]
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply]
    module
  have t := lgamma_triple hs hγ (fun k => fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x)) (χ x)
  unfold ldirac
  rw [Finset.sum_congr rfl fun a _ => term a, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, t]
  module

/-- 補題（中）：D(wψ) = wDψ + Σ_k e_k(w) γ^k ψ。仮定：w, ψ は x で微分可能 -/
theorem ldirac_smul (s : ι → ℝ) {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {γ : ι → V →ₗ[ℝ] V}
    (A : X → X →ₗ[ℝ] V →ₗ[ℝ] V) {w : X → ℝ} {ψ : X → V} {x : X}
    (hw : DifferentiableAt ℝ w x) (hψ : DifferentiableAt ℝ ψ x) :
    ldirac s e θ γ A (fun y => w y • ψ y) x
      = w x • ldirac s e θ γ A ψ x + ∑ k, fderiv ℝ w x (e k x) • γ k (ψ x) := by
  unfold ldirac
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have t : ∑ b, ∑ k, lconn s e θ a b k x • γ b (γ k (w x • ψ x))
      = w x • ∑ b, ∑ k, lconn s e θ a b k x • γ b (γ k (ψ x)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_comm]
  rw [t, fderiv_smul hw hψ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_smul (A x (e a x))]
  simp only [map_add, map_sub, map_smul]
  module

/-- 共形共変性（定理・重）：計量の符号が任意のとき D_{Ω²g}(Ω^{−(n−1)/2} ψ) = Ω^{−(n+1)/2} D_g ψ。n は枠の数（次元）。
    仮定：s_a² = 1、γ^aγ^b + γ^bγ^a = 2s_aδ_ab、θ^k(e_a) = δ_ka、Ω(x) > 0、枠・Ω・ψ は x で微分可能 -/
theorem ldirac_conformal {s : ι → ℝ} (hs : ∀ a, s a * s a = 1) {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ}
    {γ : ι → V →ₗ[ℝ] V} (A : X → X →ₗ[ℝ] V →ₗ[ℝ] V) {Ω : X → ℝ} {ψ : X → V} {x : X}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * (s a * dl a b)) • v) (hd : ∀ k a, θ k x (e a x) = dl k a)
    (he : ∀ a, DifferentiableAt ℝ (e a) x) (hΩ : DifferentiableAt ℝ Ω x) (h0 : 0 < Ω x) (hψ : DifferentiableAt ℝ ψ x) :
    ldirac s (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) γ A
        (fun y => Ω y ^ (-(((Fintype.card ι : ℝ) - 1) / 2)) • ψ y) x
      = Ω x ^ (-(((Fintype.card ι : ℝ) + 1) / 2)) • ldirac s e θ γ A ψ x := by
  have hi : HasFDerivAt (fun y => (Ω y)⁻¹) ((-(Ω x ^ 2)⁻¹) • fderiv ℝ Ω x) x :=
    (hasDerivAt_inv h0.ne').comp_hasFDerivAt x hΩ.hasFDerivAt
  have hp : HasFDerivAt (fun y => Ω y ^ (-(((Fintype.card ι : ℝ) - 1) / 2)))
      ((-(((Fintype.card ι : ℝ) - 1) / 2) * Ω x ^ (-(((Fintype.card ι : ℝ) - 1) / 2) - 1)) • fderiv ℝ Ω x) x :=
    (Real.hasDerivAt_rpow_const (p := -(((Fintype.card ι : ℝ) - 1) / 2)) (Or.inl h0.ne')).comp_hasFDerivAt x
      hΩ.hasFDerivAt
  rw [ldirac_rescale hs A hγ hd he hi.differentiableAt h0.ne', ldirac_smul s A hp.differentiableAt hψ, hi.fderiv,
    hp.fderiv]
  have p1 : Ω x ^ (-(((Fintype.card ι : ℝ) - 1) / 2) - 1) = Ω x ^ (-(((Fintype.card ι : ℝ) - 1) / 2)) * (Ω x)⁻¹ := by
    rw [Real.rpow_sub_one h0.ne', div_eq_mul_inv]
  have p2 : Ω x ^ (-(((Fintype.card ι : ℝ) + 1) / 2)) = Ω x ^ (-(((Fintype.card ι : ℝ) - 1) / 2)) * (Ω x)⁻¹ := by
    rw [← p1]
    congr 1
    ring1
  rw [p1, p2]
  generalize Ω x ^ (-(((Fintype.card ι : ℝ) - 1) / 2)) = P
  have c1 : ∑ k, ((-(((Fintype.card ι : ℝ) - 1) / 2) * (P * (Ω x)⁻¹)) • fderiv ℝ Ω x) (e k x) • γ k (ψ x)
      = (-(((Fintype.card ι : ℝ) - 1) / 2) * (P * (Ω x)⁻¹)) • ∑ k, fderiv ℝ Ω x (e k x) • γ k (ψ x) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_smul]
  have c2 : ∑ k, ((-(Ω x ^ 2)⁻¹) • fderiv ℝ Ω x) (e k x) • γ k (P • ψ x)
      = (-(Ω x ^ 2)⁻¹ * P) • ∑ k, fderiv ℝ Ω x (e k x) • γ k (ψ x) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, smul_smul, smul_smul]
    congr 1
    ring1
  rw [c1, c2, ← inv_pow]
  module

end CFT.LorentzDirac
