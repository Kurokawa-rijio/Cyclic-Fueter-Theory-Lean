/-
  鍵 K2（V.1 とスピノルの項目の土台）：曲がった空間の Dirac 作用素を正規直交枠から定義し、共形共変性を示す。

  座標の空間 X（実のノルム空間）の上に、枠 e_a（ベクトル場、実際の関数）と双対の枠 θ^k をとる（θ^k(e_a) = δ_ka）。
    交換子 [v, w] = Dw(v) − Dv(w)、 構造関数 c_abk = θ^k([e_a, e_b])、
    接続 ω_abk = ½(c_abk − c_bka + c_kab) = ⟨∇_{e_a} e_b, e_k⟩（Koszul の公式。枠が正規直交のとき）
    Dψ = Σ_a γ^a (e_a ψ − ¼ Σ_bk ω_abk γ^b γ^k ψ)、 γ^aγ^b + γ^bγ^a = 2δ_ab
  微分はすべて実際の微分（`fderiv`）。次元 n（枠の数）と γ 行列の表現 V は任意。
  約束：計量は Riemann（γ² = +1）。枠 e_a は接空間の基底で、枠の数 = 次元とする（θ^k(e_a) = δ_ka だけでは、枠が足りないと
  D が θ の取り方による。定理は恒等式なのでこの条件を仮定に置いていない）。i を掛けていないので D は反自己共役で、
  固有値は純虚数（−iD が標準の自己共役な作用素）。−¼ の符号の根拠は `SpinConnectionConvention.clifford_compat`。

  示すこと：
  1. ω は b, k について反対称（計量を保つ）で、捩れがない（ω_abk − ω_bak = c_abk）（`conn_antisymm`・`conn_torsion_free`）。
  2. 計量を g̃ = Ω²g に変える（枠は e_a/Ω、θ は Ωθ）と ω̃_abk = Ω⁻¹ω_abk + e_k(Ω⁻¹)δ_ab − e_b(Ω⁻¹)δ_ak（`conn_rescale`）。
  3. D̃χ = Ω⁻¹Dχ − ((n − 1)/2) Σ_k e_k(Ω⁻¹) γ^k χ（`dirac_rescale`）。
     Σ_a γ^aγ^a = n と Σ_a γ^aγ^bγ^a = (2 − n)γ^b だけを使う。
  4. 共形共変性：D̃(Ω^{−(n−1)/2} ψ) = Ω^{−(n+1)/2} Dψ（`dirac_conformal`）。
  文献：Hitchin, Harmonic spinors, Adv. Math. 14 (1974) 1–55 の共形共変性。ここでは引用せず、上の計算で示す。
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace CFT.FrameDirac -- 枠の Dirac 作用素

open Finset

variable {X V ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι]

/-- Kronecker の δ（実数、定義） -/
def dl (a b : ι) : ℝ := if a = b then 1 else 0

omit [Fintype ι] in
/-- 補題（軽）：δ は対称 -/
theorem dl_comm (a b : ι) : dl a b = dl b a := by
  unfold dl
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- 補題（軽）：Σ_b (x δ_ab) f(b) = x f(a) -/
theorem sum_dl (a : ι) (x : ℝ) (f : ι → V) : ∑ b, (x * dl a b) • f b = x • f a := by
  rw [Finset.sum_eq_single a]
  · unfold dl
    rw [if_pos rfl, mul_one]
  · intro b _ hb
    unfold dl
    rw [if_neg (Ne.symm hb), mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- ベクトル場の交換子 [v, w] = Dw(v) − Dv(w)（定義、実際の微分） -/
noncomputable def bracket (v w : X → X) (x : X) : X := fderiv ℝ w x (v x) - fderiv ℝ v x (w x)

/-- 枠の構造関数 c_abk = θ^k([e_a, e_b])（定義） -/
noncomputable def strc (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) : ℝ :=
  θ k x (bracket (e a) (e b) x)

/-- 正規直交枠の Levi-Civita 接続 ω_abk = ⟨∇_{e_a} e_b, e_k⟩ = ½(c_abk − c_bka + c_kab)（定義、Koszul の公式） -/
noncomputable def conn (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) : ℝ :=
  1 / 2 * (strc e θ a b k x - strc e θ b k a x + strc e θ k a b x)

/-- Dirac 作用素 Dψ = Σ_a γ^a (e_a ψ − ¼ Σ_bk ω_abk γ^b γ^k ψ)（定義） -/
noncomputable def dirac (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (γ : ι → V →ₗ[ℝ] V) (ψ : X → V) (x : X) : V :=
  ∑ a, γ a (fderiv ℝ ψ x (e a x) - (1 / 4 : ℝ) • ∑ b, ∑ k, conn e θ a b k x • γ b (γ k (ψ x)))

/-! ### 1. 接続 -/

omit [Fintype ι] [DecidableEq ι] in
/-- 補題（軽）：構造関数は最初の二つで反対称 -/
theorem strc_antisymm (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) :
    strc e θ a b k x = -strc e θ b a k x := by
  unfold strc bracket
  rw [← map_neg, neg_sub]

omit [Fintype ι] [DecidableEq ι] in
/-- 定理（中）：接続は計量を保つ（ω_abk = −ω_akb） -/
theorem conn_antisymm (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) :
    conn e θ a b k x = -conn e θ a k b x := by
  unfold conn
  rw [strc_antisymm e θ a k b x, strc_antisymm e θ k b a x, strc_antisymm e θ b a k x]
  ring1

omit [Fintype ι] [DecidableEq ι] in
/-- 定理（中）：接続に捩れはない（ω_abk − ω_bak = c_abk） -/
theorem conn_torsion_free (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (a b k : ι) (x : X) :
    conn e θ a b k x - conn e θ b a k x = strc e θ a b k x := by
  unfold conn
  rw [strc_antisymm e θ b a k x, strc_antisymm e θ a k b x, strc_antisymm e θ k b a x]
  ring1

/-! ### 2. 共形変換での接続 -/

/-- 補題（中）：[uv, uw] = u²[v, w] + u v(u) w − u w(u) v。仮定：x で微分可能 -/
theorem bracket_smul {u : X → ℝ} {v w : X → X} {x : X} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    bracket (fun y => u y • v y) (fun y => u y • w y) x
      = (u x * u x) • bracket v w x + (u x * fderiv ℝ u x (v x)) • w x - (u x * fderiv ℝ u x (w x)) • v x := by
  unfold bracket
  rw [fderiv_smul hu hv, fderiv_smul hu hw]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    map_smul, smul_eq_mul]
  module

omit [Fintype ι] in
/-- 定理（中）：枠を e_a/Ω、双対の枠を Ωθ^k にすると c̃_abk = Ω⁻¹c_abk + e_a(Ω⁻¹)δ_kb − e_b(Ω⁻¹)δ_ka。
    仮定：Ω(x) ≠ 0、x で微分可能、θ^k(e_a) = δ_ka -/
theorem strc_rescale {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {Ω : X → ℝ} {x : X} (hd : ∀ k a, θ k x (e a x) = dl k a)
    (he : ∀ a, DifferentiableAt ℝ (e a) x) (hΩ : DifferentiableAt ℝ (fun y => (Ω y)⁻¹) x) (h0 : Ω x ≠ 0) (a b k : ι) :
    strc (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x
      = (Ω x)⁻¹ * strc e θ a b k x + fderiv ℝ (fun y => (Ω y)⁻¹) x (e a x) * dl k b
        - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl k a := by
  have hi : Ω x * (Ω x)⁻¹ = 1 := mul_inv_cancel₀ h0
  show (Ω x • θ k x) (bracket (fun y => (Ω y)⁻¹ • e a y) (fun y => (Ω y)⁻¹ • e b y) x) = _
  rw [bracket_smul hΩ (he a) (he b), ContinuousLinearMap.smul_apply, map_sub, map_add, map_smul, map_smul, map_smul,
    hd k b, hd k a]
  simp only [smul_eq_mul]
  unfold strc
  linear_combination ((Ω x)⁻¹ * θ k x (bracket (e a) (e b) x) + fderiv ℝ (fun y => (Ω y)⁻¹) x (e a x) * dl k b
    - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl k a) * hi

omit [Fintype ι] in
/-- 定理（中）：ω̃_abk = Ω⁻¹ω_abk + e_k(Ω⁻¹)δ_ab − e_b(Ω⁻¹)δ_ak。仮定は `strc_rescale` と同じ -/
theorem conn_rescale {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {Ω : X → ℝ} {x : X} (hd : ∀ k a, θ k x (e a x) = dl k a)
    (he : ∀ a, DifferentiableAt ℝ (e a) x) (hΩ : DifferentiableAt ℝ (fun y => (Ω y)⁻¹) x) (h0 : Ω x ≠ 0) (a b k : ι) :
    conn (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x
      = (Ω x)⁻¹ * conn e θ a b k x + (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * dl a b
        - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl a k) := by
  unfold conn
  rw [strc_rescale hd he hΩ h0 a b k, strc_rescale hd he hΩ h0 b k a, strc_rescale hd he hΩ h0 k a b, dl_comm b k,
    dl_comm k a, dl_comm b a]
  ring1

/-! ### 3. Clifford の恒等式 -/

omit [Fintype ι] in
/-- 補題（軽）：γ^aγ^a = 1 -/
theorem gamma_sq {γ : ι → V →ₗ[ℝ] V} (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v) (a : ι) (v : V) :
    γ a (γ a v) = v := by
  have h := hγ a a v
  have h1 : dl a a = 1 := if_pos rfl
  rw [h1] at h
  have h2 : γ a (γ a v) = (1 / 2 : ℝ) • (γ a (γ a v) + γ a (γ a v)) := by module
  rw [h2, h]
  module

/-- 補題（中）：Σ_a γ^aγ^bγ^a = (2 − n)γ^b -/
theorem gamma_sandwich {γ : ι → V →ₗ[ℝ] V} (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v) (b : ι)
    (v : V) : ∑ a, γ a (γ b (γ a v)) = (2 - (Fintype.card ι : ℝ)) • γ b v := by
  have h : ∀ a, γ a (γ b (γ a v)) = (2 * dl b a) • γ a v - γ b v := by
    intro a
    have k := hγ a b (γ a v)
    rw [gamma_sq hγ a v, dl_comm a b] at k
    exact eq_sub_of_add_eq k
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, sum_dl b 2 fun a => γ a v, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, sub_smul]

/-- 補題（重）：Σ_abk (d_k δ_ab − d_b δ_ak) γ^aγ^bγ^k = 2(n − 1) Σ_k d_k γ^k -/
theorem gamma_triple {γ : ι → V →ₗ[ℝ] V} (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v) (d : ι → ℝ)
    (v : V) : ∑ a, ∑ b, ∑ k, (d k * dl a b - d b * dl a k) • γ a (γ b (γ k v))
      = (2 * ((Fintype.card ι : ℝ) - 1)) • ∑ k, d k • γ k v := by
  have h1 : ∀ a, ∑ b, ∑ k, (d k * dl a b) • γ a (γ b (γ k v)) = ∑ k, d k • γ k v := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_dl a (d k) fun b => γ a (γ b (γ k v)), gamma_sq hγ a]
  have h2 : ∀ a, ∑ b, ∑ k, (d b * dl a k) • γ a (γ b (γ k v)) = ∑ b, d b • γ a (γ b (γ a v)) := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    exact sum_dl a (d b) fun k => γ a (γ b (γ k v))
  have h3 : ∑ a, ∑ b, d b • γ a (γ b (γ a v)) = (2 - (Fintype.card ι : ℝ)) • ∑ k, d k • γ k v := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum, gamma_sandwich hγ b v, smul_comm]
  have h4 : ∀ a, ∑ b, ∑ k, (d k * dl a b - d b * dl a k) • γ a (γ b (γ k v))
      = ∑ k, d k • γ k v - ∑ b, d b • γ a (γ b (γ a v)) := by
    intro a
    rw [← h1 a, ← h2 a, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_smul _ _ _
  rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_sub_distrib, h3, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-! ### 4. Dirac 作用素の共形共変性 -/

/-- 定理（重）：D̃χ = Ω⁻¹Dχ − ((n − 1)/2) Σ_k e_k(Ω⁻¹) γ^k χ。
    仮定：γ の Clifford の関係、θ^k(e_a) = δ_ka、Ω(x) ≠ 0、枠と Ω⁻¹ は x で微分可能 -/
theorem dirac_rescale {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {γ : ι → V →ₗ[ℝ] V} {Ω : X → ℝ} {x : X}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v) (hd : ∀ k a, θ k x (e a x) = dl k a)
    (he : ∀ a, DifferentiableAt ℝ (e a) x) (hΩ : DifferentiableAt ℝ (fun y => (Ω y)⁻¹) x) (h0 : Ω x ≠ 0) (χ : X → V) :
    dirac (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) γ χ x
      = (Ω x)⁻¹ • dirac e θ γ χ x
        - (((Fintype.card ι : ℝ) - 1) / 2) • ∑ k, fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) • γ k (χ x) := by
  have term : ∀ a, γ a (fderiv ℝ χ x ((Ω x)⁻¹ • e a x) - (1 / 4 : ℝ) • ∑ b, ∑ k,
        conn (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x • γ b (γ k (χ x)))
      = (Ω x)⁻¹ • γ a (fderiv ℝ χ x (e a x) - (1 / 4 : ℝ) • ∑ b, ∑ k, conn e θ a b k x • γ b (γ k (χ x)))
        - (1 / 4 : ℝ) • ∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * dl a b
          - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl a k) • γ a (γ b (γ k (χ x))) := by
    intro a
    have s1 : ∑ b, ∑ k, conn (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) a b k x • γ b (γ k (χ x))
        = (Ω x)⁻¹ • ∑ b, ∑ k, conn e θ a b k x • γ b (γ k (χ x))
          + ∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * dl a b
            - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl a k) • γ b (γ k (χ x)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conn_rescale hd he hΩ h0 a b k, add_smul, mul_smul]
    have s2 : γ a (∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * dl a b
            - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl a k) • γ b (γ k (χ x)))
        = ∑ b, ∑ k, (fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x) * dl a b
            - fderiv ℝ (fun y => (Ω y)⁻¹) x (e b x) * dl a k) • γ a (γ b (γ k (χ x))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    rw [s1, ← s2, map_smul (fderiv ℝ χ x), map_sub, map_sub, map_smul, map_smul, map_smul, map_add, map_smul]
    module
  have t := gamma_triple hγ (fun k => fderiv ℝ (fun y => (Ω y)⁻¹) x (e k x)) (χ x)
  unfold dirac
  rw [Finset.sum_congr rfl fun a _ => term a, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, t]
  module

/-- 補題（中）：D(wψ) = wDψ + Σ_k e_k(w) γ^k ψ。仮定：w, ψ は x で微分可能 -/
theorem dirac_smul {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {γ : ι → V →ₗ[ℝ] V} {w : X → ℝ} {ψ : X → V} {x : X}
    (hw : DifferentiableAt ℝ w x) (hψ : DifferentiableAt ℝ ψ x) :
    dirac e θ γ (fun y => w y • ψ y) x = w x • dirac e θ γ ψ x + ∑ k, fderiv ℝ w x (e k x) • γ k (ψ x) := by
  unfold dirac
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have s : ∑ b, ∑ k, conn e θ a b k x • γ b (γ k (w x • ψ x))
      = w x • ∑ b, ∑ k, conn e θ a b k x • γ b (γ k (ψ x)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_comm]
  rw [s, fderiv_smul hw hψ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
  module

/-- 共形共変性（定理・重）：D_{Ω²g}(Ω^{−(n−1)/2} ψ) = Ω^{−(n+1)/2} D_g ψ。n は枠の数（次元）。
    仮定：γ の Clifford の関係、θ^k(e_a) = δ_ka、Ω(x) > 0、枠・Ω・ψ は x で微分可能 -/
theorem dirac_conformal {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {γ : ι → V →ₗ[ℝ] V} {Ω : X → ℝ} {ψ : X → V} {x : X}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v) (hd : ∀ k a, θ k x (e a x) = dl k a)
    (he : ∀ a, DifferentiableAt ℝ (e a) x) (hΩ : DifferentiableAt ℝ Ω x) (h0 : 0 < Ω x) (hψ : DifferentiableAt ℝ ψ x) :
    dirac (fun a y => (Ω y)⁻¹ • e a y) (fun k y => Ω y • θ k y) γ
        (fun y => Ω y ^ (-(((Fintype.card ι : ℝ) - 1) / 2)) • ψ y) x
      = Ω x ^ (-(((Fintype.card ι : ℝ) + 1) / 2)) • dirac e θ γ ψ x := by
  have hi : HasFDerivAt (fun y => (Ω y)⁻¹) ((-(Ω x ^ 2)⁻¹) • fderiv ℝ Ω x) x :=
    (hasDerivAt_inv h0.ne').comp_hasFDerivAt x hΩ.hasFDerivAt
  have hp : HasFDerivAt (fun y => Ω y ^ (-(((Fintype.card ι : ℝ) - 1) / 2)))
      ((-(((Fintype.card ι : ℝ) - 1) / 2) * Ω x ^ (-(((Fintype.card ι : ℝ) - 1) / 2) - 1)) • fderiv ℝ Ω x) x :=
    (Real.hasDerivAt_rpow_const (p := -(((Fintype.card ι : ℝ) - 1) / 2)) (Or.inl h0.ne')).comp_hasFDerivAt x
      hΩ.hasFDerivAt
  rw [dirac_rescale hγ hd he hi.differentiableAt h0.ne', dirac_smul hp.differentiableAt hψ, hi.fderiv, hp.fderiv]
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

end CFT.FrameDirac
