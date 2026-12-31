/-
  XV.13 の部品：内側のどの点 x でも成り立つ質量の式。μ(x) = x/2 − M(x) とおく（F = 2μ/x）。

  1. `point_mass`：A, V が r > 0 で連続なら（V ∝ 1/r² を含む）、μ(x) = e^{−Φ(x)}∫_ℓ^x e^{Φ(r)}(½ − V(r)) dr、Φ(x) = ∫_ℓ^x 2A/s ds は μ(ℓ) = 0 をみたし、
     すべての x > 0 で μ′ = ½ − V − (2A/x)μ
  2. `point_kernel`：同じ μ は ∫_ℓ^x δ_{r→x}(½ − V(r)) dr、δ_{r→x} = e^{−(Φ(x) − Φ(r))}
  3. `point_unique`：μ(ℓ) = 0 をみたす解はこれだけ
  4. `renorm_equation`：切断 N のついた式 μ_N′ = S_N − B_N に数 Z_N をかける。Z_Nμ_N が（試験関数で積分した意味で）m に収束すれば、
     Z_N(B_N − S_N) も収束し、極限は −m′（超関数の意味）。Z_N が発散してもよい。S_N と B_N の一つずつの収束は仮定しない

  断り：1〜3 は古典の式。4 は x で微分できる μ_N のための補題で、前進差分の格子の式にはそのままは使えない。4 は行列要素（実数値の関数）に使うことを想定した一般の補題で、
  重力の演算子が仮定（Z_Nμ_N の収束）をみたすことは、ここでは証明していない。
  また 4 の極限は μ_N の収束から決まる量で、A と μ の積を別の方法で定義したものと一致することは述べていない。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace CFT.PointMass

open Set Filter Topology intervalIntegral MeasureTheory

/-- 連続関数の不定積分の微分（正の実数の上） -/
theorem prim_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    HasDerivAt (fun x => ∫ s in l..x, f s) (f x) x := by
  have hsub : uIcc l x ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le (lt_min hl hx) hs.1
  exact integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hf.continuousAt (Ioi_mem_nhds hx))

/-- Φ(x) = ∫_ℓ^x 2A/s ds -/
noncomputable def Phi (A : ℝ → ℝ) (l x : ℝ) : ℝ := ∫ s in l..x, 2 * A s / s

/-- μ(x) = x/2 − M(x) の解 -/
noncomputable def mu (A V : ℝ → ℝ) (l x : ℝ) : ℝ :=
  Real.exp (-Phi A l x) * ∫ r in l..x, Real.exp (Phi A l r) * (1 / 2 - V r)

theorem phi_deriv {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    HasDerivAt (Phi A l) (2 * A x / x) x := by
  have hf : ContinuousOn (fun s => 2 * A s / s) (Ioi 0) :=
    (continuousOn_const.mul hA).div continuousOn_id fun s hs => ne_of_gt hs
  exact prim_deriv hf hl hx

theorem src_cont {A V : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hV : ContinuousOn V (Ioi 0)) {l : ℝ} (hl : 0 < l) :
    ContinuousOn (fun r => Real.exp (Phi A l r) * (1 / 2 - V r)) (Ioi 0) := by
  have h1 : ContinuousOn (Phi A l) (Ioi 0) := fun r hr => (phi_deriv hA hl hr).continuousAt.continuousWithinAt
  exact (Real.continuous_exp.comp_continuousOn h1).mul (continuousOn_const.sub hV)

/-- どの点 x > 0 でも質量の式が成り立つ -/
theorem point_mass {A V : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hV : ContinuousOn V (Ioi 0)) {l : ℝ} (hl : 0 < l) :
    mu A V l l = 0 ∧ ∀ x, 0 < x → HasDerivAt (mu A V l) (1 / 2 - V x - 2 * A x / x * mu A V l x) x := by
  constructor
  · unfold mu
    rw [integral_same, mul_zero]
  · intro x hx
    have h1 := (phi_deriv hA hl hx).neg.exp
    have h2 := prim_deriv (src_cont hA hV hl) hl hx
    have h := h1.mul h2
    have e : Real.exp (-Phi A l x) * Real.exp (Phi A l x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine h.congr_deriv ?_
    unfold mu
    linear_combination (1 / 2 - V x) * e

/-- 核 δ_{r→x} を使った形 -/
theorem point_kernel (A V : ℝ → ℝ) (l x : ℝ) :
    mu A V l x = ∫ r in l..x, Real.exp (-(Phi A l x - Phi A l r)) * (1 / 2 - V r) := by
  unfold mu
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun r _ => ?_
  show Real.exp (-Phi A l x) * (Real.exp (Phi A l r) * (1 / 2 - V r)) = Real.exp (-(Phi A l x - Phi A l r)) * (1 / 2 - V r)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- μ(ℓ) = 0 をみたす解はただ一つ -/
theorem point_unique {A V : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hV : ContinuousOn V (Ioi 0)) {l R : ℝ} (hl : 0 < l) {ν : ℝ → ℝ}
    (h0 : ν l = 0) (h : ∀ x ∈ Icc l R, HasDerivAt ν (1 / 2 - V x - 2 * A x / x * ν x) x) {x : ℝ} (hx : x ∈ Icc l R) :
    ν x = mu A V l x := by
  have hd : ∀ r ∈ uIcc l x, HasDerivAt (fun r => Real.exp (Phi A l r) * ν r) (Real.exp (Phi A l r) * (1 / 2 - V r)) r := fun r hr => by
    rw [uIcc_of_le hx.1] at hr
    have hr0 : 0 < r := hl.trans_le hr.1
    refine ((phi_deriv hA hl hr0).exp.mul (h r ⟨hr.1, hr.2.trans hx.2⟩)).congr_deriv ?_
    ring
  have hsub : uIcc l x ⊆ Ioi 0 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs
    exact hl.trans_le hs.1
  have e := integral_eq_sub_of_hasDerivAt hd (((src_cont hA hV hl).mono hsub).intervalIntegrable)
  rw [h0, mul_zero, sub_zero] at e
  unfold mu
  rw [e, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- くりこんだ質量の式：源と積を組にすれば、発散する Z をかけても極限が残る -/
theorem renorm_equation {a b : ℝ} {μ S B : ℕ → ℝ → ℝ} {Z : ℕ → ℝ} {m g g' : ℝ → ℝ}
    (hμ : ∀ N, ∀ x ∈ uIcc a b, HasDerivAt (μ N) (S N x - B N x) x)
    (hS : ∀ N, ContinuousOn (S N) (uIcc a b)) (hB : ∀ N, ContinuousOn (B N) (uIcc a b))
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (uIcc a b)) (ga : g a = 0) (gb : g b = 0)
    (hm : Tendsto (fun N => ∫ x in a..b, g' x * (Z N * μ N x)) atTop (𝓝 (∫ x in a..b, g' x * m x))) :
    Tendsto (fun N => ∫ x in a..b, g x * (Z N * (B N x - S N x))) atTop (𝓝 (∫ x in a..b, g' x * m x)) := by
  refine hm.congr fun N => ?_
  have h := integral_mul_deriv_eq_deriv_mul hg (hμ N) hg'.intervalIntegrable ((hS N).sub (hB N)).intervalIntegrable
  rw [ga, gb, zero_mul, zero_mul, sub_zero, zero_sub] at h
  have e1 : ∫ x in a..b, g' x * (Z N * μ N x) = Z N * ∫ x in a..b, g' x * μ N x := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ => by ring
  have e2 : ∫ x in a..b, g x * (Z N * (B N x - S N x)) = -(Z N * ∫ x in a..b, g x * (S N x - B N x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact integral_congr fun x _ => by ring
  rw [e1, e2, h]
  ring

end CFT.PointMass
