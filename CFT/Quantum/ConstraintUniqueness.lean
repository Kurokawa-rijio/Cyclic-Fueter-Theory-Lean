/-
  鍵 K3（XV.6）：拘束と Yang–Mills の方程式が、W を Ω から符号を除いて決めること。中心拡大の分裂。

  帯 0 < χ < π の上の配位 (Ω, W) を考える。Einstein 方程式は、Ω の線形の式と拘束 M、N₊、N₋ に分かれる（XV.1）。
  * 同じ Ω に二つの W₁, W₂ があるとき、M から (1 − W₁²)² = (1 − W₂²)²、つまり
      (W₂² − W₁²)(2 − W₁² − W₂²) = 0。N_± から (∂_±W₁)² = (∂_±W₂)²。
    W₁² ≠ W₂² の開集合では W₁² + W₂² = 2 で、微分すると ∂_±W₁ = ∂_±W₂ = 0。すると Yang–Mills の方程式から
    W₁ = W₂ = 0 となり矛盾する。したがって W₁² = W₂²（`w_sq_unique`）。
  * W₁ ≠ 0 の連結な集合の上では、W₂ = W₁ か W₂ = −W₁（`w_unique_up_to_sign`）。
  * Einstein 方程式だけでは W² は決まらない：定数 W = w と Ω = ℓk/sin χ（k = |1 − w²| > 0）はすべて解で、
    w₁² + w₂² = 2 の二つは同じ Ω をもつ（`constraints_not_enough`）。
  * sl(2,ℝ) の中心拡大は、どの Lie 環の形でも分裂する（`central_extension_lift`）。三本の交換関係だけを使う。
-/
import CFT.Quantum.CapOrbitGroup
import CFT.Quantum.CapLinearizedEquations
import Mathlib.Algebra.Lie.Basic
import Mathlib.Topology.Algebra.Field

set_option maxHeartbeats 1000000

namespace CFT.Residual

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein CFT.ReducedAction CFT.NeckIsometry
  CFT.CapLinear CFT.TraceKey

/-! ### 中心拡大 -/

/-- 種類：定理。pr : E → 𝔤 が Lie 環の全射で核が中心に入るとき、𝔤 の三つの元が
    [x₀, x₁] = x₂、[x₀, x₂] = −x₁、[x₁, x₂] = −x₀ をみたせば、同じ関係をみたす持ち上げがある。
    半単純性の一般定理は使わない -/
theorem central_extension_lift {E G : Type*} [LieRing E] [LieAlgebra ℝ E] [LieRing G] [LieAlgebra ℝ G]
    (pr : E →ₗ⁅ℝ⁆ G) (hs : Function.Surjective pr) (hk : ∀ c : E, pr c = 0 → ∀ y : E, ⁅c, y⁆ = 0) {x0 x1 x2 : G}
    (h01 : ⁅x0, x1⁆ = x2) (h02 : ⁅x0, x2⁆ = -x1) (h12 : ⁅x1, x2⁆ = -x0) :
    ∃ y0 y1 y2 : E, pr y0 = x0 ∧ pr y1 = x1 ∧ pr y2 = x2 ∧
      ⁅y0, y1⁆ = y2 ∧ ⁅y0, y2⁆ = -y1 ∧ ⁅y1, y2⁆ = -y0 := by
  obtain ⟨X0, e0⟩ := hs x0
  obtain ⟨X1, e1⟩ := hs x1
  obtain ⟨X2, e2⟩ := hs x2
  have c1 : pr (⁅X0, X1⁆ - X2) = 0 := by rw [LieHom.map_sub, LieHom.map_lie, e0, e1, e2, h01, sub_self]
  have c2 : pr (⁅X0, X2⁆ + X1) = 0 := by rw [LieHom.map_add, LieHom.map_lie, e0, e1, e2, h02, neg_add_cancel]
  have c3 : pr (⁅X1, X2⁆ + X0) = 0 := by rw [LieHom.map_add, LieHom.map_lie, e0, e1, e2, h12, neg_add_cancel]
  have hk' : ∀ c : E, pr c = 0 → ∀ y : E, ⁅y, c⁆ = 0 := fun c hc y => by
    rw [← lie_skew, hk c hc y, neg_zero]
  generalize hC1 : ⁅X0, X1⁆ - X2 = C1 at c1
  generalize hC2 : ⁅X0, X2⁆ + X1 = C2 at c2
  generalize hC3 : ⁅X1, X2⁆ + X0 = C3 at c3
  refine ⟨X0 - C3, X1 - C2, X2 + C1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LieHom.map_sub, c3, sub_zero, e0]
  · rw [LieHom.map_sub, c2, sub_zero, e1]
  · rw [LieHom.map_add, c1, add_zero, e2]
  · rw [lie_sub, sub_lie, sub_lie, hk C3 c3, hk C3 c3, hk' C2 c2, ← hC1]
    abel
  · rw [lie_add, sub_lie, sub_lie, hk C3 c3, hk C3 c3, hk' C1 c1, ← hC2]
    abel
  · rw [lie_add, sub_lie, sub_lie, hk C2 c2, hk C2 c2, hk' C1 c1, ← hC3]
    abel

/-! ### 同じ Ω をもつ二つの W -/

/-- 帯の上の Einstein–Yang–Mills の解（定義）：Einstein 方程式の 16 成分と、W の Yang–Mills の方程式 -/
def SolvesEym (l : ℝ) (Ω W : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W p θ) ∧ ∀ p ∈ strip, wRes W p = 0

theorem isOpen_strip' : IsOpen strip :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

/-- 補題（中）：同じ Ω の Einstein 方程式から、(1 − W²)² と (∂_±W)² が等しい。仮定：ℓ ≠ 0、Ω ≠ 0 -/
theorem same_sources {l : ℝ} (hl : l ≠ 0) {Ω W1 W2 : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip)
    (hne : ∀ p ∈ strip, Ω p ≠ 0) (h1 : ∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W1 p θ)
    (h2 : ∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W2 p θ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    (1 - W1 p ^ 2) ^ 2 = (1 - W2 p ^ 2) ^ 2 ∧ (pE W1 p + pC W1 p) ^ 2 = (pE W2 p + pC W2 p) ^ 2 ∧
      (pE W1 p - pC W1 p) ^ 2 = (pE W2 p - pC W2 p) ^ 2 := by
  obtain ⟨η, χ⟩ := p
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  have ht : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  have key : ∀ W : ℝ × ℝ → ℝ, (∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W p θ) → _ := fun W h =>
    (eym_strip_iff l Ω W hΩ η χ (π / 2) hp.1 hp.2 ht (hne _ hp)).mp
      ((eymFull_iff_eymAt l Ω W hΩ η χ (π / 2) hp.1 hp.2 ht (hne _ hp)).mp (h _ hp _ ht))
  obtain ⟨-, m1, a1, b1⟩ := key W1 h1
  obtain ⟨-, m2, a2, b2⟩ := key W2 h2
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  refine ⟨?_, ?_, ?_⟩
  · have e := m1.symm.trans m2
    rw [div_left_inj' (pow_ne_zero 4 hs)] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hl2) e
  · have e := a1.symm.trans a2
    rw [div_left_inj' (pow_ne_zero 2 hs)] at e
    exact mul_left_cancel₀ (mul_ne_zero four_ne_zero hl2) e
  · have e := b1.symm.trans b2
    rw [div_left_inj' (pow_ne_zero 2 hs)] at e
    exact mul_left_cancel₀ (mul_ne_zero four_ne_zero hl2) e

/-- 補題（軽）：近くで W₁² + W₂² = 2 なら W₁∂W₁ + W₂∂W₂ = 0 -/
theorem sum_sq_deriv {W1 W2 : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (d1 : DifferentiableAt ℝ W1 p) (d2 : DifferentiableAt ℝ W2 p)
    (h : ∀ᶠ q in 𝓝 p, W1 q ^ 2 + W2 q ^ 2 = 2) :
    W1 p * pE W1 p + W2 p * pE W2 p = 0 ∧ W1 p * pC W1 p + W2 p * pC W2 p = 0 := by
  obtain ⟨η, χ⟩ := p
  have hE : Tendsto (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (𝓝 η) (𝓝 (η, χ)) :=
    (continuous_id.prod_mk continuous_const).continuousAt
  have hC : Tendsto (fun s : ℝ => ((η, s) : ℝ × ℝ)) (𝓝 χ) (𝓝 (η, χ)) :=
    (continuous_const.prod_mk continuous_id).continuousAt
  constructor
  · have a := ((line_pE d1).mul (line_pE d1)).add ((line_pE d2).mul (line_pE d2))
    have b : HasDerivAt (fun s : ℝ => W1 (s, χ) * W1 (s, χ) + W2 (s, χ) * W2 (s, χ)) 0 η :=
      (hasDerivAt_const η (2 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hE.eventually h] with s hs
        linear_combination hs)
    have c := a.unique b
    linear_combination (1 / 2 : ℝ) * c
  · have a := ((line_pC d1).mul (line_pC d1)).add ((line_pC d2).mul (line_pC d2))
    have b : HasDerivAt (fun s : ℝ => W1 (η, s) * W1 (η, s) + W2 (η, s) * W2 (η, s)) 0 χ :=
      (hasDerivAt_const χ (2 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hC.eventually h] with s hs
        linear_combination hs)
    have c := a.unique b
    linear_combination (1 / 2 : ℝ) * c

/-- 補題（軽）：x a + y b = 0、a² = b²、x² ≠ y² なら a = 0 -/
theorem factor_zero {x y a b : ℝ} (h : x * a + y * b = 0) (hab : a ^ 2 = b ^ 2) (hxy : x ^ 2 ≠ y ^ 2) : a = 0 := by
  have e : (x ^ 2 - y ^ 2) * a ^ 2 = 0 := by
    linear_combination (x * a - y * b) * h - y ^ 2 * hab
  exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hxy))

/-- 補題（中）：近くで ∂W = 0 で、点で Yang–Mills の方程式をみたすなら W(1 − W²) = 0 -/
theorem const_field_zero {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ strip) (hE : ∀ᶠ q in 𝓝 p, pE W q = 0)
    (hC : ∀ᶠ q in 𝓝 p, pC W q = 0) (h : wRes W p = 0) : W p * (1 - W p * W p) = 0 := by
  have a : pE (pE W) p = 0 := (pE_congr (h := fun _ => 0) hE).trans (pE_const 0 p)
  have b : pC (pC W) p = 0 := (pC_congr (h := fun _ => 0) hC).trans (pC_const 0 p)
  unfold wRes at h
  rw [a, b] at h
  have hs : (sin p.2)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne')
  have e : W p * (1 - W p * W p) * (sin p.2)⁻¹ ^ 2 = 0 := by linear_combination -h
  exact (mul_eq_zero.mp e).resolve_right hs

/-- 種類：定理（重）。Einstein–Yang–Mills の解では、Ω が W² を決める。
    仮定：ℓ ≠ 0、Ω は帯で C² 級で 0 にならない、W₁, W₂ は帯で C² 級 -/
theorem w_sq_unique {l : ℝ} (hl : l ≠ 0) {Ω W1 W2 : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip)
    (hne : ∀ p ∈ strip, Ω p ≠ 0) (c1 : ContDiffOn ℝ 2 W1 strip) (c2 : ContDiffOn ℝ 2 W2 strip)
    (h1 : SolvesEym l Ω W1) (h2 : SolvesEym l Ω W2) : ∀ p ∈ strip, W1 p ^ 2 = W2 p ^ 2 := by
  intro p hp
  by_contra hcon
  have hO := isOpen_strip'
  have src := fun q (hq : q ∈ strip) => same_sources hl hΩ hne h1.1 h2.1 hq
  -- 近くで W₁² ≠ W₂²、したがって W₁² + W₂² = 2
  have ev : ∀ᶠ q in 𝓝 p, q ∈ strip ∧ W1 q ^ 2 ≠ W2 q ^ 2 := by
    have a1 : ContinuousAt W1 p := (diff_of_C2 hO c1 hp).continuousAt
    have a2 : ContinuousAt W2 p := (diff_of_C2 hO c2 hp).continuousAt
    have b1 : ∀ᶠ q in 𝓝 p, q ∈ strip := hO.mem_nhds hp
    have b2 : ContinuousAt (fun q => W1 q ^ 2 - W2 q ^ 2) p := (a1.pow 2).sub (a2.pow 2)
    have b3 : ∀ᶠ q in 𝓝 p, W1 q ^ 2 - W2 q ^ 2 ≠ 0 := b2.eventually_ne (sub_ne_zero.mpr hcon)
    filter_upwards [b1, b3] with q h1 h2
    exact ⟨h1, sub_ne_zero.mp h2⟩
  have sum2 : ∀ q ∈ strip, W1 q ^ 2 ≠ W2 q ^ 2 → W1 q ^ 2 + W2 q ^ 2 = 2 := by
    intro q hq hn
    have e : (W2 q ^ 2 - W1 q ^ 2) * (2 - W1 q ^ 2 - W2 q ^ 2) = 0 := by linear_combination (src q hq).1
    have := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
    linarith
  -- その開集合の上で微分は 0
  have grad : ∀ᶠ q in 𝓝 p, (pE W1 q = 0 ∧ pC W1 q = 0) ∧ (pE W2 q = 0 ∧ pC W2 q = 0) := by
    filter_upwards [ev.eventually_nhds] with q hq
    obtain ⟨hqs, hqn⟩ := hq.self_of_nhds
    obtain ⟨g1, g2⟩ := sum_sq_deriv (diff_of_C2 hO c1 hqs) (diff_of_C2 hO c2 hqs)
      (hq.mono fun r hr => sum2 r hr.1 hr.2)
    obtain ⟨-, s1, s2⟩ := src q hqs
    have u1 := factor_zero (x := W1 q) (y := W2 q) (by linear_combination g1 + g2) s1 hqn
    have u2 := factor_zero (x := W1 q) (y := W2 q) (by linear_combination g1 - g2) s2 hqn
    have v1 := factor_zero (x := W2 q) (y := W1 q) (by linear_combination g1 + g2) s1.symm (Ne.symm hqn)
    have v2 := factor_zero (x := W2 q) (y := W1 q) (by linear_combination g1 - g2) s2.symm (Ne.symm hqn)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have f1 := const_field_zero hp (grad.mono fun q h => h.1.1) (grad.mono fun q h => h.1.2) (h1.2 p hp)
  have f2 := const_field_zero hp (grad.mono fun q h => h.2.1) (grad.mono fun q h => h.2.2) (h2.2 p hp)
  have s := sum2 p hp hcon
  rcases mul_eq_zero.mp f1 with a | a
  · rcases mul_eq_zero.mp f2 with b | b
    · rw [a, b] at s; norm_num at s
    · rw [a] at s
      nlinarith
  · exact hcon (by nlinarith)

/-- 種類：定理。W₁ ≠ 0 の連結な集合の上では、W₂ = W₁ か W₂ = −W₁（符号を除いて決まる） -/
theorem w_unique_up_to_sign {l : ℝ} (hl : l ≠ 0) {Ω W1 W2 : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip)
    (hne : ∀ p ∈ strip, Ω p ≠ 0) (c1 : ContDiffOn ℝ 2 W1 strip) (c2 : ContDiffOn ℝ 2 W2 strip)
    (h1 : SolvesEym l Ω W1) (h2 : SolvesEym l Ω W2) {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hSs : S ⊆ strip)
    (h0 : ∀ p ∈ S, W1 p ≠ 0) : (∀ p ∈ S, W2 p = W1 p) ∨ ∀ p ∈ S, W2 p = -W1 p := by
  have hsq : EqOn (W2 ^ 2) (W1 ^ 2) S := fun p hp => (w_sq_unique hl hΩ hne c1 c2 h1 h2 p (hSs hp)).symm
  rcases hS.eq_or_eq_neg_of_sq_eq (c2.continuousOn.mono hSs) (c1.continuousOn.mono hSs) hsq
    (fun hp => h0 _ hp) with h | h
  · exact Or.inl fun p hp => h hp
  · exact Or.inr fun p hp => h hp

/-- 種類：定理。W = −W も解（符号は区別できない） -/
theorem solves_neg {l : ℝ} {Ω W : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip) (hne : ∀ p ∈ strip, Ω p ≠ 0)
    (h : SolvesEym l Ω W) : SolvesEym l Ω (fun q => -W q) := by
  have nE : ∀ (f : ℝ × ℝ → ℝ), pE (fun q => -f q) = fun q => -pE f q := fun f => funext fun q => pE_neg f q
  have nC : ∀ (f : ℝ × ℝ → ℝ), pC (fun q => -f q) = fun q => -pC f q := fun f => funext fun q => pC_neg f q
  constructor
  · rintro ⟨η, χ⟩ hp θ hθ
    rw [eymFull_iff_eymAt l Ω _ hΩ η χ θ hp.1 hp.2 hθ (hne _ hp)]
    have a := (eymFull_iff_eymAt l Ω W hΩ η χ θ hp.1 hp.2 hθ (hne _ hp)).mp (h.1 _ hp θ hθ)
    unfold EymAt at a ⊢
    rw [nE, nC]
    beta_reduce
    rw [neg_sq, neg_sq, neg_sq, neg_mul_neg]
    exact a
  · intro p hp
    have a := h.2 p hp
    unfold wRes at a ⊢
    rw [nE, nC, nE, nC]
    beta_reduce
    linear_combination -a

/-- 種類：反例。Einstein 方程式（拘束 M、N_±）だけでは W² は決まらない。
    定数 W = w は、k = |1 − w²| ≠ 0 なら Ω = ℓk/sin χ で Einstein 方程式の 16 成分をみたす。
    w₁ = 1/2 と w₂ = √7/2 は同じ k = 3/4 をもつ。w = 0, ±1 以外は Yang–Mills の方程式をみたさない -/
theorem constraints_not_enough {l : ℝ} (hl : l ≠ 0) :
    (∀ w k : ℝ, k ≠ 0 → (1 - w ^ 2) ^ 2 = k ^ 2 → ∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 →
      EymFull l (neckO (l * k)) (fun _ => w) p θ) ∧
    (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ (1 - (√7 / 2) ^ 2) ^ 2 = (3 / 4 : ℝ) ^ 2 ∧
    (1 / 2 : ℝ) ^ 2 ≠ (√7 / 2) ^ 2 ∧
    ∀ w : ℝ, w * (1 - w * w) ≠ 0 → ∀ p ∈ strip, wRes (fun _ => w) p ≠ 0 := by
  have h7 : √7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · rintro w k hk hw ⟨η, χ⟩ hp θ hθ
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    have hlk : l * k ≠ 0 := mul_ne_zero hl hk
    have hne : neckO (l * k) (η, χ) ≠ 0 := div_ne_zero hlk hs
    have hC2 : ContDiffOn ℝ 2 (neckO (l * k)) strip :=
      contDiffOn_const.div (Real.contDiff_sin.comp contDiff_snd).contDiffOn
        fun p hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    rw [eymFull_iff_eymAt l _ _ hC2 η χ θ hp.1 hp.2 hθ hne]
    have a := (eymFull_iff_eymAt (l * k) _ _ hC2 η χ θ hp.1 hp.2 hθ hne).mp
      ((neck_eym (l * k) hlk η χ hp.1 hp.2).1 θ hθ)
    unfold EymAt at a ⊢
    rw [pE_const, pC_const] at a ⊢
    obtain ⟨a0, a1, a2, a3⟩ := a
    refine ⟨a0.trans ?_, a1.trans ?_, a2.trans ?_, a3.trans ?_⟩
    · beta_reduce; rw [hw]; ring
    · ring
    · beta_reduce; rw [hw]; ring
    · beta_reduce; rw [hw]; ring
  · rw [div_pow, h7]; norm_num
  · rw [div_pow (√7), h7]; norm_num
  · intro w hw p hp h
    exact hw (const_field_zero hp (Eventually.of_forall fun q => pE_const w q)
      (Eventually.of_forall fun q => pC_const w q) h)

end CFT.Residual
