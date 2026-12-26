/-
  XIII.4（1）：静的で共形平坦な磁気の Einstein–Yang–Mills の解は、首 Ω = ±ℓ/sin χ、W = 0 だけである。

  計量 Ω(χ)²(−dη² + dΩ₃²)、場 W(χ)。トレースの方程式から y = Ω sin χ = A + Bχ、残りの方程式から
    ℓ²(1 − W²)² = P、 ℓ²W′² sin χ = Q、 P = y² − B² sin²χ、Q = B² sin χ − B y cos χ。
  B ≠ 0 なら W を消去して ℓ²(4PQ − G² sin χ)² = 16P³Q²（G = By − B² sin χ cos χ）。両辺は χ の整関数なので、区間で成り立てば
  すべての χ で成り立つ。χ = π/2 + 2kπ では y の 4 次式と 6 次式の等式になり、k が大きいと矛盾する（`elim_false`）。
  したがって B = 0 で、Yang–Mills の方程式から W = 0、A² = ℓ²。数値計算は使わない。
-/
import CFT.Quantum.ConformalConstraintsOnStrip
import CFT.Foundations.ShootingLevel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.ConformalEinstein

set_option maxHeartbeats 1000000

open Real Set Filter Topology CFT.DAlembert

/-- 消去の式（定義、複素数の関数） -/
noncomputable def elimF (l A B : ℂ) (z : ℂ) : ℂ :=
  l ^ 2 * (4 * ((A + B * z) ^ 2 - B ^ 2 * Complex.sin z ^ 2) * (B ^ 2 * Complex.sin z - B * (A + B * z) * Complex.cos z)
    - (B * (A + B * z) - B ^ 2 * Complex.sin z * Complex.cos z) ^ 2 * Complex.sin z) ^ 2
    - 16 * ((A + B * z) ^ 2 - B ^ 2 * Complex.sin z ^ 2) ^ 3 * (B ^ 2 * Complex.sin z - B * (A + B * z) * Complex.cos z) ^ 2

/-- 補題（軽）：開区間の上で微分が 0 の関数は定数 -/
theorem const_Ioo {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    f x = f y := by
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → f x = f y := fun x hx y hy hxy => by
    have hs : ∀ z ∈ Icc x y, z ∈ Ioo a b := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    have m1 := CFT.Shooting.mono_Icc (f := f) (f' := fun _ => 0) (fun z hz => h z (hs z hz)) (fun _ _ => le_rfl)
    have m2 := CFT.Shooting.mono_Icc (f := fun z => -f z) (f' := fun _ => -0) (fun z hz => (h z (hs z hz)).neg)
      (fun _ _ => by simp)
    have a1 : f x ≤ f y := m1 (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy
    have a2 : -f x ≤ -f y := m2 (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy
    linarith
  rcases le_total x y with k | k
  · exact key x hx y hy k
  · exact (key y hy x hx k).symm

/-- 補題（重）：B ≠ 0 なら、消去の式は区間の上で恒等的に 0 にはならない -/
theorem elim_false {l A B a b : ℝ} (hab : a < b) (hB : B ≠ 0) (h : ∀ χ ∈ Ioo a b, elimF l A B χ = 0) : False := by
  have hd : Differentiable ℂ (elimF l A B) := by
    unfold elimF
    have h1 := Complex.differentiable_sin
    have h2 := Complex.differentiable_cos
    fun_prop
  have hA : AnalyticOnNhd ℂ (elimF l A B) univ := fun z _ => hd.analyticAt z
  obtain ⟨c, hc⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => hx (Complex.ofReal_injective e)
  have hev : ∀ᶠ x in 𝓝[≠] c, elimF l A B ((x : ℝ) : ℂ) = 0 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hc.1 hc.2)] with x hx
    exact h x hx
  have hz : elimF l A B = 0 :=
    hA.eq_of_frequently_eq (g := 0) (fun z _ => analyticAt_const) (z₀ := (c : ℂ)) (ht.frequently hev.frequently)
  -- χ = π/2 + 2kπ での値
  have val : ∀ k : ℕ, l ^ 2 * (3 * (A + B * (π / 2 + k * (2 * π))) ^ 2 - 4 * B ^ 2) ^ 2
      = 16 * ((A + B * (π / 2 + k * (2 * π))) ^ 2 - B ^ 2) ^ 3 := by
    intro k
    have h0 := congrFun hz (((π / 2 + k * (2 * π) : ℝ)) : ℂ)
    have s1 : Complex.sin ((π / 2 + k * (2 * π) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, sin_add_nat_mul_two_pi, sin_pi_div_two, Complex.ofReal_one]
    have c1 : Complex.cos ((π / 2 + k * (2 * π) : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, cos_add_nat_mul_two_pi, cos_pi_div_two, Complex.ofReal_zero]
    unfold elimF at h0
    simp only [s1, c1, Pi.zero_apply] at h0
    generalize (π / 2 + k * (2 * π) : ℝ) = x at h0 ⊢
    have h1 : l ^ 2 * (4 * ((A + B * x) ^ 2 - B ^ 2 * 1 ^ 2) * (B ^ 2 * 1 - B * (A + B * x) * 0)
        - (B * (A + B * x) - B ^ 2 * 1 * 0) ^ 2 * 1) ^ 2
        - 16 * ((A + B * x) ^ 2 - B ^ 2 * 1 ^ 2) ^ 3 * (B ^ 2 * 1 - B * (A + B * x) * 0) ^ 2 = 0 := by exact_mod_cast h0
    have h2 : B ^ 4 * (l ^ 2 * (3 * (A + B * x) ^ 2 - 4 * B ^ 2) ^ 2 - 16 * ((A + B * x) ^ 2 - B ^ 2) ^ 3) = 0 := by
      linear_combination h1
    linarith [(mul_eq_zero.1 h2).resolve_left (pow_ne_zero 4 hB)]
  -- 大きい k
  set R := l ^ 2 + 2 * B ^ 2 + 2 with hR
  have hBp : 0 < |B| := abs_pos.2 hB
  have hpi := pi_pos
  obtain ⟨k, hk⟩ := exists_nat_gt ((R + |A| + |B| * (π / 2)) / (|B| * (2 * π)))
  have hk' : R + |A| + |B| * (π / 2) < k * (|B| * (2 * π)) := (div_lt_iff₀ (by positivity)).1 hk
  have hy : R ≤ |A + B * (π / 2 + k * (2 * π))| := by
    have e : B * (k * (2 * π)) = (A + B * (π / 2 + k * (2 * π))) - A - B * (π / 2) := by ring
    have h1 : |B * (k * (2 * π))| ≤ |A + B * (π / 2 + k * (2 * π))| + |A| + |B * (π / 2)| := by
      rw [e]
      exact (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
    have h2 : |B * (k * (2 * π))| = k * (|B| * (2 * π)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * (2 * π))]
      ring
    have h3 : |B * (π / 2)| = |B| * (π / 2) := by rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    rw [h2, h3] at h1
    linarith
  have hv := val k
  generalize A + B * (π / 2 + k * (2 * π)) = y at hy hv
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith [sq_nonneg l, sq_nonneg B]
  have hy2 : R ≤ y ^ 2 := by
    rw [← sq_abs]
    nlinarith
  set t := y ^ 2 - B ^ 2 with ht'
  have t1 : l ^ 2 + B ^ 2 + 2 ≤ t := by rw [ht']; linarith
  have e1 : 3 * y ^ 2 - 4 * B ^ 2 = 3 * t - B ^ 2 := by rw [ht']; ring
  rw [e1] at hv
  have L0 := sq_nonneg l
  have B0 := sq_nonneg B
  have t0 : 0 < t := by linarith
  have i1 : (3 * t - B ^ 2) ^ 2 ≤ 9 * t ^ 2 := by nlinarith
  have i2 : l ^ 2 * (3 * t - B ^ 2) ^ 2 ≤ t * (9 * t ^ 2) := mul_le_mul (by linarith) i1 (sq_nonneg _) t0.le
  have i3 : 0 < t ^ 3 := by positivity
  nlinarith

/-- 静的で共形平坦な解（定理・重、XIII.4）。Ω(η, χ) = o(χ)、W(η, χ) = w(χ) が帯で C² 級で、区間 a < χ < b で Ω ≠ 0、磁気の Einstein 方程式と
    Yang–Mills の方程式をみたすなら、その区間で W = 0、Ω = A/sin χ、A² = ℓ²：首に限る -/
theorem static_is_neck {l a b : ℝ} {o w : ℝ → ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ π)
    (hO : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => o p.2) strip) (hW : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => w p.2) strip)
    (hne : ∀ χ ∈ Ioo a b, o χ ≠ 0)
    (hE : ∀ χ ∈ Ioo a b, ∃ θ, sin θ ≠ 0 ∧ EymAt l (fun p : ℝ × ℝ => o p.2) (fun p : ℝ × ℝ => w p.2) (0, χ) θ)
    (hY : ∀ χ ∈ Ioo a b, pEE (fun p : ℝ × ℝ => w p.2) (0, χ) - pCC (fun p : ℝ × ℝ => w p.2) (0, χ)
      = w χ * (1 - w χ ^ 2) / sin χ ^ 2) :
    ∃ A : ℝ, A ^ 2 = l ^ 2 ∧ ∀ χ ∈ Ioo a b, w χ = 0 ∧ o χ = A / sin χ := by
  have hm : ∀ χ ∈ Ioo a b, 0 < χ ∧ χ < π := fun χ hχ => ⟨h0.trans_lt hχ.1, hχ.2.trans_le h1⟩
  -- 静的な関数の偏微分
  have hst : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f p.2) strip → ∀ χ, 0 < χ → χ < π →
      HasDerivAt f (pC (fun p : ℝ × ℝ => f p.2) (0, χ)) χ ∧
      HasDerivAt (fun s => pC (fun p : ℝ × ℝ => f p.2) (0, s)) (pCC (fun p : ℝ × ℝ => f p.2) (0, χ)) χ ∧
      pE (fun p : ℝ × ℝ => f p.2) (0, χ) = 0 ∧ pEE (fun p : ℝ × ℝ => f p.2) (0, χ) = 0 ∧
      pEC (fun p : ℝ × ℝ => f p.2) (0, χ) = 0 := by
    intro f hf χ k0 k1
    have lC : HasDerivAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) χ := (hasDerivAt_const χ (0 : ℝ)).prod (hasDerivAt_id' χ)
    have lE : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t := fun t =>
      (hasDerivAt_id' t).prod (hasDerivAt_const t χ)
    have z : ∀ t : ℝ, pE (fun p : ℝ × ℝ => f p.2) (t, χ) = 0 := fun t =>
      (curve_deriv hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t (lE t) (mem_strip k0 k1)).unique (hasDerivAt_const t (f χ))
    have zC : ∀ t : ℝ, pC (fun p : ℝ × ℝ => f p.2) (t, χ) = pC (fun p : ℝ × ℝ => f p.2) (0, χ) := fun t => by
      have g1 : HasDerivAt f (pC (fun p : ℝ × ℝ => f p.2) (t, χ)) χ :=
        curve_deriv hf (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) χ ((hasDerivAt_const χ t).prod (hasDerivAt_id' χ)) (mem_strip k0 k1)
      have g2 : HasDerivAt f (pC (fun p : ℝ × ℝ => f p.2) (0, χ)) χ :=
        curve_deriv hf (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) χ lC (mem_strip k0 k1)
      exact g1.unique g2
    refine ⟨curve_deriv hf (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) χ lC (mem_strip k0 k1),
      curve_deriv2 hf (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) (0, 1) χ lC (mem_strip k0 k1), z 0, ?_, ?_⟩
    · have g := curve_deriv2 hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) 0 (lE 0) (mem_strip k0 k1)
      have e : (fun s : ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.2) (s, χ) (1, 0)) = fun _ => 0 := funext z
      rw [e] at g
      exact g.unique (hasDerivAt_const 0 0)
    · have g := curve_deriv2 hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) 0 (lE 0) (mem_strip k0 k1)
      have e : (fun s : ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.2) (s, χ) (0, 1)) = fun _ => pC (fun p : ℝ × ℝ => f p.2) (0, χ) := funext zC
      rw [e] at g
      exact g.unique (hasDerivAt_const 0 _)
  set o1 := fun s => pC (fun p : ℝ × ℝ => o p.2) (0, s) with ho1
  set o2 := fun s => pCC (fun p : ℝ × ℝ => o p.2) (0, s) with ho2
  set w1 := fun s => pC (fun p : ℝ × ℝ => w p.2) (0, s) with hw1
  -- 点ごとの方程式
  have eqs : ∀ χ ∈ Ioo a b, -o2 χ * sin χ - 2 * cos χ * o1 χ + o χ * sin χ = 0 ∧
      l ^ 2 * (1 - w χ ^ 2) ^ 2 = (o χ * sin χ) ^ 2 - (o1 χ * sin χ + o χ * cos χ) ^ 2 * sin χ ^ 2 ∧
      l ^ 2 * w1 χ ^ 2 * sin χ = (o1 χ * sin χ + o χ * cos χ) ^ 2 * sin χ
        - (o1 χ * sin χ + o χ * cos χ) * (o χ * sin χ) * cos χ := by
    intro χ hχ
    obtain ⟨k0, k1⟩ := hm χ hχ
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi k0 k1).ne'
    have sc := sin_sq_add_cos_sq χ
    obtain ⟨θ, hθ, he⟩ := hE χ hχ
    obtain ⟨e1, e2, e3, -⟩ := (eym_strip_iff l _ _ hO 0 χ θ k0 k1 hθ (hne χ hχ)).1 he
    obtain ⟨-, -, z1, z2, z3⟩ := hst hO χ k0 k1
    obtain ⟨-, -, v1, -, -⟩ := hst hW χ k0 k1
    rw [z1, z2, z3] at e3
    rw [z1, z2] at e2
    rw [z2] at e1
    rw [v1] at e3
    have e1' : -o2 χ * sin χ - 2 * cos χ * o1 χ + o χ * sin χ = 0 := by
      have : (0 - o2 χ - 2 * (cos χ / sin χ) * o1 χ + o χ) * sin χ = 0 := by rw [show _ = (0 : ℝ) from e1, zero_mul]
      have c : cos χ / sin χ * sin χ = cos χ := div_mul_cancel₀ _ hs
      linear_combination this + 2 * o1 χ * c
    have e2' : (2 * o χ * (0 - o2 χ) + 4 * o χ ^ 2) * sin χ ^ 4 - 8 * cos χ * sin χ ^ 3 * o χ * o1 χ
        + 2 * (0 ^ 2 - o1 χ ^ 2) * sin χ ^ 4 = 2 * l ^ 2 * (1 - w χ ^ 2) ^ 2 := by
      have k := (eq_div_iff (pow_ne_zero 4 hs)).1 e2
      have c : cos χ / sin χ * sin χ = cos χ := div_mul_cancel₀ _ hs
      linear_combination k + 8 * o χ * o1 χ * sin χ ^ 3 * c
    have e3' : (2 * o χ ^ 2 - 2 * o χ * (0 + o2 χ + 2 * 0) + 4 * (0 + o1 χ) ^ 2) * sin χ ^ 2 = 4 * l ^ 2 * (0 + w1 χ) ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 hs)).1 e3
    refine ⟨e1', ?_, ?_⟩
    · linear_combination (-1 / 2) * e2' + o χ * sin χ ^ 3 * e1' + (o χ ^ 2 * sin χ ^ 2) * sc
    · linear_combination (-1 / 4) * sin χ * e3' + (1 / 2) * o χ * sin χ ^ 2 * e1'
  -- y = o sin χ は一次式
  have yd : ∀ χ ∈ Ioo a b, HasDerivAt (fun s => o s * sin s) (o1 χ * sin χ + o χ * cos χ) χ := fun χ hχ =>
    (hst hO χ (hm χ hχ).1 (hm χ hχ).2).1.mul (hasDerivAt_sin χ)
  have ydd : ∀ χ ∈ Ioo a b, HasDerivAt (fun s => o1 s * sin s + o s * cos s) 0 χ := fun χ hχ => by
    obtain ⟨d1, d2, -⟩ := hst hO χ (hm χ hχ).1 (hm χ hχ).2
    refine ((d2.mul (hasDerivAt_sin χ)).add (d1.mul (hasDerivAt_cos χ))).congr_deriv ?_
    have k := (eqs χ hχ).1
    show o2 χ * sin χ + o1 χ * cos χ + (o1 χ * cos χ + o χ * -sin χ) = 0
    linarith
  obtain ⟨c, hc⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  set B := o1 c * sin c + o c * cos c with hBdef
  have hBc : ∀ χ ∈ Ioo a b, o1 χ * sin χ + o χ * cos χ = B := fun χ hχ =>
    const_Ioo ydd hχ hc
  set A := o c * sin c - B * c with hAdef
  have hAc : ∀ χ ∈ Ioo a b, o χ * sin χ = A + B * χ := fun χ hχ => by
    have d : ∀ s ∈ Ioo a b, HasDerivAt (fun s => o s * sin s - B * s) 0 s := fun s hs =>
      ((yd s hs).sub ((hasDerivAt_id' s).const_mul B)).congr_deriv (by rw [hBc s hs]; ring)
    have := const_Ioo d hχ hc
    beta_reduce at this
    linarith
  have hP : ∀ χ ∈ Ioo a b, l ^ 2 * (1 - w χ ^ 2) ^ 2 = (A + B * χ) ^ 2 - B ^ 2 * sin χ ^ 2 := fun χ hχ => by
    have := (eqs χ hχ).2.1
    rwa [hBc χ hχ, hAc χ hχ] at this
  have hQ : ∀ χ ∈ Ioo a b, l ^ 2 * w1 χ ^ 2 * sin χ = B ^ 2 * sin χ - B * (A + B * χ) * cos χ := fun χ hχ => by
    have := (eqs χ hχ).2.2
    rwa [hBc χ hχ, hAc χ hχ] at this
  -- P の微分
  have hG : ∀ χ ∈ Ioo a b, -2 * l ^ 2 * (1 - w χ ^ 2) * w χ * w1 χ = B * (A + B * χ) - B ^ 2 * sin χ * cos χ := fun χ hχ => by
    have dw := (hst hW χ (hm χ hχ).1 (hm χ hχ).2).1
    have d1 := (((dw.pow 2).const_sub 1).pow 2).const_mul (l ^ 2)
    have d2 := ((((hasDerivAt_id' χ).const_mul B).const_add A).pow 2).sub (((hasDerivAt_sin χ).pow 2).const_mul (B ^ 2))
    have ev : (fun s => (A + B * s) ^ 2 - B ^ 2 * sin s ^ 2) =ᶠ[𝓝 χ] fun s => l ^ 2 * (1 - w s ^ 2) ^ 2 := by
      filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with s hs
      exact (hP s hs).symm
    have u := d2.unique (d1.congr_of_eventuallyEq ev)
    push_cast at u
    simp only [Nat.add_one_sub_one, pow_one, mul_one] at u
    show -2 * l ^ 2 * (1 - w χ ^ 2) * w χ * pC (fun p : ℝ × ℝ => w p.2) (0, χ) = _
    linear_combination (-1 / 2) * u
  have B0 : B = 0 := by
    by_contra hB
    refine elim_false (l := l) (A := A) hab hB fun χ hχ => ?_
    have p := hP χ hχ
    have q := hQ χ hχ
    have g := hG χ hχ
    have k : l ^ 2 * (4 * ((A + B * χ) ^ 2 - B ^ 2 * sin χ ^ 2) * (B ^ 2 * sin χ - B * (A + B * χ) * cos χ)
        - (B * (A + B * χ) - B ^ 2 * sin χ * cos χ) ^ 2 * sin χ) ^ 2
        - 16 * ((A + B * χ) ^ 2 - B ^ 2 * sin χ ^ 2) ^ 3 * (B ^ 2 * sin χ - B * (A + B * χ) * cos χ) ^ 2 = 0 := by
      rw [← p, ← q, ← g]
      ring
    unfold elimF
    exact_mod_cast k
  -- B = 0：W は定数
  have w10 : ∀ χ ∈ Ioo a b, l = 0 ∨ w1 χ = 0 := fun χ hχ => by
    have q := hQ χ hχ
    rw [B0] at q
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hm χ hχ).1 (hm χ hχ).2).ne'
    have q' : (l * w1 χ) ^ 2 * sin χ = 0 := by linear_combination q
    have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 q').resolve_right hs)
    exact mul_eq_zero.1 this
  have A0 : A ≠ 0 := fun h => by
    have := hAc c hc
    rw [B0, h, zero_mul, add_zero] at this
    exact hne c hc ((mul_eq_zero.1 this).resolve_right (sin_pos_of_pos_of_lt_pi (hm c hc).1 (hm c hc).2).ne')
  have l0 : l ≠ 0 := fun h => by
    have := hP c hc
    rw [B0, h] at this
    have h2 : A ^ 2 = 0 := by linear_combination -this
    exact A0 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have w0 : ∀ χ ∈ Ioo a b, w χ = 0 := fun χ hχ => by
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hm χ hχ).1 (hm χ hχ).2).ne'
    obtain ⟨-, d2, -, z2, -⟩ := hst hW χ (hm χ hχ).1 (hm χ hχ).2
    have e2 : pCC (fun p : ℝ × ℝ => w p.2) (0, χ) = 0 := by
      refine d2.unique ((hasDerivAt_const χ (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with s hs'
      exact (w10 s hs').resolve_left l0
    have y := hY χ hχ
    rw [z2, e2, sub_zero, eq_comm, div_eq_zero_iff] at y
    have y' := y.resolve_right (pow_ne_zero 2 hs)
    refine (mul_eq_zero.1 y').resolve_right fun h => ?_
    have p := hP χ hχ
    rw [B0, h] at p
    have h2 : A ^ 2 = 0 := by linear_combination -p
    exact A0 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  refine ⟨A, ?_, fun χ hχ => ⟨w0 χ hχ, ?_⟩⟩
  · have p := hP c hc
    rw [B0, w0 c hc] at p
    linear_combination -p
  · have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hm χ hχ).1 (hm χ hχ).2).ne'
    have := hAc χ hχ
    rw [B0, zero_mul, add_zero] at this
    exact (eq_div_iff hs).2 this

end CFT.ConformalEinstein

