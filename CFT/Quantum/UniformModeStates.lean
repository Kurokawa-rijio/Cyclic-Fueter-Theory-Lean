/-
  XV.8 (c)：一様等方な部分（Ω と f）の Wheeler–DeWitt 方程式の状態の空間。

    ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ、 x = Ω/ℓ、ε = ħ/(2β)、β = 3π²/g²。

  * 状態（定義 `IsState`）：x > 0 で、f について L²。演算子 −ε²∂_f² + (1 − f²)² の最大の定義域の関数 χ について
    ⟨χ, Ψ_x⟩ が 2 回微分できて方程式をみたし（弱い形）、x → ∞ で ‖Ψ_x‖ → 0。
  * `uniform_states`：どの ε > 0 でも、固有値 E_c は無限個あり、固有関数 φ_c（YM の側）と、x → ∞ で減衰する
    D_c（ε²D″ = (x² − E)D、放物柱関数の方程式）の積が解。どの状態も Σ α_c D_c(x)φ_c（L² で収束）と書け、α は一意。有限和は状態。
    だから状態の空間はどの ε でも無限次元で、この条件のもとでは結合定数は量子化されない。
-/
import CFT.Foundations.ConfiningDomain
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option maxHeartbeats 3000000

open MeasureTheory Set Filter Topology
open scoped ENNReal
open CFT.LinearOde

namespace CFT.UniformStates

/-- YM のポテンシャル (1 − f²)²（定義） -/
def pot (f : ℝ) : ℝ := (1 - f ^ 2) ^ 2

/-- ずらしの定数（定義） -/
noncomputable def sh0 (ε : ℝ) : ℝ := 2 * ε ^ 2 + ε ^ 4 / 4

/-- (pot + 定数)/ε²（定義） -/
noncomputable def qf (ε : ℝ) (f : ℝ) : ℝ := (pot f + sh0 ε) / ε ^ 2

/-- 補題（中）：qf は連続な偶関数で 1 + f² 以上 -/
theorem qf_conf {ε : ℝ} (hε : 0 < ε) : Conf (qf ε) where
  cont := by
    unfold qf pot
    fun_prop
  even f := by
    unfold qf pot
    rw [neg_sq]
  ge f := by
    unfold qf pot sh0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (f ^ 2 - 1 - ε ^ 2 / 2)]

/-- 状態（定義）。a(x) = ⟨χ, Ψ_x⟩ は x > 0 で ε²a″ = x²a + ⟨ε²χ″ − (1 − f²)²χ, Ψ_x⟩ -/
structure IsState (ε : ℝ) (Ψ : ℝ → L2R) : Prop where
  eq : ∀ χ χ1 χ2 : ℝ → ℝ, (∀ f, HasDerivAt χ (χ1 f) f) → (∀ f, HasDerivAt χ1 (χ2 f) f) → Continuous χ2 →
    Memℒp χ 2 (volume : Measure ℝ) → Memℒp (fun f => ε ^ 2 * χ2 f - pot f * χ f) 2 (volume : Measure ℝ) →
    ∃ a1 a2 : ℝ → ℝ, ∀ x, 0 < x → HasDerivAt (fun x => ∫ f, χ f * Ψ x f) (a1 x) x ∧ HasDerivAt a1 (a2 x) x ∧
      ε ^ 2 * a2 x = x ^ 2 * (∫ f, χ f * Ψ x f) + ∫ f, (ε ^ 2 * χ2 f - pot f * χ f) * Ψ x f
  decay : Tendsto (fun x => ‖Ψ x‖) atTop (𝓝 0)

theorem int_eq_inner {χ : ℝ → ℝ} (hχ : Memℒp χ 2 (volume : Measure ℝ)) (g : L2R) :
    ∫ f, χ f * g f = (inner (hχ.toLp χ) g : ℝ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hχ.coeFn_toLp] with f hf
  rw [rin, hf]

/-- 補題（軽）：L² の関数の積は可積分 -/
theorem mul_int {a b : ℝ → ℝ} (ha : Memℒp a 2 (volume : Measure ℝ)) (hb : Memℒp b 2 (volume : Measure ℝ)) :
    Integrable fun f => a f * b f :=
  (L2.integrable_inner (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)).congr (by
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with f h1 h2
    rw [rin, h1, h2])

/-- 状態の空間は線形（補題・中） -/
theorem IsState.add {ε : ℝ} {Ψ Φ : ℝ → L2R} (h1 : IsState ε Ψ) (h2 : IsState ε Φ) : IsState ε fun x => Ψ x + Φ x where
  eq χ χ1 χ2 d1 d2 c2 m1 m2 := by
    obtain ⟨a1, a2, ha⟩ := h1.eq χ χ1 χ2 d1 d2 c2 m1 m2
    obtain ⟨b1, b2, hb⟩ := h2.eq χ χ1 χ2 d1 d2 c2 m1 m2
    have e : ∀ {θ : ℝ → ℝ}, Memℒp θ 2 (volume : Measure ℝ) → ∀ x, ∫ f, θ f * (Ψ x + Φ x : L2R) f
        = (∫ f, θ f * Ψ x f) + ∫ f, θ f * Φ x f := fun hθ x => by
      rw [int_eq_inner hθ, int_eq_inner hθ, int_eq_inner hθ, inner_add_right]
    refine ⟨fun x => a1 x + b1 x, fun x => a2 x + b2 x, fun x hx => ?_⟩
    obtain ⟨p1, p2, p3⟩ := ha x hx
    obtain ⟨r1, r2, r3⟩ := hb x hx
    refine ⟨(p1.add r1).congr_of_eventuallyEq (Eventually.of_forall (e m1)), p2.add r2, ?_⟩
    rw [e m1, e m2]
    linear_combination p3 + r3
  decay := by
    have h := h1.decay.add h2.decay
    rw [add_zero] at h
    exact squeeze_zero (fun x => norm_nonneg _) (fun x => norm_add_le _ _) h

theorem IsState.zero (ε : ℝ) : IsState ε fun _ => 0 where
  eq χ χ1 χ2 _ _ _ m1 m2 := by
    refine ⟨fun _ => 0, fun _ => 0, fun x _ => ?_⟩
    simp only [int_eq_inner m1, int_eq_inner m2, inner_zero_right]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, by ring⟩
  decay := by
    simp only [norm_zero]
    exact tendsto_const_nhds

/-- 補題（中）：x ≥ a で p ≥ 1 -/
theorem pot_ge {ε : ℝ} (hε : 0 < ε) (E : ℝ) {x : ℝ} (hx : 1 + |E| + ε ^ 2 ≤ x) : 1 ≤ (x ^ 2 - E) / ε ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg E, le_abs_self E, sq_nonneg ε, mul_nonneg (abs_nonneg E) (sq_nonneg ε)]

/-- x の側（定理・重）：ε²D″ = (x² − E)D の、x → ∞ で 0 に近づく解 D がある。x > 0 で 0 に近づく解はすべて D の定数倍 -/
theorem clock_solution {ε : ℝ} (hε : 0 < ε) (E : ℝ) : ∃ D D' : ℝ → ℝ, IsSol (fun x => (x ^ 2 - E) / ε ^ 2) D D' ∧
    Tendsto D atTop (𝓝 0) ∧ (∃ x, 0 < x ∧ D x ≠ 0) ∧
    ∀ a a1 : ℝ → ℝ, (∀ x, 0 < x → HasDerivAt a (a1 x) x ∧ HasDerivAt a1 ((x ^ 2 - E) / ε ^ 2 * a x) x) →
      Tendsto a atTop (𝓝 0) → ∃ α : ℝ, ∀ x, 0 < x → a x = α * D x := by
  have hp : Continuous fun x : ℝ => (x ^ 2 - E) / ε ^ 2 := by fun_prop
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + |E| + ε ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  obtain ⟨r, r', s, s', w, hr, hs, hw, W, B0⟩ := basis_exists hp (a := b) fun x hx => pot_ge hε E (hb ▸ hx)
  have rt : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + (x - b) ^ 2)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ ?_)
      exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop b] with x hx
      exact (B0 x hx).1.1.le
    · filter_upwards [eventually_ge_atTop b] with x hx
      refine Real.le_sqrt_of_sq_le ?_
      have b3 := pow_le_pow_left (B0 x hx).1.1.le (B0 x hx).1.2 2
      rw [div_pow, one_pow, one_div] at b3
      exact b3.trans (inv_anti₀ (by positivity) (one_add_sq_le_cosh_sq _))
  refine ⟨r, r', hr, rt, ⟨b, hb0, (B0 b le_rfl).1.1.ne'⟩, fun a a1 ha h0 => ?_⟩
  -- x > 0 での Wronski の行列式
  have wc : ∀ {v v' : ℝ → ℝ}, IsSol (fun x => (x ^ 2 - E) / ε ^ 2) v v' → ∀ x, 0 < x →
      a x * v' x - a1 x * v x = a b * v' b - a1 b * v b := by
    intro v v' hv x hx
    obtain ⟨m, hm⟩ : ∃ m, m = min x b := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; exact lt_min hx hb0
    have d : ∀ y, m ≤ y → HasDerivAt (fun y => a y * v' y - a1 y * v y) 0 y := fun y hy => by
      obtain ⟨k1, k2⟩ := ha y (hm0.trans_le hy)
      refine ((k1.mul (hv y).2).sub (k2.mul (hv y).1)).congr_deriv ?_
      ring
    have m1 := mono_Ici (f' := fun _ => 0) d fun _ _ => le_rfl
    have m2 := mono_Ici (f := fun y => -(a y * v' y - a1 y * v y)) (f' := fun _ => -0) (fun y hy => (d y hy).neg)
      fun _ _ => by rw [neg_zero]
    have c : ∀ y, m ≤ y → a y * v' y - a1 y * v y = a m * v' m - a1 m * v m := fun y hy => by
      have q1 : a m * v' m - a1 m * v m ≤ a y * v' y - a1 y * v y := m1 left_mem_Ici hy hy
      have q2 : -(a m * v' m - a1 m * v m) ≤ -(a y * v' y - a1 y * v y) := m2 left_mem_Ici hy hy
      linarith
    rw [c x (by rw [hm]; exact min_le_left _ _), c b (by rw [hm]; exact min_le_right _ _)]
  obtain ⟨A, hA⟩ : ∃ A, A = a b * s' b - a1 b * s b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = a b * r' b - a1 b * r b := ⟨_, rfl⟩
  have e : ∀ x, 0 < x → w * a x = A * r x - B * s x := fun x hx => by
    rw [cramer (F := a x) (F' := a1 x) (W x), wc hs x hx, wc hr x hx, hA, hB]
  have hB0 : B = 0 := by
    have t : Tendsto (fun x => |A * r x - w * a x|) atTop (𝓝 0) := by
      have := ((rt.const_mul A).sub (h0.const_mul w)).abs
      rw [mul_zero, mul_zero, sub_zero, abs_zero] at this
      exact this
    have k : |B| ≤ 0 := by
      refine ge_of_tendsto t ?_
      filter_upwards [eventually_ge_atTop b] with x hx
      have e1 := e x (hb0.trans_le hx)
      rw [show A * r x - w * a x = B * s x by linarith, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) ((B0 x hx).2.trans (le_abs_self _))
    exact abs_nonpos_iff.1 k
  refine ⟨A / w, fun x hx => ?_⟩
  have e1 := e x hx
  rw [hB0, zero_mul, sub_zero] at e1
  field_simp
  linarith

/-- XV.8 (c)（定理・重）：どの ε > 0 でも、無限集合 S と、c ∈ S について E_c、φ_c、D_c があって
    (1) ε²φ_c″ = ((1 − f²)² − E_c)φ_c、正規直交、L² で完全
    (2) ε²D_c″ = (x² − E_c)D_c、x → ∞ で D_c → 0
    (3) 積 D_c(x)φ_c(f) は方程式 ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ の解
    (4) 有限和 Σ α_c D_c φ_c は状態。0 になるのは α = 0 のときだけ（だから状態の空間は無限次元）
    (5) どの状態も、ただ一つの係数 α で Ψ_x = Σ_c α_c D_c(x)φ_c（x > 0、L² で収束） -/
theorem uniform_states {ε : ℝ} (hε : 0 < ε) : ∃ (S : Set ℝ) (E : S → ℝ) (φ φ' D D' : S → ℝ → ℝ) (e : S → L2R),
    S.Infinite ∧ Function.Injective E ∧
    (∀ c, (∀ f, HasDerivAt (φ c) (φ' c f) f ∧ HasDerivAt (φ' c) ((pot f - E c) / ε ^ 2 * φ c f) f) ∧
      (e c : ℝ → ℝ) =ᵐ[volume] φ c) ∧
    (∀ c d, ∫ f, φ c f * φ d f = if c = d then 1 else 0) ∧
    (∀ g : L2R, (∀ c, (inner (e c) g : ℝ) = 0) → g = 0) ∧
    (∀ c, (∀ x, HasDerivAt (D c) (D' c x) x ∧ HasDerivAt (D' c) ((x ^ 2 - E c) / ε ^ 2 * D c x) x) ∧
      Tendsto (D c) atTop (𝓝 0) ∧ ∃ x, 0 < x ∧ D c x ≠ 0) ∧
    (∀ c x f, ε ^ 2 * ((x ^ 2 - E c) / ε ^ 2 * D c x * φ c f - D c x * ((pot f - E c) / ε ^ 2 * φ c f))
      = (x ^ 2 - pot f) * (D c x * φ c f)) ∧
    (∀ α : S →₀ ℝ, IsState ε (fun x => α.sum fun c a => (a * D c x) • e c) ∧
      ((∀ x, 0 < x → (α.sum fun c a => (a * D c x) • e c) = 0) → α = 0)) ∧
    ∀ Ψ : ℝ → L2R, IsState ε Ψ → ∃! α : S → ℝ, ∀ x, 0 < x → HasSum (fun c => (α c * D c x) • e c) (Ψ x) := by
  have hq := qf_conf hε
  have hε2 : ε ^ 2 ≠ 0 := by positivity
  obtain ⟨S, φ, hS, h1, ho, hc⟩ := confining_spectrum hq
  choose hs mem using h1
  choose φ' hφ using hs
  let E : S → ℝ := fun c => ε ^ 2 * c - sh0 ε
  have hE : ∀ (c : S) f, qf ε f - c = (pot f - E c) / ε ^ 2 := fun c f => by
    show (pot f + sh0 ε) / ε ^ 2 - c = (pot f - (ε ^ 2 * c - sh0 ε)) / ε ^ 2
    field_simp
    ring
  choose D D' hD Dt Dn Du using fun c : S => clock_solution hε (E c)
  let e : S → L2R := fun c => (mem c).toLp _
  have ip : ∀ c (g : L2R), (inner (e c) g : ℝ) = ∫ f, φ c f * g f := fun c g => (int_eq_inner (mem c) g).symm
  have oe : ∀ c d, (inner (e c) (e d) : ℝ) = if c = d then 1 else 0 := fun c d => by
    rw [ip, ← ho c d]
    refine integral_congr_ae ?_
    filter_upwards [(mem d).coeFn_toLp] with f hf
    show φ c f * (mem d).toLp _ f = _
    rw [hf]
  have hon : Orthonormal ℝ e := orthonormal_iff_ite.2 oe
  have cm : ∀ g : L2R, (∀ c, (inner (e c) g : ℝ) = 0) → g = 0 := fun g hg =>
    (Lp.eq_zero_iff_ae_eq_zero).2 (hc g (Lp.memℒp g) fun c => by rw [← ip, hg])
  -- 定義域の関数と φ_c の対
  have pair : ∀ (c : S) (χ χ1 χ2 : ℝ → ℝ), (∀ f, HasDerivAt χ (χ1 f) f) → (∀ f, HasDerivAt χ1 (χ2 f) f) → Continuous χ2 →
      Memℒp χ 2 (volume : Measure ℝ) → Memℒp (fun f => ε ^ 2 * χ2 f - pot f * χ f) 2 (volume : Measure ℝ) →
      ∫ f, (ε ^ 2 * χ2 f - pot f * χ f) * φ c f = -E c * ∫ f, χ f * φ c f := by
    intro c χ χ1 χ2 d1 d2 c2 m1 m2
    have e1 : (fun f => -χ2 f + qf ε f * χ f) = fun f => (-(1 / ε ^ 2)) * (ε ^ 2 * χ2 f - pot f * χ f) + sh0 ε / ε ^ 2 * χ f :=
      funext fun f => by
        unfold qf
        field_simp
        ring
    have m3 : Memℒp (fun f => -χ2 f + qf ε f * χ f) 2 (volume : Measure ℝ) := by
      rw [e1]
      exact (m2.const_mul _).add (m1.const_mul _)
    have k := domain_symm hq d1 d2 c2 m1 m3 (hφ c) (mem c)
    have i1 : Integrable fun f => χ f * φ c f := mul_int m1 (mem c)
    have i2 : Integrable fun f => (-χ2 f + qf ε f * χ f) * φ c f := mul_int m3 (mem c)
    have e2 : ∀ f, (ε ^ 2 * χ2 f - pot f * χ f) * φ c f
        = -(ε ^ 2) * ((-χ2 f + qf ε f * χ f) * φ c f) + sh0 ε * (χ f * φ c f) := fun f => by
      unfold qf
      field_simp
      ring
    simp_rw [e2]
    rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_mul_left, integral_mul_left, k]
    show _ = -(ε ^ 2 * c - sh0 ε) * _
    ring
  have single : ∀ (c : S) (a : ℝ), IsState ε fun x => (a * D c x) • e c := by
    intro c a
    refine ⟨fun χ χ1 χ2 d1 d2 c2 m1 m2 => ?_, ?_⟩
    · have ev : ∀ {θ : ℝ → ℝ}, Memℒp θ 2 (volume : Measure ℝ) → ∀ x, ∫ f, θ f * ((a * D c x) • e c : L2R) f
          = D c x * (a * ∫ f, θ f * φ c f) := fun {θ} hθ x => by
        have k : (inner (hθ.toLp θ) (e c) : ℝ) = ∫ f, θ f * φ c f := by
          rw [← int_eq_inner hθ]
          refine integral_congr_ae ?_
          filter_upwards [(mem c).coeFn_toLp] with f hf
          show θ f * (mem c).toLp _ f = _
          rw [hf]
        rw [int_eq_inner hθ, real_inner_smul_right, k]
        ring
      refine ⟨fun x => D' c x * (a * ∫ f, χ f * φ c f), fun x => (x ^ 2 - E c) / ε ^ 2 * D c x * (a * ∫ f, χ f * φ c f),
        fun x _ => ⟨?_, ((hD c x).2).mul_const _, ?_⟩⟩
      · exact (((hD c x).1).mul_const _).congr_of_eventuallyEq (Eventually.of_forall (ev m1))
      · rw [ev m1, ev m2, pair c χ χ1 χ2 d1 d2 c2 m1 m2]
        field_simp
        ring
    · have k : ∀ x, ‖(a * D c x) • e c‖ = |a * D c x| := fun x => by rw [norm_smul, hon.1 c, mul_one, Real.norm_eq_abs]
      simp_rw [k]
      have t := ((Dt c).const_mul a).abs
      rw [mul_zero, abs_zero] at t
      exact t
  refine ⟨S, E, φ, φ', D, D', e, hS, ?_, fun c => ⟨fun f => ⟨(hφ c f).1, ?_⟩, (mem c).coeFn_toLp⟩, ho, cm,
    fun c => ⟨fun x => hD c x, Dt c, Dn c⟩, fun c x f => ?_, fun α => ⟨?_, fun h0 => ?_⟩, fun Ψ hΨ => ?_⟩
  · intro c d hcd
    have h2 : ε ^ 2 * (c : ℝ) - sh0 ε = ε ^ 2 * d - sh0 ε := hcd
    exact Subtype.ext (mul_left_cancel₀ hε2 (by linarith))
  · rw [← hE]
    exact (hφ c f).2
  · field_simp
    ring
  · refine @Finsupp.induction_linear _ _ _ (fun α : S →₀ ℝ => IsState ε fun x => α.sum fun c a => (a * D c x) • e c) α ?_ ?_ ?_
    · simp only [Finsupp.sum_zero_index]
      exact IsState.zero ε
    · intro α β hα hβ
      beta_reduce at hα hβ ⊢
      have k : (fun x => (α + β).sum fun c a => (a * D c x) • e c)
          = fun x => (α.sum fun c a => (a * D c x) • e c) + β.sum fun c a => (a * D c x) • e c := funext fun x =>
        Finsupp.sum_add_index' (fun c => by rw [zero_mul, zero_smul]) fun c a b => by rw [add_mul, add_smul]
      rw [k]
      exact hα.add hβ
    · intro c a
      beta_reduce
      have k : (fun x => (Finsupp.single c a).sum fun c a => (a * D c x) • e c) = fun x => (a * D c x) • e c :=
        funext fun x => Finsupp.sum_single_index (by rw [zero_mul, zero_smul])
      rw [k]
      exact single c a
  · refine Finsupp.ext fun d => ?_
    obtain ⟨x, hx, hne⟩ := Dn d
    have k := congrArg (fun v => (inner (e d) v : ℝ)) (h0 x hx)
    beta_reduce at k
    rw [inner_zero_right, Finsupp.sum, inner_sum] at k
    have k2 : ∀ c ∈ α.support, (inner (e d) ((α c * D c x) • e c) : ℝ) = if d = c then α c * D c x else 0 := fun c _ => by
      rw [real_inner_smul_right, oe]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl k2, Finset.sum_ite_eq] at k
    show α d = 0
    by_contra hn
    rw [if_pos (Finsupp.mem_support_iff.2 hn)] at k
    exact (mul_ne_zero hn hne) k
  · -- 係数
    have co : ∀ c : S, ∃ α : ℝ, ∀ x, 0 < x → (inner (e c) (Ψ x) : ℝ) = α * D c x := by
      intro c
      have cφ : Continuous (φ c) := continuous_iff_continuousAt.2 fun f => (hφ c f).1.continuousAt
      have e3 : (fun f => ε ^ 2 * ((qf ε f - c) * φ c f) - pot f * φ c f) = fun f => -E c * φ c f := funext fun f => by
        rw [hE]
        field_simp
        ring
      obtain ⟨a1, a2, ha⟩ := hΨ.eq (φ c) (φ' c) (fun f => (qf ε f - c) * φ c f) (fun f => (hφ c f).1) (fun f => (hφ c f).2)
        ((hq.cont.sub continuous_const).mul cφ) (mem c) (by rw [e3]; exact (mem c).const_mul _)
      have h2 : ∀ x, 0 < x → HasDerivAt (fun x => ∫ f, φ c f * Ψ x f) (a1 x) x ∧
          HasDerivAt a1 ((x ^ 2 - E c) / ε ^ 2 * ∫ f, φ c f * Ψ x f) x := fun x hx => by
        obtain ⟨p1, p2, p3⟩ := ha x hx
        refine ⟨p1, p2.congr_deriv ?_⟩
        have e4 : ∀ f, (ε ^ 2 * ((qf ε f - c) * φ c f) - pot f * φ c f) * Ψ x f = -E c * (φ c f * Ψ x f) := fun f => by
          rw [show ε ^ 2 * ((qf ε f - c) * φ c f) - pot f * φ c f = -E c * φ c f from congrFun e3 f, mul_assoc]
        simp_rw [e4] at p3
        rw [integral_mul_left] at p3
        field_simp
        linarith
      have t0 : Tendsto (fun x => ∫ f, φ c f * Ψ x f) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun x => ?_) hΨ.decay
        rw [← ip]
        refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [hon.1 c, one_mul]
      obtain ⟨α, hα⟩ := Du c _ a1 h2 t0
      exact ⟨α, fun x hx => by rw [ip, hα x hx]⟩
    choose α hα using co
    refine ⟨α, fun x hx => ?_, fun β hβ => funext fun c => ?_⟩
    · have hsp : (Submodule.span ℝ (range e))ᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun g hg =>
        cm g fun c => (Submodule.mem_orthogonal _ g).1 hg (e c) (Submodule.subset_span ⟨c, rfl⟩)
      let b : HilbertBasis S ℝ L2R := HilbertBasis.mkOfOrthogonalEqBot hon hsp
      have hb : (b : S → L2R) = e := HilbertBasis.coe_mkOfOrthogonalEqBot hon hsp
      have k := b.hasSum_repr (Ψ x)
      have k5 : (fun c => b.repr (Ψ x) c • b c) = fun c => (α c * D c x) • e c := funext fun c => by
        rw [HilbertBasis.repr_apply_apply, hb, hα c x hx]
      rw [← k5]
      exact k
    · obtain ⟨x, hx, hne⟩ := Dn c
      have k := (innerSL ℝ (e c)).hasSum (hβ x hx)
      have k2 : (fun d => innerSL ℝ (e c) ((β d * D d x) • e d)) = fun d => if d = c then β c * D c x else 0 := funext fun d => by
        rw [innerSL_apply, real_inner_smul_right, oe]
        by_cases hd : c = d
        · subst hd
          rw [if_pos rfl, if_pos rfl, mul_one]
        · rw [if_neg hd, if_neg (Ne.symm hd), mul_zero]
      have k3 : HasSum (fun d => if d = c then β c * D c x else 0) ((inner (e c) (Ψ x) : ℝ)) := by
        rw [← k2]
        exact k
      have k4 := k3.unique (hasSum_ite_eq c (β c * D c x))
      rw [hα c x hx] at k4
      exact (mul_right_cancel₀ hne k4).symm

end CFT.UniformStates
