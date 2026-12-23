/-
  鍵 K2（XV.21）の見出し：縮約した 2 次元の Dirac 場の準位とゼロモード。

  `TwistDirac2D` により、共形の枠 −dη² + dρ² + r²dΩ² の球対称な Dirac 場 Ψ = (uε + v(x̂·σ)ε)/r は、質量 m = W/r の
  2 次元の Dirac 場 (u, v) になる。
  1. 帽子（r = sin χ、W = cos χ、m = cot χ）で e^{−iEη} の形の解：u′ = iEv + mu、v′ = iEu − mv。
     このとき u″ = −(E² + 1)u。u, v が両方の極で 0 に近づく解（Ψ が極で有界なら成り立つ）で 0 でないものがあるのは
     E² = n² − 1（n = 1, 2, …）のときに限り、u = c sin nχ（`cap_levels_iff`・`cap_mode_unique`）。
     n = 1 が E = 0 のゼロモード u = sin χ、v = 0。n = 2 が E = ±√3。
  2. W = r′ なら、静的な解（E = 0）は u = c r、v = c′/r に限る（`static_solution`）。
  3. ダンベル（帽子・首・帽子、`TwistDumbbellExample`）では、m = W/r は左の帽子で正、首で 0、右の帽子で負。
     ゼロモード u = r は首の上で最大値 1 をとり、その上で定数、帽子では 1 より小さい（`dumbbell_mass_and_mode`）。
  帽子の準位は、両方の極で正則な（S³ 全体の）帽子のもの。首のあるダンベルの準位は別。r = 1 は断面での首の半径で、首では W = 0 なので
  枠の取り方によらず m = 0。4 次元の作用素からの段と、`CapSol` と Weyl 方程式の同値は `TwistDiracAssembly`。
  E は実数。無限個の準位の完全性（L² の基底）は扱わない。
-/
import CFT.Quantum.TwistDirac2D
import CFT.Quantum.TwistDumbbellExample

namespace CFT.TwistDirac -- 2 次元の Dirac 場の準位（XV.21、鍵 K2）

open Set Filter Topology CFT.FrameDirac CFT.BridgeTwist

/-! ### 1. 帽子の準位 -/

/-- cot χ の微分は −1/sin²χ（補題・軽） -/
theorem cot_hasDeriv {χ : ℝ} (hs : Real.sin χ ≠ 0) :
    HasDerivAt (fun t => Real.cos t / Real.sin t) (-(1 / Real.sin χ ^ 2)) χ := by
  refine ((Real.hasDerivAt_cos χ).div (Real.hasDerivAt_sin χ) hs).congr_deriv ?_
  rw [← neg_div]
  congr 1
  linear_combination -(Real.sin_sq_add_cos_sq χ)

/-- 帽子の上のエネルギー E の解：u′ = iEv + mu、v′ = iEu − mv（m = cot χ、0 < χ < π、定義） -/
def CapSol (E : ℝ) (u v : ℝ → ℂ) : Prop := ∀ χ ∈ Ioo 0 Real.pi,
  HasDerivAt u (Complex.I * E * v χ + ((Real.cos χ / Real.sin χ : ℝ) : ℂ) * u χ) χ ∧
    HasDerivAt v (Complex.I * E * u χ - ((Real.cos χ / Real.sin χ : ℝ) : ℂ) * v χ) χ

/-- 両方の極で 0 に近づく（定義） -/
def PoleZero (u : ℝ → ℂ) : Prop := Tendsto u (𝓝[>] 0) (𝓝 0) ∧ Tendsto u (𝓝[<] Real.pi) (𝓝 0)

/-- 定理（重）：帽子の解で u が両端で 0 に近づくものは、ω = √(E² + 1) として u = c sin ωχ、c sin ωπ = 0 -/
theorem cap_u_form {E : ℝ} {u v : ℝ → ℂ} (h : CapSol E u v) (hu : PoleZero u) :
    ∃ c : ℂ, (∀ χ ∈ Ioo 0 Real.pi, u χ = c * ((Real.sin (√(E ^ 2 + 1) * χ) : ℝ) : ℂ)) ∧
      c * ((Real.sin (√(E ^ 2 + 1) * Real.pi) : ℝ) : ℂ) = 0 := by
  have hw : 0 < E ^ 2 + 1 := by positivity
  have hω0 : 0 < √(E ^ 2 + 1) := Real.sqrt_pos.mpr hw
  have hω2 : √(E ^ 2 + 1) ^ 2 = E ^ 2 + 1 := Real.sq_sqrt hw.le
  generalize √(E ^ 2 + 1) = ω at hω0 hω2 ⊢
  have hωC : ((ω : ℝ) : ℂ) ^ 2 = (E : ℂ) ^ 2 + 1 := by exact_mod_cast hω2
  have hωn : ((ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω0.ne'
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have ds : ∀ χ : ℝ, HasDerivAt (fun t : ℝ => ((Real.sin (ω * t) : ℝ) : ℂ)) ((Real.cos (ω * χ) * ω : ℝ) : ℂ) χ := fun χ =>
    (((Real.hasDerivAt_sin (ω * χ)).comp χ ((hasDerivAt_id' χ).const_mul ω)).congr_deriv (by rw [mul_one])).ofReal_comp
  have dc : ∀ χ : ℝ, HasDerivAt (fun t : ℝ => ((Real.cos (ω * t) : ℝ) : ℂ)) ((-Real.sin (ω * χ) * ω : ℝ) : ℂ) χ := fun χ =>
    (((Real.hasDerivAt_cos (ω * χ)).comp χ ((hasDerivAt_id' χ).const_mul ω)).congr_deriv (by rw [mul_one])).ofReal_comp
  have csq : ∀ χ : ℝ, ((Real.sin (ω * χ) : ℝ) : ℂ) ^ 2 + ((Real.cos (ω * χ) : ℝ) : ℂ) ^ 2 = 1 := fun χ => by
    exact_mod_cast Real.sin_sq_add_cos_sq (ω * χ)
  -- u の微分 p と、その微分 −ω²u
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = fun χ => Complex.I * E * v χ + ((Real.cos χ / Real.sin χ : ℝ) : ℂ) * u χ := ⟨_, rfl⟩
  have du : ∀ χ ∈ Ioo 0 Real.pi, HasDerivAt u (p χ) χ := fun χ hχ => by
    rw [hp]
    exact (h χ hχ).1
  have dp : ∀ χ ∈ Ioo 0 Real.pi, HasDerivAt p (-(((ω : ℝ) : ℂ) ^ 2) * u χ) χ := by
    intro χ hχ
    have hs : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
    have k := ((h χ hχ).2.const_mul (Complex.I * E)).add ((cot_hasDeriv hs).ofReal_comp.mul (h χ hχ).1)
    rw [hp]
    refine k.congr_deriv ?_
    have q : ((-(1 / Real.sin χ ^ 2) : ℝ) : ℂ) + ((Real.cos χ / Real.sin χ : ℝ) : ℂ) ^ 2 = -1 := by
      have q' : -(1 / Real.sin χ ^ 2) + (Real.cos χ / Real.sin χ) ^ 2 = -1 := by
        rw [div_pow, ← sub_eq_neg_add, ← sub_div, div_eq_iff (pow_ne_zero 2 hs)]
        linear_combination Real.sin_sq_add_cos_sq χ
      exact_mod_cast q'
    rw [hωC]
    linear_combination (u χ) * q + ((E : ℂ) ^ 2 * u χ) * hI
  -- 二つの保存量
  have cA : ∀ χ ∈ Ioo 0 Real.pi, HasDerivAt (fun t => ((ω : ℝ) : ℂ) * u t * ((Real.sin (ω * t) : ℝ) : ℂ)
      + p t * ((Real.cos (ω * t) : ℝ) : ℂ)) 0 χ := by
    intro χ hχ
    refine ((((du χ hχ).const_mul ((ω : ℝ) : ℂ)).mul (ds χ)).add ((dp χ hχ).mul (dc χ))).congr_deriv ?_
    push_cast
    ring1
  have cB : ∀ χ ∈ Ioo 0 Real.pi, HasDerivAt (fun t => ((ω : ℝ) : ℂ) * u t * ((Real.cos (ω * t) : ℝ) : ℂ)
      - p t * ((Real.sin (ω * t) : ℝ) : ℂ)) 0 χ := by
    intro χ hχ
    refine ((((du χ hχ).const_mul ((ω : ℝ) : ℂ)).mul (dc χ)).sub ((dp χ hχ).mul (ds χ))).congr_deriv ?_
    push_cast
    ring1
  have hm : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨A, hA⟩ : ∃ A : ℂ, ∀ χ ∈ Ioo 0 Real.pi, ((ω : ℝ) : ℂ) * u χ * ((Real.sin (ω * χ) : ℝ) : ℂ)
      + p χ * ((Real.cos (ω * χ) : ℝ) : ℂ) = A := ⟨_, fun χ hχ => const_on_Ioo cA hχ hm⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ∀ χ ∈ Ioo 0 Real.pi, ((ω : ℝ) : ℂ) * u χ * ((Real.cos (ω * χ) : ℝ) : ℂ)
      - p χ * ((Real.sin (ω * χ) : ℝ) : ℂ) = B := ⟨_, fun χ hχ => const_on_Ioo cB hχ hm⟩
  have form : ∀ χ ∈ Ioo 0 Real.pi, ((ω : ℝ) : ℂ) * u χ
      = A * ((Real.sin (ω * χ) : ℝ) : ℂ) + B * ((Real.cos (ω * χ) : ℝ) : ℂ) := by
    intro χ hχ
    rw [← hA χ hχ, ← hB χ hχ]
    linear_combination (-(((ω : ℝ) : ℂ) * u χ)) * csq χ
  have cont : Continuous fun t : ℝ => A * ((Real.sin (ω * t) : ℝ) : ℂ) + B * ((Real.cos (ω * t) : ℝ) : ℂ) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  -- 左の端
  have hB0 : B = 0 := by
    have l1 : Tendsto (fun t => ((ω : ℝ) : ℂ) * u t) (𝓝[>] 0) (𝓝 (((ω : ℝ) : ℂ) * 0)) := hu.1.const_mul _
    have l2 : Tendsto (fun t => ((ω : ℝ) : ℂ) * u t) (𝓝[>] 0)
        (𝓝 (A * ((Real.sin (ω * 0) : ℝ) : ℂ) + B * ((Real.cos (ω * 0) : ℝ) : ℂ))) := by
      refine ((cont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, Real.pi_pos⟩ : (0 : ℝ) ∈ Ico 0 Real.pi)] with t ht
      exact (form t ht).symm
    have k := tendsto_nhds_unique l1 l2
    rw [mul_zero, mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_add,
      mul_one] at k
    exact k.symm
  -- 右の端
  have hAπ : A * ((Real.sin (ω * Real.pi) : ℝ) : ℂ) = 0 := by
    have l1 : Tendsto (fun t => ((ω : ℝ) : ℂ) * u t) (𝓝[<] Real.pi) (𝓝 (((ω : ℝ) : ℂ) * 0)) := hu.2.const_mul _
    have l2 : Tendsto (fun t => ((ω : ℝ) : ℂ) * u t) (𝓝[<] Real.pi)
        (𝓝 (A * ((Real.sin (ω * Real.pi) : ℝ) : ℂ) + B * ((Real.cos (ω * Real.pi) : ℝ) : ℂ))) := by
      refine ((cont.tendsto Real.pi).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsWithin_Iio (⟨Real.pi_pos, le_rfl⟩ : Real.pi ∈ Ioc 0 Real.pi)] with t ht
      exact (form t ht).symm
    have k := tendsto_nhds_unique l1 l2
    rw [hB0, mul_zero, zero_mul, add_zero] at k
    exact k.symm
  refine ⟨A / ((ω : ℝ) : ℂ), fun χ hχ => ?_, ?_⟩
  · have k := form χ hχ
    rw [hB0, zero_mul, add_zero] at k
    rw [div_mul_eq_mul_div, eq_div_iff hωn, ← k, mul_comm]
  · rw [div_mul_eq_mul_div, hAπ, zero_div]

/-- 定理（重）：帽子の解で u, v が両方の極で 0 に近づき、0 でないものがあれば、E² = n² − 1（n ≥ 1）で u = c sin nχ、c ≠ 0 -/
theorem cap_mode_unique {E : ℝ} {u v : ℝ → ℂ} (h : CapSol E u v) (hu : PoleZero u) (hv : PoleZero v)
    (hne : ∃ χ ∈ Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ E ^ 2 = (n : ℝ) ^ 2 - 1 ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ χ ∈ Ioo 0 Real.pi, u χ = c * ((Real.sin (n * χ) : ℝ) : ℂ) := by
  obtain ⟨c, hc, hcπ⟩ := cap_u_form h hu
  have hw : 0 < E ^ 2 + 1 := by positivity
  have hω0 : 0 < √(E ^ 2 + 1) := Real.sqrt_pos.mpr hw
  have hω2 : √(E ^ 2 + 1) ^ 2 = E ^ 2 + 1 := Real.sq_sqrt hw.le
  have hc0 : c ≠ 0 := by
    intro h0
    have u0 : ∀ χ ∈ Ioo 0 Real.pi, u χ = 0 := fun χ hχ => by rw [hc χ hχ, h0, zero_mul]
    have v0 : ∀ χ ∈ Ioo 0 Real.pi, v χ = 0 := by
      intro χ hχ
      by_cases hE : E = 0
      · -- E = 0 では v sin χ が定数で、端で 0
        have dv : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt (fun s => v s * ((Real.sin s : ℝ) : ℂ)) 0 t := by
          intro t ht
          have hs : ((Real.sin t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
          refine ((h t ht).2.mul (Real.hasDerivAt_sin t).ofReal_comp).congr_deriv ?_
          rw [hE, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_div]
          show -(((Real.cos t : ℝ) : ℂ) / ((Real.sin t : ℝ) : ℂ) * v t) * ((Real.sin t : ℝ) : ℂ)
            + v t * ((Real.cos t : ℝ) : ℂ) = 0
          rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hs]
          ring1
        have l1 : Tendsto (fun s => v s * ((Real.sin s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 * ((Real.sin 0 : ℝ) : ℂ))) :=
          hv.1.mul (((Complex.continuous_ofReal.comp Real.continuous_sin).tendsto 0).mono_left nhdsWithin_le_nhds)
        have l2 : Tendsto (fun s => v s * ((Real.sin s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (v χ * ((Real.sin χ : ℝ) : ℂ))) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, Real.pi_pos⟩ : (0 : ℝ) ∈ Ico 0 Real.pi)] with t ht
          exact const_on_Ioo dv hχ ht
        have k := tendsto_nhds_unique l2 l1
        rw [zero_mul] at k
        exact (mul_eq_zero.mp k).resolve_right (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne')
      · have d0 : HasDerivAt u 0 χ := by
          refine (hasDerivAt_const χ (0 : ℂ)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds hχ] with t ht
          exact u0 t ht
        have k := d0.unique (h χ hχ).1
        rw [u0 χ hχ, mul_zero, add_zero] at k
        exact (mul_eq_zero.mp k.symm).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hE))
    obtain ⟨χ, hχ, hh⟩ := hne
    exact hh.elim (fun k => k (u0 χ hχ)) (fun k => k (v0 χ hχ))
  have hs : Real.sin (√(E ^ 2 + 1) * Real.pi) = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hcπ).resolve_left hc0)
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hs
  have hz' : (z : ℝ) = √(E ^ 2 + 1) := mul_right_cancel₀ Real.pi_pos.ne' hz
  have zpos : 0 < z := by
    have : (0 : ℝ) < (z : ℝ) := by rw [hz']; exact hω0
    exact_mod_cast this
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le zpos.le
  have hnr : (n : ℝ) = √(E ^ 2 + 1) := by
    rw [← hz', hn]
    norm_cast
  refine ⟨n, by omega, ?_, c, hc0, fun χ hχ => ?_⟩
  · rw [hnr, hω2]
    ring1
  · rw [hc χ hχ, hnr]

/-- 補題（中）：f(a) = g(a) = 0、g′(a) ≠ 0 なら f/g → f′(a)/g′(a) -/
theorem ratio_tendsto {f g : ℝ → ℝ} {a f' g' : ℝ} (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) (f0 : f a = 0)
    (g0 : g a = 0) (h : g' ≠ 0) : Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 (f' / g')) := by
  have k := (hasDerivAt_iff_tendsto_slope.mp hf).div (hasDerivAt_iff_tendsto_slope.mp hg) h
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx
  show slope f a x / slope g a x = f x / g x
  rw [slope_def_field, slope_def_field, f0, g0, sub_zero, sub_zero, div_div_div_cancel_right₀ hxa]

/-- 準位 n の相方の成分 w = n cos nχ − cot χ sin nχ（v = −(i/E)w、定義） -/
noncomputable def capW (n : ℕ) (χ : ℝ) : ℝ := n * Real.cos (n * χ) - Real.cos χ * (Real.sin (n * χ) / Real.sin χ)

/-- 補題（中）：w は両方の極で 0 に近づく -/
theorem capW_tendsto (n : ℕ) : Tendsto (capW n) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (capW n) (𝓝[<] Real.pi) (𝓝 0) := by
  have dn : ∀ χ : ℝ, HasDerivAt (fun t : ℝ => Real.sin (n * t)) (Real.cos (n * χ) * n) χ := fun χ =>
    ((Real.hasDerivAt_sin (n * χ)).comp χ ((hasDerivAt_id' χ).const_mul (n : ℝ))).congr_deriv (by rw [mul_one])
  have cc : ∀ a : ℝ, Tendsto (fun χ : ℝ => (n : ℝ) * Real.cos (n * χ)) (𝓝[≠] a) (𝓝 (n * Real.cos (n * a))) := fun a =>
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).tendsto a).mono_left
      nhdsWithin_le_nhds
  have c1 : ∀ a : ℝ, Tendsto Real.cos (𝓝[≠] a) (𝓝 (Real.cos a)) := fun a =>
    (Real.continuous_cos.tendsto a).mono_left nhdsWithin_le_nhds
  constructor
  · have r := ratio_tendsto (dn 0) (Real.hasDerivAt_sin 0) (by rw [mul_zero, Real.sin_zero]) Real.sin_zero
      (by rw [Real.cos_zero]; exact one_ne_zero)
    have k := (cc 0).sub ((c1 0).mul r)
    have e : (n : ℝ) * Real.cos (n * 0) - Real.cos 0 * (Real.cos (n * 0) * n / Real.cos 0) = 0 := by
      rw [mul_zero, Real.cos_zero]
      ring1
    rw [e] at k
    exact k.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
  · have r := ratio_tendsto (dn Real.pi) (Real.hasDerivAt_sin Real.pi) (Real.sin_nat_mul_pi n) Real.sin_pi
      (by rw [Real.cos_pi]; norm_num)
    have k := (cc Real.pi).sub ((c1 Real.pi).mul r)
    have e : (n : ℝ) * Real.cos (n * Real.pi) - Real.cos Real.pi * (Real.cos (n * Real.pi) * n / Real.cos Real.pi) = 0 := by
      rw [Real.cos_pi]
      ring1
    rw [e] at k
    exact k.mono_left (nhdsWithin_mono Real.pi fun x hx => ne_of_lt hx)

/-- 定理（重）：n ≥ 1、E² = n² − 1 なら u = sin nχ、v = −(i/E)w は帽子の解で、両方の極で 0 に近づく
    （n = 1 では E = 0、v = 0） -/
theorem cap_mode_exists {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE : E ^ 2 = (n : ℝ) ^ 2 - 1) :
    CapSol E (fun χ => ((Real.sin (n * χ) : ℝ) : ℂ)) (fun χ => -(Complex.I / E) * ((capW n χ : ℝ) : ℂ)) ∧
    PoleZero (fun χ => ((Real.sin (n * χ) : ℝ) : ℂ)) ∧ PoleZero (fun χ => -(Complex.I / E) * ((capW n χ : ℝ) : ℂ)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have dn : ∀ χ : ℝ, HasDerivAt (fun t : ℝ => Real.sin (n * t)) (Real.cos (n * χ) * n) χ := fun χ =>
    ((Real.hasDerivAt_sin (n * χ)).comp χ ((hasDerivAt_id' χ).const_mul (n : ℝ))).congr_deriv (by rw [mul_one])
  have dcn : ∀ χ : ℝ, HasDerivAt (fun t : ℝ => (n : ℝ) * Real.cos (n * t)) (-(n : ℝ) ^ 2 * Real.sin (n * χ)) χ := fun χ =>
    (((Real.hasDerivAt_cos (n * χ)).comp χ ((hasDerivAt_id' χ).const_mul (n : ℝ))).const_mul (n : ℝ)).congr_deriv (by ring1)
  refine ⟨fun χ hχ => ?_, ?_, ?_⟩
  · have hs : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
    have hsC : ((Real.sin χ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    -- w = n cos nχ − cot χ sin nχ の微分
    have wD : HasDerivAt (capW n) (-(E ^ 2) * Real.sin (n * χ) - Real.cos χ / Real.sin χ * capW n χ) χ := by
      have k := (dcn χ).sub ((Real.hasDerivAt_cos χ).mul ((dn χ).div (Real.hasDerivAt_sin χ) hs))
      refine k.congr_deriv ?_
      rw [hE]
      unfold capW
      field_simp
      ring1
    by_cases h0 : E = 0
    · have n1 : n = 1 := by
        have q : (n : ℝ) ^ 2 = 1 := by
          rw [h0] at hE
          linarith
        have q' : n ^ 2 = 1 := by exact_mod_cast q
        nlinarith
      subst n1
      subst h0
      have z : ∀ y : ℂ, -(Complex.I / ((0 : ℝ) : ℂ)) * y = 0 := fun y => by
        rw [Complex.ofReal_zero, div_zero, neg_zero, zero_mul]
      constructor
      · refine (dn χ).ofReal_comp.congr_deriv ?_
        beta_reduce
        rw [z, mul_zero, zero_add, Nat.cast_one, one_mul, mul_one, ← Complex.ofReal_mul, div_mul_cancel₀ _ hs]
      · have k : (fun t => -(Complex.I / ((0 : ℝ) : ℂ)) * ((capW 1 t : ℝ) : ℂ)) = fun _ => 0 := by
          funext t
          exact z _
        rw [k]
        refine (hasDerivAt_const χ (0 : ℂ)).congr_deriv ?_
        rw [Complex.ofReal_zero, mul_zero, zero_mul, mul_zero, sub_zero]
    · have hEC : ((E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      constructor
      · refine (dn χ).ofReal_comp.congr_deriv ?_
        have w1 : ((capW n χ : ℝ) : ℂ) + ((Real.cos χ / Real.sin χ : ℝ) : ℂ) * ((Real.sin (n * χ) : ℝ) : ℂ)
            = ((Real.cos (n * χ) * n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1
          unfold capW
          ring1
        rw [← w1]
        have q : Complex.I * (E : ℂ) * (-(Complex.I / E) * ((capW n χ : ℝ) : ℂ)) = ((capW n χ : ℝ) : ℂ) := by
          have hE' : ((E : ℝ) : ℂ) * ((E : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hEC
          rw [div_eq_mul_inv]
          linear_combination (-(Complex.I * Complex.I) * ((capW n χ : ℝ) : ℂ)) * hE' - ((capW n χ : ℝ) : ℂ) * hI
        beta_reduce
        rw [q]
      · refine (wD.ofReal_comp.const_mul (-(Complex.I / (E : ℂ)))).congr_deriv ?_
        beta_reduce
        rw [Complex.ofReal_sub, Complex.ofReal_mul (-(E ^ 2)), Complex.ofReal_mul (Real.cos χ / Real.sin χ), Complex.ofReal_neg,
          Complex.ofReal_pow]
        generalize ((capW n χ : ℝ) : ℂ) = w
        generalize ((Real.sin (n * χ) : ℝ) : ℂ) = S
        generalize ((Real.cos χ / Real.sin χ : ℝ) : ℂ) = m
        field_simp
        ring1
  · have ct : Continuous fun χ : ℝ => ((Real.sin (n * χ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    constructor
    · have k := (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [mul_zero, Real.sin_zero, Complex.ofReal_zero] at k
    · have k := (ct.tendsto Real.pi).mono_left (nhdsWithin_le_nhds (s := Iio Real.pi))
      rwa [Real.sin_nat_mul_pi, Complex.ofReal_zero] at k
  · have l : ∀ F : Filter ℝ, Tendsto (capW n) F (𝓝 0) →
        Tendsto (fun χ => -(Complex.I / (E : ℂ)) * ((capW n χ : ℝ) : ℂ)) F (𝓝 0) := fun F hF => by
      have k := ((Complex.continuous_ofReal.tendsto 0).comp hF).const_mul (-(Complex.I / (E : ℂ)))
      rwa [Complex.ofReal_zero, mul_zero] at k
    exact ⟨l _ (capW_tendsto n).1, l _ (capW_tendsto n).2⟩

/-- 定理（組立て・重）：両方の極で 0 に近づく 0 でない解があるのは E² = n² − 1（n = 1, 2, …）のときに限る -/
theorem cap_levels_iff (E : ℝ) :
    (∃ u v : ℝ → ℂ, CapSol E u v ∧ PoleZero u ∧ PoleZero v ∧ ∃ χ ∈ Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ E ^ 2 = (n : ℝ) ^ 2 - 1 := by
  constructor
  · rintro ⟨u, v, h, hu, hv, hne⟩
    obtain ⟨n, hn, hE, -⟩ := cap_mode_unique h hu hv hne
    exact ⟨n, hn, hE⟩
  · rintro ⟨n, hn, hE⟩
    obtain ⟨h, hu, hv⟩ := cap_mode_exists hn hE
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi := Real.pi_pos
    refine ⟨_, _, h, hu, hv, Real.pi / (2 * n), ⟨by positivity, ?_⟩, Or.inl ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · have e : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by
        field_simp
        ring1
      rw [e, Real.sin_pi_div_two, Complex.ofReal_one]
      exact one_ne_zero

/-! ### 2. 静的な解とダンベル -/

/-- 定理（重）：W = r′ のとき、静的な解 u′ = mu、v′ = −mv（m = W/r）は u = c r、v = c′/r に限る。
    仮定：区間 (α, β) の各点で r ≠ 0、r′ = W -/
theorem static_solution {r W : ℝ → ℝ} {α β : ℝ} (hr0 : ∀ ρ ∈ Ioo α β, r ρ ≠ 0) (hr : ∀ ρ ∈ Ioo α β, HasDerivAt r (W ρ) ρ)
    (u v : ℝ → ℂ) :
    ((∀ ρ ∈ Ioo α β, HasDerivAt u (((W ρ / r ρ : ℝ) : ℂ) * u ρ) ρ) ↔ ∃ c : ℂ, ∀ ρ ∈ Ioo α β, u ρ = c * ((r ρ : ℝ) : ℂ)) ∧
    ((∀ ρ ∈ Ioo α β, HasDerivAt v (-(((W ρ / r ρ : ℝ) : ℂ) * v ρ)) ρ) ↔
      ∃ c : ℂ, ∀ ρ ∈ Ioo α β, v ρ = c * (((r ρ)⁻¹ : ℝ) : ℂ)) := by
  have rC : ∀ ρ ∈ Ioo α β, ((r ρ : ℝ) : ℂ) ≠ 0 := fun ρ h => Complex.ofReal_ne_zero.mpr (hr0 ρ h)
  have di : ∀ ρ ∈ Ioo α β, HasDerivAt (fun t => (((r t)⁻¹ : ℝ) : ℂ)) ((-(W ρ) / r ρ ^ 2 : ℝ) : ℂ) ρ := fun ρ h =>
    ((hr ρ h).inv (hr0 ρ h)).ofReal_comp
  constructor
  · constructor
    · intro h
      by_cases hne : (Ioo α β).Nonempty
      · obtain ⟨t0, h0⟩ := hne
        have c0 : ∀ t ∈ Ioo α β, HasDerivAt (fun s => u s * (((r s)⁻¹ : ℝ) : ℂ)) 0 t := fun t ht => by
          refine ((h t ht).mul (di t ht)).congr_deriv ?_
          have k := rC t ht
          push_cast
          field_simp
          ring1
        refine ⟨u t0 * (((r t0)⁻¹ : ℝ) : ℂ), fun ρ hρ => ?_⟩
        have k : u ρ * (((r ρ)⁻¹ : ℝ) : ℂ) = u t0 * (((r t0)⁻¹ : ℝ) : ℂ) := const_on_Ioo c0 hρ h0
        rw [← k, Complex.ofReal_inv, inv_mul_cancel_right₀ (rC ρ hρ)]
      · exact ⟨0, fun ρ hρ => absurd ⟨ρ, hρ⟩ hne⟩
    · rintro ⟨c, h⟩ ρ hρ
      refine (((hr ρ hρ).ofReal_comp.const_mul c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun t ht => h t ht)).congr_deriv ?_
      have k := rC ρ hρ
      rw [h ρ hρ]
      push_cast
      field_simp
      try ring1
  · constructor
    · intro h
      by_cases hne : (Ioo α β).Nonempty
      · obtain ⟨t0, h0⟩ := hne
        have c0 : ∀ t ∈ Ioo α β, HasDerivAt (fun s => v s * ((r s : ℝ) : ℂ)) 0 t := fun t ht => by
          refine ((h t ht).mul (hr t ht).ofReal_comp).congr_deriv ?_
          have k := rC t ht
          push_cast
          field_simp
          try ring1
        refine ⟨v t0 * ((r t0 : ℝ) : ℂ), fun ρ hρ => ?_⟩
        have k : v ρ * ((r ρ : ℝ) : ℂ) = v t0 * ((r t0 : ℝ) : ℂ) := const_on_Ioo c0 hρ h0
        rw [← k, Complex.ofReal_inv, mul_inv_cancel_right₀ (rC ρ hρ)]
      · exact ⟨0, fun ρ hρ => absurd ⟨ρ, hρ⟩ hne⟩
    · rintro ⟨c, h⟩ ρ hρ
      refine (((di ρ hρ).const_mul c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun t ht => h t ht)).congr_deriv ?_
      have k := rC ρ hρ
      rw [h ρ hρ]
      push_cast
      field_simp
      try ring1

open Dumbbell in
/-- 定理（中）：ダンベルの質量 m = W/r は左の帽子で正、首で 0、右の帽子で負。ゼロモード u = r は首の上で 1、
    帽子では 1 より小さい。仮定：L ≥ 0 -/
theorem dumbbell_mass_and_mode {L : ℝ} (hL : 0 ≤ L) :
    (∀ ρ ∈ Ioo 0 (Real.pi / 2), 0 < WD L ρ / rD L ρ ∧ rD L ρ < 1) ∧
    (∀ ρ ∈ Icc (Real.pi / 2) (Real.pi / 2 + L), WD L ρ / rD L ρ = 0 ∧ rD L ρ = 1) ∧
    ∀ ρ ∈ Ioo (Real.pi / 2 + L) (Real.pi + L), WD L ρ / rD L ρ < 0 ∧ rD L ρ < 1 := by
  have hpi := Real.pi_pos
  have lt1 : ∀ {x : ℝ}, 0 < Real.cos x ^ 2 → Real.sin x < 1 := fun {x} h => by
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x]
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ h => ?_⟩
  · have r1 : rD L ρ = Real.sin ρ := if_pos h.2.le
    have w1 : WD L ρ = Real.cos ρ := if_pos h.2.le
    have c : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], h.2⟩
    rw [r1, w1]
    exact ⟨div_pos c (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2])), lt1 (pow_pos c 2)⟩
  · rcases h.1.eq_or_lt with e | e
    · have r1 : rD L ρ = Real.sin ρ := if_pos e.ge
      have w1 : WD L ρ = Real.cos ρ := if_pos e.ge
      rw [r1, w1, ← e, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div]
      exact ⟨rfl, rfl⟩
    · have r1 : rD L ρ = 1 := (if_neg (not_le.mpr e)).trans (if_pos h.2)
      have w1 : WD L ρ = 0 := (if_neg (not_le.mpr e)).trans (if_pos h.2)
      rw [r1, w1, zero_div]
      exact ⟨rfl, rfl⟩
  · have r1 : rD L ρ = Real.sin (ρ - L) := (if_neg (by linarith [h.1])).trans (if_neg (not_le.mpr h.1))
    have w1 : WD L ρ = Real.cos (ρ - L) := (if_neg (by linarith [h.1])).trans (if_neg (not_le.mpr h.1))
    have c : Real.cos (ρ - L) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1]) (by linarith [h.2])
    rw [r1, w1]
    exact ⟨div_neg_of_neg_of_pos c (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])),
      lt1 (by rw [sq]; exact mul_pos_of_neg_of_neg c c)⟩

/-! ### 3. 見出し -/

open Dumbbell in
/-- XV.21 の見出し（組立て・重）。共形の枠 −dη² + dρ² + r²dΩ² の質量のない Weyl 場、ヘッジホッグの場 W。m = W/r。
    (1) Ψ = (uε + v(x̂·σ)ε)/r の Weyl 方程式 ∂_ηΨ = −D_AΨ ⇔ u_η = −(v_ρ + mv)、v_η = −(u_ρ − mu)。
    (2) 作用の密度 4πr² tr(Ψ†(i∂_ηΨ + iD_AΨ)) は 8π × 2 次元の Dirac 場（質量 m）の密度。
    (3) 帽子（m = cot χ）で両方の極で 0 に近づく 0 でない解があるのは E² = n² − 1（n = 1, 2, …）のときに限る。
    (4) そのとき u = c sin nχ（c ≠ 0）。
    (5) W = r′ のとき静的な解は u = c r、v = c′/r に限る。
    (6) ダンベルでは m は左の帽子で正、首で 0、右の帽子で負で、ゼロモード u = r は首の上で最大値 1 をとり一定 -/
theorem xv21_headline :
    (∀ (r P W : ℝ → ℝ) (u v : ℝ → ℝ → ℂ) (η : ℝ) (x : Fin 3 → ℝ) (r1 : ℝ) (ut vt u1 v1 : ℂ), 0 < nr x → r (P (nr x)) ≠ 0 →
      HasDerivAt P (r (P (nr x)) / nr x) (nr x) → HasDerivAt r r1 (P (nr x)) →
      HasDerivAt (fun τ => u τ (P (nr x))) ut η → HasDerivAt (fun τ => v τ (P (nr x))) vt η →
      HasDerivAt (u η) u1 (P (nr x)) → HasDerivAt (v η) v1 (P (nr x)) →
        (HasDerivAt (fun τ => sph r P (u τ) (v τ) x) (-DA r P W (sph r P (u η) (v η)) x) η ↔
          ut = -(v1 + ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * v η (P (nr x))) ∧
            vt = -(u1 - ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * u η (P (nr x))))) ∧
    (∀ (r P W : ℝ → ℝ) (u v : ℝ → ℂ) (x : Fin 3 → ℝ) (r1 : ℝ) (ut vt u1 v1 : ℂ), 0 < nr x → r (P (nr x)) ≠ 0 →
      HasDerivAt P (r (P (nr x)) / nr x) (nr x) → HasDerivAt r r1 (P (nr x)) →
      HasDerivAt u u1 (P (nr x)) → HasDerivAt v v1 (P (nr x)) →
        ((4 * Real.pi * r (P (nr x)) ^ 2 : ℝ) : ℂ) * trIn (sph r P u v x)
            (Complex.I • ((((r (P (nr x)))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P (nr x)))⁻¹ : ℝ) * vt : ℂ) • xe x)
              + Complex.I • DA r P W (sph r P u v) x)
          = ((8 * Real.pi : ℝ) : ℂ) *
            ((starRingEnd ℂ) (u (P (nr x))) * (Complex.I * (ut + v1 + ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * v (P (nr x))))
              + (starRingEnd ℂ) (v (P (nr x))) *
                (Complex.I * (vt + u1 - ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) * u (P (nr x)))))) ∧
    (∀ E : ℝ, (∃ u v : ℝ → ℂ, CapSol E u v ∧ PoleZero u ∧ PoleZero v ∧ ∃ χ ∈ Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ E ^ 2 = (n : ℝ) ^ 2 - 1) ∧
    (∀ (E : ℝ) (u v : ℝ → ℂ), CapSol E u v → PoleZero u → PoleZero v → (∃ χ ∈ Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0) →
      ∃ n : ℕ, 1 ≤ n ∧ E ^ 2 = (n : ℝ) ^ 2 - 1 ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ χ ∈ Ioo 0 Real.pi, u χ = c * ((Real.sin (n * χ) : ℝ) : ℂ)) ∧
    (∀ (r W : ℝ → ℝ) (α β : ℝ), (∀ ρ ∈ Ioo α β, r ρ ≠ 0) → (∀ ρ ∈ Ioo α β, HasDerivAt r (W ρ) ρ) → ∀ u v : ℝ → ℂ,
      ((∀ ρ ∈ Ioo α β, HasDerivAt u (((W ρ / r ρ : ℝ) : ℂ) * u ρ) ρ) ↔ ∃ c : ℂ, ∀ ρ ∈ Ioo α β, u ρ = c * ((r ρ : ℝ) : ℂ)) ∧
      ((∀ ρ ∈ Ioo α β, HasDerivAt v (-(((W ρ / r ρ : ℝ) : ℂ) * v ρ)) ρ) ↔
        ∃ c : ℂ, ∀ ρ ∈ Ioo α β, v ρ = c * (((r ρ)⁻¹ : ℝ) : ℂ))) ∧
    ∀ L : ℝ, 0 ≤ L →
      (∀ ρ ∈ Ioo 0 (Real.pi / 2), 0 < WD L ρ / rD L ρ ∧ rD L ρ < 1) ∧
      (∀ ρ ∈ Icc (Real.pi / 2) (Real.pi / 2 + L), WD L ρ / rD L ρ = 0 ∧ rD L ρ = 1) ∧
      ∀ ρ ∈ Ioo (Real.pi / 2 + L) (Real.pi + L), WD L ρ / rD L ρ < 0 ∧ rD L ρ < 1 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hs hr0 hP hr hut hvt hu hv => weyl_iff hs hr0 hP hr hut hvt hu hv,
    fun _ _ _ _ _ _ _ _ _ _ _ hs hr0 hP hr hu hv => action_reduced hs hr0 hP hr hu hv, cap_levels_iff,
    fun _ _ _ h hu hv hne => cap_mode_unique h hu hv hne, fun _ _ _ _ hr0 hr u v => static_solution hr0 hr u v,
    fun _ hL => dumbbell_mass_and_mode hL⟩

end CFT.TwistDirac
