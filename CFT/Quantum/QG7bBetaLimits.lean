/-
  QG7b 't Hooft 型の YM 場・第3段 (c) (2026-11-22):
  β → 0 / ∞ の極限と β = π/2 での係数の一致

  命題帳 QG7b-3c: 3b-3 で証明した Poisson の公式
    ∑' k, 1/(ρ²+(z-kβ)²) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β)-cos(2πz/β))
  から、鎖の和の両端の極限を取る。
  - β → ∞: 鎖の和 → 1/(ρ²+z²)。すなわち U_β → (ℓ/2)(1+1/(ρ²+z²)) = U_T
    (r² = ρ²+z² の単一の中心)。
  - β → 0⁺: β·(鎖の和) → π/ρ。すなわち U_β = (ℓ/2)(1+鎖の和) は
    (ℓ/2)(π/(βρ)) を先頭項として発散し、1/ρ の係数は (ℓ/2)(π/β)。
  - β = π/2: (ℓ/2)(π/β) = ℓ。すなわち先頭項の 1/ρ の係数が
    U_BR = ℓ/ρ の係数 ℓ と一致する。
  数値確認済み (mpmath, 30 桁: β·S(β) → π を β=0.01, 0.001 で 30 桁確認、
  S(β) → 1/(ρ²+z²) を β=200 で確認、β=π/2 で係数 = ℓ)。
  定理 12 件 + 定義 1 件。
-/
import CFT.Quantum.QG7bChainPoisson
import Mathlib.Tactic

open Filter Topology

namespace CFT.QG7b

/-- sin t / t → 1 (t → 0)。0 での値は 0/0 = 0 なので 𝓝[≠] 0 で述べる。 -/
theorem qg7b_sin_div_tendsto :
    Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin (0 : ℝ)).tendsto_slope_zero
  simp only [Real.sin_zero, Real.cos_zero, zero_add, sub_zero] at h
  refine h.congr (fun t => ?_)
  rw [smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- sinh a / a → 1 (a → 0)。 -/
theorem qg7b_sinh_div_tendsto :
    Tendsto (fun a : ℝ => Real.sinh a / a) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh (0 : ℝ)).tendsto_slope_zero
  simp only [Real.sinh_zero, Real.cosh_zero, zero_add, sub_zero] at h
  refine h.congr (fun a => ?_)
  rw [smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- (1 - cos t)/t² → 1/2 (t → 0)。
    恒等式 (1-cos t)/t² = (sin t/t)²·(1/(1+cos t)) による。 -/
theorem qg7b_one_sub_cos_div_sq :
    Tendsto (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hsin2 : ∀ t : ℝ, Real.sin t ^ 2 = (1 - Real.cos t) * (1 + Real.cos t) := by
    intro t
    have h := Real.sin_sq_add_cos_sq t
    linear_combination h
  have hEv : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (1 : ℝ) + Real.cos t ≠ 0 := by
    have hcont : ContinuousAt (fun t : ℝ => (1 : ℝ) + Real.cos t) 0 :=
      (continuous_const.add Real.continuous_cos).continuousAt
    have hne : (1 : ℝ) + Real.cos 0 ≠ 0 := by simp
    exact (hcont.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => (Real.sin t / t) ^ 2 * (1 / (1 + Real.cos t)))
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun t : ℝ => (Real.sin t / t) ^ 2) (𝓝[≠] 0) (𝓝 ((1 : ℝ) ^ 2)) :=
      qg7b_sin_div_tendsto.pow 2
    have h2 : Tendsto (fun t : ℝ => 1 / (1 + Real.cos t)) (𝓝[≠] 0)
        (𝓝 (1 / (1 + 1))) := by
      have hcc : Tendsto (fun t : ℝ => Real.cos t) (𝓝[≠] 0) (𝓝 1) := by
        have h := Real.continuous_cos.tendsto (0 : ℝ)
        rw [Real.cos_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hc : Tendsto (fun t : ℝ => 1 + Real.cos t) (𝓝[≠] 0) (𝓝 (1 + 1)) := by
        have h := hcc.const_add (1 : ℝ)
        simpa using h
      have hinv := hc.inv₀ (by norm_num : (1 : ℝ) + 1 ≠ 0)
      simpa [one_div] using hinv
    have h3 := h1.mul h2
    have hval : (1 : ℝ) ^ 2 * (1 / (1 + 1)) = 1 / 2 := by norm_num
    rwa [hval] at h3
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hEv] with t ht hcos
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  field_simp
  linear_combination (t ^ 2) * hsin2 t

/-- (cosh a - 1)/a² → 1/2 (a → 0)。
    恒等式 (cosh a-1)/a² = (sinh a/a)²·(1/(cosh a+1)) による。 -/
theorem qg7b_cosh_sub_one_div_sq :
    Tendsto (fun a : ℝ => (Real.cosh a - 1) / a ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hsinh2 : ∀ a : ℝ, Real.sinh a ^ 2 = (Real.cosh a - 1) * (Real.cosh a + 1) := by
    intro a
    have h := Real.cosh_sq a
    linear_combination -h
  have hlim : Tendsto (fun a : ℝ => (Real.sinh a / a) ^ 2 * (1 / (Real.cosh a + 1)))
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun a : ℝ => (Real.sinh a / a) ^ 2) (𝓝[≠] 0) (𝓝 ((1 : ℝ) ^ 2)) :=
      qg7b_sinh_div_tendsto.pow 2
    have h2 : Tendsto (fun a : ℝ => 1 / (Real.cosh a + 1)) (𝓝[≠] 0)
        (𝓝 (1 / (1 + 1))) := by
      have hcc : Tendsto (fun a : ℝ => Real.cosh a) (𝓝[≠] 0) (𝓝 1) := by
        have h := Real.continuous_cosh.tendsto (0 : ℝ)
        rw [Real.cosh_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hc : Tendsto (fun a : ℝ => Real.cosh a + 1) (𝓝[≠] 0) (𝓝 (1 + 1)) := by
        have h := hcc.add_const (1 : ℝ)
        simpa using h
      have hinv := hc.inv₀ (by norm_num : (1 : ℝ) + 1 ≠ 0)
      simpa [one_div] using hinv
    have h3 := h1.mul h2
    have hval : (1 : ℝ) ^ 2 * (1 / (1 + 1)) = 1 / 2 := by norm_num
    rwa [hval] at h3
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha
  have hcosh : Real.cosh a + 1 ≠ 0 := by
    have h := Real.one_le_cosh a
    have : (0:ℝ) < Real.cosh a + 1 := by linarith
    exact ne_of_gt this
  field_simp
  linear_combination (a ^ 2) * hsinh2 a

/-- (cosh a - cos(ca))/a² → (1+c²)/2 (a → 0)。
    (cosh a-1)/a² と (1-cos(ca))/a² = c²·(1-cos(ca))/(ca)² に分ける。 -/
theorem qg7b_cosh_sub_cos_div_sq (c : ℝ) :
    Tendsto (fun a : ℝ => (Real.cosh a - Real.cos (c * a)) / a ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 + c ^ 2) / 2)) := by
  have hsplit : ∀ a : ℝ, (Real.cosh a - Real.cos (c * a)) / a ^ 2
      = (Real.cosh a - 1) / a ^ 2 + (1 - Real.cos (c * a)) / a ^ 2 := by
    intro a
    rw [← add_div]
    congr 1
    ring
  have h4c : Tendsto (fun a : ℝ => (1 - Real.cos (c * a)) / a ^ 2)
      (𝓝[≠] 0) (𝓝 (c ^ 2 / 2)) := by
    by_cases hc : c = 0
    · subst hc
      have heq : (fun a : ℝ => (1 - Real.cos (0 * a)) / a ^ 2) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
        filter_upwards with a
        simp
      refine Filter.Tendsto.congr' heq.symm ?_
      have h0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
      rw [h0]
      exact tendsto_const_nhds
    · have hmul : Tendsto (fun a : ℝ => c * a) (𝓝[≠] 0) (𝓝[≠] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have hcc : Tendsto (fun a : ℝ => c * a) (𝓝[≠] 0) (𝓝 (c * 0)) :=
            ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left
              nhdsWithin_le_nhds
          simpa using hcc
        · filter_upwards [self_mem_nhdsWithin] with a ha
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha
          exact mul_ne_zero hc ha
      have hcomp := qg7b_one_sub_cos_div_sq.comp hmul
      have hmul2 := hcomp.const_mul (c ^ 2)
      have hid : (fun a : ℝ => (1 - Real.cos (c * a)) / a ^ 2)
          =ᶠ[𝓝[≠] 0] fun a => c ^ 2 * ((1 - Real.cos (c * a)) / (c * a) ^ 2) := by
        filter_upwards [self_mem_nhdsWithin] with a ha
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha
        field_simp
        ring
      refine Filter.Tendsto.congr' hid.symm ?_
      simpa using hmul2
  have hsum := qg7b_cosh_sub_one_div_sq.add h4c
  have hval : (1 : ℝ) / 2 + c ^ 2 / 2 = (1 + c ^ 2) / 2 := by ring
  rw [← hval]
  exact hsum.congr (fun a => (hsplit a).symm)

/-- Poisson の公式の右辺: β → ∞ で 1/(ρ²+z²) に収束する。 -/
theorem qg7b_poisson_rhs_tendsto_atTop {ρ z : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun β : ℝ => (Real.pi / (β * ρ)) *
      (Real.sinh (2 * Real.pi * ρ / β) /
        (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))))
      atTop (𝓝 (1 / (ρ ^ 2 + z ^ 2))) := by
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have ha0 : Tendsto (fun β : ℝ => 2 * Real.pi * ρ / β) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h1 : Tendsto (fun β : ℝ => (2 * Real.pi * ρ) * β⁻¹) atTop
          (𝓝 ((2 * Real.pi * ρ) * 0)) :=
        tendsto_inv_atTop_zero.const_mul (2 * Real.pi * ρ)
      have h2 : Tendsto (fun β : ℝ => 2 * Real.pi * ρ / β) atTop (𝓝 0) := by
        have h3 := h1
        simp only [mul_zero] at h3
        exact h3.congr (fun β => by rw [div_eq_mul_inv])
      exact h2
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hρ) hβ
  have haNE : Tendsto (fun β : ℝ => 2 * Real.pi * ρ / β) atTop (𝓝[≠] 0) :=
    ha0.mono_right (nhdsGT_le_nhdsNE 0)
  have hg1 : Tendsto (fun β : ℝ => Real.sinh (2 * Real.pi * ρ / β) / (2 * Real.pi * ρ / β))
      atTop (𝓝 1) :=
    qg7b_sinh_div_tendsto.comp haNE
  have h5 : Tendsto (fun β : ℝ => (Real.cosh (2 * Real.pi * ρ / β)
        - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β))) / (2 * Real.pi * ρ / β) ^ 2)
      atTop (𝓝 ((1 + (z / ρ) ^ 2) / 2)) :=
    (qg7b_cosh_sub_cos_div_sq (z / ρ)).comp haNE
  have h2ne : (1 + (z / ρ) ^ 2) / 2 ≠ 0 := by positivity
  have hg2 : Tendsto (fun β : ℝ => (2 * Real.pi * ρ / β) ^ 2 /
        (Real.cosh (2 * Real.pi * ρ / β) - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β))))
      atTop (𝓝 (2 / (1 + (z / ρ) ^ 2))) := by
    have hinv := h5.inv₀ h2ne
    have hval : ((1 + (z / ρ) ^ 2) / 2)⁻¹ = 2 / (1 + (z / ρ) ^ 2) := by
      rw [inv_div]
    rw [hval] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have haβ : (2 : ℝ) * Real.pi * ρ / β ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hρ0)
        (ne_of_gt hβ)
    have hden : Real.cosh (2 * Real.pi * ρ / β)
        - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)) ≠ 0 := by
      have hcosh : (1 : ℝ) < Real.cosh (2 * Real.pi * ρ / β) :=
        (Real.one_lt_cosh).mpr haβ
      have hcos : Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)) ≤ 1 := Real.cos_le_one _
      have hpos : 0 < Real.cosh (2 * Real.pi * ρ / β)
          - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)) := by linarith
      exact ne_of_gt hpos
    rw [inv_div]
  have hprod := (hg1.mul hg2).const_mul (1 / (2 * ρ ^ 2))
  have hEq : (fun β : ℝ => (1 / (2 * ρ ^ 2)) *
        ((Real.sinh (2 * Real.pi * ρ / β) / (2 * Real.pi * ρ / β)) *
          ((2 * Real.pi * ρ / β) ^ 2 /
            (Real.cosh (2 * Real.pi * ρ / β)
              - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β))))))
      =ᶠ[atTop] (fun β : ℝ => (Real.pi / (β * ρ)) *
        (Real.sinh (2 * Real.pi * ρ / β) /
          (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have haβ : (2 : ℝ) * Real.pi * ρ / β ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hρ0)
        (ne_of_gt hβ)
    have hden : Real.cosh (2 * Real.pi * ρ / β)
        - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)) ≠ 0 := by
      have hcosh : (1 : ℝ) < Real.cosh (2 * Real.pi * ρ / β) :=
        (Real.one_lt_cosh).mpr haβ
      have hcos : Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)) ≤ 1 := Real.cos_le_one _
      have hpos : 0 < Real.cosh (2 * Real.pi * ρ / β)
          - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)) := by linarith
      exact ne_of_gt hpos
    have hb : (z / ρ) * (2 * Real.pi * ρ / β) = 2 * Real.pi * z / β := by
      field_simp
      ring
    have e1 : (Real.sinh (2 * Real.pi * ρ / β) / (2 * Real.pi * ρ / β)) *
          ((2 * Real.pi * ρ / β) ^ 2 /
            (Real.cosh (2 * Real.pi * ρ / β)
              - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β))))
        = (2 * Real.pi * ρ / β) *
          (Real.sinh (2 * Real.pi * ρ / β) /
            (Real.cosh (2 * Real.pi * ρ / β)
              - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) := by
      calc (Real.sinh (2 * Real.pi * ρ / β) / (2 * Real.pi * ρ / β)) *
            ((2 * Real.pi * ρ / β) ^ 2 /
              (Real.cosh (2 * Real.pi * ρ / β)
                - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β))))
          = (Real.sinh (2 * Real.pi * ρ / β) * (2 * Real.pi * ρ / β) ^ 2) /
            ((2 * Real.pi * ρ / β) *
              (Real.cosh (2 * Real.pi * ρ / β)
                - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) := by
            rw [div_mul_div_comm]
        _ = ((Real.sinh (2 * Real.pi * ρ / β) * (2 * Real.pi * ρ / β)) *
              (2 * Real.pi * ρ / β)) /
            ((2 * Real.pi * ρ / β) *
              (Real.cosh (2 * Real.pi * ρ / β)
                - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) := by
            rw [pow_two, ← mul_assoc]
        _ = ((2 * Real.pi * ρ / β) *
              (Real.sinh (2 * Real.pi * ρ / β) * (2 * Real.pi * ρ / β))) /
            ((2 * Real.pi * ρ / β) *
              (Real.cosh (2 * Real.pi * ρ / β)
                - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) := by
            rw [mul_comm]
        _ = (Real.sinh (2 * Real.pi * ρ / β) * (2 * Real.pi * ρ / β)) /
            (Real.cosh (2 * Real.pi * ρ / β)
              - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β))) :=
            mul_div_mul_left _ _ haβ
        _ = (2 * Real.pi * ρ / β) *
            (Real.sinh (2 * Real.pi * ρ / β) /
              (Real.cosh (2 * Real.pi * ρ / β)
                - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) := by
            rw [mul_comm (Real.sinh (2 * Real.pi * ρ / β)) (2 * Real.pi * ρ / β),
              mul_div_assoc]
    have hA2 : (1 : ℝ) / (2 * ρ ^ 2) * (2 * Real.pi * ρ / β) = Real.pi / (β * ρ) := by
      field_simp
      ring
    rw [e1, hb, ← mul_assoc, hA2]
  have hlim : (1 / (2 * ρ ^ 2)) * (1 * (2 / (1 + (z / ρ) ^ 2)))
      = 1 / (ρ ^ 2 + z ^ 2) := by
    have hpos : (0:ℝ) < ρ ^ 2 + z ^ 2 := by positivity
    have h1ne : (1:ℝ) + (z / ρ) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [← hlim]
  exact Filter.Tendsto.congr' hEq hprod

/-- 鎖の和: β → ∞ で 1/(ρ²+z²) に収束する (Poisson の公式経由)。 -/
theorem qg7b_chain_tsum_tendsto_atTop {ρ z : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun β : ℝ => ∑' k : ℤ, qg7bChainTerm ρ z β k)
      atTop (𝓝 (1 / (ρ ^ 2 + z ^ 2))) := by
  refine Filter.Tendsto.congr' ?_ (qg7b_poisson_rhs_tendsto_atTop hρ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (qg7b_chain_poisson hρ hβ).symm

/-- U_β = (ℓ/2)(1 + 鎖の和)。 -/
noncomputable def qg7bU (ℓ ρ z β : ℝ) : ℝ :=
  (ℓ / 2) * (1 + ∑' k : ℤ, qg7bChainTerm ρ z β k)

/-- U_β → U_T: β → ∞ で (ℓ/2)(1 + 1/(ρ²+z²)) に収束する。 -/
theorem qg7b_u_tendsto_atTop {ℓ ρ z : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun β : ℝ => qg7bU ℓ ρ z β)
      atTop (𝓝 ((ℓ / 2) * (1 + 1 / (ρ ^ 2 + z ^ 2)))) := by
  have h := (qg7b_chain_tsum_tendsto_atTop (ρ := ρ) (z := z) hρ).const_add (1 : ℝ)
  have h2 := h.const_mul (ℓ / 2)
  exact h2.congr (fun β => rfl)

/-- sinh a / (cosh a - cos(ca)) → 1 (a → +∞)。
    exp による書き換え (1-e^{-2a})/(1+e^{-2a}-2e^{-a}cos(ca)) による。 -/
theorem qg7b_sinh_div_cosh_sub_cos_tendsto_atTop (c : ℝ) :
    Tendsto (fun a : ℝ => Real.sinh a / (Real.cosh a - Real.cos (c * a)))
      atTop (𝓝 1) := by
  have hid : ∀ a : ℝ, 0 < a →
      Real.sinh a / (Real.cosh a - Real.cos (c * a))
        = (1 - Real.exp (-2 * a)) /
          (1 + Real.exp (-2 * a) - 2 * Real.exp (-a) * Real.cos (c * a)) := by
    intro a ha
    have hEE : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have hE2 : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hden : Real.cosh a - Real.cos (c * a) ≠ 0 := by
      have hcosh : (1 : ℝ) < Real.cosh a := (Real.one_lt_cosh).mpr (ne_of_gt ha)
      have hcos : Real.cos (c * a) ≤ 1 := Real.cos_le_one _
      have hpos : 0 < Real.cosh a - Real.cos (c * a) := by linarith
      exact ne_of_gt hpos
    have hden2 : (1 : ℝ) + Real.exp (-2 * a)
        - 2 * Real.exp (-a) * Real.cos (c * a) ≠ 0 := by
      have h2 : (1 : ℝ) + Real.exp (-2 * a) - 2 * Real.exp (-a) * Real.cos (c * a)
          = 2 * (Real.cosh a - Real.cos (c * a)) * Real.exp (-a) := by
        rw [Real.cosh_eq, hE2]
        field_simp
        linear_combination -hEE
      rw [h2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hden) (Real.exp_ne_zero _)
    have hden' : (Real.exp a + Real.exp (-a)) / 2 - Real.cos (c * a) ≠ 0 := by
      rw [← Real.cosh_eq]; exact hden
    rw [Real.sinh_eq, Real.cosh_eq, div_eq_div_iff hden' hden2, hE2]
    linear_combination (Real.exp (-a) - Real.cos (c * a)) * hEE
  have hexp2 : Tendsto (fun a : ℝ => Real.exp (-2 * a)) atTop (𝓝 0) := by
    have h2a : Tendsto (fun a : ℝ => 2 * a) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2a
    have h' : Tendsto (fun a : ℝ => Real.exp (-(2 * a))) atTop (𝓝 0) := h
    exact h'.congr (fun a => by rw [neg_mul])
  have hterm : Tendsto (fun a : ℝ => 2 * Real.exp (-a) * Real.cos (c * a))
      atTop (𝓝 0) := by
    have hbound : ∀ a : ℝ,
        |2 * Real.exp (-a) * Real.cos (c * a)| ≤ 2 * Real.exp (-a) := by
      intro a
      calc |2 * Real.exp (-a) * Real.cos (c * a)|
          = 2 * Real.exp (-a) * |Real.cos (c * a)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (Real.exp_pos _)]
        _ ≤ 2 * Real.exp (-a) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 2 * Real.exp (-a) := by ring
    have hpos : Tendsto (fun a : ℝ => 2 * Real.exp (-a)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 : ℝ)
    have hneg : Tendsto (fun a : ℝ => -(2 * Real.exp (-a))) atTop (𝓝 0) := by
      simpa using hpos.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hpos
    · filter_upwards with a
      exact neg_le_of_abs_le (hbound a)
    · filter_upwards with a
      exact le_of_abs_le (hbound a)
  have hdenlim : Tendsto (fun a : ℝ => 1 + Real.exp (-2 * a)
      - 2 * Real.exp (-a) * Real.cos (c * a)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun a : ℝ => (1 : ℝ) + Real.exp (-2 * a)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp2
    have h2 := h1.sub hterm
    simpa using h2
  have hratio : Tendsto (fun a : ℝ => (1 - Real.exp (-2 * a)) /
      (1 + Real.exp (-2 * a) - 2 * Real.exp (-a) * Real.cos (c * a)))
      atTop (𝓝 1) := by
    have hnum : Tendsto (fun a : ℝ => (1 : ℝ) - Real.exp (-2 * a))
        atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hexp2
    have h := hnum.div hdenlim (by norm_num : (1 : ℝ) ≠ 0)
    simpa using h
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (hid a ha).symm

/-- β·(鎖の和) → π/ρ (β → 0⁺)。すなわち U_β の先頭項は (ℓ/2)(π/(βρ))。 -/
theorem qg7b_beta_mul_chain_tendsto {ρ z : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun β : ℝ => β * ∑' k : ℤ, qg7bChainTerm ρ z β k)
      (𝓝[>] 0) (𝓝 (Real.pi / ρ)) := by
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have haTop : Tendsto (fun β : ℝ => 2 * Real.pi * ρ / β) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun β : ℝ => (2 * Real.pi * ρ) * β⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) hρ)
    exact h1.congr (fun β => by rw [div_eq_mul_inv])
  have hR : Tendsto (fun β : ℝ => Real.sinh (2 * Real.pi * ρ / β) /
        (Real.cosh (2 * Real.pi * ρ / β)
          - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) (𝓝[>] 0) (𝓝 1) :=
    (qg7b_sinh_div_cosh_sub_cos_tendsto_atTop (z / ρ)).comp haTop
  have hEq : (fun β : ℝ => β * ∑' k : ℤ, qg7bChainTerm ρ z β k)
      =ᶠ[𝓝[>] 0] fun β => (Real.pi / ρ) *
        (Real.sinh (2 * Real.pi * ρ / β) /
          (Real.cosh (2 * Real.pi * ρ / β)
            - Real.cos ((z / ρ) * (2 * Real.pi * ρ / β)))) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβpos : 0 < β := hβ
    have hβ0 : β ≠ 0 := ne_of_gt hβpos
    rw [qg7b_chain_poisson hρ hβpos]
    have hb : (z / ρ) * (2 * Real.pi * ρ / β) = 2 * Real.pi * z / β := by
      field_simp
      ring
    rw [hb]
    have hβπ : β * (Real.pi / (β * ρ)) = Real.pi / ρ := by
      field_simp
      ring
    rw [← mul_assoc, hβπ]
  have hlim := (tendsto_const_nhds (x := Real.pi / ρ)).mul hR
  rw [mul_one] at hlim
  exact Filter.Tendsto.congr' hEq.symm hlim

/-- β·(U_β - ℓ/2) → (ℓ/2)(π/ρ) (β → 0⁺)。 -/
theorem qg7b_beta_mul_u_sub_tendsto {ℓ ρ z : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun β : ℝ => β * (qg7bU ℓ ρ z β - ℓ / 2))
      (𝓝[>] 0) (𝓝 ((ℓ / 2) * (Real.pi / ρ))) := by
  have h := qg7b_beta_mul_chain_tendsto (ρ := ρ) (z := z) hρ
  have h2 := h.const_mul (ℓ / 2)
  refine h2.congr (fun β => ?_)
  simp only [qg7bU]
  ring

/-- β = π/2 での係数の一致: (ℓ/2)(π/β) = ℓ。すなわち U_β の先頭項の
    1/ρ の係数が U_BR = ℓ/ρ の係数と一致する。 -/
theorem qg7b_beta_pi_half_coeff (ℓ : ℝ) :
    (ℓ / 2) * (Real.pi / (Real.pi / 2)) = ℓ := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end CFT.QG7b
