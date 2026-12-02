/-
  QG7c 橋の幾何・第2段 (b-3b) (2026-11-22): 鎖の法則による動径作用素 L S = 0

  命題帳 QG7c-2b-3b: 無限和 U_β の閉形式 S(β, ρ, z) = (π/β)·h(2πρ/β, 2πz/β)/ρ
  に対して、動径作用素
    L S = ∂²_ρ S + (2/ρ)∂_ρ S + ∂²_z S
  が 0 であることを証明する。鍵は h の調和性 (qg7c_h_harmonic) で、
  鎖の法則により (k = 2π/β とおく)
    ∂_ρ S = (π/β)·(h_a·k·ρ − h)/ρ²,
    ∂²_ρ S = (π/β)·(h_aa·k²·ρ² − 2h_a·k·ρ + 2h)/ρ³,
    ∂²_z S = (π/β)·h_bb·k²/ρ
  となり、和は (π/β)·(k²/ρ)·(h_aa + h_bb) = 0。
  次段 (2b-3c) では 3 次元動径の補題と合わせて qg7bLap(U_β) = 0 へ組み立てる。
  sympy で照合済み: L S = 0、各微分公式、数値 3 例で 0。
  定理 13 件。
-/
import CFT.Quantum.QG7cChainClosedForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open scoped Topology

namespace CFT.QG7c

open CFT.QG7b

/-- 線形写像 t ↦ 2πt/β の微分。 -/
theorem qg7c_linear_hasDerivAt {β : ℝ} (x : ℝ) :
    HasDerivAt (fun t => 2 * Real.pi * t / β) (2 * Real.pi / β) x := by
  have h1 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact h1.div_const β

/-- h の a 方向の微分に鎖の法則を適用したもの (ρ 方向)。 -/
theorem qg7c_h_scaled_hasDerivAt_a {β ρ z : ℝ}
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun ρ' => qg7cH (2 * Real.pi * ρ' / β) (2 * Real.pi * z / β))
      ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2
        * (2 * Real.pi / β)) ρ := by
  have h : HasDerivAt ((fun a' => qg7cH a' (2 * Real.pi * z / β)) ∘ (fun ρ' => 2 * Real.pi * ρ' / β))
      ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2
        * (2 * Real.pi / β)) ρ :=
    HasDerivAt.comp ρ (qg7c_h_hasDerivAt_a hD) (qg7c_linear_hasDerivAt ρ)
  exact h

/-- h の a 方向の 2 階微分に鎖の法則を適用したもの (ρ 方向)。 -/
theorem qg7c_h_a_scaled_hasDerivAt {β ρ z : ℝ}
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun ρ' => (1 - Real.cosh (2 * Real.pi * ρ' / β) * Real.cos (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ' / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
      ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β)) ρ := by
  have h : HasDerivAt ((fun a' => (1 - Real.cosh a' * Real.cos (2 * Real.pi * z / β))
        / (Real.cosh a' - Real.cos (2 * Real.pi * z / β)) ^ 2) ∘ (fun ρ' => 2 * Real.pi * ρ' / β))
      ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β)) ρ :=
    HasDerivAt.comp ρ (qg7c_h_a2_hasDerivAt hD) (qg7c_linear_hasDerivAt ρ)
  exact h

/-- h の b 方向の微分に鎖の法則を適用したもの (z 方向)。 -/
theorem qg7c_h_scaled_hasDerivAt_b {β ρ z : ℝ}
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun z' => qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z' / β))
      ((-(Real.sinh (2 * Real.pi * ρ / β) * Real.sin (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
        * (2 * Real.pi / β)) z := by
  have h : HasDerivAt ((fun b' => qg7cH (2 * Real.pi * ρ / β) b') ∘ (fun z' => 2 * Real.pi * z' / β))
      ((-(Real.sinh (2 * Real.pi * ρ / β) * Real.sin (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
        * (2 * Real.pi / β)) z :=
    HasDerivAt.comp z (qg7c_h_hasDerivAt_b hD) (qg7c_linear_hasDerivAt z)
  exact h

/-- h の b 方向の 2 階微分に鎖の法則を適用したもの (z 方向)。 -/
theorem qg7c_h_b_scaled_hasDerivAt {β ρ z : ℝ}
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun z' => -(Real.sinh (2 * Real.pi * ρ / β) * Real.sin (2 * Real.pi * z' / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z' / β)) ^ 2)
      ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β)) z := by
  have h : HasDerivAt ((fun b' => -(Real.sinh (2 * Real.pi * ρ / β) * Real.sin b')
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos b') ^ 2) ∘ (fun z' => 2 * Real.pi * z' / β))
      ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β)) z :=
    HasDerivAt.comp z (qg7c_h_b2_hasDerivAt hD) (qg7c_linear_hasDerivAt z)
  exact h

/-- S の ρ 方向の 1 階微分。 -/
theorem qg7c_s_hasDerivAt_rho {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun ρ' => qg7cS β ρ' z)
      ((Real.pi / β) * ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
          / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2
          * (2 * Real.pi / β) * ρ
          - qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z / β)) / ρ ^ 2) ρ := by
  simp only [qg7cS]
  have hid : HasDerivAt (fun ρ' : ℝ => ρ') 1 ρ := hasDerivAt_id ρ
  have h1 := (qg7c_h_scaled_hasDerivAt_a hD).const_mul (Real.pi / β)
  have h2 := h1.div hid hρ
  convert h2 using 1
  ring

/-- 分母が 0 でない点の近傍では、S の ρ 方向の微分は 1 階微分の式に一致する。 -/
theorem qg7c_s_deriv_rho_eventuallyEq {β ρ₀ z : ℝ} (hβ : β ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ₀ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    (deriv (fun ρ' => qg7cS β ρ' z)) =ᶠ[𝓝 ρ₀]
      (fun ρ' => (Real.pi / β) * ((1 - Real.cosh (2 * Real.pi * ρ' / β) * Real.cos (2 * Real.pi * z / β))
          / (Real.cosh (2 * Real.pi * ρ' / β) - Real.cos (2 * Real.pi * z / β)) ^ 2
          * (2 * Real.pi / β) * ρ'
          - qg7cH (2 * Real.pi * ρ' / β) (2 * Real.pi * z / β)) / ρ' ^ 2) := by
  have hlin : Continuous (fun ρ' : ℝ => 2 * Real.pi * ρ' / β) :=
    (continuous_const.mul continuous_id).div_const β
  have hcont : ContinuousAt
      (fun ρ' => Real.cosh (2 * Real.pi * ρ' / β) - Real.cos (2 * Real.pi * z / β)) ρ₀ := by
    apply ContinuousAt.sub
    · exact (Real.continuous_cosh.comp hlin).continuousAt
    · exact continuousAt_const
  filter_upwards [hcont.eventually_ne hD, (continuousAt_id.eventually_ne hρ₀)] with ρ' hD' hρ'
  exact (qg7c_s_hasDerivAt_rho hβ hρ' hD').deriv

/-- S の ρ 方向の 2 階微分 (1 階微分の式を微分したもの)。 -/
theorem qg7c_s_deriv2_rho_hasDerivAt {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun ρ' => (Real.pi / β) * ((1 - Real.cosh (2 * Real.pi * ρ' / β) * Real.cos (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ' / β) - Real.cos (2 * Real.pi * z / β)) ^ 2
        * (2 * Real.pi / β) * ρ'
        - qg7cH (2 * Real.pi * ρ' / β) (2 * Real.pi * z / β)) / ρ' ^ 2)
      ((Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3
        * (2 * Real.pi / β) ^ 2 * ρ ^ 2
        - 2 * ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
          / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
          * (2 * Real.pi / β) * ρ
        + 2 * qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z / β)) / ρ ^ 3)) ρ := by
  have hHa := qg7c_h_a_scaled_hasDerivAt (β := β) (ρ := ρ) (z := z) hD
  have hH := qg7c_h_scaled_hasDerivAt_a (β := β) (ρ := ρ) (z := z) hD
  have hid : HasDerivAt (fun ρ' : ℝ => ρ') 1 ρ := hasDerivAt_id ρ
  have hAk := (hHa.mul_const (2 * Real.pi / β)).mul hid
  have hN := hAk.sub hH
  have hden : HasDerivAt (fun ρ' => ρ' ^ 2) (2 * ρ) ρ := by
    simpa using (hid.pow 2)
  have h := (hN.const_mul (Real.pi / β)).div hden (pow_ne_zero 2 hρ)
  convert h using 1
  rw [← mul_div_assoc (Real.pi / β) _ (ρ ^ 3), div_eq_div_iff (pow_ne_zero 3 hρ) (pow_ne_zero 2 (pow_ne_zero 2 hρ))]
  ring

/-- S の ρ 方向の 2 階反復微分の値。 -/
theorem qg7c_s_iteratedDeriv_two_rho {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    iteratedDeriv 2 (fun ρ' => qg7cS β ρ' z) ρ
      = (Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3
        * (2 * Real.pi / β) ^ 2 * ρ ^ 2
        - 2 * ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
          / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
          * (2 * Real.pi / β) * ρ
        + 2 * qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z / β)) / ρ ^ 3) := by
  rw [qg7b_iteratedDeriv_two,
    Filter.EventuallyEq.deriv_eq (qg7c_s_deriv_rho_eventuallyEq hβ hρ hD)]
  exact (qg7c_s_deriv2_rho_hasDerivAt hβ hρ hD).deriv

/-- S の z 方向の 1 階微分。 -/
theorem qg7c_s_hasDerivAt_z {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun z' => qg7cS β ρ z')
      ((Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β) * Real.sin (2 * Real.pi * z / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
        * (2 * Real.pi / β)) / ρ) z := by
  simp only [qg7cS]
  have h1 := (qg7c_h_scaled_hasDerivAt_b hD).const_mul (Real.pi / β)
  have h2 := h1.div_const ρ
  exact h2

/-- 分母が 0 でない点の近傍では、S の z 方向の微分は 1 階微分の式に一致する。 -/
theorem qg7c_s_deriv_z_eventuallyEq {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    (deriv (fun z' => qg7cS β ρ z')) =ᶠ[𝓝 z]
      (fun z' => (Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β) * Real.sin (2 * Real.pi * z' / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z' / β)) ^ 2)
        * (2 * Real.pi / β)) / ρ) := by
  have hlin : Continuous (fun z' : ℝ => 2 * Real.pi * z' / β) :=
    (continuous_const.mul continuous_id).div_const β
  have hcont : ContinuousAt
      (fun z' => Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z' / β)) z := by
    apply ContinuousAt.sub
    · exact continuousAt_const
    · exact (Real.continuous_cos.comp hlin).continuousAt
  filter_upwards [hcont.eventually_ne hD] with z' hD'
  exact (qg7c_s_hasDerivAt_z hβ hρ hD').deriv

/-- S の z 方向の 2 階微分 (1 階微分の式を微分したもの)。 -/
theorem qg7c_s_deriv2_z_hasDerivAt {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    HasDerivAt (fun z' => (Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β) * Real.sin (2 * Real.pi * z' / β))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z' / β)) ^ 2)
        * (2 * Real.pi / β)) / ρ)
      ((Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β) ^ 2) / ρ) z := by
  have hHb := qg7c_h_b_scaled_hasDerivAt (β := β) (ρ := ρ) (z := z) hD
  have h := (((hHb.mul_const (2 * Real.pi / β)).const_mul (Real.pi / β)).div_const ρ)
  convert h using 1
  ring

/-- S の z 方向の 2 階反復微分の値。 -/
theorem qg7c_s_iteratedDeriv_two_z {β ρ z : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    iteratedDeriv 2 (fun z' => qg7cS β ρ z') z
      = (Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β) ^ 2) / ρ := by
  rw [qg7b_iteratedDeriv_two,
    Filter.EventuallyEq.deriv_eq (qg7c_s_deriv_z_eventuallyEq hβ hρ hD)]
  exact (qg7c_s_deriv2_z_hasDerivAt hβ hρ hD).deriv

/-- 主定理: 動径作用素 L S = ∂²_ρ S + (2/ρ)∂_ρ S + ∂²_z S = 0。 -/
theorem qg7c_radial_operator_eq_zero {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hD : Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) ≠ 0) :
    iteratedDeriv 2 (fun ρ' => qg7cS β ρ' z) ρ
      + (2 / ρ) * deriv (fun ρ' => qg7cS β ρ' z) ρ
      + iteratedDeriv 2 (fun z' => qg7cS β ρ z') z = 0 := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hh : (-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
      + (-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3) = 0 := by
    have h := qg7c_h_harmonic hD
    rwa [qg7c_h_iteratedDeriv_two_a hD, qg7c_h_iteratedDeriv_two_b hD] at h
  rw [qg7c_s_iteratedDeriv_two_rho hβ0 hρ0 hD,
    (qg7c_s_hasDerivAt_rho hβ0 hρ0 hD).deriv,
    qg7c_s_iteratedDeriv_two_z hβ0 hρ0 hD]
  have hfact : (Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3
        * (2 * Real.pi / β) ^ 2 * ρ ^ 2
        - 2 * ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
          / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2)
          * (2 * Real.pi / β) * ρ
        + 2 * qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z / β)) / ρ ^ 3)
      + (2 / ρ) * ((Real.pi / β) * ((1 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β))
          / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 2
          * (2 * Real.pi / β) * ρ
          - qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z / β)) / ρ ^ 2)
      + (Real.pi / β) * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        * (2 * Real.pi / β) ^ 2) / ρ
      = (Real.pi / β) * ((2 * Real.pi / β) ^ 2 / ρ)
        * ((-(Real.sinh (2 * Real.pi * ρ / β)
          * (2 - Real.cosh (2 * Real.pi * ρ / β) * Real.cos (2 * Real.pi * z / β)
            - Real.cos (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)
        + (-(Real.sinh (2 * Real.pi * ρ / β)
          * (Real.cos (2 * Real.pi * z / β)
            * (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))
            - 2 * Real.sin (2 * Real.pi * z / β) ^ 2))
        / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) ^ 3)) := by
    field_simp
    ring
  rw [hfact, hh]
  simp

end CFT.QG7c
