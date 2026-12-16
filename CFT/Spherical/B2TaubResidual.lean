/-
  B2-3.2.2 / B2-3.2.3（Q₁^full・Q₂^full への候補代入）の代数核と、
  ドリフトと Taub 量の分離。

  候補：C0 モード（ρ = a、ω = 2a、a = tan η）＋一様 W（δW = w(η)）。
  共通密度 D_full（B1-7.3）は
    D_full = V₀(−ω_ηρ − ωρ_η + 3ρρ_η) + V₀′δW(ω_η/2 − ρ_η)
             + sin χ cos χ·δW_ηδW_χ
  で、候補では D_full = −V₀·a·a′ となり w が完全に落ちる。

  残差恒等式：線形化 W 方程式の残差を
    R = δW_uv − (δA·V₀′ + A₀V₀″δW)
  と置くと、二次変分 flux は
    ∂_u QuadF^u + ∂_v QuadF^v = √2·δW_η·R − √2·S
      （S = V₀∂_ηA₂ + V₀′δW∂_ηδA）
  をみたし、変形スライスのエネルギー E_i(s) のドリフトは
    E_i(s₂) − E_i(s₁) = −√2·Q_i^full + √2·Res_i,
    Res_i = ∬_{R_i} sin²χ·δW_η·R
  と分解する。解でない候補（Galerkin 一様モード w = cos η は
  R = −cos η(1 − 2cos²χ)/sin²χ ≠ 0）ではドリフトと Q_i は一致しない。
  Q₀ では残差密度 sin η cos η(1 − 2cos²χ) の χ 積分が消えるため
  ドリフトは自動的に Q₀ と一致するが、Q₁・Q₂ の掃引領域では消えない。

  構造的帰結：C0 モード a = ±tan η は ξ₀ = ∂_η の純ゲージ方向
  （B1-1.4）であり厳密な線形化解だが、Q₀^full = −(5π/64)(a₂² − a₁²)
  は一般に非ゼロである。すなわち W-flux 由来の Q_i は FMM の Taub 量
  そのものではなく、その破れは線形化不安定性を意味しない。
  sympy 照合：検証記録（厳密部全 PASS、
  数値部はフロート診断）。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Real

namespace CFT.B2TaubResidual

/-- flux 残差恒等式の代数核：
    δW_u = (δW_η − δW_χ)/√2、δW_v = (δW_η + δW_χ)/√2、
    B_η = S + (δA·V₀′ + A₀V₀″δW)·δW_η、
    δW_uv = R + δA·V₀′ + A₀V₀″δW のもとで
    δW_v·δW_uv + δW_u·δW_uv − √2·B_η = √2·δW_η·R − √2·S。
    √2 は sq2（sq2² = 2）として扱う。 -/
theorem flux_residual_identity
    (sq2 dWe dWc R S dA Vp A0 Vpp dW : ℝ) (hsq : sq2 ^ 2 = 2) (hne : sq2 ≠ 0) :
    ((dWe + dWc) / sq2) * (R + dA * Vp + A0 * Vpp * dW)
      + ((dWe - dWc) / sq2) * (R + dA * Vp + A0 * Vpp * dW)
      - sq2 * (S + (dA * Vp + A0 * Vpp * dW) * dWe)
    = sq2 * dWe * R - sq2 * S := by
  field_simp
  linear_combination (- dWe * (R + dA * Vp + A0 * Vpp * dW)) * hsq

/-- flux 差 QuadF^v − QuadF^u = −δW_ηδW_χ の代数核
    （δW_u = (δW_η − δW_χ)/√2、δW_v = (δW_η + δW_χ)/√2）。 -/
theorem flux_diff_eta_chi
    (sq2 dWe dWc B : ℝ) (hsq : sq2 ^ 2 = 2) (hne : sq2 ≠ 0) :
    (((dWe - dWc) / sq2) ^ 2 / 2 - B) - (((dWe + dWc) / sq2) ^ 2 / 2 - B)
    = - dWe * dWc := by
  field_simp
  nlinarith [hsq]

/-- dω 係数の分解：sin²χ(√2·δW_η·R − √2·S)
    + (2 sin χ cos χ/√2)(−δW_ηδW_χ)
    = −√2·D_full + √2·sin²χ·δW_η·R、
    D_full = sin²χ·S + sin χ cos χ·δW_ηδW_χ。 -/
theorem domega_coeff_decomp
    (sq2 s c dWe dWc R S : ℝ) (hsq : sq2 ^ 2 = 2) (hne : sq2 ≠ 0) :
    s ^ 2 * (sq2 * dWe * R - sq2 * S) + (2 * s * c / sq2) * (- dWe * dWc)
    = - sq2 * (s ^ 2 * S + s * c * dWe * dWc) + sq2 * s ^ 2 * dWe * R := by
  field_simp
  linear_combination (s * c * dWe * dWc) * hsq

/-- C0＋一様 W では D_full = −V₀·a·a′（w が完全に落ちる）：
    ρ = a、ω = 2a、δW_χ = 0 の代入。 -/
theorem c0_uniform_dfull (a ap V0 Vp dW dWe s c : ℝ) :
    V0 * (- (2 * ap) * a - (2 * a) * ap + 3 * a * ap)
      + Vp * dW * ((2 * ap) / 2 - ap) + s * c * dWe * 0
    = - V0 * a * ap := by
  ring

/-- 一様モード w = cos η の残差密度：
    sin²χ·δW_η·R = sin η cos η(1 − 2cos²χ)
    （δW_η = −sin η、R = −cos η(1 − 2cos²χ)/sin²χ、sin χ ≠ 0）。 -/
theorem uniform_residual_density (eta chi : ℝ) (hs : sin chi ≠ 0) :
    sin chi ^ 2 * (- sin eta)
        * (- cos eta * (1 - 2 * cos chi ^ 2) / sin chi ^ 2)
    = sin eta * cos eta * (1 - 2 * cos chi ^ 2) := by
  field_simp
  ring

/-- 残差密度の χ 積分は全スライスでは消える：
    ∫₀^π (1 − 2cos²χ) dχ = 0。これが Q₀ のドリフトが
    残差にもかかわらず自動的である理由。 -/
theorem residual_chi_integral_zero :
    ∫ chi in (0 : ℝ)..π, (1 - 2 * cos chi ^ 2) = 0 := by
  rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable 0 π)
        ((by fun_prop : Continuous fun chi : ℝ => 2 * cos chi ^ 2).intervalIntegrable 0 π)]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [sin_two_mul, sin_pi, sin_zero, mul_zero, sub_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

/-- 数 −(5π/64)(1² − 0²) は非零（数値・軽）。
    （解説：a₁ = 0、a₂ = 1 で Q₀^full がこの値になることは、この定理では示していない。
    W-flux 由来の Q_i が Taub 量そのものではないことの算術核） -/
theorem c0_q0_gauge_nonzero :
    - (5 * π / 64) * ((1 : ℝ) ^ 2 - 0 ^ 2) ≠ 0 := by
  have hpi : (5 * π / 64 : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) (by norm_num)
  simp [hpi]

/-- ドリフト分解の算術：E_i(s₂) − E_i(s₁) = −√2·Q_i + √2·Res_i のもとで、
    Res_i = 0（真の解）ならドリフトは −√2·Q_i に一致し、
    Q_i = 0 でも Res_i ≠ 0 ならドリフトは残る。 -/
theorem drift_decomp_cases (sq2 Q Res : ℝ) :
    (- sq2 * Q + sq2 * Res = - sq2 * Q ↔ sq2 * Res = 0)
    ∧ (- sq2 * 0 + sq2 * Res = sq2 * Res) := by
  constructor
  · constructor
    · intro h; linarith
    · intro h; linarith
  · ring

end CFT.B2TaubResidual
