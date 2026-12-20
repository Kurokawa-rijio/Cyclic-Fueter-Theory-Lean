/-
  一様な Yang–Mills 方向の線形化。

  一様場 f(η) の方程式 f″ = 2f(1 − f²) の右辺を f = 0（帽子、
  二重井戸の障壁の頂上）のまわりで線形化すると、微分係数は 2 で
  あり、摂動は δf″ = 2δf に従う。その解 cosh(√2η) は成長率 √2 で
  増え、帽子の寿命 η ∈ [−π/2, π/2] のあいだに
  cosh(√2π) ≥ e^{√2π}/2 倍の大きさに達する。

  方程式 f″ = 2f(1 − f²) 自体の導出（作用の縮約）はここでは
  行わない。証明するのは線形化の係数、解の微分、成長の下界である。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real

namespace CFT.UniformYM

/-- 右辺 g(f) = 2f(1 − f²) の f = 0 での微分係数は 2。
    すなわち障壁の頂上のまわりの線形化は δf″ = 2δf。
    種類: 定理（微分の計算）／ 強さ: 線形化の係数の決定 ／ 仮定: なし -/
theorem sphaleron_linearization_coefficient :
    HasDerivAt (fun f : ℝ => 2 * f * (1 - f * f)) 2 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_sub 1)
  convert h using 1
  norm_num

/-- δf(η) = cosh(√2η) は δf″ = 2δf の解であり、
    η = π での値は e^{√2π}/2 以上である。
    種類: 定理（微分の計算と下界）／ 強さ: 任意の点 η と成長の下界 ／
    仮定: なし -/
theorem sphaleron_linearized_solution (η : ℝ) :
    HasDerivAt (fun t : ℝ => cosh (Real.sqrt 2 * t))
      (Real.sqrt 2 * sinh (Real.sqrt 2 * η)) η ∧
    HasDerivAt (fun t : ℝ => Real.sqrt 2 * sinh (Real.sqrt 2 * t))
      (2 * cosh (Real.sqrt 2 * η)) η ∧
    Real.exp (Real.sqrt 2 * Real.pi) / 2 ≤ cosh (Real.sqrt 2 * Real.pi) := by
  have hu : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) η := by
    simpa using (hasDerivAt_id η).const_mul (Real.sqrt 2)
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.hasDerivAt_cosh (Real.sqrt 2 * η)).comp η hu
    convert h using 1
    ring
  · have h := ((Real.hasDerivAt_sinh (Real.sqrt 2 * η)).comp η hu).const_mul
      (Real.sqrt 2)
    convert h using 1
    linear_combination -(cosh (Real.sqrt 2 * η)) *
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  · rw [Real.cosh_eq]
    have hpos := Real.exp_pos (-(Real.sqrt 2 * Real.pi))
    linarith

end CFT.UniformYM
