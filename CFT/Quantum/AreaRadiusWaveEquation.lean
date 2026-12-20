/-
  面積半径 r = Ωsinχ の波動方程式。

  Ω が η のみの関数で Ω″ = −Ω（帽子のトレースの方程式）をみたせば、
  r(η, χ) = Ω(η)sinχ は平らな 2 次元の波動方程式 r_ηη = r_χχ を
  みたす。帽子 Ω = ℓcosη では両辺とも −ℓcosηsinχ であり、
  首 Ω = ℓ/sinχ では r = ℓ（定数）である。

  トレースの方程式 Ω″ = −Ω 自体の導出はここでは行わず、
  仮定として明示する。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real

namespace CFT.AreaRadius

/-- Ω″ = −Ω なら r = Ω(η)sinχ について r_ηη = r_χχ。
    2 階微分を HasDerivAt の連鎖で与え、値が一致することを示す。
    種類: 定理（微分の計算）／ 強さ: 任意の点 (η, χ) ／
    仮定: Ω の微分と Ω″ = −Ω（`hΩ1` の形で入力） -/
theorem radius_wave_of_omega (Ω Ω1 : ℝ → ℝ) (η χ : ℝ)
    (hΩ : HasDerivAt Ω (Ω1 η) η)
    (hΩ1 : HasDerivAt Ω1 (-Ω η) η) :
    HasDerivAt (fun t : ℝ => Ω t * sin χ) (Ω1 η * sin χ) η ∧
    HasDerivAt (fun t : ℝ => Ω1 t * sin χ) ((-Ω η) * sin χ) η ∧
    HasDerivAt (fun s : ℝ => Ω η * sin s) (Ω η * cos χ) χ ∧
    HasDerivAt (fun s : ℝ => Ω η * cos s) (Ω η * (-sin χ)) χ ∧
    (-Ω η) * sin χ = Ω η * (-sin χ) := by
  refine ⟨hΩ.mul_const (sin χ), hΩ1.mul_const (sin χ),
    (hasDerivAt_sin χ).const_mul (Ω η), (hasDerivAt_cos χ).const_mul (Ω η),
    by ring⟩

/-- 帽子 Ω = ℓcosη：r = ℓcosηsinχ は r_ηη = r_χχ = −ℓcosηsinχ。
    種類: 系（帽子への代入）／ 強さ: 任意の点 (η, χ) ／ 仮定: なし -/
theorem cap_radius_wave (l η χ : ℝ) :
    HasDerivAt (fun t : ℝ => (l * cos t) * sin χ) ((l * (-sin η)) * sin χ) η ∧
    HasDerivAt (fun t : ℝ => (l * (-sin t)) * sin χ)
      ((l * (-cos η)) * sin χ) η ∧
    HasDerivAt (fun s : ℝ => (l * cos η) * sin s) ((l * cos η) * cos χ) χ ∧
    HasDerivAt (fun s : ℝ => (l * cos η) * cos s)
      ((l * cos η) * (-sin χ)) χ ∧
    (l * (-cos η)) * sin χ = (l * cos η) * (-sin χ) := by
  refine ⟨((hasDerivAt_cos η).const_mul l).mul_const (sin χ),
    ?_, (hasDerivAt_sin χ).const_mul (l * cos η),
    (hasDerivAt_cos χ).const_mul (l * cos η), by ring⟩
  exact ((hasDerivAt_sin η).neg.const_mul l).mul_const (sin χ)

/-- 首 Ω = ℓ/sinχ では面積半径は r = ℓ（定数）。
    種類: 定理（代入の計算）／ 強さ: sinχ ≠ 0 の点 ／ 仮定: sinχ ≠ 0 -/
theorem neck_radius_const (l χ : ℝ) (hχ : sin χ ≠ 0) :
    (l / sin χ) * sin χ = l :=
  div_mul_cancel₀ l hχ

end CFT.AreaRadius
