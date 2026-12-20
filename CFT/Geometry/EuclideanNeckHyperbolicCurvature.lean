/-
  2 次元計量 dρ² + f(ρ)²dτ² の Gauss 曲率と、Euclid 化した首の曲率。

  直交枠 e⁰ = dρ、e¹ = f dτ に対する接続 1 形式は
  ω¹₀ = f′dτ（反対称に ω⁰₁ = −f′dτ）であり、曲率 2 形式
  Ω¹₀ = dω¹₀ + ω¹_c ∧ ω^c₀ の座標成分を Cartan の第二構造式で
  計算すると Ω¹₀(∂_ρ, ∂_τ) = f″ となる。枠の成分に直すと
  Gauss 曲率は K = −f″/f である。首 f(ρ) = ℓcosh(ρ/ℓ) では
  K = −1/ℓ²、すなわち半径 ℓ の双曲面 H² の曲率になる。

  接続 1 形式の形そのもの（捩れなし・計量両立から決まること）は
  定義として入れており、ここで証明するのは構造式の成分計算と
  cosh への代入である。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real

namespace CFT.EuclideanNeck

/-- 接続 1 形式 ω^a_{b,i}（座標 0 = ρ、1 = τ）：
    ω¹₀ = f′dτ と反対称なものだけが非零。 -/
def om2 (f1 : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a b i =>
  if a = 1 ∧ b = 0 ∧ i = 1 then f1
  else if a = 0 ∧ b = 1 ∧ i = 1 then -f1
  else 0

/-- ∂_iω^a_{b,j}（∂_ρf′ = f″、それ以外は 0）。 -/
def dom2 (f2 : ℝ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun a b i j =>
  if a = 1 ∧ b = 0 ∧ i = 0 ∧ j = 1 then f2
  else if a = 0 ∧ b = 1 ∧ i = 0 ∧ j = 1 then -f2
  else 0

/-- Ω^a_b の座標成分 (ij)：
    ∂_iω_j − ∂_jω_i + Σ_c (ω^a_{c,i}ω^c_{b,j} − ω^a_{c,j}ω^c_{b,i})。 -/
def Om2 (f1 f2 : ℝ) (a b i j : Fin 2) : ℝ :=
  dom2 f2 a b i j - dom2 f2 a b j i
    + ∑ c, (om2 f1 a c i * om2 f1 c b j - om2 f1 a c j * om2 f1 c b i)

/-- Cartan の第二構造式の成分計算：Ω¹₀(∂_ρ, ∂_τ) = f″。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／
    仮定: 接続 1 形式の形（定義 `om2`、`dom2`） -/
theorem warped2_curvature (f1 f2 : ℝ) : Om2 f1 f2 1 0 0 1 = f2 := by
  simp [Om2, dom2, om2, Fin.sum_univ_two]

/-- 枠の成分に直す（e⁰ = dρ、e¹ = f dτ）と Gauss 曲率は K = −f″/f。
    種類: 定理（計算）／ 強さ: 一般の f についての公式 ／
    仮定: f ≠ 0、接続 1 形式の形（定義 `om2`、`dom2`） -/
theorem gauss_curvature_warped2 (f f1 f2 : ℝ) (hf : f ≠ 0) :
    -(Om2 f1 f2 1 0 0 1 / (1 * f)) = -(f2 / f) := by
  rw [warped2_curvature, one_mul]

/-- Euclid 化した首 f(ρ) = ℓcosh(ρ/ℓ) の Gauss 曲率は K = −1/ℓ²。
    f′ = sinh(ρ/ℓ)、f″ = cosh(ρ/ℓ)/ℓ を HasDerivAt で確かめ、
    K = −f″/f の公式に代入する。
    種類: 定理（微分の計算と代入）／ 強さ: 任意の点 ρ ／
    仮定: ℓ ≠ 0、接続 1 形式の形（定義 `om2`、`dom2`） -/
theorem euclidean_neck_gauss_curvature (l ρ : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun y : ℝ => l * cosh (y / l)) (sinh (ρ / l)) ρ ∧
    HasDerivAt (fun y : ℝ => sinh (y / l)) (cosh (ρ / l) / l) ρ ∧
    -(Om2 (sinh (ρ / l)) (cosh (ρ / l) / l) 1 0 0 1 / (1 * (l * cosh (ρ / l))))
      = -1 / l ^ 2 := by
  have hu : HasDerivAt (fun y : ℝ => y / l) (1 / l) ρ :=
    (hasDerivAt_id' ρ).div_const l
  have hc : cosh (ρ / l) ≠ 0 := (cosh_pos _).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := ((Real.hasDerivAt_cosh (ρ / l)).comp ρ hu).const_mul l
    convert h using 1
    field_simp <;> ring
  · have h := (Real.hasDerivAt_sinh (ρ / l)).comp ρ hu
    convert h using 1
    field_simp <;> ring
  · rw [gauss_curvature_warped2 _ _ _ (mul_ne_zero hl hc)]
    field_simp <;> ring

end CFT.EuclideanNeck
