/-
  Euclid 化した首 `dρ² + ℓ²cosh²(ρ/ℓ)dτ²` の Gauss 曲率。

  直交枠 `e⁰ = dρ`、`e¹ = f dτ`（`f = ℓcosh(ρ/ℓ)`）に対して、
  反対称で捩れのない接続 1 形式は `ω¹₀ = f′dτ` の形に一意に決まる
  （`connection_unique_warped2`）。曲率 2 形式の枠成分から得られる
  Gauss 曲率はすべての点で `K = −1/ℓ²` であり、半径 `ℓ` の双曲面
  `H²` の定曲率に一致する。
-/
import CFT.Geometry.EuclideanNeckHyperbolicCurvature

open Real

namespace CFT.EuclideanNeck

/-- 直交枠 `e⁰ = dρ`、`e¹ = f dτ` の成分 `e^a_i`（座標 `0 = ρ`、`1 = τ`）。 -/
def e2 (f : ℝ) : Fin 2 → Fin 2 → ℝ := fun a i =>
  if a = 0 ∧ i = 0 then 1
  else if a = 1 ∧ i = 1 then f
  else 0

/-- `(de^a)_{ij} = ∂_i e^a_j − ∂_j e^a_i`：非零は `(de¹)_{ρτ} = f′` と
    その反対称なものだけ。 -/
def de2 (f1 : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a i j =>
  if a = 1 ∧ i = 0 ∧ j = 1 then f1
  else if a = 1 ∧ i = 1 ∧ j = 0 then -f1
  else 0

/-- 接続 `om2 f1`（`ω¹₀ = f′dτ`）は捩れなしである：
    `(de^a)_{ij} + Σ_b (ω^a_{b,i}e^b_j − ω^a_{b,j}e^b_i) = 0`。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem om2_torsion_free (f f1 : ℝ) : ∀ a i j,
    de2 f1 a i j + ∑ b, (om2 f1 a b i * e2 f b j - om2 f1 a b j * e2 f b i)
      = 0 := by
  intro a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [de2, e2, om2, Fin.sum_univ_two] <;> try ring

/-- 反対称で捩れのない接続は `om2 f1` に一意に決まる。
    種類: 定理（一意性）／
    強さ: 接続 1 形式の形を定義として置かず、反対称性と
    Cartan の第一構造式（捩れなし）の成分形から導く ／
    仮定: `f ≠ 0`、接続の反対称性、捩れなしの成分形 -/
theorem connection_unique_warped2 (f f1 : ℝ) (hf : f ≠ 0)
    (ω : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hanti : ∀ a b i, ω a b i = -ω b a i)
    (htor : ∀ a i j, de2 f1 a i j
      + ∑ b, (ω a b i * e2 f b j - ω a b j * e2 f b i) = 0) :
    ω = om2 f1 := by
  have hdiag : ∀ a i, ω a a i = 0 := by
    intro a i
    have h := hanti a a i
    linarith
  have hsum : ∀ a, ∑ b, (ω a b 0 * e2 f b 1 - ω a b 1 * e2 f b 0)
      = ω a 1 0 * f - ω a 0 1 := by
    intro a
    simp [Fin.sum_univ_two, e2]
  have ht1 := htor 1 0 1
  have ht0 := htor 0 0 1
  rw [hsum 1] at ht1
  rw [hsum 0] at ht0
  have hde1 : de2 f1 1 0 1 = f1 := by simp [de2]
  have hde0 : de2 f1 0 0 1 = 0 := by simp [de2]
  rw [hde1] at ht1
  rw [hde0] at ht0
  have h101 : ω 1 0 1 = f1 := by
    rw [hdiag 1 0] at ht1
    linarith [ht1]
  have h010 : ω 0 1 0 = 0 := by
    have hd := hdiag 0 1
    have hprod : ω 0 1 0 * f = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exact absurd h hf
  have hentry : ∀ a b i, ω a b i = om2 f1 a b i := by
    rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.forall_fin_two]
      constructor
      · rw [Fin.forall_fin_two]
        constructor <;> simp [om2] <;>
          linarith [hdiag 0 0, hdiag 0 1, hanti 0 1 0, hanti 0 1 1, h010,
            h101]
      · rw [Fin.forall_fin_two]
        constructor <;> simp [om2] <;>
          linarith [hdiag 0 0, hdiag 0 1, hanti 0 1 0, hanti 0 1 1, h010,
            h101]
    · rw [Fin.forall_fin_two]
      constructor
      · rw [Fin.forall_fin_two]
        constructor <;> simp [om2] <;>
          linarith [hdiag 1 0, hdiag 1 1, hanti 1 0 0, hanti 1 0 1, h010,
            h101]
      · rw [Fin.forall_fin_two]
        constructor <;> simp [om2] <;>
          linarith [hdiag 1 0, hdiag 1 1, hanti 1 0 0, hanti 1 0 1, h010,
            h101]
  funext a b i
  exact hentry a b i

/-- 種類: 組立て定理（Euclid 化した首は曲率 `−1/ℓ²` の双曲面）。
    強さ: 接続の形は反対称性と捩れなしから一意に決まり
    （`connection_unique_warped2`）、`f = ℓcosh(ρ/ℓ)` の微分と
    曲率の成分計算から、Gauss 曲率はすべての点 `ρ` で `−1/ℓ²` である。
    曲率 2 形式の枠成分 `−Ω¹₀(∂_ρ, ∂_τ)/f` を Gauss 曲率 `K` と読む
    同定は、仮定 `hK` として型に明示する。
    仮定: `ℓ ≠ 0`、各点での接続の反対称性と捩れなし、曲率の同定 `hK` -/
theorem euclidean_neck_hyperbolic (l : ℝ) (hl : l ≠ 0) (K : ℝ → ℝ)
    (hK : ∀ ρ, K ρ = -(Om2 (sinh (ρ / l)) (cosh (ρ / l) / l) 1 0 0 1
      / (1 * (l * cosh (ρ / l)))))
    (ω : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hanti : ∀ ρ a b i, ω ρ a b i = -ω ρ b a i)
    (htor : ∀ ρ a i j, de2 (sinh (ρ / l)) a i j
      + ∑ b, (ω ρ a b i * e2 (l * cosh (ρ / l)) b j
          - ω ρ a b j * e2 (l * cosh (ρ / l)) b i) = 0) :
    (∀ ρ, ω ρ = om2 (sinh (ρ / l)))
      ∧ (∀ ρ, HasDerivAt (fun y : ℝ => l * cosh (y / l)) (sinh (ρ / l)) ρ
          ∧ HasDerivAt (fun y : ℝ => sinh (y / l)) (cosh (ρ / l) / l) ρ)
      ∧ (∀ ρ, K ρ = -1 / l ^ 2)
      ∧ (-1 / l ^ 2 < 0) := by
  refine ⟨fun ρ => connection_unique_warped2 (l * cosh (ρ / l))
      (sinh (ρ / l)) (mul_ne_zero hl (cosh_pos _).ne') (ω ρ) (hanti ρ)
      (htor ρ),
    fun ρ => ⟨(euclidean_neck_gauss_curvature l ρ hl).1,
      (euclidean_neck_gauss_curvature l ρ hl).2.1⟩,
    fun ρ => (hK ρ).trans (euclidean_neck_gauss_curvature l ρ hl).2.2, ?_⟩
  have h1 : 0 < 1 / l ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero hl)
  have e : -1 / l ^ 2 = -(1 / l ^ 2) := by ring
  rw [e]
  linarith

end CFT.EuclideanNeck
