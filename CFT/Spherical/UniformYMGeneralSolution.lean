/-
  一様な Yang–Mills 方向の線形化と、その一般解。

  一様場の方程式 f″ = 2f(1 − f²) の右辺 g(f) = 2f(1 − f²) は
  g′(f) = 2 − 6f² をみたし、障壁の頂上 f = 0 では g′(0) = 2。
  線形化の剰余はちょうど −2δf³（3 次）である。線形化方程式
  δf″ = 2δf の解は区間上で
    δf(η) = δf(η₀)cosh(√2(η − η₀))
             + δf′(η₀)sinh(√2(η − η₀))/√2
  に限る（係数が定数であることから従う一意性）。成長する解
  e^{√2η} は帽子の寿命 η ∈ [−π/2, π/2] のあいだにちょうど
  e^{√2π} 倍になり、cosh 型の解は中心から端までに
  e^{√2π/2}/2 倍以上になる。

  方程式 f″ = 2f(1 − f²) 自体の導出（作用の縮約と一様 ansatz の
  同定）はここでは行わない。証明するのは線形化の係数と剰余、
  線形化方程式の一般解、成長率である。
-/
import CFT.Spherical.OmegaLastItems
import CFT.Spherical.SliceIntervalForms
import CFT.Spherical.UniformYangMillsLinearization

open Real Set

namespace CFT.UniformYM

/-- 右辺 g(f) = 2f(1 − f²) の微分係数は g′(f) = 2 − 6f²。
    種類: 定理（微分の計算）／ 強さ: すべての f ／ 仮定: なし -/
theorem uniform_rhs_hasDerivAt (f : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y * (1 - y * y)) (2 - 6 * f ^ 2) f := by
  have h := ((hasDerivAt_id f).const_mul 2).mul
    (((hasDerivAt_id f).mul (hasDerivAt_id f)).const_sub 1)
  exact h.congr_deriv (by simp only [id_eq]; ring)

/-- 線形化の剰余: g(δ) = 2δ − 2δ³ であり、線形項からのずれは
    ちょうど 2|δ|³（3 次）である。
    種類: 定理（恒等式と評価）／ 強さ: すべての δ ／ 仮定: なし -/
theorem uniform_rhs_linearization_remainder (δ : ℝ) :
    2 * δ * (1 - δ * δ) = 2 * δ - 2 * δ ^ 3 ∧
    |2 * δ * (1 - δ * δ) - 2 * δ| = 2 * |δ| ^ 3 := by
  constructor
  · ring
  · have h : 2 * δ * (1 - δ * δ) - 2 * δ = -(2 * δ ^ 3) := by ring
    rw [h, abs_neg, abs_mul, abs_pow]
    norm_num

/-- 線形化方程式 δf″ = 2δf の cosh 型の基本解。 -/
noncomputable def sphaleronCosh (η0 η : ℝ) : ℝ := cosh (Real.sqrt 2 * (η - η0))

/-- 線形化方程式 δf″ = 2δf の sinh 型の基本解（微分が cosh 型）。 -/
noncomputable def sphaleronSinhDiv (η0 η : ℝ) : ℝ :=
  sinh (Real.sqrt 2 * (η - η0)) / Real.sqrt 2

theorem sphaleronCosh_hasDerivAt (η0 η : ℝ) :
    HasDerivAt (sphaleronCosh η0) (2 * sphaleronSinhDiv η0 η) η := by
  have hk : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hu : HasDerivAt (fun t : ℝ => Real.sqrt 2 * (t - η0))
      (Real.sqrt 2) η := by
    simpa using ((hasDerivAt_id η).sub_const η0).const_mul (Real.sqrt 2)
  have h := (Real.hasDerivAt_cosh (Real.sqrt 2 * (η - η0))).comp η hu
  convert h using 1
  unfold sphaleronSinhDiv
  field_simp
  linear_combination
    -1 * sinh (Real.sqrt 2 * (η - η0)) *
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem sphaleronSinhDiv_hasDerivAt (η0 η : ℝ) :
    HasDerivAt (sphaleronSinhDiv η0) (sphaleronCosh η0 η) η := by
  have hk : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hu : HasDerivAt (fun t : ℝ => Real.sqrt 2 * (t - η0))
      (Real.sqrt 2) η := by
    simpa using ((hasDerivAt_id η).sub_const η0).const_mul (Real.sqrt 2)
  have h := ((Real.hasDerivAt_sinh (Real.sqrt 2 * (η - η0))).comp η hu).div_const
    (Real.sqrt 2)
  convert h using 1
  unfold sphaleronCosh
  field_simp

/-- 基本解の Wronskian 型の恒等式 cosh² − 2(sinh/√2)² = 1。
    種類: 定理（恒等式）／ 強さ: すべての η ／ 仮定: なし -/
theorem sphaleron_fundamental_identity (η0 η : ℝ) :
    sphaleronCosh η0 η ^ 2 - 2 * sphaleronSinhDiv η0 η ^ 2 = 1 := by
  unfold sphaleronCosh sphaleronSinhDiv
  rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := Real.cosh_sq (Real.sqrt 2 * (η - η0))
  linarith

/-- 一般解: δf″ = 2δf の解は区間上で初期値で決まる形に限る。
    係数 α = δf·cosh − δf′·(sinh/√2) と
    β = δf′·cosh − 2δf·(sinh/√2) の微分が消えることから従う。
    種類: 定理（一意性と表示）／ 強さ: 区間全体 ／
    仮定: δf と δf′ の微分の存在、δf″ = 2δf（`hud` の形） -/
theorem sphaleron_linearized_general_solution
    (p q η0 : ℝ) (hη0 : η0 ∈ Ioo p q) (u ud : ℝ → ℝ)
    (hu : ∀ η ∈ Ioo p q, HasDerivAt u (ud η) η)
    (hud : ∀ η ∈ Ioo p q, HasDerivAt ud (2 * u η) η) :
    ∀ η ∈ Ioo p q, u η = u η0 * sphaleronCosh η0 η
      + ud η0 * sphaleronSinhDiv η0 η := by
  have hα : ∀ η ∈ Ioo p q,
      HasDerivAt (fun t => u t * sphaleronCosh η0 t
        - ud t * sphaleronSinhDiv η0 t) 0 η := by
    intro η hη
    have h := ((hu η hη).mul (sphaleronCosh_hasDerivAt η0 η)).sub
      ((hud η hη).mul (sphaleronSinhDiv_hasDerivAt η0 η))
    convert h using 1
    ring
  have hβ : ∀ η ∈ Ioo p q,
      HasDerivAt (fun t => ud t * sphaleronCosh η0 t
        - 2 * u t * sphaleronSinhDiv η0 t) 0 η := by
    intro η hη
    have h := ((hud η hη).mul (sphaleronCosh_hasDerivAt η0 η)).sub
      (((hu η hη).const_mul 2).mul (sphaleronSinhDiv_hasDerivAt η0 η))
    convert h using 1
    ring
  intro η hη
  have hαeq := CFT.SliceInterval.const_on_Ioo p q
    (fun t => u t * sphaleronCosh η0 t - ud t * sphaleronSinhDiv η0 t)
    hα η hη η0 hη0
  have hβeq := CFT.SliceInterval.const_on_Ioo p q
    (fun t => ud t * sphaleronCosh η0 t - 2 * u t * sphaleronSinhDiv η0 t)
    hβ η hη η0 hη0
  have hc0 : sphaleronCosh η0 η0 = 1 := by simp [sphaleronCosh]
  have hs0 : sphaleronSinhDiv η0 η0 = 0 := by simp [sphaleronSinhDiv]
  simp only [] at hαeq hβeq
  rw [hc0, hs0] at hαeq hβeq
  simp only [mul_one, mul_zero, sub_zero] at hαeq hβeq
  have hid := sphaleron_fundamental_identity η0 η
  linear_combination (sphaleronCosh η0 η) * hαeq
    + (sphaleronSinhDiv η0 η) * hβeq - (u η) * hid

/-- 成長率: e^{√2η} は η = −π/2 から η = π/2 までにちょうど
    e^{√2π} 倍になり、cosh(√2η) は中心から端までに
    e^{√2π/2}/2 倍以上になる。
    種類: 定理（成長の評価）／ 強さ: 帽子の寿命の区間 ／ 仮定: なし -/
theorem sphaleron_growth_over_cap :
    Real.exp (Real.sqrt 2 * (Real.pi / 2))
        / Real.exp (Real.sqrt 2 * (-(Real.pi / 2)))
      = Real.exp (Real.sqrt 2 * Real.pi) ∧
    Real.exp (Real.sqrt 2 * (Real.pi / 2)) / 2
      ≤ cosh (Real.sqrt 2 * (Real.pi / 2)) := by
  constructor
  · rw [← Real.exp_sub]
    congr 1
    ring
  · rw [Real.cosh_eq]
    have hpos := Real.exp_pos (-(Real.sqrt 2 * (Real.pi / 2)))
    linarith

/-- 組立て: 線形化の係数は 2、剰余は 3 次、成長率は e^{√2π}。
    一方で非線形の方程式のエネルギーは保存し、幾何の振幅
    Ω′² + Ω² は場によらない。
    種類: 定理（組立て）／ 強さ: 上記の各成分 ／
    仮定: 一様場の方程式 f″ = 2f(1 − f²) の導出は入力 -/
theorem sphaleron_linearization_assembly :
    HasDerivAt (fun f : ℝ => 2 * f * (1 - f * f)) 2 0 ∧
    (∀ δ : ℝ, |2 * δ * (1 - δ * δ) - 2 * δ| = 2 * |δ| ^ 3) ∧
    Real.exp (Real.sqrt 2 * (Real.pi / 2))
        / Real.exp (Real.sqrt 2 * (-(Real.pi / 2)))
      = Real.exp (Real.sqrt 2 * Real.pi) ∧
    (∀ (f f1 : ℝ → ℝ) (η : ℝ), HasDerivAt f (f1 η) η →
      HasDerivAt f1 (2 * f η * (1 - f η * f η)) η →
      HasDerivAt (fun t => f1 t * f1 t + (1 - f t * f t) * (1 - f t * f t))
        0 η) ∧
    ∀ a η η0 : ℝ, (-(a * sin (η - η0))) ^ 2 + (a * cos (η - η0)) ^ 2 = a ^ 2 :=
  ⟨sphaleron_linearization_coefficient,
    fun δ => (uniform_rhs_linearization_remainder δ).2,
    sphaleron_growth_over_cap.1,
    fun f f1 η hf hf1 => CFT.OL.ol_ym_energy η hf hf1,
    fun a η η0 => CFT.OL.ol_geometry_rigid a η η0⟩

end CFT.UniformYM
