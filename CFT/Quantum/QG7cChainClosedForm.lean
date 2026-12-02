/-
  QG7c 橋の幾何・第2段 (b-3a) (2026-11-22): 無限和 U_β への移行・第1部

  命題帳 QG7c-2b-2 からの残り: 無限和 U_β 自体への移行 (極限) は
  QG7b-3b-3 の Poisson の公式と合わせて別段に回す、とされていた。
  この段ではその第1部として、Poisson の公式の閉形式
    S(β, ρ, z) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β)-cos(2πz/β))
  の核 h(a, b) = sinh a / (cosh a - cos b) が (a, b) について調和
  (h_aa + h_bb = 0) であることを証明する。鍵は
    h_a = (1 - cosh a·cos b)/(cosh a - cos b)²,
    h_b = -sinh a·sin b/(cosh a - cos b)²,
    h_aa = -sinh a·(2 - cosh a·cos b - cos²b)/(cosh a - cos b)³,
    h_bb = -sinh a·(cos b·(cosh a - cos b) - 2 sin²b)/(cosh a - cos b)³
  で、和は -(sinh a)·(2 - 2cos²b - 2sin²b)/(cosh a - cos b)³ = 0。
  さらに qg7bU ℓ ρ z β が閉形式 (ℓ/2)(1 + S) と等しいことも示す
  (qg7b_chain_poisson 経由)。次段 (2b-3b) では鎖の法則で動径作用素
  L S = ∂²_ρ S + (2/ρ)∂_ρ S + ∂²_z S = 0 を示し、その次 (2b-3c) で
  qg7bLap(U_β) = 0 へ組み立てる。
  sympy で照合済み: h_aa + h_bb = 0、L S = 0、
  h = -Im cot((b + i a)/2) (cot の同一視は Lean では未形式化)。
  定理 10 件、定義 2 件。
-/
import CFT.Quantum.QG7bBetaLimits
import CFT.Quantum.QG7bChainPoisson
import CFT.Quantum.QG7bMultivarLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open scoped Topology

namespace CFT.QG7c

open CFT.QG7b

/-- Poisson の公式の閉形式の核: h(a, b) = sinh a / (cosh a - cos b)。 -/
noncomputable def qg7cH (a b : ℝ) : ℝ :=
  Real.sinh a / (Real.cosh a - Real.cos b)

/-- 鎖の和の閉形式 S(β, ρ, z) = (π/β)·h(2πρ/β, 2πz/β)/ρ。 -/
noncomputable def qg7cS (β ρ z : ℝ) : ℝ :=
  (Real.pi / β) * qg7cH (2 * Real.pi * ρ / β) (2 * Real.pi * z / β) / ρ

/-- h の a 方向の 1 階微分。 -/
theorem qg7c_h_hasDerivAt_a {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    HasDerivAt (fun a' => qg7cH a' b)
      ((1 - Real.cosh a * Real.cos b) / (Real.cosh a - Real.cos b) ^ 2) a := by
  have hden : HasDerivAt (fun a' => Real.cosh a' - Real.cos b) (Real.sinh a) a := by
    simpa using (Real.hasDerivAt_cosh a).sub (hasDerivAt_const a (Real.cos b))
  have h := (Real.hasDerivAt_sinh a).div hden hD
  have hval : (Real.cosh a * (Real.cosh a - Real.cos b) - Real.sinh a * Real.sinh a)
        / (Real.cosh a - Real.cos b) ^ 2
      = (1 - Real.cosh a * Real.cos b) / (Real.cosh a - Real.cos b) ^ 2 := by
    congr 1
    linear_combination Real.cosh_sq_sub_sinh_sq a
  rw [hval] at h
  exact h

/-- h の b 方向の 1 階微分。 -/
theorem qg7c_h_hasDerivAt_b {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    HasDerivAt (fun b' => qg7cH a b')
      (-(Real.sinh a * Real.sin b) / (Real.cosh a - Real.cos b) ^ 2) b := by
  have hnum : HasDerivAt (fun _ : ℝ => Real.sinh a) (0 : ℝ) b :=
    hasDerivAt_const b _
  have hden : HasDerivAt (fun b' => Real.cosh a - Real.cos b') (Real.sin b) b := by
    simpa using (hasDerivAt_const b (Real.cosh a)).sub (Real.hasDerivAt_cos b)
  have h := hnum.div hden hD
  simpa using h

/-- h の a 方向の 2 階微分 (1 階微分の式を微分したもの)。 -/
theorem qg7c_h_a2_hasDerivAt {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    HasDerivAt (fun a' => (1 - Real.cosh a' * Real.cos b) / (Real.cosh a' - Real.cos b) ^ 2)
      (-(Real.sinh a * (2 - Real.cosh a * Real.cos b - Real.cos b ^ 2))
        / (Real.cosh a - Real.cos b) ^ 3) a := by
  have hnum : HasDerivAt (fun a' => 1 - Real.cosh a' * Real.cos b)
      (-Real.sinh a * Real.cos b) a := by
    simpa using (hasDerivAt_const a (1 : ℝ)).sub
      ((Real.hasDerivAt_cosh a).mul (hasDerivAt_const a (Real.cos b)))
  have hden : HasDerivAt (fun a' => (Real.cosh a' - Real.cos b) ^ 2)
      (2 * (Real.cosh a - Real.cos b) * Real.sinh a) a := by
    have hd : HasDerivAt (fun a' => Real.cosh a' - Real.cos b) (Real.sinh a) a := by
      simpa using (Real.hasDerivAt_cosh a).sub (hasDerivAt_const a (Real.cos b))
    simpa using hd.pow 2
  have h := hnum.div hden (pow_ne_zero 2 hD)
  have hval : (-Real.sinh a * Real.cos b * (Real.cosh a - Real.cos b) ^ 2
        - (1 - Real.cosh a * Real.cos b) * (2 * (Real.cosh a - Real.cos b) * Real.sinh a))
        / ((Real.cosh a - Real.cos b) ^ 2) ^ 2
      = -(Real.sinh a * (2 - Real.cosh a * Real.cos b - Real.cos b ^ 2))
        / (Real.cosh a - Real.cos b) ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hD)) (pow_ne_zero 3 hD)]
    ring
  rw [hval] at h
  exact h

/-- h の b 方向の 2 階微分 (1 階微分の式を微分したもの)。 -/
theorem qg7c_h_b2_hasDerivAt {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    HasDerivAt (fun b' => -(Real.sinh a * Real.sin b') / (Real.cosh a - Real.cos b') ^ 2)
      (-(Real.sinh a * (Real.cos b * (Real.cosh a - Real.cos b) - 2 * Real.sin b ^ 2))
        / (Real.cosh a - Real.cos b) ^ 3) b := by
  have hnum : HasDerivAt (fun b' => -(Real.sinh a * Real.sin b'))
      (-(Real.sinh a * Real.cos b)) b := by
    simpa using ((Real.hasDerivAt_sin b).const_mul (Real.sinh a)).neg
  have hden : HasDerivAt (fun b' => (Real.cosh a - Real.cos b') ^ 2)
      (2 * (Real.cosh a - Real.cos b) * Real.sin b) b := by
    have hd : HasDerivAt (fun b' => Real.cosh a - Real.cos b') (Real.sin b) b := by
      simpa using (hasDerivAt_const b (Real.cosh a)).sub (Real.hasDerivAt_cos b)
    simpa using hd.pow 2
  have h := hnum.div hden (pow_ne_zero 2 hD)
  have hval : (-(Real.sinh a * Real.cos b) * (Real.cosh a - Real.cos b) ^ 2
        - -(Real.sinh a * Real.sin b) * (2 * (Real.cosh a - Real.cos b) * Real.sin b))
        / ((Real.cosh a - Real.cos b) ^ 2) ^ 2
      = -(Real.sinh a * (Real.cos b * (Real.cosh a - Real.cos b) - 2 * Real.sin b ^ 2))
        / (Real.cosh a - Real.cos b) ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hD)) (pow_ne_zero 3 hD)]
    ring
  rw [hval] at h
  exact h

/-- 分母が 0 でない点の近傍では、h の a 方向の微分は 1 階微分の式に一致する。 -/
theorem qg7c_h_deriv_a_eventuallyEq {a₀ b : ℝ} (hD : Real.cosh a₀ - Real.cos b ≠ 0) :
    (deriv (fun a' => qg7cH a' b)) =ᶠ[𝓝 a₀]
      (fun a' => (1 - Real.cosh a' * Real.cos b) / (Real.cosh a' - Real.cos b) ^ 2) := by
  have hcont : ContinuousAt (fun a' => Real.cosh a' - Real.cos b) a₀ :=
    (Real.continuous_cosh.continuousAt).sub continuousAt_const
  filter_upwards [hcont.eventually_ne hD] with a ha
  exact (qg7c_h_hasDerivAt_a ha).deriv

/-- 分母が 0 でない点の近傍では、h の b 方向の微分は 1 階微分の式に一致する。 -/
theorem qg7c_h_deriv_b_eventuallyEq {a₀ b : ℝ} (hD : Real.cosh a₀ - Real.cos b ≠ 0) :
    (deriv (fun b' => qg7cH a₀ b')) =ᶠ[𝓝 b]
      (fun b' => -(Real.sinh a₀ * Real.sin b') / (Real.cosh a₀ - Real.cos b') ^ 2) := by
  have hcont : ContinuousAt (fun b' => Real.cosh a₀ - Real.cos b') b :=
    continuousAt_const.sub (Real.continuous_cos.continuousAt)
  filter_upwards [hcont.eventually_ne hD] with b' hb'
  exact (qg7c_h_hasDerivAt_b hb').deriv

/-- h の a 方向の 2 階反復微分の値。 -/
theorem qg7c_h_iteratedDeriv_two_a {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    iteratedDeriv 2 (fun a' => qg7cH a' b) a
      = -(Real.sinh a * (2 - Real.cosh a * Real.cos b - Real.cos b ^ 2))
        / (Real.cosh a - Real.cos b) ^ 3 := by
  rw [qg7b_iteratedDeriv_two,
    Filter.EventuallyEq.deriv_eq (qg7c_h_deriv_a_eventuallyEq hD)]
  exact (qg7c_h_a2_hasDerivAt hD).deriv

/-- h の b 方向の 2 階反復微分の値。 -/
theorem qg7c_h_iteratedDeriv_two_b {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    iteratedDeriv 2 (fun b' => qg7cH a b') b
      = -(Real.sinh a * (Real.cos b * (Real.cosh a - Real.cos b) - 2 * Real.sin b ^ 2))
        / (Real.cosh a - Real.cos b) ^ 3 := by
  rw [qg7b_iteratedDeriv_two,
    Filter.EventuallyEq.deriv_eq (qg7c_h_deriv_b_eventuallyEq hD)]
  exact (qg7c_h_b2_hasDerivAt hD).deriv

/-- 主定理: h は (a, b) について調和 (h_aa + h_bb = 0)。 -/
theorem qg7c_h_harmonic {a b : ℝ} (hD : Real.cosh a - Real.cos b ≠ 0) :
    iteratedDeriv 2 (fun a' => qg7cH a' b) a
      + iteratedDeriv 2 (fun b' => qg7cH a b') b = 0 := by
  rw [qg7c_h_iteratedDeriv_two_a hD, qg7c_h_iteratedDeriv_two_b hD, ← add_div,
    div_eq_zero_iff]
  left
  linear_combination 2 * Real.sinh a * Real.sin_sq_add_cos_sq b

/-- U_β は閉形式 (ℓ/2)(1 + S) と等しい (Poisson の公式経由)。 -/
theorem qg7c_u_eq_closed {ℓ ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    qg7bU ℓ ρ z β = (ℓ / 2) * (1 + qg7cS β ρ z) := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hdiv : ∀ x : ℝ, Real.pi / (β * ρ) * x = Real.pi / β * x / ρ := by
    intro x
    field_simp
  simp only [qg7bU, qg7cS, qg7cH]
  rw [qg7b_chain_poisson hρ hβ, hdiv]

end CFT.QG7c
