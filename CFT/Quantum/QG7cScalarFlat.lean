/-
  QG7c 二つの鞍点の間の橋・第1段 (2026-11-22): 橋の幾何はスカラー平坦

  命題帳 QG7c: トールマン宇宙と BR 時空の二つの鞍点の間の量子的な振幅
  として橋を探す。この段では、橋の候補である U_β の族 (QG7b) の幾何
  g = U²δ のスカラー曲率を調べる。4 次元の共形変換公式 (ĝ = δ 平坦) は
  R = -6(Δ ln U + |∇ ln U|²)/U² で、QG7b-2c の log 恒等式
  Δ ln U + |∇ ln U|² = ΔU/U (qg7b_log_lap) により R = -6ΔU/U³。
  したがって調和な U (ΔU = 0) に対して R = 0: 橋の幾何は源を除いて
  スカラー平坦で、バルクの Einstein–Hilbert 密度 R√g = -6UΔU も
  恒等的に 0。すなわち鞍点間の作用の差はバルクではなく境界項・源の
  寄与のみに帰着する (境界項の評価と振幅 e^{-ΔS} 自体は残る)。
  sympy で照合済み: 球面 U = 2/(1+r²) では R = 12 (単位 S⁴)、
  U = e^{x₀} では R = -6e^{-2x₀}、U = 1+r² では R = -48/(1+r²)³、
  U_T = (ℓ/2)(1+r⁻²) では ΔU = 0 より R = 0、非動径の例
  (u = 1 + x₀² + 2x₁² + 3x₂² + 4x₃² + x₀x₁、Δu = 20) でも恒等式が成立。
  証明中の注意: `field_simp` はここでは選言ゴール (`True ∨ ...`) を残す
  ため使わず、分母の消去は `eq_div_iff`・`div_mul_cancel₀` 等の明示的な
  書き換えで行うこと。
  定理 7 件。
-/
import CFT.Quantum.QG7bMultivarLog
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7c

/-- 共形計量 g = U²δ のスカラー曲率 R(x) = -6(Δ ln U + |∇ ln U|²)/U²。
    4 次元の共形変換公式 (ĝ = δ 平坦、Δ は座標方向の方向微分の和)。 -/
noncomputable def qg7cScalarCurv (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -6 * (CFT.QG7b.qg7bLap (fun y => Real.log (u y)) x
      + CFT.QG7b.qg7bGradSq (fun y => Real.log (u y)) x) / (u x) ^ 2

/-- バルクの Einstein–Hilbert 密度 R√g = R·U⁴ (√g = U⁴)。 -/
noncomputable def qg7cBulkDensity (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  qg7cScalarCurv u x * (u x) ^ 4

/-- 共形スカラー曲率の公式: R = -6ΔU/U³。 -/
theorem qg7c_scalar_curv_eq {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0) :
    qg7cScalarCurv u x = -6 * CFT.QG7b.qg7bLap u x / (u x) ^ 3 := by
  unfold qg7cScalarCurv
  rw [CFT.QG7b.qg7b_log_lap hu hdiff h2]
  rw [eq_div_iff (pow_ne_zero 3 hu), show (u x) ^ 3 = (u x) ^ 2 * u x by ring,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hu), mul_assoc,
    div_mul_cancel₀ _ hu]

/-- 調和な U ではスカラー曲率は 0。 -/
theorem qg7c_scalar_curv_zero_of_harmonic {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (hLap : CFT.QG7b.qg7bLap u x = 0) :
    qg7cScalarCurv u x = 0 := by
  rw [qg7c_scalar_curv_eq hu hdiff h2, hLap]
  simp

/-- バルク密度の公式: R√g = -6UΔU。 -/
theorem qg7c_bulk_density_eq {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0) :
    qg7cBulkDensity u x = -6 * u x * CFT.QG7b.qg7bLap u x := by
  unfold qg7cBulkDensity
  rw [qg7c_scalar_curv_eq hu hdiff h2]
  rw [div_mul_eq_mul_div, mul_div_assoc, show (u x) ^ 4 = (u x) ^ 3 * u x by ring,
    mul_div_cancel_left₀ _ (pow_ne_zero 3 hu)]
  ring

/-- 調和な U ではバルク密度は 0。 -/
theorem qg7c_bulk_density_zero_of_harmonic {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (hLap : CFT.QG7b.qg7bLap u x = 0) :
    qg7cBulkDensity u x = 0 := by
  rw [qg7c_bulk_density_eq hu hdiff h2, hLap]
  simp

/-- 定曲率の模型: ΔU = kU³ なら R = -6k。 -/
theorem qg7c_scalar_curv_const {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    {k : ℝ} (hk : CFT.QG7b.qg7bLap u x = k * (u x) ^ 3) :
    qg7cScalarCurv u x = -6 * k := by
  rw [qg7c_scalar_curv_eq hu hdiff h2, hk,
    show (-6 : ℝ) * (k * (u x) ^ 3) = (-6 * k) * (u x) ^ 3 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 3 hu)]

/-- 球面の値: ΔU/U³ = -2 なら R = 12 (単位 S⁴ のスカラー曲率)。
    U = 2/(1+r²) が ΔU = -2U³ を満たすことは sympy で照合済み。 -/
theorem qg7c_scalar_curv_sphere {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (hk : CFT.QG7b.qg7bLap u x = -2 * (u x) ^ 3) :
    qg7cScalarCurv u x = 12 := by
  have h := qg7c_scalar_curv_const hu hdiff h2 (k := -2) hk
  rw [h]; norm_num

/-- 橋の結論: 調和な U に対して、点 x でのスカラー曲率とバルク密度は
    ともに 0。すなわち U_β の族の幾何は源を除いてスカラー平坦で、
    鞍点間の作用の差はバルクではなく境界項・源の寄与のみに帰着する。 -/
theorem qg7c_bridge_bulk_vanishes {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (hLap : CFT.QG7b.qg7bLap u x = 0) :
    qg7cScalarCurv u x = 0 ∧ qg7cBulkDensity u x = 0 :=
  ⟨qg7c_scalar_curv_zero_of_harmonic hu hdiff h2 hLap,
    qg7c_bulk_density_zero_of_harmonic hu hdiff h2 hLap⟩

end CFT.QG7c
