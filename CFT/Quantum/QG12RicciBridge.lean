/-
  QG12 負モードの有無・第3段 (b-1) (2026-11-22 夜間):
  橋の計量 g = U²δ の Ricci テンソルの書き下し

  命題帳 QG12-3b: U_β の橋の TT スペクトル (Lichnerowicz 作用素の負固有値
  の有無・個数)。橋はスカラー平坦 (R = 0) で Ricci 平坦ではなく、Weyl/Ricci
  が TT 作用素に入るため、Schwarzschild の前例のままの転用はできない。
  この段では Lichnerowicz 作用素の曲率項に入る Ricci テンソルを、共形因子
  U から書き下す。次の段 (3b-2) で Riemann = g ⊙ P (P = Ric/2) の分解と
  TT テンソルへの Lichnerowicz 作用素の表示に進む。

  共形変換の公式 (ĝ = e^{2φ}δ, φ = log U, δ は平坦):
    Riĉ_{ij} = -2 ∂_i∂_j φ + 2 ∂_iφ ∂_jφ - (Δφ + 2|∇φ|²) δ_{ij}
  ここでは抽象化して、φ のヘッセ行列 H と勾配ベクトル g について
    qg12RicciConf H g := -2 • H + 2 • (g gᵀ) - (tr H + 2‖g‖²) • 1
  と定義する。trace は
    tr Riĉ = -6 (tr H + ‖g‖²) = -6 ΔU/U
  (log 恒等式 qg7b_log_lap: Δφ + |∇φ|² = ΔU/U による) で、スカラー曲率は
    R = U⁻² tr Riĉ = -6 ΔU/U³
  となり、QG7c-1 の R = -6ΔU/U³ と一致する。調和な U (ΔU = 0) では
  Riĉ はトレースレスで R = 0 になるが、Riĉ 自身は 0 ではない
  (橋はスカラー平坦だが Ricci 平坦ではない)。

  検証 (sympy, /tmp/qg12_3b1_check.py, 有理点で厳密):
  * 非動径 U = 1 + x₀² + 2x₁² + 3x₂² + 4x₃² + x₀x₁ で、Christoffel 記号
    からの Ricci の直接計算と上の公式が 16 成分すべて一致。
    trace = -6ΔU/U、R = -6ΔU/U³ も一致。
  * Tolman プロファイル U_T = (ℓ/2)(1 + 1/r²), ℓ = 2, 点 (1,0,0,0):
    grad U_T = (-2,0,0,0)、Hess U_T = diag(6,-2,-2,-2)、ΔU_T = 0、
    Ricci = diag(-3,1,1,1) (動径 -3、横断 +1 が 3 個)、trace 0、R = 0。
  * 球面 U = 2/(1+r²)、点 0: Ricci = 12δ、R = 12 (QG7c-1 の記録と一致)。

  定理 18 件、定義 4 件。
-/
import CFT.Quantum.QG7bMultivarLog
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Finset

namespace CFT.QG12

/-- 勾配ベクトル g の外積 g gᵀ (行列)。 -/
noncomputable def qg12Outer (g : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => g i * g j

/-- 共形平坦計量 ĝ = e^{2φ}δ の Ricci テンソル (φ のヘッセ行列 H と勾配 g による表示)。
    Riĉ = -2H + 2 g gᵀ - (tr H + 2‖g‖²) I。 -/
noncomputable def qg12RicciConf (H : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (-2 : ℝ) • H + (2 : ℝ) • qg12Outer g
    - (Matrix.trace H + 2 * ∑ i, g i ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- φ = log U の場合の Ricci テンソル。Hφ = (Hess U)/U - (∇U)(∇U)ᵀ/U²、
    ∇φ = ∇U/U を qg12RicciConf に代入した形。 -/
noncomputable def qg12RicciU (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ) (U : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  qg12RicciConf (U⁻¹ • Hu - U⁻¹ ^ 2 • qg12Outer gu) (fun i => U⁻¹ * gu i)

/-- スカラー曲率 R = U⁻² tr Riĉ (g^{ij} = U⁻² δ^{ij} による)。 -/
noncomputable def qg12ScalarCurv (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ) (U : ℝ) :
    ℝ :=
  U⁻¹ ^ 2 * Matrix.trace (qg12RicciU Hu gu U)

theorem qg12_outer_apply (g : Fin 4 → ℝ) (i j : Fin 4) :
    qg12Outer g i j = g i * g j := rfl

theorem qg12_outer_trace (g : Fin 4 → ℝ) :
    Matrix.trace (qg12Outer g) = ∑ i, g i ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, qg12Outer, Matrix.of_apply, pow_two]

theorem qg12_outer_transpose (g : Fin 4 → ℝ) :
    Matrix.transpose (qg12Outer g) = qg12Outer g := by
  ext i j
  simp [qg12Outer, Matrix.transpose_apply, mul_comm]

/-- Ricci テンソルのトレース: tr Riĉ = -6 (tr H + ‖g‖²)。 -/
theorem qg12_ricci_conf_trace (H : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → ℝ) :
    Matrix.trace (qg12RicciConf H g) = -6 * (Matrix.trace H + ∑ i, g i ^ 2) := by
  rw [qg12RicciConf, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, qg12_outer_trace, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  ring

/-- H が対称なら Ricci テンソルも対称。 -/
theorem qg12_ricci_conf_transpose (H : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → ℝ)
    (hH : Matrix.transpose H = H) :
    Matrix.transpose (qg12RicciConf H g) = qg12RicciConf H g := by
  simp only [qg12RicciConf, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, qg12_outer_transpose, hH]

/-- 対角ヘッセ行列の場合の対角成分。 -/
theorem qg12_ricci_conf_diag_apply (d : Fin 4 → ℝ) (g : Fin 4 → ℝ) (i : Fin 4) :
    qg12RicciConf (Matrix.diagonal d) g i i
      = -2 * d i + 2 * g i ^ 2 - (∑ j, d j + 2 * ∑ j, g j ^ 2) := by
  simp only [qg12RicciConf, qg12Outer, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.trace_diagonal, Matrix.of_apply,
    Matrix.diagonal_apply_eq, smul_eq_mul]
  ring

/-- 対角ヘッセ行列の場合の非対角成分。 -/
theorem qg12_ricci_conf_off_diag_apply (d : Fin 4 → ℝ) (g : Fin 4 → ℝ)
    {i j : Fin 4} (hij : i ≠ j) :
    qg12RicciConf (Matrix.diagonal d) g i j = 2 * g i * g j := by
  simp only [qg12RicciConf, qg12Outer, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_ne hij, Matrix.trace_diagonal,
    Matrix.of_apply, Matrix.diagonal_apply_ne d hij, smul_eq_mul]
  ring

/-- log のヘッセ行列のトレースと勾配の 2 乗の和: Δφ + |∇φ|² = ΔU/U
    (行列版。qg7b_log_lap の抽象化)。 -/
theorem qg12_log_hess_trace (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ)
    {U : ℝ} (hU : U ≠ 0) :
    Matrix.trace (U⁻¹ • Hu - U⁻¹ ^ 2 • qg12Outer gu) + ∑ i, (U⁻¹ * gu i) ^ 2
      = Matrix.trace Hu / U := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, qg12_outer_trace]
  have hsum : ∑ i, (U⁻¹ * gu i) ^ 2 = U⁻¹ ^ 2 * ∑ i, gu i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, div_eq_mul_inv]
  simp only [smul_eq_mul]
  ring

/-- U 表示の Ricci テンソルのトレース: tr Riĉ = -6 ΔU/U。 -/
theorem qg12_ricci_u_trace (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ)
    {U : ℝ} (hU : U ≠ 0) :
    Matrix.trace (qg12RicciU Hu gu U) = -6 * (Matrix.trace Hu / U) := by
  unfold qg12RicciU
  rw [qg12_ricci_conf_trace, qg12_log_hess_trace Hu gu hU]

/-- スカラー曲率: R = -6 ΔU/U³ (QG7c-1 の公式と一致)。 -/
theorem qg12_scalar_curv_eq (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ)
    {U : ℝ} (hU : U ≠ 0) :
    qg12ScalarCurv Hu gu U = -6 * Matrix.trace Hu / U ^ 3 := by
  unfold qg12ScalarCurv
  rw [qg12_ricci_u_trace Hu gu hU]
  simp only [div_eq_mul_inv]
  ring_nf

/-- 調和な U では Ricci テンソルはトレースレス。 -/
theorem qg12_ricci_u_trace_harmonic (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ)
    {U : ℝ} (hU : U ≠ 0) (hLap : Matrix.trace Hu = 0) :
    Matrix.trace (qg12RicciU Hu gu U) = 0 := by
  rw [qg12_ricci_u_trace Hu gu hU, hLap]
  norm_num

/-- 調和な U ではスカラー曲率は 0 (QG7c-1 の橋の結論の行列版)。 -/
theorem qg12_scalar_curv_harmonic (Hu : Matrix (Fin 4) (Fin 4) ℝ) (gu : Fin 4 → ℝ)
    {U : ℝ} (hU : U ≠ 0) (hLap : Matrix.trace Hu = 0) :
    qg12ScalarCurv Hu gu U = 0 := by
  rw [qg12_scalar_curv_eq Hu gu hU, hLap]
  norm_num

/-- 関数レベルへの橋: H のトレースが Δlog u、g の 2 乗和が |∇log u|² なら
    tr Riĉ = -6 Δu/u (qg7b_log_lap 経由)。 -/
theorem qg12_ricci_conf_trace_log {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    {H : Matrix (Fin 4) (Fin 4) ℝ} {g : Fin 4 → ℝ}
    (hH : Matrix.trace H = CFT.QG7b.qg7bLap (fun y => Real.log (u y)) x)
    (hg : ∑ i, g i ^ 2 = CFT.QG7b.qg7bGradSq (fun y => Real.log (u y)) x) :
    Matrix.trace (qg12RicciConf H g) = -6 * (CFT.QG7b.qg7bLap u x / u x) := by
  rw [qg12_ricci_conf_trace, hH, hg, CFT.QG7b.qg7b_log_lap hu hdiff h2]

/-- 関数レベルの調和版: Δu = 0 なら tr Riĉ = 0。QG7c-2a (qg7bLap U_T = 0、
    軸を外れた点) と QG7c-2b-3 (qg7bLap U_β = 0、ρ ≠ 0) がこの仮定を与える。 -/
theorem qg12_ricci_conf_trace_log_harmonic {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    {H : Matrix (Fin 4) (Fin 4) ℝ} {g : Fin 4 → ℝ}
    (hH : Matrix.trace H = CFT.QG7b.qg7bLap (fun y => Real.log (u y)) x)
    (hg : ∑ i, g i ^ 2 = CFT.QG7b.qg7bGradSq (fun y => Real.log (u y)) x)
    (hLap : CFT.QG7b.qg7bLap u x = 0) :
    Matrix.trace (qg12RicciConf H g) = 0 := by
  rw [qg12_ricci_conf_trace_log hu hdiff h2 hH hg, hLap]
  norm_num

/-- Tolman プロファイル (ℓ = 2, 点 (1,0,0,0)): φ = log U_T のヘッセ行列は
    diag(2,-1,-1,-1)。Hess U_T = diag(6,-2,-2,-2)、∇U_T = (-2,0,0,0)。 -/
theorem qg12_tolman_hess_phi :
    (2 : ℝ)⁻¹ • Matrix.diagonal ![6, -2, -2, -2]
      - (2 : ℝ)⁻¹ ^ 2 • qg12Outer ![-2, 0, 0, 0]
      = Matrix.diagonal ![2, -1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qg12Outer, Matrix.diagonal, Matrix.smul_apply, Matrix.sub_apply] <;> norm_num

/-- Tolman プロファイルの φ = log U_T の勾配は (-1,0,0,0)。 -/
theorem qg12_tolman_grad_phi :
    (fun i => (2 : ℝ)⁻¹ * (![-2, 0, 0, 0] : Fin 4 → ℝ) i) = ![-1, 0, 0, 0] := by
  funext i
  fin_cases i <;> norm_num

/-- Tolman プロファイル (ℓ = 2, 点 (1,0,0,0)) の Ricci テンソルは
    diag(-3,1,1,1): 動径 -3、横断 +1 が 3 個。トレースは 0 だが Ricci 自身は
    0 ではない (橋はスカラー平坦だが Ricci 平坦ではない)。 -/
theorem qg12_tolman_ricci :
    qg12RicciU (Matrix.diagonal ![6, -2, -2, -2]) ![-2, 0, 0, 0] 2
      = Matrix.diagonal ![-3, 1, 1, 1] := by
  unfold qg12RicciU
  rw [qg12_tolman_hess_phi, qg12_tolman_grad_phi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qg12RicciConf, qg12Outer, Matrix.trace_diagonal, Fin.sum_univ_four] <;>
    norm_num

/-- Tolman プロファイルの Ricci テンソルのトレースは 0。 -/
theorem qg12_tolman_ricci_trace :
    Matrix.trace (qg12RicciU (Matrix.diagonal ![6, -2, -2, -2]) ![-2, 0, 0, 0] 2)
      = 0 := by
  rw [qg12_tolman_ricci]
  simp [Matrix.trace_diagonal, Fin.sum_univ_four]
  norm_num

end CFT.QG12
