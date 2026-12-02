/-
QG11 第1段：線形波動エネルギー恒等式（有限モードの層）

命題帳 QG11（球対称を外した4次元の一般の場合、「最後の山」）への
route (a)（GAP_13-9_route_a.md）の段階1。第0段（調和ゲージ還元の代数、
報告 deep_2026-12-02/qg11_stage0.md）で、線形化還元系は成分ごとの
波動方程式に帰着した：調和ゲージの線形化重力は □h_ab = 0（S0-4）、
Lorenz ゲージ固定つきの YM は主部 □̃A_b（S0-6）。ここで
□ = η^{cd}∂_c∂_d = -∂_t² + Δ（符号数 (-,+,+,+)）。

段階1 の内容は、このスカラー波動方程式のエネルギー恒等式である。
連続版の恒等式（応力エネルギーテンソルの発散恒等式
  ∂_t e + div S = -u_t·□u,  e = (|u_t|² + |∇u|²)/2,  S_i = -u_t ∂_i u、
𝕋³ 上の有限モード和のエネルギー E(t) = 4π³ Σ_k (モードエネルギー)、
モード ansatz □u = 0 ⟺ ä + |k|²a = 0）は sympy の厳密記号計算で
照合済み（S1-0、検証スクリプト qg11_stage1_sympy.py）。

本モジュールはその**有限モードの層**を Lean で証明する：
- 単一モード a(t) = A cos(ωt) + B sin(ωt) は ODE ä = -ω²a を満たし
  （HasDerivAt の形で2回）、そのエネルギー (ȧ² + ω²a²)/2 は
  明示定数 ω²(A² + B²)/2 に等しい（sin² + cos² = 1 の純代数）。
  乗数法の恒等式 E' = ȧ·ä + ω²a·ȧ = 0 も分離して記録する。
- 有限モード和の全エネルギーは t に依らない。
- 組立て：𝕋³ の波数ベクトルの族、および線形化 EYM 還元系の成分族
  （h_ab の独立成分 Fin 10 と A_b^α の成分 Fin 12 の二族）について、
  全モードエネルギーの保存を定理の形で述べる。

正直な範囲：ここで扱うのは有限モード和まで。連続体のエネルギー
恒等式そのもの（積分・弱解・H^s）は段階2以降の基盤の上で扱うもので、
本モジュールは主張しない。数値確認は一切使っていない（S1-0 は
記号計算、Lean 側はすべて厳密証明）。
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

namespace CFT.QG11

/-- 単一 Fourier モードの振幅 a(t) = A cos(ωt) + B sin(ωt)。
    S1-0 Part 2 の照合により、u = a(t)cos(k·x) が □u = 0 を満たすのは
    a が ä + ω²a = 0（ω² = |k|²）を満たすときに限る。 -/
noncomputable def qg11Mode (ω A B : ℝ) (t : ℝ) : ℝ :=
  A * Real.cos (ω * t) + B * Real.sin (ω * t)

/-- モードの速度 ȧ(t)（明示式）。 -/
noncomputable def qg11ModeVel (ω A B : ℝ) (t : ℝ) : ℝ :=
  -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)

/-- モードエネルギー (ȧ² + ω²a²)/2。 -/
noncomputable def qg11ModeEnergy (ω A B : ℝ) (t : ℝ) : ℝ :=
  ((qg11ModeVel ω A B t) ^ 2 + ω ^ 2 * (qg11Mode ω A B t) ^ 2) / 2

/-- モードの1階微分：d/dt [a(t)] = ȧ(t)。 -/
theorem qg11_mode_hasDerivAt (ω A B t : ℝ) :
    HasDerivAt (qg11Mode ω A B) (qg11ModeVel ω A B t) t := by
  have hid : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hid
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hid
  have hder : qg11ModeVel ω A B t
      = A * (-Real.sin (ω * t) * ω) + B * (Real.cos (ω * t) * ω) := by
    simp only [qg11ModeVel]
    ring
  rw [hder]
  exact (hcos.const_mul A).add (hsin.const_mul B)

/-- モードの加速度：d/dt [ȧ(t)] = -ω²a(t)。
    これがモード ODE ä + ω²a = 0、すなわち成分波動方程式 □φ = 0 の
    Fourier モードへの制限である（S1-0 Part 2）。 -/
theorem qg11_modeVel_hasDerivAt (ω A B t : ℝ) :
    HasDerivAt (qg11ModeVel ω A B) (-ω ^ 2 * qg11Mode ω A B t) t := by
  have hid : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hid
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hid
  have hder : -ω ^ 2 * qg11Mode ω A B t
      = (-A * ω) * (Real.cos (ω * t) * ω) + (B * ω) * (-Real.sin (ω * t) * ω) := by
    simp only [qg11Mode]
    ring
  rw [hder]
  exact (hsin.const_mul (-A * ω)).add (hcos.const_mul (B * ω))

/-- 乗数法の恒等式：E'(t) の中身 ȧ·ä + ω²a·ȧ は、ä = -ω²a を代入する
    前の形でも（a, ȧ の多項式として）0 になる。これと上の2つの
    HasDerivAt が、モードエネルギーの微分が消える機構である。 -/
theorem qg11_energy_multiplier_identity (ω A B t : ℝ) :
    qg11ModeVel ω A B t * (-ω ^ 2 * qg11Mode ω A B t)
      + ω ^ 2 * (qg11Mode ω A B t * qg11ModeVel ω A B t) = 0 := by
  ring

/-- モードエネルギーの閉形：E(t) = ω²(A² + B²)/2（全ての t）。
    sin² + cos² = 1 による純代数。 -/
theorem qg11_modeEnergy_eq (ω A B t : ℝ) :
    qg11ModeEnergy ω A B t = ω ^ 2 * (A ^ 2 + B ^ 2) / 2 := by
  have h := Real.sin_sq_add_cos_sq (ω * t)
  unfold qg11ModeEnergy qg11Mode qg11ModeVel
  linear_combination (ω ^ 2 * (A ^ 2 + B ^ 2) / 2) * h

/-- モードエネルギーの保存（S1-1）。 -/
theorem qg11_modeEnergy_const (ω A B s t : ℝ) :
    qg11ModeEnergy ω A B s = qg11ModeEnergy ω A B t := by
  simp only [qg11_modeEnergy_eq]

/-- モードエネルギーは HasDerivAt の意味でも定数（微分 0）。 -/
theorem qg11_modeEnergy_hasDerivAt_zero (ω A B t : ℝ) :
    HasDerivAt (qg11ModeEnergy ω A B) 0 t := by
  have hfun : qg11ModeEnergy ω A B = fun _ => ω ^ 2 * (A ^ 2 + B ^ 2) / 2 := by
    funext s
    exact qg11_modeEnergy_eq ω A B s
  rw [hfun]
  exact hasDerivAt_const t _

/-- モードエネルギーの導関数は 0。 -/
theorem qg11_modeEnergy_deriv_eq_zero (ω A B t : ℝ) :
    deriv (qg11ModeEnergy ω A B) t = 0 :=
  (qg11_modeEnergy_hasDerivAt_zero ω A B t).deriv

/-- 有限モード和の全エネルギー。 -/
noncomputable def qg11TotalEnergy {ι : Type*} (s : Finset ι) (ω : ι → ℝ) (A B : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ s, qg11ModeEnergy (ω k) (A k) (B k) t

/-- 全エネルギーの閉形：モードごとの定数の和。 -/
theorem qg11_totalEnergy_eq {ι : Type*} (s : Finset ι) (ω : ι → ℝ) (A B : ι → ℝ) (t : ℝ) :
    qg11TotalEnergy s ω A B t = ∑ k ∈ s, (ω k) ^ 2 * ((A k) ^ 2 + (B k) ^ 2) / 2 := by
  unfold qg11TotalEnergy
  exact Finset.sum_congr rfl fun k _ => qg11_modeEnergy_eq (ω k) (A k) (B k) t

/-- 有限モード和のエネルギー保存（S1-2）。 -/
theorem qg11_totalEnergy_const {ι : Type*} (s : Finset ι) (ω : ι → ℝ) (A B : ι → ℝ)
    (t t' : ℝ) :
    qg11TotalEnergy s ω A B t = qg11TotalEnergy s ω A B t' := by
  simp only [qg11_totalEnergy_eq]

/-- 𝕋³ の波数ベクトル k ∈ ℤ³ の周波数 ω = |k|。 -/
noncomputable def qg11TorusFreq (k : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (∑ i, (k i : ℝ) ^ 2)

/-- 𝕋³ の有限波数族に対するエネルギー保存（S1-3 の具体形）。 -/
theorem qg11_torus_energy_const (K : Finset (Fin 3 → ℤ)) (A B : (Fin 3 → ℤ) → ℝ)
    (t t' : ℝ) :
    qg11TotalEnergy K qg11TorusFreq A B t = qg11TotalEnergy K qg11TorusFreq A B t' :=
  qg11_totalEnergy_const K qg11TorusFreq A B t t'

/-- 線形化還元系の組立て（S1-3）：二つの有限成分族（重力側とゲージ側）
    の全モードエネルギーの和は保存する。第0段の結論として、各成分は
    同じ □ に従うため、族ごとの保存（S1-2）を足すだけでよい。 -/
theorem qg11_linearized_energy_const {ι κ : Type*} (sι : Finset ι) (ωh : ι → ℝ)
    (Ah Bh : ι → ℝ) (sκ : Finset κ) (ωA : κ → ℝ) (AA BA : κ → ℝ) (t t' : ℝ) :
    qg11TotalEnergy sι ωh Ah Bh t + qg11TotalEnergy sκ ωA AA BA t
      = qg11TotalEnergy sι ωh Ah Bh t' + qg11TotalEnergy sκ ωA AA BA t' := by
  rw [qg11_totalEnergy_const sι ωh Ah Bh t t', qg11_totalEnergy_const sκ ωA AA BA t t']

/-- 線形化 EYM の成分数の具体形：h_ab の独立成分は対称 4×4 の 10 個、
    A_b^α は 4 × dim SU(2) = 12 個（第0段・S1-0 Part 4 の数え上げ）。
    その全モードエネルギーの保存。 -/
theorem qg11_eym_linearized_energy_const
    (ωh : Fin 10 → ℝ) (Ah Bh : Fin 10 → ℝ) (ωA : Fin 12 → ℝ) (AA BA : Fin 12 → ℝ)
    (t t' : ℝ) :
    qg11TotalEnergy Finset.univ ωh Ah Bh t + qg11TotalEnergy Finset.univ ωA AA BA t
      = qg11TotalEnergy Finset.univ ωh Ah Bh t' + qg11TotalEnergy Finset.univ ωA AA BA t' :=
  qg11_linearized_energy_const Finset.univ ωh Ah Bh Finset.univ ωA AA BA t t'

end CFT.QG11
