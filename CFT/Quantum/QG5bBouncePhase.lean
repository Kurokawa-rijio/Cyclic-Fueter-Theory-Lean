/-
  QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第1段 (2026-11-22 夜間):
  半周期の発展の法則と、その合成による繰り込み条件（整数性）

  命題帳 QG5b: 半周期の発展 = Ω ↦ −Ω × e^{−iπc₀} は済（紙の上）。
  ここではその法則を QG5 のシュレディンガー方程式と QG8 の波束から Lean で
  形式化し、合成（一周期）の法則から繰り込み条件を導く。

  c₀ := ℓ²E/ħ（YM エネルギー E の状態の半周期の位相数）。
  半周期 η ↦ η+π で Ω ↦ −Ω、波束には位相 e^{−iπc₀} がつく（c は π 周期で
  不変）。一周期（η ↦ η+2π）では Ω は戻り、位相は e^{−2iπc₀} になる。
  物理的な繰り込み条件「一周期の発展は物理的状態の上で恒等写像」
  ⟺ c₀ ∈ ℤ（このとき半周期の位相は ±1、すなわち Ω について偶か奇かの
  二つの場合に分かれる）。スピノル的な場合「一周期で −1」
  ⟺ 2c₀ が奇整数（c₀ ∈ ℤ + 1/2、半周期の位相は ±i）。
  どちらの場合が物理的か（YM の零点エネルギーの寄与を含む選択）は
  第2段に回す（L2・F4 と絡むため）。
  sympy による照合: cos(η+π) = −cos η、tan(η+π) = tan η、
  位相の分離 exp(−ic₀(η+π)) = exp(−iπc₀)·exp(−ic₀η)、
  c₀ ∈ ℤ で exp(−2πic₀) = 1、c₀ ∈ ℤ+1/2 で −1。
-/
import CFT.Quantum.QG8WavePacket
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Real Complex

namespace CFT.QG5b

/-- 半周期の位相数 c₀ := ℓ²E/ħ -/
noncomputable def qg5bC0 (l E h : ℝ) : ℝ := l ^ 2 * E / h

/-- 共形因子 Ω(η) = ℓ cos η -/
noncomputable def qg5bOmega (l : ℝ) (η : ℝ) : ℝ := l * Real.cos η

/-- 半周期で Ω ↦ −Ω（計量 Ω²ĝ は不変） -/
theorem qg5b_Omega_half_period (l η : ℝ) :
    qg5bOmega l (η + Real.pi) = -qg5bOmega l η := by
  simp only [qg5bOmega, Real.cos_add_pi]
  ring

/-- 一周期で Ω は戻る -/
theorem qg5b_Omega_full_period (l η : ℝ) :
    qg5bOmega l (η + 2 * Real.pi) = qg5bOmega l η := by
  simp only [qg5bOmega, Real.cos_add_two_pi]

/-- 接続 c = 1 − i tan η は半周期で不変 -/
theorem qg5b_c_half_period (η : ℝ) :
    CFT.QG8.qg8c (η + Real.pi) = CFT.QG8.qg8c η := by
  simp only [CFT.QG8.qg8c, Real.tan_add_pi]

/-- 波束の半周期の発展: 位相 e^{−iπc₀} がつく -/
theorem qg5b_psi_half_period (σ ε l h η E : ℝ) :
    CFT.QG8.qg8Psi σ ε l h (η + Real.pi) E
      = Complex.exp (-(Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ)) *
        CFT.QG8.qg8Psi σ ε l h η E := by
  have hexp : (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * ((η + Real.pi : ℝ) : ℂ)
      = (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ)
        + (-(Real.pi : ℂ) * Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) := by
    push_cast
    ring
  simp only [CFT.QG8.qg8Psi, qg5bC0]
  rw [hexp, Complex.exp_add]
  ring

/-- 波束の一周期の発展: 位相 e^{−2iπc₀} がつく -/
theorem qg5b_psi_full_period (σ ε l h η E : ℝ) :
    CFT.QG8.qg8Psi σ ε l h (η + 2 * Real.pi) E
      = Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ)) *
        CFT.QG8.qg8Psi σ ε l h η E := by
  have hexp : (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * ((η + 2 * Real.pi : ℝ) : ℂ)
      = (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ)
        + (-(2 * Real.pi : ℂ) * Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) := by
    push_cast
    ring
  simp only [CFT.QG8.qg8Psi, qg5bC0]
  rw [hexp, Complex.exp_add]
  ring

/-- 波束は σ ≠ 0 なら 0 にならない（規格化因子・ガウス因子・位相因子がすべて非零） -/
theorem qg5b_psi_ne_zero (σ ε l h : ℝ) (hσ : σ ≠ 0) (η E : ℝ) :
    CFT.QG8.qg8Psi σ ε l h η E ≠ 0 := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by
    have h2 : (0:ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  simp only [CFT.QG8.qg8Psi]
  apply mul_ne_zero
  apply mul_ne_zero
  · exact_mod_cast (Real.rpow_pos_of_pos hpos _).ne'
  · exact_mod_cast (Real.exp_pos _).ne'
  · exact Complex.exp_ne_zero _

/-- 整数倍の位相の消滅: exp(mπix) = 1 ⟺ mx ∈ 2ℤ -/
theorem qg5b_exp_int_mul_pi_I_eq_one_iff (m : ℤ) (hm : m ≠ 0) (x : ℝ) :
    Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1
      ↔ ∃ n : ℤ, (m : ℤ) * x = 2 * n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hπI : ((Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    have h1 : ((m : ℂ) * (x : ℂ)) * ((Real.pi : ℂ) * Complex.I)
        = (2 * (n : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
      linear_combination hn
    have h2 : (m : ℂ) * (x : ℂ) = 2 * (n : ℂ) := mul_right_cancel₀ hπI h1
    refine ⟨n, ?_⟩
    exact_mod_cast h2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (m : ℂ) * (x : ℂ) = 2 * (n : ℂ) := by exact_mod_cast hn
    linear_combination ((Real.pi : ℂ) * Complex.I) * h2

/-- 整数倍の位相の反転: exp(mπix) = −1 ⟺ mx ∈ 2ℤ+1 -/
theorem qg5b_exp_int_mul_pi_I_eq_neg_one_iff (m : ℤ) (hm : m ≠ 0) (x : ℝ) :
    Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = -1
      ↔ ∃ n : ℤ, (m : ℤ) * x = 2 * n + 1 := by
  have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  rw [← hpi, Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hπI : ((Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    have h1 : ((m : ℂ) * (x : ℂ) - 1) * ((Real.pi : ℂ) * Complex.I)
        = (2 * (n : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
      linear_combination hn
    have h2 : (m : ℂ) * (x : ℂ) - 1 = 2 * (n : ℂ) := mul_right_cancel₀ hπI h1
    refine ⟨n, ?_⟩
    have h3 : (m : ℂ) * (x : ℂ) = 2 * (n : ℂ) + 1 := by linear_combination h2
    exact_mod_cast h3
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (m : ℂ) * (x : ℂ) = 2 * (n : ℂ) + 1 := by exact_mod_cast hn
    linear_combination ((Real.pi : ℂ) * Complex.I) * h2

/-- 一周期の位相が 1 ⟺ c₀ ∈ ℤ -/
theorem qg5b_full_period_id_iff (x : ℝ) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 ↔ ∃ n : ℤ, x = n := by
  have h := qg5b_exp_int_mul_pi_I_eq_one_iff (-2) (by norm_num) x
  rw [show ((-2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)
      = -(2 * Real.pi : ℂ) * Complex.I * (x : ℂ) by push_cast; ring] at h
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have e1 : ((-2 : ℤ) : ℝ) = -2 := by norm_num
    rw [e1] at hn
    have e2 : ((-n : ℤ) : ℝ) = -(n : ℝ) := by push_cast; ring
    rw [e2]
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    have e1 : ((-2 : ℤ) : ℝ) = -2 := by norm_num
    rw [e1]
    push_cast
    ring

/-- 半周期の位相が 1 ⟺ c₀ ∈ 2ℤ -/
theorem qg5b_half_period_phase_one_iff (x : ℝ) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 ↔ ∃ n : ℤ, x = 2 * n := by
  have h := qg5b_exp_int_mul_pi_I_eq_one_iff (-1) (by norm_num) x
  rw [show ((-1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)
      = -(Real.pi : ℂ) * Complex.I * (x : ℂ) by push_cast; ring] at h
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have e1 : ((-1 : ℤ) : ℝ) = -1 := by norm_num
    rw [e1] at hn
    have e2 : ((-n : ℤ) : ℝ) = -(n : ℝ) := by push_cast; ring
    rw [e2]
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    have e1 : ((-1 : ℤ) : ℝ) = -1 := by norm_num
    rw [e1]
    push_cast
    ring

/-- 半周期の位相が −1 ⟺ c₀ ∈ 2ℤ+1 -/
theorem qg5b_half_period_phase_neg_one_iff (x : ℝ) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (x : ℂ)) = -1 ↔ ∃ n : ℤ, x = 2 * n + 1 := by
  have h := qg5b_exp_int_mul_pi_I_eq_neg_one_iff (-1) (by norm_num) x
  rw [show ((-1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)
      = -(Real.pi : ℂ) * Complex.I * (x : ℂ) by push_cast; ring] at h
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n - 1, ?_⟩
    have e1 : ((-1 : ℤ) : ℝ) = -1 := by norm_num
    rw [e1] at hn
    have e2 : ((-n - 1 : ℤ) : ℝ) = -(n : ℝ) - 1 := by push_cast; ring
    rw [e2]
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨-n - 1, ?_⟩
    have e1 : ((-1 : ℤ) : ℝ) = -1 := by norm_num
    rw [e1, show ((-n - 1 : ℤ) : ℝ) = -(n : ℝ) - 1 by push_cast; ring]
    ring

/-- 一周期の位相が −1 ⟺ 2c₀ が奇整数（スピノル的な場合、c₀ ∈ ℤ + 1/2） -/
theorem qg5b_full_period_neg_one_iff (x : ℝ) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (x : ℂ)) = -1
      ↔ ∃ n : ℤ, 2 * x = 2 * n + 1 := by
  have h := qg5b_exp_int_mul_pi_I_eq_neg_one_iff (-2) (by norm_num) x
  rw [show ((-2 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)
      = -(2 * Real.pi : ℂ) * Complex.I * (x : ℂ) by push_cast; ring] at h
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n - 1, ?_⟩
    have e1 : ((-2 : ℤ) : ℝ) = -2 := by norm_num
    rw [e1] at hn
    have e2 : ((-n - 1 : ℤ) : ℝ) = -(n : ℝ) - 1 := by push_cast; ring
    rw [e2]
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨-n - 1, ?_⟩
    have e1 : ((-2 : ℤ) : ℝ) = -2 := by norm_num
    rw [e1, show ((-n - 1 : ℤ) : ℝ) = -(n : ℝ) - 1 by push_cast; ring]
    linarith

/-- c₀ ∈ ℤ なら半周期の位相は ±1（Ω について偶か奇か、QG5c への入口） -/
theorem qg5b_half_period_phase_pm_one (x : ℝ) (hx : ∃ n : ℤ, x = n) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1
      ∨ Complex.exp (-(Real.pi : ℂ) * Complex.I * (x : ℂ)) = -1 := by
  obtain ⟨n, rfl⟩ := hx
  rcases Int.even_or_odd n with hev | hodd
  · left
    rw [qg5b_half_period_phase_one_iff]
    obtain ⟨k, hk⟩ := hev
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring
  · right
    rw [qg5b_half_period_phase_neg_one_iff]
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    exact_mod_cast hk

/-- 繰り込み条件（物理的な形）: 波束が一周期で自分自身に戻る ⟺ c₀ ∈ ℤ -/
theorem qg5b_full_period_identity_iff (σ ε l h η E : ℝ) (hσ : σ ≠ 0) :
    CFT.QG8.qg8Psi σ ε l h (η + 2 * Real.pi) E = CFT.QG8.qg8Psi σ ε l h η E
      ↔ ∃ n : ℤ, qg5bC0 l E h = n := by
  rw [qg5b_psi_full_period]
  constructor
  · intro heq
    have hΨ := qg5b_psi_ne_zero σ ε l h hσ η E
    have h1 : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ)) = 1 := by
      have h2 : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ)) *
            CFT.QG8.qg8Psi σ ε l h η E
          = 1 * CFT.QG8.qg8Psi σ ε l h η E := by
        rw [one_mul]
        exact heq
      exact mul_right_cancel₀ hΨ h2
    exact (qg5b_full_period_id_iff (qg5bC0 l E h)).mp h1
  · intro hh
    rw [(qg5b_full_period_id_iff (qg5bC0 l E h)).mpr hh, one_mul]

end CFT.QG5b
