/-
  QG5c Ω の偶奇・第1段 (2026-11-22 夜間):
  半周期の発展を Ω 上の状態の作用素として定式化し、偶奇の二分岐が
  c₀ ∈ ℤ のときにだけ存在すること、スピノル的な場合 c₀ ∈ ℤ+1/2 では
  U² = −id となって非零の偶・奇状態が存在しないことを示す。

  命題帳 QG5c: 物理的な状態が Ω について偶か奇か（重力と YM の零点の
  相対値 mod 2）。QG5b-1 の半周期の法則（Ω ↦ −Ω × e^{−iπc₀}）を、
  状態 Ψ : ℝ → ℂ（変数は Ω）上の作用素 U Ψ(Ω) = e^{−iπc₀} Ψ(−Ω)
  として書く。物理的なパリティ（U の固有値）は、Ω のパリティと
  c₀ mod 2 の相対値で決まる。c₀ を 1 だけずらすと物理的なパリティは
  反転する。QG5b-2a/2b/2c で検討した三つの量子化（古典 β = n+1/2、
  E₀ による修正、F4 による修正）はいずれも c₀ = n+1/2（スピノル的）
  を与えるため、その場合には偶・奇の二分岐は存在しない。
  整数の場合 c₀ ∈ ℤ を選ぶかどうかが QG5c の残りの選択であり、
  c₀ mod 2 への重力の零点の寄与の定量化は第2段に回す。
  sympy による照合: exp(−πi(n+1/2)) = ±i、c₀ ↦ c₀+1 で位相は −1 倍、
  偶状態の固有値 exp(−πic₀) は c₀ = 2n で 1、c₀ = 2n+1 で −1。
-/
import CFT.Quantum.QG5bBouncePhase
import CFT.Quantum.QG5bCouplingChoice

open Real Complex

namespace CFT.QG5c

/-- Ω のパリティ反転 -/
noncomputable def qg5cFlip (Ψ : ℝ → ℂ) : ℝ → ℂ := fun Ω => Ψ (-Ω)

/-- Ω について偶 -/
def qg5cEven (Ψ : ℝ → ℂ) : Prop := ∀ Ω, Ψ (-Ω) = Ψ Ω

/-- Ω について奇 -/
def qg5cOdd (Ψ : ℝ → ℂ) : Prop := ∀ Ω, Ψ (-Ω) = -Ψ Ω

/-- 半周期の発展 U: Ψ ↦ e^{−iπc₀}·(Ψ∘neg) -/
noncomputable def qg5cHalfEvol (c0 : ℝ) (Ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun Ω => Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) * Ψ (-Ω)

/-- 偶状態への半周期の発展は位相倍 -/
theorem qg5c_halfEvol_even (c0 : ℝ) (Ψ : ℝ → ℂ) (h : qg5cEven Ψ) (Ω : ℝ) :
    qg5cHalfEvol c0 Ψ Ω
      = Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) * Ψ Ω := by
  simp only [qg5cHalfEvol, h Ω]

/-- 奇状態への半周期の発展は位相倍に −1 がつく -/
theorem qg5c_halfEvol_odd (c0 : ℝ) (Ψ : ℝ → ℂ) (h : qg5cOdd Ψ) (Ω : ℝ) :
    qg5cHalfEvol c0 Ψ Ω
      = -Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) * Ψ Ω := by
  simp only [qg5cHalfEvol, h Ω]
  ring

/-- 二回の半周期の発展は一周期の位相 e^{−2iπc₀} 倍 -/
theorem qg5c_halfEvol_sq (c0 : ℝ) (Ψ : ℝ → ℂ) (Ω : ℝ) :
    qg5cHalfEvol c0 (qg5cHalfEvol c0 Ψ) Ω
      = Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (c0 : ℂ)) * Ψ Ω := by
  have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
        * Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
      = Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (c0 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [qg5cHalfEvol, neg_neg]
  rw [← mul_assoc, hexp]

/-- c₀ ∈ ℤ なら U は対合（U² = id） -/
theorem qg5c_halfEvol_sq_int (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = n) :
    qg5cHalfEvol c0 (qg5cHalfEvol c0 Ψ) = Ψ := by
  funext Ω
  rw [qg5c_halfEvol_sq, (CFT.QG5b.qg5b_full_period_id_iff c0).mpr h, one_mul]

/-- c₀ ∈ ℤ+1/2（スピノル的な場合）なら U² = −id -/
theorem qg5c_halfEvol_sq_half_int (c0 : ℝ) (Ψ : ℝ → ℂ)
    (h : ∃ n : ℤ, c0 = n + 1 / 2) :
    qg5cHalfEvol c0 (qg5cHalfEvol c0 Ψ) = -Ψ := by
  obtain ⟨n, hn⟩ := h
  have hneg : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = -1 :=
    (CFT.QG5b.qg5b_full_period_neg_one_iff c0).mpr ⟨n, by rw [hn]; ring⟩
  funext Ω
  rw [qg5c_halfEvol_sq, hneg]
  simp [Pi.neg_apply]

/-- スピノル的な場合の半周期の位相は ±i -/
theorem qg5c_half_period_phase_spinorial (c0 : ℝ) (h : ∃ n : ℤ, c0 = n + 1 / 2) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = Complex.I
      ∨ Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = -Complex.I := by
  obtain ⟨n, hn⟩ := h
  have hneg : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = -1 :=
    (CFT.QG5b.qg5b_full_period_neg_one_iff c0).mpr ⟨n, by rw [hn]; ring⟩
  have hsq : (Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))) ^ 2 = -1 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
        = -(2 * Real.pi : ℂ) * Complex.I * (c0 : ℂ) by push_cast; ring]
    exact hneg
  have hI : (Complex.I : ℂ) ^ 2 = -1 := by
    rw [sq]; exact Complex.I_mul_I
  rw [← hI] at hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Ψ = −Ψ なら Ψ = 0 -/
theorem qg5c_eq_zero_of_eq_neg_self (Ψ : ℝ → ℂ) (h : Ψ = -Ψ) : Ψ = 0 := by
  funext Ω
  have hΩ : Ψ Ω = -Ψ Ω := by
    have hΩ' := congrFun h Ω
    simpa [Pi.neg_apply] using hΩ'
  have h2 : (2 : ℂ) * Ψ Ω = 0 := by linear_combination hΩ
  rcases mul_eq_zero.mp h2 with h2 | h2
  · norm_num at h2
  · exact h2

/-- U は符号反転と可換 -/
theorem qg5c_halfEvol_neg (c0 : ℝ) (Ψ : ℝ → ℂ) :
    qg5cHalfEvol c0 (-Ψ) = -qg5cHalfEvol c0 Ψ := by
  funext Ω
  simp only [qg5cHalfEvol, Pi.neg_apply, mul_neg]

/-- スピノル的な場合：U で不変な非零状態は存在しない -/
theorem qg5c_no_fixed_nonzero_spinorial (c0 : ℝ) (Ψ : ℝ → ℂ)
    (h : ∃ n : ℤ, c0 = n + 1 / 2) (hfix : qg5cHalfEvol c0 Ψ = Ψ) : Ψ = 0 := by
  have hsq := qg5c_halfEvol_sq_half_int c0 Ψ h
  rw [hfix] at hsq
  rw [hfix] at hsq
  exact qg5c_eq_zero_of_eq_neg_self Ψ hsq

/-- スピノル的な場合：U で −1 倍になる非零状態も存在しない -/
theorem qg5c_no_neg_fixed_nonzero_spinorial (c0 : ℝ) (Ψ : ℝ → ℂ)
    (h : ∃ n : ℤ, c0 = n + 1 / 2) (hfix : qg5cHalfEvol c0 Ψ = -Ψ) : Ψ = 0 := by
  have hsq := qg5c_halfEvol_sq_half_int c0 Ψ h
  rw [hfix] at hsq
  rw [qg5c_halfEvol_neg, hfix] at hsq
  rw [neg_neg] at hsq
  exact qg5c_eq_zero_of_eq_neg_self Ψ hsq

/-- スピノル的な場合：偶・奇の二分岐は存在しない -/
theorem qg5c_no_parity_dichotomy_spinorial (c0 : ℝ) (Ψ : ℝ → ℂ)
    (h : ∃ n : ℤ, c0 = n + 1 / 2) :
    (qg5cHalfEvol c0 Ψ = Ψ → Ψ = 0) ∧ (qg5cHalfEvol c0 Ψ = -Ψ → Ψ = 0) :=
  ⟨fun hf => qg5c_no_fixed_nonzero_spinorial c0 Ψ h hf,
   fun hf => qg5c_no_neg_fixed_nonzero_spinorial c0 Ψ h hf⟩

/-- c₀ ∈ ℤ なら半周期の位相の二乗は 1 -/
theorem qg5c_exp_sq_eq_one_of_int (c0 : ℝ) (h : ∃ n : ℤ, c0 = n) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
      * Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = 1 := by
  have h1 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
        * Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
      = Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (c0 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1]
  exact (CFT.QG5b.qg5b_full_period_id_iff c0).mpr h

/-- パリティ表：c₀ 偶・Ω 偶 ⟹ U-偶 -/
theorem qg5c_table_even_even (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = 2 * n)
    (hΨ : qg5cEven Ψ) : qg5cHalfEvol c0 Ψ = Ψ := by
  funext Ω
  rw [qg5c_halfEvol_even c0 Ψ hΨ Ω]
  have hph : Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = 1 :=
    (CFT.QG5b.qg5b_half_period_phase_one_iff c0).mpr h
  rw [hph, one_mul]

/-- パリティ表：c₀ 奇・Ω 偶 ⟹ U-奇 -/
theorem qg5c_table_even_odd (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = 2 * n + 1)
    (hΨ : qg5cEven Ψ) : qg5cHalfEvol c0 Ψ = -Ψ := by
  funext Ω
  rw [qg5c_halfEvol_even c0 Ψ hΨ Ω]
  have hph : Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = -1 :=
    (CFT.QG5b.qg5b_half_period_phase_neg_one_iff c0).mpr h
  rw [hph]
  simp [Pi.neg_apply]

/-- パリティ表：c₀ 偶・Ω 奇 ⟹ U-奇 -/
theorem qg5c_table_odd_even (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = 2 * n)
    (hΨ : qg5cOdd Ψ) : qg5cHalfEvol c0 Ψ = -Ψ := by
  funext Ω
  rw [qg5c_halfEvol_odd c0 Ψ hΨ Ω]
  have hph : Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = 1 :=
    (CFT.QG5b.qg5b_half_period_phase_one_iff c0).mpr h
  rw [hph]
  simp [Pi.neg_apply]

/-- パリティ表：c₀ 奇・Ω 奇 ⟹ U-偶 -/
theorem qg5c_table_odd_odd (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = 2 * n + 1)
    (hΨ : qg5cOdd Ψ) : qg5cHalfEvol c0 Ψ = Ψ := by
  funext Ω
  rw [qg5c_halfEvol_odd c0 Ψ hΨ Ω]
  have hph : Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) = -1 :=
    (CFT.QG5b.qg5b_half_period_phase_neg_one_iff c0).mpr h
  rw [hph]
  simp

/-- U-偶成分 -/
noncomputable def qg5cPlus (c0 : ℝ) (Ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun Ω => (Ψ Ω + qg5cHalfEvol c0 Ψ Ω) / 2

/-- U-奇成分 -/
noncomputable def qg5cMinus (c0 : ℝ) (Ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun Ω => (Ψ Ω - qg5cHalfEvol c0 Ψ Ω) / 2

/-- c₀ ∈ ℤ なら任意の状態は U-偶成分と U-奇成分に分解する -/
theorem qg5c_decomp (c0 : ℝ) (Ψ : ℝ → ℂ) :
    Ψ = qg5cPlus c0 Ψ + qg5cMinus c0 Ψ := by
  funext Ω
  simp only [qg5cPlus, qg5cMinus, Pi.add_apply]
  ring

/-- U-偶成分は U で不変（c₀ ∈ ℤ） -/
theorem qg5c_plus_fixed (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = n) :
    qg5cHalfEvol c0 (qg5cPlus c0 Ψ) = qg5cPlus c0 Ψ := by
  have hee := qg5c_exp_sq_eq_one_of_int c0 h
  funext Ω
  have hU : qg5cHalfEvol c0 (qg5cPlus c0 Ψ) Ω
      = (qg5cHalfEvol c0 Ψ Ω + Ψ Ω) / 2 := by
    simp only [qg5cHalfEvol, qg5cPlus, neg_neg]
    linear_combination (Ψ Ω / 2) * hee
  rw [hU]
  simp only [qg5cPlus]
  ring

/-- U-奇成分は U で −1 倍（c₀ ∈ ℤ） -/
theorem qg5c_minus_neg (c0 : ℝ) (Ψ : ℝ → ℂ) (h : ∃ n : ℤ, c0 = n) :
    qg5cHalfEvol c0 (qg5cMinus c0 Ψ) = -qg5cMinus c0 Ψ := by
  have hee := qg5c_exp_sq_eq_one_of_int c0 h
  funext Ω
  have hU : qg5cHalfEvol c0 (qg5cMinus c0 Ψ) Ω
      = (qg5cHalfEvol c0 Ψ Ω - Ψ Ω) / 2 := by
    simp only [qg5cHalfEvol, qg5cMinus, neg_neg]
    linear_combination (-(Ψ Ω / 2)) * hee
  rw [hU]
  simp only [qg5cMinus, Pi.neg_apply]
  ring

/-- c₀ を 1 だけずらすと物理的なパリティは反転する（mod 2 の相対値） -/
theorem qg5c_parity_flip_by_one (c0 : ℝ) (Ψ : ℝ → ℂ) (h : qg5cEven Ψ) :
    qg5cHalfEvol (c0 + 1) Ψ = -qg5cHalfEvol c0 Ψ := by
  have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [show (-(Real.pi : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    exact inv_neg_one
  have hphase : Complex.exp (-(Real.pi : ℂ) * Complex.I * ((c0 + 1 : ℝ) : ℂ))
      = -Complex.exp (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ)) := by
    have e : (-(Real.pi : ℂ) * Complex.I * ((c0 + 1 : ℝ) : ℂ))
        = (-(Real.pi : ℂ) * Complex.I * (c0 : ℂ))
          + (-(Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, hpi, mul_neg, mul_one]
  funext Ω
  simp only [qg5cHalfEvol, Pi.neg_apply, h Ω]
  rw [hphase]
  ring

/-- 修正された量子化 βE = n+1/2 なら U² = −id（スピノル的な場合） -/
theorem qg5c_spinorial_of_beta_half_int (l E h : ℝ) (hh : h ≠ 0) (Ψ : ℝ → ℂ)
    (hb : ∃ n : ℤ, CFT.QG5b.qg5bBeta l h * E = n + 1 / 2) :
    qg5cHalfEvol (CFT.QG5b.qg5bC0 l E h)
        (qg5cHalfEvol (CFT.QG5b.qg5bC0 l E h) Ψ) = -Ψ := by
  have hc0 : CFT.QG5b.qg5bC0 l E h = CFT.QG5b.qg5bBeta l h * E :=
    CFT.QG5b.qg5b_c0_eq_beta_mul_E l E h hh
  rw [hc0]
  exact qg5c_halfEvol_sq_half_int _ Ψ hb

/-- 修正された量子化 βE = n+1/2 なら偶・奇の二分岐は存在しない -/
theorem qg5c_no_parity_dichotomy_of_beta_half_int (l E h : ℝ) (hh : h ≠ 0)
    (Ψ : ℝ → ℂ) (hb : ∃ n : ℤ, CFT.QG5b.qg5bBeta l h * E = n + 1 / 2) :
    (qg5cHalfEvol (CFT.QG5b.qg5bC0 l E h) Ψ = Ψ → Ψ = 0)
      ∧ (qg5cHalfEvol (CFT.QG5b.qg5bC0 l E h) Ψ = -Ψ → Ψ = 0) := by
  have hc0 : CFT.QG5b.qg5bC0 l E h = CFT.QG5b.qg5bBeta l h * E :=
    CFT.QG5b.qg5b_c0_eq_beta_mul_E l E h hh
  rw [hc0]
  exact qg5c_no_parity_dichotomy_spinorial _ Ψ hb

end CFT.QG5c
