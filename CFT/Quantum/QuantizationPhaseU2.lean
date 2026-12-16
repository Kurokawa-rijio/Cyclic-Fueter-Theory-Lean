/-
  命題 1：量子化の位相の正体 ― ケイリー変換と π₁(U(2)) = ℤ の指標

  幾何：ミンコフスキー空間 = H_ℂ のエルミートな部分 X = t + x·σ。ケイリー変換 U = (1 + iX)(1 − iX)⁻¹ は
  X をユニタリな U に写す。共形時間 η と S³ の点 q（単位四元数 = SU(2)）で
      t = sin η/(cos η + cos χ)、 r = sin χ/(cos η + cos χ)  のとき  U = e^{iη}·q
  （数値照合：誤差 1e-15。det U = e^{2iη}）。ℝ × S³ → U(2)、(η, q) ↦ e^{iη}q は普遍被覆で、
  同じ点に写るのは (η, q) と (η + π, −q)（`deck_closes`）。η ∈ [0, π] で q から −q へ行く道は U(2) の閉じた輪で、
  det の巻き数は 1（`det_phase`・`loop_det_winding`、数値でも巻き数 1.0）：π₁(U(2)) = ℤ の生成元。

  量子化：被覆の上の波動関数で、U(2) の上の平らな直線束（指標 χ = e^{iθ} ∈ U(1)）に対応するものは
      Ψ(η + π, −q) = χ·Ψ(η, q)。
  H_η の固有状態 Ψ = e^{−ic₀η}ψ(q) で、ψ(−q) = Pψ(q) なら χ = e^{−iπc₀}·P。一様モードの状態は、
  左不変形式 θ = q̄dq が q ↦ −q で不変（`left_form_antipodal`）なので P = +1。よって
      e^{−iπc₀} = e^{iθ}，すなわち c₀ ≡ −θ/π (mod 2)。
  * c₀ ∈ ℤ ⟺ χ が実（θ ∈ {0, π}）（`phase_real_iff_integer`・`character_real`）。c₀ ∈ ℤ + ½ ⟺ θ = ±π/2。
  * c₀ ∈ ℤ のとき χ = (−1)^{c₀}：χ = 1 ⟺ c₀ が偶数（`chi_integer`）。QG5c の偶奇は θ = 0 か π かの選択。
  * 演算子の順序（`CFT.Review.phase_shift_by_ordering`）でワイル順序にすると c₀ が 1 ずれる：θ ↦ θ + π。
    QG5b（整数か半整数か）、QG5c（偶奇）、順序の ½ の三つは、θ ひとつ（と順序による π のずれ）に集約される。
  * 時間反転 Φ(η) = conj Ψ(−η) は区分 χ を保つ（`time_reversal_keeps_sector`。数値でも確認）。したがって
    時間反転の不変性からは θ は決まらない（別の検討で出た「T で θ ∈ {0, π}」は成り立たない）。
    θ を決めるのは追加の要請で、たとえば「波動関数は被覆ではなく U(2) の上で一価」なら θ = 0（c₀ は偶数）。
-/
import Mathlib
import CFT.Quantum.ReviewFollowups

namespace CFT.PhaseU2

open Complex Quaternion

/-- (η + π, −q) は (η, q) と同じ点：e^{i(η+π)}·(−q) = e^{iη}·q -/
theorem deck_closes {M : Type*} [AddCommGroup M] [Module ℂ M] (η : ℝ) (q : M) :
    Complex.exp (((η + Real.pi : ℝ) : ℂ) * I) • (-q) = Complex.exp ((η : ℂ) * I) • q := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  simp only [mul_neg_one, neg_smul, smul_neg, neg_neg]

/-- det(e^{iη}M) = e^{2iη} det M（2×2） -/
theorem det_phase (η : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Complex.exp ((η : ℂ) * I) • M).det = Complex.exp (((2 * η : ℝ) : ℂ) * I) * M.det := by
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 2
  push_cast <;> ring

/-- 輪 η ∈ [0, π] で det の位相 2η は 2π 進む：e^{2πi} = 1、巻き数 1 -/
theorem loop_det_winding :
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 ∧ (2 * Real.pi - 2 * 0) / (2 * Real.pi) = 1 := by
  constructor
  · push_cast
    exact Complex.exp_two_pi_mul_I
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

/-- 左不変形式 q̄dq は q ↦ −q（dq ↦ −dq）で不変 -/
theorem left_form_antipodal (q v : ℍ[ℝ]) : star (-q) * (-v) = star q * v := by
  rw [star_neg, neg_mul_neg]

/-- |χ| = 1 かつ χ̄ = χ なら χ = ±1 -/
theorem character_real (χ : ℂ) (h1 : Complex.abs χ = 1) (h2 : (starRingEnd ℂ) χ = χ) :
    χ = 1 ∨ χ = -1 := by
  have him : χ.im = 0 := Complex.conj_eq_iff_im.mp h2
  have hχ : χ = (χ.re : ℂ) := by apply Complex.ext <;> simp [him]
  rw [hχ, Complex.abs_ofReal] at h1
  rcases (abs_eq zero_le_one).mp h1 with h | h
  · left
    rw [hχ, h]
    simp
  · right
    rw [hχ, h]
    simp

/-- e^{−iπc₀} が実 ⟺ c₀ ∈ ℤ -/
theorem phase_real_iff_integer (c0 : ℝ) :
    (Complex.exp (((-Real.pi * c0 : ℝ) : ℂ) * I)).im = 0 ↔ ∃ n : ℤ, c0 = n := by
  rw [Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h : Real.pi * c0 = Real.pi * (-(n : ℝ)) := by linarith [hn]
    have := mul_left_cancel₀ Real.pi_ne_zero h
    rw [this, Int.cast_neg]
  · rintro ⟨n, rfl⟩
    exact ⟨-n, by rw [Int.cast_neg]; ring⟩

/-- c₀ = n ∈ ℤ なら χ = e^{−iπn} = (−1)^n、χ = 1 ⟺ n が偶数 -/
theorem chi_integer (n : ℤ) :
    Complex.exp ((n : ℂ) * (-((Real.pi : ℂ) * I))) = (-1) ^ n ∧
      ((-1 : ℂ) ^ n = 1 ↔ Even n) := by
  constructor
  · rw [Complex.exp_int_mul, CFT.Review.exp_neg_pi_I]
  · constructor
    · intro h
      rcases Int.even_or_odd n with he | ho
      · exact he
      · rw [ho.neg_one_zpow] at h
        norm_num at h
    · intro he
      exact he.neg_one_zpow

/-- 時間反転 Φ(η) = conj Ψ(−η) は区分 χ を保つ（|χ| = 1） -/
theorem time_reversal_keeps_sector (Ψ : ℝ → ℂ) (χ : ℂ) (hχ : χ * (starRingEnd ℂ) χ = 1)
    (h : ∀ η, Ψ (η + Real.pi) = χ * Ψ η) (η : ℝ) :
    (starRingEnd ℂ) (Ψ (-(η + Real.pi))) = χ * (starRingEnd ℂ) (Ψ (-η)) := by
  have h1 := h (-η - Real.pi)
  rw [show -η - Real.pi + Real.pi = -η by ring] at h1
  rw [show -(η + Real.pi) = -η - Real.pi by ring, h1, map_mul, ← mul_assoc, hχ, one_mul]

end CFT.PhaseU2
