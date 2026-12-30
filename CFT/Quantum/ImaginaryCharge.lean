/-
  XV.13 の部品（B）：b を虚軸に取った U の成分の積。

  c = 26、重み 1 の、W によらない成分 e^{aρ − bX}（a = 2 + u/(12(1−u))、u = ħb/2π）を、複素の u で考える。
  * u ≠ 1 なら重み 1 の式がみたされる（`weight_c`）。
  * u = iy、u′ = iy′（y, y′ は実数）では Re γ = (yy′/24)(1/(1+y²) + 1/(1+y′²))（`re_gam`）。
  * よって y, y′ が同じ符号なら Re γ ≥ 0 で、`double_limit` が使える：虚軸の同じ側にある成分は、どの二つでも、
    ならした積が減衰をはずした有限の極限をもち、二つの順序で一致する（`imaginary_pairs`）。
  * 反対の側の対では Re γ ≤ 0 で、下に有界でない（`opposite_unbounded`）。十分条件が使えないことだけを示し、発散は示さない。
  範囲：成分の対ごと、W によらない部分だけ。y と y′ について積分した U 全体の積の収束は従わない：Re γ ≥ 0 でも、
  |1 − e^{i(θ−θ′)}| > 1 の所では係数が y, y′ とともに増大しうる。
  片側だけを使う U は、X > 0 でも一般に実数でない。実部をとると反対の側が入る（この二つは、ここでは示していない）。
-/
import CFT.Quantum.PointSplit

namespace CFT.ImagCharge

open Filter Topology CFT.UComm CFT.PSplit

/-- 重み 1 の成分の ρ の指数（複素の u、定義） -/
noncomputable def aC (u : ℂ) : ℂ := 2 + u / (12 * (1 - u))

/-- 成分の電荷（定義） -/
noncomputable def ch (hb : ℝ) (lam mu u : ℂ) : Fin 3 → ℂ :=
  ![-(Complex.I * hb * aC u / (2 * Real.pi * lam)), Complex.I * hb * (-(2 * Real.pi * u / hb)) / (2 * Real.pi * mu), 0]

/-- c = 26 の重み 1 の式 -/
theorem weight_c {hb : ℝ} (hh : hb ≠ 0) {u : ℂ} (hu : u ≠ 1) :
    aC u + -(23 * hb / (24 * Real.pi)) * -(2 * Real.pi * u / hb) + hb / (4 * Real.pi) * (2 * aC u * -(2 * Real.pi * u / hb)) = 2 := by
  have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have d : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have e1 : -(23 * (hb : ℂ) / (24 * Real.pi)) * -(2 * Real.pi * u / hb) = 23 / 12 * u := by
    field_simp
    ring
  have e2 : (hb : ℂ) / (4 * Real.pi) * (2 * aC u * -(2 * Real.pi * u / hb)) = -(aC u * u) := by
    field_simp
    ring
  have e3 : u / (12 * (1 - u)) * (1 - u) = u / 12 := by
    field_simp
    ring
  rw [e1, e2]
  unfold aC
  linear_combination e3

theorem gam_ch {hb : ℝ} (hh : hb ≠ 0) {lam mu : ℂ} (hl : lam * mu = hb / Real.pi) (u u' : ℂ) :
    gam (ch hb lam mu u) (ch hb lam mu u') = -((aC u * u' + aC u' * u) / 2) := by
  have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have e1 : ∀ v v' : ℂ, -(Complex.I * hb * v / (2 * Real.pi * lam)) * (Complex.I * hb * (-(2 * Real.pi * v' / hb)) / (2 * Real.pi * mu))
      = -(v * v' / 2) := fun v v' => by
    have : -(Complex.I * hb * v / (2 * Real.pi * lam)) * (Complex.I * hb * (-(2 * Real.pi * v' / hb)) / (2 * Real.pi * mu))
        = -(Complex.I * Complex.I) * hb ^ 2 * v * (-(2 * Real.pi * v' / hb)) / (4 * Real.pi ^ 2 * (lam * mu)) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [this, hl, Complex.I_mul_I]
    have i1 := mul_inv_cancel₀ hhc
    have i2 := mul_inv_cancel₀ hpc
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    linear_combination (-(1 / 2) * v * v') * (((hb : ℂ) * (hb : ℂ)⁻¹ + 1) * ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) ^ 2 * i1
      + ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ + 1) * i2)
  show -(Complex.I * hb * aC u / (2 * Real.pi * lam)) * (Complex.I * hb * (-(2 * Real.pi * u' / hb)) / (2 * Real.pi * mu))
    + (Complex.I * hb * (-(2 * Real.pi * u / hb)) / (2 * Real.pi * mu)) * -(Complex.I * hb * aC u' / (2 * Real.pi * lam)) + 0 * 0 = _
  rw [mul_comm (Complex.I * hb * (-(2 * Real.pi * u / hb)) / (2 * Real.pi * mu)), e1, e1]
  ring

theorem aC_I (y : ℝ) : aC (Complex.I * y) = ((2 - y ^ 2 / (12 * (1 + y ^ 2)) : ℝ) : ℂ) + ((y / (12 * (1 + y ^ 2)) : ℝ) : ℂ) * Complex.I := by
  have h0 : (1 + (y : ℂ) ^ 2) ≠ 0 := by
    have : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have k : (1 - Complex.I * y)⁻¹ = (1 + Complex.I * y) * (1 + (y : ℂ) ^ 2)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    have i := mul_inv_cancel₀ h0
    linear_combination i - (y : ℂ) ^ 2 * (1 + (y : ℂ) ^ 2)⁻¹ * Complex.I_mul_I
  unfold aC
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  rw [k]
  linear_combination (y : ℂ) ^ 2 * (1 + (y : ℂ) ^ 2)⁻¹ / 12 * Complex.I_mul_I

/-- 虚軸の上の対の指数の実部 -/
theorem re_gam {hb : ℝ} (hh : hb ≠ 0) {lam mu : ℂ} (hl : lam * mu = hb / Real.pi) (y y' : ℝ) :
    (gam (ch hb lam mu (Complex.I * y)) (ch hb lam mu (Complex.I * y'))).re = y * y' / 24 * (1 / (1 + y ^ 2) + 1 / (1 + y' ^ 2)) := by
  rw [gam_ch hh hl, aC_I, aC_I]
  generalize hp : 2 - y ^ 2 / (12 * (1 + y ^ 2)) = P
  generalize hp' : 2 - y' ^ 2 / (12 * (1 + y' ^ 2)) = P'
  generalize hq : y / (12 * (1 + y ^ 2)) = Q
  generalize hq' : y' / (12 * (1 + y' ^ 2)) = Q'
  have e : -((((P : ℂ) + Q * Complex.I) * (Complex.I * y') + ((P' : ℂ) + Q' * Complex.I) * (Complex.I * y)) / 2)
      = (((Q * y' + Q' * y) / 2 : ℝ) : ℂ) + ((-(P * y' + P' * y) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (-(Q * y' + Q' * y) / 2 : ℂ) * Complex.I_mul_I
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, ← hq, ← hq']
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- XV.13 の部品：虚軸の同じ側の成分は、どの二つでも、ならした積が有限の極限をもち、二つの順序で一致する -/
theorem imaginary_pairs {hb : ℝ} (hh : hb ≠ 0) {lam mu : ℂ} (hl : lam * mu = hb / Real.pi) {y y' : ℝ} (hy : 0 ≤ y * y')
    {φ φ' : ℝ → ℂ} (hφ : Continuous φ) (hφ' : Continuous φ') {F : St → ℂ} (hF : Continuous F) {M : ℕ} {x : Xs} (hx : Fs M x) (p : Fin 3 → ℂ) :
    ∃ L : ℂ,
      Tendsto (fun ζ => ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) *
        Uz (ch hb lam mu (Complex.I * y)) ζ (t + s) (Uz (ch hb lam mu (Complex.I * y')) ζ t F) (x, p)) (𝓝[<] 1) (𝓝 L) ∧
      Tendsto (fun ζ => ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) *
        Uz (ch hb lam mu (Complex.I * y')) ζ t (Uz (ch hb lam mu (Complex.I * y)) ζ (t + s) F) (x, p)) (𝓝[<] 1) (𝓝 L) := by
  have h : -(1 / 2) < (gam (ch hb lam mu (Complex.I * y)) (ch hb lam mu (Complex.I * y'))).re := by
    rw [re_gam hh hl]
    have : 0 ≤ y * y' / 24 * (1 / (1 + y ^ 2) + 1 / (1 + y' ^ 2)) := by positivity
    linarith
  obtain ⟨L, -, h1, h2⟩ := double_limit _ _ h hφ hφ' hF hx p
  exact ⟨L, h1, h2⟩

/-- 反対の側の対では、Re γ は下に有界でない（発散の証明ではない） -/
theorem opposite_unbounded {hb : ℝ} (hh : hb ≠ 0) {lam mu : ℂ} (hl : lam * mu = hb / Real.pi) (C : ℝ) :
    ∃ y y' : ℝ, 0 < y ∧ y' < 0 ∧ (gam (ch hb lam mu (Complex.I * y)) (ch hb lam mu (Complex.I * y'))).re < C := by
  refine ⟨1, -(48 * (|C| + 1)), one_pos, by have := abs_nonneg C; linarith, ?_⟩
  rw [re_gam hh hl]
  have h := neg_abs_le C
  have h1 := abs_nonneg C
  have h2 : 0 ≤ 1 / (1 + (-(48 * (|C| + 1))) ^ 2) := by positivity
  nlinarith [mul_nonneg h1 h2]

end CFT.ImagCharge
