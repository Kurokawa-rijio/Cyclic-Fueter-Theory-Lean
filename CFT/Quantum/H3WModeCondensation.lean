/-
  H3 BR 側の W モードの不安定性（BF 限界の破れ）の行き先・第1段 (H3-1)
  (2026-11-22 日中): BF 違反の定量化と振動モードの明示、凝縮先の候補

  命題帳 H3: BR の W モードの不安定性（BF 限界の破れ）の行き先：
  W が凝縮した解と JT の関係。足場は QG6、BFBoundLinearModes。
  樹にすでにあるもの:
  * W のモードは m²ℓ² = −1 で BF 限界 −1/4 の下、実の Δ はない
    (CFT.JT.neck_mode_below_BF, CFT.EYM.neck_W_unstable, IX.15)。
  * Δ(Δ − 1) = −1 の根は Δ = 1/2 ± i√3/2 (CFT.JT.delta_roots)。
  * BF 境界の一般論: AdS₂ (d = 1) では実根 ⟺ μ ≥ −1/4、μ < −1/4 なら
    振動解 e^{t/2} cos(ωt) がある (CFT.BF.bf_ads2, CFT.BF.oscillating_solution)。
  * 電場を加えても不安定性は消えない: 有効質量 −1 − (qEℓ²)² < −1/4
    (CFT.RR.rr_dyon_bf, Pioline–Troost 2005)。
  * 負のモードの方向のガウス積分は収束しない (CFT.JT.gaussian_negative_mode)。
    樹の IX.15 の頭注: 首は安定な量子の真空でなく、W の凝縮へ崩れる
    (Lee–Nair–Weinberg 1992 と一致。SU(2) の色磁場の Nielsen–Olesen の
    不安定性と同じ)。この文献の原典確認はまだしていない（未確認として記録）。
  この段では、W モードの BF 違反を数値（3/4 の違反幅）と振動モードの
  明示解（ω² = 3/4、φ = e^{t/2} cos(√3 t/2)、t = log r）として形式化し、
  凝縮先の候補としてトールマン宇宙の W = cos χ が静的な YM 方程式を
  解くことを確認する。非線形の凝縮の終点そのもの（凝縮した解の構成と
  JT との関係）はこの段では証明せず、H3-2 以降に残す。
  また H1-2（Schwarzian への W モードの物質としての結合）も残る。
-/
import CFT.Unification.BFBoundLinearModes
import CFT.Unification.EYMInitialData
import CFT.Quantum.JTFromReduction
import CFT.Junction.RealFunctionClosings
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.H3

/-- W モードの無次元質量 μ_W = m²ℓ² = −1 は BF 限界 −1/4 を下回る -/
theorem h3_mu_w_below_bf : (-1 : ℝ) < -(1 / 4) :=
  CFT.EYM.neck_W_unstable.1

/-- BF 違反の幅: −1 は −1/4 より 3/4 だけ下 -/
theorem h3_bf_violation_margin : (-1 : ℝ) - (-(1 / 4)) = -(3 / 4) := by norm_num

/-- 実のスケーリング次元はない -/
theorem h3_no_real_scaling_dim : ¬ ∃ α : ℝ, α ^ 2 - 1 * α - (-1) = 0 :=
  CFT.EYM.neck_W_unstable.2

/-- 同じ結論を BF 境界の一般論 (CFT.BF.bf_ads2) から -/
theorem h3_no_real_root_via_bf : ¬ ∃ α : ℝ, α ^ 2 - 1 * α - (-1) = 0 := by
  intro h
  have hle := (CFT.BF.bf_ads2 (-1)).mp h
  norm_num at hle

/-- 樹の neck_mode_below_BF の再掲: W モードは BF 限界の下 -/
theorem h3_neck_mode_below_bf :
    HasDerivAt (fun W : ℝ => W * (1 - W ^ 2)) 1 0 ∧ -(1 : ℝ) < -(1 / 4) ∧
      ¬ ∃ α : ℝ, α ^ 2 - 1 * α - (-1) = 0 :=
  CFT.JT.neck_mode_below_BF

/-- Δ(Δ − 1) = −1 の根 Δ = 1/2 + i√3/2 -/
theorem h3_dim_plus :
    (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) *
      ((1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) - 1) = -1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * hI + (-1 / 4 : ℂ) * h3

/-- Δ(Δ − 1) = −1 の根 Δ = 1/2 − i√3/2 -/
theorem h3_dim_minus :
    (1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) *
      ((1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) - 1) = -1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * hI + (-1 / 4 : ℂ) * h3

/-- Δ₊ の実部は 1/2（複素の Δ の実部が 1/2、虚部が ±√3/2） -/
theorem h3_dim_real_part :
    (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2).re = 1 / 2 := by
  have h : (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)
      = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; simp

/-- Δ₊ の虚部は √3/2 -/
theorem h3_dim_imag_part :
    (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2).im = Real.sqrt 3 / 2 := by
  have h : (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)
      = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; simp

/-- 振動数: ω² = 3/4 = −(μ + d²/4) (μ = −1, d = 1) -/
theorem h3_omega_sq : (Real.sqrt 3 / 2) ^ 2 = -((-1 : ℝ) + 1 ^ 2 / 4) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- W モードの振動解: φ = e^{t/2} cos(√3 t/2) は φ'' − φ' + φ = 0 を解く
    (d = 1、μ = −1、ω² = 3/4 の場合の CFT.BF.oscillating_solution の明示形)。
    t = log r なので、動径方向に log r で振動し、冪則の減衰にはならない。 -/
theorem h3_w_oscillating_solution (t : ℝ) :
    HasDerivAt (fun t => Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t))
      (1 / 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)
        - Real.sqrt 3 / 2 * Real.exp (1 / 2 * t) * Real.sin (Real.sqrt 3 / 2 * t)) t ∧
    HasDerivAt (fun t => 1 / 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)
        - Real.sqrt 3 / 2 * Real.exp (1 / 2 * t) * Real.sin (Real.sqrt 3 / 2 * t))
      ((1 / 2) ^ 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)
        - 1 * (Real.sqrt 3 / 2) * Real.exp (1 / 2 * t) * Real.sin (Real.sqrt 3 / 2 * t)
        - (Real.sqrt 3 / 2) ^ 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)) t ∧
    ((1 / 2) ^ 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)
        - 1 * (Real.sqrt 3 / 2) * Real.exp (1 / 2 * t) * Real.sin (Real.sqrt 3 / 2 * t)
        - (Real.sqrt 3 / 2) ^ 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t))
      - 1 * (1 / 2 * Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)
        - Real.sqrt 3 / 2 * Real.exp (1 / 2 * t) * Real.sin (Real.sqrt 3 / 2 * t))
      - (-1) * (Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t)) = 0 := by
  have he := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).exp
  have hc := ((hasDerivAt_id t).const_mul (Real.sqrt 3 / 2)).cos
  have hs := ((hasDerivAt_id t).const_mul (Real.sqrt 3 / 2)).sin
  have hω : (Real.sqrt 3 / 2) ^ 2 = -((-1 : ℝ) + 1 ^ 2 / 4) := h3_omega_sq
  refine ⟨?_, ?_, ?_⟩
  · convert he.mul hc using 1
    simp
    ring
  · have h1 := (he.const_mul (1 / 2 : ℝ)).mul hc
    have h2 := (he.const_mul (Real.sqrt 3 / 2)).mul hs
    convert h1.sub h2 using 1
    all_goals first | (funext x; simp; ring) | (simp; ring)
  · linear_combination (-(Real.exp (1 / 2 * t) * Real.cos (Real.sqrt 3 / 2 * t))) * hω

/-- 電場を加えても不安定性は消えない: 有効質量 −1 − (qEℓ²)² < −1/4 -/
theorem h3_dyon_still_unstable (x : ℝ) : (-1 : ℝ) - x ^ 2 < -1 / 4 :=
  CFT.RR.rr_dyon_bf x

/-- 凝縮先の候補: トールマン宇宙の W = cos χ は静的な YM 方程式
    −W_ηη + W_χχ + W(1 − W²)/sin²χ = 0 を解く (W_ηη = 0、W_χχ = −cos χ) -/
theorem h3_tolman_W_solves (χ : ℝ) (hS : Real.sin χ ≠ 0) :
    -0 + -Real.cos χ + Real.cos χ * (1 - Real.cos χ ^ 2) / Real.sin χ ^ 2 = 0 := by
  rw [show 1 - Real.cos χ ^ 2 = Real.sin χ ^ 2 by linarith [Real.sin_sq_add_cos_sq χ]]
  field_simp <;> ring

/-- H3-1 のまとめ: BF 限界を 3/4 下回り、実のスケーリング次元はなく、振動数は ω² = 3/4 -/
theorem h3_instability_summary :
    (-1 : ℝ) < -(1 / 4) ∧ (¬ ∃ α : ℝ, α ^ 2 - 1 * α - (-1) = 0) ∧
      (Real.sqrt 3 / 2) ^ 2 = 3 / 4 :=
  ⟨h3_mu_w_below_bf, h3_no_real_scaling_dim, by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩

end CFT.H3
