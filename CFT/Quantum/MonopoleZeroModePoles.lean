/-
  鍵 K2（VII.7）：ゼロモードのなめらかさと、極での形（部品 5）。

  1. モード `mode i q j` は帯 0 < θ < π で何回でも微分可能（`mode_contDiffAt`）。
  2. 2|q| = j + r + 1 のとき、極でなめらかなゲージと枠（`triv`）では
       北：2^{|q|−1/2} (sin(θ/2) e^{iεφ})^j cos(θ/2)^r、  南：2^{|q|−1/2} sin(θ/2)^j (cos(θ/2) e^{−iεφ})^r
     （`mode_north`・`mode_south`）。z = sin(θ/2)e^{iεφ} と cos(θ/2) = √(1 − |z|²) の多項式なので、
     北の極まで（南では w = cos(θ/2)e^{−iεφ} について南の極まで）なめらかに延びる。
     すなわち数えたモードは穴のあいた球面の上だけでなく S² 全体の切断である。
-/
import CFT.Quantum.MonopoleDiracGauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace CFT.MonopoleDirac -- VII.7 部品 5

open Real Set

/-! ### 1. なめらかさ -/

/-- 補題（中）：`sol` は 0 < θ < π で C^n 級（n は任意） -/
theorem sol_contDiffAt {n : WithTop ℕ∞} (i : Fin 2) (q : ℝ) (j : ℕ) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) :
    ContDiffAt ℝ n (sol i q j) x := by
  have h1 : ContDiff ℝ n (fun y : ℝ × ℝ => em (mexp i q j) y.2) :=
    ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)
  have hc : cos (x.1 / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩).ne'
  have hh : ContDiffAt ℝ n (fun y : ℝ × ℝ => y.1 / 2) x := (contDiff_fst.div_const (2 : ℝ)).contDiffAt
  have ht : ContDiffAt ℝ n (fun y : ℝ × ℝ => tan (y.1 / 2)) x :=
    ContDiffAt.comp (g := Real.tan) (f := fun y : ℝ × ℝ => y.1 / 2) x (Real.contDiffAt_tan.2 hc) hh
  have hs : ContDiffAt ℝ n (fun y : ℝ × ℝ => sin y.1) x := (Real.contDiff_sin.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ n (fun y : ℝ × ℝ => prof (aexp i q j) (sgn i * q) y.1) x :=
    (ht.rpow_const_of_ne (tan_half_pos hx).ne').mul (hs.rpow_const_of_ne (sin_pos_of_mem_Ioo hx).ne')
  have h3 : ContDiffAt ℝ n (fun y : ℝ × ℝ => ((prof (aexp i q j) (sgn i * q) y.1 : ℝ) : ℂ)) x :=
    ContDiffAt.comp (g := Complex.ofReal) (f := fun y : ℝ × ℝ => prof (aexp i q j) (sgn i * q) y.1) x
      Complex.ofRealCLM.contDiff.contDiffAt h2
  exact h1.contDiffAt.mul h3

/-- 補題（軽）：帯の中の点の近くでは、モードの成分 i は `sol` -/
theorem mode_eventually (i : Fin 2) (q : ℝ) (j : ℕ) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) :
    (fun y => mode i q j y i) =ᶠ[nhds x] sol i q j := by
  filter_upwards [strip_nhds hx] with y hy
  exact mode_same i q j hy

/-- 定理（中）：モードは 0 < θ < π で C^n 級（n は任意） -/
theorem mode_contDiffAt {n : WithTop ℕ∞} (i : Fin 2) (q : ℝ) (j : ℕ) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) :
    ContDiffAt ℝ n (mode i q j) x := by
  refine contDiffAt_pi.2 fun k => ?_
  by_cases hk : k = i
  · subst hk
    exact (sol_contDiffAt k q j hx).congr_of_eventuallyEq (mode_eventually k q j hx)
  · have e : (fun y => mode i q j y k) = fun _ => (0 : ℂ) := funext fun y => mode_other hk q j y
    rw [e]
    exact contDiffAt_const

/-! ### 2. 極での形 -/

/-- 補題（軽）：(e^{imt})^k = e^{ikmt} -/
theorem em_pow (m t : ℝ) (k : ℕ) : em m t ^ k = em ((k : ℝ) * m) t := by
  unfold em
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring1

/-- 補題（重）：2p = j + r + 1 のとき tan(θ/2)^{−p+1/2+j}(sin θ)^{p−1/2} = 2^{p−1/2} sin(θ/2)^j cos(θ/2)^r -/
theorem prof_polynomial {p : ℝ} {j r : ℕ} (hp : 2 * p = (j : ℝ) + r + 1) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    prof (-p + 1 / 2 + j) p t = 2 ^ (p - 1 / 2) * sin (t / 2) ^ j * cos (t / 2) ^ r := by
  have hS : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  have hC : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have h1 : sin t = 2 * sin (t / 2) * cos (t / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring1
  have h2 : sin (t / 2) ^ (-p + 1 / 2 + (j : ℝ)) * sin (t / 2) ^ (p - 1 / 2) = sin (t / 2) ^ j := by
    have e : -p + 1 / 2 + (j : ℝ) + (p - 1 / 2) = (j : ℝ) := by ring1
    rw [← Real.rpow_add hS, e, Real.rpow_natCast]
  have h3 : cos (t / 2) ^ (-(-p + 1 / 2 + (j : ℝ))) * cos (t / 2) ^ (p - 1 / 2) = cos (t / 2) ^ r := by
    have e : -(-p + 1 / 2 + (j : ℝ)) + (p - 1 / 2) = (r : ℝ) := by linarith
    rw [← Real.rpow_add hC, e, Real.rpow_natCast]
  have h4 : sin (t / 2) ^ (-p + 1 / 2 + (j : ℝ)) / cos (t / 2) ^ (-p + 1 / 2 + (j : ℝ))
      = sin (t / 2) ^ (-p + 1 / 2 + (j : ℝ)) * cos (t / 2) ^ (-(-p + 1 / 2 + (j : ℝ))) :=
    (div_eq_mul_inv _ _).trans (congrArg _ (Real.rpow_neg hC.le _).symm)
  have h5 : (0 : ℝ) ≤ 2 * sin (t / 2) := by linarith
  unfold prof
  rw [tan_eq_sin_div_cos, h1, Real.div_rpow hS.le hC.le, h4, Real.mul_rpow h5 hC.le,
    Real.mul_rpow (zero_le_two : (0 : ℝ) ≤ 2) hS.le, ← h2, ← h3]
  ring1

/-- 補題（軽）：`triv` の成分 i の位相は e^{is(q − ε/2)φ} -/
theorem triv_apply (s q : ℝ) (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ) (i : Fin 2) :
    triv s q ψ x i = em (s * (q - sgn i / 2)) x.2 * ψ x i := by
  fin_cases i
  · rfl
  · have e : s * (q - (-1 : ℝ) / 2) = s * (q + 1 / 2) := by ring1
    show em (s * (q + 1 / 2)) x.2 * ψ x 1 = em (s * (q - (-1 : ℝ) / 2)) x.2 * ψ x 1
    rw [e]

/-- 定理（重）：北の極でなめらかなゲージと枠では、モードは z = sin(θ/2)e^{iεφ} と cos(θ/2) の多項式。
    仮定：2εq = j + r + 1、0 < θ < π -/
theorem mode_north {i : Fin 2} {q : ℝ} {j r : ℕ} (hN : 2 * (sgn i * q) = (j : ℝ) + r + 1) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo 0 π) :
    triv 1 q (mode i q j) x i = ((2 ^ (sgn i * q - 1 / 2) : ℝ) : ℂ)
      * (((sin (x.1 / 2) : ℝ) : ℂ) * em (sgn i) x.2) ^ j * ((cos (x.1 / 2) : ℝ) : ℂ) ^ r := by
  have e : em (1 * (q - sgn i / 2)) x.2 * em (mexp i q j) x.2 = em (sgn i) x.2 ^ j := by
    rw [← em_add_left, em_pow]
    congr 1
    unfold mexp aexp
    linear_combination (-q) * sgn_sq i
  rw [triv_apply, mode_same i q j hx, mul_pow, ← e]
  unfold sol
  have hp : prof (aexp i q j) (sgn i * q) x.1 = _ := prof_polynomial hN hx
  rw [hp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  ring1

/-- 定理（重）：南の極でなめらかなゲージと枠では、モードは w = cos(θ/2)e^{−iεφ} と sin(θ/2) の多項式。
    仮定：2εq = j + r + 1、0 < θ < π -/
theorem mode_south {i : Fin 2} {q : ℝ} {j r : ℕ} (hN : 2 * (sgn i * q) = (j : ℝ) + r + 1) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo 0 π) :
    triv (-1) q (mode i q j) x i = ((2 ^ (sgn i * q - 1 / 2) : ℝ) : ℂ)
      * ((sin (x.1 / 2) : ℝ) : ℂ) ^ j * (((cos (x.1 / 2) : ℝ) : ℂ) * em (-sgn i) x.2) ^ r := by
  have e : em (-1 * (q - sgn i / 2)) x.2 * em (mexp i q j) x.2 = em (-sgn i) x.2 ^ r := by
    rw [← em_add_left, em_pow]
    congr 1
    unfold mexp aexp
    linear_combination (q) * sgn_sq i - (sgn i) * hN
  rw [triv_apply, mode_same i q j hx, mul_pow, ← e]
  unfold sol
  have hp : prof (aexp i q j) (sgn i * q) x.1 = _ := prof_polynomial hN hx
  rw [hp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  ring1

end CFT.MonopoleDirac
