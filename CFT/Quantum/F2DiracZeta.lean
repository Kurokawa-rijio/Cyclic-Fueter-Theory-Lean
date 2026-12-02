/-
  F2 第3段（2026-11-25、計画の段7）：S³ のディラック場の零点 E₀ = 17/960

  S³（半径 1）のディラック演算子の固有値は ±ω、ω = n + 3/2（n ≥ 0）、
  縮退は (n+1)(n+2) = ω² − 1/4（F2 第1段で入力として置いた値）。
  零点エネルギーは E₀ = −Σ (縮退)·ω（F2 第1段の切断和
  −(N+1)(N+2)²(N+3)/4 と同じ規格化）。

  k = 2ω = 2n + 3 は 3 以上の奇数。k = 1（ω = 1/2）の項は縮退 (1 − 1)/4 = 0 なので、
  全ての奇数 k = 2m + 1（m ≥ 0）について和をとってよい。
  * 奇数の和：Re s > 1 で Σ_{m≥0} (2m+1)^{−s} = (1 − 2^{−s}) ζ(s)
    （全整数の和 = 偶数の和 + 奇数の和、偶数の和 = 2^{−s} ζ(s)。`odd_zeta`）
  * 半整数のべき：(k/2)^s = k^s / 2^s（`half_cpow`）
  * スペクトル ζ 関数：Re s > 3 で
        D(s) = Σ_{m≥0} ((k² − 1)/4)·(k/2)^{−s}
             = (2^s/4)·[ (1 − 2^{−(s−2)}) ζ(s − 2) − (1 − 2^{−s}) ζ(s) ]
    （`dirac_spectral_zeta`）
  * s = −1：D(−1) = (1/8)·[ (1 − 8)·(1/120) − (1 − 2)·(−1/12) ] = −17/960、
    E₀ = −D(−1) = 17/960（`dirac_zp`）。Weyl 場はその半分 17/1920 = `CFT.F4.ecasWeyl`。
-/
import Mathlib
import CFT.Quantum.ZetaSpectralValues

namespace CFT.F2Zeta

/-- 偶数への写像は単射 -/
theorem even_inj : Function.Injective (fun k : ℕ => 2 * k) := by
  intro a b h
  have : 2 * a = 2 * b := h
  omega

/-- 奇数への写像は単射 -/
theorem odd_inj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
  intro a b h
  have : 2 * a + 1 = 2 * b + 1 := h
  omega

/-- 【F2Z-1】偶数の和：Σ_k (2k)^{−s} = 2^{−s} ζ(s)（Re s > 1） -/
theorem even_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℂ) ^ s = (2 : ℂ) ^ (-s) * riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
  push_cast
  ring

/-- 【F2Z-2】奇数の和：Σ_m (2m+1)^{−s} = (1 − 2^{−s}) ζ(s)（Re s > 1） -/
theorem odd_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℂ) ^ s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have hf : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  have he := hf.comp_injective even_inj
  have ho := hf.comp_injective odd_inj
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℂ) ^ s) he ho
  beta_reduce at hsplit
  rw [even_zeta hs, ← zeta_eq_tsum_one_div_nat_cpow hs] at hsplit
  linear_combination hsplit

/-- 奇数の和は収束する -/
theorem odd_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℂ) ^ s) :=
  (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective odd_inj

/-- 【F2Z-3】半整数のべき：(k/2)^s = k^s / 2^s -/
theorem half_cpow (k : ℕ) (s : ℂ) : ((k : ℂ) / 2) ^ s = (k : ℂ) ^ s / 2 ^ s := by
  have h1 : ((k : ℂ) / 2) = ((k : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg k) (by norm_num)]
  have h2 : ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  have harg : (2 : ℂ).arg ≠ Real.pi := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_ne_zero.symm
  rw [h2, Complex.inv_cpow _ _ harg]
  push_cast
  ring

/-- 【F2Z-4】一つの項：k ≠ 0 なら ((k² − 1)/4)/(k/2)^s = (2^s/4)·(1/k^{s−2} − 1/k^s) -/
theorem dirac_term (k : ℕ) (hk : k ≠ 0) (s : ℂ) :
    (((k : ℂ) ^ 2 - 1) / 4) / ((k : ℂ) / 2) ^ s
      = (2 : ℂ) ^ s / 4 * (1 / (k : ℂ) ^ (s - 2) - 1 / (k : ℂ) ^ s) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hks : (k : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hk0 h.1
  have h2s : (2 : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => two_ne_zero h.1
  rw [half_cpow, Complex.cpow_sub _ _ hk0, Complex.cpow_two]
  field_simp
  ring

/-- 【F2Z-5】ディラック場のスペクトル ζ 関数（Re s > 3）：
    Σ_m ((k² − 1)/4)(k/2)^{−s} = (2^s/4)[(1 − 2^{−(s−2)})ζ(s − 2) − (1 − 2^{−s})ζ(s)]、k = 2m + 1 -/
theorem dirac_spectral_zeta {s : ℂ} (hs : 3 < s.re) :
    ∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ 2 - 1) / 4) / (((2 * m + 1 : ℕ) : ℂ) / 2) ^ s
      = (2 : ℂ) ^ s / 4 * ((1 - (2 : ℂ) ^ (-(s - 2))) * riemannZeta (s - 2)
          - (1 - (2 : ℂ) ^ (-s)) * riemannZeta s) := by
  have h1 : 1 < (s - 2).re := by simp; linarith
  have h2 : 1 < s.re := by linarith
  have e : ∀ m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ 2 - 1) / 4) / (((2 * m + 1 : ℕ) : ℂ) / 2) ^ s
      = (2 : ℂ) ^ s / 4 * (1 / ((2 * m + 1 : ℕ) : ℂ) ^ (s - 2) - 1 / ((2 * m + 1 : ℕ) : ℂ) ^ s) :=
    fun m => dirac_term (2 * m + 1) (by omega) s
  rw [tsum_congr e, tsum_mul_left, tsum_sub (odd_summable h1) (odd_summable h2),
    odd_zeta h1, odd_zeta h2]

/-- s = −1 での関数の値（右辺を s = −1 に接続したもの） -/
noncomputable def diracZetaRHS (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s / 4 * ((1 - (2 : ℂ) ^ (-(s - 2))) * riemannZeta (s - 2)
    - (1 - (2 : ℂ) ^ (-s)) * riemannZeta s)

/-- 【F2Z-6】収束域では diracZetaRHS がスペクトルの和そのもの -/
theorem diracZetaRHS_eq_sum {s : ℂ} (hs : 3 < s.re) :
    diracZetaRHS s = ∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ 2 - 1) / 4)
      / (((2 * m + 1 : ℕ) : ℂ) / 2) ^ s := by
  rw [dirac_spectral_zeta hs]; rfl

/-- 【F2Z-7】2 の整数べき -/
theorem two_cpow_neg_one : (2 : ℂ) ^ (-1 : ℂ) = 1 / 2 := by
  rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
  norm_num

/-- 【F2Z-8】S³ のディラック場の零点エネルギー：E₀ = −D(−1) = 17/960 -/
theorem dirac_zp : -diracZetaRHS (-1) = 17 / 960 := by
  unfold diracZetaRHS
  rw [show -((-1 : ℂ) - 2) = ((3 : ℕ) : ℂ) by norm_num,
    show -(-1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num,
    Complex.cpow_natCast, Complex.cpow_natCast, two_cpow_neg_one,
    show (-1 : ℂ) - 2 = -3 by norm_num,
    CFT.ZetaValues.riemannZeta_neg_three_val, CFT.ZetaValues.riemannZeta_neg_one_val]
  norm_num

/-- 【F2Z-9】Weyl 場（ディラックの半分）：17/1920 = `CFT.F4.ecasWeyl`（F4 の文献値を導出） -/
theorem weyl_zp : -diracZetaRHS (-1) / 2 = ((CFT.F4.ecasWeyl : ℚ) : ℂ) := by
  rw [dirac_zp]
  norm_num [CFT.F4.ecasWeyl]

/-- 【F2Z-10】縮退の確認：ω = n + 3/2 で ω² − 1/4 = (n+1)(n+2) -/
theorem dirac_degeneracy (n : ℚ) : (n + 3 / 2) ^ 2 - 1 / 4 = (n + 1) * (n + 2) := by
  ring

/-- 【F2Z-11】k = 1（ω = 1/2）の項は縮退 0：(1² − 1)/4 = 0 -/
theorem dirac_k_one_zero : ((1 : ℚ) ^ 2 - 1) / 4 = 0 := by norm_num

end CFT.F2Zeta
