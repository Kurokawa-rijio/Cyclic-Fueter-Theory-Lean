/-
  別の視点からの検討で出た命題の候補のうち、この幾何の中で短く示せるもの

  どれも数値で照合してから形式化した（照合は数値計算による）。
  4·CS(c) = 3c² − c³（`CFT.L1.csFour`。四元数のモーラー＝カルタンから：`CFT.GeoRe.cs_from_maurer_cartan`）。

  (1) CS の反転と実条件の線：4CS(2 − c) = 4 − 4CS(c)（c ↦ 2 − c は四元数の共役 × ゲージ、`CFT.GeoRe.parity_gauge`）。
      線 c = 1 + iy の上で 4CS = 2 + i(3y + y³)：実部は一定で、虚部 3y + y³ は狭義単調（`cs_reflection`・
      `cs_on_line`・`im_cs_strictMono`）。線の上の点は Im CS で一つずつ番号づけられる。
  (2) YM の超ポテンシャルは CS：c_YM = 1 + f とおくと W(f) := (4/3)(CS(1 + f) − ½) = f − f³/3、W′ = 1 − f²、
      W′² = (1 − f²)²（一様 YM のポテンシャル）。H_η = β[π² + W′²]（`superpotential_from_cs`・`superpotential_deriv`）。
      平方完成 ḟ² + W′² = (ḟ − W′)² + 2ḟW′（`bogomolny_square`）から、ユークリッドの作用は
        S_E = β∫(ḟ² + W′²)dτ ≥ 2β·ΔW = (8β/3)·ΔCS，
      真空 f = −1 から f = 1 までなら ΔW = 4/3 で 8β/3 = 8π²/g²（`instanton_bound`）。等号は ḟ = W′、すなわち
      f = tanh τ（`kink_solves`）。メロン f = 0 から真空 f = 1 までの半分は 2β(W(1) − W(0)) = 4π²/g² で、
      これは BR のエントロピー S₀ = πℓ²/G（ℓ² = 4πG/g²）と同じ数（`half_instanton_equals_S0`。物理的な意味は未確認）。
  (3) 小玉型の状態（Λ ≠ 0）：拘束を Ĥ = p̂[(c² − 2c) + (Λ/3)p̂]（p̂ = ħ∂_c、p̂ を左に置く順序）とすると、
      Ψ_K = exp(4CS(c)/(ħΛ)) は (c² − 2c)Ψ_K + (Λ/3)ħ∂_cΨ_K = 0 をみたし、したがって Ĥ Ψ_K = 0（`kodama_solves`）。
      実条件の線の上で |Ψ_K| = e^{2/(ħΛ)} は一定（`kodama_modulus_on_line`）。拘束の形（とくに順序）は仮定。
  (4) 演算子の順序と跳ね返りの符号：順序 F^s p F^{1−s} の解は F^{s−1}χ（χ は s = 1 の解 e^{−ic₀η}）で、線の上で
      F = −sec²η なので Ψ_s ∝ (cos η)^m e^{−ic₀η}、m = 2(1 − s)。跳ね返りを越えて続くのは m が整数のときで、
      cos(η + π)^m = (−1)^m cos^m η（`bounce_sign`）。半周期の位相は e^{−iπc₀}(−1)^m = e^{−iπ(c₀ + m)}
      （`phase_shift_by_ordering`）。ワイル順序 s = ½（m = 1）は c₀ を 1 ずらすのと同じで、QG5c の偶奇を反転する。
  (5) 自己双対の流れはメビウス変換で一次になる：w = c/(c − 2) とおくと、dc/dη = i(c² − 2c) なら dw/dη = −2iw
      （`mobius_linearizes`）。平らな接続 c = 0, 2 が w = 0, ∞。トールマンの線では w = −e^{−2iη}
      （|w| = 1 ⟺ Re c = 1。w(0) = −1 と w′ = −2iw から：`mobius_solution`）。
  (6) k = 1 の共形平坦なずれはゲージ：ξ = sin η cos χ ∂_η + cos η sin χ ∂_χ は ℝ × S³ の共形キリング場で、
      L_ξĝ = 2σĝ、σ = cos η cos χ（成分ごとに：`ck_components`）。対応する δ = −cos η cos χ は δ̈ = −δ（段1の k = 1 の振動）
      で、物理的な自由度ではない（`k_one_is_gauge`）。
  (7) 主要な次数では枝の脱干渉がない：トレース 0 の物質では a″ = −a なので、重力子の方程式
      v″ + (n² − 1 − a″/a)v = 0 の係数は n² で、枝（ε, η₀）によらない（`graviton_branch_independent`）。
  (8) 準位の数：ε ≤ 1 の準位の数は面積 8√2/3 の古典の領域から N ≈ 8√2β/(3π) = 8√2π/g²
      （数値：β = 20 で 24、β = 80 で 96。`level_count_coupling`）。
-/
import Mathlib
import CFT.Unification.SelfDualFormulasL1

namespace CFT.Review

open Complex

/-! ### (1) CS の反転と実条件の線 -/

/-- 【1】4CS(2 − c) = 4 − 4CS(c) -/
theorem cs_reflection (c : ℂ) : CFT.L1.csFour (2 - c) = 4 - CFT.L1.csFour c := by
  unfold CFT.L1.csFour
  ring

/-- 【1】線 c = 1 + iy の上で 4CS = 2 + i(3y + y³) -/
theorem cs_on_line (y : ℝ) :
    CFT.L1.csFour (1 + (y : ℂ) * I) = 2 + ((3 * y + y ^ 3 : ℝ) : ℂ) * I := by
  unfold CFT.L1.csFour
  push_cast
  linear_combination (-(y : ℂ) ^ 3 * I) * Complex.I_sq

/-- 【1】Im 4CS = 3y + y³ は y について狭義単調 -/
theorem im_cs_strictMono : StrictMono (fun y : ℝ => 3 * y + y ^ 3) := by
  intro a b hab
  have hq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hp : 0 ≤ (b - a) * (a ^ 2 + a * b + b ^ 2) := mul_nonneg (sub_nonneg.mpr hab.le) hq
  show 3 * a + a ^ 3 < 3 * b + b ^ 3
  nlinarith [hp, hab]

/-! ### (2) 超ポテンシャルとインスタントンの下限 -/

/-- W(f) = f − f³/3 -/
noncomputable def W (f : ℝ) : ℝ := f - f ^ 3 / 3

/-- 【2】(4/3)(CS(1 + f) − ½) = W(f)（実の f で、4CS(1 + f) = 3(1 + f)² − (1 + f)³） -/
theorem superpotential_from_cs (f : ℝ) :
    4 / 3 * ((3 * (1 + f) ^ 2 - (1 + f) ^ 3) / 4 - 1 / 2) = W f := by
  unfold W
  ring

/-- 【2】W′ = 1 − f²、W′² = (1 − f²)² -/
theorem superpotential_deriv (f : ℝ) : HasDerivAt W (1 - f ^ 2) f := by
  show HasDerivAt (fun x => x - x ^ 3 / 3) (1 - f ^ 2) f
  have h := (hasDerivAt_id' f).sub ((hasDerivAt_pow 3 f).div_const 3)
  convert h using 1
  norm_num <;> ring

/-- 【2】平方完成 ḟ² + W′² = (ḟ − W′)² + 2ḟW′ -/
theorem bogomolny_square (fd Wp : ℝ) : fd ^ 2 + Wp ^ 2 = (fd - Wp) ^ 2 + 2 * fd * Wp := by ring

/-- 【2】ΔW = W(1) − W(−1) = 4/3、2β·ΔW = 8π²/g²（β = 3π²/g²） -/
theorem instanton_bound (g : ℝ) (hg : g ≠ 0) :
    W 1 - W (-1) = 4 / 3 ∧ 2 * (3 * Real.pi ^ 2 / g ^ 2) * (W 1 - W (-1)) = 8 * Real.pi ^ 2 / g ^ 2 := by
  have h : W 1 - W (-1) = 4 / 3 := by unfold W; norm_num
  refine ⟨h, ?_⟩
  rw [h]
  field_simp <;> ring

/-- 【2】キンク f = tanh τ = sinh/cosh は ḟ = 1 − f² = W′(f) をみたす -/
theorem kink_solves (τ : ℝ) :
    HasDerivAt (fun t => Real.sinh t / Real.cosh t) (1 - (Real.sinh τ / Real.cosh τ) ^ 2) τ := by
  have hc : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have h := (Real.hasDerivAt_sinh τ).div (Real.hasDerivAt_cosh τ) hc
  convert h using 1
  field_simp
  linear_combination -Real.cosh_sq_sub_sinh_sq τ

/-- 【2】半分：2β(W(1) − W(0)) = 4π²/g² = πℓ²/G（ℓ² = 4πG/g²） -/
theorem half_instanton_equals_S0 (g G : ℝ) (hg : g ≠ 0) (hG : G ≠ 0) :
    2 * (3 * Real.pi ^ 2 / g ^ 2) * (W 1 - W 0) = 4 * Real.pi ^ 2 / g ^ 2 ∧
      Real.pi * (4 * Real.pi * G / g ^ 2) / G = 4 * Real.pi ^ 2 / g ^ 2 := by
  have h : W 1 - W 0 = 2 / 3 := by unfold W; norm_num
  constructor
  · rw [h]
    field_simp <;> ring
  · field_simp <;> ring

/-! ### (3) 小玉型の状態 -/

/-- 【3】Ψ_K = exp(k·4CS(c)) の微分は exp(k·4CS)·k·(−3)(c² − 2c) -/
theorem kodama_deriv (k c : ℂ) :
    HasDerivAt (fun z => Complex.exp (k * (3 * z ^ 2 - z ^ 3)))
      (Complex.exp (k * (3 * c ^ 2 - c ^ 3)) * (k * (-3 * (c ^ 2 - 2 * c)))) c :=
  ((CFT.L1.csFour_deriv c).const_mul k).cexp

/-- 【3】ħΛk = 1 なら (c² − 2c)Ψ_K + (Λ/3)ħ Ψ_K′ = 0 -/
theorem kodama_solves (k c hbar Λ : ℂ) (hk : hbar * Λ * k = 1) :
    (c ^ 2 - 2 * c) * Complex.exp (k * (3 * c ^ 2 - c ^ 3))
      + Λ / 3 * hbar * (Complex.exp (k * (3 * c ^ 2 - c ^ 3)) * (k * (-3 * (c ^ 2 - 2 * c)))) = 0 := by
  linear_combination (-(c ^ 2 - 2 * c) * Complex.exp (k * (3 * c ^ 2 - c ^ 3))) * hk

/-- 【3】実条件の線の上で |exp(r·4CS)| = e^{2r}（r は実） -/
theorem kodama_modulus_on_line (r y : ℝ) :
    Complex.abs (Complex.exp ((r : ℂ) * CFT.L1.csFour (1 + (y : ℂ) * I))) = Real.exp (2 * r) := by
  rw [Complex.abs_exp, cs_on_line]
  congr 1
  simp [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_im]
  ring

/-! ### (4) 演算子の順序と跳ね返りの符号 -/

/-- 【4】cos(η + π)^m = (−1)^m cos^m η -/
theorem bounce_sign (m : ℕ) (η : ℝ) : Real.cos (η + Real.pi) ^ m = (-1) ^ m * Real.cos η ^ m := by
  rw [Real.cos_add_pi, neg_pow]

/-- e^{−iπ} = −1 -/
theorem exp_neg_pi_I : Complex.exp (-((Real.pi : ℂ) * I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- 【4】e^{−iπ(c₀ + m)} = e^{−iπc₀}(−1)^m -/
theorem phase_shift_by_ordering (c0 : ℂ) (m : ℕ) :
    Complex.exp (-((Real.pi : ℂ) * I) * (c0 + m)) = Complex.exp (-((Real.pi : ℂ) * I) * c0) * (-1) ^ m := by
  rw [mul_add, Complex.exp_add]
  congr 1
  rw [show -((Real.pi : ℂ) * I) * (m : ℂ) = (m : ℂ) * (-((Real.pi : ℂ) * I)) by ring,
    Complex.exp_nat_mul, exp_neg_pi_I]

/-! ### (5) メビウス変換 -/

/-- 【5】dc/dη = i(c² − 2c) なら w = c/(c − 2) は dw/dη = −2iw -/
theorem mobius_linearizes (c : ℝ → ℂ) (cp : ℂ) (η : ℝ) (hc : HasDerivAt c cp η)
    (hflow : cp = I * (c η ^ 2 - 2 * c η)) (h2 : c η - 2 ≠ 0) :
    HasDerivAt (fun t => c t / (c t - 2)) (-2 * I * (c η / (c η - 2))) η := by
  have h := hc.div (hc.sub_const 2) h2
  convert h using 1
  rw [hflow]
  field_simp <;> ring

/-- 【5】w = −e^{−2iη} は w′ = −2iw をみたし、w(0) = −1 -/
theorem mobius_solution (η : ℝ) :
    HasDerivAt (fun t : ℝ => -Complex.exp (-2 * I * t)) (-2 * I * (-Complex.exp (-2 * I * η))) η ∧
      -Complex.exp (-2 * I * ((0 : ℝ) : ℂ)) = -1 := by
  constructor
  · have h := (((hasDerivAt_id' (η : ℂ)).const_mul (-2 * I)).cexp).neg
    have h' := h.comp_ofReal
    convert h' using 1
    ring
  · simp

/-! ### (6) k = 1 はゲージ -/

/-- 【6】共形キリング場の成分：∂_η ξ^η = cos η cos χ、∂_χ ξ^χ = cos η cos χ、交差の項は打ち消し合う -/
theorem ck_components (η χ : ℝ) :
    HasDerivAt (fun e => Real.sin e * Real.cos χ) (Real.cos η * Real.cos χ) η ∧
      HasDerivAt (fun x => Real.cos η * Real.sin x) (Real.cos η * Real.cos χ) χ ∧
      HasDerivAt (fun x => Real.sin η * Real.cos x) (-(Real.sin η * Real.sin χ)) χ ∧
      HasDerivAt (fun e => Real.cos e * Real.sin χ) (-(Real.sin η * Real.sin χ)) η ∧
      Real.cos η * Real.sin χ * (2 * Real.sin χ * Real.cos χ)
        = 2 * (Real.cos η * Real.cos χ) * Real.sin χ ^ 2 := by
  refine ⟨(Real.hasDerivAt_sin η).mul_const _, (Real.hasDerivAt_sin χ).const_mul _, ?_, ?_, by ring⟩
  · have h := (Real.hasDerivAt_cos χ).const_mul (Real.sin η)
    convert h using 1
    ring
  · have h := (Real.hasDerivAt_cos η).mul_const (Real.sin χ)
    convert h using 1
    ring

/-- 【6】δ = −cos η cos χ は η について δ̈ = −δ -/
theorem k_one_is_gauge (η χ : ℝ) :
    HasDerivAt (fun e => -(Real.cos e * Real.cos χ)) (Real.sin η * Real.cos χ) η ∧
      HasDerivAt (fun e => Real.sin e * Real.cos χ) (-(-(Real.cos η * Real.cos χ))) η := by
  constructor
  · have h := ((Real.hasDerivAt_cos η).mul_const (Real.cos χ)).neg
    convert h using 1
    ring
  · have h := (Real.hasDerivAt_sin η).mul_const (Real.cos χ)
    convert h using 1
    ring

/-! ### (7)・(8) -/

/-- 【7】a″ = −a、a ≠ 0 なら n² − 1 − a″/a = n² -/
theorem graviton_branch_independent (n a app : ℝ) (ha : a ≠ 0) (h : app = -a) :
    n ^ 2 - 1 - app / a = n ^ 2 := by
  rw [h, neg_div, div_self ha]
  ring

/-- 【8】8√2β/(3π) に β = 3π²/g² を入れると 8√2π/g² -/
theorem level_count_coupling (g : ℝ) (hg : g ≠ 0) :
    8 * Real.sqrt 2 * (3 * Real.pi ^ 2 / g ^ 2) / (3 * Real.pi) = 8 * Real.sqrt 2 * Real.pi / g ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

end CFT.Review
