import CFT.Spherical.R2PhiDiagSplit

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
   d2b は d2b1（境界レジーム：D(u,u) の線形接近率）と
  d2b2（内側レジーム：一様比上界）に分離された。本回は d2b1 と
  d3（対角単調性）の解析的制御に要る diag'(u) を項別に分解する。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録。閉形式の部分のみ
  mpmath 50桁区間演算で裏づけ）:
  - diag(u) = -sech²(u/√2) + ∫₀^u Φ(s,u) ds より
      diag'(u) = √2·sech²(u/√2)·tanh(u/√2)   （項1：閉形式）
               + Φ(u,u)                        （項2：対角 Φ）
               + ∫₀^u ∂_vΦ(s,u) ds            （項3：v 微分の累積）。
    格子上で三項の和は中心差分の diag' と残差 ~1e-04 で一致する
    （u = 0.2〜0.94 の 8 点）。Leibniz 則
    d/du ∫₀^u Φ(s,u) ds = Φ(u,u) + ∫₀^u ∂_vΦ ds も残差 ~4e-05 で
    確認した。表現式 diag = -sech² + ∫Φ の残差は最大 2.42e-04。
  - u = 0.885 での内訳：diag' ≈ +0.6375 = 0.5431（項1）+ 0.5089（項2）
    - 0.4146（項3）。Φ 側は項2・項3 が相殺し、正味 I' = +0.0943 と
    小さい。I' は u ≈ 0.915 で符号を変える（0.94 では -0.0608）。
    すなわち diag' の制御は I' = Φ(u,u) + ∫₀^u ∂_vΦ ds の制御に
    帰着し、項1 は閉形式で与えられる。
  - 閉形式の区間値（50桁）:
    hat'(0.87) ∈ [2.9949678032583526566, 2.9949678032583637588]、
    hat'(0.885) ∈ [3.1809355354899344626, 3.1809355354899468971]、
    hat'(u_c ≈ 0.88718) ∈ [3.209046071032668479, 3.2090460710326809135]
    （5回の 3.2092 を精密化）、
    項1(0.87) ∈ [0.54222369234086553735, 0.54222369234086698064]、
    項1(0.885) ∈ [0.54313888086166073332, 0.54313888086166206559]
    （項1 は [0.87, 0.885] で単調増加：d/dθ = sech²(1-3tanh²) > 0、
    tanh²(0.885/√2) ≈ 0.3082 < 1/3、sympy 照合）。
  - d2b1 への帰結（診断）：-D' = hat' - diag' は [0.87, 0.885] で
    2.3171〜2.5434（hat' は区間、diag' は格子）。接線率だけでは
    s = 2.4 に 0.083 届かない——D' の絶対値は u_c へ向けて増大する
    ため、s = 2.4 の認定には平均率（D'' の制御）が要る。新しい葉
    d2b1b（平均率・D'' の制御）を開く。
  - d3 への帰結（診断）：min diag' = +0.0250（u = 0.005、[0, 0.94]）。
    diag' = 項1 + I' で、I' > 0（u < 0.915）、|I'| < 0.061 に対し
    項1 > 0.54（u ∈ [0.915, 0.94]）なので、d3 の解析的目標は
    I' ≥ 0（u ≤ 0.915）と I' ≥ -0.5（u ≥ 0.915）に分離される。
    小さい u では diag' ≈ 4u（u = 0.05 で +0.1991、項1 ≈ u、I' ≈ 3u）。
  - 回帰：値（A(0.885,0)、hat(0.885)、diag(0.885) = -0.199357、
    D(0.885,0.885) = +0.005607、s = 2.4455・2.5214・2.5601）と完全一致。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2b1a — diag' の項別分解。状態：PROVED（条件付き。
    `diag'_split_conditional`：Leibniz 則の微分を仮定として
    diag' = sech 項の微分 + Φ(u,u) + ∫₀^u ∂_vΦ ds）。
  - PHI-0.94-d2b1b — 平均率・D'' の制御。状態：OPEN（新葉。
    接線率 2.3171 では s = 2.4 に届かないため、-D' の平均の制御が要る）。
  - PHI-0.94-d3a — diag' の分離 I' ≥ 0 / I' ≥ -0.5。状態：OPEN（新葉。
    項1 の閉形式下界と I' の制御に分離）。
  - PHI-0.94-d2b1（親）— 状態：OPEN（定量化済み＋分解済み）。
  - PHI-0.94-d3（親）— 状態：OPEN（分離済み）。
  - PHI-0.94-d4 — 定量値。状態：DIAGNOSTIC（本回の値を追加）。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiDiagPrimeSplit

/-- (A) sech 項の微分値の閉形式：
    √2·sech²θ·tanhθ = √2·sinhθ/cosh³θ。 -/
theorem sech_term_eq_sinh_div {θ : ℝ} :
    Real.sqrt 2 * (Real.cosh θ)⁻¹ ^ 2 * Real.tanh θ
      = Real.sqrt 2 * Real.sinh θ / Real.cosh θ ^ 3 := by
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have h3 : Real.cosh θ ^ 3 ≠ 0 := pow_ne_zero 3 hc
  rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff h3]
  rw [inv_pow]
  rw [show Real.cosh θ ^ 3 = Real.cosh θ ^ 2 * Real.cosh θ by rw [pow_succ]]
  field_simp

/-- (B) 帽子関数の θ 微分の商法則の分子形：
    d/dθ[sin²θ/cos⁴θ] = (2 sinθ/cos³θ)·(1 + 2 tan²θ)。
    左辺は商法則の分子を cos⁸θ で割った形である。 -/
theorem hat_deriv_value_formula {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (2 * Real.sin θ * Real.cos θ * Real.cos θ ^ 4
      + Real.sin θ ^ 2 * (4 * Real.sin θ * Real.cos θ ^ 3)) / Real.cos θ ^ 8
      = (2 * Real.sin θ / Real.cos θ ^ 3)
        * (1 + 2 * (Real.sin θ / Real.cos θ) ^ 2) := by
  field_simp
  ring

/-- (C) 帽子微分値の正値性：θ ∈ (0, π/2) で hat' の閉形式は正。
    すなわち hat はその区間で狭義単調増加である（微分値の形で）。 -/
theorem hat_deriv_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    0 < (2 * Real.sin θ / Real.cos θ ^ 3)
      * (1 + 2 * (Real.sin θ / Real.cos θ) ^ 2) := by
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩
  positivity

/-- (D) sech 項の微分：u ↦ -sech²(u/√2) の HasDerivAt。
    微分値は √2·sinh(u/√2)/cosh(u/√2)³（(A) の閉形式）。 -/
theorem sech_term_hasDerivAt {u : ℝ} :
    HasDerivAt (fun t => -((Real.cosh (t / Real.sqrt 2)) ^ 2)⁻¹)
      (Real.sqrt 2 * Real.sinh (u / Real.sqrt 2)
        / Real.cosh (u / Real.sqrt 2) ^ 3) u := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) u :=
    (hasDerivAt_id u).div_const _
  have h2 : HasDerivAt (fun t : ℝ => Real.cosh (t / Real.sqrt 2))
      (Real.sinh (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u :=
    (Real.hasDerivAt_cosh _).comp u h1
  have h3 : HasDerivAt (fun t : ℝ => (Real.cosh (t / Real.sqrt 2)) ^ 2)
      (2 * Real.cosh (u / Real.sqrt 2) ^ (2 - 1)
        * (Real.sinh (u / Real.sqrt 2) * (1 / Real.sqrt 2))) u :=
    h2.pow 2
  have hcosh2 : (Real.cosh (u / Real.sqrt 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.cosh_pos _).ne'
  have h4 : HasDerivAt (fun t : ℝ => ((Real.cosh (t / Real.sqrt 2)) ^ 2)⁻¹)
      (-(2 * Real.cosh (u / Real.sqrt 2) ^ (2 - 1)
        * (Real.sinh (u / Real.sqrt 2) * (1 / Real.sqrt 2)))
        / ((Real.cosh (u / Real.sqrt 2)) ^ 2) ^ 2) u :=
    h3.inv hcosh2
  have h5 : HasDerivAt (fun t : ℝ => -((Real.cosh (t / Real.sqrt 2)) ^ 2)⁻¹)
      (-(-(2 * Real.cosh (u / Real.sqrt 2) ^ (2 - 1)
        * (Real.sinh (u / Real.sqrt 2) * (1 / Real.sqrt 2)))
        / ((Real.cosh (u / Real.sqrt 2)) ^ 2) ^ 2)) u :=
    h4.neg
  refine h5.congr_deriv ?_
  have hc : Real.cosh (u / Real.sqrt 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hs : Real.sqrt 2 ≠ 0 := hsqrt.ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Nat.reduceSub, pow_one]
  field_simp
  linear_combination
    (-(Real.sinh (u / Real.sqrt 2) * Real.cosh (u / Real.sqrt 2) ^ 4)) * h2sq

/-- (E) √2 の因子：hat'(u) の u 微分形と θ 微分形の換算。
    (1/√2)·(2X) = √2·X（X は (B) の括弧の中身）。 -/
theorem sqrt2_mul_eq {X : ℝ} :
    Real.sqrt 2 * X = (1 / Real.sqrt 2) * (2 * X) := by
  have hs : Real.sqrt 2 ≠ 0 :=
    (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2)).ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination X * h2sq

/-- (F) diag' の項別分解（条件付き）：Leibniz 則の微分を仮定として、
    diag の微分は sech 項の微分と Φ 項の微分の和になる。
    Leibniz 則そのもの（積分のパラメータ微分）は実際の解の
    Φ プロファイルの正則性を要するため、ここでは仮定として分離する。 -/
theorem diag'_split_conditional {diag : ℝ → ℝ} {Phi Phi_v : ℝ → ℝ → ℝ} {u : ℝ}
    (hrep : ∀ t, diag t = -((Real.cosh (t / Real.sqrt 2)) ^ 2)⁻¹
      + ∫ s in (0:ℝ)..t, Phi s t)
    (hint : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, Phi s t)
      (Phi u u + ∫ s in (0:ℝ)..u, Phi_v s u) u) :
    HasDerivAt diag (Real.sqrt 2 * Real.sinh (u / Real.sqrt 2)
      / Real.cosh (u / Real.sqrt 2) ^ 3
      + (Phi u u + ∫ s in (0:ℝ)..u, Phi_v s u)) u := by
  have hfun : diag = fun t => -((Real.cosh (t / Real.sqrt 2)) ^ 2)⁻¹
      + ∫ s in (0:ℝ)..t, Phi s t := funext hrep
  rw [hfun]
  exact (sech_term_hasDerivAt (u := u)).add hint

end CFT.R2PhiDiagPrimeSplit
