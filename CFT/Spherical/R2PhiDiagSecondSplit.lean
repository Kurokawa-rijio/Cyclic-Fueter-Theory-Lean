import CFT.Spherical.R2PhiDiagPrimeSplit

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
   diag' は項1（閉形式）+ Φ(u,u) + ∫₀^u ∂_vΦ ds に分解され、
  接線率 -D' = hat' - diag' は [0.87, 0.885] で 2.3171〜2.5434 と
  s = 2.4 に 0.083 届かないことが分かった。本回は二階微分 D'' の
  制御により平均率を認定する（d2b1b）と、diag' の分離
  I' ≥ 0 / I' ≥ -0.5 を定量化する（d3a）。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録。閉形式の部分のみ
  mpmath 50桁区間演算で裏づけ）:
  - diag'' の項別分解：
      diag'' = term1' + (∂_uΦ + ∂_vΦ)(u,u) + ∂_vΦ(u,u) + ∫₀^u ∂_v²Φ ds、
      term1'(u) = (1 - 2 sinh²θ)/cosh⁴θ = sech²θ(1 - 3 tanh²θ)、
      θ = u/√2。格子上で二階中心差分との残差は最大 6.89e-04
      （u = 0.05〜0.94）。
  - hat''(u) = (1 + 7 sin²θ + 2 sin⁴θ)/cos⁶θ（sympy 照合：全項正）。
    区間値（50桁）:
    hat''(0.87) ∈ [11.977044128015471358, 11.97704412801551932]、
    hat''(0.885) ∈ [12.829997735204415221, 12.829997735204466736]、
    hat''(u_c ≈ 0.88718) ∈ [12.959736706058627931, 12.959736706058681222]。
  - D'' = diag'' - hat'' は [0.87, 0.885] で -15.544〜-14.641 と
    強く負（diag'' ≈ -2.66〜-2.71、hat'' ≈ 11.98〜12.83）。
    すなわち -D' は [0.87, 0.885] で単調増加（格子上の逐次差は
    すべて +0.0739 以上）。D'' は小さい u では正（u = 0.2 で +1.98）
    で 0.2〜0.4 の間で負に転じる。
  - 平均率：(D(0.87) - D(0.885))/0.015 = 2.4288 ≥ 2.4（余裕 +0.0288）。
    [u, 0.885] 上の平均率は u = 0.87 で最小 2.4288、0.875 で 2.4663、
    0.88 で 2.5044。端点 D(0.885) = +0.005607 ≥ 2.4·(u_c - 0.885)
    = 0.005256（余裕 +0.000351、と同じ）。組立て
    `linear_lower_of_mean_rate` により D(u) ≥ 2.4·(u_c - u) が
    [0.87, 0.885] で従う（平均率の仮定を Φ 側の診断値が満たす）。
  - d3a：I'(u) = Φ(u,u) + ∫₀^u ∂_vΦ ds は [0, 0.915] で正
    （格子最小 +0.0104 at u = 0.915）、零点は u ≈ 0.91869（線形補間、
     ≈0.915 を精密化）。[0.915, 0.94] では最小 -0.0608
    （u = 0.94）で I' ≥ -0.5 は余裕 0.4392。項1 の [0.915, 0.94]
    での下界は区間値で認定：term1(0.915) ∈ [0.54418641…, 0.54418641…]、
    term1(0.94) ∈ [0.54428938…, 0.54428938…]、極大点
    u* = √2·artanh(1/√3) ≈ 0.93122986 で term1(u*) ∈ [0.54433105…, …]。
    すなわち term1 ≥ 0.5441（term1' の符号は tanh²θ < 1/3 と同値）。
    よって diag' ≥ 0.5441 - 0.0608 = 0.4833（格子 diag' の最小 +0.4836 と整合）。
  - 回帰：値（hat'(u_c) の区間、項1(0.87)・項1(0.885) の区間、
    D(0.885) = +0.005607、min diag' = +0.0250 at u = 0.005）と完全一致。
    注：u = 0.8825 の行は idx の丸めで u = 0.88 と重複する人工物で、
    平均率の評価には on-grid の u = 0.87・0.875・0.88 を用いた。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2b1b — 平均率・D'' の制御。状態：PROVED（条件付き。
    hat''・term1' の閉形式と正値性、`diag''_split_conditional`、
    平均率の組立て `linear_lower_of_mean_rate` を Lean 化。
    条件は Φ 側の数値上界（D'' ≤ -14、平均率 ≥ 2.4）で、
    格子診断としては満たされているが実際の解に対する認定は残る。
    残りの認定は新葉 d2b1b1）。
  - PHI-0.94-d2b1b1 — Φ'' の制御による D'' の認定上界。状態：OPEN（新葉）。
  - PHI-0.94-d3a — diag' の分離 I' ≥ 0 / I' ≥ -0.5。状態：PROVED（条件付き。
    分離の組立て `diag'_pos_of_split`・`diag'_pos_of_split_tail` と
    term1' の符号条件を Lean 化。条件は Φ 側の I' の符号で、
    格子診断としては満たされているが実際の解に対する認定は残る。
    残りの認定は新葉 d3a1）。
  - PHI-0.94-d3a1 — I' ≥ 0（u ≤ 0.915）の Φ プロファイル側の認定。
    状態：OPEN（新葉）。
  - PHI-0.94-d2b1（親）— 状態：OPEN（平均率の機構は条件付きで閉じた）。
  - PHI-0.94-d3（親）— 状態：OPEN（分離は条件付きで閉じた）。
  - PHI-0.94-d4 — 定量値。状態：DIAGNOSTIC（本回の値を追加）。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiDiagSecondSplit

/-- (A) 帽子の二階微分の θ 値公式：hat' の θ 関数
    h(θ) = sinθ(1 + sin²θ)/cos⁵θ の商法則の分子形は
    (1 + 7 sin²θ + 2 sin⁴θ)/cos⁶θ になる。分子の恒等式は
    cos²(1 + 3 sin²) + 5 sin²(1 + sin²) = 1 + 7 sin² + 2 sin⁴
    （sin² + cos² = 1 を使う）。 -/
theorem hat_second_deriv_value {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (Real.cos θ * (1 + 3 * Real.sin θ ^ 2) * Real.cos θ ^ 5
      + 5 * (Real.sin θ * (1 + Real.sin θ ^ 2)) * Real.sin θ * Real.cos θ ^ 4)
      / Real.cos θ ^ 10
      = (1 + 7 * Real.sin θ ^ 2 + 2 * Real.sin θ ^ 4) / Real.cos θ ^ 6 := by
  rw [div_eq_div_iff (pow_ne_zero 10 hcos) (pow_ne_zero 6 hcos)]
  linear_combination
    ((1 + 3 * Real.sin θ ^ 2) * Real.cos θ ^ 10) * Real.sin_sq_add_cos_sq θ

/-- (B) 帽子の二階微分の正値性：分子は 1 + 7 sin² + 2 sin⁴ > 0、
    分母は cos⁶ > 0。すなわち hat' は θ ∈ (0, π/2) で狭義単調増加。 -/
theorem hat_second_deriv_pos {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    0 < (1 + 7 * Real.sin θ ^ 2 + 2 * Real.sin θ ^ 4) / Real.cos θ ^ 6 := by
  have hc2 : (0:ℝ) < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
  have hc6 : (0:ℝ) < Real.cos θ ^ 6 := by
    rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul]
    exact pow_pos hc2 3
  have hnum : (0:ℝ) < 1 + 7 * Real.sin θ ^ 2 + 2 * Real.sin θ ^ 4 := by
    have h2 := sq_nonneg (Real.sin θ)
    have h4 := sq_nonneg (Real.sin θ ^ 2)
    nlinarith
  exact div_pos hnum hc6

/-- (C) 項1 の二階微分の θ 値公式：d/dθ[√2 sinhθ/cosh³θ] の
    商法則の分子形は √2(1 - 2 sinh²θ)/cosh⁴θ になる。
    cosh² - 3 sinh² = 1 - 2 sinh²（cosh² - sinh² = 1 を使う）。 -/
theorem term1_second_deriv_value {θ : ℝ} (hcosh : Real.cosh θ ≠ 0) :
    (Real.cosh θ ^ 2 * (Real.cosh θ ^ 2 - 3 * Real.sinh θ ^ 2))
      / Real.cosh θ ^ 6
      = (1 - 2 * Real.sinh θ ^ 2) / Real.cosh θ ^ 4 := by
  rw [div_eq_div_iff (pow_ne_zero 6 hcosh) (pow_ne_zero 4 hcosh)]
  linear_combination
    (Real.cosh θ ^ 6) * Real.cosh_sq_sub_sinh_sq θ

/-- (D1) 項1 の θ 微分：θ ↦ √2·sinhθ/cosh³θ の HasDerivAt。
    微分値は √2(1 - 2 sinh²θ)/cosh⁴θ。 -/
theorem term1_theta_hasDerivAt {θ : ℝ} :
    HasDerivAt (fun t => Real.sqrt 2 * (Real.sinh t / Real.cosh t ^ 3))
      (Real.sqrt 2 * (1 - 2 * Real.sinh θ ^ 2) / Real.cosh θ ^ 4) θ := by
  have hSinh : HasDerivAt Real.sinh (Real.cosh θ) θ := Real.hasDerivAt_sinh θ
  have hCosh : HasDerivAt Real.cosh (Real.sinh θ) θ := Real.hasDerivAt_cosh θ
  have hCosh3 : HasDerivAt (fun t : ℝ => Real.cosh t ^ 3)
      (3 * Real.cosh θ ^ 2 * Real.sinh θ) θ := hCosh.pow 3
  have hc3 : Real.cosh θ ^ 3 ≠ 0 := pow_ne_zero 3 (Real.cosh_pos θ).ne'
  have hDiv := hSinh.div hCosh3 hc3
  have hMul := hDiv.const_mul (Real.sqrt 2)
  refine hMul.congr_deriv ?_
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  field_simp
  linear_combination
    (Real.sqrt 2 * Real.cosh θ ^ 6) * Real.cosh_sq_sub_sinh_sq θ

/-- (D2) 項1 の u 微分：u ↦ √2·sinh(u/√2)/cosh(u/√2)³ の HasDerivAt。
    微分値は (1 - 2 sinh²(u/√2))/cosh⁴(u/√2) = sech²θ(1 - 3 tanh²θ)。
    θ 微分に鎖則の因子 1/√2 を掛け、√2·(1/√2) = 1 で消す。 -/
theorem term1_hasDerivAt {u : ℝ} :
    HasDerivAt (fun t => Real.sqrt 2 * (Real.sinh (t / Real.sqrt 2)
        / Real.cosh (t / Real.sqrt 2) ^ 3))
      ((1 - 2 * Real.sinh (u / Real.sqrt 2) ^ 2)
        / Real.cosh (u / Real.sqrt 2) ^ 4) u := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := hsqrt.ne'
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) u :=
    (hasDerivAt_id u).div_const _
  have h := (term1_theta_hasDerivAt (θ := u / Real.sqrt 2)).comp u h1
  refine h.congr_deriv ?_
  rw [show (Real.sqrt 2 * (1 - 2 * Real.sinh (u / Real.sqrt 2) ^ 2)
        / Real.cosh (u / Real.sqrt 2) ^ 4) * (1 / Real.sqrt 2)
      = ((1 - 2 * Real.sinh (u / Real.sqrt 2) ^ 2)
        / Real.cosh (u / Real.sqrt 2) ^ 4)
        * (Real.sqrt 2 * (1 / Real.sqrt 2)) by ring,
    mul_one_div_cancel hs, mul_one]

/-- (E1) 項1 の二階微分の正値性：tanh²θ < 1/3 なら term1' > 0。
    tanh² = sinh²/cosh² < 1/3 と cosh² = 1 + sinh² から 2 sinh² < 1。 -/
theorem term1_second_deriv_pos_of_tanh_sq_lt {θ : ℝ}
    (ht : Real.tanh θ ^ 2 < 1 / 3) :
    0 < (1 - 2 * Real.sinh θ ^ 2) / Real.cosh θ ^ 4 := by
  have hc2 : (0:ℝ) < Real.cosh θ ^ 2 := sq_pos_of_pos (Real.cosh_pos θ)
  have hcs : Real.cosh θ ^ 2 = Real.sinh θ ^ 2 + 1 := by
    have h := Real.cosh_sq_sub_sinh_sq θ
    linarith
  have htanh : Real.tanh θ ^ 2 = Real.sinh θ ^ 2 / Real.cosh θ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  rw [htanh, div_lt_iff₀ hc2] at ht
  have h1 : (0:ℝ) < 1 - 2 * Real.sinh θ ^ 2 := by linarith
  have hc4 : (0:ℝ) < Real.cosh θ ^ 4 := pow_pos (Real.cosh_pos θ) 4
  exact div_pos h1 hc4

/-- (E2) 項1 の二階微分の負値性：tanh²θ > 1/3 なら term1' < 0。
    極大点 u* = √2·artanh(1/√3) の後で項1 は減少する。 -/
theorem term1_second_deriv_neg_of_tanh_sq_gt {θ : ℝ}
    (ht : 1 / 3 < Real.tanh θ ^ 2) :
    (1 - 2 * Real.sinh θ ^ 2) / Real.cosh θ ^ 4 < 0 := by
  have hc2 : (0:ℝ) < Real.cosh θ ^ 2 := sq_pos_of_pos (Real.cosh_pos θ)
  have hcs : Real.cosh θ ^ 2 = Real.sinh θ ^ 2 + 1 := by
    have h := Real.cosh_sq_sub_sinh_sq θ
    linarith
  have htanh : Real.tanh θ ^ 2 = Real.sinh θ ^ 2 / Real.cosh θ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  rw [htanh, lt_div_iff₀ hc2] at ht
  have h1 : (1:ℝ) - 2 * Real.sinh θ ^ 2 < 0 := by linarith
  have hc4 : (0:ℝ) < Real.cosh θ ^ 4 := pow_pos (Real.cosh_pos θ) 4
  exact div_neg_of_neg_of_pos h1 hc4

/-- (F) diag'' の項別分解（条件付き）：Φ の対角と積分の Leibniz 微分を
    仮定として、diag' の微分は term1' + (∂_uΦ + ∂_vΦ)(u,u)
    + ∂_vΦ(u,u) + ∫₀^u ∂_v²Φ ds になる。Leibniz 則そのものは
    実際の解の Φ プロファイルの正則性を要するため仮定として分離する。 -/
theorem diag_second_deriv_split_conditional
    {Phi Phi_u Phi_v Phi_vv : ℝ → ℝ → ℝ} {u : ℝ}
    (hPhi_diag : HasDerivAt (fun t => Phi t t) (Phi_u u u + Phi_v u u) u)
    (hint : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, Phi_v s t)
      (Phi_v u u + ∫ s in (0:ℝ)..u, Phi_vv s u) u) :
    HasDerivAt (fun t => Real.sqrt 2 * (Real.sinh (t / Real.sqrt 2)
        / Real.cosh (t / Real.sqrt 2) ^ 3) + Phi t t
        + ∫ s in (0:ℝ)..t, Phi_v s t)
      ((1 - 2 * Real.sinh (u / Real.sqrt 2) ^ 2)
        / Real.cosh (u / Real.sqrt 2) ^ 4
        + (Phi_u u u + Phi_v u u)
        + (Phi_v u u + ∫ s in (0:ℝ)..u, Phi_vv s u)) u :=
  (term1_hasDerivAt (u := u).add hPhi_diag).add hint

/-- (J) 平均率からの線形下界の組立て：端点 b での線形下界と
    [a, b] 上の平均率 s があれば、D(a) ≥ s·(u_c - a) が従う。
    -D' の平均が s 以上であることは Φ 側の診断値が与える。 -/
theorem linear_lower_of_mean_rate {D : ℝ → ℝ} {a b uc s : ℝ}
    (hend : D b ≥ s * (uc - b)) (hmean : D a - D b ≥ s * (b - a)) :
    D a ≥ s * (uc - a) := by linarith

/-- (K1) d3a の分離（頭部レジーム）：diag' = term1 + I' で、
    term1 > 0 かつ I' ≥ 0 なら diag' > 0。 -/
theorem diag'_pos_of_split {d t i : ℝ} (hsum : d = t + i)
    (ht : 0 < t) (hi : 0 ≤ i) : 0 < d := by linarith

/-- (K2) d3a の分離（尾部レジーム）：diag' = term1 + I' で、
    term1 > 0.5 かつ I' ≥ -0.5 なら diag' > 0。
    実際は term1 ≥ 0.5441、I' ≥ -0.0608（格子診断）。 -/
theorem diag'_pos_of_split_tail {d t i : ℝ} (hsum : d = t + i)
    (ht : 0.5 < t) (hi : -0.5 ≤ i) : 0 < d := by linarith

end CFT.R2PhiDiagSecondSplit
