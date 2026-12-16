import CFT.Spherical.R2PhiHatDomination

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
  以前に確定した二レジーム構造——対角束縛レジーム
  （u ≲ 0.885、max は対角 (u,u)）と帽子束縛レジーム（u ≳ 0.89、
  max は帽子行 (u,0)）——を、本回はさらに定量化し、その組立てを
  条件付き定理として形式化する。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  スクリプト 検証記録・`検証スクリプト`）:
  - 対角値 diag(u) = (log Ω)_vv(u,u) は [0, 0.94] で**狭義単調増加**
    （差分の最小 +1.00e-04、負の差分 0）。よって対角レジームの上界は
    端点の値に帰着する：max_{u≤0.885} diag(u) = diag(0.885) = -0.199357
    （-0.199 への余裕は +0.000357 と薄い）。`diag_endpoint_bound` は
    この帰着を条件付き定理にしたもの。
  - クロスオーバー u_c ≈ 0.88717（D(u,u) = 0 の線形補間。u=0.885 で
    +0.005607、u=0.890 で -0.007304）。u_c での釣り合いは
    tanh²(u_c/√2) = -∫₀^{u_c} ΔΦ ds（`crossover_balance`）。
  - 対角支配 D(u,v) ≤ D(u,u) (v ≤ u) は u ≤ 0.885 の全 177 行で成立
    （対角と対角以外の max の差の最小 +0.000087 at u=0.010）。
    ただし D(u,·) の v 単調性は**偽**：u ∈ [0.85, 0.885] の 8 行で
    D は v ≈ 0.005 付近でわずかに下がる（最大 -1.03e-03）。機構は
    「谷」：u=0.885 行では D は v≈0.4 で -0.0348 まで下がってから
    対角で +0.0056 に戻る。単調性ではなく max の主張が正しい形。
  - T6 対 T4+T3 の比較（net = Δ∫T6 + Δ∫T4 + Δ∫T3）：
    u=0.6 では net ≥ 0 のまま（dT6 max +0.1495 at v=0.6、T6 が支配）。
    u=0.8 では net は v* ≈ 0.502 で 0 を下回る（dT6 max +0.1011 at
    v=0.46 の後、dT4 は -0.1086 まで減衰）が、tanh²（v=0.8 で 0.2623）
    が D を正に保つ。u=0.885 では net は v=0.01 から負で、D は
    中間で負だが tanh² が対角で +0.0056 に引き戻す。残項
    Δ∫(T1+T2+T5) は -0.0025（u=0.6）〜 -0.0342（u=0.94）と小さく、
    分解 D - tanh² = net + rest は 1e-04 の精度で閉じる。
    `integral_sub_three` は net の三項への分割の核。
  - 帽子レジームでの対角の位置：diag(0.94) = -0.168485 に対し
    hat(0.94) = -0.008868。対角は帽子より十分低く、束縛は帽子行。
  - tanh²(v/√2) の v 単調性（`tanh_sq_mono_scaled`）は、D を対角へ
    引き戻す項の解析的入力である。

  残る葉（PHI-0.94-d、OPEN）: 二レジーム評価の証明——対角支配
  D(u,v) ≤ D(u,u) と対角値の単調増加 diag(u₁) ≤ diag(u₂) (u₁ ≤ u₂)
  の解析的制御。解の v プロファイルの解析的制御が要る。本モジュール
  は組立て（`two_regime_concavity`）とその入力の形を条件付きで固定
  するもので、7c の Lean 証明ではない。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiTwoRegime

/-- (A1) tanh の exp 表示: tanh x = 1 - 2/(exp x ^ 2 + 1)。
    sinh/cosh の exp 表示と exp(-x) = (exp x)⁻¹ から。 -/
theorem tanh_eq_one_sub {x : ℝ} :
    Real.tanh x = 1 - 2 / (Real.exp x ^ 2 + 1) := by
  have hA : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- (A2) x ≥ 0 なら tanh x ≥ 0（exp 表示から：exp x ≥ 1）。 -/
theorem tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [tanh_eq_one_sub]
  have hE : (1:ℝ) ≤ Real.exp x ^ 2 := by
    have h1 : (1:ℝ) ≤ Real.exp x := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hx
    nlinarith [Real.exp_pos x]
  have h2 : 2 / (Real.exp x ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [hE]
  linarith

/-- (A3) tanh は [0, ∞) で単調非減少（exp 表示から：exp(2x) の単調性）。 -/
theorem tanh_mono_on_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.tanh x ≤ Real.tanh y := by
  rw [tanh_eq_one_sub, tanh_eq_one_sub]
  have h2x : Real.exp x ^ 2 ≤ Real.exp y ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos x).le (Real.exp_le_exp.mpr hxy) 2
  have hdiv : 2 / (Real.exp y ^ 2 + 1) ≤ 2 / (Real.exp x ^ 2 + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- (A4) tanh² も [0, ∞) で単調非減少（非負関数の二乗）。 -/
theorem tanh_sq_mono_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.tanh x ^ 2 ≤ Real.tanh y ^ 2 := by
  have hx0 := tanh_nonneg_of_nonneg hx
  have hy0 : 0 ≤ Real.tanh y := tanh_nonneg_of_nonneg (le_trans hx hxy)
  have hle := tanh_mono_on_nonneg hx hxy
  exact sq_le_sq' (by linarith) hle

/-- (A5) スケール版：0 ≤ v ≤ u なら tanh²(v/√2) ≤ tanh²(u/√2)。
    D を対角へ引き戻す項の解析的入力。 -/
theorem tanh_sq_mono_scaled {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    Real.tanh (v / Real.sqrt 2) ^ 2 ≤ Real.tanh (u / Real.sqrt 2) ^ 2 := by
  have hs : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  apply tanh_sq_mono_of_nonneg
  · exact div_nonneg hv hs.le
  · exact div_le_div_of_nonneg_right hvu hs.le

/-- (B) 対角支配の D への帰着：D(u,v) ≤ D(u,u) ならば q(u,v) ≤ q(u,u)。
    D(u,v) := q(u,v) - q(u,0)。 -/
theorem q_le_diag_of_D_le {q : ℝ → ℝ → ℝ} {u v : ℝ}
    (hD : q u v - q u 0 ≤ q u u - q u 0) : q u v ≤ q u u := by
  linarith

/-- (C) 対角値の端点への帰着：diag が単調なら、対角レジームの上界は
    端点 uc での値で決まる。数値診断では diag は [0, 0.94] で狭義単調
    増加し、max_{u≤0.885} diag(u) = diag(0.885) = -0.199357。 -/
theorem diag_endpoint_bound {q : ℝ → ℝ → ℝ} {uc : ℝ}
    (hmono : ∀ u1 u2 : ℝ, 0 < u1 → u1 ≤ u2 → q u1 u1 ≤ q u2 u2)
    (hend : q uc uc ≤ -199 / 1000) :
    ∀ u ∈ Set.Ioc 0 uc, q u u ≤ -199 / 1000 := by
  intro u hu
  exact le_trans (hmono u uc hu.1 hu.2) hend

/-- (D) 二レジーム組立て：対角支配＋対角上界（u ≤ uc）と帽子支配＋帽子
    の負値性（uc ≤ u < u*）があれば、(log Ω)_vv ≤ 0 が [0, u*)² の
    三角形 0 < u < u*、0 ≤ v ≤ u で成り立つ。条件付きの組立てであり、
    対角支配・対角上界・帽子支配の三つの入力は別葉（数値診断では
    uc ≈ 0.887、対角上界 -0.199、帽子は u* ≈ 0.9422 まで負）。 -/
theorem two_regime_concavity {q : ℝ → ℝ → ℝ} {uc uStar : ℝ}
    (huc : 0 < uc) (hucStar : uc < uStar)
    (hdiagDom : ∀ u ∈ Set.Ioc 0 uc, ∀ v ∈ Set.Icc 0 u, q u v ≤ q u u)
    (hdiagBnd : ∀ u ∈ Set.Ioc 0 uc, q u u ≤ -199 / 1000)
    (hhatDom : ∀ u ∈ Set.Ico uc uStar, ∀ v ∈ Set.Icc 0 u, q u v ≤ q u 0)
    (hhatNeg : ∀ u ∈ Set.Ioo 0 uStar, q u 0 < 0) :
    ∀ u ∈ Set.Ioo 0 uStar, ∀ v ∈ Set.Icc 0 u, q u v ≤ 0 := by
  intro u hu v hv
  rcases le_or_lt u uc with hle | hgt
  · have h1 : q u v ≤ q u u := hdiagDom u ⟨hu.1, hle⟩ v hv
    have h2 : q u u ≤ -199 / 1000 := hdiagBnd u ⟨hu.1, hle⟩
    linarith
  · have h1 : q u v ≤ q u 0 := hhatDom u ⟨le_of_lt hgt, hu.2⟩ v hv
    have h2 : q u 0 < 0 := hhatNeg u hu
    linarith

/-- (E) クロスオーバーの釣り合い：対角で D = 0（q(u,u) = q(u,0)）ならば
    ∫₀^u ΔΦ ds = -tanh²(u/√2)。数値診断では u_c ≈ 0.88717 でこの
    釣り合いが起きる。`R2PhiHatDomination.logOm_vv_diff` の対角版。 -/
theorem crossover_balance {PhiV Phi0 : ℝ → ℝ} {u qv qv0 : ℝ}
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepV : qv = -(1 / (Real.cosh (u / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s)
    (hD : qv - qv0 = 0) :
    ∫ s in (0:ℝ)..u, (PhiV s - Phi0 s)
      = -Real.tanh (u / Real.sqrt 2) ^ 2 := by
  have hdiff := CFT.R2PhiHatDomination.logOm_vv_diff hV h0 hrepV hrep0
  rw [hD] at hdiff
  linarith

/-- (F) net の三項分割：∫₀^u Δ(T6+T4+T3) ds = Δ∫T6 + Δ∫T4 + Δ∫T3。
    数値診断の net（T6 対 T4+T3 の比較）の積分核。 -/
theorem integral_sub_three {f1 f2 f3 g1 g2 g3 : ℝ → ℝ} {u : ℝ}
    (h1 : IntervalIntegrable (fun s => f1 s - g1 s) MeasureTheory.volume 0 u)
    (h2 : IntervalIntegrable (fun s => f2 s - g2 s) MeasureTheory.volume 0 u)
    (h3 : IntervalIntegrable (fun s => f3 s - g3 s) MeasureTheory.volume 0 u) :
    ∫ s in (0:ℝ)..u, ((f1 s + f2 s + f3 s) - (g1 s + g2 s + g3 s))
      = (∫ s in (0:ℝ)..u, (f1 s - g1 s))
        + (∫ s in (0:ℝ)..u, (f2 s - g2 s))
        + (∫ s in (0:ℝ)..u, (f3 s - g3 s)) := by
  have heq : (fun s => (f1 s + f2 s + f3 s) - (g1 s + g2 s + g3 s))
      = (fun s => (f1 s - g1 s) + (f2 s - g2 s) + (f3 s - g3 s)) := by
    funext s
    ring
  rw [heq]
  have h12 : IntervalIntegrable
      (fun s => (f1 s - g1 s) + (f2 s - g2 s)) MeasureTheory.volume 0 u :=
    h1.add h2
  rw [intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2]

end CFT.R2PhiTwoRegime
