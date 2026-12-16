import CFT.Spherical.R2SvFar6b4

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4a
  :
  Φ ≥ 0 の認定——0.83 を閉じる残る段。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、S_v ≥ 0 の自己完結照合（b@0.83）の
  Omlo 側の残り。NegInt = ∫₀^u (−Φ)⁺ ds（Φ = ∂_u (log Ω)_vv）
  を 0 にするには Φ ≥ 0 の認定が要る。6b4（11回）で F7 不動点
  （+0.0590）と NegInt = 0 の組み合わせで b@0.83 は SV +0.0092 と
  通ることが確認済みで、Φ ≥ 0 だけが残る段。

  診断（`検証スクリプト`・`検証スクリプト`、B1 数値解 検証記録
  との対照。npz 値は診断のみ）:
  - Φ の六項分解（`検証スクリプト` (3)）を三つの対に組み直すと
    Φ = (T1+T3) + (T2+T6) + (T4+T5) で、
    T1+T3 = −2·ruv·G₃/(Ω·r²)（G₃ = r·Ov − 3·Ω·rv）、
    T2+T6 = −(1−W²)²·G₆/r⁵（G₆ = r·Ov − 6·Ω·rv）、
    T4+T5 = −4·Wv·(2·Ω·W³−2·Ω·W+Wv·r·ru)/r⁴。
    格子 [0,0.83]² では T1+T3 ∈ [−0.1934, 0]、T2+T6 ∈ [0, 1.3566]、
    T4+T5 ∈ [0, 1.2001]。正の二対は負の一対を 4 倍以上で上回る
    （|T1+T3|/((T2+T6)+(T4+T5)) ≤ 0.2456）。
  - T4+T5 ≥ 0 はブートストラップの符号（0 ≤ W ≤ 1、Wv ≥ 0、ru ≤ 0）
    だけからの定理。T1+T3 ≤ 0・T2+T6 ≥ 0 はそれぞれ G₃ ≤ 0・G₆ ≤ 0
    と同値で、格子では両方成立（G₃・G₆ ∈ [−0.5425, 0]）。
  - 境界の厳密値：帽子 Φ(u,0) = (1/√2)·2(2sin²θ+cos²θ)sinθ/cos⁵θ
    （θ = u/√2、θ ∈ (0, π/2) で正——閉形式。格子との差は最大 5.7e-06
    で FD 誤差の範囲）。首 Φ(0,v) = −Ov(0,v) = √2·sech²(v/√2)·
    tanh(v/√2) ≥ 0（v > 0 で正、v = 0 で 0）。角 (0,0) では Φ = 0
    で、Φ は角から線形に立ち上がる（[0.05,0.83]² での最小は +0.0998）。
  - 輸送：G_k,u = (Ou/Ω)·G_k + S_k（S_k は閉形式、下記）。
    ただし S₃ ≤ 0 は偽——格子では S₃ > 0 が [0,0.83]² の 20% で
    起き（u ∈ [0.465, 0.83]、v ∈ [0.165, 0.83]、最大 +0.2336）、
    単純な比較による G₃ ≤ 0 の証明は通らない。修正子つきの比較が
    新葉 6b4a3 として残る。r²/(1−W²)² ∈ [1, 1.2846]（< 7/5）で
    S₃ の末項は常に負、S₆ の末項は角でわずかに正になる
    （1.2846 > 5/4）ため k = 3 の輸送が良い方。
  - 量の段：M = 2|ruv|r³/(Ω(1−W²)²) ≤ 0.3587（< 1）で、
    十分条件 Ω(2(1−W²)²−r²) ≥ 2r²|ru·rv| は最小余裕 +0.0666 で
    成立。角での |G₃|/|G₆| の扱いと合わせるのが新葉 6b4a4。

  本モジュールはこの解析の代数核——三対の恒等式、T4+T5 ≥ 0、
  首での Φ の値、帽子での Φ の正値性、G_k の輸送恒等式——を
  形式化する。Φ ≥ 0 そのものは残る（新葉 6b4a3・6b4a4）。
  検証：sympy による全恒等式の照合（検証スクリプト・検証スクリプト、
  全チェック PASS）。フロートは表示と診断のみ。
-/

namespace CFT.R2SvFar6b4a

/-- (SVFAR6B4A-0) Φ の六項分解の第一対：
    T1 + T3 = −2·ruv·G₃/(Ω·r²)、G₃ = r·Ov − 3·Ω·rv。
    G₃ ≤ 0（かつ ruv ≤ 0）なら T1+T3 ≤ 0。 -/
theorem phi_pair13 {r Om rv Ov ruv : ℝ} (hr : r ≠ 0) (hOm : Om ≠ 0) :
    6 * ruv * rv / r ^ 2 + (-2 * (Ov / Om) * ruv / r)
      = -2 * ruv * (r * Ov - 3 * Om * rv) / (Om * r ^ 2) := by
  field_simp
  ring

/-- (SVFAR6B4A-1) Φ の六項分解の第二対：
    T2 + T6 = −(1−W²)²·G₆/r⁵、G₆ = r·Ov − 6·Ω·rv。
    G₆ ≤ 0 なら T2+T6 ≥ 0。 -/
theorem phi_pair26 {r Om W rv Ov : ℝ} (hr : r ≠ 0) :
    6 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5
      + (-Ov * (1 - W ^ 2) ^ 2 / r ^ 4)
      = -(1 - W ^ 2) ^ 2 * (r * Ov - 6 * Om * rv) / r ^ 5 := by
  field_simp
  ring

/-- (SVFAR6B4A-2) Φ の六項分解の第三対：
    T4 + T5 = −4·Wv·(2·Ω·W³ − 2·Ω·W + Wv·r·ru)/r⁴。 -/
theorem phi_pair45 {r Om W Wv ru : ℝ} (hr : r ≠ 0) :
    8 * Om * W * (1 - W ^ 2) * Wv / r ^ 4 + (-4 * Wv ^ 2 * ru / r ^ 3)
      = -4 * Wv * (2 * Om * W ^ 3 - 2 * Om * W + Wv * r * ru) / r ^ 4 := by
  field_simp
  ring

/-- (SVFAR6B4A-3) 第三対の非負性：ブートストラップの符号
    （0 ≤ W ≤ 1、Wv ≥ 0、ru ≤ 0、Ω > 0、r > 0）だけから T4+T5 ≥ 0。
    括弧内は −2·Ω·W·(1−W²) + Wv·r·ru ≤ 0 で、−4·Wv ≤ 0 との積は ≥ 0。
    診断では T4+T5 ∈ [0, 1.2001]。 -/
theorem pair45_nonneg {r Om W Wv ru : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hWv : 0 ≤ Wv) (hru : ru ≤ 0) :
    0 ≤ 8 * Om * W * (1 - W ^ 2) * Wv / r ^ 4
      + (-4 * Wv ^ 2 * ru / r ^ 3) := by
  have hW2 : (0:ℝ) ≤ 1 - W ^ 2 := by nlinarith
  have hinner : 2 * Om * W ^ 3 - 2 * Om * W + Wv * r * ru ≤ 0 := by
    have h1 : 2 * Om * W ^ 3 - 2 * Om * W ≤ 0 := by
      have heq : 2 * Om * W ^ 3 - 2 * Om * W = -(2 * Om * W * (1 - W ^ 2)) := by
        ring
      rw [heq]
      have hnn : (0:ℝ) ≤ 2 * Om * W * (1 - W ^ 2) := by positivity
      linarith
    have h2 : Wv * r * ru ≤ 0 := by
      have hwr : (0:ℝ) ≤ Wv * r := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hwr hru
    linarith
  have hnum : (0:ℝ) ≤ -4 * Wv * (2 * Om * W ^ 3 - 2 * Om * W + Wv * r * ru) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hinner
  have hden : (0:ℝ) < r ^ 4 := by positivity
  rw [phi_pair45 (ne_of_gt hr)]
  exact div_nonneg hnum (le_of_lt hden)

/-- (SVFAR6B4A-4) G₃ と G₆ の差：G₃ − G₆ = 3·Ω·rv。
    診断では |3·Ω·rv| ≤ 0.0143 と小さく、G₃ ≈ G₆。 -/
theorem G3_sub_G6 {r Om rv Ov : ℝ} :
    (r * Ov - 3 * Om * rv) - (r * Ov - 6 * Om * rv) = 3 * Om * rv := by
  ring

/-- (SVFAR6B4A-5) 首での Φ の値：首のジェット
    （r = 1、W = 0、ru = rv = Wv = ruv = 0、Ω = 1）のもとで
    六項和は −Ov に等しい。すなわち Φ(0,v) = −Ov(0,v)。
    首の厳密値 Ω(0,v) = sech²(v/√2) から
    Φ(0,v) = √2·sech²(v/√2)·tanh(v/√2)（下の neck_phi_pos）。 -/
theorem phi_neck_eq (Ov : ℝ) :
    6 * (0:ℝ) * 0 / (1:ℝ) ^ 2 + 6 * (1:ℝ) * (1 - (0:ℝ) ^ 2) ^ 2 * 0 / (1:ℝ) ^ 5
      + (-2 * (Ov / 1) * 0 / 1) + 8 * (1:ℝ) * 0 * (1 - (0:ℝ) ^ 2) * 0 / (1:ℝ) ^ 4
      + (-4 * (0:ℝ) ^ 2 * 0 / (1:ℝ) ^ 3)
      + (-Ov * (1 - (0:ℝ) ^ 2) ^ 2 / (1:ℝ) ^ 4) = -Ov := by
  norm_num

/-- (SVFAR6B4A-6) 首での Φ の正値性：v > 0 なら
    √2·sech²(v/√2)·tanh(v/√2) > 0。v = 0 では 0。 -/
theorem neck_phi_pos {v : ℝ} (hv : 0 < v) :
    0 < Real.sqrt 2 * (1 / Real.cosh (v / Real.sqrt 2) ^ 2)
      * Real.tanh (v / Real.sqrt 2) := by
  have hcosh : (0:ℝ) < Real.cosh (v / Real.sqrt 2) := Real.cosh_pos _
  have htanh : (0:ℝ) < Real.tanh (v / Real.sqrt 2) := by
    have hx : (0:ℝ) < v / Real.sqrt 2 := by
      have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
      exact div_pos hv hsqrt
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos _)
  positivity

/-- (SVFAR6B4A-7) 帽子での Φ の正値性（閉形式）：
    θ = u/√2 ∈ (0, π/2) なら
    Φ(u,0) = (1/√2)·2(2sin²θ+cos²θ)sinθ/cos⁵θ の (1/√2) を除く
    因子 2(2sin²θ+cos²θ)sinθ/cos⁵θ > 0。u = 0 では 0。
    診断では格子との差は最大 5.7e-06（FD 誤差の範囲）。 -/
theorem phi_cap_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    0 < 2 * (2 * Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin θ
      / Real.cos θ ^ 5 := by
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have h1 : (0:ℝ) < 2 * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by
    have hc2 : (0:ℝ) < Real.cos θ ^ 2 := by positivity
    have hs2 : (0:ℝ) ≤ Real.sin θ ^ 2 := by positivity
    linarith
  have h2 : (0:ℝ) < 2 * (2 * Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin θ := by
    apply mul_pos
    · linarith
    · exact hsin
  have h3 : (0:ℝ) < Real.cos θ ^ 5 := by positivity
  exact div_pos h2 h3

/-- (SVFAR6B4A-8) G_k の輸送恒等式（一般 k）：
    場の方程式 ruv = rhsR・Omuv = rhsOm のもとで
    G_k,u = (Ou/Ω)·G_k + S_k、ただし
    S_k = (Ω²·((k+2)r² − (k+4)(1−W²)²) + 2·Ω·(k+2)·r²·ru·rv
           + 2·Ov·r³·ru)/(2r³)。
    ここで G_k,u は D_u による表示 ru·Ov + r·Omuv − k·Ou·rv − k·Ω·ruv。
    k = 3（T1+T3 の対）では S₃ = (−7Ω²(1−W²)² + 5Ω²r²
    + 10Ωr²ru·rv + 2Ov·r³·ru)/(2r³)、k = 6（T2+T6 の対）では
    S₆ = (−5Ω²(1−W²)² + 4Ω²r² + 8Ωr²ru·rv + Ov·r³·ru)/r³。
    注意：S₃ ≤ 0 は偽（診断で最大 +0.2336）ため、この恒等式だけでは
    G₃ ≤ 0 は出ない——修正子つきの比較が新葉 6b4a3。 -/
theorem transport_Gk {k r Om W ru rv Ou Ov ruv Omuv : ℝ}
    (hr : r ≠ 0) (hOm : Om ≠ 0)
    (hruv : ruv = 1 / 2 * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r)
    (hOmuv : Omuv = Ou * Ov / Om - 2 * Om * ruv / r
      - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) :
    ru * Ov + r * Omuv - k * Ou * rv - k * Om * ruv
      = (Ou / Om) * (r * Ov - k * Om * rv)
        + (Om ^ 2 * ((k + 2) * r ^ 2 - (k + 4) * (1 - W ^ 2) ^ 2)
          + 2 * Om * (k + 2) * r ^ 2 * ru * rv + 2 * Ov * r ^ 3 * ru)
          / (2 * r ^ 3) := by
  subst hOmuv
  subst hruv
  field_simp
  ring

end CFT.R2SvFar6b4a
