import CFT.Spherical.R2WuvMono

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c —— Ω_vv ≤ Ω_v²/Ω の証明の代数核
  （R2 全力プッシュの一翼）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、ブートストラップ範囲
  [0,0.65]²（および [0,0.68]²）での W ∈ [0,1] の証明（B1-step）の話。
  第19段（R2WuvMono (4b)）で、A = |Ω_v|/Ω の v 単調性の条件が
  Ω_vv ≤ Ω_v²/Ω、すなわち (log Ω)_vv ≤ 0（log Ω の v 方向の凹性）
  であることが確定した。このモジュールはその条件の証明の代数核を
  形式化する。

  導出（sympy で厳密照合済み:
  検証記録、全チェック PASS）:
  q := Ω_v/Ω = (log Ω)_v と置くと (log Ω)_vv = q_v であり、
    q_u = Ω_uv/Ω − Ω_uΩ_v/Ω² = −2 r_uv/r − Ω(1−W²)²/r⁴
  （右辺に q は現れない——`qu_transport`）。よって
    (log Ω)_vv (u,v) = −sech²(v/√2) + ∫₀^u Φ(s,v) ds、
    Φ := (q_u)_v、
  ここで首の値 q_v(0,v) = −sech²(v/√2) は厳密（neckOm から直接計算、
  sympy 照合済み）。Φ は r_uvv を経由するが、r_uvv は
  (a) rhsR を v 微分、(b) 拘束 C_v を u 微分、の二経路が恒等的に一致
  することを sympy で確認し、整理形
    r_uvv = q_u·r_v + (Ω_v/Ω) r_uv − 4 W_v·W_uv/r + 2 W_v² r_u/r²
  を得た。Φ の6項分解（`phi_decomp`）:
    Φ = T1 + T2 + T3 + T4 + T5 + T6、
    T1 = 6 r_uv r_v/r²              (≥ 0、悪)
    T2 = 6 Ω(1−W²)² r_v/r⁵          (≤ 0、良)
    T3 = −2 (Ω_v/Ω)(r_uv/r)         (≤ 0、良)
    T4 = 8 Ω W(1−W²) W_v/r⁴         (≥ 0、悪)
    T5 = −4 W_v² r_u/r³             (≥ 0、悪)
    T6 = −Ω_v(1−W²)²/r⁴             (≥ 0、悪)
  符号はブートストラップ仮定 Ω>0, r>0, 0≤W≤1, r_v≤0, Ω_v≤0, r_uv≤0,
  W_v≥0, r_u≤0 のもと（各項の符号補題をこのモジュールに収録）。
  ペアリング T2+T6 = (1−W²)²/r⁴ · (6Ω r_v/r − Ω_v)（`phi_T2_add_T6`）。

  境界の厳密値（sympy 照合済み）:
  - 首 (u=0): (log Ω)_vv = −sech²(v/√2) ∈ [−1, 0)。
  - 帽子 (v=0): (log Ω)_vv(u,0) = −1 + sin²θ/cos⁴θ、θ = u/√2。
    Φ(u,0) = √2(1+sin²θ)sinθ/cos⁵θ ≥ 0 なので帽子値は u で増加し、
    u ≈ 0.9422 で 0 を横切る（数値診断）。

  数値診断（証明ではない）:
  検証記録。
  Picard 解の格子上で (log Ω)_vv は [0,0.8]² の全点で負
  （[0,0.65]² で最大 −0.4208、角 (0.645,0.645)）、表現式と有限差分は
  2.2e-05 で一致。ただし [0,1]² では帽子際 u ≳ 0.94, v ≲ 0.29 の
  薄い帯で正になる（最大 +0.2317）——主張は全域では偽で、
  ブートストラップ範囲 [0,0.68]² での形が正しい。
  [0,0.65]² では ∫₀^u Φ ds ≤ 0.4082 < 0.8153 ≤ sech²(v/√2) で、
  凹性は「首の項が蓄積 Φ を上回る」ことで成り立つ（Φ 自体は
  点ごとに正にもなる）。条件付き組立て基準を `qv_nonpos_of_phi_le`
  に収録（積分表示は仮説として取る、R2WuvMono (5) と同じ流儀）。

  残る葉（検証記録 に記録）: 表現式そのものの Lean 化（q の
  HasDerivAt 連鎖）、Φ のプロファイル評価（T6 の |Ω_v| プロファイル
  と T4 の W_v ≤ P0 が主）、CFT.lean / Audit.lean への統合。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2LogOmConcavity

/-- (A) q = Ω_v/Ω の輸送恒等式の代数核:
    Ω_uv = rhsOm のもとで Ω_uv/Ω − Ω_uΩ_v/Ω² = −2 r_uv/r − Ω(1−W²)²/r⁴。
    右辺に q は現れない。純粋な代数（unfold + field_simp + ring）。 -/
theorem qu_transport {Om Ou Ov ruv r W : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    rhsOm Om Ou Ov ruv r W / Om - Ou * Ov / Om ^ 2
      = -2 * ruv / r - Om * (1 - W ^ 2) ^ 2 / r ^ 4 := by
  unfold rhsOm
  field_simp
  ring

/-- (B) Φ = (q_u)_v の6項分解。左辺は Φ の定義そのもの:
    Φ = −2 r_uvv/r + 2 r_uv r_v/r² − Ω_v(1−W²)²/r⁴
        + 4Ω(1−W²)W W_v/r⁴ + 4Ω(1−W²)² r_v/r⁵、
    ただし r_uvv は整理形
      r_uvv = (−2 r_uv/r − Ω(1−W²)²/r⁴) r_v + (Ω_v/Ω) r_uv
              − 4 W_v (rhsW)/r + 2 W_v² r_u/r²
    で置いたもの。右辺が T1+…+T6。純粋な代数。 -/
theorem phi_decomp {Om Ov ruv r W ru rv Wv : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    -2 * ((-2 * ruv / r - Om * (1 - W ^ 2) ^ 2 / r ^ 4) * rv + (Ov / Om) * ruv
        - 4 * Wv * rhsW Om W r / r + 2 * Wv ^ 2 * ru / r ^ 2) / r
      + 2 * ruv * rv / r ^ 2 - Ov * (1 - W ^ 2) ^ 2 / r ^ 4
      + 4 * Om * (1 - W ^ 2) * W * Wv / r ^ 4
      + 4 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5
    = 6 * ruv * rv / r ^ 2 + 6 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5
      - 2 * (Ov / Om) * ruv / r + 8 * Om * W * (1 - W ^ 2) * Wv / r ^ 4
      - 4 * Wv ^ 2 * ru / r ^ 3 - Ov * (1 - W ^ 2) ^ 2 / r ^ 4 := by
  unfold rhsW
  field_simp
  ring

/-- (C) ペアリング: T2 + T6 = (1−W²)²/r⁴ · (6Ω r_v/r − Ω_v)。
    r_v が小さいため T2 は T6 をほとんど打ち消さない（診断では
    |r_v| ≤ 0.0045）——凹性の主因は首の項であることの代数的な姿。 -/
theorem phi_T2_add_T6 {Om Ov r W rv : ℝ} (hr : r ≠ 0) :
    6 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5 + -Ov * (1 - W ^ 2) ^ 2 / r ^ 4
      = (1 - W ^ 2) ^ 2 / r ^ 4 * (6 * Om * rv / r - Ov) := by
  field_simp
  ring

/-- (D1) T1 = 6 r_uv r_v/r² ≥ 0（悪項）: r_uv ≤ 0, r_v ≤ 0, r > 0。 -/
theorem phi_T1_nonneg {ruv rv r : ℝ} (hruv : ruv ≤ 0) (hrv : rv ≤ 0)
    (hr : 0 < r) :
    0 ≤ 6 * ruv * rv / r ^ 2 := by
  have h : (0:ℝ) ≤ ruv * rv := mul_nonneg_of_nonpos_of_nonpos hruv hrv
  have e : 6 * ruv * rv = 6 * (ruv * rv) := by ring
  rw [e]
  exact div_nonneg (mul_nonneg (by norm_num) h) (pow_nonneg hr.le 2)

/-- (D2) T2 = 6Ω(1−W²)² r_v/r⁵ ≤ 0（良項）: Ω > 0, r > 0, r_v ≤ 0。 -/
theorem phi_T2_nonpos {Om r W rv : ℝ} (hOm : 0 < Om) (hr : 0 < r)
    (hrv : rv ≤ 0) :
    6 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5 ≤ 0 := by
  have h1 : (0:ℝ) ≤ 6 * Om * (1 - W ^ 2) ^ 2 :=
    mul_nonneg (by linarith [hOm]) (sq_nonneg _)
  have e : 6 * Om * (1 - W ^ 2) ^ 2 * rv = (6 * Om * (1 - W ^ 2) ^ 2) * rv := by
    ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 hrv)
    (pow_nonneg hr.le 5)

/-- (D3) T3 = −2(Ω_v/Ω)(r_uv/r) ≤ 0（良項）: Ω > 0, r > 0, Ω_v ≤ 0, r_uv ≤ 0。 -/
theorem phi_T3_nonpos {Om Ov ruv r : ℝ} (hOm : 0 < Om) (hr : 0 < r)
    (hOv : Ov ≤ 0) (hruv : ruv ≤ 0) :
    -2 * (Ov / Om) * ruv / r ≤ 0 := by
  have h1 : Ov / Om ≤ 0 := div_nonpos_of_nonpos_of_nonneg hOv hOm.le
  have h2 : (0:ℝ) ≤ -2 * (Ov / Om) := by linarith [h1]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h2 hruv) hr.le

/-- (D4) T4 = 8ΩW(1−W²)W_v/r⁴ ≥ 0（悪項）:
    Ω > 0, r > 0, 0 ≤ W ≤ 1, W_v ≥ 0。 -/
theorem phi_T4_nonneg {Om r W Wv : ℝ} (hOm : 0 < Om) (hr : 0 < r)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hWv : 0 ≤ Wv) :
    0 ≤ 8 * Om * W * (1 - W ^ 2) * Wv / r ^ 4 := by
  have hW2 : (0:ℝ) ≤ 1 - W ^ 2 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - W by linarith [hW1])
      (show (0:ℝ) ≤ 1 + W by linarith [hW])]
  have n1 : (0:ℝ) ≤ 8 * Om := by linarith [hOm]
  have n2 : (0:ℝ) ≤ 8 * Om * W := mul_nonneg n1 hW
  have n3 : (0:ℝ) ≤ 8 * Om * W * (1 - W ^ 2) := mul_nonneg n2 hW2
  have n4 : (0:ℝ) ≤ 8 * Om * W * (1 - W ^ 2) * Wv := mul_nonneg n3 hWv
  exact div_nonneg n4 (pow_nonneg hr.le 4)

/-- (D5) T5 = −4W_v² r_u/r³ ≥ 0（悪項）: r > 0, r_u ≤ 0。 -/
theorem phi_T5_nonneg {r Wv ru : ℝ} (hr : 0 < r) (hru : ru ≤ 0) :
    0 ≤ -4 * Wv ^ 2 * ru / r ^ 3 := by
  have h1 : -4 * Wv ^ 2 ≤ 0 := by
    have h := sq_nonneg Wv
    linarith [h]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 hru) (pow_nonneg hr.le 3)

/-- (D6) T6 = −Ω_v(1−W²)²/r⁴ ≥ 0（悪項、最大の悪項）: r > 0, Ω_v ≤ 0。 -/
theorem phi_T6_nonneg {Ov r W : ℝ} (hr : 0 < r) (hOv : Ov ≤ 0) :
    0 ≤ -Ov * (1 - W ^ 2) ^ 2 / r ^ 4 := by
  have h1 : (0:ℝ) ≤ -Ov := by linarith [hOv]
  exact div_nonneg (mul_nonneg h1 (sq_nonneg _)) (pow_nonneg hr.le 4)

/-- (E) 条件付き組立て基準: 表現式
      q_v = −sech²(v/√2) + ∫₀^u Φ(s,v) ds
    （仮説 hrep として取る）と Φ ≤ B の一様評価のもとで、
    u·B ≤ sech²(v/√2) なら q_v ≤ 0。すなわち「首の項が蓄積 Φ を
    上回れば凹性が従う」。R2WuvMono (5) と同じ流儀で、積分表示は
    仮説として取り、単調性の評価だけを形式化する。 -/
theorem qv_nonpos_of_phi_le {Phi : ℝ → ℝ} {u v B qv : ℝ}
    (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hint : IntervalIntegrable Phi MeasureTheory.volume 0 u)
    (hPhi : ∀ s ∈ Set.Icc (0:ℝ) u, Phi s ≤ B)
    (hdom : u * B ≤ 1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
    (hrep : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, Phi s) :
    qv ≤ 0 := by
  have h2 : (∫ s in (0:ℝ)..u, Phi s) ≤ u * B := by
    have hmono := intervalIntegral.integral_mono_on hu hint
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => B) 0 u)
      (fun s hs => hPhi s ⟨hs.1, hs.2.trans (le_refl u)⟩)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  rw [hrep]
  linarith [h2, hdom]

end CFT.R2LogOmConcavity
