import CFT.Spherical.R2PhiHatCrossing

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
  表現式 (log Ω)_vv(u,v) = -sech²(v/√2) + ∫₀^u Φ(s,v) ds
  （`R2LogOmConcavity`）から、内側と帽子の差は
    D(u,v) := (log Ω)_vv(u,v) - (log Ω)_vv(u,0)
            = tanh²(v/√2) + ∫₀^u [Φ(s,v) - Φ(s,0)] ds
  と書ける（`logOm_vv_diff`）。したがって「内側が帽子を上回らない」
  （D ≤ 0）は、積分比較 ∫₀^u ΔΦ ds ≤ -tanh²(v/√2) と同値である
  （`hat_dominates_of_integral`）。帽子側の符号三択
  （`R2PhiHatCrossing.hatVal_neg_of_lt`）と合わせれば、その比較が
  成り立つ点では (log Ω)_vv ≤ 0 が従う
  （`logOm_vv_nonpos_of_hat_dominates`）。

  訂正（数値診断——証明ではない）:
  「各 u 行で max_v は v = 0」という旧い葉の主張は**偽**である。
  保存済み Picard 格子（h = 0.005）から (log Ω)_vv を直接差分で
  再計算したところ、u ≤ 0.885 のすべての行で max_v は対角角 v = u
  で達成され、超過は最大 +0.280（u = 0.6、帽子 -0.754 に対し対角
  -0.474）。u = 0.8 では D = +0.038 (v=0.2) 〜 +0.171 (v=0.8)。
  クロスオーバーは u = 0.885（超過 +0.0056）と u = 0.890（超過 0）
  の間。したがって `hat_dominates_of_integral` の仮説は対角レジーム
  では成り立たず、この経路では 7c は証明できない。
  正しい姿は二レジーム構造である：対角束縛レジーム（u ≲ 0.885、
  max は (u,u) で値は ≤ -0.199）と帽子束縛レジーム（u ≳ 0.89、
  max は帽子行）。初回横断は帽子行で起きる（a = 0.94 で max -0.0088、
  a = 0.945 で +0.0113 と初めて正、ともに帽子行）ので、到達上限
  a* = u* ≈ 0.9422 自体は変わらない。
  項別の内訳（u = 0.8、∫₀^u Ti ds の v による変化）では、内側超過
  を駆動するのは T6（Δ∫T6 = +0.070 at v=0.2）のみで、T4 の減衰
  （Δ∫T4 = -0.109 at v=0.8）と T3 の減衰が対抗する。すなわち解析
  的に要る入力は T6 対 T4(+T3) の v プロファイル比較である。
  そのための Δ 分解（`delta_T1`〜`delta_T4`・`delta_T2_T6_pair`）を
  純粋な代数として収録する。スクリプトによる照合：
  検証記録（格子からの直接再計算）、
  sympy による Δ 分解の照合（全 PASS）。

  残る葉（PHI-0.94-d、OPEN）: 二レジーム評価の証明——対角レジームの
  上界 (log Ω)_vv(u,u) ≤ -0.199（u ≤ 0.885）と、T6 対 T4 の v プロ
  ファイル比較。解の v プロファイルの解析的制御が要る。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiHatDomination

/-- (A) sech² と tanh² の関係: 1 - sech²(x) = tanh²(x)。
    cosh² - sinh² = 1 から。 -/
theorem tanh_sq_eq {x : ℝ} :
    1 - 1 / Real.cosh x ^ 2 = Real.tanh x ^ 2 := by
  have hc : (0:ℝ) < Real.cosh x := Real.cosh_pos x
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]
  field_simp

/-- (B) 内側と帽子の差の恒等式:
    D(u,v) = tanh²(v/√2) + ∫₀^u [Φ(s,v) - Φ(s,0)] ds。
    表現式を v と 0 で引き、積分の差を差の積分に直すだけの代数。
    積分表示そのものは仮説として取る（`R2LogOmConcavity` の流儀）。 -/
theorem logOm_vv_diff {PhiV Phi0 : ℝ → ℝ} {u v qv qv0 : ℝ}
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepV : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s) :
    qv - qv0 = Real.tanh (v / Real.sqrt 2) ^ 2
      + ∫ s in (0:ℝ)..u, (PhiV s - Phi0 s) := by
  have hsub : (∫ s in (0:ℝ)..u, PhiV s) - (∫ s in (0:ℝ)..u, Phi0 s)
      = ∫ s in (0:ℝ)..u, (PhiV s - Phi0 s) :=
    (intervalIntegral.integral_sub hV h0).symm
  have htanh := tanh_sq_eq (x := v / Real.sqrt 2)
  rw [hrepV, hrep0]
  linarith [hsub, htanh]

/-- (C) 帽子支配の判定基準: ∫₀^u ΔΦ ds ≤ -tanh²(v/√2) ならば
    (log Ω)_vv(u,v) ≤ (log Ω)_vv(u,0)。
    注意：数値診断ではこの仮説は対角レジーム（u ≲ 0.885）で
    成り立たない（D > 0）。条件付きの組立てとして収録する。 -/
theorem hat_dominates_of_integral {PhiV Phi0 : ℝ → ℝ} {u v qv qv0 : ℝ}
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepV : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s)
    (hint : ∫ s in (0:ℝ)..u, (PhiV s - Phi0 s)
      ≤ -Real.tanh (v / Real.sqrt 2) ^ 2) :
    qv ≤ qv0 := by
  have hdiff := logOm_vv_diff hV h0 hrepV hrep0
  linarith [hdiff, hint]

/-- (D) 帽子支配からの凹性: 比較が成り立ち、0 < u < u* ならば
    (log Ω)_vv(u,v) ≤ 0。帽子側の等式 qv0 = hatVal u は仮説として
    取る（帽子の積分表示 ∫₀^u Φ(s,0) ds = sin²θ/cos⁴θ は未形式化
    の解析的入力）。 -/
theorem logOm_vv_nonpos_of_hat_dominates {PhiV Phi0 : ℝ → ℝ} {u v qv qv0 : ℝ}
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepV : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s)
    (hhat : qv0 = CFT.R2PhiHatCrossing.hatVal u)
    (hu : 0 < u) (huStar : u < CFT.R2PhiHatCrossing.uStar)
    (hint : ∫ s in (0:ℝ)..u, (PhiV s - Phi0 s)
      ≤ -Real.tanh (v / Real.sqrt 2) ^ 2) :
    qv ≤ 0 := by
  have hle : qv ≤ qv0 := hat_dominates_of_integral hV h0 hrepV hrep0 hint
  have hneg : CFT.R2PhiHatCrossing.hatVal u < 0 :=
    CFT.R2PhiHatCrossing.hatVal_neg_of_lt hu huStar
  rw [hhat] at hle
  linarith [hle, hneg]

/-- (E1) ΔT6 の分解: T6 = -Ω_v(1-W²)²/r⁴ に対し、
    ΔT6 = -(ΔΩ_v)·B(v) - Ω_v(0)·ΔB、B = (1-W²)²/r⁴。
    数値診断では Δ∫T6 > 0 が内側超過の唯一の駆動項。 -/
theorem delta_T6 {Ov1 Ov0 W1 W0 r1 r0 : ℝ} (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) :
    -Ov1 * (1 - W1 ^ 2) ^ 2 / r1 ^ 4 - -Ov0 * (1 - W0 ^ 2) ^ 2 / r0 ^ 4
      = -(Ov1 - Ov0) * ((1 - W1 ^ 2) ^ 2 / r1 ^ 4)
        - Ov0 * ((1 - W1 ^ 2) ^ 2 / r1 ^ 4 - (1 - W0 ^ 2) ^ 2 / r0 ^ 4) := by
  field_simp
  ring

/-- (E2) ΔT1 の分解: T1 = 6 r_uv r_v/r² に対し、
    ΔT1 = 6(Δr_uv)·(r_v/r²)(v) + 6 r_uv(0)·Δ(r_v/r²)。 -/
theorem delta_T1 {ruv1 ruv0 rv1 rv0 r1 r0 : ℝ} (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) :
    6 * ruv1 * rv1 / r1 ^ 2 - 6 * ruv0 * rv0 / r0 ^ 2
      = 6 * (ruv1 - ruv0) * rv1 / r1 ^ 2
        + 6 * ruv0 * (rv1 / r1 ^ 2 - rv0 / r0 ^ 2) := by
  field_simp
  ring

/-- (E3) ΔT5 の分解: T5 = -4 W_v² r_u/r³ に対し、
    ΔT5 = -4(ΔW_v²)·(r_u/r³)(v) - 4 W_v(0)²·Δ(r_u/r³)。 -/
theorem delta_T5 {Wv1 Wv0 ru1 ru0 r1 r0 : ℝ} (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) :
    -4 * Wv1 ^ 2 * ru1 / r1 ^ 3 - -4 * Wv0 ^ 2 * ru0 / r0 ^ 3
      = -4 * (Wv1 ^ 2 - Wv0 ^ 2) * ru1 / r1 ^ 3
        - 4 * Wv0 ^ 2 * (ru1 / r1 ^ 3 - ru0 / r0 ^ 3) := by
  field_simp
  ring

/-- (E3') ΔT5 の平方差の因数分解: W_v(v)² - W_v(0)²
    = (W_v(v) - W_v(0))·(W_v(v) + W_v(0))。 -/
theorem delta_T5_sq_factored {Wv1 Wv0 : ℝ} :
    Wv1 ^ 2 - Wv0 ^ 2 = (Wv1 - Wv0) * (Wv1 + Wv0) := by
  ring

/-- (E4) Δ(T2+T6) ペアリングの分解: P = B·Q、B = (1-W²)²/r⁴、
    Q = 6Ω r_v/r - Ω_v に対し、ΔP = (ΔB)·Q(v) + B(0)·(ΔQ)。 -/
theorem delta_T2_T6_pair {W1 W0 r1 r0 Om1 Om0 rv1 rv0 Ov1 Ov0 : ℝ}
    (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) :
    (1 - W1 ^ 2) ^ 2 / r1 ^ 4 * (6 * Om1 * rv1 / r1 - Ov1)
        - (1 - W0 ^ 2) ^ 2 / r0 ^ 4 * (6 * Om0 * rv0 / r0 - Ov0)
      = ((1 - W1 ^ 2) ^ 2 / r1 ^ 4 - (1 - W0 ^ 2) ^ 2 / r0 ^ 4)
          * (6 * Om1 * rv1 / r1 - Ov1)
        + (1 - W0 ^ 2) ^ 2 / r0 ^ 4
          * ((6 * Om1 * rv1 / r1 - Ov1) - (6 * Om0 * rv0 / r0 - Ov0)) := by
  field_simp
  ring

/-- (E5) ΔT4 の分解: T4 = 8ΩW(1-W²)W_v/r⁴ に対し、まず Ω の差を
    分離し、残りを Ω(0) 倍の形に書く。数値診断では T4 の v 減衰
    （Δ∫T4 = -0.109 at v=0.8、u=0.8）が T6 に対抗する主項。 -/
theorem delta_T4 {Om1 Om0 W1 W0 Wv1 Wv0 r1 r0 : ℝ}
    (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) :
    8 * Om1 * W1 * (1 - W1 ^ 2) * Wv1 / r1 ^ 4
        - 8 * Om0 * W0 * (1 - W0 ^ 2) * Wv0 / r0 ^ 4
      = 8 * (Om1 - Om0) * W1 * (1 - W1 ^ 2) * Wv1 / r1 ^ 4
        + 8 * Om0 * (W1 * (1 - W1 ^ 2) * Wv1 / r1 ^ 4
          - W0 * (1 - W0 ^ 2) * Wv0 / r0 ^ 4) := by
  field_simp
  ring

/-- (E6) ΔT2 の分解: T2 = 6Ω(1-W²)²r_v/r⁵ に対し、
    ΔT2 = 6Ω(v)·Δ(B·r_v/r) + 6(ΔΩ)·(B·r_v/r)(0)。 -/
theorem delta_T2 {Om1 Om0 W1 W0 rv1 rv0 r1 r0 : ℝ}
    (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) :
    6 * Om1 * (1 - W1 ^ 2) ^ 2 * rv1 / r1 ^ 5
        - 6 * Om0 * (1 - W0 ^ 2) ^ 2 * rv0 / r0 ^ 5
      = 6 * Om1 * ((1 - W1 ^ 2) ^ 2 * rv1 / r1 ^ 5
          - (1 - W0 ^ 2) ^ 2 * rv0 / r0 ^ 5)
        + 6 * (Om1 - Om0) * (1 - W0 ^ 2) ^ 2 * rv0 / r0 ^ 5 := by
  field_simp
  ring

/-- (E7) ΔT3 の分解: T3 = -2(Ω_v/Ω)(r_uv/r) に対し、
    ΔT3 = -2Δ(Ω_v/Ω)·(r_uv/r)(v) - 2(Ω_v/Ω)(0)·Δ(r_uv/r)。 -/
theorem delta_T3 {Ov1 Ov0 Om1 Om0 ruv1 ruv0 r1 r0 : ℝ}
    (hr1 : r1 ≠ 0) (hr0 : r0 ≠ 0) (hOm1 : Om1 ≠ 0) (hOm0 : Om0 ≠ 0) :
    -2 * (Ov1 / Om1) * ruv1 / r1 - -2 * (Ov0 / Om0) * ruv0 / r0
      = -2 * (Ov1 / Om1 - Ov0 / Om0) * ruv1 / r1
        - 2 * (Ov0 / Om0) * (ruv1 / r1 - ruv0 / r0) := by
  field_simp
  ring

end CFT.R2PhiHatDomination
