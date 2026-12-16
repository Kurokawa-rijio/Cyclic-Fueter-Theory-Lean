import CFT.Spherical.R1HatConstraint
import CFT.Spherical.WedgeEYMSystem

/-
  命題帳 R2（地平線の分類の対応仮説）第12段:
  R2-L18-leaf-B1 —— W ∈ [0,1] のブートストラップの代数核。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null (u, v)) で、実際の解の W が
  開領域の上で止まることはない、という主張（R2-L18-leaf）は、
  前段 (R2StationarySource) の蓄積ソース恒等式 (★) により
  「W ∈ [0,1] on the square」という一つの定量的な葉に帰着した。
  この葉の証明は r ≥ 1/2・Ω ≤ 1 の内部での解析的導出（連立ブートストラップ）
  で、このモジュールはその代数核（微分を含まない恒等式）を固定する。

  構造恒等式（すべて sympy で厳密に照合済み、
  検証記録）:
  * (I1) s = r² と置くと、発展方程式の輸送項が相殺して
    s_uv = Ω((1−W²)² − r²)/r²。すなわち s は (1−W²)² へ引き戻される。
  * (I2) (log(Ωr²))_uv = −2 r_u r_v/r² − Ω(1−W²)²/r⁴。
    r_u r_v > 0 なら右辺は負で、Ωr² ≤ cos⁶(u/√2)·sech²(v/√2) が出る。
  * (I4) ((1−W²)²)_uv = 4 W_u W_v (3W²−1) − (2Ω/r²)W²(1−W²)²。
    W ≤ 1/√3 なら右辺は ≤ 0（W_u, W_v ≥ 0 のもと）。
  * (I5) W(1−W²) ≤ 2/(3√3) （[0,1] 上、最大値は W = 1/√3）。
  * (I3) 帽子での Ω_v の閉形式：Ω_v(u,0) = −√2 sin(u/√2)cos(u/√2)。
    帽子に沿った ODE y' = (Ω_u/Ω)y − 1（y(0) = 0）の解である。

  解析の結論:
  上の恒等式と Riemann 関数の評価 (e_uv + c e = S, e = 0 on faces,
  c = Ω/r² ≤ 4, R ≥ 1 − (I₀−J₀)/2 > 0) から、連立ブートストラップの
  反復写像は [0,0.4]² まで閉じる（区間演算で検証、
  検証記録：a = 0.3 は1回、0.35 は2回、
  0.4 は3回の反復で r ≥ 0.9・W ≤ 0.33・Ω ≤ 1）。
  a = 0.42 では r の改善が止まり、a ≥ 0.5 では Riemann 関数の粗い
  正値性が崩れる。残る核心は Ruv の鋭い評価（重みつき e 評価）と
  [0,0.4]² からの stepping で、別葉として残る。
  このモジュールは代数核のみを Lean で固定し、解析のブートストラップ
  本体（積分表示・Riemann 関数・反復）は Lean 化していない。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2Bootstrap

/-- (I1) s = r² の混合微分の代数形：輸送項 2 r_u r_v が相殺する。 -/
theorem s_uv_algebra {Om W ru rv r : ℝ} (hr : r ≠ 0) :
    2 * r * rhsR Om W ru rv r + 2 * ru * rv
      = Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / r ^ 2 := by
  simp only [rhsR]
  field_simp
  ring

/-- (I2) log(Ωr²) の混合微分の代数形。 -/
theorem log_Om_r2_algebra {Om Ou Ov ruv ru rv r W : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0) :
    (rhsOm Om Ou Ov ruv r W / Om - Ou * Ov / Om ^ 2)
        + ((2 * r * ruv + 2 * ru * rv) / r ^ 2
          - (2 * r * ru) * (2 * r * rv) / r ^ 4)
      = -2 * ru * rv / r ^ 2 - Om * (1 - W ^ 2) ^ 2 / r ^ 4 := by
  simp only [rhsOm]
  field_simp
  ring

/-- (I4) ((1−W²)²) の混合微分の分解（W_uv = rhsW を代入した形）。 -/
theorem q_uv_algebra {Om W r Wu Wv : ℝ} (hr : r ≠ 0) :
    -4 * (Wv * Wu * (1 - W ^ 2) + W * rhsW Om W r * (1 - W ^ 2)
        + W * Wu * (-2 * W * Wv))
      = 4 * Wu * Wv * (3 * W ^ 2 - 1)
        - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
  simp only [rhsW]
  field_simp
  ring

/-- (I6) e = (1−W²)² − r² の混合微分：e_uv = S − (Ω/r²) e の代数形。
    (I4) から (I1) を引いたもの。 -/
theorem e_uv_algebra {Om W r Wu Wv ru rv : ℝ} (hr : r ≠ 0) :
    -4 * (Wv * Wu * (1 - W ^ 2) + W * rhsW Om W r * (1 - W ^ 2)
        + W * Wu * (-2 * W * Wv))
        - (2 * r * rhsR Om W ru rv r + 2 * ru * rv)
      = (4 * Wu * Wv * (3 * W ^ 2 - 1)
          - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2)
        - Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / r ^ 2 := by
  rw [q_uv_algebra hr, s_uv_algebra hr]

/-- (I5) W(1−W²) の [0,1] 上の最大値 2/(3√3)。
    鍵は恒等式 4 − 27W²(1−W²)² = (3W²−1)²(4−3W²) ≥ 0。 -/
theorem W_source_max {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    W * (1 - W ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have h2 : (0 : ℝ) ≤ 2 / (3 * Real.sqrt 3) := by positivity
  have hWsq : W ^ 2 ≤ 1 := pow_le_one₀ hW0 hW1
  have key : (4 : ℝ) - 27 * W ^ 2 * (1 - W ^ 2) ^ 2
      = (3 * W ^ 2 - 1) ^ 2 * (4 - 3 * W ^ 2) := by ring
  have h27 : 27 * W ^ 2 * (1 - W ^ 2) ^ 2 ≤ 4 := by
    have hnn : (0 : ℝ) ≤ 4 - 27 * W ^ 2 * (1 - W ^ 2) ^ 2 := by
      rw [key]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hval : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, h3]
    norm_num
  have hsq : (W * (1 - W ^ 2)) ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [hval]
    calc (W * (1 - W ^ 2)) ^ 2
        = (1 / 27) * (27 * W ^ 2 * (1 - W ^ 2) ^ 2) := by ring
      _ ≤ (1 / 27) * 4 := mul_le_mul_of_nonneg_left h27 (by norm_num)
      _ = 4 / 27 := by ring
  have hnonneg : (0 : ℝ) ≤ W * (1 - W ^ 2) := by
    apply mul_nonneg hW0
    nlinarith [hW0, hW1]
  have habs : |W * (1 - W ^ 2)| ≤ 2 / (3 * Real.sqrt 3) :=
    abs_le_of_sq_le_sq hsq h2
  rwa [abs_of_nonneg hnonneg] at habs

/-- (I3) 帽子での Ω_v の閉形式（帽子に沿った ODE の解）。 -/
noncomputable def capOv (u : ℝ) : ℝ :=
  -Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2)

/-- capOv は帽子データの r の微分そのものである。 -/
theorem capOv_eq_deriv_capR (u : ℝ) : capOv u = deriv capR u := by
  simp only [capOv]
  rw [CFT.R1.capR_deriv]

/-- capOv の微分：capR の2階微分と同じ値 sin²−cos²。 -/
theorem capOv_deriv (u : ℝ) :
    deriv capOv u
      = Real.sin (u / Real.sqrt 2) ^ 2 - Real.cos (u / Real.sqrt 2) ^ 2 := by
  have hfun : capOv = deriv capR := by
    funext x
    exact capOv_eq_deriv_capR x
  rw [hfun]
  exact CFT.R1.capR_deriv2 u

/-- (I3) 帽子での Ω_v の ODE：y' = (Ω_u/Ω) y − 1（y = capOv）。 -/
theorem cap_Om_v_ode {u : ℝ} (hc : Real.cos (u / Real.sqrt 2) ≠ 0) :
    deriv capOv u
      = (deriv capOm u / capOm u) * capOv u - 1 := by
  have hsc : Real.sin (u / Real.sqrt 2) ^ 2 + Real.cos (u / Real.sqrt 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hOm : capOm u = Real.cos (u / Real.sqrt 2) ^ 2 := rfl
  have hOm' : deriv capOm u
      = -Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2) := by
    rw [CFT.R1.capOm_deriv, CFT.R1.capR_deriv]
  have key : (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2)
        / Real.cos (u / Real.sqrt 2) ^ 2)
        * (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
      = 2 * Real.sin (u / Real.sqrt 2) ^ 2 := by
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← pow_two, Real.sq_sqrt (by norm_num)]
    have hnum : (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
          * (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
        = 2 * Real.sin (u / Real.sqrt 2) ^ 2 * Real.cos (u / Real.sqrt 2) ^ 2 := by
      calc (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
            * (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (u / Real.sqrt 2) ^ 2)
            * (Real.cos (u / Real.sqrt 2) ^ 2) := by ring
        _ = 2 * Real.sin (u / Real.sqrt 2) ^ 2 * Real.cos (u / Real.sqrt 2) ^ 2 := by
            rw [h22]
    rw [div_mul_eq_mul_div, hnum,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)]
  rw [capOv_deriv, hOm, hOm']
  simp only [capOv]
  rw [key]
  linarith [hsc]

end CFT.R2Bootstrap
