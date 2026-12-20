/-
  共形の枠の Einstein–Hilbert の密度 √g R = 6Ω² − 6Ω□̂Ω。

  計量が g = Ω²ĝ（ĝ は静的宇宙 ℝ × S³ の計量、det ĝ = −1）なら
  det g = −Ω⁸、√(−det g) = Ω⁴（Ω ≥ 0）である。スカラー曲率が
  共形変換の公式 R = (R̂ − 6□̂Ω/Ω)/Ω²、R̂ = 6 をみたすとき、
  密度は √g R = 6Ω² − 6Ω□̂Ω と Ω の 2 次式になる。
  トレースの方程式 □̂Ω = Ω のもとでは密度は 0 である。
  球対称に縮約した 2 次元の密度が縮約ラグランジアンに一致することは
  `CFT.CANEL.cov_density_eq_lag_computed` にある。
-/
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.SphericalReducedLagrangianEL

namespace CFT.ConformalEHDensity

/-- 補題（計算・軽）：det g = −Ω⁸ なら √(−det g) = Ω⁴。
    種類：補題／強さ：4 次元で計量を Ω² 倍すると行列式は Ω⁸ 倍になる
    ことの平方根の段／仮定：Ω ≥ 0、det g = −Ω⁸ -/
theorem sqrt_neg_det_conformal (Ω detg : ℝ) (hΩ : 0 ≤ Ω)
    (hdet : detg = -Ω ^ 8) : Real.sqrt (-detg) = Ω ^ 4 := by
  rw [hdet]
  have h : -(-Ω ^ 8) = (Ω ^ 4) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]

/-- 組立て定理（計算・軽）：共形の枠の Einstein–Hilbert の密度は
    √(−det g) R = 6Ω² − 6Ω□̂Ω（Ω の 2 次式）である。
    種類：組立て定理／強さ：`sqrt_neg_det_conformal`（体積要素）と
    `CFT.OQ.oq_action_quadratic`（2 次式への整理）の合成／
    仮定：Ω > 0、det g = −Ω⁸、R = (6 − 6□̂Ω/Ω)/Ω²
    （静的宇宙のスカラー曲率 R̂ = 6 と共形変換の公式。
    この公式自体は仮定として置く） -/
theorem eh_density_conformal_frame (Ω detg R boxΩ : ℝ) (hΩ : 0 < Ω)
    (hdet : detg = -Ω ^ 8) (hR : R = (6 - 6 * boxΩ / Ω) / Ω ^ 2) :
    Real.sqrt (-detg) * R = 6 * Ω ^ 2 - 6 * Ω * boxΩ := by
  rw [sqrt_neg_det_conformal Ω detg hΩ.le hdet, hR]
  exact CFT.OQ.oq_action_quadratic Ω boxΩ hΩ.ne'

/-- 系（計算・軽）：トレースの方程式 □̂Ω = Ω のもとでは密度は 0 であり、
    一般には密度は −6Ω(□̂Ω − Ω) と書ける。
    種類：系／強さ：`eh_density_conformal_frame` からの代数／
    仮定：`eh_density_conformal_frame` と同じ（系の後半は追加の仮定なし） -/
theorem eh_density_eq_neg_six_omega_box_sub (Ω detg R boxΩ : ℝ) (hΩ : 0 < Ω)
    (hdet : detg = -Ω ^ 8) (hR : R = (6 - 6 * boxΩ / Ω) / Ω ^ 2) :
    Real.sqrt (-detg) * R = -6 * Ω * (boxΩ - Ω)
      ∧ (boxΩ = Ω → Real.sqrt (-detg) * R = 0) := by
  have h := eh_density_conformal_frame Ω detg R boxΩ hΩ hdet hR
  constructor
  · rw [h]; ring
  · intro hbox
    rw [h, hbox]; ring

/-- 定理（計算・中）：球対称に縮約した 2 次元の共変な密度
    ¼√−h{r²R_h + …}（h = −2Ω du dv、R_h は一般の公式で計算した
    スカラー曲率）は、縮約ラグランジアンに一致する。
    種類：定理／強さ：`CFT.CANEL.cov_density_eq_lag_computed`
    （Christoffel 記号から計算した曲率 `CFT.CANEL.scal_conformal` を使う）／
    仮定：Ω > 0（ジェットの変数は独立な実数として扱う） -/
theorem reduced_density_eq_lagrangian
    (r ru rv Om Ou Ov A B W Wu Wv l wuv : ℝ) (hO : 0 < Om) :
    (1 / 4) * Real.sqrt (-((0 : ℝ) * 0 - (-Om) * (-Om)))
        * (r ^ 2 * CFT.CANEL.scal (CFT.CANEL.ginvC Om)
            (CFT.CANEL.ric (CFT.CANEL.chr (CFT.CANEL.ginvC Om)
              (CFT.CANEL.dgC Ou Ov)) (CFT.CANEL.dchrC A B wuv))
          + 2 * (2 * (-1 / Om) * ru * rv) + 2
          - 4 * l ^ 2 * (2 * (-1 / Om) * Wu * Wv)
          - 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)
      = CFT.CANEL.lag r ru rv Om W Wu Wv l wuv :=
  CFT.CANEL.cov_density_eq_lag_computed r ru rv Om Ou Ov A B W Wu Wv l wuv hO

end CFT.ConformalEHDensity
