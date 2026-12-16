import CFT.Spherical.WedgeLinearSystem
import CFT.Spherical.WedgeLinearGauge
import Mathlib.Tactic.FieldSimp

/-
  小分け帳 A1-10.9b.1（輸送恒等式の deriv 版への移行）の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびでトールマン背景まわりの線形摂動を考える。
  線形化拘束 δC_u の輸送方程式 ∂_v δC_u = τ_u·δC_u
  （τ_u = −rv₀/r₀）は導分代数版では `WedgeLinearSystem` の
  `lin_dv_linCu`、解析核（積分因子と区間定数性）は
  `WedgeLinearGauge` の `linCu_eq_zero_of_cap` にある。本モジュールは
  その間の橋：固定した u の v 切片として δC_u を実関数の組で実現し
  （`linCuSlice`）、各成分の切片が方程式で決まる微分値を
  `HasDerivAt` の意味でもつという仮定のもとで、切片そのものが
  輸送方程式を `HasDerivAt` の意味でみたすことを示す。これで
  `linCu_eq_zero_of_cap` の輸送仮定が、成分ごとの微分可能性と
  方程式の値から供給できる。δC_v の首版（u 切片）も鏡像。

  仮定の読み方（正直な記録）:
  成分の微分値の仮定は、背景の発展方程式（`wedgeRuv`・`wedgeOuv`・
  `wedgeWuv`）、線形化方程式 3 本（`linRhsR`・`linRhsOm`・`linRhsW`）、
  連鎖律の値（`linRuuv`／鏡像 `linRvvu`）をそのまま値として置いた
  ものである。すなわち「場が C² 級で偏微分の交換と方程式が成り立つ」
  という解析的入力を、切片の `HasDerivAt` の形に翻訳したものが仮定で
  あり、本モジュールが証明するのは、その入力から輸送方程式が出る
  という組立て（Leibniz 展開＋代数恒等式）である。残差形では背景
  拘束の jet 値 `cuJet`（導分代数版の `wedgeCu` と rfl で一致）に
  比例する項を残し、背景拘束 = 0 のもとで通常形になる
  （導分代数版 `lin_dv_linCu_residual` の解析版）。
  恒等式は sympy 厳密計算で照合済み
  （検証記録、フロート不使用）。
-/

namespace CFT.WedgeLinear

open CFT.WedgePropagation

set_option maxHeartbeats 0

/-- 背景拘束 C_u₀ の jet 値：ruu − Ou₀·ru₀/Ω₀ + 2Wu₀²/r₀。
    導分代数版 `wedgeCu` の値そのもの（下の `cuJet_eq_wedgeCu`）。 -/
noncomputable def cuJet (ruu ru Ou Wu Om r : ℝ) : ℝ :=
  ruu - Ou * Om⁻¹ * ru + 2 * Wu ^ 2 * r⁻¹

/-- 背景拘束 C_v₀ の jet 値（u/v 鏡像）。 -/
noncomputable def cvJet (rvv rv Ov Wv Om r : ℝ) : ℝ :=
  rvv - Ov * Om⁻¹ * rv + 2 * Wv ^ 2 * r⁻¹

/-- `cuJet` は導分代数版の背景拘束 `wedgeCu` の jet 読みである。 -/
theorem cuJet_eq_wedgeCu {S : Type*} [Field S] [CharZero S]
    (du : Derivation ℤ S S) (r Om W : S) :
    du (du r) - du Om * Om⁻¹ * du r + 2 * (du W) ^ 2 * r⁻¹
      = wedgeCu du r Om W := rfl

/-- `cvJet` は導分代数版の背景拘束 `wedgeCv` の jet 読みである。 -/
theorem cvJet_eq_wedgeCv {S : Type*} [Field S] [CharZero S]
    (dv : Derivation ℤ S S) (r Om W : S) :
    dv (dv r) - dv Om * Om⁻¹ * dv r + 2 * (dv W) ^ 2 * r⁻¹
      = wedgeCv dv r Om W := rfl

/-- 線形化拘束 δC_u の v 切片（固定した u）：成分の切片関数の組に
    jet 関数 `linCu` を点ごとに適用したもの。 -/
noncomputable def linCuSlice
    (Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr : ℝ → ℝ) (t : ℝ) : ℝ :=
  linCu (Om0 t) (r0 t) (ru0 t) (Ou0 t) (Wu0 t)
    (druu t) (dOmu t) (dru t) (dWu t) (dOm t) (dr t)

/-- 線形化拘束 δC_v の u 切片（固定した v、u/v 鏡像）。 -/
noncomputable def linCvSlice
    (Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr : ℝ → ℝ) (t : ℝ) : ℝ :=
  linCv (Om0 t) (r0 t) (rv0 t) (Ov0 t) (Wv0 t)
    (drvv t) (dOmv t) (drv t) (dWv t) (dOm t) (dr t)

/-- A1-10.9b.1（δC_u 版、残差形）：成分の v 切片が方程式で決まる
    微分値を `HasDerivAt` の意味でもてば、δC_u の切片の微分は
    τ_u·δC_u − (δr_v − rv₀δr/r₀)·(C_u₀/r₀) である。
    導分代数版 `lin_dv_linCu_residual` の解析版。
    値として渡すもの：W（背景 W₀ の値）、rv・Ov（背景の v 微分の値）、
    ruu（背景 r₀ の uu 微分の値）、dW・drv・dOmv（摂動の値と v 微分の値）。 -/
theorem hasDerivAt_linCuSlice_residual
    {Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr : ℝ → ℝ}
    {t W rv Ov ruu dW drv dOmv : ℝ}
    (hOm0 : Om0 t ≠ 0) (hr0 : r0 t ≠ 0)
    (hOm : HasDerivAt Om0 Ov t)
    (hr : HasDerivAt r0 rv t)
    (hru : HasDerivAt ru0 (wedgeRuv (Om0 t) W (ru0 t) rv (r0 t)) t)
    (hOu : HasDerivAt Ou0
      (wedgeOuv (Om0 t) W (Ou0 t) Ov
        (wedgeRuv (Om0 t) W (ru0 t) rv (r0 t)) (r0 t)) t)
    (hWu : HasDerivAt Wu0 (wedgeWuv (Om0 t) W (r0 t)) t)
    (hdruu : HasDerivAt druu
      (linRuuv (Om0 t) W (ru0 t) rv (r0 t) (Ou0 t) (Wu0 t) ruu
        (dOm t) dW (dr t) (dru t) drv (dOmu t) (dWu t) (druu t)) t)
    (hdOmu : HasDerivAt dOmu
      (linRhsOm (Om0 t) W (r0 t) (Ou0 t) Ov
        (wedgeRuv (Om0 t) W (ru0 t) rv (r0 t)) (dOmu t) dOmv (dOm t)
        (linRhsR (Om0 t) W (r0 t) (ru0 t) rv (dOm t) dW (dr t) (dru t) drv)
        (dr t) dW) t)
    (hdru : HasDerivAt dru
      (linRhsR (Om0 t) W (r0 t) (ru0 t) rv (dOm t) dW (dr t) (dru t) drv) t)
    (hdWu : HasDerivAt dWu
      (linRhsW (Om0 t) W (r0 t) dW (dOm t) (dr t)) t)
    (hdOm : HasDerivAt dOm dOmv t)
    (hdr : HasDerivAt dr drv t) :
    HasDerivAt (linCuSlice Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr)
      (linTau_u rv (r0 t)
          * linCuSlice Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr t
        - (drv - rv * dr t * (r0 t)⁻¹)
          * (cuJet ruu (ru0 t) (Ou0 t) (Wu0 t) (Om0 t) (r0 t) * (r0 t)⁻¹))
      t := by
  have hc1 : HasDerivAt (fun s => -(ru0 s) * (Om0 s)⁻¹) _ t :=
    hru.neg.mul (hOm.inv hOm0)
  have hc2 : HasDerivAt (fun s => -(Ou0 s) * (Om0 s)⁻¹) _ t :=
    hOu.neg.mul (hOm.inv hOm0)
  have hc3 : HasDerivAt (fun s => 4 * Wu0 s * (r0 s)⁻¹) _ t :=
    (hWu.const_mul 4).mul (hr.inv hr0)
  have hc4 : HasDerivAt (fun s => Ou0 s * ru0 s * ((Om0 s)⁻¹) ^ 2) _ t :=
    (hOu.mul hru).mul ((hOm.inv hOm0).pow 2)
  have hc5 : HasDerivAt (fun s => -2 * (Wu0 s) ^ 2 * ((r0 s)⁻¹) ^ 2) _ t :=
    ((hWu.pow 2).const_mul (-2)).mul ((hr.inv hr0).pow 2)
  have h := ((((hdruu.add (hc1.mul hdOmu)).add (hc2.mul hdru)).add
    (hc3.mul hdWu)).add (hc4.mul hdOm)).add (hc5.mul hdr)
  convert h using 1
  simp only [linCuSlice, linCu, linTau_u, cuJet, linRuuv, linRhsOm,
      linRhsR, linRhsW, wedgeRuv, wedgeOuv, wedgeWuv, linCu_cOmu_S,
      linCu_cru_S, linCu_cWu_S, linCu_cOm_S, linCu_cr_S, linW_cW_S,
      linW_cOm_S, linW_cr_S, linR_cOm_S, linR_cW_S, linR_cr_S, linR_cru_S,
      linR_crv_S, linOm_cOu_S, linOm_cOv_S, linOm_cOm_S, linOm_cruv_S,
      linOm_cr_S, linOm_cW_S]
  field_simp
  ring

/-- A1-10.9b.1（δC_u 版、輸送方程式）：背景拘束 C_u₀ = 0 のもとで
    δC_u の v 切片は ∂_v δC_u = τ_u·δC_u を `HasDerivAt` の意味で
    みたす。`linCu_eq_zero_of_cap` の輸送仮定への入力になる
    （rv を rv₀ の切片の値と読む）。 -/
theorem hasDerivAt_linCuSlice
    {Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr : ℝ → ℝ}
    {t W rv Ov ruu dW drv dOmv : ℝ}
    (hOm0 : Om0 t ≠ 0) (hr0 : r0 t ≠ 0)
    (hOm : HasDerivAt Om0 Ov t)
    (hr : HasDerivAt r0 rv t)
    (hru : HasDerivAt ru0 (wedgeRuv (Om0 t) W (ru0 t) rv (r0 t)) t)
    (hOu : HasDerivAt Ou0
      (wedgeOuv (Om0 t) W (Ou0 t) Ov
        (wedgeRuv (Om0 t) W (ru0 t) rv (r0 t)) (r0 t)) t)
    (hWu : HasDerivAt Wu0 (wedgeWuv (Om0 t) W (r0 t)) t)
    (hdruu : HasDerivAt druu
      (linRuuv (Om0 t) W (ru0 t) rv (r0 t) (Ou0 t) (Wu0 t) ruu
        (dOm t) dW (dr t) (dru t) drv (dOmu t) (dWu t) (druu t)) t)
    (hdOmu : HasDerivAt dOmu
      (linRhsOm (Om0 t) W (r0 t) (Ou0 t) Ov
        (wedgeRuv (Om0 t) W (ru0 t) rv (r0 t)) (dOmu t) dOmv (dOm t)
        (linRhsR (Om0 t) W (r0 t) (ru0 t) rv (dOm t) dW (dr t) (dru t) drv)
        (dr t) dW) t)
    (hdru : HasDerivAt dru
      (linRhsR (Om0 t) W (r0 t) (ru0 t) rv (dOm t) dW (dr t) (dru t) drv) t)
    (hdWu : HasDerivAt dWu
      (linRhsW (Om0 t) W (r0 t) dW (dOm t) (dr t)) t)
    (hdOm : HasDerivAt dOm dOmv t)
    (hdr : HasDerivAt dr drv t)
    (hCu : cuJet ruu (ru0 t) (Ou0 t) (Wu0 t) (Om0 t) (r0 t) = 0) :
    HasDerivAt (linCuSlice Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr)
      (linTau_u rv (r0 t)
        * linCuSlice Om0 r0 ru0 Ou0 Wu0 druu dOmu dru dWu dOm dr t) t := by
  have h := hasDerivAt_linCuSlice_residual hOm0 hr0 hOm hr hru hOu hWu
    hdruu hdOmu hdru hdWu hdOm hdr
  rw [hCu] at h
  simpa using h

/-- A1-10.9b.1（δC_v 版、残差形、u/v 鏡像）：成分の u 切片が方程式で
    決まる微分値を `HasDerivAt` の意味でもてば、δC_v の切片の微分は
    τ_v·δC_v − (δr_u − ru₀δr/r₀)·(C_v₀/r₀) である。
    導分代数版 `lin_du_linCv_residual` の解析版。 -/
theorem hasDerivAt_linCvSlice_residual
    {Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr : ℝ → ℝ}
    {t W ru Ou rvv dW dru dOmu : ℝ}
    (hOm0 : Om0 t ≠ 0) (hr0 : r0 t ≠ 0)
    (hOm : HasDerivAt Om0 Ou t)
    (hr : HasDerivAt r0 ru t)
    (hrv : HasDerivAt rv0 (wedgeRuv (Om0 t) W ru (rv0 t) (r0 t)) t)
    (hOv : HasDerivAt Ov0
      (wedgeOuv (Om0 t) W Ou (Ov0 t)
        (wedgeRuv (Om0 t) W ru (rv0 t) (r0 t)) (r0 t)) t)
    (hWv : HasDerivAt Wv0 (wedgeWuv (Om0 t) W (r0 t)) t)
    (hdrvv : HasDerivAt drvv
      (linRvvu (Om0 t) W (rv0 t) ru (r0 t) (Ov0 t) (Wv0 t) rvv
        (dOm t) dW (dr t) (drv t) dru (dOmv t) (dWv t) (drvv t)) t)
    (hdOmv : HasDerivAt dOmv
      (linRhsOm (Om0 t) W (r0 t) Ou (Ov0 t)
        (wedgeRuv (Om0 t) W ru (rv0 t) (r0 t)) dOmu (dOmv t) (dOm t)
        (linRhsR (Om0 t) W (r0 t) ru (rv0 t) (dOm t) dW (dr t) dru (drv t))
        (dr t) dW) t)
    (hdrv : HasDerivAt drv
      (linRhsR (Om0 t) W (r0 t) ru (rv0 t) (dOm t) dW (dr t) dru (drv t)) t)
    (hdWv : HasDerivAt dWv
      (linRhsW (Om0 t) W (r0 t) dW (dOm t) (dr t)) t)
    (hdOm : HasDerivAt dOm dOmu t)
    (hdr : HasDerivAt dr dru t) :
    HasDerivAt (linCvSlice Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr)
      (linTau_v ru (r0 t)
          * linCvSlice Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr t
        - (dru - ru * dr t * (r0 t)⁻¹)
          * (cvJet rvv (rv0 t) (Ov0 t) (Wv0 t) (Om0 t) (r0 t) * (r0 t)⁻¹))
      t := by
  have hc1 : HasDerivAt (fun s => -(rv0 s) * (Om0 s)⁻¹) _ t :=
    hrv.neg.mul (hOm.inv hOm0)
  have hc2 : HasDerivAt (fun s => -(Ov0 s) * (Om0 s)⁻¹) _ t :=
    hOv.neg.mul (hOm.inv hOm0)
  have hc3 : HasDerivAt (fun s => 4 * Wv0 s * (r0 s)⁻¹) _ t :=
    (hWv.const_mul 4).mul (hr.inv hr0)
  have hc4 : HasDerivAt (fun s => Ov0 s * rv0 s * ((Om0 s)⁻¹) ^ 2) _ t :=
    (hOv.mul hrv).mul ((hOm.inv hOm0).pow 2)
  have hc5 : HasDerivAt (fun s => -2 * (Wv0 s) ^ 2 * ((r0 s)⁻¹) ^ 2) _ t :=
    ((hWv.pow 2).const_mul (-2)).mul ((hr.inv hr0).pow 2)
  have h := ((((hdrvv.add (hc1.mul hdOmv)).add (hc2.mul hdrv)).add
    (hc3.mul hdWv)).add (hc4.mul hdOm)).add (hc5.mul hdr)
  convert h using 1
  simp only [linCvSlice, linCv, linTau_v, cvJet, linRvvu, linRuuv,
      linRhsOm, linRhsR, linRhsW, wedgeRuv, wedgeOuv, wedgeWuv,
      linCv_cOmv_S, linCv_crv_S, linCv_cWv_S, linCv_cOm_S, linCv_cr_S,
      linW_cW_S, linW_cOm_S, linW_cr_S, linR_cOm_S, linR_cW_S, linR_cr_S,
      linR_cru_S, linR_crv_S, linOm_cOu_S, linOm_cOv_S, linOm_cOm_S,
      linOm_cruv_S, linOm_cr_S, linOm_cW_S]
  field_simp
  ring

/-- A1-10.9b.1（δC_v 版、輸送方程式）：背景拘束 C_v₀ = 0 のもとで
    δC_v の u 切片は ∂_u δC_v = τ_v·δC_v を `HasDerivAt` の意味で
    みたす。`linCv_eq_zero_of_neck` の輸送仮定への入力になる。 -/
theorem hasDerivAt_linCvSlice
    {Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr : ℝ → ℝ}
    {t W ru Ou rvv dW dru dOmu : ℝ}
    (hOm0 : Om0 t ≠ 0) (hr0 : r0 t ≠ 0)
    (hOm : HasDerivAt Om0 Ou t)
    (hr : HasDerivAt r0 ru t)
    (hrv : HasDerivAt rv0 (wedgeRuv (Om0 t) W ru (rv0 t) (r0 t)) t)
    (hOv : HasDerivAt Ov0
      (wedgeOuv (Om0 t) W Ou (Ov0 t)
        (wedgeRuv (Om0 t) W ru (rv0 t) (r0 t)) (r0 t)) t)
    (hWv : HasDerivAt Wv0 (wedgeWuv (Om0 t) W (r0 t)) t)
    (hdrvv : HasDerivAt drvv
      (linRvvu (Om0 t) W (rv0 t) ru (r0 t) (Ov0 t) (Wv0 t) rvv
        (dOm t) dW (dr t) (drv t) dru (dOmv t) (dWv t) (drvv t)) t)
    (hdOmv : HasDerivAt dOmv
      (linRhsOm (Om0 t) W (r0 t) Ou (Ov0 t)
        (wedgeRuv (Om0 t) W ru (rv0 t) (r0 t)) dOmu (dOmv t) (dOm t)
        (linRhsR (Om0 t) W (r0 t) ru (rv0 t) (dOm t) dW (dr t) dru (drv t))
        (dr t) dW) t)
    (hdrv : HasDerivAt drv
      (linRhsR (Om0 t) W (r0 t) ru (rv0 t) (dOm t) dW (dr t) dru (drv t)) t)
    (hdWv : HasDerivAt dWv
      (linRhsW (Om0 t) W (r0 t) dW (dOm t) (dr t)) t)
    (hdOm : HasDerivAt dOm dOmu t)
    (hdr : HasDerivAt dr dru t)
    (hCv : cvJet rvv (rv0 t) (Ov0 t) (Wv0 t) (Om0 t) (r0 t) = 0) :
    HasDerivAt (linCvSlice Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr)
      (linTau_v ru (r0 t)
        * linCvSlice Om0 r0 rv0 Ov0 Wv0 drvv dOmv drv dWv dOm dr t) t := by
  have h := hasDerivAt_linCvSlice_residual hOm0 hr0 hOm hr hrv hOv hWv
    hdrvv hdOmv hdrv hdWv hdOm hdr
  rw [hCv] at h
  simpa using h

end CFT.WedgeLinear
