import CFT.Spherical.WedgeLinearConstraint
import CFT.Spherical.WedgeConstraintPropagation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-
  小分け帳 A1-10.3b・A1-10.3c・A1-10.3.1〜A1-10.3.3・A1-10.4・
  A1-10.5.1〜A1-10.5.3・A1-10.19.1（モジュール (i) の定義層）の Lean 化。

  A1-10.3a の決定（案 (i)＋案 (ii) の層化）に従い、線形化係数 31 個の
  S 値版（体 S 上、接尾辞 `_S`）を定義層として立てる。本体は ℝ 版
  （`WedgeLinearization`・`WedgeLinearConstraint` の `lin*`）と同一の式で、
  S = ℝ での一致は各係数の `*_S_real`（rfl）で保証する。トールマン
  背景での (η, χ) 閉形式への橋は既存の `*_tolman` 評価定理が担う
  （A1-10.3d の残りは背景が発展方程式を満たすことのインスタンス化）。

  線形化方程式 3 本の右辺（W 行・r 行・Ω 行の置き換え前／置き換え後）と
  線形化拘束 δC_u・δC_v を jet の関数として定義し、Ω 行の二形の同値
  （Duv δr に r 行右辺を代入すると置き換え後の形になる）を代数恒等式
  として示す。背景場の仮定の並び（A1-10.3c：非ゼロ条件・背景の発展
  方程式 eR₀・eOm₀・eW₀・導分の可換性）は `WedgeConstraintPropagation`
  の流儀を写し、そのもとで置き換え補題 (ii)(iii)(iv)（A1-10.5.1〜.3：
  ∂_v(δr_u)・∂_v(δW_u)・∂_v(δΩ_u) の読み替え）を線形化方程式の仮定から
  直接読む。さらに連鎖律 (i)（A1-10.5.4、`linRuuv`/`linRvvu`）と
  輸送恒等式（A1-10.7・A1-10.8）を証明する。輸送恒等式は残差形
  （∂_v δC_u − τ_u·δC_u = −(δr_v − rv₀δr/r₀)·C_u₀/r₀）で示し、
  背景拘束 C_u₀ = 0（鏡像 C_v₀ = 0）のもとで通常形になる。
  残るのはトールマン橋（A1-10.3d）と deriv 版への移行（A1-10.9b/c）。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

section Coefficients

noncomputable def linW_cW_S {S : Type*} [Field S] [CharZero S] (Om₀ W₀ r₀ : S) : S :=
  2⁻¹ * Om₀ * (1 - 3 * W₀ ^ 2) * (r₀⁻¹) ^ 2

theorem linW_cW_S_real (Om₀ W₀ r₀ : ℝ) :
    linW_cW_S Om₀ W₀ r₀ = linW_cW Om₀ W₀ r₀ := rfl

noncomputable def linW_cOm_S {S : Type*} [Field S] [CharZero S] (W₀ r₀ : S) : S :=
  2⁻¹ * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 2

theorem linW_cOm_S_real (W₀ r₀ : ℝ) :
    linW_cOm_S W₀ r₀ = linW_cOm W₀ r₀ := rfl

noncomputable def linW_cr_S {S : Type*} [Field S] [CharZero S] (Om₀ W₀ r₀ : S) : S :=
  -Om₀ * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 3

theorem linW_cr_S_real (Om₀ W₀ r₀ : ℝ) :
    linW_cr_S Om₀ W₀ r₀ = linW_cr Om₀ W₀ r₀ := rfl

noncomputable def linR_cOm_S {S : Type*} [Field S] [CharZero S] (W₀ r₀ : S) : S :=
  2⁻¹ * ((1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 2 - 1) * r₀⁻¹

theorem linR_cOm_S_real (W₀ r₀ : ℝ) :
    linR_cOm_S W₀ r₀ = linR_cOm W₀ r₀ := rfl

noncomputable def linR_cW_S {S : Type*} [Field S] [CharZero S] (Om₀ W₀ r₀ : S) : S :=
  -2 * Om₀ * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 3

theorem linR_cW_S_real (Om₀ W₀ r₀ : ℝ) :
    linR_cW_S Om₀ W₀ r₀ = linR_cW Om₀ W₀ r₀ := rfl

noncomputable def linR_cr_S {S : Type*} [Field S] [CharZero S] (Om₀ W₀ r₀ ru₀ rv₀ : S) : S :=
  -Om₀ * (1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 4
    - 2⁻¹ * Om₀ * ((1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 2 - 1) * (r₀⁻¹) ^ 2
    + ru₀ * rv₀ * (r₀⁻¹) ^ 2

theorem linR_cr_S_real (Om₀ W₀ r₀ ru₀ rv₀ : ℝ) :
    linR_cr_S Om₀ W₀ r₀ ru₀ rv₀ = linR_cr Om₀ W₀ r₀ ru₀ rv₀ := rfl

noncomputable def linR_cru_S {S : Type*} [Field S] [CharZero S] (rv₀ r₀ : S) : S :=
 -rv₀ * r₀⁻¹

theorem linR_cru_S_real (rv₀ r₀ : ℝ) :
    linR_cru_S rv₀ r₀ = linR_cru rv₀ r₀ := rfl

noncomputable def linR_crv_S {S : Type*} [Field S] [CharZero S] (ru₀ r₀ : S) : S :=
 -ru₀ * r₀⁻¹

theorem linR_crv_S_real (ru₀ r₀ : ℝ) :
    linR_crv_S ru₀ r₀ = linR_crv ru₀ r₀ := rfl

noncomputable def linOm_cOu_S {S : Type*} [Field S] [CharZero S] (Ov₀ Om₀ : S) : S :=
 Ov₀ * Om₀⁻¹

theorem linOm_cOu_S_real (Ov₀ Om₀ : ℝ) :
    linOm_cOu_S Ov₀ Om₀ = linOm_cOu Ov₀ Om₀ := rfl

noncomputable def linOm_cOv_S {S : Type*} [Field S] [CharZero S] (Ou₀ Om₀ : S) : S :=
 Ou₀ * Om₀⁻¹

theorem linOm_cOv_S_real (Ou₀ Om₀ : ℝ) :
    linOm_cOv_S Ou₀ Om₀ = linOm_cOv Ou₀ Om₀ := rfl

noncomputable def linOm_cOm_S {S : Type*} [Field S] [CharZero S] (Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀ : S) : S :=
  -Ou₀ * Ov₀ * (Om₀⁻¹) ^ 2 - 2 * ruv₀ * r₀⁻¹
    - 2 * Om₀ * (1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 4

theorem linOm_cOm_S_real (Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀ : ℝ) :
    linOm_cOm_S Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀ = linOm_cOm Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀ := rfl

noncomputable def linOm_cruv_S {S : Type*} [Field S] [CharZero S] (Om₀ r₀ : S) : S :=
 -2 * Om₀ * r₀⁻¹

theorem linOm_cruv_S_real (Om₀ r₀ : ℝ) :
    linOm_cruv_S Om₀ r₀ = linOm_cruv Om₀ r₀ := rfl

noncomputable def linOm_cr_S {S : Type*} [Field S] [CharZero S] (Om₀ ruv₀ r₀ W₀ : S) : S :=
  2 * Om₀ * ruv₀ * (r₀⁻¹) ^ 2 + 4 * Om₀ ^ 2 * (1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 5

theorem linOm_cr_S_real (Om₀ ruv₀ r₀ W₀ : ℝ) :
    linOm_cr_S Om₀ ruv₀ r₀ W₀ = linOm_cr Om₀ ruv₀ r₀ W₀ := rfl

noncomputable def linOm_cW_S {S : Type*} [Field S] [CharZero S] (Om₀ W₀ r₀ : S) : S :=
  4 * Om₀ ^ 2 * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 4

theorem linOm_cW_S_real (Om₀ W₀ r₀ : ℝ) :
    linOm_cW_S Om₀ W₀ r₀ = linOm_cW Om₀ W₀ r₀ := rfl

noncomputable def linCu_cOmu_S {S : Type*} [Field S] [CharZero S] (ru₀ Om₀ : S) : S :=
 -ru₀ * Om₀⁻¹

theorem linCu_cOmu_S_real (ru₀ Om₀ : ℝ) :
    linCu_cOmu_S ru₀ Om₀ = linCu_cOmu ru₀ Om₀ := rfl

noncomputable def linCu_cru_S {S : Type*} [Field S] [CharZero S] (Ou₀ Om₀ : S) : S :=
 -Ou₀ * Om₀⁻¹

theorem linCu_cru_S_real (Ou₀ Om₀ : ℝ) :
    linCu_cru_S Ou₀ Om₀ = linCu_cru Ou₀ Om₀ := rfl

noncomputable def linCu_cWu_S {S : Type*} [Field S] [CharZero S] (Wu₀ r₀ : S) : S :=
 4 * Wu₀ * r₀⁻¹

theorem linCu_cWu_S_real (Wu₀ r₀ : ℝ) :
    linCu_cWu_S Wu₀ r₀ = linCu_cWu Wu₀ r₀ := rfl

noncomputable def linCu_cOm_S {S : Type*} [Field S] [CharZero S] (Ou₀ ru₀ Om₀ : S) : S :=
 Ou₀ * ru₀ * (Om₀⁻¹) ^ 2

theorem linCu_cOm_S_real (Ou₀ ru₀ Om₀ : ℝ) :
    linCu_cOm_S Ou₀ ru₀ Om₀ = linCu_cOm Ou₀ ru₀ Om₀ := rfl

noncomputable def linCu_cr_S {S : Type*} [Field S] [CharZero S] (Wu₀ r₀ : S) : S :=
 -2 * Wu₀ ^ 2 * (r₀⁻¹) ^ 2

theorem linCu_cr_S_real (Wu₀ r₀ : ℝ) :
    linCu_cr_S Wu₀ r₀ = linCu_cr Wu₀ r₀ := rfl

noncomputable def linCv_cOmv_S {S : Type*} [Field S] [CharZero S] (rv₀ Om₀ : S) : S :=
 -rv₀ * Om₀⁻¹

theorem linCv_cOmv_S_real (rv₀ Om₀ : ℝ) :
    linCv_cOmv_S rv₀ Om₀ = linCv_cOmv rv₀ Om₀ := rfl

noncomputable def linCv_crv_S {S : Type*} [Field S] [CharZero S] (Ov₀ Om₀ : S) : S :=
 -Ov₀ * Om₀⁻¹

theorem linCv_crv_S_real (Ov₀ Om₀ : ℝ) :
    linCv_crv_S Ov₀ Om₀ = linCv_crv Ov₀ Om₀ := rfl

noncomputable def linCv_cWv_S {S : Type*} [Field S] [CharZero S] (Wv₀ r₀ : S) : S :=
 4 * Wv₀ * r₀⁻¹

theorem linCv_cWv_S_real (Wv₀ r₀ : ℝ) :
    linCv_cWv_S Wv₀ r₀ = linCv_cWv Wv₀ r₀ := rfl

noncomputable def linCv_cOm_S {S : Type*} [Field S] [CharZero S] (Ov₀ rv₀ Om₀ : S) : S :=
 Ov₀ * rv₀ * (Om₀⁻¹) ^ 2

theorem linCv_cOm_S_real (Ov₀ rv₀ Om₀ : ℝ) :
    linCv_cOm_S Ov₀ rv₀ Om₀ = linCv_cOm Ov₀ rv₀ Om₀ := rfl

noncomputable def linCv_cr_S {S : Type*} [Field S] [CharZero S] (Wv₀ r₀ : S) : S :=
 -2 * Wv₀ ^ 2 * (r₀⁻¹) ^ 2

theorem linCv_cr_S_real (Wv₀ r₀ : ℝ) :
    linCv_cr_S Wv₀ r₀ = linCv_cr Wv₀ r₀ := rfl

noncomputable def linTau_u_S {S : Type*} [Field S] [CharZero S] (rv₀ r₀ : S) : S :=
 -rv₀ * r₀⁻¹

theorem linTau_u_S_real (rv₀ r₀ : ℝ) :
    linTau_u_S rv₀ r₀ = linTau_u rv₀ r₀ := rfl

noncomputable def linTau_v_S {S : Type*} [Field S] [CharZero S] (ru₀ r₀ : S) : S :=
 -ru₀ * r₀⁻¹

theorem linTau_v_S_real (ru₀ r₀ : ℝ) :
    linTau_v_S ru₀ r₀ = linTau_v ru₀ r₀ := rfl

noncomputable def linOmP_cOm_S {S : Type*} [Field S] [CharZero S] (cOm_Om cOm_ruv cR_Om : S) : S :=
  cOm_Om + cOm_ruv * cR_Om

theorem linOmP_cOm_S_real (cOm_Om cOm_ruv cR_Om : ℝ) :
    linOmP_cOm_S cOm_Om cOm_ruv cR_Om = linOmP_cOm cOm_Om cOm_ruv cR_Om := rfl

noncomputable def linOmP_cW_S {S : Type*} [Field S] [CharZero S] (cOm_W cOm_ruv cR_W : S) : S :=
  cOm_W + cOm_ruv * cR_W

theorem linOmP_cW_S_real (cOm_W cOm_ruv cR_W : ℝ) :
    linOmP_cW_S cOm_W cOm_ruv cR_W = linOmP_cW cOm_W cOm_ruv cR_W := rfl

noncomputable def linOmP_cr_S {S : Type*} [Field S] [CharZero S] (cOm_r cOm_ruv cR_r : S) : S :=
  cOm_r + cOm_ruv * cR_r

theorem linOmP_cr_S_real (cOm_r cOm_ruv cR_r : ℝ) :
    linOmP_cr_S cOm_r cOm_ruv cR_r = linOmP_cr cOm_r cOm_ruv cR_r := rfl

noncomputable def linOmP_cru_S {S : Type*} [Field S] [CharZero S] (cOm_ruv cR_ru : S) : S :=
 cOm_ruv * cR_ru

theorem linOmP_cru_S_real (cOm_ruv cR_ru : ℝ) :
    linOmP_cru_S cOm_ruv cR_ru = linOmP_cru cOm_ruv cR_ru := rfl

noncomputable def linOmP_crv_S {S : Type*} [Field S] [CharZero S] (cOm_ruv cR_rv : S) : S :=
 cOm_ruv * cR_rv

theorem linOmP_crv_S_real (cOm_ruv cR_rv : ℝ) :
    linOmP_crv_S cOm_ruv cR_rv = linOmP_crv cOm_ruv cR_rv := rfl
end Coefficients

section RightHandSides

variable {S : Type*} [Field S] [CharZero S]

/-- W 行の線形化方程式の右辺（A1-10.3.1）：
    Duv δW = cW_W·δW + cW_Om·δΩ + cW_r·δr。 -/
noncomputable def linRhsW (Om₀ W₀ r₀ dW dOm dr : S) : S :=
  linW_cW_S Om₀ W₀ r₀ * dW + linW_cOm_S W₀ r₀ * dOm + linW_cr_S Om₀ W₀ r₀ * dr

/-- r 行の線形化方程式の右辺（A1-10.3.2）：
    Duv δr = cR_Om·δΩ + cR_W·δW + cR_r·δr + cR_ru·δr_u + cR_rv·δr_v。 -/
noncomputable def linRhsR (Om₀ W₀ r₀ ru₀ rv₀ dOm dW dr dru drv : S) : S :=
  linR_cOm_S W₀ r₀ * dOm + linR_cW_S Om₀ W₀ r₀ * dW
    + linR_cr_S Om₀ W₀ r₀ ru₀ rv₀ * dr
    + linR_cru_S rv₀ r₀ * dru + linR_crv_S ru₀ r₀ * drv

/-- Ω 行の線形化方程式の右辺、置き換え前の形（A1-10.3.3）：
    Duv δΩ = cOm_Ou·δΩ_u + cOm_Ov·δΩ_v + cOm_Om·δΩ + cOm_ruv·Duv δr
             + cOm_r·δr + cOm_W·δW。 -/
noncomputable def linRhsOm
    (Om₀ W₀ r₀ Ou₀ Ov₀ ruv₀ dOmu dOmv dOm druv dr dW : S) : S :=
  linOm_cOu_S Ov₀ Om₀ * dOmu + linOm_cOv_S Ou₀ Om₀ * dOmv
    + linOm_cOm_S Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀ * dOm
    + linOm_cruv_S Om₀ r₀ * druv
    + linOm_cr_S Om₀ ruv₀ r₀ W₀ * dr + linOm_cW_S Om₀ W₀ r₀ * dW

/-- Ω 行の線形化方程式の右辺、置き換え後の形（A1-8・A1-10.3.3）：
    Duv δr を r 行右辺で置き換えた `linOmP_*` 係数による形。 -/
noncomputable def linRhsOmP
    (Om₀ W₀ r₀ ru₀ rv₀ Ou₀ Ov₀ ruv₀ dOmu dOmv dOm dr dW dru drv : S) : S :=
  linOm_cOu_S Ov₀ Om₀ * dOmu + linOm_cOv_S Ou₀ Om₀ * dOmv
    + linOmP_cOm_S (linOm_cOm_S Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀)
        (linOm_cruv_S Om₀ r₀) (linR_cOm_S W₀ r₀) * dOm
    + linOmP_cW_S (linOm_cW_S Om₀ W₀ r₀)
        (linOm_cruv_S Om₀ r₀) (linR_cW_S Om₀ W₀ r₀) * dW
    + linOmP_cr_S (linOm_cr_S Om₀ ruv₀ r₀ W₀)
        (linOm_cruv_S Om₀ r₀) (linR_cr_S Om₀ W₀ r₀ ru₀ rv₀) * dr
    + linOmP_cru_S (linOm_cruv_S Om₀ r₀) (linR_cru_S rv₀ r₀) * dru
    + linOmP_crv_S (linOm_cruv_S Om₀ r₀) (linR_crv_S ru₀ r₀) * drv

/-- Ω 行の二形の同値（A1-10.3.3）：置き換え前の右辺の Duv δr に
    r 行右辺を代入すると、置き換え後の右辺に一致する。 -/
theorem linRhsOm_subst_r (Om₀ W₀ r₀ ru₀ rv₀ Ou₀ Ov₀ ruv₀
    dOmu dOmv dOm dr dW dru drv : S) :
    linRhsOm Om₀ W₀ r₀ Ou₀ Ov₀ ruv₀ dOmu dOmv dOm
        (linRhsR Om₀ W₀ r₀ ru₀ rv₀ dOm dW dr dru drv) dr dW
      = linRhsOmP Om₀ W₀ r₀ ru₀ rv₀ Ou₀ Ov₀ ruv₀ dOmu dOmv dOm dr dW dru drv := by
  simp only [linRhsOm, linRhsR, linRhsOmP, linOmP_cOm_S, linOmP_cW_S,
    linOmP_cr_S, linOmP_cru_S, linOmP_crv_S]
  ring

/-- 線形化拘束 δC_u（A1-10.4）：`wedgeCu` の ε¹ 係数。
    δC_u = δr_uu + cOmu·δΩ_u + cru·δr_u + cWu·δW_u + cOm·δΩ + cr·δr。 -/
noncomputable def linCu (Om₀ r₀ ru₀ Ou₀ Wu₀ druu dOmu dru dWu dOm dr : S) : S :=
  druu + linCu_cOmu_S ru₀ Om₀ * dOmu + linCu_cru_S Ou₀ Om₀ * dru
    + linCu_cWu_S Wu₀ r₀ * dWu + linCu_cOm_S Ou₀ ru₀ Om₀ * dOm
    + linCu_cr_S Wu₀ r₀ * dr

/-- 線形化拘束 δC_v（A1-10.4）：`wedgeCv` の ε¹ 係数（u/v 鏡像）。 -/
noncomputable def linCv (Om₀ r₀ rv₀ Ov₀ Wv₀ drvv dOmv drv dWv dOm dr : S) : S :=
  drvv + linCv_cOmv_S rv₀ Om₀ * dOmv + linCv_crv_S Ov₀ Om₀ * drv
    + linCv_cWv_S Wv₀ r₀ * dWv + linCv_cOm_S Ov₀ rv₀ Om₀ * dOm
    + linCv_cr_S Wv₀ r₀ * dr

end RightHandSides

section System

open CFT.WedgePropagation

variable {S : Type*} [Field S] [CharZero S]
variable (du dv : Derivation ℤ S S) (r₀ Om₀ W₀ dr dOm dW : S)

/-- 背景場の仮定の並び（A1-10.3c）と線形化方程式 3 本（A1-10.3.1〜.3.3）
    のもとでの置き換え (iii)（A1-10.5.1）：∂_v(δr_u) は r 行右辺に等しい。
    背景の発展方程式 eR₀・eOm₀・eW₀ はこの読み替えには使わないが、
    仮定の並びとして明示する（輸送恒等式 A1-10.7 で使う）。 -/
theorem lin_dv_du_dr
    (_hOm₀ : Om₀ ≠ 0) (_hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (_eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (_eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (_eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr)) :
    dv (du dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀) dOm dW dr (du dr) (dv dr) := by
  rw [← hc dr]; exact eLinR

/-- 置き換え (iv)（A1-10.5.2）：∂_v(δW_u) は W 行右辺に等しい。 -/
theorem lin_dv_du_dW
    (_hOm₀ : Om₀ ≠ 0) (_hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (_eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (_eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (_eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinW : du (dv dW) = linRhsW Om₀ W₀ r₀ dW dOm dr) :
    dv (du dW) = linRhsW Om₀ W₀ r₀ dW dOm dr := by
  rw [← hc dW]; exact eLinW

/-- 置き換え (ii)（A1-10.5.3）：∂_v(δΩ_u) は Ω 行右辺（置き換え前の形で
    読む。置き換え後の形への移行は `linRhsOm_subst_r` に任せる）に等しい。 -/
theorem lin_dv_du_dOm
    (_hOm₀ : Om₀ ≠ 0) (_hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (_eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (_eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (_eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinOm : du (dv dOm) = linRhsOm Om₀ W₀ r₀ (du Om₀) (dv Om₀) (du (dv r₀)) (du dOm) (dv dOm) dOm (du (dv dr)) dr dW) :
    dv (du dOm) = linRhsOm Om₀ W₀ r₀ (du Om₀) (dv Om₀) (du (dv r₀)) (du dOm) (dv dOm) dOm (du (dv dr)) dr dW := by
  rw [← hc dOm]; exact eLinOm

end System


section ChainTransport

open CFT.WedgePropagation

/-- r 行右辺の u 微分の jet 展開（A1-10.5.4）：`wedgeRuuv` の線形化。
    δr_uu・δΩ_u・δW_u の係数はそれぞれ `linR_cru_S`・`linR_cOm_S`・
    `linR_cW_S` に一致し、残りは係数の背景微分から来る項である。
    sympy 厳密計算（検証記録）で
    `du (linRhsR ...)` の展開と一致することを確認済み（フロート不使用）。 -/
noncomputable def linRuuv {S : Type*} [Field S] [CharZero S]
    (Om W ru rv r Ou Wu ruu dOm dW dr dru drv dOmu dWu druu : S) : S :=
  linR_cru_S rv r * druu + linR_cOm_S W r * dOmu + linR_cW_S Om W r * dWu
    + (-ruu * r⁻¹ + 2 * ru ^ 2 * (r⁻¹) ^ 2) * drv
    + (-2 * Om * (1 - W ^ 2) ^ 2 * (r⁻¹) ^ 4 + (Om + 4 * ru * rv) * (r⁻¹) ^ 2) * dru
    + (2 * W * Wu * (W ^ 2 - 1) * (r⁻¹) ^ 3 + ru * (r⁻¹) ^ 2
        - 2 * ru * (1 - W ^ 2) ^ 2 * (r⁻¹) ^ 4) * dOm
    + (8 * Om * W * ru * (1 - W ^ 2) * (r⁻¹) ^ 4
        + 2 * (Om * Wu * (3 * W ^ 2 - 1) + Ou * W * (W ^ 2 - 1)) * (r⁻¹) ^ 3) * dW
    + (8 * Om * ru * (1 - W ^ 2) ^ 2 * (r⁻¹) ^ 5
        + 2⁻¹ * (Ou + 2 * ruu * rv) * (r⁻¹) ^ 2
        - 2 * ru * (Om + 2 * ru * rv) * (r⁻¹) ^ 3
        + 3 * 2⁻¹ * (4 * Om * W * Wu * (1 - W ^ 2)
            - Ou * (1 - W ^ 2) ^ 2) * (r⁻¹) ^ 4) * dr

/-- r 行右辺の v 微分の jet 展開（A1-10.5.4 の鏡像）：u/v を入れ替えた
    `linRuuv`。 -/
noncomputable def linRvvu {S : Type*} [Field S] [CharZero S]
    (Om W rv ru r Ov Wv rvv dOm dW dr drv dru dOmv dWv drvv : S) : S :=
  linRuuv Om W rv ru r Ov Wv rvv dOm dW dr drv dru dOmv dWv drvv

variable {S : Type*} [Field S] [CharZero S]
variable (du dv : Derivation ℤ S S) (r₀ Om₀ W₀ dr dOm dW : S)

/-- 連鎖律の線形版（A1-10.5.4）：du（r 行右辺）= `linRuuv`。
    背景の r 行 eR₀（du (dv r₀) の値）と線形化 r 行 eLinR
    （du (dv δr) の値）だけを使う。非線形版は `wedge_du_ruv_chain`。 -/
theorem lin_du_linRhsR
    (_hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr)) :
    du (linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀) dOm dW dr (du dr) (dv dr))
      = linRuuv Om₀ W₀ (du r₀) (dv r₀) r₀ (du Om₀) (du W₀) (du (du r₀))
          dOm dW dr (du dr) (dv dr) (du dOm) (du dW) (du (du dr)) := by
  have hu2 : du (2⁻¹ : S) = 0 := by
    rw [deriv_inv _ _ two_ne_zero, deriv_ofNat du 2]; ring
  simp only [linRhsR, linRuuv, linR_cOm_S, linR_cW_S, linR_cr_S,
    linR_cru_S, linR_crv_S, wedgeRuv, map_add, map_sub, map_neg,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    deriv_inv _ _ hr₀, deriv_ofNat, Derivation.map_one_eq_zero,
    eR₀, eLinR, hu2, deriv_ofNat du 2, deriv_ofNat du 4,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- 連鎖律の線形版、v 側の鏡像：dv（r 行右辺）= `linRvvu`。 -/
theorem lin_dv_linRhsR
    (_hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr)) :
    dv (linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀) dOm dW dr (du dr) (dv dr))
      = linRvvu Om₀ W₀ (dv r₀) (du r₀) r₀ (dv Om₀) (dv W₀) (dv (dv r₀))
          dOm dW dr (dv dr) (du dr) (dv dOm) (dv dW) (dv (dv dr)) := by
  have hv2 : dv (2⁻¹ : S) = 0 := by
    rw [deriv_inv _ _ two_ne_zero, deriv_ofNat dv 2]; ring
  have hR' : dv (du r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀ := by
    rw [← hc r₀]; exact eR₀
  have hLinR' : dv (du dr)
      = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀) dOm dW dr (du dr) (dv dr) := by
    rw [← hc dr]; exact eLinR
  simp only [linRhsR, linRvvu, linRuuv, linR_cOm_S, linR_cW_S, linR_cr_S,
    linR_cru_S, linR_crv_S, wedgeRuv, map_add, map_sub, map_neg,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    deriv_inv _ _ hr₀, deriv_ofNat, Derivation.map_one_eq_zero,
    hR', hLinR', hv2, deriv_ofNat dv 2, deriv_ofNat dv 4,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- 置き換え (i)（A1-10.5.4）：∂_v(δr_uu) = `linRuuv`。
    du・dv の可換性で ∂_u(Duv δr) に移し、連鎖律 `lin_du_linRhsR`
    で展開する。これで置き換え 4 本（A1-10.5）が揃う。 -/
theorem lin_dv_du_du_dr
    (hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr)) :
    dv (du (du dr))
      = linRuuv Om₀ W₀ (du r₀) (dv r₀) r₀ (du Om₀) (du W₀) (du (du r₀))
          dOm dW dr (du dr) (dv dr) (du dOm) (du dW) (du (du dr)) := by
  have hcomm : dv (du (du dr)) = du (du (dv dr)) := by
    rw [← hc (du dr), ← hc dr]
  rw [hcomm, eLinR]
  exact lin_du_linRhsR du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ eR₀ eLinR

/-- 置き換え (i) の鏡像：∂_u(δr_vv) = `linRvvu`。 -/
theorem lin_du_dv_dv_dr
    (hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr)) :
    du (dv (dv dr))
      = linRvvu Om₀ W₀ (dv r₀) (du r₀) r₀ (dv Om₀) (dv W₀) (dv (dv r₀))
          dOm dW dr (dv dr) (du dr) (dv dOm) (dv dW) (dv (dv dr)) := by
  have hcomm : du (dv (dv dr)) = dv (dv (du dr)) := by
    rw [hc (dv dr), hc dr]
  have hLinR' : dv (du dr)
      = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀) dOm dW dr (du dr) (dv dr) := by
    rw [← hc dr]; exact eLinR
  rw [hcomm, hLinR']
  exact lin_dv_linRhsR du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc eR₀ eLinR

/-- 輸送恒等式の残差形（A1-10.6・A1-10.7）：∂_v δC_u − τ_u·δC_u は
    背景拘束 C_u₀ に比例する。すなわち抽象 S 版では、背景が発展
    方程式だけを満たしても輸送恒等式は立たず、背景拘束
    `wedgeCu du r₀ Om₀ W₀ = 0` が本質的に要る（トールマン背景では
    A1-1 の確認どおり成り立つ）。残差の形は sympy 厳密計算で確定
    （検証記録）。 -/
theorem lin_dv_linCu_residual
    (hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr))
    (eLinW : du (dv dW) = linRhsW Om₀ W₀ r₀ dW dOm dr)
    (eLinOm : du (dv dOm) = linRhsOm Om₀ W₀ r₀ (du Om₀) (dv Om₀)
      (du (dv r₀)) (du dOm) (dv dOm) dOm (du (dv dr)) dr dW) :
    dv (linCu Om₀ r₀ (du r₀) (du Om₀) (du W₀)
        (du (du dr)) (du dOm) (du dr) (du dW) dOm dr)
      = linTau_u_S (dv r₀) r₀
          * linCu Om₀ r₀ (du r₀) (du Om₀) (du W₀)
            (du (du dr)) (du dOm) (du dr) (du dW) dOm dr
        - (dv dr - dv r₀ * dr * r₀⁻¹) * (wedgeCu du r₀ Om₀ W₀ * r₀⁻¹) := by
  have hv2 : dv (2⁻¹ : S) = 0 := by
    rw [deriv_inv _ _ two_ne_zero, deriv_ofNat dv 2]; ring
  have h1 := lin_dv_du_du_dr du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc eR₀ eLinR
  have h2 := lin_dv_du_dOm du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc
    eR₀ eOm₀ eW₀ eLinOm
  have h3 := lin_dv_du_dr du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc
    eR₀ eOm₀ eW₀ eLinR
  have h4 := lin_dv_du_dW du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc
    eR₀ eOm₀ eW₀ eLinW
  have h5 : dv (du r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀ := by
    rw [← hc r₀]; exact eR₀
  have h6 : dv (du Om₀)
      = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀)
          (wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀) r₀ := by
    rw [← hc Om₀, eOm₀, eR₀]
  have h7 : dv (du W₀) = wedgeWuv Om₀ W₀ r₀ := by
    rw [← hc W₀]; exact eW₀
  have hb : Om₀ * Om₀⁻¹ = 1 := mul_inv_cancel₀ hOm₀
  simp only [linCu, linTau_u_S, linCu_cOmu_S, linCu_cru_S, linCu_cWu_S,
    linCu_cOm_S, linCu_cr_S, linRuuv, linRhsOm, linRhsR, linRhsW,
    linOm_cOu_S, linOm_cOv_S, linOm_cOm_S, linOm_cruv_S, linOm_cr_S,
    linOm_cW_S, linR_cOm_S, linR_cW_S, linR_cr_S, linR_cru_S, linR_crv_S,
    linW_cW_S, linW_cOm_S, linW_cr_S, wedgeCu, wedgeRuv, wedgeOuv,
    wedgeWuv, map_add, map_sub, map_neg, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, deriv_inv _ _ hOm₀,
    deriv_inv _ _ hr₀, deriv_ofNat, Derivation.map_one_eq_zero,
    h1, h2, h3, h4, h5, h6, h7, eR₀, eLinR, hv2, deriv_ofNat dv 2,
    deriv_ofNat dv 4, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (-8 * Om₀ * W₀^4 * dr * (r₀⁻¹)^5 * (du r₀) + 2 * Om₀ * W₀^4 * (du dr) * (r₀⁻¹)^4 + 8 * Om₀ * W₀^3 * dW * (r₀⁻¹)^4 * (du r₀) + 16 * Om₀ * W₀^2 * dr * (r₀⁻¹)^5 * (du r₀) - 4 * Om₀ * W₀^2 * (du dr) * (r₀⁻¹)^4 - 8 * Om₀ * W₀ * dW * (r₀⁻¹)^4 * (du r₀) - 8 * Om₀ * dr * (r₀⁻¹)^5 * (du r₀) + 2 * Om₀ * dr * (r₀⁻¹)^3 * (du r₀) + 2 * Om₀ * (du dr) * (r₀⁻¹)^4 - Om₀ * (du dr) * (r₀⁻¹)^2 + 3 * (du Om₀) * W₀^4 * dr * (r₀⁻¹)^4/2 - 2 * (du Om₀) * W₀^3 * dW * (r₀⁻¹)^3 - 3 * (du Om₀) * W₀^2 * dr * (r₀⁻¹)^4 + 2 * (du Om₀) * W₀ * dW * (r₀⁻¹)^3 + 3 * (du Om₀) * dr * (r₀⁻¹)^4/2 - (du Om₀) * dr * (r₀⁻¹)^2/2 + 2 * W₀^4 * dOm * (r₀⁻¹)^4 * (du r₀) - W₀^4 * (du dOm) * (r₀⁻¹)^3/2 - 4 * W₀^2 * dOm * (r₀⁻¹)^4 * (du r₀) + W₀^2 * (du dOm) * (r₀⁻¹)^3 + 2 * dOm * (r₀⁻¹)^4 * (du r₀) - dOm * (r₀⁻¹)^2 * (du r₀) - (du dOm) * (r₀⁻¹)^3/2 + (du dOm) * r₀⁻¹/2 + 4 * dr * (r₀⁻¹)^3 * (du r₀)^2 * (dv r₀) - 4 * (du dr) * (r₀⁻¹)^2 * (du r₀) * (dv r₀) - 2 * (dv dr) * (r₀⁻¹)^2 * (du r₀)^2 + Om₀⁻¹ * (-2 * Om₀ * W₀^4 * dOm * (r₀⁻¹)^4 * (du r₀) + 4 * Om₀ * W₀^2 * dOm * (r₀⁻¹)^4 * (du r₀) - 2 * Om₀ * dOm * (r₀⁻¹)^4 * (du r₀) + Om₀ * dOm * (r₀⁻¹)^2 * (du r₀) + (du Om₀) * W₀^4 * dOm * (r₀⁻¹)^3/2 - (du Om₀) * W₀^2 * dOm * (r₀⁻¹)^3 + (du Om₀) * dOm * (r₀⁻¹)^3/2 - (du Om₀) * dOm * r₀⁻¹/2 + 2 * dOm * (r₀⁻¹)^2 * (du r₀)^2 * (dv r₀))) * hb

/-- 輸送恒等式 ∂_v δC_u = τ_u·δC_u（A1-10.7）：背景拘束
    C_u₀ = 0 のもとで残差形から従う。非線形版は
    `wedge_cu_propagation`。 -/
theorem lin_dv_linCu
    (hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr))
    (eLinW : du (dv dW) = linRhsW Om₀ W₀ r₀ dW dOm dr)
    (eLinOm : du (dv dOm) = linRhsOm Om₀ W₀ r₀ (du Om₀) (dv Om₀)
      (du (dv r₀)) (du dOm) (dv dOm) dOm (du (dv dr)) dr dW)
    (hCu₀ : wedgeCu du r₀ Om₀ W₀ = 0) :
    dv (linCu Om₀ r₀ (du r₀) (du Om₀) (du W₀)
        (du (du dr)) (du dOm) (du dr) (du dW) dOm dr)
      = linTau_u_S (dv r₀) r₀
          * linCu Om₀ r₀ (du r₀) (du Om₀) (du W₀)
            (du (du dr)) (du dOm) (du dr) (du dW) dOm dr := by
  rw [lin_dv_linCu_residual du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc
    eR₀ eOm₀ eW₀ eLinR eLinW eLinOm, hCu₀]
  simp

/-- 輸送恒等式の残差形、v 側の鏡像（A1-10.8）：∂_u δC_v − τ_v·δC_v
    は背景拘束 C_v₀ に比例する。 -/
theorem lin_du_linCv_residual
    (hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr))
    (eLinW : du (dv dW) = linRhsW Om₀ W₀ r₀ dW dOm dr)
    (eLinOm : du (dv dOm) = linRhsOm Om₀ W₀ r₀ (du Om₀) (dv Om₀)
      (du (dv r₀)) (du dOm) (dv dOm) dOm (du (dv dr)) dr dW) :
    du (linCv Om₀ r₀ (dv r₀) (dv Om₀) (dv W₀)
        (dv (dv dr)) (dv dOm) (dv dr) (dv dW) dOm dr)
      = linTau_v_S (du r₀) r₀
          * linCv Om₀ r₀ (dv r₀) (dv Om₀) (dv W₀)
            (dv (dv dr)) (dv dOm) (dv dr) (dv dW) dOm dr
        - (du dr - du r₀ * dr * r₀⁻¹) * (wedgeCv dv r₀ Om₀ W₀ * r₀⁻¹) := by
  have hu2 : du (2⁻¹ : S) = 0 := by
    rw [deriv_inv _ _ two_ne_zero, deriv_ofNat du 2]; ring
  have h1 := lin_du_dv_dv_dr du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc eR₀ eLinR
  have h6 : du (dv Om₀)
      = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀)
          (wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀) r₀ := by
    rw [eOm₀, eR₀]
  have hb : Om₀ * Om₀⁻¹ = 1 := mul_inv_cancel₀ hOm₀
  simp only [linCv, linTau_v_S, linCv_cOmv_S, linCv_crv_S, linCv_cWv_S,
    linCv_cOm_S, linCv_cr_S, linRvvu, linRuuv, linRhsOm, linRhsR, linRhsW,
    linOm_cOu_S, linOm_cOv_S, linOm_cOm_S, linOm_cruv_S, linOm_cr_S,
    linOm_cW_S, linR_cOm_S, linR_cW_S, linR_cr_S, linR_cru_S, linR_crv_S,
    linW_cW_S, linW_cOm_S, linW_cr_S, wedgeCv, wedgeRuv, wedgeOuv,
    wedgeWuv, map_add, map_sub, map_neg, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, deriv_inv _ _ hOm₀,
    deriv_inv _ _ hr₀, deriv_ofNat, Derivation.map_one_eq_zero,
    h1, h6, eR₀, eW₀, eLinR, eLinW, eLinOm, hu2, deriv_ofNat du 2,
    deriv_ofNat du 4, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (-8 * Om₀ * W₀^4 * dr * (r₀⁻¹)^5 * (dv r₀) + 2 * Om₀ * W₀^4 * (dv dr) * (r₀⁻¹)^4 + 8 * Om₀ * W₀^3 * dW * (r₀⁻¹)^4 * (dv r₀) + 16 * Om₀ * W₀^2 * dr * (r₀⁻¹)^5 * (dv r₀) - 4 * Om₀ * W₀^2 * (dv dr) * (r₀⁻¹)^4 - 8 * Om₀ * W₀ * dW * (r₀⁻¹)^4 * (dv r₀) - 8 * Om₀ * dr * (r₀⁻¹)^5 * (dv r₀) + 2 * Om₀ * dr * (r₀⁻¹)^3 * (dv r₀) + 2 * Om₀ * (dv dr) * (r₀⁻¹)^4 - Om₀ * (dv dr) * (r₀⁻¹)^2 + 3 * (dv Om₀) * W₀^4 * dr * (r₀⁻¹)^4/2 - 2 * (dv Om₀) * W₀^3 * dW * (r₀⁻¹)^3 - 3 * (dv Om₀) * W₀^2 * dr * (r₀⁻¹)^4 + 2 * (dv Om₀) * W₀ * dW * (r₀⁻¹)^3 + 3 * (dv Om₀) * dr * (r₀⁻¹)^4/2 - (dv Om₀) * dr * (r₀⁻¹)^2/2 + 2 * W₀^4 * dOm * (r₀⁻¹)^4 * (dv r₀) - W₀^4 * (dv dOm) * (r₀⁻¹)^3/2 - 4 * W₀^2 * dOm * (r₀⁻¹)^4 * (dv r₀) + W₀^2 * (dv dOm) * (r₀⁻¹)^3 + 2 * dOm * (r₀⁻¹)^4 * (dv r₀) - dOm * (r₀⁻¹)^2 * (dv r₀) - (dv dOm) * (r₀⁻¹)^3/2 + (dv dOm) * r₀⁻¹/2 + 4 * dr * (r₀⁻¹)^3 * (du r₀) * (dv r₀)^2 - 2 * (du dr) * (r₀⁻¹)^2 * (dv r₀)^2 - 4 * (dv dr) * (r₀⁻¹)^2 * (du r₀) * (dv r₀) + Om₀⁻¹ * (-2 * Om₀ * W₀^4 * dOm * (r₀⁻¹)^4 * (dv r₀) + 4 * Om₀ * W₀^2 * dOm * (r₀⁻¹)^4 * (dv r₀) - 2 * Om₀ * dOm * (r₀⁻¹)^4 * (dv r₀) + Om₀ * dOm * (r₀⁻¹)^2 * (dv r₀) + (dv Om₀) * W₀^4 * dOm * (r₀⁻¹)^3/2 - (dv Om₀) * W₀^2 * dOm * (r₀⁻¹)^3 + (dv Om₀) * dOm * (r₀⁻¹)^3/2 - (dv Om₀) * dOm * r₀⁻¹/2 + 2 * dOm * (r₀⁻¹)^2 * (du r₀) * (dv r₀)^2)) * hb

/-- 輸送恒等式 ∂_u δC_v = τ_v·δC_v（A1-10.8）：背景拘束
    C_v₀ = 0 のもとで残差形から従う。非線形版は
    `wedge_cv_propagation`。 -/
theorem lin_du_linCv
    (hOm₀ : Om₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hc : ∀ f, du (dv f) = dv (du f))
    (eR₀ : du (dv r₀) = wedgeRuv Om₀ W₀ (du r₀) (dv r₀) r₀)
    (eOm₀ : du (dv Om₀) = wedgeOuv Om₀ W₀ (du Om₀) (dv Om₀) (du (dv r₀)) r₀)
    (eW₀ : du (dv W₀) = wedgeWuv Om₀ W₀ r₀)
    (eLinR : du (dv dr) = linRhsR Om₀ W₀ r₀ (du r₀) (dv r₀)
      dOm dW dr (du dr) (dv dr))
    (eLinW : du (dv dW) = linRhsW Om₀ W₀ r₀ dW dOm dr)
    (eLinOm : du (dv dOm) = linRhsOm Om₀ W₀ r₀ (du Om₀) (dv Om₀)
      (du (dv r₀)) (du dOm) (dv dOm) dOm (du (dv dr)) dr dW)
    (hCv₀ : wedgeCv dv r₀ Om₀ W₀ = 0) :
    du (linCv Om₀ r₀ (dv r₀) (dv Om₀) (dv W₀)
        (dv (dv dr)) (dv dOm) (dv dr) (dv dW) dOm dr)
      = linTau_v_S (du r₀) r₀
          * linCv Om₀ r₀ (dv r₀) (dv Om₀) (dv W₀)
            (dv (dv dr)) (dv dOm) (dv dr) (dv dW) dOm dr := by
  rw [lin_du_linCv_residual du dv r₀ Om₀ W₀ dr dOm dW hOm₀ hr₀ hc
    eR₀ eOm₀ eW₀ eLinR eLinW eLinOm, hCv₀]
  simp

end ChainTransport

end CFT.WedgeLinear
