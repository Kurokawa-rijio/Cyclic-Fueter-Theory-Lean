/-
  球対称な EYM の正準形式・量子の拘束と、既知の解・重力理論との照合の組立て
  （G = 1 を基本とし、JT の密度でのみ G を残す）。

  * XV.12：質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) の微分 M′ と物質の項との
    差は、拘束 H、H_x の一つの線形結合に等しい。したがって質量の形の式は
    その結合が消えることと同値であり、片方の拘束と合わせれば、係数が
    消えないところでもう片方の拘束が従う。
  * XV.13：拘束のもとで、質量の変数（F = r′²/Λ² − P_Λ²/r²、
    P_M = ΛP_Λ/(rF)、F ≠ 0）での M′ の式を導く。帽子の形では拘束の組は
    Ω の振動子の式 Ω_η² + Ω² − ℓ² = 0 と同値になる。首の側では
    Ψ = cos(kσ + κθ) の混合微分 ∂_σ∂_θΨ = −kκΨ を、kκ = 4c² の場合に
    −4c²Ψ の形で述べる。
  * XV.15：物質のない切り口では M′ = 0 かつ r′²/Λ² − P_Λ²/r² = 1 − 2M/r。
    W = 0 では M = m + ℓ²/(2r) の u 微分のジェットが消え、
    1 − 2M/r + ℓ²/r² = 1 − 2m/r。
  * XV.16：Φ = ℓ²(1 + φ) での縮約した密度 (ΦR + U(Φ))/(4G) は、位相の項
    (ℓ²/4G)R と JT の項 (ℓ²/4G)φ(R + 2/ℓ²) と、余り
    −(1/4G)·2φ²/(1 + φ) の和に厳密に等しい。
  * XV.17：F = (r − r₊)(r − ℓ²/r₊)/r² の地平線での傾きから温度
    T = F′(r₊)/(4π) を作ると、M = (r₊ + ℓ²/r₊)/2 について
    dM/dr₊ = T·(2πr₊) が成り立つ。Schwarzschild の場合
    （r₊ = 2M、もう一方の根は 0）では T = 1/(8πM)。

  正準形式の導出、拘束の代数が閉じること、演算子の順序と正則化、
  温度の規則 T = F′(r₊)/(4π) 自体、面積則 S = πr₊² の同定は、
  ここでは証明せず、仮定と読み替えの範囲として明記する。
-/
import CFT.Spherical.SphericalCanonicalAction
import CFT.Quantum.QuantumSphericalWDW
import CFT.Quantum.JTFromReduction
import CFT.Unification.FamousEquationsCheck

open Real

namespace CFT.CanonicalQuantumFamous

/-! ### XV.12 正準形式と拘束の質量の形 -/

/-- 種類：組立て定理（XV.12、質量の形の欠陥恒等式）。
    強さ：点ごとのジェットの恒等式。M′ は質量
    M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) の x 微分のジェットであり、
    関数としての微分や大域の主張は含めない。正準形式の導出と拘束の
    代数が閉じることは主張の外。
    仮定：r ≠ 0、Λ ≠ 0。H_m は物質のハミルトニアン密度の値として置く。
    結論：M′ − [(r′/Λ)H_m + (P_Λ/(rΛ))P_W W′]
    = −(r′/Λ)H − (P_Λ/(rΛ))H_x。ここで H、H_x は重力の部分と物質の
    部分の和である -/
theorem xv12_mass_constraint_defect
    (r r1 r2 L L1 PL PL1 Pr Hm PW W1 : ℝ) (hr : r ≠ 0) (hL : L ≠ 0) :
    (PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2) + r1 / 2 * (1 - r1 ^ 2 / L ^ 2)
        - r * r1 * r2 / L ^ 2 + r * r1 ^ 2 * L1 / L ^ 3)
      - ((r1 / L) * Hm + (PL / (r * L)) * (PW * W1))
    = -(r1 / L) * ((-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
          - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2) + Hm)
      - (PL / (r * L)) * ((Pr * r1 - L * PL1) + PW * W1) := by
  have idt := CFT.CAN.can_mass_identity r r1 r2 L L1 PL PL1 Pr hr hL
  linear_combination idt

/-- 種類：組立て定理（XV.12、質量の形と拘束の結合の同値）。
    強さ：質量の形の式一本が述べるのは、拘束 H、H_x の線形結合
    (r′/Λ)H + (P_Λ/(rΛ))H_x が消えることだけであり、拘束の組そのもの
    との同値ではない。その区別を型に残す。
    仮定：r ≠ 0、Λ ≠ 0。
    結論：M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ であることと、
    (r′/Λ)H + (P_Λ/(rΛ))H_x = 0 であることは同値 -/
theorem xv12_mass_eq_iff_combination
    (r r1 r2 L L1 PL PL1 Pr Hm PW W1 : ℝ) (hr : r ≠ 0) (hL : L ≠ 0) :
    (PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2) + r1 / 2 * (1 - r1 ^ 2 / L ^ 2)
        - r * r1 * r2 / L ^ 2 + r * r1 ^ 2 * L1 / L ^ 3
      = (r1 / L) * Hm + (PL / (r * L)) * (PW * W1))
    ↔ (r1 / L) * ((-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
          - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2) + Hm)
        + (PL / (r * L)) * ((Pr * r1 - L * PL1) + PW * W1) = 0 := by
  have h := xv12_mass_constraint_defect r r1 r2 L L1 PL PL1 Pr Hm PW W1 hr hL
  constructor <;> intro hh <;> linarith [h, hh]

/-- 種類：組立て定理（XV.12、質量の形からの拘束の回復、その一）。
    強さ：質量の形の式と運動量拘束 H_x = 0 を合わせると、r′ ≠ 0 の
    ところでハミルトニアン拘束 H = 0 が従う。r′ = 0 のところでは
    この回復は成り立たない。
    仮定：r ≠ 0、Λ ≠ 0、r′ ≠ 0、質量の形の式、H_x = 0。
    結論：H = 0 -/
theorem xv12_H_of_mass_eq_Hx
    (r r1 r2 L L1 PL PL1 Pr Hm PW W1 : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (hr1 : r1 ≠ 0)
    (hmass : PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2)
        + r1 / 2 * (1 - r1 ^ 2 / L ^ 2) - r * r1 * r2 / L ^ 2
        + r * r1 ^ 2 * L1 / L ^ 3
      = (r1 / L) * Hm + (PL / (r * L)) * (PW * W1))
    (hHx : (Pr * r1 - L * PL1) + PW * W1 = 0) :
    (-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
        - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2) + Hm = 0 := by
  have hiff := (xv12_mass_eq_iff_combination r r1 r2 L L1 PL PL1 Pr Hm PW W1
    hr hL).mp hmass
  rw [hHx, mul_zero, add_zero] at hiff
  exact (mul_eq_zero.mp hiff).resolve_left (div_ne_zero hr1 hL)

/-- 種類：組立て定理（XV.12、質量の形からの拘束の回復、その二）。
    強さ：質量の形の式とハミルトニアン拘束 H = 0 を合わせると、
    P_Λ ≠ 0 のところで運動量拘束 H_x = 0 が従う。P_Λ = 0 のところでは
    この回復は成り立たない。
    仮定：r ≠ 0、Λ ≠ 0、P_Λ ≠ 0、質量の形の式、H = 0。
    結論：H_x = 0 -/
theorem xv12_Hx_of_mass_eq_H
    (r r1 r2 L L1 PL PL1 Pr Hm PW W1 : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (hPL : PL ≠ 0)
    (hmass : PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2)
        + r1 / 2 * (1 - r1 ^ 2 / L ^ 2) - r * r1 * r2 / L ^ 2
        + r * r1 ^ 2 * L1 / L ^ 3
      = (r1 / L) * Hm + (PL / (r * L)) * (PW * W1))
    (hH : (-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
        - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2) + Hm = 0) :
    (Pr * r1 - L * PL1) + PW * W1 = 0 := by
  have hiff := (xv12_mass_eq_iff_combination r r1 r2 L L1 PL PL1 Pr Hm PW W1
    hr hL).mp hmass
  rw [hH, mul_zero, zero_add] at hiff
  exact (mul_eq_zero.mp hiff).resolve_left
    (div_ne_zero hPL (mul_ne_zero hr hL))

/-! ### XV.13 量子の方程式：質量の変数、帽子、首 -/

/-- 種類：組立て定理（XV.13、拘束の質量の変数での形）。
    強さ：古典の拘束 H = 0、H_x = 0 のもとでの点ごとのジェットの式。
    量子化（P → −iδ/δ(·)）、演算子の順序、正則化は主張に含めず、
    F = 0 の首の上ではこの変数は使えないことを仮定 F ≠ 0 として残す。
    物質の密度は H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²)
    と置く。
    仮定：r ≠ 0、Λ ≠ 0、ℓ ≠ 0、F ≠ 0、F = r′²/Λ² − P_Λ²/r²、
    P_M = ΛP_Λ/(rF)、H = 0、H_x = 0。
    結論：M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]
    /(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²) -/
theorem xv13_mass_variable_constraint
    (r r1 r2 L L1 PL PL1 Pr PW W W1 l F PM : ℝ)
    (hr : r ≠ 0) (hL : L ≠ 0) (hl : l ≠ 0) (hF0 : F ≠ 0)
    (hF : F = r1 ^ 2 / L ^ 2 - PL ^ 2 / r ^ 2)
    (hPM : PM = L * PL / (r * F))
    (hH : (-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
          - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2)
        + (PW ^ 2 / (4 * l ^ 2 * L) + l ^ 2 * W1 ^ 2 / L
          + l ^ 2 * L * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) = 0)
    (hHx : (Pr * r1 - L * PL1) + PW * W1 = 0) :
    PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2) + r1 / 2 * (1 - r1 ^ 2 / L ^ 2)
        - r * r1 * r2 / L ^ 2 + r * r1 ^ 2 * L1 / L ^ 3
      = (r1 * (PW ^ 2 / (4 * l ^ 2) + l ^ 2 * W1 ^ 2) + F * PM * PW * W1)
          / (r1 ^ 2 / F - F * PM ^ 2)
        + r1 * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) := by
  have hmc := CFT.CAN.can_mass_constraint r r1 r2 L L1 PL PL1 Pr
    (PW ^ 2 / (4 * l ^ 2 * L) + l ^ 2 * W1 ^ 2 / L
      + l ^ 2 * L * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) PW W1 hr hL hH hHx
  have hΛ := CFT.QS.qs_kuchar_Lambda r r1 L PL F PM hr hL hF0 hF hPM
  have hcross := CFT.QS.qs_kuchar_cross r L PL F PM hr hL hF0 hPM
  rw [hmc, hcross, hΛ]
  field_simp
  ring

/-- 種類：組立て定理（XV.13、帽子の形での拘束の組）。
    強さ：帽子の形 Λ = Ω、r = Ω sin χ、W = cos χ、P_W = 0、
    P_Λ = −Ω_η sin²χ、P_r = −2Ω_η sin χ を入れた後の点ごとの式であり、
    s = sin χ、c = cos χ と置く。sin²χ + cos²χ = 1 の使用は部品の側に
    あり、ここでは s ≠ 0 のところで拘束の組が Ω の振動子の式と同値で
    あることだけを述べる。量子化と演算子の順序は主張の外。
    仮定：Ω ≠ 0、s ≠ 0、ℓ ≠ 0。
    結論：帽子の形での H = 0 かつ H_x = 0 であることと、
    Ω_η² + Ω² − ℓ² = 0 であることは同値 -/
theorem xv13_cap_constraints_iff (Om Oe s c l : ℝ)
    (hO : Om ≠ 0) (hs : s ≠ 0) (hl : l ≠ 0) :
    (-(-2 * Oe * s) * (-Oe * s ^ 2) / (Om * s)
        + Om * (-Oe * s ^ 2) ^ 2 / (2 * (Om * s) ^ 2)
        + (Om * s) * (-(Om * s)) / Om + Om ^ 2 * (1 - s ^ 2) / (2 * Om)
        - Om / 2 + l ^ 2 * s ^ 2 / Om
        + l ^ 2 * Om * (s ^ 2) ^ 2 / (2 * (Om * s) ^ 2) = 0
      ∧ (-2 * Oe * s) * (Om * c) - Om * (-2 * Oe * s * c) = 0)
    ↔ Oe ^ 2 + Om ^ 2 - l ^ 2 = 0 := by
  rw [CFT.QS.qs_cap_H Om Oe s l hO hs hl, CFT.QS.qs_cap_Hx Om Oe s c]
  constructor
  · intro h
    have hfac : -(3 * s ^ 2 / (2 * Om)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
        (mul_ne_zero (by norm_num) hO))
    exact (mul_eq_zero.mp h.1).resolve_left hfac
  · intro h
    rw [h]
    simp

/-- 種類：組立て定理（XV.13、首の側の混合微分）。
    強さ：明示した関数 Ψ(σ, θ) = cos(kσ + κθ) についての混合微分の式。
    首の側の拘束がこの方程式になること、演算子の順序の選択は主張の外に
    置き、kκ = 4c² を仮定として与える。
    仮定：kκ = 4c²。
    結論：∂_σ(∂_θΨ) = −4c²Ψ（点ごと、微分は通常の導関数） -/
theorem xv13_neck_mixed_deriv (k κ c σ θ : ℝ) (hk : k * κ = 4 * c ^ 2) :
    HasDerivAt (fun σ' => deriv (fun θ' => cos (k * σ' + κ * θ')) θ)
      (-4 * c ^ 2 * cos (k * σ + κ * θ)) σ := by
  have hfun : (fun σ' => deriv (fun θ' => cos (k * σ' + κ * θ')) θ)
      = fun σ' => -κ * sin (k * σ' + κ * θ) :=
    funext fun σ' => (CFT.QS.qs_dtheta k κ σ' θ).deriv
  rw [hfun]
  have h := CFT.QS.qs_dsigma k κ σ θ
  convert h using 1
  linear_combination cos (k * σ + κ * θ) * hk

/-! ### XV.15 Birkhoff、Schwarzschild、Reissner–Nordström -/

/-- 種類：組立て定理（XV.15、物質のない切り口での質量）。
    強さ：点ごとのジェットの式。M′ = 0 は切り口の一点での値であり、
    切り口全体で M が定数であることは、微分が区間全体で消えることと
    合わせて初めて従うため、ここには含めない。物質がないことは
    H_m = 0、W′ = 0 として仮定に置き、W² = 1 からこれらが出ることは
    主張しない。r′²/Λ² − P_Λ²/r² を |∇r|² と読む同定も主張の外。
    仮定：r ≠ 0、Λ ≠ 0、H = 0（H_m = 0）、H_x = 0（W′ = 0）。
    結論：M′ = 0 かつ r′²/Λ² − P_Λ²/r² = 1 − 2M/r、ただし
    M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) -/
theorem xv15_birkhoff_slice_mass_F
    (r r1 r2 L L1 PL PL1 Pr PW : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (hH : (-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
          - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2) + 0 = 0)
    (hHx : (Pr * r1 - L * PL1) + PW * 0 = 0) :
    (PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2) + r1 / 2 * (1 - r1 ^ 2 / L ^ 2)
        - r * r1 * r2 / L ^ 2 + r * r1 ^ 2 * L1 / L ^ 3 = 0)
    ∧ r1 ^ 2 / L ^ 2 - PL ^ 2 / r ^ 2
        = 1 - 2 * (PL ^ 2 / (2 * r) + r / 2 * (1 - r1 ^ 2 / L ^ 2)) / r :=
  ⟨CFT.FAM.fam_birkhoff_slice r r1 r2 L L1 PL PL1 Pr PW hr hL hH hHx,
    CFT.CAN.can_F r r1 L PL hr hL⟩

/-- 種類：組立て定理（XV.15、W = 0 での質量と F）。
    強さ：点ごとのジェットの式。第一の等式は W = 0 での m_u のジェットと
    ℓ²/(2r) の u 微分のジェットの和が消えること、すなわち
    M = m + ℓ²/(2r) の u 微分が消えることのジェットの形であり、
    M が定数であること自体は含めない。F を計量の関数と読む同定も
    主張の外。
    仮定：r ≠ 0。
    結論：W = 0 での M の u 微分のジェットは 0、かつ
    1 − 2M/r + ℓ²/r² = 1 − 2m/r（M = m + ℓ²/(2r)） -/
theorem xv15_rn_mass_F (r ru rv Om m l : ℝ) (hr : r ≠ 0) :
    ((-2 * l ^ 2 * (0 : ℝ) ^ 2 * rv / Om
        + ru * l ^ 2 * (1 - (0 : ℝ) ^ 2) ^ 2 / (2 * r ^ 2))
      + -(l ^ 2 * ru) / (2 * r ^ 2) = 0)
    ∧ 1 - 2 * (m + l ^ 2 / (2 * r)) / r + l ^ 2 / r ^ 2 = 1 - 2 * m / r :=
  ⟨CFT.FAM.fam_rn_mass r ru rv Om l, by field_simp <;> ring⟩

/-! ### XV.16 JT 重力 -/

/-- 種類：組立て定理（XV.16、首の近くの JT の密度、余りまで厳密）。
    強さ：Φ = ℓ²(1 + φ) での縮約した密度 (ΦR + U(Φ))/(4G) の厳密な
    分解であり、一次の近似ではない。運動項 (∇Φ)²/(2Φ) と境界の項は
    含めず、作用の積分の形への読み替えも主張しない。位相の項の係数
    ℓ²/(4G) に 4π を掛けると πℓ²/G になることは部品の側にある。
    仮定：ℓ ≠ 0、G ≠ 0、1 + φ ≠ 0。U(Φ) = 2 − 2ℓ²/Φ。
    結論：(ΦR + U(Φ))/(4G) = (ℓ²/4G)R + (ℓ²/4G)φ(R + 2/ℓ²)
    − (1/4G)·2φ²/(1 + φ)（Φ = ℓ²(1 + φ)） -/
theorem xv16_jt_density_expansion (l G R φ : ℝ)
    (hl : l ≠ 0) (hG : G ≠ 0) (hφ : 1 + φ ≠ 0) :
    (l ^ 2 * (1 + φ) * R + CFT.JT.U l (l ^ 2 * (1 + φ))) / (4 * G)
      = l ^ 2 / (4 * G) * R + l ^ 2 / (4 * G) * φ * (R + 2 / l ^ 2)
        - 1 / (4 * G) * (2 * φ ^ 2 / (1 + φ)) := by
  have h := CFT.JT.jt_expansion l R φ hl hφ
  have hdiv : (l ^ 2 * (1 + φ) * R + CFT.JT.U l (l ^ 2 * (1 + φ))) / (4 * G)
      = (l ^ 2 * R + φ * (l ^ 2 * R + 2) - 2 * φ ^ 2 / (1 + φ)) / (4 * G) := by
    rw [h]
  rw [hdiv]
  field_simp
  ring

/-! ### XV.17 熱力学：傾き、温度、第一法則 -/

/-- 種類：組立て定理（XV.17、地平線の傾きから第一法則へ）。
    強さ：温度は T = F′(r₊)/(4π) と定義して置く。周期の規則からこの
    温度が出ること、S = πr₊² をエントロピーと読む同定は主張の外であり、
    第一法則は r₊ についての微分の恒等式 dM/dr₊ = T·(2πr₊) の形で
    述べる。もう一方の根が ℓ²/r₊ であること（r₊r₋ = ℓ²）は、関数の
    形として仮定に組み込む。
    仮定：r₊ ≠ 0。F(r) = (r − r₊)(r − ℓ²/r₊)/r²、
    M = (r₊ + ℓ²/r₊)/2。
    結論：F′(r₊) = (r₊ − ℓ²/r₊)/r₊²（微分の値として）、かつ
    dM/dr₊ = (1 − ℓ²/r₊²)/2 = T·(2πr₊)、ただし T = F′(r₊)/(4π) -/
theorem xv17_rn_first_law_from_slope (rp l : ℝ) (hrp : rp ≠ 0) :
    HasDerivAt (fun r => (r - rp) * (r - l ^ 2 / rp) / (r * r))
        ((rp - l ^ 2 / rp) / (rp * rp)) rp
    ∧ (1 - l ^ 2 / rp ^ 2) / 2
        = (((rp - l ^ 2 / rp) / (rp * rp)) / (4 * π)) * (2 * π * rp) :=
  ⟨CFT.FAM.fam_hawking_slope rp (l ^ 2 / rp) hrp,
    CFT.FAM.fam_first_law rp l hrp⟩

/-- 種類：組立て定理（XV.17、Schwarzschild の温度）。
    強さ：温度は T = F′(2M)/(4π) と定義して置く。周期の規則自体は
    主張の外。
    仮定：M ≠ 0。F(r) = (r − 2M)r/r²。
    結論：F′(2M) = (2M)/(2M)²（微分の値として）、かつ T = 1/(8πM) -/
theorem xv17_schwarzschild_temperature_from_slope (M : ℝ) (hM : M ≠ 0) :
    HasDerivAt (fun r => (r - 2 * M) * (r - 0) / (r * r))
        ((2 * M - 0) / ((2 * M) * (2 * M))) (2 * M)
    ∧ ((2 * M - 0) / ((2 * M) * (2 * M))) / (4 * π) = 1 / (8 * π * M) :=
  ⟨CFT.FAM.fam_hawking_slope (2 * M) 0 (mul_ne_zero (by norm_num) hM),
    CFT.FAM.fam_schw_T M hM⟩

end CFT.CanonicalQuantumFamous
