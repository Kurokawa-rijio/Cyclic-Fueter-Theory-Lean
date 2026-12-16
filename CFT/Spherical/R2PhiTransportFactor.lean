import CFT.Spherical.R2PhiJetTransport
import CFT.Spherical.R2PhiVSplit

/-
  PHI-0.94-d2b1b1b5 の細分:
  輸送の区間積分による対角ジェット認定（重い）を、
  (i) 積分因子の厳密形、(ii) 積分値の bound からジェットの bound への
  組立て、(iii) ジェット bound から ∂_vΦ ≤ -17/20 への組立て、
  に分ける。本モジュールは (i)(ii)(iii) の条件付き組立てを証明する。
  残る重い本体は 1 階ジェットの区間評価とソース積分の区間評価
  （新葉 d2b1b1b5a / b5b）であり、本モジュールはそれを主張しない。

  物理: 球対称 EYM くさびの実際の解で、Ω_vv の u-輸送は
  ∂_u Ω_vv = (Ω_u/Ω)·Ω_vv + S_Ω（R2PhiJetTransport）であり、
  積分因子は 1/Ω そのもの: ∂_u(Ω_vv/Ω) = S_Ω/Ω。
  W_vv の輸送 ∂_u W_vv = S_W には斉次項がない。
  ∂_vΦ = (q_u/Ω)·Ω_vv + c_W·W_vv + restTerm（c_W ≥ 0、q_u ≤ 0 の
  対角レジーム）なので、Ω_vv の下界・W_vv の上界・restTerm の上界が
  ∂_vΦ の上界を与える。格子診断（u=0.87）: 三項 -0.2915, -0.3537,
  -0.5169、和 -1.1621、目標 -0.85 への余裕 0.3121（診断であって証明でない）。
-/

namespace CFT.R2PhiTransportFactor

/-- (i) 積分因子: y' = (Ω'/Ω)·y + S なら (y/Ω)' = S/Ω。 -/
theorem hasDerivAt_jet_div_om {y Om S : ℝ → ℝ} {u Ou : ℝ}
    (hOm_ne : Om u ≠ 0)
    (hy : HasDerivAt y ((Ou / Om u) * y u + S u) u)
    (hOm : HasDerivAt Om Ou u) :
    HasDerivAt (fun t => y t / Om t) (S u / Om u) u := by
  have h := hy.div hOm hOm_ne
  convert h using 1
  field_simp
  ring

/-- (ii-a) Ω_vv の下界組立て: Ω_vv = Ω·(初期商 + 積分) で Ω > 0、
    括弧内 ≥ B なら Ω_vv ≥ Ω·B。 -/
theorem omvv_ge_of_factor {Om y init I B : ℝ}
    (hOm : 0 < Om) (hy : y = Om * (init + I)) (hB : B ≤ init + I) :
    Om * B ≤ y := by
  rw [hy]
  exact mul_le_mul_of_nonneg_left hB hOm.le

/-- (ii-b) W_vv の上界組立て: W_vv = 初期値 + 積分、積分 ≤ B。 -/
theorem wvv_le_of_integral {w init I B : ℝ}
    (hw : w = init + I) (hB : I ≤ B) :
    w ≤ init + B := by
  rw [hw]; linarith

/-- (ii-c) W_vv の下界組立て（d3a1b 側でも使う）。 -/
theorem wvv_ge_of_integral {w init I B : ℝ}
    (hw : w = init + I) (hB : B ≤ I) :
    init + B ≤ w := by
  rw [hw]; linarith

/-- 係数の符号: q_u ≤ 0、Ω > 0 なら q_u/Ω ≤ 0。 -/
theorem coeff_omvv_nonpos {qu Om : ℝ} (hqu : qu ≤ 0) (hOm : 0 < Om) :
    qu / Om ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hqu hOm.le

/-- (iii) ∂_vΦ ≤ -17/20 の組立て: 係数 a ≤ 0 と Ω_vv ≥ m1、
    係数 c ≥ 0 と W_vv ≤ m2、restTerm ≤ R、かつ
    a·m1 + c·m2 + R ≤ -17/20 なら三項和 ≤ -17/20。 -/
theorem phiv_le_of_jet_bounds {a c y w rest m1 m2 R : ℝ}
    (ha : a ≤ 0) (hc : 0 ≤ c)
    (hy : m1 ≤ y) (hw : w ≤ m2) (hrest : rest ≤ R)
    (hsum : a * m1 + c * m2 + R ≤ -17 / 20) :
    a * y + c * w + rest ≤ -17 / 20 := by
  have h1 : a * y ≤ a * m1 := mul_le_mul_of_nonpos_left hy ha
  have h2 : c * w ≤ c * m2 := mul_le_mul_of_nonneg_left hw hc
  linarith

/-- (iii') 一般の目標値版（B(u) が u 依存の場合）。 -/
theorem phiv_le_of_jet_bounds_gen {a c y w rest m1 m2 R T : ℝ}
    (ha : a ≤ 0) (hc : 0 ≤ c)
    (hy : m1 ≤ y) (hw : w ≤ m2) (hrest : rest ≤ R)
    (hsum : a * m1 + c * m2 + R ≤ T) :
    a * y + c * w + rest ≤ T := by
  have h1 : a * y ≤ a * m1 := mul_le_mul_of_nonpos_left hy ha
  have h2 : c * w ≤ c * m2 := mul_le_mul_of_nonneg_left hw hc
  linarith

/-- 診断値の算術（格子 u=0.87 の三項、証明ではない）:
    -2915/10000 - 3537/10000 - 5169/10000 = -11621/10000 ≤ -17/20。 -/
theorem diag_split_arith :
    (-2915 : ℝ) / 10000 + (-3537) / 10000 + (-5169) / 10000
      = -11621 / 10000 ∧ (-11621 : ℝ) / 10000 ≤ -17 / 20 := by
  constructor <;> norm_num

end CFT.R2PhiTransportFactor
