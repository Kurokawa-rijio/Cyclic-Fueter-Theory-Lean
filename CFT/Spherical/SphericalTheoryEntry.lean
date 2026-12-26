/-
  XV.29：球対称な Einstein–Yang–Mills–Dirac の理論の入口。部門ごとの見出しの定理そのものを、一つの定理の連言に束ねる。

  作用        IX.0（4 次元の作用の第一変分 ⇔ 五つの方程式 ⇔ 4 次元の全成分）、二重ヌルの座標の三つの運動方程式、IX.10（S² の積分と 2 次元のディラトンの作用）
  正準形式    XV.12（4 次元の作用から H と H_x、拘束の代数）
  量子の方程式（一様な部分だけ） XV.8 (c)（作用から一様な部分の Wheeler–DeWitt 方程式、その状態の空間）
  残る対称性  XV.6（座標の取り直しの sl(2,ℝ)、帽子の剛性）、首の選択 XV.7
  有名な方程式 XV.15（Birkhoff、Reissner–Nordström）、XV.16（JT）、XV.17（ブラックホールの熱力学）
  Dirac 場    XV.21（4 次元から 2 次元への縮約と準位）、XV.27（EYM–Dirac の全成分の縮約と整合性）
  熱力学      XV.28（円錐の角、温度、第二法則）
  ダンベルの形 XIII.4-B（円の方程式の解の全体、閉じた切り口）
  接合        XIII.4-A（帽子と首の接合の場所と滑らかさ、管、ヌルの跳び）、空間的・時間的・ヌルの接合の分類
  各部門の仮定と範囲は、それぞれの定理のもの（XV.15〜17、XV.28 と接合の二つは、質量の式や曲率の積分などを仮定した形）。新しい内容は足さない（量子の方程式の全体 XV.13 は含まない）。
-/
import CFT.SphericalTheory
import CFT.Quantum.ReducedActionFourDim
import CFT.Quantum.SphericalReductionIntegral
import CFT.Quantum.ConstraintAlgebra
import CFT.Quantum.UniformModeStates
import CFT.Quantum.UniformActionWdw
import CFT.Quantum.ResidualGauge
import CFT.Quantum.NeckUniqueOnStrip
import CFT.Unification.XV15HeadlineAssembly
import CFT.Unification.XV16HeadlineAssembly
import CFT.Unification.XV17HeadlineAssembly
import CFT.Quantum.TwistDiracAssembly
import CFT.Spherical.XV27Headline
import CFT.Spherical.XV28HeadlineAssembly
import CFT.Spherical.DumbbellShapeHeadline
import CFT.Spherical.CapNeckConformalAssembly
import CFT.Junction.JunctionClassificationAssembly

namespace CFT.Spherical

/-- 見出し XV.29（組立て定理）。各連言肢は、名前を挙げた見出しの定理の主張そのもの（`type_of%` は、その定理の型を表す） -/
theorem spherical_theory_entry :
    ((type_of% @CFT.ReducedAction.ix0_headline) ∧ (type_of% @CFT.ReducedAction.ix10_headline) ∧
      (type_of% @CFT.Spherical.spherical_field_equations)) ∧
    (type_of% @CFT.Canon.xv12_headline) ∧
    ((type_of% @CFT.UniformEYM.wdw_from_action) ∧ (type_of% @CFT.UniformStates.uniform_states)) ∧
    ((type_of% @CFT.Residual.xv6_headline) ∧ (type_of% @CFT.NeckIsometry.xv7_headline_strip)) ∧
    ((type_of% @CFT.XV15Headline.xv15_headline_assembly) ∧ (type_of% @CFT.XV16Headline.xv16_headline_assembly.{0}) ∧
      (type_of% @CFT.XV17Headline.xv17_headline_assembly)) ∧
    ((type_of% @CFT.TwistDirac.xv21_assembly) ∧ (type_of% @CFT.EYMD.xv27_headline)) ∧
    (type_of% @CFT.XV28Headline.xv28_headline_assembly) ∧
    (type_of% @CFT.DumbbellClock.xiii4b_headline) ∧
    ((type_of% @CFT.CapNeckAssembly.xiii4A_full) ∧
      (type_of% @CFT.JunctionClassificationAssembly.junction_classification_assembly)) :=
  ⟨⟨@CFT.ReducedAction.ix0_headline, @CFT.ReducedAction.ix10_headline, @CFT.Spherical.spherical_field_equations⟩, @CFT.Canon.xv12_headline,
    ⟨@CFT.UniformEYM.wdw_from_action, @CFT.UniformStates.uniform_states⟩,
    ⟨@CFT.Residual.xv6_headline, @CFT.NeckIsometry.xv7_headline_strip⟩,
    ⟨@CFT.XV15Headline.xv15_headline_assembly, @CFT.XV16Headline.xv16_headline_assembly.{0},
      @CFT.XV17Headline.xv17_headline_assembly⟩,
    ⟨@CFT.TwistDirac.xv21_assembly, @CFT.EYMD.xv27_headline⟩, @CFT.XV28Headline.xv28_headline_assembly,
    @CFT.DumbbellClock.xiii4b_headline, @CFT.CapNeckAssembly.xiii4A_full,
    @CFT.JunctionClassificationAssembly.junction_classification_assembly⟩

end CFT.Spherical

