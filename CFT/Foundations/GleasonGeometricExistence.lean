/-
  3次元実枠関数の連続性における幾何的な存在の段。

  枠関数の連続性の証明で残る幾何は、次の部品に分かれる。

  (e1) EW 大円の軌跡 s(y₀² + y₁²) − c·y₂y₀ = 0 の符号変化と、
       軌跡上の単位点 (c, 0, s) の明示的な存在。退化する場合
       y₀² + y₁² = 0（極）では北極が軌跡上にある。
  (e2) 極でない点 q に対する方位方向と子午方向の補助点の構成。
       方位方向は赤道上にあり q と直交し、子午方向は
       {q, 方位方向} を枠に補完して、その第3成分は
       √(q₀² + q₁²) に等しい。北極と赤道上の補助点も同じ
       方位方向を共有する枠を作る。
  (e3) 伝播の近傍構成：赤道帯の上で振動が a 以下なら、
       √(q₀² + q₁²) が帯の幅より小さい極近傍の点の間では
       振動は 2a 以下であり、北極との差は a 以下である。
       補助点は (e2) の明示式で与えられ、帯の中に入る。
  (e4) 赤道帯と極近傍が開集合であること。
  (e5) 下限への近似点の存在：非負な関数の単位球面上の下限 β に
       対して、値が β + η 未満の単位点が存在し、β は下界である。

  残るのは、赤道帯の上で振動が小さいこと自体の導出である。
  それには EW 大円に沿う2段の評価を、近似最小点から出発して
  帯の各点まで幾何的に組み立てる段が要る。ここではその組立ては
  行わず、(e1)–(e5) の存在と近傍構成を閉じる。
-/
import CFT.Foundations.GleasonFrameContinuity

namespace CFT.GleasonGeom

open CFT.GleasonFrame

/-- 緯度方向の二乗半径 q₀² + q₁²。 -/
def rhoSq (q : Vec) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- 赤道帯：|u₂| < δ。 -/
def band (δ : ℝ) : Set Vec := {u | |u 2| < δ}

/-- 極近傍：q₀² + q₁² < δ² かつ q₂ > 0。 -/
def polarCap (δ : ℝ) : Set Vec := {u | rhoSq u < δ ^ 2 ∧ 0 < u 2}

theorem rhoSq_nonneg (q : Vec) : 0 ≤ rhoSq q := by
  unfold rhoSq
  positivity

theorem unit_rhoSq_add {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) :
    rhoSq q + q 2 ^ 2 = 1 := by
  unfold CFT.GleasonFrame.IsUnit dot rhoSq at *
  simp [Fin.sum_univ_three] at hq
  linarith

theorem unit_rhoSq_le_one {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) : rhoSq q ≤ 1 := by
  have h := unit_rhoSq_add hq
  nlinarith [sq_nonneg (q 2)]

/-- 退化する場合の同定：単位点で q₀² + q₁² = 0 なら極である。 -/
theorem unit_of_rhoSq_eq_zero {q : Vec} (hq : CFT.GleasonFrame.IsUnit q)
    (h : rhoSq q = 0) : q 0 = 0 ∧ q 1 = 0 ∧ (q 2 = 1 ∨ q 2 = -1) := by
  have h1 : q 0 = 0 := by
    unfold rhoSq at h
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have h2 : q 1 = 0 := by
    unfold rhoSq at h
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have h3 := unit_rhoSq_add hq
  rw [h] at h3
  refine ⟨h1, h2, ?_⟩
  have : q 2 ^ 2 = 1 := by linarith
  exact sq_eq_one_iff.mp this

/-! ### (e1) EW 軌跡の符号変化と補助点 -/

/-- EW 軌跡の左辺は (c, s) = (0, 1) で y₀² + y₁²、(0, −1) で
    その負数になる。y₀² + y₁² > 0 なら符号が変わる。 -/
theorem ew_locus_sign (y : Vec) :
    (1 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - 0 * (y 2 * y 0) = rhoSq y ∧
    (-1 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - 0 * (y 2 * y 0) = -rhoSq y := by
  constructor <;> simp [rhoSq]

/-- EW 軌跡上の単位点 (c, 0, s) の明示的な存在。
    退化しない場合は (c, s) を (y₀² + y₁², y₂y₀) の規格化で与え、
    退化する場合は北極が軌跡上にある。 -/
theorem ew_aux_exists (y : Vec) :
    ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧ z 1 = 0 ∧
      dot z (cross y (latitudeTangent y)) = 0 := by
  by_cases hA : rhoSq y = 0
  · refine ⟨north, north_unit, by simp [north], ?_⟩
    have h := ew_locus_formula y 0 1
    have hnorth : north = ![0, 0, 1] := rfl
    rw [hnorth]
    rw [h]
    unfold rhoSq at hA
    simp
    linarith [hA]
  · set A := rhoSq y with hAdef
    set B := y 2 * y 0 with hBdef
    set D := Real.sqrt (A ^ 2 + B ^ 2) with hDdef
    have hApos : 0 < A := lt_of_le_of_ne (rhoSq_nonneg y) (Ne.symm hA)
    have hDpos : 0 < D := by
      rw [hDdef]
      apply Real.sqrt_pos.mpr
      positivity
    refine ⟨![A / D, 0, B / D], ?_, by simp, ?_⟩
    · unfold CFT.GleasonFrame.IsUnit dot
      simp [Fin.sum_univ_three]
      have hD2 : D ^ 2 = A ^ 2 + B ^ 2 := by
        rw [hDdef]
        exact Real.sq_sqrt (by positivity)
      field_simp
      linarith [hD2]
    · have h := ew_locus_formula y (A / D) (B / D)
      rw [h, hAdef, hBdef]
      field_simp
      unfold rhoSq
      ring

/-- EW 軌跡上の点の対蹠点も軌跡上にある。 -/
theorem ew_aux_antipode (y : Vec) :
    ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧ z 1 = 0 ∧
      dot z (cross y (latitudeTangent y)) = 0 ∧
      dot (-z) (cross y (latitudeTangent y)) = 0 := by
  obtain ⟨z, hz, hz1, hz0⟩ := ew_aux_exists y
  refine ⟨z, hz, hz1, hz0, ?_⟩
  rw [dot_neg_left, hz0, neg_zero]

/-! ### (e2) 方位方向と子午方向の補助点 -/

/-- 方位方向：赤道上の単位ベクトルで q と直交する。 -/
noncomputable def azimuth (q : Vec) : Vec :=
  ![-(q 1) / Real.sqrt (rhoSq q), q 0 / Real.sqrt (rhoSq q), 0]

/-- 子午方向：{q, 方位方向} を枠に補完する第3方向。 -/
noncomputable def meridianAux (q : Vec) : Vec := cross q (azimuth q)

/-- 赤道上の補助点：北極と方位方向を補完する方向。 -/
noncomputable def equatorAux (q : Vec) : Vec := cross north (azimuth q)

theorem azimuth_unit {q : Vec} (h : 0 < rhoSq q) : CFT.GleasonFrame.IsUnit (azimuth q) := by
  set r := Real.sqrt (rhoSq q) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hr2 : r ^ 2 = rhoSq q := Real.sq_sqrt (le_of_lt h)
  unfold CFT.GleasonFrame.IsUnit dot azimuth
  simp [Fin.sum_univ_three]
  field_simp
  unfold rhoSq at *
  linarith [hr2]

theorem azimuth_equator (q : Vec) : azimuth q 2 = 0 := by
  simp [azimuth]

theorem orth_q_azimuth {q : Vec} (h : 0 < rhoSq q) :
    Orth q (azimuth q) := by
  set r := Real.sqrt (rhoSq q) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr h
  unfold Orth dot azimuth
  simp [Fin.sum_univ_three]
  field_simp
  ring

theorem meridianAux_unit {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (h : 0 < rhoSq q) :
    CFT.GleasonFrame.IsUnit (meridianAux q) :=
  cross_unit_of_orth_unit hq (azimuth_unit h) (orth_q_azimuth h)

theorem orth_q_meridianAux (q : Vec) : Orth q (meridianAux q) :=
  cross_orth_left q (azimuth q)

theorem orth_meridianAux_azimuth (q : Vec) :
    Orth (meridianAux q) (azimuth q) := by
  have h := cross_orth_right q (azimuth q)
  unfold Orth at h ⊢
  rw [dot_comm]
  exact h

/-- 子午方向の第3成分は √(q₀² + q₁²)。q が極に近いほど
    子午方向は赤道に近い。 -/
theorem meridianAux_two {q : Vec} (h : 0 < rhoSq q) :
    meridianAux q 2 = Real.sqrt (rhoSq q) := by
  set r := Real.sqrt (rhoSq q) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hr2 : r ^ 2 = rhoSq q := Real.sq_sqrt (le_of_lt h)
  unfold meridianAux cross azimuth
  simp
  field_simp
  unfold rhoSq at hr2
  linarith [hr2]

theorem equatorAux_unit {q : Vec} (h : 0 < rhoSq q) :
    CFT.GleasonFrame.IsUnit (equatorAux q) := by
  apply cross_unit_of_orth_unit north_unit (azimuth_unit h)
  unfold Orth dot north azimuth
  simp [Fin.sum_univ_three]

theorem equatorAux_equator (q : Vec) : equatorAux q 2 = 0 := by
  unfold equatorAux cross north azimuth
  simp

theorem orth_north_equatorAux (q : Vec) : Orth north (equatorAux q) :=
  cross_orth_left north (azimuth q)

theorem orth_equatorAux_azimuth (q : Vec) :
    Orth (equatorAux q) (azimuth q) := by
  have h := cross_orth_right north (azimuth q)
  unfold Orth at h ⊢
  rw [dot_comm]
  exact h

theorem orth_north_azimuth (q : Vec) : Orth north (azimuth q) := by
  unfold Orth dot north azimuth
  simp [Fin.sum_univ_three]

/-- 補助点による対和の一致：方位方向を共有する2つの枠
    {北極, 赤道補助点, 方位方向} と {q, 子午方向, 方位方向}。 -/
theorem frame_pair_identity {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) {q : Vec}
    (hq : CFT.GleasonFrame.IsUnit q) (h : 0 < rhoSq q) :
    f north + f (equatorAux q) = f q + f (meridianAux q) := by
  exact pair_sum_eq_shared_third hf north_unit (equatorAux_unit h) hq
    (meridianAux_unit hq h) (azimuth_unit h)
    (orth_north_equatorAux q) (orth_north_azimuth q)
    (orth_equatorAux_azimuth q) (orth_q_meridianAux q)
    (orth_q_azimuth h) (orth_meridianAux_azimuth q)

/-! ### (e3) 伝播の近傍構成 -/

theorem equatorAux_mem_band {q : Vec} {δ : ℝ} (hδ : 0 < δ) :
    equatorAux q ∈ band δ := by
  unfold band
  simp [equatorAux_equator, hδ]

theorem meridianAux_mem_band {q : Vec} {δ : ℝ} (h : 0 < rhoSq q)
    (hδ : Real.sqrt (rhoSq q) < δ) : meridianAux q ∈ band δ := by
  unfold band
  simp only [Set.mem_setOf_eq]
  rw [meridianAux_two h]
  exact abs_lt.mpr ⟨by linarith [Real.sqrt_nonneg (rhoSq q)], hδ⟩

/-- 伝播：赤道帯の上で振動が a 以下なら、帯の幅より極に近い
    点 q₁, q₂ の間で振動は 2a 以下。補助点は明示式で帯に入る。 -/
theorem osc_propagation_band {f : Vec → ℝ} {W a δ : ℝ}
    (hf : IsFrameFunction f W) (hδ : 0 < δ)
    (hosc : ∀ u v : Vec, CFT.GleasonFrame.IsUnit u → CFT.GleasonFrame.IsUnit v →
      u ∈ band δ → v ∈ band δ → |f u - f v| ≤ a)
    {q₁ q₂ : Vec} (hq₁ : CFT.GleasonFrame.IsUnit q₁) (hq₂ : CFT.GleasonFrame.IsUnit q₂)
    (h₁ : 0 < rhoSq q₁) (h₂ : 0 < rhoSq q₂)
    (hδ₁ : Real.sqrt (rhoSq q₁) < δ)
    (hδ₂ : Real.sqrt (rhoSq q₂) < δ) :
    |f q₁ - f q₂| ≤ 2 * a := by
  exact osc_propagation_pair
    (frame_pair_identity hf hq₁ h₁) (frame_pair_identity hf hq₂ h₂)
    (hosc _ _ (equatorAux_unit h₁) (equatorAux_unit h₂)
      (equatorAux_mem_band hδ) (equatorAux_mem_band hδ))
    (hosc _ _ (meridianAux_unit hq₁ h₁) (meridianAux_unit hq₂ h₂)
      (meridianAux_mem_band h₁ hδ₁) (meridianAux_mem_band h₂ hδ₂))

/-- 北極との差は a 以下。極近傍は北極自身を含めて振動が抑えられる。 -/
theorem osc_pole {f : Vec → ℝ} {W a δ : ℝ}
    (hf : IsFrameFunction f W) (hδ : 0 < δ)
    (hosc : ∀ u v : Vec, CFT.GleasonFrame.IsUnit u → CFT.GleasonFrame.IsUnit v →
      u ∈ band δ → v ∈ band δ → |f u - f v| ≤ a)
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (h : 0 < rhoSq q)
    (hδq : Real.sqrt (rhoSq q) < δ) :
    |f q - f north| ≤ a := by
  have hid := frame_pair_identity hf hq h
  have hbound := hosc _ _ (equatorAux_unit h) (meridianAux_unit hq h)
    (equatorAux_mem_band hδ) (meridianAux_mem_band h hδq)
  have heq : f q - f north = f (equatorAux q) - f (meridianAux q) := by
    linarith
  rw [heq]
  exact hbound

/-! ### (e4) 開集合であること -/

theorem isOpen_band (δ : ℝ) : IsOpen (band δ) := by
  unfold band
  exact isOpen_lt ((continuous_apply 2).abs) continuous_const

theorem isOpen_polarCap (δ : ℝ) : IsOpen (polarCap δ) := by
  unfold polarCap rhoSq
  apply IsOpen.inter
  · exact isOpen_lt
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
      continuous_const
  · exact isOpen_lt continuous_const (continuous_apply 2)

theorem north_mem_polarCap {δ : ℝ} (hδ : 0 < δ) : north ∈ polarCap δ := by
  unfold polarCap rhoSq north
  simp [hδ]

/-! ### (e5) 下限への近似点 -/

/-- 非負な関数の単位球面上の値は下限以上。 -/
theorem le_sInf_image {g : Vec → ℝ} (hg : ∀ u, 0 ≤ g u)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) :
    sInf (g '' {u | CFT.GleasonFrame.IsUnit u}) ≤ g z := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨u, -, rfl⟩; exact hg u⟩
  · exact ⟨z, hz, rfl⟩

/-- 下限 β に対して値が β + η 未満の単位点が存在する。 -/
theorem exists_near_sInf {g : Vec → ℝ} (hg : ∀ u, 0 ≤ g u)
    {η : ℝ} (hη : 0 < η) :
    ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧
      g z < sInf (g '' {u | CFT.GleasonFrame.IsUnit u}) + η := by
  have hbdd : BddBelow (g '' {u | CFT.GleasonFrame.IsUnit u}) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact hg u⟩
  have hne : (g '' {u | CFT.GleasonFrame.IsUnit u}).Nonempty :=
    ⟨g north, north, north_unit, rfl⟩
  have hlt : sInf (g '' {u | CFT.GleasonFrame.IsUnit u}) <
      sInf (g '' {u | CFT.GleasonFrame.IsUnit u}) + η := by linarith
  rw [csInf_lt_iff hbdd hne] at hlt
  obtain ⟨_, ⟨z, hz, rfl⟩, hzlt⟩ := hlt
  exact ⟨z, hz, hzlt⟩

end CFT.GleasonGeom
