/-
  ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の成分分解と列挙

  正則集合 `{x | r′ x ≠ 0}` は開集合であり、その連結成分は開区間である。
  ここでは成分を、左端を「その点以下にある特異点の上限」、右端を
  「その点以上にある特異点の下限」として明示的に与え、次のことを示す。

  1. 正則点の成分は、両端が特異点である開区間で、内部は正則であり、
     正則な開区間として極大である。同じ成分の点は同じ両端を与える。
     したがって二つの成分は、一致するか互いに素である。
  2. 円の方程式の `C¹` 解では特異点が両側に必ず存在する（正則な半直線は
     ない）ので、すべての正則成分はこの形になる。両端が特異点で内部が
     正則な区間の長さはちょうど `πℓ` で、両端の値は符号が反対であり、
     内部は帽子の弧 `r = ℓ sin((x − a)/ℓ)` である。すなわち正則成分は
     すべて、帽子の山から谷まで（またはその逆）の半周期である。
  3. 特異な区間（内部で `r′ = 0`）では `r` は定数 `ℓ` か `−ℓ` であり、
     閉区間まで延びる。成分と成分のあいだに正則点がなければ、その隙間は
     首の区間（長さ零の一点の場合を含む）である。
  4. 各点は、特異点（首の値 `±ℓ`）か、上記の正則成分の内部の点かの
     どちらかである。これが `C¹` 解の列挙の組立てである。
  5. 首の長さは任意である:任意の `L ≥ 0` に対して、長さ `L` の首を持つ
     `C¹` 解が存在する。

  成分を整数で番号付けして首の長さの列として並べること、および任意の
  そのような列から解を再構成することは含まない。円の方程式そのものは
  仮定として置く。
-/
import CFT.Spherical.DumbbellC1GluingEnumeration

open Real Set Filter Topology

namespace CFT.DumbbellC1Comp

/-! ### 正則成分の両端 -/

/-- 正則点 `x` を含む成分の左端:`x` 以下にある特異点の上限 -/
noncomputable def leftEnd (rp : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {y | y ≤ x ∧ rp y = 0}

/-- 正則点 `x` を含む成分の右端:`x` 以上にある特異点の下限 -/
noncomputable def rightEnd (rp : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {y | x ≤ y ∧ rp y = 0}

/-- 正則点の成分の基本性質:両端は特異点で、内部は正則であり、
    正則な開区間として極大である。
    仮定：`r′` の連続性、`x` が正則、両側に特異点が存在すること -/
theorem component_spec {rp : ℝ → ℝ} {x : ℝ} (hcont : Continuous rp)
    (hx : rp x ≠ 0)
    (hleft : ∃ y, y ≤ x ∧ rp y = 0) (hright : ∃ y, x ≤ y ∧ rp y = 0) :
    leftEnd rp x < x ∧ x < rightEnd rp x
      ∧ rp (leftEnd rp x) = 0 ∧ rp (rightEnd rp x) = 0
      ∧ (∀ y ∈ Ioo (leftEnd rp x) (rightEnd rp x), rp y ≠ 0)
      ∧ ∀ p q : ℝ, p < x → x < q → (∀ y ∈ Ioo p q, rp y ≠ 0) →
        leftEnd rp x ≤ p ∧ q ≤ rightEnd rp x := by
  have hLne : {y | y ≤ x ∧ rp y = 0}.Nonempty := hleft
  have hRne : {y | x ≤ y ∧ rp y = 0}.Nonempty := hright
  have hLbdd : BddAbove {y | y ≤ x ∧ rp y = 0} :=
    ⟨x, fun y hy => hy.1⟩
  have hRbdd : BddBelow {y | x ≤ y ∧ rp y = 0} :=
    ⟨x, fun y hy => hy.1⟩
  have hp_le : leftEnd rp x ≤ x :=
    csSup_le hLne (fun y hy => hy.1)
  have hq_ge : x ≤ rightEnd rp x :=
    le_csInf hRne (fun y hy => hy.1)
  -- 左端は特異点である:正則なら近傍に特異点がなく上限に反する
  have hp_sing : rp (leftEnd rp x) = 0 := by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (CFT.DumbbellC1Glue.regular_set_isOpen hcont) (leftEnd rp x) hne
    have hex : ∃ y, (y ≤ x ∧ rp y = 0) ∧ leftEnd rp x - ε < y := by
      by_contra hcon
      push_neg at hcon
      have hle : leftEnd rp x ≤ leftEnd rp x - ε :=
        csSup_le hLne (fun y hy => hcon y hy)
      linarith
    obtain ⟨y, hy, hygt⟩ := hex
    have hyle : y ≤ leftEnd rp x := le_csSup hLbdd hy
    have hmem : y ∈ Metric.ball (leftEnd rp x) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith : y - leftEnd rp x ≤ 0)]
      linarith
    exact hball hmem hy.2
  -- 右端も特異点である
  have hq_sing : rp (rightEnd rp x) = 0 := by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (CFT.DumbbellC1Glue.regular_set_isOpen hcont) (rightEnd rp x) hne
    have hex : ∃ y, (x ≤ y ∧ rp y = 0) ∧ y < rightEnd rp x + ε := by
      by_contra hcon
      push_neg at hcon
      have hle : rightEnd rp x + ε ≤ rightEnd rp x :=
        le_csInf hRne (fun y hy => hcon y hy)
      linarith
    obtain ⟨y, hy, hylt⟩ := hex
    have hyge : rightEnd rp x ≤ y := csInf_le hRbdd hy
    have hmem : y ∈ Metric.ball (rightEnd rp x) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - rightEnd rp x)]
      linarith
    exact hball hmem hy.2
  have hp_lt : leftEnd rp x < x := by
    rcases hp_le.eq_or_lt with h | h
    · exfalso
      rw [h] at hp_sing
      exact hx hp_sing
    · exact h
  have hq_gt : x < rightEnd rp x := by
    rcases hq_ge.eq_or_lt with h | h
    · exfalso
      rw [← h] at hq_sing
      exact hx hq_sing
    · exact h
  have hreg : ∀ y ∈ Ioo (leftEnd rp x) (rightEnd rp x), rp y ≠ 0 := by
    intro y hy hzero
    rcases le_total y x with h | h
    · have hle : y ≤ leftEnd rp x := le_csSup hLbdd ⟨h, hzero⟩
      linarith [hy.1]
    · have hle : rightEnd rp x ≤ y := csInf_le hRbdd ⟨h, hzero⟩
      linarith [hy.2]
  refine ⟨hp_lt, hq_gt, hp_sing, hq_sing, hreg, fun p q hpx hxq hreg' => ?_⟩
  constructor
  · by_contra hcon
    push_neg at hcon
    exact hreg' (leftEnd rp x) ⟨hcon, lt_trans hp_lt hxq⟩ hp_sing
  · by_contra hcon
    push_neg at hcon
    exact hreg' (rightEnd rp x) ⟨lt_trans hpx hq_gt, hcon⟩ hq_sing

/-- 同じ成分の点は同じ両端を与える。
    仮定：`r′` の連続性、`x` が正則、両側に特異点が存在すること、
    `y` が `x` の成分の内部にあること -/
theorem component_unique {rp : ℝ → ℝ} {x y : ℝ} (hcont : Continuous rp)
    (hx : rp x ≠ 0)
    (hleft : ∃ z, z ≤ x ∧ rp z = 0) (hright : ∃ z, x ≤ z ∧ rp z = 0)
    (hy : y ∈ Ioo (leftEnd rp x) (rightEnd rp x)) :
    leftEnd rp y = leftEnd rp x ∧ rightEnd rp y = rightEnd rp x := by
  obtain ⟨-, -, hp_sing, hq_sing, hreg, -⟩ :=
    component_spec hcont hx hleft hright
  constructor
  · apply le_antisymm
    · apply csSup_le (⟨leftEnd rp x, hy.1.le, hp_sing⟩ : {z | z ≤ y ∧ rp z = 0}.Nonempty)
      intro z hz
      by_contra hcon
      push_neg at hcon
      exact hreg z ⟨hcon, lt_of_le_of_lt hz.1 hy.2⟩ hz.2
    · exact le_csSup ⟨y, fun z hz => hz.1⟩ ⟨hy.1.le, hp_sing⟩
  · apply le_antisymm
    · exact csInf_le ⟨y, fun z hz => hz.1⟩ ⟨hy.2.le, hq_sing⟩
    · apply le_csInf (⟨rightEnd rp x, hy.2.le, hq_sing⟩ : {z | y ≤ z ∧ rp z = 0}.Nonempty)
      intro z hz
      by_contra hcon
      push_neg at hcon
      exact hreg z ⟨lt_of_lt_of_le hy.1 hz.1, hcon⟩ hz.2

/-- 二つの正則成分は、一致するか互いに素である。
    仮定：`r′` の連続性、両点が正則で両側に特異点が存在すること -/
theorem component_eq_or_disjoint {rp : ℝ → ℝ} {x y : ℝ}
    (hcont : Continuous rp) (hx : rp x ≠ 0) (hy : rp y ≠ 0)
    (hleftx : ∃ z, z ≤ x ∧ rp z = 0) (hrightx : ∃ z, x ≤ z ∧ rp z = 0)
    (hlefty : ∃ z, z ≤ y ∧ rp z = 0) (hrighty : ∃ z, y ≤ z ∧ rp z = 0) :
    (leftEnd rp x = leftEnd rp y ∧ rightEnd rp x = rightEnd rp y)
      ∨ Disjoint (Ioo (leftEnd rp x) (rightEnd rp x))
          (Ioo (leftEnd rp y) (rightEnd rp y)) := by
  by_cases hex : ∃ z, z ∈ Ioo (leftEnd rp x) (rightEnd rp x)
      ∧ z ∈ Ioo (leftEnd rp y) (rightEnd rp y)
  · obtain ⟨z, hz1, hz2⟩ := hex
    obtain ⟨h1, h2⟩ := component_unique hcont hx hleftx hrightx hz1
    obtain ⟨h3, h4⟩ := component_unique hcont hy hlefty hrighty hz2
    exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · refine Or.inr (Set.disjoint_left.mpr fun {z} hz1 hz2 => hex ⟨z, hz1, hz2⟩)

/-! ### 特異点の存在と首の区間 -/

/-- 円の方程式の `C¹` 解では、任意の点の右に特異点が存在する。
    仮定：`0 < ℓ`、`r` の微分が `r′`、`r′` の連続性、円の方程式 -/
theorem exists_singular_right {r rp : ℝ → ℝ} {l x : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    ∃ y, x < y ∧ rp y = 0 := by
  by_contra hcon
  push_neg at hcon
  exact CFT.DumbbellC1Glue.not_regular_ray_right hl hdr hcont hcirc
    (fun y hy => hcon y hy)

/-- 円の方程式の `C¹` 解では、任意の点の左にも特異点が存在する。
    仮定は右の場合と同じ -/
theorem exists_singular_left {r rp : ℝ → ℝ} {l x : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    ∃ y, y < x ∧ rp y = 0 := by
  by_contra hcon
  push_neg at hcon
  exact CFT.DumbbellC1Glue.not_regular_ray_left hl hdr hcont hcirc
    (fun y hy => hcon y hy)

/-- 特異な区間では `r` は定数 `ℓ` か `−ℓ` で、閉区間まで延びる（首）。
    仮定：`0 < ℓ`、区間が空でないこと、`r` の微分が `r′`、円の方程式、
    区間上で `r′ = 0` -/
theorem singular_interval_neck {r rp : ℝ → ℝ} {l p q : ℝ} (hl : 0 < l)
    (hpq : p < q)
    (hdr : ∀ y, HasDerivAt r (rp y) y)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hzero : ∀ y ∈ Ioo p q, rp y = 0) :
    ∃ c, (c = l ∨ c = -l) ∧ ∀ y ∈ Icc p q, r y = c := by
  obtain ⟨hconst, hval⟩ := CFT.DumbbellC1Env.singular_arc_const
    (x0 := (p + q) / 2) hl.ne' ⟨by linarith, by linarith⟩ hdr hcirc hzero
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun y => (hdr y).continuousAt
  have hp_eq : r p = r ((p + q) / 2) :=
    CFT.DumbbellC1Glue.eq_at_left_endpoint hpq hr_cont continuous_const
      (fun y hy => hconst y hy)
  have hq_eq : r q = r ((p + q) / 2) :=
    CFT.DumbbellC1Glue.eq_at_right_endpoint hpq hr_cont continuous_const
      (fun y hy => hconst y hy)
  refine ⟨r ((p + q) / 2), hval, fun y hy => ?_⟩
  by_cases h1 : y = p
  · rw [h1]; exact hp_eq
  · by_cases h2 : y = q
    · rw [h2]; exact hq_eq
    · exact hconst y ⟨lt_of_le_of_ne hy.1 (Ne.symm h1),
        lt_of_le_of_ne hy.2 h2⟩

/-- 正則点を含まない隙間は首である（長さ零の一点の場合を含む）。
    仮定：`0 < ℓ`、`a ≤ b`、`r` の微分が `r′`、円の方程式、
    隙間の内部で `r′ = 0`、左端が特異点 -/
theorem neck_gap {r rp : ℝ → ℝ} {l a b : ℝ} (hl : 0 < l) (hab : a ≤ b)
    (hdr : ∀ y, HasDerivAt r (rp y) y)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hzero : ∀ y ∈ Ioo a b, rp y = 0) (ha : rp a = 0) :
    ∃ c, (c = l ∨ c = -l) ∧ ∀ y ∈ Icc a b, r y = c := by
  rcases hab.eq_or_lt with h | h
  · refine ⟨r a, (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc a)).mp ha,
      fun y hy => ?_⟩
    have hyb : y ≤ a := by
      rw [h]
      exact hy.2
    have hy' : y = a := le_antisymm hyb hy.1
    rw [hy']
  · exact singular_interval_neck hl h hdr hcirc hzero

/-- 正則点がなければ解は首そのものである:`r` は定数 `ℓ` か `−ℓ`。
    仮定：`0 < ℓ`、`r` の微分が `r′`、円の方程式、すべての点で `r′ = 0` -/
theorem neck_of_no_regular {r rp : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hzero : ∀ y, rp y = 0) :
    ∃ c, (c = l ∨ c = -l) ∧ ∀ y, r y = c := by
  refine ⟨r 0, (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc 0)).mp (hzero 0),
    fun x => ?_⟩
  obtain ⟨hconst, -⟩ := CFT.DumbbellC1Env.singular_arc_const
    (x0 := (0 : ℝ)) (p := min 0 x - 1) (q := max 0 x + 1) hl.ne'
    ⟨by have h := min_le_left (0 : ℝ) x; linarith,
     by have h := le_max_left (0 : ℝ) x; linarith⟩
    hdr hcirc (fun y _ => hzero y)
  exact hconst x ⟨by have h := min_le_right (0 : ℝ) x; linarith,
    by have h := le_max_right (0 : ℝ) x; linarith⟩

/-! ### 正則成分の分類と列挙の組立て -/

/-- 正則成分の分類:成分は長さちょうど `πℓ` の帽子の弧で、両端は
    符号の反対な首の値であり、正則な開区間として極大である。
    仮定：`0 < ℓ`、`r` の微分が `r′`、`r′` の連続性、円の方程式、
    `x` が正則 -/
theorem regular_component_classification {r rp : ℝ → ℝ} {l x : ℝ}
    (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hx : rp x ≠ 0) :
    ∃ p q a, p = leftEnd rp x ∧ q = rightEnd rp x
      ∧ p < x ∧ x < q ∧ rp p = 0 ∧ rp q = 0
      ∧ (∀ y ∈ Ioo p q, rp y ≠ 0)
      ∧ q - p = π * l ∧ r q = -r p ∧ (r p = l ∨ r p = -l)
      ∧ (∀ y ∈ Ioo p q, r y = l * sin ((y - a) / l)
          ∧ rp y = cos ((y - a) / l))
      ∧ r p = l * sin ((p - a) / l) ∧ r q = l * sin ((q - a) / l)
      ∧ ∀ p' q' : ℝ, p' < x → x < q' → (∀ y ∈ Ioo p' q', rp y ≠ 0) →
        p ≤ p' ∧ q' ≤ q := by
  obtain ⟨y1, hy1, hz1⟩ := exists_singular_left hl hdr hcont hcirc (x := x)
  obtain ⟨y2, hy2, hz2⟩ := exists_singular_right hl hdr hcont hcirc (x := x)
  obtain ⟨hp_lt, hq_gt, hp_sing, hq_sing, hreg, hmax⟩ :=
    component_spec hcont hx ⟨y1, hy1.le, hz1⟩ ⟨y2, hy2.le, hz2⟩
  have hpq : leftEnd rp x < rightEnd rp x := lt_trans hp_lt hq_gt
  obtain ⟨hlen, hflip⟩ := CFT.DumbbellC1Glue.adjacent_singular_eq
    hl hpq hdr hcont hcirc hp_sing hq_sing hreg
  obtain ⟨a, ha, hr_p, -, hr_q, -⟩ :=
    CFT.DumbbellC1Glue.regular_arc_endpoint_values
      hl hpq hdr hcont hcirc hreg
  exact ⟨leftEnd rp x, rightEnd rp x, a, rfl, rfl, hp_lt, hq_gt,
    hp_sing, hq_sing, hreg, hlen, hflip,
    (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc _)).mp hp_sing,
    ha, hr_p, hr_q, hmax⟩

/-- 各点の列挙:特異点（首の値）か、長さ `πℓ` の帽子の弧である
    正則成分の内部の点かのどちらかである。仮定は成分の分類と同じ -/
theorem pointwise_enumeration {r rp : ℝ → ℝ} {l x : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    (rp x = 0 ∧ (r x = l ∨ r x = -l))
      ∨ ∃ p q a, p = leftEnd rp x ∧ q = rightEnd rp x
        ∧ p < x ∧ x < q ∧ rp p = 0 ∧ rp q = 0
        ∧ (∀ y ∈ Ioo p q, rp y ≠ 0)
        ∧ q - p = π * l ∧ r q = -r p ∧ (r p = l ∨ r p = -l)
        ∧ (∀ y ∈ Ioo p q, r y = l * sin ((y - a) / l)
            ∧ rp y = cos ((y - a) / l))
        ∧ r p = l * sin ((p - a) / l) ∧ r q = l * sin ((q - a) / l)
        ∧ ∀ p' q' : ℝ, p' < x → x < q' → (∀ y ∈ Ioo p' q', rp y ≠ 0) →
          p ≤ p' ∧ q' ≤ q := by
  by_cases hx : rp x = 0
  · exact Or.inl ⟨hx,
      (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc x)).mp hx⟩
  · exact Or.inr (regular_component_classification hl hdr hcont hcirc hx)

/-- `C¹` 解の列挙の組立て:各点の二分、成分どうしは一致するか互いに素、
    正則点のない隙間は首、特異点は両側に存在し、正則点がなければ
    解は首そのものである。仮定：`0 < ℓ`、`r` の微分が `r′`、
    `r′` の連続性、円の方程式 -/
theorem c1_solution_enumeration {r rp : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    (∀ x, (rp x = 0 ∧ (r x = l ∨ r x = -l))
      ∨ ∃ p q a, p = leftEnd rp x ∧ q = rightEnd rp x
        ∧ p < x ∧ x < q ∧ rp p = 0 ∧ rp q = 0
        ∧ (∀ y ∈ Ioo p q, rp y ≠ 0)
        ∧ q - p = π * l ∧ r q = -r p ∧ (r p = l ∨ r p = -l)
        ∧ (∀ y ∈ Ioo p q, r y = l * sin ((y - a) / l)
            ∧ rp y = cos ((y - a) / l))
        ∧ r p = l * sin ((p - a) / l) ∧ r q = l * sin ((q - a) / l)
        ∧ ∀ p' q' : ℝ, p' < x → x < q' → (∀ y ∈ Ioo p' q', rp y ≠ 0) →
          p ≤ p' ∧ q' ≤ q)
    ∧ (∀ x y, rp x ≠ 0 → rp y ≠ 0 →
        (leftEnd rp x = leftEnd rp y ∧ rightEnd rp x = rightEnd rp y)
        ∨ Disjoint (Ioo (leftEnd rp x) (rightEnd rp x))
            (Ioo (leftEnd rp y) (rightEnd rp y)))
    ∧ (∀ a b, a ≤ b → (∀ z ∈ Ioo a b, rp z = 0) → rp a = 0 →
        ∃ c, (c = l ∨ c = -l) ∧ ∀ y ∈ Icc a b, r y = c)
    ∧ (∀ x, ∃ y, x < y ∧ rp y = 0)
    ∧ (∀ x, ∃ y, y < x ∧ rp y = 0)
    ∧ ((∀ x, rp x = 0) → ∃ c, (c = l ∨ c = -l) ∧ ∀ y, r y = c) := by
  refine ⟨fun x => pointwise_enumeration hl hdr hcont hcirc,
    fun x y hx hy => ?_, fun a b hab hzero ha =>
      neck_gap hl hab hdr hcirc hzero ha,
    fun x => exists_singular_right hl hdr hcont hcirc,
    fun x => exists_singular_left hl hdr hcont hcirc,
    fun hzero => neck_of_no_regular hl hdr hcirc hzero⟩
  obtain ⟨y1, hy1, hz1⟩ := exists_singular_left hl hdr hcont hcirc (x := x)
  obtain ⟨y2, hy2, hz2⟩ := exists_singular_right hl hdr hcont hcirc (x := x)
  obtain ⟨z1, hz1', hw1⟩ := exists_singular_left hl hdr hcont hcirc (x := y)
  obtain ⟨z2, hz2', hw2⟩ := exists_singular_right hl hdr hcont hcirc (x := y)
  exact component_eq_or_disjoint hcont hx hy
    ⟨y1, hy1.le, hz1⟩ ⟨y2, hy2.le, hz2⟩ ⟨z1, hz1'.le, hw1⟩ ⟨z2, hz2'.le, hw2⟩

/-- 首の長さの任意性（存在側）:任意の `L ≥ 0` に対して、区間
    `[πℓ/2, πℓ/2 + L]` で定数 `ℓ` である首を持つ `C¹` 解が存在する。
    仮定：`0 < ℓ`、`0 ≤ L` -/
theorem exists_solution_neck_length {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) :
    ∃ r rp : ℝ → ℝ, (∀ y, HasDerivAt r (rp y) y) ∧ Continuous rp
      ∧ (∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
      ∧ ∀ y ∈ Icc (π * l / 2) (π * l / 2 + L), r y = l := by
  exact ⟨CFT.DumbbellC1Glue.capNeckCap l L,
    CFT.DumbbellC1Glue.capNeckCapDeriv l L,
    fun y => CFT.DumbbellC1Glue.capNeckCap_hasDeriv l L y hl hL,
    CFT.DumbbellC1Glue.capNeckCapDeriv_continuous l L hl hL,
    fun y => CFT.DumbbellC1Glue.capNeckCap_circle l L y hl.ne',
    fun y hy => CFT.DumbbellC1Glue.capNeckCap_eq_neck hy.1 hy.2 hl.ne'⟩

end CFT.DumbbellC1Comp
