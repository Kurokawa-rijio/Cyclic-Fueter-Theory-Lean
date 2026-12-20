/-
  ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の列レベルの
  列挙と再構成

  正則成分（両端が特異点で内部が正則な区間）を単位として、次のことを
  示す。

  1. 順序:二つの正則成分は、両端が一致するか、一方が他方の左にあって
     隙間（長さ零の場合を含む）を挟む。重なる成分は一致する。
  2. 隙間の条件:左の成分の右端から右の成分の左端までのあいだに正則点が
     なければ、その隙間は首（定数 `ℓ` か `−ℓ`）であり、長さは非負で、
     首の値は左の成分の右端の値と右の成分の左端の値に等しい。各成分の
     両端の値は符号が反対なので、成分を右へたどるごとに首の符号は
     交代し、二つの成分を経ると元に戻る。これが首の長さの列に対する
     必要条件である。
  3. 貼り合わせ:特異点で値が一致する二つの `C¹` 解は、その点で
     つないでも `C¹` 解である。符号の反転と平行移動も解を保つ。
  4. 有限列の再構成:有限個の首の長さの列が実現可能であるのは、
     各長さが非負であるときに限る。実現は、帽子・首・帽子を単位として
     符号を反転しながらつなぐ帰納法による。首の区間は帽子の弧
     （長さ `πℓ`）で隔てられ、符号は交代する。

  含まないもの:成分を整数で番号付けした無限列（両方向に無限に続く列、
  端で首の半直線に終わる列）としての列挙そのもの、および任意の解の
  成分全体がそのような列に並ぶことの証明。ここで示すのは、成分どうしの
  順序と隙間の必要条件、および有限列に対する再構成である。
  円の方程式そのものは仮定として置く。
-/
import CFT.Spherical.DumbbellC1ComponentDecomposition

open Real Set Filter Topology

namespace CFT.DumbbellC1Seq

/-! ### 解と正則成分 -/

/-- 円の方程式の `C¹` 解:`r` の微分が `r′` で、`r′` は連続であり、
    各点で `r² + ℓ²r′² = ℓ²` をみたす -/
def IsC1Solution (l : ℝ) (r rp : ℝ → ℝ) : Prop :=
  (∀ y, HasDerivAt r (rp y) y) ∧ Continuous rp
    ∧ ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2

/-- 正則成分:両端が特異点で内部が正則な区間 -/
def IsRegularComponent (rp : ℝ → ℝ) (p q : ℝ) : Prop :=
  p < q ∧ rp p = 0 ∧ rp q = 0 ∧ ∀ y ∈ Ioo p q, rp y ≠ 0

/-- 正則成分は長さちょうど `πℓ` の帽子の弧で、両端の値は符号が反対な
    首の値である。仮定：`0 < ℓ`、`r, r′` が解、区間が正則成分 -/
theorem component_length_flip_cap {r rp : ℝ → ℝ} {l p q : ℝ} (hl : 0 < l)
    (hsol : IsC1Solution l r rp) (hcomp : IsRegularComponent rp p q) :
    ∃ a, q - p = π * l ∧ r q = -r p ∧ (r p = l ∨ r p = -l)
      ∧ ∀ y ∈ Ioo p q, r y = l * sin ((y - a) / l)
          ∧ rp y = cos ((y - a) / l) := by
  obtain ⟨hdr, hcont, hcirc⟩ := hsol
  obtain ⟨hpq, hp0, hq0, hne⟩ := hcomp
  obtain ⟨hlen, hflip⟩ := CFT.DumbbellC1Glue.adjacent_singular_eq
    hl hpq hdr hcont hcirc hp0 hq0 hne
  obtain ⟨a, ha, -, -, -, -⟩ :=
    CFT.DumbbellC1Glue.regular_arc_endpoint_values
      hl hpq hdr hcont hcirc hne
  exact ⟨a, hlen, hflip,
    (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc p)).mp hp0, ha⟩

/-! ### 成分の順序 -/

/-- 二つの正則成分は、両端が一致するか、一方が他方の左にある。
    重なる成分は一致する:内部の点は相手の端点にはなりえない。
    仮定：両区間が正則成分 -/
theorem components_order {rp : ℝ → ℝ} {p q p' q' : ℝ}
    (h : IsRegularComponent rp p q) (h' : IsRegularComponent rp p' q') :
    (p = p' ∧ q = q') ∨ q ≤ p' ∨ q' ≤ p := by
  obtain ⟨hpq, hp0, hq0, hne⟩ := h
  obtain ⟨hpq', hp0', hq0', hne'⟩ := h'
  by_cases hex : ∃ z, z ∈ Ioo p q ∧ z ∈ Ioo p' q'
  · obtain ⟨z, hz, hz'⟩ := hex
    refine Or.inl ⟨?_, ?_⟩
    · apply le_antisymm
      · apply le_of_not_gt
        intro hlt
        exact hne' p ⟨hlt, lt_trans hz.1 hz'.2⟩ hp0
      · apply le_of_not_gt
        intro hlt
        exact hne p' ⟨hlt, lt_trans hz'.1 hz.2⟩ hp0'
    · apply le_antisymm
      · apply le_of_not_gt
        intro hlt
        exact hne q' ⟨lt_trans hz.1 hz'.2, hlt⟩ hq0'
      · apply le_of_not_gt
        intro hlt
        exact hne' q ⟨lt_trans hz'.1 hz.2, hlt⟩ hq0
  · refine Or.inr ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hmax : max p p' < min q q' :=
      max_lt (lt_min hpq h2) (lt_min h1 hpq')
    refine hex ⟨(max p p' + min q q') / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [hmax, le_max_left p p', le_max_right p p',
        min_le_left q q', min_le_right q q']

/-- 成分と成分のあいだの隙間に正則点がなければ、その隙間は首であり、
    首の値は両側の成分の端点の値に等しく、長さは非負である。
    各成分の両端の値は符号が反対なので、右の成分の左端の値は左の
    成分の左端の値と符号が反対であり、右の成分の右端の値は左の成分の
    左端の値に戻る。
    仮定：`0 < ℓ`、`r, r′` が解、両区間が正則成分、左の成分が右の
    成分の左にあり、隙間の内部で `r′ = 0` -/
theorem gap_neck_between_components {r rp : ℝ → ℝ} {l p q p' q' : ℝ}
    (hl : 0 < l) (hsol : IsC1Solution l r rp)
    (h : IsRegularComponent rp p q) (h' : IsRegularComponent rp p' q')
    (hgap : q ≤ p') (hno : ∀ z ∈ Ioo q p', rp z = 0) :
    ∃ c, (c = l ∨ c = -l) ∧ (∀ y ∈ Icc q p', r y = c)
      ∧ c = r q ∧ c = r p' ∧ 0 ≤ p' - q
      ∧ r p' = -r p ∧ r q' = r p := by
  obtain ⟨-, -, hflip, -⟩ := component_length_flip_cap hl hsol h
  obtain ⟨-, -, hflip', -⟩ := component_length_flip_cap hl hsol h'
  obtain ⟨hdr, hcont, hcirc⟩ := hsol
  obtain ⟨-, -, hq0, -⟩ := h
  obtain ⟨c, hc, hconst⟩ := CFT.DumbbellC1Comp.neck_gap
    hl hgap hdr hcirc hno hq0
  have hcq : c = r q := (hconst q ⟨le_rfl, hgap⟩).symm
  have hcp' : c = r p' := (hconst p' ⟨hgap, le_rfl⟩).symm
  refine ⟨c, hc, hconst, hcq, hcp', by linarith, ?_, ?_⟩
  · rw [← hcp', hcq, hflip]
  · rw [hflip', ← hcp', hcq, hflip, neg_neg]

/-! ### 貼り合わせ -/

/-- 点 `t` で左の関数から右の関数へつないだ関数 -/
noncomputable def glue (f g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x ≤ t then f x else g x

theorem glue_apply_left {f g : ℝ → ℝ} {t x : ℝ} (h : x ≤ t) :
    glue f g t x = f x := by
  unfold glue
  rw [if_pos h]

theorem glue_apply_right {f g : ℝ → ℝ} {t x : ℝ} (h : t < x) :
    glue f g t x = g x := by
  unfold glue
  rw [if_neg (not_le.mpr h)]

/-- 特異点で値が一致する二つの解をつないだ関数は、各点で微分でき、
    微分は微分どうしをつないだものである。
    仮定：両側で微分が与えられ、接合点で値が一致し、微分が消える -/
theorem glue_hasDeriv {r₁ rp₁ r₂ rp₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : ∀ y, HasDerivAt r₁ (rp₁ y) y)
    (h₂ : ∀ y, HasDerivAt r₂ (rp₂ y) y)
    (hr : r₁ t = r₂ t) (hp₁ : rp₁ t = 0) (hp₂ : rp₂ t = 0) :
    ∀ x, HasDerivAt (glue r₁ r₂ t) (glue rp₁ rp₂ t x) x := by
  intro x
  rcases lt_trichotomy x t with hx | hx | hx
  · have hev : glue r₁ r₂ t =ᶠ[𝓝 x] r₁ := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact glue_apply_left hy.le
    rw [glue_apply_left hx.le]
    exact (h₁ x).congr_of_eventuallyEq hev
  · rw [hx]
    rw [glue_apply_left le_rfl, hp₁]
    have hleft : HasDerivWithinAt (glue r₁ r₂ t) 0 (Iic t) t := by
      have hev : glue r₁ r₂ t =ᶠ[𝓝[Iic t] t] r₁ := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact glue_apply_left (mem_Iic.mp hy)
      have h := (h₁ t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev
        (mem_Iic.mpr le_rfl)
      rwa [hp₁] at h
    have hright : HasDerivWithinAt (glue r₁ r₂ t) 0 (Ici t) t := by
      have hev : glue r₁ r₂ t =ᶠ[𝓝[Ici t] t] r₂ := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rcases (mem_Ici.mp hy).eq_or_lt with h | h
        · rw [← h]
          exact (glue_apply_left le_rfl).trans hr
        · exact glue_apply_right h
      have h := (h₂ t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev
        (mem_Ici.mpr le_rfl)
      rwa [hp₂] at h
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt univ_mem
  · have hev : glue r₁ r₂ t =ᶠ[𝓝 x] r₂ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact glue_apply_right hy
    rw [glue_apply_right hx]
    exact (h₂ x).congr_of_eventuallyEq hev

/-- 接合点で値が一致する連続関数どうしの貼り合わせは連続である -/
theorem glue_continuous {f g : ℝ → ℝ} {t : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f t = g t) :
    Continuous (glue f g t) := by
  unfold glue
  apply Continuous.if _ hf hg
  intro a ha
  have ha' : a ∈ frontier (Iic t) := ha
  rw [frontier_Iic] at ha'
  have hat : a = t := Set.mem_singleton_iff.mp ha'
  rw [hat]
  exact h

/-- 特異点で値が一致する二つの `C¹` 解の貼り合わせは `C¹` 解である。
    仮定：両側が解、接合点で値が一致し、両側の微分が消える -/
theorem glue_solution {r₁ rp₁ r₂ rp₂ : ℝ → ℝ} {l t : ℝ}
    (h₁ : IsC1Solution l r₁ rp₁) (h₂ : IsC1Solution l r₂ rp₂)
    (hr : r₁ t = r₂ t) (hp₁ : rp₁ t = 0) (hp₂ : rp₂ t = 0) :
    IsC1Solution l (glue r₁ r₂ t) (glue rp₁ rp₂ t) := by
  obtain ⟨hdr₁, hcont₁, hcirc₁⟩ := h₁
  obtain ⟨hdr₂, hcont₂, hcirc₂⟩ := h₂
  refine ⟨glue_hasDeriv hdr₁ hdr₂ hr hp₁ hp₂,
    glue_continuous hcont₁ hcont₂ (by rw [hp₁, hp₂]), fun x => ?_⟩
  by_cases hx : x ≤ t
  · rw [glue_apply_left hx, glue_apply_left hx]
    exact hcirc₁ x
  · have hx' : t < x := not_le.mp hx
    rw [glue_apply_right hx', glue_apply_right hx']
    exact hcirc₂ x

/-- 符号の反転と平行移動は解を保つ -/
theorem neg_shift_solution {r rp : ℝ → ℝ} {l c : ℝ}
    (h : IsC1Solution l r rp) :
    IsC1Solution l (fun x => -r (x - c)) (fun x => -rp (x - c)) := by
  obtain ⟨hdr, hcont, hcirc⟩ := h
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · have hbase : HasDerivAt (fun x : ℝ => x - c) 1 x := by
      simpa using (hasDerivAt_id x).sub_const c
    simpa using ((hdr (x - c)).comp x hbase).neg
  · exact (hcont.comp (continuous_id.sub continuous_const)).neg
  · linear_combination hcirc (x - c)

/-- 帽子そのものは解である。仮定：`0 < ℓ` -/
theorem cap_solution {l : ℝ} (hl : 0 < l) :
    IsC1Solution l (fun x => l * sin (x / l)) (fun x => cos (x / l)) :=
  ⟨fun x => CFT.DumbbellC1.cap_hasDeriv l x hl.ne',
    Real.continuous_cos.comp (continuous_id.div_const l),
    fun x => CFT.DS.ds_cap_on_circle l x⟩

/-- 帽子・長さ `L` の首・帽子をつないだ関数は解である。
    仮定：`0 < ℓ`、`0 ≤ L` -/
theorem capNeckCap_solution {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) :
    IsC1Solution l (CFT.DumbbellC1Glue.capNeckCap l L)
      (CFT.DumbbellC1Glue.capNeckCapDeriv l L) :=
  ⟨fun x => CFT.DumbbellC1Glue.capNeckCap_hasDeriv l L x hl hL,
    CFT.DumbbellC1Glue.capNeckCapDeriv_continuous l L hl hL,
    fun x => CFT.DumbbellC1Glue.capNeckCap_circle l L x hl.ne'⟩

/-! ### 有限列の再構成 -/

/-- 首の区間の列を持つ解:区間の長さの列が与えられた列に一致し、
    各区間では `r` は定数 `ℓ` か `−ℓ` である -/
def IsSolutionWithNecks (l : ℝ) (Ls : List ℝ) (r rp : ℝ → ℝ) : Prop :=
  IsC1Solution l r rp ∧ ∃ intervals : List (ℝ × ℝ),
    intervals.map (fun p => p.2 - p.1) = Ls
      ∧ ∀ p ∈ intervals, p.1 ≤ p.2
        ∧ ∃ c, (c = l ∨ c = -l) ∧ ∀ y ∈ Icc p.1 p.2, r y = c

/-- 有限列の再構成（帰納法の形）:非負の長さの列に対して、最初の帽子が
    `x ≤ πℓ/2` で `r = ℓ sin(x/l)` である解が存在し、首の区間は
    `πℓ/2` 以右にあって長さが列に一致する。
    仮定：`0 < ℓ`、列の各元が非負 -/
theorem exists_solution_neck_list_aux {l : ℝ} (hl : 0 < l) :
    ∀ Ls : List ℝ, (∀ L ∈ Ls, 0 ≤ L) →
      ∃ r rp : ℝ → ℝ, ∃ intervals : List (ℝ × ℝ),
        IsC1Solution l r rp
        ∧ (∀ x ≤ π * l / 2, r x = l * sin (x / l) ∧ rp x = cos (x / l))
        ∧ intervals.map (fun p => p.2 - p.1) = Ls
        ∧ ∀ p ∈ intervals, π * l / 2 ≤ p.1 ∧ p.1 ≤ p.2
          ∧ ∃ c, (c = l ∨ c = -l) ∧ ∀ y ∈ Icc p.1 p.2, r y = c := by
  have hπl : 0 < π * l := mul_pos Real.pi_pos hl
  have hl' : l ≠ 0 := hl.ne'
  intro Ls
  induction Ls with
  | nil =>
    intro _
    exact ⟨fun x => l * sin (x / l), fun x => cos (x / l), [],
      cap_solution hl, fun x _ => ⟨rfl, rfl⟩, rfl,
      fun p hp => absurd hp (List.not_mem_nil p)⟩
  | cons L Ls ih =>
    intro hnonneg
    have hL : 0 ≤ L := hnonneg L (List.mem_cons_self L Ls)
    obtain ⟨r', rp', intervals', hsol', hinit', hlen', hprops'⟩ :=
      ih (fun M hM => hnonneg M (List.mem_cons_of_mem L hM))
    -- 接合点は首の右端、右側は符号を反転して平行移動した解
    set t : ℝ := π * l / 2 + L with htdef
    have hleft_val : CFT.DumbbellC1Glue.capNeckCap l L t = l :=
      CFT.DumbbellC1Glue.capNeckCap_eq_neck (by linarith) le_rfl hl.ne'
    have harg : t - (π * l + L) = -(π * l / 2) := by
      rw [htdef]
      ring
    have hinit_neg : r' (-(π * l / 2)) = -l ∧ rp' (-(π * l / 2)) = 0 := by
      obtain ⟨hr, hrp⟩ := hinit' (-(π * l / 2)) (by linarith)
      have e : (-(π * l / 2)) / l = -(π / 2) := by
        field_simp
        ring
      rw [e, sin_neg, sin_pi_div_two] at hr
      rw [e, cos_neg, cos_pi_div_two] at hrp
      exact ⟨by linarith [hr], hrp⟩
    have hright_val : -r' (t - (π * l + L)) = l := by
      rw [harg, hinit_neg.1, neg_neg]
    have hleft_deriv : CFT.DumbbellC1Glue.capNeckCapDeriv l L t = 0 := by
      unfold CFT.DumbbellC1Glue.capNeckCapDeriv
      by_cases h : t ≤ π * l / 2
      · rw [if_pos h]
        have ht : t = π * l / 2 := by linarith
        rw [ht]
        have e : π * l / 2 / l = π / 2 := by
          field_simp
          ring
        rw [e, cos_pi_div_two]
      · rw [if_neg h, if_pos le_rfl]
    have hright_deriv : -rp' (t - (π * l + L)) = 0 := by
      rw [harg, hinit_neg.2, neg_zero]
    refine ⟨glue (CFT.DumbbellC1Glue.capNeckCap l L)
        (fun x => -r' (x - (π * l + L))) t,
      glue (CFT.DumbbellC1Glue.capNeckCapDeriv l L)
        (fun x => -rp' (x - (π * l + L))) t,
      (π * l / 2, π * l / 2 + L)
        :: intervals'.map (fun p => (p.1 + (π * l + L), p.2 + (π * l + L))),
      glue_solution (capNeckCap_solution hl hL)
        (neg_shift_solution hsol')
        (hleft_val.trans hright_val.symm) hleft_deriv hright_deriv,
      ?_, ?_, ?_⟩
    · -- 最初の帽子は左側の帽子そのものである
      intro x hx
      have hxt : x ≤ t := by rw [htdef]; linarith
      rw [glue_apply_left hxt, glue_apply_left hxt]
      unfold CFT.DumbbellC1Glue.capNeckCap
        CFT.DumbbellC1Glue.capNeckCapDeriv
      rw [if_pos hx, if_pos hx]
      exact ⟨rfl, rfl⟩
    · -- 首の長さの列
      rw [List.map_cons, List.map_map]
      have hcomp : (fun p : ℝ × ℝ => p.2 - p.1)
          ∘ (fun p : ℝ × ℝ => (p.1 + (π * l + L), p.2 + (π * l + L)))
          = fun p : ℝ × ℝ => p.2 - p.1 := by
        funext p
        simp only [Function.comp_apply]
        ring
      rw [hcomp, hlen']
      show ((π * l / 2 + L) - π * l / 2) :: Ls = L :: Ls
      congr 1
      ring
    · -- 首の区間の性質
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨le_rfl, by linarith, l, Or.inl rfl, fun y hy => ?_⟩
        have hyt : y ≤ t := by rw [htdef]; dsimp only at hy; linarith [hy.2]
        rw [glue_apply_left hyt]
        exact CFT.DumbbellC1Glue.capNeckCap_eq_neck hy.1 hy.2 hl.ne'
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hp₀1, hp₀2, c, hc, hconst⟩ := hprops' p₀ hp₀
        refine ⟨by dsimp only; linarith, by dsimp only; linarith, -c, ?_, fun y hy => ?_⟩
        · rcases hc with rfl | rfl
          · exact Or.inr rfl
          · rw [neg_neg]
            exact Or.inl rfl
        · have hyt : t < y := by rw [htdef]; dsimp only at hy; linarith [hy.1]
          rw [glue_apply_right hyt]
          have hmem : y - (π * l + L) ∈ Icc p₀.1 p₀.2 :=
            ⟨by dsimp only at hy; linarith [hy.1], by dsimp only at hy; linarith [hy.2]⟩
          rw [hconst _ hmem]

/-- 有限個の首の長さの列が実現可能であるのは、各長さが非負であるときに
    限る。仮定：`0 < ℓ` -/
theorem exists_isSolutionWithNecks_iff {l : ℝ} (hl : 0 < l)
    (Ls : List ℝ) :
    (∃ r rp : ℝ → ℝ, IsSolutionWithNecks l Ls r rp)
      ↔ ∀ L ∈ Ls, 0 ≤ L := by
  constructor
  · rintro ⟨r, rp, -, intervals, hlen, hprops⟩ L hL
    rw [← hlen] at hL
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
    have hle := (hprops p hp).1
    linarith
  · intro hnonneg
    obtain ⟨r, rp, intervals, hsol, -, hlen, hprops⟩ :=
      exists_solution_neck_list_aux hl Ls hnonneg
    exact ⟨r, rp, hsol, intervals, hlen,
      fun p hp => ⟨(hprops p hp).2.1, (hprops p hp).2.2⟩⟩

end CFT.DumbbellC1Seq
