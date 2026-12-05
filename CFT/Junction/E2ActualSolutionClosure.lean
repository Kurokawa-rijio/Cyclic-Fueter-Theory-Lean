import CFT.Junction.E2ExistenceC2
import CFT.Junction.E2CornerValues
import CFT.Junction.E2DuEqLocalize
import CFT.Spherical.R1InteriorAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-
  命題帳 R1（拘束の伝播を実際の解に当てはめる）の閉じ・最終段
  (2026-12-03、最終理論ツリー葉 R1-L16c・R1-L16d)。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  角 (0, 0) の近くの正方形 [0, ε]×[0, ε] の上に存在する実際の解 F
  (`wedge_local_existence_globalC2_package` の与える解) について、
  解析版の拘束 C_u が小さい長方形の内部で消え、Duu r = candRuu F が
  成り立つことを示す。これが R1 の閉じ本体である。

  残っていた二つの論点と、その潰し方:

  (項目 1) 大域の非零性。組立て `e2_du_eq_of_globalC2_on` は平面全体での
  r, Ω ≠ 0 を仮定するが、存在定理は正方形の上での正値性しか保証しない
  (実際、構成された解は帽子データにより F.r (π/√2) 0 = capR (π/√2) = 0
  となるので、大域の非零性は偽である)。処方 (本人の指定するブレンド):
  値の側のブレンド関数
    φ(x) = s(4x−1)·x + (1−s(4x−1))·(1/4)   (s = Real.smoothTransition)
  は x ≥ 1/2 で φ(x) = x、すべての x で φ(x) ≥ 1/4 をみたす。
  F の r と Ω の値に φ を合成した修正場 F' は、
  (a) F.r, F.Om ≥ 3/4 となる小さい正方形の近傍 (開集合 {F.r > 1/2} ∩
      {F.Om > 1/2}) で F と一致し、
  (b) 平面全体で r, Ω ≥ 1/4 > 0、
  (c) GlobalC2 の証人を (鎖則で) 持ち運ぶ。
  よって組立ての大域仮定は F' でみたされ、変わらない領域での結論は
  F に移る。

  (項目 2) 三つの主定理の長方形版。第2段の輸送 `cuA_transport_interior`、
  第4段の組立て `cuA_eq_zero_interior`・`duu_eq_candidate_interior` は
  大域の発展方程式を仮定していた。ここでは WedgeEqsOn 版
  (`cuA_transport_interior_on` ほか) を証明する。証明は原本の写しで、
  大域の発展方程式は (i) 行 0 の方程式 `e2_diff_r_eq` の長方形版
  `e2_diff_r_eq_on` (方程式は点の近傍でしか使わない)、(ii) 一点での
  方程式の値、に置き換わり、大域の非零性は正方形上の正値性で足りる
  (`cuA_hasDerivAt_interior_on` は点ごとの非零だけを使う)。
-/

open Real Set Filter Topology

namespace CFT.E2

/-! ### 項目 1: ブレンド関数 φ とその正則性 -/

/-- 値の側のブレンド関数 φ(x) = s(4x−1)·x + (1−s(4x−1))·(1/4)
    (s = `Real.smoothTransition`)。x ≥ 1/2 では恒等、常に ≥ 1/4。 -/
noncomputable def e2Blend (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x - 1) * x
    + (1 - Real.smoothTransition (4 * x - 1)) * (1 / 4)

/-- φ の 1 階微分 (iteratedDeriv としての定義)。 -/
noncomputable def e2Blend₁ (x : ℝ) : ℝ := iteratedDeriv 1 e2Blend x

/-- φ の 2 階微分 (iteratedDeriv としての定義)。 -/
noncomputable def e2Blend₂ (x : ℝ) : ℝ := iteratedDeriv 2 e2Blend x

/-- (1 : WithTop ℕ∞) ≤ ↑(3 : ℕ∞) の形の大小関係のまとめ。 -/
private theorem le_three_top {m : ℕ∞} (h : m ≤ 3) :
    ((m : WithTop ℕ∞)) ≤ ((3 : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast h

/-- φ は C³ 級 (実際は滑らかだが、証人の持ち運びには 3 で足りる)。 -/
theorem e2Blend_contDiff : ContDiff ℝ ((3 : ℕ∞) : WithTop ℕ∞) e2Blend := by
  have hs : ContDiff ℝ ((3 : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => Real.smoothTransition (4 * x - 1)) := by
    have h := (Real.smoothTransition.contDiff (n := 3)).comp
      (f := fun x : ℝ => 4 * x - 1) (by fun_prop)
    exact h
  unfold e2Blend
  exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).mul contDiff_const)

/-- φ は連続。 -/
theorem e2Blend_continuous : Continuous e2Blend := e2Blend_contDiff.continuous

/-- x ≥ 1/2 では φ(x) = x。 -/
theorem e2Blend_id_of_ge {x : ℝ} (hx : (1 : ℝ) / 2 ≤ x) : e2Blend x = x := by
  have h1 : (1 : ℝ) ≤ 4 * x - 1 := by linarith
  rw [e2Blend, Real.smoothTransition.one_of_one_le h1]
  ring

/-- すべての x で φ(x) ≥ 1/4。 -/
theorem e2Blend_ge {x : ℝ} : (1 : ℝ) / 4 ≤ e2Blend x := by
  rcases le_or_lt x (1 / 4) with hx | hx
  · have h0 : 4 * x - 1 ≤ 0 := by linarith
    rw [e2Blend, Real.smoothTransition.zero_of_nonpos h0]
    norm_num
  · have hform : e2Blend x
        = 1 / 4 + Real.smoothTransition (4 * x - 1) * (x - 1 / 4) := by
      rw [e2Blend]; ring
    rw [hform]
    have hnn : 0 ≤ Real.smoothTransition (4 * x - 1) * (x - 1 / 4) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    linarith

/-- φ の微分は e2Blend₁。 -/
theorem e2Blend_hasDerivAt (x : ℝ) : HasDerivAt e2Blend (e2Blend₁ x) x := by
  have hd : Differentiable ℝ e2Blend :=
    e2Blend_contDiff.differentiable (le_three_top (by norm_num))
  rw [e2Blend₁, iteratedDeriv_one]
  exact hd.differentiableAt.hasDerivAt

/-- e2Blend₁ の微分は e2Blend₂。 -/
theorem e2Blend₁_hasDerivAt (x : ℝ) : HasDerivAt e2Blend₁ (e2Blend₂ x) x := by
  have hd : Differentiable ℝ (iteratedDeriv 1 e2Blend) :=
    e2Blend_contDiff.differentiable_iteratedDeriv 1 (by exact_mod_cast (by norm_num))
  have h2 : deriv (iteratedDeriv 1 e2Blend) = iteratedDeriv 2 e2Blend := by
    rw [← iteratedDeriv_succ]
  show HasDerivAt (iteratedDeriv 1 e2Blend) (iteratedDeriv 2 e2Blend x) x
  rw [← h2]
  exact hd.differentiableAt.hasDerivAt

/-- e2Blend₁ は連続。 -/
theorem e2Blend₁_continuous : Continuous e2Blend₁ :=
  e2Blend_contDiff.continuous_iteratedDeriv 1 (le_three_top (by norm_num))

/-- e2Blend₂ は連続。 -/
theorem e2Blend₂_continuous : Continuous e2Blend₂ :=
  e2Blend_contDiff.continuous_iteratedDeriv 2 (le_three_top (by norm_num))

/-! ### GlobalC2 の φ 合成 (鎖則) -/

/-- GlobalC2 の証人は値の側のブレンド φ との合成で持ち運べる:
    du' = φ'(d)·du、dv' = φ'(d)·dv、
    duv' = φ''(d)·du·dv + φ'(d)·duv (積の微分と鎖則)。 -/
theorem e2_globalC2_comp_blend {d du dv duv : ℝ → ℝ → ℝ}
    (hC : CFT.Goursat.GlobalC2 d du dv duv) :
    CFT.Goursat.GlobalC2 (fun u v => e2Blend (d u v))
      (fun u v => e2Blend₁ (d u v) * du u v)
      (fun u v => e2Blend₁ (d u v) * dv u v)
      (fun u v => e2Blend₂ (d u v) * du u v * dv u v
        + e2Blend₁ (d u v) * duv u v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cont
    have e : Function.uncurry (fun u v => e2Blend (d u v))
        = e2Blend ∘ Function.uncurry d := funext fun ⟨u, v⟩ => rfl
    rw [e]
    exact e2Blend_continuous.comp hC.cont
  · -- cont_u
    have e : Function.uncurry (fun u v => e2Blend₁ (d u v) * du u v)
        = fun p : ℝ × ℝ => e2Blend₁ (d p.1 p.2) * du p.1 p.2 :=
      funext fun ⟨u, v⟩ => rfl
    rw [e]
    exact (e2Blend₁_continuous.comp hC.cont).mul hC.cont_u
  · -- cont_v
    have e : Function.uncurry (fun u v => e2Blend₁ (d u v) * dv u v)
        = fun p : ℝ × ℝ => e2Blend₁ (d p.1 p.2) * dv p.1 p.2 :=
      funext fun ⟨u, v⟩ => rfl
    rw [e]
    exact (e2Blend₁_continuous.comp hC.cont).mul hC.cont_v
  · -- cont_uv
    have e : Function.uncurry
          (fun u v => e2Blend₂ (d u v) * du u v * dv u v
            + e2Blend₁ (d u v) * duv u v)
        = fun p : ℝ × ℝ => e2Blend₂ (d p.1 p.2) * du p.1 p.2 * dv p.1 p.2
            + e2Blend₁ (d p.1 p.2) * duv p.1 p.2 :=
      funext fun ⟨u, v⟩ => rfl
    rw [e]
    exact (((e2Blend₂_continuous.comp hC.cont).mul hC.cont_u).mul
      hC.cont_v).add ((e2Blend₁_continuous.comp hC.cont).mul hC.cont_uv)
  · -- deriv_u
    intro u v
    exact (e2Blend_hasDerivAt (d u v)).comp u (hC.deriv_u u v)
  · -- deriv_v
    intro u v
    exact (e2Blend_hasDerivAt (d u v)).comp v (hC.deriv_v u v)
  · -- deriv_uv_u
    intro u v
    have h1 : HasDerivAt (fun t => e2Blend₁ (d t v))
        (e2Blend₂ (d u v) * du u v) u :=
      (e2Blend₁_hasDerivAt (d u v)).comp u (hC.deriv_u u v)
    exact h1.mul (hC.deriv_uv_u u v)
  · -- deriv_uv_v
    intro u v
    have h1 : HasDerivAt (fun s => e2Blend₁ (d u s))
        (e2Blend₂ (d u v) * dv u v) v :=
      (e2Blend₁_hasDerivAt (d u v)).comp v (hC.deriv_v u v)
    have h2 := h1.mul (hC.deriv_uv_v u v)
    convert h2 using 1
    ring

/-! ### 修正場 F' = e2BlendFields F -/

/-- 修正場: r と Ω の値にブレンド φ を合成し、W はそのまま。 -/
noncomputable def e2BlendFields (F : CFT.Wedge.WedgeFields) :
    CFT.Wedge.WedgeFields where
  r := fun u v => e2Blend (F.r u v)
  Om := fun u v => e2Blend (F.Om u v)
  W := F.W

theorem e2BlendFields_r (F : CFT.Wedge.WedgeFields) :
    (e2BlendFields F).r = fun u v => e2Blend (F.r u v) := rfl

theorem e2BlendFields_Om (F : CFT.Wedge.WedgeFields) :
    (e2BlendFields F).Om = fun u v => e2Blend (F.Om u v) := rfl

theorem e2BlendFields_W (F : CFT.Wedge.WedgeFields) :
    (e2BlendFields F).W = F.W := rfl

/-- 修正場の GlobalC2 の証人 (添字 0 = r と 2 = Ω は鎖則で、
    添字 1 = W は元の証人のまま)。 -/
theorem e2_blend_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i)) :
    ∃ du' dv' duv' : Fin 3 → ℝ → ℝ → ℝ,
      ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields (e2BlendFields F) i)
        (du' i) (dv' i) (duv' i) := by
  refine ⟨![fun u v => e2Blend₁ (F.r u v) * du 0 u v, du 1,
      fun u v => e2Blend₁ (F.Om u v) * du 2 u v],
    ![fun u v => e2Blend₁ (F.r u v) * dv 0 u v, dv 1,
      fun u v => e2Blend₁ (F.Om u v) * dv 2 u v],
    ![fun u v => e2Blend₂ (F.r u v) * du 0 u v * dv 0 u v
        + e2Blend₁ (F.r u v) * duv 0 u v, duv 1,
      fun u v => e2Blend₂ (F.Om u v) * du 2 u v * dv 2 u v
        + e2Blend₁ (F.Om u v) * duv 2 u v], ?_⟩
  intro i
  fin_cases i
  · have h0 := hF 0
    rw [CFT.E2.e2Fields_zero] at h0
    simpa [CFT.E2.e2Fields_zero, e2BlendFields_r] using
      e2_globalC2_comp_blend h0
  · have h1 := hF 1
    rw [CFT.E2.e2Fields_one] at h1
    simpa [CFT.E2.e2Fields_one, e2BlendFields_W] using h1
  · have h2 := hF 2
    rw [CFT.E2.e2Fields_two] at h2
    simpa [CFT.E2.e2Fields_two, e2BlendFields_Om] using
      e2_globalC2_comp_blend h2

/-- 修正場の r は平面全体で 0 でない (≥ 1/4)。 -/
theorem e2BlendFields_r_ne {F : CFT.Wedge.WedgeFields} (u v : ℝ) :
    (e2BlendFields F).r u v ≠ 0 := by
  have h : (0 : ℝ) < e2Blend (F.r u v) :=
    lt_of_lt_of_le (by norm_num) e2Blend_ge
  exact ne_of_gt h

/-- 修正場の Ω は平面全体で 0 でない (≥ 1/4)。 -/
theorem e2BlendFields_Om_ne {F : CFT.Wedge.WedgeFields} (u v : ℝ) :
    (e2BlendFields F).Om u v ≠ 0 := by
  have h : (0 : ℝ) < e2Blend (F.Om u v) :=
    lt_of_lt_of_le (by norm_num) e2Blend_ge
  exact ne_of_gt h

/-! ### 変わらない領域での一致 -/

/-- ブレンドが効かない開集合 {F.r > 1/2} ∩ {F.Om > 1/2}。 -/
def e2BlendOpen (F : CFT.Wedge.WedgeFields) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => F.r p.1 p.2) ⁻¹' Set.Ioi (1 / 2)
    ∩ (fun p : ℝ × ℝ => F.Om p.1 p.2) ⁻¹' Set.Ioi (1 / 2)

/-- その開集合は実際に開 (F.r, F.Om の連続性は GlobalC2 から)。 -/
theorem e2BlendOpen_isOpen {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i)) :
    IsOpen (e2BlendOpen F) := by
  have hr : Continuous (fun p : ℝ × ℝ => F.r p.1 p.2) := by
    have h := (hF 0).cont
    rwa [CFT.E2.e2Fields_zero] at h
  have hOm : Continuous (fun p : ℝ × ℝ => F.Om p.1 p.2) := by
    have h := (hF 2).cont
    rwa [CFT.E2.e2Fields_two] at h
  exact (isOpen_Ioi.preimage hr).inter (isOpen_Ioi.preimage hOm)

/-- 開集合の上では修正場の値は元の場の値に一致する。 -/
theorem e2BlendFields_apply_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (h : (u, v) ∈ e2BlendOpen F) (i : Fin 3) :
    CFT.E2.e2Fields (e2BlendFields F) i u v
      = CFT.E2.e2Fields F i u v := by
  have h1 : (1 : ℝ) / 2 < F.r u v := h.1
  have h2 : (1 : ℝ) / 2 < F.Om u v := h.2
  fin_cases i
  · simpa [CFT.E2.e2Fields_zero, e2BlendFields_r] using e2Blend_id_of_ge h1.le
  · simpa [CFT.E2.e2Fields_one, e2BlendFields_W]
  · simpa [CFT.E2.e2Fields_two, e2BlendFields_Om] using e2Blend_id_of_ge h2.le

/-- 開集合の上では Du も一致する (切片の EventuallyEq)。 -/
theorem e2BlendFields_du_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) (i : Fin 3) :
    CFT.Wedge.Du (CFT.E2.e2Fields (e2BlendFields F) i) u v
      = CFT.Wedge.Du (CFT.E2.e2Fields F i) u v := by
  have hopen := e2BlendOpen_isOpen hF
  have hEv : (fun t => CFT.E2.e2Fields (e2BlendFields F) i t v)
      =ᶠ[𝓝 u] (fun t => CFT.E2.e2Fields F i t v) := by
    have hpre : IsOpen ((fun t : ℝ => (t, v)) ⁻¹' e2BlendOpen F) :=
      hopen.preimage (continuous_id.prod_mk continuous_const)
    have hmem : (fun t : ℝ => (t, v)) ⁻¹' e2BlendOpen F ∈ 𝓝 u :=
      hpre.mem_nhds huv
    filter_upwards [hmem] with t ht
    exact e2BlendFields_apply_eq ht i
  exact Filter.EventuallyEq.deriv_eq hEv

/-- 開集合の上では Dv も一致する。 -/
theorem e2BlendFields_dv_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) (i : Fin 3) :
    CFT.Wedge.Dv (CFT.E2.e2Fields (e2BlendFields F) i) u v
      = CFT.Wedge.Dv (CFT.E2.e2Fields F i) u v := by
  have hopen := e2BlendOpen_isOpen hF
  have hEv : (fun s => CFT.E2.e2Fields (e2BlendFields F) i u s)
      =ᶠ[𝓝 v] (fun s => CFT.E2.e2Fields F i u s) := by
    have hpre : IsOpen ((fun s : ℝ => (u, s)) ⁻¹' e2BlendOpen F) :=
      hopen.preimage (continuous_const.prod_mk continuous_id)
    have hmem : (fun s : ℝ => (u, s)) ⁻¹' e2BlendOpen F ∈ 𝓝 v :=
      hpre.mem_nhds huv
    filter_upwards [hmem] with s hs
    exact e2BlendFields_apply_eq hs i
  exact Filter.EventuallyEq.deriv_eq hEv

/-- 開集合の上では Duv も一致する (Dv の一致を切片に使う)。 -/
theorem e2BlendFields_duv_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) (i : Fin 3) :
    CFT.Wedge.Duv (CFT.E2.e2Fields (e2BlendFields F) i) u v
      = CFT.Wedge.Duv (CFT.E2.e2Fields F i) u v := by
  have hopen := e2BlendOpen_isOpen hF
  have hEv : (fun t => CFT.Wedge.Dv (CFT.E2.e2Fields (e2BlendFields F) i) t v)
      =ᶠ[𝓝 u] (fun t => CFT.Wedge.Dv (CFT.E2.e2Fields F i) t v) := by
    have hpre : IsOpen ((fun t : ℝ => (t, v)) ⁻¹' e2BlendOpen F) :=
      hopen.preimage (continuous_id.prod_mk continuous_const)
    have hmem : (fun t : ℝ => (t, v)) ⁻¹' e2BlendOpen F ∈ 𝓝 u :=
      hpre.mem_nhds huv
    filter_upwards [hmem] with t ht
    exact e2BlendFields_dv_eq hF ht i
  exact Filter.EventuallyEq.deriv_eq hEv

/-! ### 小さい正方形では F.r, F.Om ≥ 3/4 -/

/-- 角での値 1 と連続性から、小さい正方形の上では F.r, F.Om > 3/4。 -/
theorem e2_exists_small_square {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε : ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
      (3 / 4 : ℝ) < F.r u v ∧ (3 / 4 : ℝ) < F.Om u v := by
  have hr00 : F.r 0 0 = 1 := by
    have h := (hData.1 0 ⟨le_rfl, hε.le⟩).1
    rw [h]
    exact CFT.Wedge.corner_values.1
  have hOm00 : F.Om 0 0 = 1 := by
    have h := (hData.1 0 ⟨le_rfl, hε.le⟩).2.1
    rw [h]
    exact CFT.Wedge.corner_values.2.1
  have hcr : Continuous (Function.uncurry F.r) := by
    have h := (hF 0).cont
    rwa [CFT.E2.e2Fields_zero] at h
  have hco : Continuous (Function.uncurry F.Om) := by
    have h := (hF 2).cont
    rwa [CFT.E2.e2Fields_two] at h
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp
    (hcr.continuousAt (x := ((0 : ℝ), (0 : ℝ)))) (1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.mp
    (hco.continuousAt (x := ((0 : ℝ), (0 : ℝ)))) (1 / 4) (by norm_num)
  refine ⟨min (min (δ₁ / 2) (δ₂ / 2)) ε,
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) hε, min_le_right _ _, ?_⟩
  intro u hu v hv
  have hu1 : u ≤ δ₁ / 2 := le_trans hu.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv1 : v ≤ δ₁ / 2 := le_trans hv.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hu2 : u ≤ δ₂ / 2 := le_trans hu.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hv2 : v ≤ δ₂ / 2 := le_trans hv.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hum : u ≤ min (δ₁ / 2) (δ₂ / 2) := le_min hu1 hu2
  have hvm : v ≤ min (δ₁ / 2) (δ₂ / 2) := le_min hv1 hv2
  have hlt : min (δ₁ / 2) (δ₂ / 2) < min δ₁ δ₂ :=
    lt_min (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
  have hdist : dist (u, v) ((0 : ℝ), (0 : ℝ)) < min δ₁ δ₂ := by
    rw [Prod.dist_eq]
    show dist u 0 ⊔ dist v 0 < min δ₁ δ₂
    simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu.1,
      abs_of_nonneg hv.1]
    exact max_lt (lt_of_le_of_lt hum hlt) (lt_of_le_of_lt hvm hlt)
  have hdist₁ : dist (u, v) ((0 : ℝ), (0 : ℝ)) < δ₁ :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist (u, v) ((0 : ℝ), (0 : ℝ)) < δ₂ :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  have hr' := hδ₁' hdist₁
  have hOm' := hδ₂' hdist₂
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hr00] at hr'
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hOm00] at hOm'
  rw [Real.dist_eq] at hr' hOm'
  constructor <;> linarith [abs_lt.mp hr', abs_lt.mp hOm']

/-! ### 射影の形の一致補題 (方程式・データ・角の値の移行用) -/

theorem e2BlendFields_val_r_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (huv : (u, v) ∈ e2BlendOpen F) :
    (e2BlendFields F).r u v = F.r u v := by
  have h := e2BlendFields_apply_eq huv 0
  rwa [CFT.E2.e2Fields_zero, CFT.E2.e2Fields_zero] at h

theorem e2BlendFields_val_Om_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (huv : (u, v) ∈ e2BlendOpen F) :
    (e2BlendFields F).Om u v = F.Om u v := by
  have h := e2BlendFields_apply_eq huv 2
  rwa [CFT.E2.e2Fields_two, CFT.E2.e2Fields_two] at h

theorem e2BlendFields_val_W_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (huv : (u, v) ∈ e2BlendOpen F) :
    (e2BlendFields F).W u v = F.W u v := by
  have h := e2BlendFields_apply_eq huv 1
  rwa [CFT.E2.e2Fields_one, CFT.E2.e2Fields_one] at h

theorem e2BlendFields_du_r_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Du (e2BlendFields F).r u v = CFT.Wedge.Du F.r u v := by
  have h := e2BlendFields_du_eq hF huv 0
  rwa [CFT.E2.e2Fields_zero, CFT.E2.e2Fields_zero] at h

theorem e2BlendFields_du_Om_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Du (e2BlendFields F).Om u v = CFT.Wedge.Du F.Om u v := by
  have h := e2BlendFields_du_eq hF huv 2
  rwa [CFT.E2.e2Fields_two, CFT.E2.e2Fields_two] at h

theorem e2BlendFields_du_W_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Du (e2BlendFields F).W u v = CFT.Wedge.Du F.W u v := by
  have h := e2BlendFields_du_eq hF huv 1
  rwa [CFT.E2.e2Fields_one, CFT.E2.e2Fields_one] at h

theorem e2BlendFields_dv_r_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Dv (e2BlendFields F).r u v = CFT.Wedge.Dv F.r u v := by
  have h := e2BlendFields_dv_eq hF huv 0
  rwa [CFT.E2.e2Fields_zero, CFT.E2.e2Fields_zero] at h

theorem e2BlendFields_dv_Om_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Dv (e2BlendFields F).Om u v = CFT.Wedge.Dv F.Om u v := by
  have h := e2BlendFields_dv_eq hF huv 2
  rwa [CFT.E2.e2Fields_two, CFT.E2.e2Fields_two] at h

theorem e2BlendFields_dv_W_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Dv (e2BlendFields F).W u v = CFT.Wedge.Dv F.W u v := by
  have h := e2BlendFields_dv_eq hF huv 1
  rwa [CFT.E2.e2Fields_one, CFT.E2.e2Fields_one] at h

theorem e2BlendFields_duv_r_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Duv (e2BlendFields F).r u v = CFT.Wedge.Duv F.r u v := by
  have h := e2BlendFields_duv_eq hF huv 0
  rwa [CFT.E2.e2Fields_zero, CFT.E2.e2Fields_zero] at h

theorem e2BlendFields_duv_Om_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Duv (e2BlendFields F).Om u v = CFT.Wedge.Duv F.Om u v := by
  have h := e2BlendFields_duv_eq hF huv 2
  rwa [CFT.E2.e2Fields_two, CFT.E2.e2Fields_two] at h

theorem e2BlendFields_duv_W_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    {u v : ℝ} (huv : (u, v) ∈ e2BlendOpen F) :
    CFT.Wedge.Duv (e2BlendFields F).W u v = CFT.Wedge.Duv F.W u v := by
  have h := e2BlendFields_duv_eq hF huv 1
  rwa [CFT.E2.e2Fields_one, CFT.E2.e2Fields_one] at h

/-! ### 同定 (項目 1 の帰結): 実際の解自身に対する `e2_du_eq` の同定 -/

/-- ブレンドを経由して、組立て `e2_du_eq_of_globalC2_on` の結論
    (微分系の解 U の同定) を、修正していない元の場 F 自身について得る。
    仮定は正方形の上だけ: 方程式・データ・正値性・角の値。 -/
theorem e2_identification_actual {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i)
      (duv i))
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hpos : ∀ u ∈ Icc (0 : ℝ) ε, ∀ v ∈ Icc (0 : ℝ) ε,
      0 < F.r u v ∧ 0 < F.Om u v)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (hDvr0 : CFT.Wedge.Dv F.r 0 0 = 0)
    (hDvW0 : CFT.Wedge.Dv F.W 0 0 = 0)
    (hDvOm0 : CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0
      = CFT.E2.e2NeckData' F 2 0) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i u v, u ∈ Icc (0 : ℝ) δ → v ∈ Icc (0 : ℝ) δ →
          U i u v = CFT.Wedge.Du (CFT.E2.e2Fields F i) u v)
      ∧ (∀ i u v, u ∈ Icc (0 : ℝ) δ → v ∈ Icc (0 : ℝ) δ →
          CFT.E2.e2IntCand U i u v = CFT.E2.e2Fields F i u v)
      ∧ (∀ i u v, u ∈ Icc (0 : ℝ) δ → v ∈ Icc (0 : ℝ) δ →
          CFT.E2.e2IntCandV Uv i u v
            = CFT.Wedge.Dv (CFT.E2.e2Fields F i) u v) := by
  obtain ⟨δ, hδ, hδε, hsq⟩ := e2_exists_small_square hF hData hε
  -- 小さい正方形の点はブレンドの効かない開集合に入る
  have hmem : ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
      (u, v) ∈ e2BlendOpen F :=
    fun u hu v hv => ⟨(by
      show (1 : ℝ) / 2 < F.r u v
      have h := (hsq u hu v hv).1
      linarith), (by
      show (1 : ℝ) / 2 < F.Om u v
      have h := (hsq u hu v hv).2
      linarith)⟩
  have hmem00 : ((0 : ℝ), (0 : ℝ)) ∈ e2BlendOpen F :=
    hmem 0 ⟨le_rfl, hδ.le⟩ 0 ⟨le_rfl, hδ.le⟩
  obtain ⟨du', dv', duv', hF'⟩ := e2_blend_globalC2 hF
  -- 修正場の方程式 (小さい正方形の上)
  have hEq' : CFT.WedgeUniq.WedgeEqsOn δ δ (e2BlendFields F) := by
    intro u hu v hv
    have hm := hmem u hu v hv
    obtain ⟨e1, e2, e3⟩ := hEq u ⟨hu.1, le_trans hu.2 hδε⟩
      v ⟨hv.1, le_trans hv.2 hδε⟩
    rw [e2BlendFields_duv_r_eq hF hm, e2BlendFields_duv_Om_eq hF hm,
      e2BlendFields_duv_W_eq hF hm, e2BlendFields_du_r_eq hF hm,
      e2BlendFields_dv_r_eq hF hm, e2BlendFields_du_Om_eq hF hm,
      e2BlendFields_dv_Om_eq hF hm, e2BlendFields_val_r_eq hm,
      e2BlendFields_val_Om_eq hm, e2BlendFields_val_W_eq hm]
    exact ⟨e1, e2, e3⟩
  -- 修正場のデータ
  have hData' : CFT.WedgeUniq.WedgeDataOn δ δ (e2BlendFields F) := by
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have hm := hmem u hu 0 ⟨le_rfl, hδ.le⟩
      obtain ⟨d1, d2, d3⟩ := hData.1 u ⟨hu.1, le_trans hu.2 hδε⟩
      rw [e2BlendFields_val_r_eq hm, e2BlendFields_val_Om_eq hm,
        e2BlendFields_val_W_eq hm]
      exact ⟨d1, d2, d3⟩
    · have hm := hmem 0 ⟨le_rfl, hδ.le⟩ v hv
      obtain ⟨d1, d2, d3⟩ := hData.2 v ⟨hv.1, le_trans hv.2 hδε⟩
      rw [e2BlendFields_val_r_eq hm, e2BlendFields_val_Om_eq hm,
        e2BlendFields_val_W_eq hm]
      exact ⟨d1, d2, d3⟩
  -- 修正場の角の値
  have hcDu_r : CFT.Wedge.Du (e2BlendFields F).r 0 0 = 0 :=
    (e2BlendFields_du_r_eq hF hmem00).trans hRu0
  have hcDu_W : CFT.Wedge.Du (e2BlendFields F).W 0 0 = 1 / Real.sqrt 2 :=
    (e2BlendFields_du_W_eq hF hmem00).trans hQu0
  have hcDu_Om : CFT.Wedge.Du (e2BlendFields F).Om 0 0 = 0 :=
    (e2BlendFields_du_Om_eq hF hmem00).trans hSo0
  have hcDv_r : CFT.Wedge.Dv (e2BlendFields F).r 0 0 = 0 :=
    (e2BlendFields_dv_r_eq hF hmem00).trans hDvr0
  have hcDv_W : CFT.Wedge.Dv (e2BlendFields F).W 0 0 = 0 :=
    (e2BlendFields_dv_W_eq hF hmem00).trans hDvW0
  have hcDv_Om : CFT.Wedge.Dv (e2BlendFields F).Om 0 0
      = deriv CFT.Wedge.neckOm 0 :=
    (e2BlendFields_dv_Om_eq hF hmem00).trans hDvOm0
  have hcDeriv0 : deriv (fun s => CFT.Wedge.Du (e2BlendFields F).Om 0 s) 0
      = CFT.E2.e2NeckData' (e2BlendFields F) 2 0 := by
    have hEv : (fun s => CFT.Wedge.Du (e2BlendFields F).Om 0 s)
        =ᶠ[𝓝 (0 : ℝ)] (fun s => CFT.Wedge.Du F.Om 0 s) := by
      have hpre : IsOpen ((fun s : ℝ => ((0 : ℝ), s)) ⁻¹' e2BlendOpen F) :=
        (e2BlendOpen_isOpen hF).preimage
          (continuous_const.prod_mk continuous_id)
      have hmemN : (fun s : ℝ => ((0 : ℝ), s)) ⁻¹' e2BlendOpen F
          ∈ 𝓝 (0 : ℝ) := hpre.mem_nhds hmem00
      filter_upwards [hmemN] with s hs
      exact e2BlendFields_du_Om_eq hF hs
    have h1 : deriv (fun s => CFT.Wedge.Du (e2BlendFields F).Om 0 s) 0
        = deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 := hEv.deriv_eq
    have h2 : CFT.E2.e2NeckData' (e2BlendFields F) 2 0
        = CFT.E2.e2NeckData' F 2 0 := by
      have e1 := congrFun (CFT.E2.e2NeckData'_two (e2BlendFields F)) 0
      have e2 := congrFun (CFT.E2.e2NeckData'_two F) 0
      rw [e1, e2]
      show (deriv CFT.Wedge.neckOm 0 / CFT.Wedge.neckOm 0)
          * CFT.Wedge.Du (e2BlendFields F).Om 0 0
          - (CFT.Wedge.neckOm 0) ^ 2
        = (deriv CFT.Wedge.neckOm 0 / CFT.Wedge.neckOm 0)
          * CFT.Wedge.Du F.Om 0 0 - (CFT.Wedge.neckOm 0) ^ 2
      rw [e2BlendFields_du_Om_eq hF hmem00]
    rw [h1, h2]
    exact hDeriv0
  -- 組立てを修正場に適用し、結論を F に戻す
  obtain ⟨δ', hδ', U, Uu, Uv, Uuv, hC2, hU', hCand', hCandV'⟩ :=
    CFT.E2.e2_du_eq_of_globalC2_on hδ hF' hEq' hData'
      (fun u v => e2BlendFields_r_ne u v)
      (fun u v => e2BlendFields_Om_ne u v)
      hcDu_r hcDu_W hcDu_Om hcDv_r hcDv_W hcDv_Om hcDeriv0
  refine ⟨min δ' δ, lt_min hδ' hδ, le_trans (min_le_right _ _) hδε,
    U, Uu, Uv, Uuv, hC2, ?_, ?_, ?_⟩
  · intro i u v hu hv
    have hu' : u ∈ Icc (0 : ℝ) δ' := ⟨hu.1, le_trans hu.2 (min_le_left _ _)⟩
    have hv' : v ∈ Icc (0 : ℝ) δ' := ⟨hv.1, le_trans hv.2 (min_le_left _ _)⟩
    have huδ : u ∈ Icc (0 : ℝ) δ := ⟨hu.1, le_trans hu.2 (min_le_right _ _)⟩
    have hvδ : v ∈ Icc (0 : ℝ) δ := ⟨hv.1, le_trans hv.2 (min_le_right _ _)⟩
    rw [hU' i u v hu' hv']
    exact e2BlendFields_du_eq hF (hmem u huδ v hvδ) i
  · intro i u v hu hv
    have hu' : u ∈ Icc (0 : ℝ) δ' := ⟨hu.1, le_trans hu.2 (min_le_left _ _)⟩
    have hv' : v ∈ Icc (0 : ℝ) δ' := ⟨hv.1, le_trans hv.2 (min_le_left _ _)⟩
    have huδ : u ∈ Icc (0 : ℝ) δ := ⟨hu.1, le_trans hu.2 (min_le_right _ _)⟩
    have hvδ : v ∈ Icc (0 : ℝ) δ := ⟨hv.1, le_trans hv.2 (min_le_right _ _)⟩
    rw [hCand' i u v hu' hv']
    exact e2BlendFields_apply_eq (hmem u huδ v hvδ) i
  · intro i u v hu hv
    have hu' : u ∈ Icc (0 : ℝ) δ' := ⟨hu.1, le_trans hu.2 (min_le_left _ _)⟩
    have hv' : v ∈ Icc (0 : ℝ) δ' := ⟨hv.1, le_trans hv.2 (min_le_left _ _)⟩
    have huδ : u ∈ Icc (0 : ℝ) δ := ⟨hu.1, le_trans hu.2 (min_le_right _ _)⟩
    have hvδ : v ∈ Icc (0 : ℝ) δ := ⟨hv.1, le_trans hv.2 (min_le_right _ _)⟩
    rw [hCandV' i u v hu' hv']
    exact e2BlendFields_dv_eq hF (hmem u huδ v hvδ) i

/-! ### 項目 2: 三つの主定理の長方形版 -/

-- 行 0 の方程式の長方形版 `e2_diff_r_eq_on` は既存
-- (`CFT.Junction.E2DiffLocalize`、R1 第5段) にあるので、それを使う。

/-- `cuA_hasDerivAt_interior` の長方形版: 非零性は点 (u, v) での値だけを使う。 -/
theorem cuA_hasDerivAt_interior_on {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    {δ : ℝ} (hδ : 0 < δ)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = CFT.Wedge.Du (CFT.E2.e2Fields F i) u v)
    {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) δ) (hv : v ∈ Ioo (0:ℝ) δ)
    (hr : F.r u v ≠ 0) (hOm : F.Om u v ≠ 0) :
    HasDerivAt (fun v' => CFT.R1.cuA F u v')
      (CFT.E2.e2DiffDuv F 0 u v
        - ((CFT.Wedge.Duv F.Om u v * F.Om u v
              - CFT.Wedge.Du F.Om u v * CFT.Wedge.Dv F.Om u v) / F.Om u v ^ 2
            * CFT.Wedge.Du F.r u v
            + CFT.Wedge.Du F.Om u v / F.Om u v * CFT.Wedge.Duv F.r u v)
        + (2 * (CFT.Wedge.Duv F.W u v * CFT.Wedge.Du F.W u v
              + CFT.Wedge.Du F.W u v * CFT.Wedge.Duv F.W u v) * F.r u v
            - 2 * (CFT.Wedge.Du F.W u v * CFT.Wedge.Du F.W u v)
              * CFT.Wedge.Dv F.r u v) / F.r u v ^ 2) v := by
  -- (a) 3階の交換: Duu r の v 微分は e2DiffDuv F 0
  have hA : HasDerivAt (fun v' => CFT.Wedge.Duu F.r u v')
      (CFT.E2.e2DiffDuv F 0 u v) v := by
    have heq1 : (fun v' => CFT.Wedge.Duu F.r u v') =ᶠ[𝓝 v]
        (fun v' => Uu 0 u v') := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
      exact CFT.R1.duu_eq_Uu_of_mem_Icc hδ hC2 hU hu
        ⟨le_of_lt hv'.1, le_of_lt hv'.2⟩
    have hUv : HasDerivAt (fun v' => Uu 0 u v') (Uuv 0 u v) v :=
      (hC2 0).deriv_uv_v u v
    have hA' : HasDerivAt (fun v' => CFT.Wedge.Duu F.r u v') (Uuv 0 u v) v :=
      hUv.congr_of_eventuallyEq heq1
    rwa [CFT.R1.r1_uuv_eq_diffDuv hδ hC2 hU hu hv] at hA'
  -- (b) 2階の交換: Dv (Du X) = Duv X
  have hDuOm_v : HasDerivAt (fun v' => CFT.Wedge.Du F.Om u v')
      (CFT.Wedge.Duv F.Om u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 2 u v
    rwa [CFT.E2.e2Fields_two] at h
  have hDuR_v : HasDerivAt (fun v' => CFT.Wedge.Du F.r u v')
      (CFT.Wedge.Duv F.r u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 0 u v
    rwa [CFT.E2.e2Fields_zero] at h
  have hDuW_v : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 1 u v
    rwa [CFT.E2.e2Fields_one] at h
  have hOm_v : HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v := by
    have h := (hF 2).deriv_v u v
    rw [CFT.E2.e2Fields_two] at h
    have hdv : dv 2 u v = CFT.Wedge.Dv F.Om u v := by
      have h2 := CFT.E2.e2_dv_eq hF 2 u v
      rw [CFT.E2.e2Fields_two] at h2
      exact h2.symm
    rwa [hdv] at h
  have hR_v : HasDerivAt (fun v' => F.r u v') (CFT.Wedge.Dv F.r u v) v := by
    have h := (hF 0).deriv_v u v
    rw [CFT.E2.e2Fields_zero] at h
    have hdv : dv 0 u v = CFT.Wedge.Dv F.r u v := by
      have h2 := CFT.E2.e2_dv_eq hF 0 u v
      rw [CFT.E2.e2Fields_zero] at h2
      exact h2.symm
    rwa [hdv] at h
  -- (c) 三つの項の合成
  have hB : HasDerivAt
      (fun v' => (CFT.Wedge.Du F.Om u v' / F.Om u v') * CFT.Wedge.Du F.r u v')
      _ v :=
    (hDuOm_v.div hOm_v hOm).mul hDuR_v
  have hW2 : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v' * CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v * CFT.Wedge.Du F.W u v
        + CFT.Wedge.Du F.W u v * CFT.Wedge.Duv F.W u v) v :=
    hDuW_v.mul hDuW_v
  have hC : HasDerivAt
      (fun v' => 2 * (CFT.Wedge.Du F.W u v' * CFT.Wedge.Du F.W u v') / F.r u v')
      _ v :=
    (hW2.const_mul 2).div hR_v hr
  have hfun : (fun v' => CFT.R1.cuA F u v')
      = fun v' => CFT.Wedge.Duu F.r u v'
          - (CFT.Wedge.Du F.Om u v' / F.Om u v') * CFT.Wedge.Du F.r u v'
          + 2 * (CFT.Wedge.Du F.W u v' * CFT.Wedge.Du F.W u v') / F.r u v' := by
    funext v'
    simp only [CFT.R1.cuA, pow_two]
  rw [hfun]
  exact (hA.sub hB).add hC

set_option maxHeartbeats 1000000 in
/-- 輸送方程式 `cuA_transport_interior` の長方形版 (WedgeEqsOn の仮定で)。
    証明は原本の写し: 大域の発展方程式は、行 0 については既存の長方形版
    `e2_diff_r_eq_on` (E2DiffLocalize) に、他の行については点 (u, v) での
    値に置き換わり、非零性は正方形の上の正値性で足りる。 -/
theorem cuA_transport_interior_on {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε δ : ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hε : 0 < ε) (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hpos : ∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
    (hδ : 0 < δ) (hδε : δ ≤ ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = CFT.Wedge.Du (CFT.E2.e2Fields F i) u v) :
    ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      CFT.Wedge.Dv (CFT.R1.cuA F) u v
        = -(CFT.Wedge.Dv F.r u v / F.r u v) * CFT.R1.cuA F u v := by
  intro u v hu hv
  have huε : u ∈ Ioo (0:ℝ) ε := ⟨hu.1, lt_of_lt_of_le hu.2 hδε⟩
  have hvε : v ∈ Ioo (0:ℝ) ε := ⟨hv.1, lt_of_lt_of_le hv.2 hδε⟩
  have hr0 : F.r u v ≠ 0 :=
    (hpos u ⟨hu.1.le, huε.2.le⟩ v ⟨hv.1.le, hvε.2.le⟩).1.ne'
  have hOm0 : F.Om u v ≠ 0 :=
    (hpos u ⟨hu.1.le, huε.2.le⟩ v ⟨hv.1.le, hvε.2.le⟩).2.ne'
  -- (a) 3階の交換: Duu r の v 微分は e2DiffDuv F 0
  have hA : HasDerivAt (fun v' => CFT.Wedge.Duu F.r u v')
      (CFT.E2.e2DiffDuv F 0 u v) v := by
    have heq1 : (fun v' => CFT.Wedge.Duu F.r u v') =ᶠ[𝓝 v]
        (fun v' => Uu 0 u v') := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
      have hv'I : v' ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv'.1, le_of_lt hv'.2⟩
      have hstep : (fun t => CFT.Wedge.Du F.r t v') =ᶠ[𝓝 u]
          (fun t => U 0 t v') := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
        have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have h := hU 0 t v' htI hv'I
        rw [CFT.E2.e2Fields_zero] at h
        exact h.symm
      have h2 : CFT.Wedge.Duu F.r u v'
          = deriv (fun t => CFT.Wedge.Du F.r t v') u := rfl
      have h3 : Uu 0 u v' = deriv (fun t => U 0 t v') u :=
        (((hC2 0).deriv_u u v').deriv).symm
      rw [h2, h3]
      exact Filter.EventuallyEq.deriv_eq hstep
    have hUv : HasDerivAt (fun v' => Uu 0 u v') (Uuv 0 u v) v :=
      (hC2 0).deriv_uv_v u v
    have hA' : HasDerivAt (fun v' => CFT.Wedge.Duu F.r u v') (Uuv 0 u v) v :=
      hUv.congr_of_eventuallyEq heq1
    rwa [CFT.R1.r1_uuv_eq_diffDuv hδ hC2 hU hu hv] at hA'
  -- (b) 2階の交換: Dv (Du X) = Duv X
  have hDuOm_v : HasDerivAt (fun v' => CFT.Wedge.Du F.Om u v')
      (CFT.Wedge.Duv F.Om u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 2 u v
    rwa [CFT.E2.e2Fields_two] at h
  have hDuR_v : HasDerivAt (fun v' => CFT.Wedge.Du F.r u v')
      (CFT.Wedge.Duv F.r u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 0 u v
    rwa [CFT.E2.e2Fields_zero] at h
  have hDuW_v : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 1 u v
    rwa [CFT.E2.e2Fields_one] at h
  have hOm_v : HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v := by
    have h := (hF 2).deriv_v u v
    rw [CFT.E2.e2Fields_two] at h
    have hdv : dv 2 u v = CFT.Wedge.Dv F.Om u v := by
      have h2 := CFT.E2.e2_dv_eq hF 2 u v
      rw [CFT.E2.e2Fields_two] at h2
      exact h2.symm
    rwa [hdv] at h
  have hR_v : HasDerivAt (fun v' => F.r u v') (CFT.Wedge.Dv F.r u v) v := by
    have h := (hF 0).deriv_v u v
    rw [CFT.E2.e2Fields_zero] at h
    have hdv : dv 0 u v = CFT.Wedge.Dv F.r u v := by
      have h2 := CFT.E2.e2_dv_eq hF 0 u v
      rw [CFT.E2.e2Fields_zero] at h2
      exact h2.symm
    rwa [hdv] at h
  -- (c) 三つの項の合成
  have hB : HasDerivAt
      (fun v' => (CFT.Wedge.Du F.Om u v' / F.Om u v') * CFT.Wedge.Du F.r u v')
      _ v :=
    (hDuOm_v.div hOm_v hOm0).mul hDuR_v
  have hW2 : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v' * CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v * CFT.Wedge.Du F.W u v
        + CFT.Wedge.Du F.W u v * CFT.Wedge.Duv F.W u v) v :=
    hDuW_v.mul hDuW_v
  have hC : HasDerivAt
      (fun v' => 2 * (CFT.Wedge.Du F.W u v' * CFT.Wedge.Du F.W u v') / F.r u v')
      _ v :=
    (hW2.const_mul 2).div hR_v hr0
  have hfun : (fun v' => CFT.R1.cuA F u v')
      = fun v' => CFT.Wedge.Duu F.r u v'
          - (CFT.Wedge.Du F.Om u v' / F.Om u v') * CFT.Wedge.Du F.r u v'
          + 2 * (CFT.Wedge.Du F.W u v' * CFT.Wedge.Du F.W u v') / F.r u v' := by
    funext v'
    simp only [CFT.R1.cuA, pow_two]
  have hcomb : HasDerivAt (fun v' => CFT.R1.cuA F u v')
      (CFT.E2.e2DiffDuv F 0 u v
        - ((CFT.Wedge.Duv F.Om u v * F.Om u v
              - CFT.Wedge.Du F.Om u v * CFT.Wedge.Dv F.Om u v) / F.Om u v ^ 2
            * CFT.Wedge.Du F.r u v
            + CFT.Wedge.Du F.Om u v / F.Om u v * CFT.Wedge.Duv F.r u v)
        + (2 * (CFT.Wedge.Duv F.W u v * CFT.Wedge.Du F.W u v
              + CFT.Wedge.Du F.W u v * CFT.Wedge.Duv F.W u v) * F.r u v
            - 2 * (CFT.Wedge.Du F.W u v * CFT.Wedge.Du F.W u v)
              * CFT.Wedge.Dv F.r u v) / F.r u v ^ 2) v := by
    rw [hfun]
    exact (hA.sub hB).add hC
  -- 行 0 の方程式に要る微分可能性
  have hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v := by
    intro u'
    have h := CFT.E2.e2_comm_deriv_of_globalC2 hF 0 u' v
    rwa [CFT.E2.e2Fields_zero] at h
  have hOm_u : DifferentiableAt ℝ (fun u' => F.Om u' v) u := by
    have h := CFT.E2.e2_slice_diff_u_of_globalC2 hF 2 u v
    rwa [CFT.E2.e2Fields_two] at h
  have hW_u : DifferentiableAt ℝ (fun u' => F.W u' v) u := by
    have h := CFT.E2.e2_slice_diff_u_of_globalC2 hF 1 u v
    rwa [CFT.E2.e2Fields_one] at h
  have hr_u : DifferentiableAt ℝ (fun u' => F.r u' v) u := by
    have h := CFT.E2.e2_slice_diff_u_of_globalC2 hF 0 u v
    rwa [CFT.E2.e2Fields_zero] at h
  have hDu_u : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u := by
    have heq : (fun u' => CFT.Wedge.Du F.r u' v) =ᶠ[𝓝 u]
        (fun u' => U 0 u' v) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
      have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hvI : v ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
      have h := hU 0 t v htI hvI
      rw [CFT.E2.e2Fields_zero] at h
      exact h.symm
    exact ((hC2 0).deriv_u u v).differentiableAt.congr_of_eventuallyEq heq
  have hDv_u : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u := by
    have h := CFT.E2.e2_dv_diff_of_globalC2 hF 0 u v
    rwa [CFT.E2.e2Fields_zero] at h
  -- 行 0: Duv (Du r) = 方程式の u 微分 (長方形版の鎖則展開)
  have hrow0 := e2_diff_r_eq_on hEq huε ⟨hv.1.le, hvε.2.le⟩
    hComm_r hOm_u hW_u hr_u hDu_u hDv_u hr0
  -- 方程式 (3本) の点 (u, v) での値
  have hEqpt := hEq u ⟨hu.1.le, huε.2.le⟩ v ⟨hv.1.le, hvε.2.le⟩
  have hEv_r : CFT.Wedge.Duv F.r u v
      = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
        (CFT.Wedge.Dv F.r u v) (F.r u v) :=
    hEqpt.1
  have hEv_Om : CFT.Wedge.Duv F.Om u v
      = CFT.Wedge.rhsOm (F.Om u v) (CFT.Wedge.Du F.Om u v)
        (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v) :=
    hEqpt.2.1
  have hEv_W : CFT.Wedge.Duv F.W u v
      = CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v) :=
    hEqpt.2.2
  -- 微分値の展開と代数核への帰着
  have hunfold : CFT.E2.e2DiffDuv F 0 u v
      = CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v := by
    simp only [CFT.E2.e2DiffDuv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  show deriv (fun v' => CFT.R1.cuA F u v') v
    = -(CFT.Wedge.Dv F.r u v / F.r u v) * CFT.R1.cuA F u v
  rw [hcomb.deriv, hunfold, hrow0, hEv_Om, hEv_W, hEv_r]
  simp only [CFT.R1.cuA, CFT.Wedge.rhsR, CFT.Wedge.rhsOm, CFT.Wedge.rhsW]
  have hr' : F.r u v ≠ 0 := hr0
  have hOm' : F.Om u v ≠ 0 := hOm0
  field_simp
  ring

/-- 組立て `cuA_eq_zero_interior` の長方形版: 輸送方程式 (長方形版) と
    帽子での初期値 0 から、内部の点で C_u = 0。非零性は、正方形の上の
    正値性が切片の区間全体を覆うことで足りる。 -/
theorem cuA_eq_zero_interior_on {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε δ : ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hpos : ∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
    (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = CFT.Wedge.Du (CFT.E2.e2Fields F i) u v)
    (htrans : ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      CFT.Wedge.Dv (CFT.R1.cuA F) u v
        = -(CFT.Wedge.Dv F.r u v / F.r u v) * CFT.R1.cuA F u v) :
    ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      CFT.Wedge.capR u ≠ 0 → CFT.R1.cuA F u v = 0 := by
  intro u v hu hv hcap
  have huε : u ∈ Ioo (0:ℝ) ε := ⟨hu.1, lt_of_lt_of_le hu.2 hδε⟩
  -- 切片の点での正値性 (正方形の上)
  have hseg : ∀ w ∈ Icc (0:ℝ) v, 0 < F.r u w ∧ 0 < F.Om u w :=
    fun w hw => hpos u ⟨hu.1.le, huε.2.le⟩ w
      ⟨hw.1, le_trans hw.2 (le_trans hv.2.le hδε)⟩
  -- v 切片の連続性
  have hDuOm : Continuous (fun v' => CFT.Wedge.Du F.Om u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := CFT.E2.e2_comm_of_globalC2 hF 2 u v'
      rw [CFT.E2.e2Fields_two] at h
      exact h.continuousAt
  have hDuR : Continuous (fun v' => CFT.Wedge.Du F.r u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := CFT.E2.e2_comm_of_globalC2 hF 0 u v'
      rw [CFT.E2.e2Fields_zero] at h
      exact h.continuousAt
  have hDuW : Continuous (fun v' => CFT.Wedge.Du F.W u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := CFT.E2.e2_comm_of_globalC2 hF 1 u v'
      rw [CFT.E2.e2Fields_one] at h
      exact h.continuousAt
  have hOmv : Continuous (fun v' => F.Om u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := (hF 2).deriv_v u v'
      rw [CFT.E2.e2Fields_two] at h
      exact h.continuousAt
  have hRv : Continuous (fun v' => F.r u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := (hF 0).deriv_v u v'
      rw [CFT.E2.e2Fields_zero] at h
      exact h.continuousAt
  -- (i) φ は Icc 0 v 上で連続
  have hcu_cont : ContinuousOn (fun v' => CFT.R1.cuA F u v') (Icc (0:ℝ) v) := by
    have hDuu : ContinuousOn (fun v' => CFT.Wedge.Duu F.r u v') (Icc (0:ℝ) v) := by
      have hUu : Continuous (fun v' => Uu 0 u v') :=
        continuous_iff_continuousAt.mpr fun v' =>
          ((hC2 0).deriv_uv_v u v').continuousAt
      apply hUu.continuousOn.congr
      intro v' hv'
      exact CFT.R1.duu_eq_Uu_of_mem_Icc hδ hC2 hU hu
        ⟨hv'.1, le_trans hv'.2 hv.2.le⟩
    have hfun : (fun v' => CFT.R1.cuA F u v')
        = fun v' => CFT.Wedge.Duu F.r u v'
            - (CFT.Wedge.Du F.Om u v' / F.Om u v') * CFT.Wedge.Du F.r u v'
            + 2 * (CFT.Wedge.Du F.W u v') ^ 2 / F.r u v' := by
      funext v'
      simp only [CFT.R1.cuA]
    rw [hfun]
    exact ((hDuu.sub
      ((hDuOm.continuousOn.div hOmv.continuousOn
        (fun v' hv' => (hseg v' hv').2.ne')).mul
        hDuR.continuousOn)).add
      ((continuous_const.continuousOn.mul (hDuW.continuousOn.pow 2)).div
        hRv.continuousOn (fun v' hv' => (hseg v' hv').1.ne')))
  have hφ_cont : ContinuousOn
      (fun v' => CFT.R1.cuA F u v' * F.r u v') (Icc (0:ℝ) v) :=
    hcu_cont.mul hRv.continuousOn
  -- (ii) φ は Ioo 0 v 上で微分可能で微分 0
  have hφ_deriv : ∀ v' ∈ Ioo (0:ℝ) v,
      HasDerivAt (fun v'' => CFT.R1.cuA F u v'' * F.r u v'') 0 v' := by
    intro v' hv'
    have hv'δ : v' ∈ Ioo (0:ℝ) δ := ⟨hv'.1, lt_trans hv'.2 hv.2⟩
    have hv'ε : v' ∈ Icc (0:ℝ) ε :=
      ⟨hv'.1.le, le_trans (le_trans hv'.2.le hv.2.le) hδε⟩
    have hcu := cuA_hasDerivAt_interior_on hF hδ hC2 hU hu hv'δ
      (hpos u ⟨hu.1.le, huε.2.le⟩ v' hv'ε).1.ne'
      (hpos u ⟨hu.1.le, huε.2.le⟩ v' hv'ε).2.ne'
    have hR : HasDerivAt (fun v'' => F.r u v'') (CFT.Wedge.Dv F.r u v') v' := by
      have h := (hF 0).deriv_v u v'
      rw [CFT.E2.e2Fields_zero] at h
      have hdv : dv 0 u v' = CFT.Wedge.Dv F.r u v' := by
        have h2 := CFT.E2.e2_dv_eq hF 0 u v'
        rw [CFT.E2.e2Fields_zero] at h2
        exact h2.symm
      rwa [hdv] at h
    have hA_eq : deriv (fun v'' => CFT.R1.cuA F u v'') v'
        = -(CFT.Wedge.Dv F.r u v' / F.r u v') * CFT.R1.cuA F u v' :=
      htrans u v' hu hv'δ
    have hr' : F.r u v' ≠ 0 := (hpos u ⟨hu.1.le, huε.2.le⟩ v' hv'ε).1.ne'
    have hval : deriv (fun v'' => CFT.R1.cuA F u v'') v' * F.r u v'
        + CFT.R1.cuA F u v' * CFT.Wedge.Dv F.r u v' = 0 := by
      rw [hA_eq]
      field_simp
      ring
    have hmul := hcu.mul hR
    rw [← hcu.deriv] at hmul
    rwa [hval] at hmul
  -- (iii) 平均値定理で φ v = φ 0、φ 0 = 0
  have hconst : CFT.R1.cuA F u v * F.r u v = 0 := by
    have h := CFT.R1.const_of_deriv_eq_zero_Icc hv.1 hφ_cont hφ_deriv v
      ⟨le_of_lt hv.1, le_rfl⟩
    rw [CFT.R1.cuA_hat_eq_zero hData huε hcap, zero_mul] at h
    exact h
  exact (mul_eq_zero.mp hconst).resolve_right
    ((hpos u ⟨hu.1.le, huε.2.le⟩ v ⟨hv.1.le, le_trans hv.2.le hδε⟩).1.ne')

/-- 組立て `duu_eq_candidate_interior` の長方形版。 -/
theorem duu_eq_candidate_interior_on {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε δ : ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hpos : ∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
    (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = CFT.Wedge.Du (CFT.E2.e2Fields F i) u v)
    (htrans : ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      CFT.Wedge.Dv (CFT.R1.cuA F) u v
        = -(CFT.Wedge.Dv F.r u v / F.r u v) * CFT.R1.cuA F u v) :
    ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      CFT.Wedge.capR u ≠ 0 → CFT.Wedge.Duu F.r u v = CFT.R1.candRuu F u v :=
  fun u v hu hv hcap =>
    (CFT.R1.cuA_eq_zero_iff F u v).mp
      (cuA_eq_zero_interior_on hF hData hpos hε hδ hδε hC2 hU htrans
        u v hu hv hcap)

/-! ### 最終定理: 実際の解に対する R1 の閉じ -/

/-- **R1 の閉じ (実際の解)**: 存在定理の与える実際の解 F について、
    小さい長方形の内部で解析版の拘束 C_u が消え、Duu F.r = candRuu F が
    成り立つ。これは命題帳 R1 の第1段の組立て
    (`CFT.R1.duu_eq_candidate` / `cuA_eq_zero_iff`) が要求する形そのもので、
    残る仮定はない (帽子の初期値 capR u ≠ 0 は δ ≤ 1 に取ることで
    `capR_pos_of_lt` から落とした)。 -/
theorem e2_actual_solution_duu_eq_candidate :
    ∃ ε > 0, ∃ F : CFT.Wedge.WedgeFields, ∃ du dv duv : Fin 3 → ℝ → ℝ → ℝ,
      CFT.WedgeUniq.WedgeEqsOn ε ε F ∧ CFT.WedgeUniq.WedgeDataOn ε ε F
      ∧ CFT.WedgeUniq.C2On ε ε F.r ∧ CFT.WedgeUniq.C2On ε ε F.Om
      ∧ CFT.WedgeUniq.C2On ε ε F.W
      ∧ (∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
      ∧ (∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
      ∧ ∃ δ > 0, ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
          CFT.R1.cuA F u v = 0 ∧ CFT.Wedge.Duu F.r u v = CFT.R1.candRuu F u v := by
  obtain ⟨ε, hε, F, du, dv, duv, hEq, hData, hCr, hCOm, hCW, hpos, hG, -, -⟩ :=
    CFT.E2.wedge_local_existence_globalC2_package
  obtain ⟨hDu, hDuW, hDuOm⟩ :=
    CFT.E2.e2_corner_du_values hε hData hCr hCOm hCW
  obtain ⟨hDv, hDvW, hDvOm⟩ :=
    CFT.E2.e2_corner_dv_values hε hData hCr hCOm hCW
  have hDeriv0 := CFT.E2.e2_corner_hDeriv0 hε hEq hData hCr hCOm hCW
  obtain ⟨δ₀, hδ₀, hδ₀ε, U, Uu, Uv, Uuv, hC2, hU, -, -⟩ :=
    e2_identification_actual hε hG hEq hData hpos
      hDu hDuW hDuOm hDv hDvW hDvOm hDeriv0
  have htrans := cuA_transport_interior_on hG hε hEq hpos hδ₀ hδ₀ε hC2 hU
  have hcu := cuA_eq_zero_interior_on hG hData hpos hε hδ₀ hδ₀ε hC2 hU htrans
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
    norm_num
  have h1π : (1:ℝ) ≤ Real.pi / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)), one_mul]
    exact le_trans hsqrt.le (by linarith [Real.pi_gt_three])
  refine ⟨ε, hε, F, du, dv, duv, hEq, hData, hCr, hCOm, hCW, hpos, hG,
    min δ₀ 1, lt_min hδ₀ one_pos, ?_⟩
  intro u v hu hv
  have huδ : u ∈ Ioo (0:ℝ) δ₀ := ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
  have hvδ : v ∈ Ioo (0:ℝ) δ₀ := ⟨hv.1, lt_of_lt_of_le hv.2 (min_le_left _ _)⟩
  have hcap : CFT.Wedge.capR u ≠ 0 :=
    ne_of_gt (CFT.R1.capR_pos_of_lt (ε := 1) h1π
      ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩)
  have h0 := hcu u v huδ hvδ hcap
  exact ⟨h0, (CFT.R1.cuA_eq_zero_iff F u v).mp h0⟩

end CFT.E2

