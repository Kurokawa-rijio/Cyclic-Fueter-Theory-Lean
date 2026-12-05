import CFT.Spherical.R1ConstraintTransport
import CFT.Spherical.R1HatConstraint

/-
  命題帳 R1（拘束の伝播を実際の解に当てはめる）第4段 (2026-12-03 深掘り):
  橋 R1-5 の残り (3) —— 内部版の組立て。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  第2段の輸送方程式 (16c-5 の一般性、内部の点) と第3段の帽子での初期値
  C_u(u, 0) = 0 (内部の u) を組み合わせ、固定した内部の u について
  v ↦ C_u(u, v) · r(u, v) が [0, v] 上で定数であることを平均値定理で出し、
  内部の点で Duu r = candRuu F を得る。

  証明の要点:
  * 輸送方程式は内部の点でしか得られていないので、区間 [0, v] への
    平均値定理は「[0, v] 上で連続、(0, v) 上で微分可能で微分 0」という
    区間版で使う (補題 `const_of_deriv_eq_zero_Icc`、Lagrange の平均値定理
    `exists_deriv_eq_slope` から)。第1段の `duu_eq_candidate` の全域版は
    使えない (v ↦ cuA F u v は v = 0 で両側微分可能とは限らない)。
  * v = 0 での連続性は 16c-5 (a) の同一視による: 内部の u について
    v' ↦ Duu F.r u v' は Icc 0 δ₂ の上で v' ↦ Uu 0 u v' に一致し
    (補題 `duu_eq_Uu_of_mem_Icc`)、後者は GlobalC2 から連続。
    すなわち Duu r の v 連続性は v = 0 を含めて Icc 0 δ₂ 上で出るが、
    微分可能性は内部の点でのみ使う——端点の両側微分は要らない。
  * φ(v') = cuA F u v' * F.r u v' の微分は、輸送方程式から
    Dv(cuA)·r + cuA·Dv r = -(rv/r)·cuA·r + cuA·rv = 0
    (sympy で厳密に照合済み、/tmp/r1_interior_check.py、全 PASS)。
    明示形 C(v) = C(0)·r(0)/r(v) が輸送方程式をみたすことも同スクリプトで照合。
  * φ(0) = 0 は第3段 `cuA_hat_eq_zero` (帽子データが C_u = 0)。

  正直な記録 — 残る局所化:
  この段も第2段と同じ一般性 (GlobalC2 + 大域の発展方程式) で置いてある。
  実際の解 (wedge_local_existence の C2On 解) への適用には、
  16c-5 の Volterra 同一視と `e2_diff_r_eq` の大域の発展方程式の仮定を
  `WedgeEqsOn` に局所化する段がなお要る (R1-5 の残り (1))。
  したがって R1-5 は「16c-5 の一般性では、内部版の組立てまで含めて閉じた」
  段階であり、実際の C2On 解への適用は次の段の仕事として記録する。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open CFT.Wedge

namespace CFT.R1

/-- 区間版の定数性: [a, b] 上で連続、(a, b) 上で微分可能で微分 0 なら、
    区間上の値は a での値に等しい (Lagrange の平均値定理から)。 -/
theorem const_of_deriv_eq_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) (x : ℝ) (hx : x ∈ Icc a b) :
    f x = f a := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
  · have hfc' : ContinuousOn f (Icc a x) := hfc.mono (Icc_subset_Icc_right hx.2)
    have hfd' : DifferentiableOn ℝ f (Ioo a x) := by
      intro y hy
      exact ((hfd y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f h hfc' hfd'
    have hdc : deriv f c = 0 := (hfd c ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩).deriv
    rw [hdc] at hceq
    have hne : x - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
    have h0 : f x - f a = 0 := by
      rcases (div_eq_zero_iff.mp hceq.symm) with h1 | h1
      · exact h1
      · exact absurd h1 hne
    exact sub_eq_zero.mp h0

/-- 内部の u について、Duu r の v 切片は Icc 0 δ の上で微分した系の解の
    u 微分 Uu 0 に一致する (端点 v' = 0 を含む)。 -/
theorem duu_eq_Uu_of_mem_Icc {F : CFT.Wedge.WedgeFields}
    {δ : ℝ} (hδ : 0 < δ)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = Du (CFT.E2.e2Fields F i) u v)
    {u v' : ℝ} (hu : u ∈ Ioo (0:ℝ) δ) (hv' : v' ∈ Icc (0:ℝ) δ) :
    Duu F.r u v' = Uu 0 u v' := by
  have hstep : (fun t => Du F.r t v') =ᶠ[nhds u] (fun t => U 0 t v') := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have h := hU 0 t v' htI hv'
    rw [CFT.E2.e2Fields_zero] at h
    exact h.symm
  have h2 : Duu F.r u v' = deriv (fun t => Du F.r t v') u := rfl
  have h3 : Uu 0 u v' = deriv (fun t => U 0 t v') u :=
    (((hC2 0).deriv_u u v').deriv).symm
  rw [h2, h3]
  exact Filter.EventuallyEq.deriv_eq hstep

/-- C_u の v 切片は内部の点で微分可能で、その微分値は第2段のものに等しい
    (第2段の `cuA_transport_interior` の証明の (a)〜(c) の組立てを再掲)。 -/
theorem cuA_hasDerivAt_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = Du (CFT.E2.e2Fields F i) u v)
    {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) δ) (hv : v ∈ Ioo (0:ℝ) δ) :
    HasDerivAt (fun v' => cuA F u v')
      (CFT.E2.e2DiffDuv F 0 u v
        - ((Duv F.Om u v * F.Om u v - Du F.Om u v * Dv F.Om u v) / F.Om u v ^ 2
            * Du F.r u v + Du F.Om u v / F.Om u v * Duv F.r u v)
        + (2 * (Duv F.W u v * Du F.W u v + Du F.W u v * Duv F.W u v) * F.r u v
            - 2 * (Du F.W u v * Du F.W u v) * Dv F.r u v) / F.r u v ^ 2) v := by
  -- (a) 3階の交換: Duu r の v 微分は e2DiffDuv F 0
  have hA : HasDerivAt (fun v' => Duu F.r u v')
      (CFT.E2.e2DiffDuv F 0 u v) v := by
    have heq1 : (fun v' => Duu F.r u v') =ᶠ[nhds v] (fun v' => Uu 0 u v') := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
      exact duu_eq_Uu_of_mem_Icc hδ hC2 hU hu
        ⟨le_of_lt hv'.1, le_of_lt hv'.2⟩
    have hUv : HasDerivAt (fun v' => Uu 0 u v') (Uuv 0 u v) v :=
      (hC2 0).deriv_uv_v u v
    have hA' : HasDerivAt (fun v' => Duu F.r u v') (Uuv 0 u v) v :=
      hUv.congr_of_eventuallyEq heq1
    rwa [r1_uuv_eq_diffDuv hδ hC2 hU hu hv] at hA'
  -- (b) 2階の交換: Dv (Du X) = Duv X
  have hDuOm_v : HasDerivAt (fun v' => Du F.Om u v') (Duv F.Om u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 2 u v
    rwa [CFT.E2.e2Fields_two] at h
  have hDuR_v : HasDerivAt (fun v' => Du F.r u v') (Duv F.r u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 0 u v
    rwa [CFT.E2.e2Fields_zero] at h
  have hDuW_v : HasDerivAt (fun v' => Du F.W u v') (Duv F.W u v) v := by
    have h := CFT.E2.e2_comm_of_globalC2 hF 1 u v
    rwa [CFT.E2.e2Fields_one] at h
  have hOm_v : HasDerivAt (fun v' => F.Om u v') (Dv F.Om u v) v := by
    have h := (hF 2).deriv_v u v
    rw [CFT.E2.e2Fields_two] at h
    have hdv : dv 2 u v = Dv F.Om u v := by
      have h2 := CFT.E2.e2_dv_eq hF 2 u v
      rw [CFT.E2.e2Fields_two] at h2
      exact h2.symm
    rwa [hdv] at h
  have hR_v : HasDerivAt (fun v' => F.r u v') (Dv F.r u v) v := by
    have h := (hF 0).deriv_v u v
    rw [CFT.E2.e2Fields_zero] at h
    have hdv : dv 0 u v = Dv F.r u v := by
      have h2 := CFT.E2.e2_dv_eq hF 0 u v
      rw [CFT.E2.e2Fields_zero] at h2
      exact h2.symm
    rwa [hdv] at h
  -- (c) 三つの項の合成 (微分値は明示する; W 項は .pow ではなく .mul で作り
  --     `↑2 * x ^ (2-1)` の形を避ける)
  have hB : HasDerivAt (fun v' => (Du F.Om u v' / F.Om u v') * Du F.r u v') _ v :=
    (hDuOm_v.div hOm_v (hOm u v)).mul hDuR_v
  have hW2 : HasDerivAt (fun v' => Du F.W u v' * Du F.W u v')
      (Duv F.W u v * Du F.W u v + Du F.W u v * Duv F.W u v) v :=
    hDuW_v.mul hDuW_v
  have hC : HasDerivAt (fun v' => 2 * (Du F.W u v' * Du F.W u v') / F.r u v') _ v :=
    (hW2.const_mul 2).div hR_v (hr u v)
  have hfun : (fun v' => cuA F u v')
      = fun v' => Duu F.r u v' - (Du F.Om u v' / F.Om u v') * Du F.r u v'
          + 2 * (Du F.W u v' * Du F.W u v') / F.r u v' := by
    funext v'
    simp only [cuA, pow_two]
  rw [hfun]
  exact (hA.sub hB).add hC

/-- 橋 R1-5 (16c-5 の一般性で、内部版の組立て): 輸送方程式と帽子での初期値
    0 から、内部の点で C_u = 0 が従う。 -/
theorem cuA_eq_zero_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε : ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0)
    (hε : 0 < ε) (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) :
    ∃ δ > 0, ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      capR u ≠ 0 → cuA F u v = 0 := by
  obtain ⟨δ₁, hδ₁, htrans⟩ := cuA_transport_interior hF hEv hData hr hOm
  obtain ⟨δ₂, hδ₂, U, Uu, Uv, Uuv, hC2, hU, -, -⟩ :=
    CFT.E2.e2_du_eq_of_globalC2 hF hEv hData hr hOm
  refine ⟨min δ₁ (min δ₂ ε), lt_min hδ₁ (lt_min hδ₂ hε), ?_⟩
  intro u v hu hv hcap
  have hle1 : min δ₁ (min δ₂ ε) ≤ δ₁ := min_le_left _ _
  have hle2 : min δ₁ (min δ₂ ε) ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hleε : min δ₁ (min δ₂ ε) ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
  have hu1 : u ∈ Ioo (0:ℝ) δ₁ := ⟨hu.1, lt_of_lt_of_le hu.2 hle1⟩
  have hv1 : v ∈ Ioo (0:ℝ) δ₁ := ⟨hv.1, lt_of_lt_of_le hv.2 hle1⟩
  have hu2 : u ∈ Ioo (0:ℝ) δ₂ := ⟨hu.1, lt_of_lt_of_le hu.2 hle2⟩
  have hv2 : v ∈ Ioo (0:ℝ) δ₂ := ⟨hv.1, lt_of_lt_of_le hv.2 hle2⟩
  have huε : u ∈ Ioo (0:ℝ) ε := ⟨hu.1, lt_of_lt_of_le hu.2 hleε⟩
  -- v 切片の連続性 (一度だけ示す)
  have hDuOm : Continuous (fun v' => Du F.Om u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := CFT.E2.e2_comm_of_globalC2 hF 2 u v'
      rw [CFT.E2.e2Fields_two] at h
      exact h.continuousAt
  have hDuR : Continuous (fun v' => Du F.r u v') :=
    continuous_iff_continuousAt.mpr fun v' => by
      have h := CFT.E2.e2_comm_of_globalC2 hF 0 u v'
      rw [CFT.E2.e2Fields_zero] at h
      exact h.continuousAt
  have hDuW : Continuous (fun v' => Du F.W u v') :=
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
  have hcu_cont : ContinuousOn (fun v' => cuA F u v') (Icc (0:ℝ) v) := by
    have hDuu : ContinuousOn (fun v' => Duu F.r u v') (Icc (0:ℝ) v) := by
      have hUu : Continuous (fun v' => Uu 0 u v') :=
        continuous_iff_continuousAt.mpr fun v' =>
          ((hC2 0).deriv_uv_v u v').continuousAt
      apply hUu.continuousOn.congr
      intro v' hv'
      exact duu_eq_Uu_of_mem_Icc hδ₂ hC2 hU hu2
        ⟨hv'.1, le_trans hv'.2 hv2.2.le⟩
    have hfun : (fun v' => cuA F u v')
        = fun v' => Duu F.r u v' - (Du F.Om u v' / F.Om u v') * Du F.r u v'
            + 2 * (Du F.W u v') ^ 2 / F.r u v' := by
      funext v'
      simp only [cuA]
    rw [hfun]
    exact ((hDuu.sub
      ((hDuOm.continuousOn.div hOmv.continuousOn (fun v' _ => hOm u v')).mul
        hDuR.continuousOn)).add
      ((continuous_const.continuousOn.mul (hDuW.continuousOn.pow 2)).div
        hRv.continuousOn (fun v' _ => hr u v')))
  have hφ_cont : ContinuousOn (fun v' => cuA F u v' * F.r u v') (Icc (0:ℝ) v) :=
    hcu_cont.mul hRv.continuousOn
  -- (ii) φ は Ioo 0 v 上で微分可能で微分 0
  have hφ_deriv : ∀ v' ∈ Ioo (0:ℝ) v,
      HasDerivAt (fun v'' => cuA F u v'' * F.r u v'') 0 v' := by
    intro v' hv'
    have hv'1 : v' ∈ Ioo (0:ℝ) δ₁ := ⟨hv'.1, lt_trans hv'.2 hv1.2⟩
    have hv'2 : v' ∈ Ioo (0:ℝ) δ₂ := ⟨hv'.1, lt_trans hv'.2 hv2.2⟩
    have hcu := cuA_hasDerivAt_interior hF hr hOm hδ₂ hC2 hU hu2 hv'2
    have hR : HasDerivAt (fun v'' => F.r u v'') (Dv F.r u v') v' := by
      have h := (hF 0).deriv_v u v'
      rw [CFT.E2.e2Fields_zero] at h
      have hdv : dv 0 u v' = Dv F.r u v' := by
        have h2 := CFT.E2.e2_dv_eq hF 0 u v'
        rw [CFT.E2.e2Fields_zero] at h2
        exact h2.symm
      rwa [hdv] at h
    have hA_eq : deriv (fun v'' => cuA F u v'') v'
        = -(Dv F.r u v' / F.r u v') * cuA F u v' := htrans u v' hu1 hv'1
    have hr' : F.r u v' ≠ 0 := hr u v'
    have hval : deriv (fun v'' => cuA F u v'') v' * F.r u v'
        + cuA F u v' * Dv F.r u v' = 0 := by
      rw [hA_eq]
      field_simp
      ring
    have hmul := hcu.mul hR
    rw [← hcu.deriv] at hmul
    rwa [hval] at hmul
  -- (iii) 平均値定理で φ v = φ 0、φ 0 = 0
  have hconst : cuA F u v * F.r u v = 0 := by
    have h := const_of_deriv_eq_zero_Icc hv.1 hφ_cont hφ_deriv v
      ⟨le_of_lt hv.1, le_rfl⟩
    rw [cuA_hat_eq_zero hdata huε hcap, zero_mul] at h
    exact h
  exact (mul_eq_zero.mp hconst).resolve_right (hr u v)

/-- 組立て (16c-5 の一般性で、内部版): 内部の点で Duu r = candRuu F。 -/
theorem duu_eq_candidate_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ} {ε : ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0)
    (hε : 0 < ε) (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) :
    ∃ δ > 0, ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      capR u ≠ 0 → Duu F.r u v = candRuu F u v := by
  obtain ⟨δ, hδ, hcu⟩ := cuA_eq_zero_interior hF hEv hData hr hOm hε hdata
  exact ⟨δ, hδ, fun u v hu hv hcap =>
    (cuA_eq_zero_iff F u v).mp (hcu u v hu hv hcap)⟩

end CFT.R1
