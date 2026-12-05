import CFT.Spherical.R1ConstraintRegularity
import CFT.Junction.E2Uniqueness16c5
import CFT.Junction.E2Uniqueness16c2
import CFT.Junction.E2DiffREquation

/-
  命題帳 R1（拘束の伝播を実際の解に当てはめる）第2段 (2026-12-03 深掘り):
  橋 R1-5 —— 実際の解の解析的 C_u が輸送方程式をみたすことの導出。

  橋の中身 (命題帳 R1 行の残り・deep_log 2026-12-03 00:04 の細分):
  発展方程式の u 微分と微分した E2 系の同一視が要る。16c-5 (b)
  (`e2_actual_triple_system_interior`) がその同一視を内部の点で与えるが、
  輸送方程式そのものはそこからさらに次の三つを組み合わせる必要がある:
  (a) 3階の交換 Dv (Duu r) = Duv (Du r) —— 16c-5 (a) の同一視 Du F = U*
      (U* は微分した系の GlobalC2 解) から従う。GlobalC2 だけでは出ない
      (16c-2 の頭注の (i)〜(iii) がまさにこの段)。
  (b) 2階の交換 Dv (Du X) = Duv X —— GlobalC2 から (`e2_comm_of_globalC2`)。
  (c) 代数核：行 0 の方程式 `e2_diff_r_eq`（発展方程式の u 微分）の右辺が
      `wedgeRuuv`（r 方程式の右辺の u 微分＝鎖則展開）に等しいこと。
      sympy で厳密に照合済み（`/tmp/r1_bridge_check.py`、(1)〜(3b) 全 PASS）。
      さらに商則の形 (Ouv·Ω − Ou·Ov)/Ω² = Ouv/Ω − Ou·Ov/Ω² と、
      展開全体が −(rv/r)·C_u になることも同じスクリプトで照合。
      これは `wedge_cu_algebraic`（Lean で証明済み）の解析版の形である。

  この段で閉じる範囲: GlobalC2 + 大域の発展方程式 + 特性データ +
  r・Ω の非零のもとで、小さい長方形の内部の点での輸送方程式
  `Dv (cuA F) u v = -(Dv F.r u v / F.r u v) * cuA F u v`。
  第1段の組立て `duu_eq_candidate` と合わせれば、初期面で C_u = 0 なら
  内部の点で Duu r = candRuu F が従う (この段の系として別定理に置く)。

  正直な記録 — 残る局所化: この段の仮定は 16c-5 と同じ一般性
  (GlobalC2・大域の発展方程式) で置いてある。実際の解は
  `wedge_local_existence` が与えるが、それは長方形の上での方程式
  (`WedgeEqsOn`) と長方形の上での C² 級 (`C2On`) しか主張しない。
  実際の解への適用には、16c-5 の Volterra 同一視と `e2_diff_r_eq` の
  大域の発展方程式の仮定を長方形版に局所化する段が要る
  (どちらも方程式を点の近傍でしか使わないので、機械的な局所化で済む
  見込み。16c-3/16c-4 の局所化の流儀)。また初期面での C_u = 0
  (帽子データが拘束をみたすこと) の確認も別段に残る。
  したがって R1-5 は「16c-5 の一般性では閉じた」段階であり、
  実際の C2On 解への適用は次の段の仕事として記録する。
  フロートの桁は証明に使わず、Lean の定理が本体。
  代数の照合: sympy による厳密な有理恒等式チェック済み。
-/

open Real Set
open CFT.Wedge

namespace CFT.R1

/-- 3階の交換の値の同一視: 微分した系の解 U* の混合微分は、
    実際の三つ組の行 0 の混合微分 `e2DiffDuv F 0` に等しい。 -/
theorem r1_uuv_eq_diffDuv {F : CFT.Wedge.WedgeFields}
    {δ : ℝ} (hδ : 0 < δ)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU : ∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ →
      U i u v = Du (CFT.E2.e2Fields F i) u v)
    {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) δ) (hv : v ∈ Ioo (0:ℝ) δ) :
    Uuv 0 u v = CFT.E2.e2DiffDuv F 0 u v := by
  have heq2 : (fun t => Dv (fun u' v' => Du F.r u' v') t v)
      =ᶠ[nhds u] (fun t => Uv 0 t v) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have heq3 : (fun s => Du F.r t s) =ᶠ[nhds v] (fun s => U 0 t s) := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with s hs
      have hsI : s ∈ Icc (0:ℝ) δ := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have h := hU 0 t s htI hsI
      rw [CFT.E2.e2Fields_zero] at h
      exact h.symm
    have h4 : Dv (fun u' v' => Du F.r u' v') t v
        = deriv (fun s => Du F.r t s) v := rfl
    have h5 : Uv 0 t v = deriv (fun s => U 0 t s) v :=
      (((hC2 0).deriv_v t v).deriv).symm
    rw [h4, h5]
    exact Filter.EventuallyEq.deriv_eq heq3
  have hstep2 : Duv (fun u' v' => Du F.r u' v') u v
      = deriv (fun t => Uv 0 t v) u := by
    show deriv (fun t => Dv (fun u' v' => Du F.r u' v') t v) u
        = deriv (fun t => Uv 0 t v) u
    exact Filter.EventuallyEq.deriv_eq heq2
  have hunfold : CFT.E2.e2DiffDuv F 0 u v
      = Duv (fun u' v' => Du F.r u' v') u v := by
    simp only [CFT.E2.e2DiffDuv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  rw [hunfold, hstep2]
  exact (((hC2 0).deriv_uv_u u v).deriv).symm

set_option maxHeartbeats 1000000 in
/-- 橋 R1-5 (16c-5 の一般性で): 実際の解の解析的 C_u は、小さい長方形の
    内部の点で輸送方程式をみたす。 -/
theorem cuA_transport_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (CFT.E2.e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    ∃ δ > 0, ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      Dv (cuA F) u v = -(Dv F.r u v / F.r u v) * cuA F u v := by
  obtain ⟨δ, hδ, U, Uu, Uv, Uuv, hC2, hU, hCand, hCandV⟩ :=
    CFT.E2.e2_du_eq_of_globalC2 hF hEv hData hr hOm
  refine ⟨δ, hδ, ?_⟩
  intro u v hu hv
  -- (a) 3階の交換: Duu r の v 微分は e2DiffDuv F 0
  have hA : HasDerivAt (fun v' => Duu F.r u v')
      (CFT.E2.e2DiffDuv F 0 u v) v := by
    have heq1 : (fun v' => Duu F.r u v') =ᶠ[nhds v] (fun v' => Uu 0 u v') := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
      have hv'I : v' ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv'.1, le_of_lt hv'.2⟩
      have hstep : (fun t => Du F.r t v') =ᶠ[nhds u] (fun t => U 0 t v') := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
        have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have h := hU 0 t v' htI hv'I
        rw [CFT.E2.e2Fields_zero] at h
        exact h.symm
      have h2 : Duu F.r u v' = deriv (fun t => Du F.r t v') u := rfl
      have h3 : Uu 0 u v' = deriv (fun t => U 0 t v') u :=
        (((hC2 0).deriv_u u v').deriv).symm
      rw [h2, h3]
      exact Filter.EventuallyEq.deriv_eq hstep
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
  have hcomb : HasDerivAt (fun v' => cuA F u v')
      (CFT.E2.e2DiffDuv F 0 u v
        - ((Duv F.Om u v * F.Om u v - Du F.Om u v * Dv F.Om u v) / F.Om u v ^ 2
            * Du F.r u v + Du F.Om u v / F.Om u v * Duv F.r u v)
        + (2 * (Duv F.W u v * Du F.W u v + Du F.W u v * Duv F.W u v) * F.r u v
            - 2 * (Du F.W u v * Du F.W u v) * Dv F.r u v) / F.r u v ^ 2) v := by
    rw [hfun]
    exact (hA.sub hB).add hC
  -- 行 0 の方程式 (発展方程式の u 微分) に要る微分可能性
  have hComm_r : ∀ u', deriv (fun v' => Du F.r u' v') v = Duv F.r u' v := by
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
  have hDu_u : DifferentiableAt ℝ (fun u' => Du F.r u' v) u := by
    have heq : (fun u' => Du F.r u' v) =ᶠ[nhds u] (fun u' => U 0 u' v) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
      have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hvI : v ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
      have h := hU 0 t v htI hvI
      rw [CFT.E2.e2Fields_zero] at h
      exact h.symm
    exact ((hC2 0).deriv_u u v).differentiableAt.congr_of_eventuallyEq heq
  have hDv_u : DifferentiableAt ℝ (fun u' => Dv F.r u' v) u := by
    have h := CFT.E2.e2_dv_diff_of_globalC2 hF 0 u v
    rwa [CFT.E2.e2Fields_zero] at h
  -- 行 0: Duv (Du r) = 発展方程式の u 微分 (鎖則展開)
  have hrow0 := CFT.E2.e2_diff_r_eq hEv hComm_r hOm_u hW_u hr_u hDu_u hDv_u (hr u v)
  -- 発展方程式 (3本)
  have hEv_r : Duv F.r u v
      = rhsR (F.Om u v) (F.W u v) (Du F.r u v) (Dv F.r u v) (F.r u v) :=
    (hEv u v).1
  have hEv_Om : Duv F.Om u v
      = rhsOm (F.Om u v) (Du F.Om u v) (Dv F.Om u v) (Duv F.r u v) (F.r u v)
        (F.W u v) :=
    (hEv u v).2.1
  have hEv_W : Duv F.W u v = rhsW (F.Om u v) (F.W u v) (F.r u v) :=
    (hEv u v).2.2
  -- 微分値の展開と代数核への帰着
  have hunfold : CFT.E2.e2DiffDuv F 0 u v
      = Duv (fun u' v' => Du F.r u' v') u v := by
    simp only [CFT.E2.e2DiffDuv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  show deriv (fun v' => cuA F u v') v = -(Dv F.r u v / F.r u v) * cuA F u v
  rw [hcomb.deriv, hunfold, hrow0, hEv_Om, hEv_W, hEv_r]
  simp only [cuA, CFT.Wedge.rhsR, CFT.Wedge.rhsOm, CFT.Wedge.rhsW]
  have hr' : F.r u v ≠ 0 := hr u v
  have hOm' : F.Om u v ≠ 0 := hOm u v
  field_simp
  ring

end CFT.R1
