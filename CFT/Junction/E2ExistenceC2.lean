import CFT.Spherical.WedgeExistence
import CFT.Junction.E2Uniqueness16c
import CFT.Junction.E2DiffVolterraB1

/-
  R1-5 の局所化・第11段 (2026-12-03 深掘り、最終理論ツリー葉 R1-L16b):
  強化版の存在定理 — 実際の解の GlobalC2 の証人の露出。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)) で、角 (0, 0) の近くの
  正方形 [0, ε]×[0, ε] の上に存在する実際の解 F
  (`CFT.WedgeExist.wedge_local_existence`) について、その存在証明の内部で
  作られる大域 Goursat 解の証人 (Uu/Uv/Uuv) を、定理の結論に露出させる。

  監査のまとめ (葉 R1-L16a、詳細は作業報告):
  - `GlobalC2 d du dv duv` (`CFT.Goursat.GlobalC2`、GoursatExistence.lean) は
    平面全体の述語: d・du・dv・duv の連続性 (平面全体) と、すべての点での
    HasDerivAt (deriv_u: du は d の u 微分、deriv_v: dv は d の v 微分、
    deriv_uv_u / deriv_uv_v: duv はその混合微分)。∂_u²・∂_v² は含まない
    混合 C² 級。
  - `wedge_local_existence` の証明では、切り落とした系の大域 Goursat 解
    ⟨U, Uu, Uv, Uuv, hC, hd1, hd2, heq⟩ (`goursat_exists` を a = b = 1 で適用)
    が得られ、hC : ∀ i, GlobalC2 (U i) (Uu i) (Uv i) (Uuv i) が平面全体で
    成り立っている。場は F = ⟨U 0, U 1, U 2⟩。証人が失われるのは証明の
    内部ではなく、定理の文の最終段で結論を `C2On` (正方形の上だけ) に
    弱める所だけである。したがって強化は、同じ構成を証人つきで再実行
    すれば得られる (このモジュール)。
  - 添字の置換に注意: Goursat 系の添字は 0 = r、1 = Ω、2 = W
    (eVec = ![eR, eOm, eW]) だが、`e2Fields F = ![F.r, F.W, F.Om]` は
    0 = r、1 = W、2 = Ω。よって e2Fields 側の証人は
    du = ![Uu 0, Uu 2, Uu 1] などと置換する。
  - 組立て `e2_volterra_assemble_on` が大域の形で取る hComm・hDv は、
    GlobalC2 だけから `e2_comm_of_globalC2` / `e2_dv_diff_of_globalC2`
    (E2Uniqueness16c、非零条件なし) で落ちる。よってこのモジュールの
    強化版があれば、実際の解については hComm・hDv も discharge 済みに
    なる (下のパッケージ版)。
  - 第6段の積分拡張 `c1Ext` (E2GoursatRect) は微分した系の光線データ
    (F から作る首データは区間の上でしか C¹ でない) のためのもので、
    元の存在側の帽子・首データ (capR・capOm・capW・neckOm) は平面全体で
    C¹ なので、元の存在の証人に拡張は要らない。

  証明は `wedge_local_existence` の証明をそのまま再実行し、最後の
  refine に証人の存在と GlobalC2 の族を追加したもの。既存の定理の文は
  変更しない (追加のみ)。
-/

open Real Set Filter Topology CFT.Wedge CFT.CharUniqueness CFT.Goursat CFT.WedgeUniq
  CFT.WedgeExist

namespace CFT.E2

/-- 強化版のくさびの局所存在: `wedge_local_existence` と同じ解 F が、
    GlobalC2 の証人 (du/dv/duv、`e2Fields` の添字順) つきで得られる。
    証人は存在証明の大域 Goursat 解の微分そのもので、平面全体で
    GlobalC2 をみたす。 -/
theorem wedge_local_existence_globalC2 :
    ∃ ε > 0, ∃ F : CFT.Wedge.WedgeFields, ∃ du dv duv : Fin 3 → ℝ → ℝ → ℝ,
      WedgeEqsOn ε ε F ∧ WedgeDataOn ε ε F
      ∧ C2On ε ε F.r ∧ C2On ε ε F.Om ∧ C2On ε ε F.W
      ∧ (∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
      ∧ (∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 + |deriv capR 0| + |deriv capOm 0| + |deriv neckOm 0| :=
    ⟨_, rfl⟩
  have hB1 := abs_nonneg (deriv capR 0)
  have hB2 := abs_nonneg (deriv capOm 0)
  have hB3 := abs_nonneg (deriv neckOm 0)
  have hm : (0:ℝ) < 1 / 2 := by norm_num
  have hmB : (1:ℝ) / 2 ≤ B := by rw [hBdef]; linarith
  obtain ⟨L, hL, hF⟩ := Fw_lip hm hmB
  obtain ⟨U, Uu, Uv, Uuv, hC, hd1, hd2, heq⟩ := goursat_exists (a := 1) (b := 1)
    zero_le_one zero_le_one hL (Fw B (1 / 2)) hF phiW psiW (fun i => deriv (phiW i))
    (fun i => deriv (psiW i))
    (fun i x => ((phiW_cd i).differentiable le_rfl x).hasDerivAt)
    (fun i x => ((psiW_cd i).differentiable le_rfl x).hasDerivAt)
    (fun i => (phiW_cd i).continuous_deriv le_rfl)
    (fun i => (psiW_cd i).continuous_deriv le_rfl)
    phiW_psiW_corner
  -- 偏微分は Goursat 解の微分
  have eDu : ∀ i, Du (U i) = Uu i := fun i => funext fun u => funext fun v =>
    ((hC i).deriv_u u v).deriv
  have eDv : ∀ i, Dv (U i) = Uv i := fun i => funext fun u => funext fun v =>
    ((hC i).deriv_v u v).deriv
  have eDuv : ∀ i, Duv (U i) = Uuv i := fun i => funext fun u => funext fun v => by
    show deriv (fun t => deriv (fun s => U i t s) v) u = Uuv i u v
    have h : (fun t => deriv (fun s => U i t s) v) = fun t => Uv i t v :=
      funext fun t => ((hC i).deriv_v t v).deriv
    rw [h]
    exact ((hC i).deriv_uv_u u v).deriv
  -- 角での値はデータで決まる
  have cu : ∀ i u, Uu i u 0 = deriv (phiW i) u := fun i u => by
    rw [← eDu]
    show deriv (fun t => U i t 0) u = _
    rw [show (fun t => U i t 0) = phiW i from funext (hd1 i)]
  have cv : ∀ i v, Uv i 0 v = deriv (psiW i) v := fun i v => by
    rw [← eDv]
    show deriv (fun s => U i 0 s) v = _
    rw [show (fun s => U i 0 s) = psiW i from funext (hd2 i)]
  have k0 : U 0 0 0 = 1 := (hd1 0 0).trans corner_values.1
  have k1 : U 1 0 0 = 1 := (hd1 1 0).trans corner_values.2.1
  have k2 : U 2 0 0 = 0 := (hd1 2 0).trans corner_values.2.2.1
  have k3 : Uu 0 0 0 = deriv capR 0 := cu 0 0
  have k4 : Uv 0 0 0 = 0 := by rw [cv 0 0]; exact deriv_const 0 (1:ℝ)
  have k5 : Uu 1 0 0 = deriv capOm 0 := cu 1 0
  have k6 : Uv 1 0 0 = deriv neckOm 0 := cv 1 0
  -- 角の近くでは切り落としが効かない
  let S : ℝ × ℝ → ℝ := fun q =>
    |U 0 q.1 q.2 - 1| + |U 1 q.1 q.2 - 1| + |U 2 q.1 q.2| + |Uu 0 q.1 q.2 - deriv capR 0|
      + |Uv 0 q.1 q.2| + |Uu 1 q.1 q.2 - deriv capOm 0| + |Uv 1 q.1 q.2 - deriv neckOm 0|
  have hS : Continuous S :=
    (((((((hC 0).cont.sub continuous_const).abs.add ((hC 1).cont.sub continuous_const).abs).add
      (hC 2).cont.abs).add ((hC 0).cont_u.sub continuous_const).abs).add (hC 0).cont_v.abs).add
      ((hC 1).cont_u.sub continuous_const).abs).add ((hC 1).cont_v.sub continuous_const).abs
  have hS0 : S (0, 0) = 0 := by
    show |U 0 0 0 - 1| + |U 1 0 0 - 1| + |U 2 0 0| + |Uu 0 0 0 - deriv capR 0|
      + |Uv 0 0 0| + |Uu 1 0 0 - deriv capOm 0| + |Uv 1 0 0 - deriv neckOm 0| = 0
    rw [k0, k1, k2, k3, k4, k5, k6]
    simp
  obtain ⟨δ, hδ, hδS⟩ := Metric.continuous_iff.mp hS (0, 0) (1 / 2) (by norm_num)
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, ⟨U 0, U 1, U 2⟩,
    ![Uu 0, Uu 2, Uu 1], ![Uv 0, Uv 2, Uv 1], ![Uuv 0, Uuv 2, Uuv 1], ?_⟩
  have hsmall : ∀ u ∈ Icc (0:ℝ) (min (δ / 2) 1), ∀ v ∈ Icc (0:ℝ) (min (δ / 2) 1), S (u, v) < 1 / 2 := by
    intro u hu v hv
    have hu2 : u ≤ δ / 2 := hu.2.trans (min_le_left _ _)
    have hv2 : v ≤ δ / 2 := hv.2.trans (min_le_left _ _)
    have hd : dist (u, v) ((0:ℝ), (0:ℝ)) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hu.1, abs_of_nonneg hv.1]
      exact max_lt (by linarith) (by linarith)
    have := hδS (u, v) hd
    rw [hS0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hsub : ∀ x ∈ Icc (0:ℝ) (min (δ / 2) 1), x ∈ Icc (0:ℝ) 1 := fun x hx =>
    ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  -- 各点での評価
  have hpt : ∀ u ∈ Icc (0:ℝ) (min (δ / 2) 1), ∀ v ∈ Icc (0:ℝ) (min (δ / 2) 1),
      trunc B (1 / 2) (toPt (fun j => U j u v) (fun j => Uu j u v) (fun j => Uv j u v))
        = toPt (fun j => U j u v) (fun j => Uu j u v) (fun j => Uv j u v)
      ∧ 1 / 2 < U 0 u v ∧ 1 / 2 < U 1 u v := by
    intro u hu v hv
    have hs := hsmall u hu v hv
    have a1 := abs_nonneg (U 0 u v - 1)
    have a2 := abs_nonneg (U 1 u v - 1)
    have a3 := abs_nonneg (U 2 u v)
    have a4 := abs_nonneg (Uu 0 u v - deriv capR 0)
    have a5 := abs_nonneg (Uv 0 u v)
    have a6 := abs_nonneg (Uu 1 u v - deriv capOm 0)
    have a7 := abs_nonneg (Uv 1 u v - deriv neckOm 0)
    have s : |U 0 u v - 1| + |U 1 u v - 1| + |U 2 u v| + |Uu 0 u v - deriv capR 0|
        + |Uv 0 u v| + |Uu 1 u v - deriv capOm 0| + |Uv 1 u v - deriv neckOm 0| < 1 / 2 := hs
    have b1 : |U 0 u v - 1| < 1 / 2 := by linarith
    have b2 : |U 1 u v - 1| < 1 / 2 := by linarith
    have b3 : |U 2 u v| < 1 / 2 := by linarith
    have b4 : |Uu 0 u v - deriv capR 0| < 1 / 2 := by linarith
    have b5 : |Uv 0 u v| < 1 / 2 := by linarith
    have b6 : |Uu 1 u v - deriv capOm 0| < 1 / 2 := by linarith
    have b7 : |Uv 1 u v - deriv neckOm 0| < 1 / 2 := by linarith
    rw [abs_lt] at b1 b2
    have t4 : |Uu 0 u v| ≤ B := by
      have := abs_sub_abs_le_abs_sub (Uu 0 u v) (deriv capR 0)
      rw [hBdef]; linarith
    have t6 : |Uu 1 u v| ≤ B := by
      have := abs_sub_abs_le_abs_sub (Uu 1 u v) (deriv capOm 0)
      rw [hBdef]; linarith
    have t7 : |Uv 1 u v| ≤ B := by
      have := abs_sub_abs_le_abs_sub (Uv 1 u v) (deriv neckOm 0)
      rw [hBdef]; linarith
    have hB2' : 2 ≤ B := by rw [hBdef]; linarith
    refine ⟨trunc_of (p := toPt (fun j => U j u v) (fun j => Uu j u v) (fun j => Uv j u v))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, by linarith [b1.1], by linarith [b2.1]⟩
    · show 1 / 2 ≤ U 1 u v
      linarith [b2.1]
    · show U 1 u v ≤ B
      linarith [b2.2]
    · show |U 2 u v| ≤ B
      linarith
    · exact t4
    · show |Uv 0 u v| ≤ B
      linarith
    · show 1 / 2 ≤ U 0 u v
      linarith [b1.1]
    · show U 0 u v ≤ B
      linarith [b1.2]
    · exact t6
    · exact t7
  refine ⟨fun u hu v hv => ?_, ⟨fun u _ => ?_, fun v _ => ?_⟩, ?_, ?_, ?_,
    fun u hu v hv => ?_, ?_⟩
  · -- 発展方程式
    obtain ⟨hp, _, _⟩ := hpt u hu v hv
    have q0 : Uuv 0 u v = rhsR (U 1 u v) (U 2 u v) (Uu 0 u v) (Uv 0 u v) (U 0 u v) := by
      rw [heq 0 u (hsub u hu) v (hsub v hv)]
      show eR (trunc B (1 / 2) (toPt (fun j => U j u v) (fun j => Uu j u v) (fun j => Uv j u v)))
        = _
      exact (congrArg eR hp).trans rfl
    have q1 : Uuv 1 u v = rhsOm (U 1 u v) (Uu 1 u v) (Uv 1 u v)
        (rhsR (U 1 u v) (U 2 u v) (Uu 0 u v) (Uv 0 u v) (U 0 u v)) (U 0 u v) (U 2 u v) := by
      rw [heq 1 u (hsub u hu) v (hsub v hv)]
      show eOm (trunc B (1 / 2) (toPt (fun j => U j u v) (fun j => Uu j u v) (fun j => Uv j u v)))
        = _
      exact (congrArg eOm hp).trans rfl
    have q2 : Uuv 2 u v = rhsW (U 1 u v) (U 2 u v) (U 0 u v) := by
      rw [heq 2 u (hsub u hu) v (hsub v hv)]
      show eW (trunc B (1 / 2) (toPt (fun j => U j u v) (fun j => Uu j u v) (fun j => Uv j u v)))
        = _
      exact (congrArg eW hp).trans rfl
    show Duv (U 0) u v = rhsR (U 1 u v) (U 2 u v) (Du (U 0) u v) (Dv (U 0) u v) (U 0 u v)
      ∧ Duv (U 1) u v
          = rhsOm (U 1 u v) (Du (U 1) u v) (Dv (U 1) u v) (Duv (U 0) u v) (U 0 u v) (U 2 u v)
      ∧ Duv (U 2) u v = rhsW (U 1 u v) (U 2 u v) (U 0 u v)
    rw [eDuv, eDuv, eDuv, eDu, eDu, eDv, eDv]
    exact ⟨q0, by rw [q1, q0], q2⟩
  · exact ⟨hd1 0 u, hd1 1 u, hd1 2 u⟩
  · exact ⟨hd2 0 v, hd2 1 v, hd2 2 v⟩
  · show C2Data _ _ (U 0) (Du (U 0)) (Dv (U 0)) (Duv (U 0))
    rw [eDu, eDv, eDuv]
    exact (hC 0).toC2Data _ _
  · show C2Data _ _ (U 1) (Du (U 1)) (Dv (U 1)) (Duv (U 1))
    rw [eDu, eDv, eDuv]
    exact (hC 1).toC2Data _ _
  · show C2Data _ _ (U 2) (Du (U 2)) (Dv (U 2)) (Duv (U 2))
    rw [eDu, eDv, eDuv]
    exact (hC 2).toC2Data _ _
  · obtain ⟨_, h1, h2⟩ := hpt u hu v hv
    exact ⟨by linarith, by linarith⟩
  · -- GlobalC2 の証人 (e2Fields の添字順への置換)
    intro i
    fin_cases i
    · simpa [e2Fields_zero] using hC 0
    · simpa [e2Fields_one] using hC 2
    · simpa [e2Fields_two] using hC 1

/-- 強化版のパッケージ: 実際の解と GlobalC2 の証人に加えて、組立て
    `e2_volterra_assemble_on` が大域の形で取る hComm・hDv を実際の解で
    落とした形まで含む。hComm・hDv は GlobalC2 だけから
    `e2_comm_of_globalC2` / `e2_dv_diff_of_globalC2` で従う。 -/
theorem wedge_local_existence_globalC2_package :
    ∃ ε > 0, ∃ F : CFT.Wedge.WedgeFields, ∃ du dv duv : Fin 3 → ℝ → ℝ → ℝ,
      WedgeEqsOn ε ε F ∧ WedgeDataOn ε ε F
      ∧ C2On ε ε F.r ∧ C2On ε ε F.Om ∧ C2On ε ε F.W
      ∧ (∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
      ∧ (∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
      ∧ (∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
          (CFT.Wedge.Duv (e2Fields F i) u v) v)
      ∧ (∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u) := by
  obtain ⟨ε, hε, F, du, dv, duv, hEq, hData, hCr, hCOm, hCW, hpos, hG⟩ :=
    wedge_local_existence_globalC2
  exact ⟨ε, hε, F, du, dv, duv, hEq, hData, hCr, hCOm, hCW, hpos, hG,
    e2_comm_of_globalC2 hG, e2_dv_diff_of_globalC2 hG⟩

end CFT.E2
