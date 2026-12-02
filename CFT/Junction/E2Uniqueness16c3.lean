import CFT.Junction.E2DiffVolterraB4Lip
import CFT.Junction.E2DiffSystemUniqueness
import CFT.Junction.E2DiffIntCand
import CFT.Junction.E2DiffVolterraB1
import CFT.Junction.E2DiffSystemCoeffCont

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (c) (E2-2c-16c) の第3段 (2026-11-24 夜間):
  hB (`E2VolterraB4Bounds`) の discharge——連続性と長方形のコンパクト性
  による場・微分・候補・U 族の bound。

  16c の細分 (更新):
  - 16c-1 [済]: F 側の正則性仮定の discharge (GlobalC2 から)。
  - 16c-2 [済]: U 側。実際の三つ組が微分した系を満たすことと光線データ。
      ただし行の同一視に要る三つの微分可能性 (Duu r・Duu Om・∂_uDuv r)
      は明示的な仮定として残した (16c-5 で a posteriori に落とす段に回す)。
  - 16c-3 [この段]: hB の discharge。背景場の正則性
      (E2BackgroundReg・E2BackgroundC1) と微分した系の解の GlobalC2 性
      から、長方形の上で場・微分・候補・U 族がすべて一つの M で抑えられ、
      r・Ω・候補の動径・Ω 成分が一つの m > 0 で下から抑えられる
      (`e2_volterra_bounds_of_reg`)。上界は `e2_continuousOn_bounded_rect`
      (連続性＋長方形のコンパクト性)、下界は `e2_pos_min_on_rect`
      (連続で消えない関数はコンパクトな長方形の上で正の最小値を取る)。
  - 16c-4 [次回以降]: 候補の非零 hR・hOm——角での値 1 からの連続性に
      よる小さい長方形への局所化。
  - 16c-5 [次回以降]: 組立て——同じ特性データをもつ二つのウェッジ解は
      長方形の上で一致する (元の系の一意性。16c-2 の条件付き仮定の
      discharge を含む)。
  - 残り: 内部での D̃ < 0 の符号の解析的な証明。

  正直な記録 — 候補の非零は仮定として残す: `E2VolterraB4Bounds` の
  下界 m ≤ |e2IntCand U 0|・m ≤ |e2IntCand U 2| は、この段では長方形の
  上での候補の非零を仮定 (hCand) として証明する。角での値 1 からの
  局所化による discharge は 16c-4 の段に回す (16c-2 の頭注の予定通り)。
  F 側の非零は `E2BackgroundReg` が平面全体で与えるため、この段では
  局所化は要らない。
-/

open Real Set

namespace CFT.E2

/-- 長方形の上で連続で消えない関数は、絶対値が正の下界をもつ
    (コンパクト性による。`e2_continuousOn_bounded_rect` の下界版)。 -/
theorem e2_pos_min_on_rect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hf0 : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, f u v ≠ 0) :
    ∃ m, 0 < m ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, m ≤ |f u v| := by
  have hcomp : IsCompact (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩
  obtain ⟨x, hx, hxmin⟩ := hcomp.exists_isMinOn hne hf.abs
  refine ⟨|f x.1 x.2|, abs_pos.mpr (hf0 x.1 hx.1 x.2 hx.2), ?_⟩
  intro u hu v hv
  have hmem : (u, v) ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b := ⟨hu, hv⟩
  exact hxmin hmem

/-- Fin 3 族の長方形上の共通の上界。 -/
theorem e2_bound_fin_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : Fin 3 → ℝ → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (Function.uncurry (f i)) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)) :
    ∃ M, 0 ≤ M ∧ ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, |f i u v| ≤ M := by
  obtain ⟨M0, hM0, h0⟩ := e2_continuousOn_bounded_rect ha hb (hf 0)
  obtain ⟨M1, hM1, h1⟩ := e2_continuousOn_bounded_rect ha hb (hf 1)
  obtain ⟨M2, hM2, h2⟩ := e2_continuousOn_bounded_rect ha hb (hf 2)
  refine ⟨M0 + M1 + M2, by linarith, ?_⟩
  apply e2_forall_fin_three
  · intro u hu v hv
    exact (h0 u hu v hv).trans (by linarith)
  · intro u hu v hv
    exact (h1 u hu v hv).trans (by linarith)
  · intro u hu v hv
    exact (h2 u hu v hv).trans (by linarith)

/-- 16c-3 主定理: hB (`E2VolterraB4Bounds`) の discharge。
    背景場の正則性 (E2BackgroundReg・E2BackgroundC1) と微分した系の解の
    GlobalC2 性から、長方形の上で場・微分・候補・U 族がすべて一つの M で
    抑えられ、r・Ω・候補の動径・Ω 成分が一つの m > 0 で下から抑えられる。
    候補の非零は仮定 (hCand) として残す (16c-4 で局所化して落とす)。 -/
theorem e2_volterra_bounds_of_reg {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hCand : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2IntCand U 0 u v ≠ 0 ∧ e2IntCand U 2 u v ≠ 0) :
    ∃ M m, E2VolterraB4Bounds F U Uu Uv Uuv M m a b := by
  obtain ⟨hr, hW, hOm, hDur, hDvr, hDuOm, hDvOm, hDuvr, hr0, hOm0⟩ := hreg
  obtain ⟨-, -, hDuW, hDvW⟩ := hC1
  -- W の Du・Dv の連続性 (e2Fields F 1 = F.W 経由)
  have hDuW1 : Continuous (Function.uncurry (CFT.Wedge.Du F.W)) := by
    have h := hDuW 1
    rw [e2Fields_one] at h
    exact h
  have hDvW1 : Continuous (Function.uncurry (CFT.Wedge.Dv F.W)) := by
    have h := hDvW 1
    rw [e2Fields_one] at h
    exact h
  -- 上界 (F 側 10 個)
  obtain ⟨Mr, hMr0, hMr⟩ := e2_continuousOn_bounded_rect ha hb hr.continuousOn
  obtain ⟨MW, hMW0, hMW⟩ := e2_continuousOn_bounded_rect ha hb hW.continuousOn
  obtain ⟨MOm, hMOm0, hMOm⟩ := e2_continuousOn_bounded_rect ha hb hOm.continuousOn
  obtain ⟨MDur, hMDur0, hMDur⟩ :=
    e2_continuousOn_bounded_rect ha hb hDur.continuousOn
  obtain ⟨MDvr, hMDvr0, hMDvr⟩ :=
    e2_continuousOn_bounded_rect ha hb hDvr.continuousOn
  obtain ⟨MDuW, hMDuW0, hMDuW⟩ :=
    e2_continuousOn_bounded_rect ha hb hDuW1.continuousOn
  obtain ⟨MDvW, hMDvW0, hMDvW⟩ :=
    e2_continuousOn_bounded_rect ha hb hDvW1.continuousOn
  obtain ⟨MDuOm, hMDuOm0, hMDuOm⟩ :=
    e2_continuousOn_bounded_rect ha hb hDuOm.continuousOn
  obtain ⟨MDvOm, hMDvOm0, hMDvOm⟩ :=
    e2_continuousOn_bounded_rect ha hb hDvOm.continuousOn
  obtain ⟨MDuvr, hMDuvr0, hMDuvr⟩ :=
    e2_continuousOn_bounded_rect ha hb hDuvr.continuousOn
  -- 上界 (U 族 4 個・候補 2 個)
  obtain ⟨MU, hMU0, hMU⟩ := e2_bound_fin_three ha hb
    (fun i => (hC2 i).cont.continuousOn)
  obtain ⟨MUu, hMUu0, hMUu⟩ := e2_bound_fin_three ha hb
    (fun i => (hC2 i).cont_u.continuousOn)
  obtain ⟨MUv, hMUv0, hMUv⟩ := e2_bound_fin_three ha hb
    (fun i => (hC2 i).cont_v.continuousOn)
  obtain ⟨MUuv, hMUuv0, hMUuv⟩ := e2_bound_fin_three ha hb
    (fun i => (hC2 i).cont_uv.continuousOn)
  obtain ⟨MC, hMC0, hMC⟩ := e2_bound_fin_three ha hb
    (fun i => (e2_int_cand_cont hC2 i).continuousOn)
  obtain ⟨MCV, hMCV0, hMCV⟩ := e2_bound_fin_three ha hb
    (fun i => (e2_int_candV_cont hC2 i).continuousOn)
  -- 下界 (r・Ω・候補 0・候補 2)
  obtain ⟨mr, hmrpos, hmr⟩ := e2_pos_min_on_rect ha hb hr.continuousOn
    (fun u hu v hv => hr0 u v)
  obtain ⟨mOm, hmOmpos, hmOm⟩ := e2_pos_min_on_rect ha hb hOm.continuousOn
    (fun u hu v hv => hOm0 u v)
  obtain ⟨mc0, hmc0pos, hmc0⟩ := e2_pos_min_on_rect ha hb
    (e2_int_cand_cont hC2 0).continuousOn
    (fun u hu v hv => (hCand u hu v hv).1)
  obtain ⟨mc2, hmc2pos, hmc2⟩ := e2_pos_min_on_rect ha hb
    (e2_int_cand_cont hC2 2).continuousOn
    (fun u hu v hv => (hCand u hu v hv).2)
  refine ⟨Mr + MW + MOm + MDur + MDvr + MDuW + MDvW + MDuOm + MDvOm + MDuvr
      + MU + MUu + MUv + MUuv + MC + MCV,
    min (min mr mOm) (min mc0 mc2), ?_, ?_, ?_⟩
  · exact lt_min (lt_min hmrpos hmOmpos) (lt_min hmc0pos hmc2pos)
  · linarith
  · intro u hu v hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hMr u hu v hv).trans (by linarith)
    · exact (hMW u hu v hv).trans (by linarith)
    · exact (hMOm u hu v hv).trans (by linarith)
    · exact ((min_le_left (min mr mOm) (min mc0 mc2)).trans
        (min_le_left mr mOm)).trans (hmr u hu v hv)
    · exact ((min_le_left (min mr mOm) (min mc0 mc2)).trans
        (min_le_right mr mOm)).trans (hmOm u hu v hv)
    · exact (hMDur u hu v hv).trans (by linarith)
    · exact (hMDvr u hu v hv).trans (by linarith)
    · exact (hMDuW u hu v hv).trans (by linarith)
    · exact (hMDvW u hu v hv).trans (by linarith)
    · exact (hMDuOm u hu v hv).trans (by linarith)
    · exact (hMDvOm u hu v hv).trans (by linarith)
    · exact (hMDuvr u hu v hv).trans (by linarith)
    · intro i
      exact (hMC i u hu v hv).trans (by linarith)
    · exact ((min_le_right (min mr mOm) (min mc0 mc2)).trans
        (min_le_left mc0 mc2)).trans (hmc0 u hu v hv)
    · exact ((min_le_right (min mr mOm) (min mc0 mc2)).trans
        (min_le_right mc0 mc2)).trans (hmc2 u hu v hv)
    · intro i
      exact (hMU i u hu v hv).trans (by linarith)
    · intro i
      exact (hMUu i u hu v hv).trans (by linarith)
    · intro i
      exact (hMUv i u hu v hv).trans (by linarith)
    · intro i
      exact (hMUuv i u hu v hv).trans (by linarith)
    · intro i
      exact (hMCV i u hu v hv).trans (by linarith)

end CFT.E2
