import CFT.Junction.E2Uniqueness16c3

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (c) (E2-2c-16c) の第4段 (2026-11-24 夜間):
  候補の非零 hR・hOm の discharge——角での値 1 からの連続性による
  小さい長方形への局所化。

  16c の細分 (更新):
  - 16c-1 [済]: F 側の正則性仮定の discharge (GlobalC2 から)。
  - 16c-2 [済]: U 側。実際の三つ組が微分した系を満たすことと光線データ。
      ただし行の同一視に要る三つの微分可能性 (Duu r・Duu Om・∂_uDuv r)
      は明示的な仮定として残した (16c-5 で a posteriori に落とす段に回す)。
  - 16c-3 [済]: hB の discharge。背景場の正則性
      (E2BackgroundReg・E2BackgroundC1) と微分した系の解の GlobalC2 性
      から、長方形の上で場・微分・候補・U 族がすべて一つの M で抑えられ、
      r・Ω・候補の動径・Ω 成分が一つの m > 0 で下から抑えられる
      (`e2_volterra_bounds_of_reg`)。ただし候補の非零は仮定 (hCand)
      として残した。
  - 16c-4 [この段]: hCand の discharge。候補の角での値は成分 0・2 とも
      1 (r̃(0,0) = 1 + ∫₀^0 = 1、Õm(0,0) = neckOm 0 = 1) で、候補は
      連続なので、角の近くの小さい長方形の上では |候補| ≥ 1/2、とくに
      消えない。よって `e2_volterra_bounds_of_reg` の hCand は小さい
      長方形の上では落とせる。
  - 16c-5 [次回以降]: 組立て——同じ特性データをもつ二つのウェッジ解は
      長方形の上で一致する (元の系の一意性。16c-2 の条件付き仮定の
      discharge を含む)。
  - 残り: 内部での D̃ < 0 の符号の解析的な証明。

  正直な記録: この段で落とすのは候補の非零だけである。F 側の非零は
  `E2BackgroundReg` が平面全体で与えるため局所化は要らない。16c-2 の
  三つの正則性 (Duu r・Duu Om・∂_uDuv r) はこの段では触らず、16c-5 に残る。
  また小さい長方形への局所化のため、16c-4 の主定理の長方形は 16c-3 の
  任意の長方形ではなく「ある小さい長方形」である (存在の形)。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 候補の角での値 (成分 0): r̃(0,0) = 1 + ∫₀^0 = 1。 -/
theorem e2_int_cand_corner_zero (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCand U 0 0 0 = 1 := by
  have hprim : CFT.Goursat.primU (U 0) 0 0 = 0 := by
    show ∫ t in (0:ℝ)..(0:ℝ), U 0 t 0 = 0
    exact intervalIntegral.integral_same
  simp only [e2IntCand_zero, hprim, add_zero]

/-- 候補の角での値 (成分 2): Õm(0,0) = neckOm 0 + ∫₀^0 = 1。 -/
theorem e2_int_cand_corner_two (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCand U 2 0 0 = 1 := by
  have hprim : CFT.Goursat.primU (U 2) 0 0 = 0 := by
    show ∫ t in (0:ℝ)..(0:ℝ), U 2 t 0 = 0
    exact intervalIntegral.integral_same
  simp only [e2IntCand_two, hprim, add_zero, CFT.Wedge.corner_values.2.2.2]

/-- 角で 1 を取る連続関数は、角の近くの小さい長方形の上で 1/2 以上
    (とくに消えない)。連続性の ε-δ による局所化。 -/
theorem e2_nonzero_near_corner {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (h0 : f 0 0 = 1) :
    ∃ δ, 0 < δ ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) δ, (1/2:ℝ) ≤ |f u v| := by
  have hcont : ContinuousAt (Function.uncurry f) (0, 0) := hf.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδf⟩ := hcont (1/2) (by norm_num)
  refine ⟨δ / 2, by linarith, ?_⟩
  intro u hu v hv
  have hdist : dist (u, v) (0, 0) < δ := by
    rw [Prod.dist_eq]
    have hu0 : dist u (0:ℝ) ≤ δ / 2 := by
      rw [Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_nonneg hu.1]
      exact hu.2
    have hv0 : dist v (0:ℝ) ≤ δ / 2 := by
      rw [Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_nonneg hv.1]
      exact hv.2
    exact lt_of_le_of_lt (max_le hu0 hv0) (by linarith)
  have h2 : dist (f u v) (f 0 0) < 1 / 2 := hδf hdist
  rw [h0, Real.dist_eq] at h2
  have hle : (1:ℝ) - |f u v - 1| ≤ |f u v| := by
    have habs := abs_sub_abs_le_abs_sub (1:ℝ) (f u v)
    rw [abs_one, abs_sub_comm] at habs
    linarith
  linarith

/-- 16c-4 主定理 (a): 候補の非零の局所化。角での値 1 から、ある小さい
    長方形の上では候補の成分 0・2 は消えない。 -/
theorem e2_int_cand_nonzero_small_rect {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∃ δ, 0 < δ ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) δ,
      e2IntCand U 0 u v ≠ 0 ∧ e2IntCand U 2 u v ≠ 0 := by
  obtain ⟨δ0, hδ0, h0⟩ := e2_nonzero_near_corner (e2_int_cand_cont hC2 0)
    (e2_int_cand_corner_zero U)
  obtain ⟨δ2, hδ2, h2⟩ := e2_nonzero_near_corner (e2_int_cand_cont hC2 2)
    (e2_int_cand_corner_two U)
  refine ⟨min δ0 δ2, lt_min hδ0 hδ2, ?_⟩
  intro u hu v hv
  have hu0 : u ∈ Icc (0:ℝ) δ0 := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have hv0 : v ∈ Icc (0:ℝ) δ0 := ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
  have hu2 : u ∈ Icc (0:ℝ) δ2 := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  have hv2 : v ∈ Icc (0:ℝ) δ2 := ⟨hv.1, hv.2.trans (min_le_right _ _)⟩
  exact ⟨abs_pos.mp (by linarith [h0 u hu0 v hv0]),
    abs_pos.mp (by linarith [h2 u hu2 v hv2])⟩

/-- 16c-4 主定理 (b): hB の discharge——候補の非零の仮定なしの版。
    背景場の正則性と微分した系の解の GlobalC2 性から、ある小さい
    長方形の上で bound が取れる (hCand は (a) で落とした)。 -/
theorem e2_volterra_bounds_of_reg_local {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∃ a b M m, 0 < a ∧ 0 < b ∧ E2VolterraB4Bounds F U Uu Uv Uuv M m a b := by
  obtain ⟨δ, hδ, hδnz⟩ := e2_int_cand_nonzero_small_rect hC2
  obtain ⟨M, m, hB⟩ := e2_volterra_bounds_of_reg (le_of_lt hδ) (le_of_lt hδ)
    hreg hC1 hC2 hδnz
  exact ⟨δ, δ, M, m, hδ, hδ, hB⟩

end CFT.E2
