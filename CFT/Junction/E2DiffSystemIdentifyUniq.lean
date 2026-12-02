import CFT.Junction.E2DiffSystemIdentify

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第9段 (b) (E2-2c-9b) (2026-11-23 夜間): 系への組立てと一意性。
  `CFT.Junction.E2DiffSystemIdentify` の続き。

  (c) 系の形: 実際の三つ組 (p, q, s) は実効係数による純粋な行列形の系を
      満たす (行ごとの同一視の組立て)。
  (d) 一意性への組立て: 2c-8 の抽象形に実効係数を入れて、同じ系・同じ
      特性データをもつ他の三つ組は実際の三つ組に一致する
      (C2Data は仮定として置く。正則性の伝播は依然として残る)。

  分割の理由: 1 ファイルの elaboration のメモリを抑えるため、
  行ごとの同一視 (重い simp + ring) とこの組立てを別モジュールにした。
  2026-11-23 夜間に 1 ファイル版で 3 回 OOM (exit 137) したため。

  残り: 解の存在 (Goursat の存在定理への帰着)、C² 性そのものの導出、
  内部での D̃ < 0 の符号の解析的な証明。
-/

open Real Set

namespace CFT.E2

/-- 系の形: 実際の三つ組 (p, q, s) は実効係数による純粋な行列形の系を満たす。 -/
theorem e2_diff_triple_system {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    ∀ i, e2DiffDuv F i u v = ∑ j, (e2DiffEffA F i j u v * e2DiffD F j u v
      + e2DiffEffB F i j u v * e2DiffDu F j u v
      + e2DiffEffC F i j u v * e2DiffDv F j u v) := by
  intro i
  rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · exact e2_diff_triple_row0 hev hComm_r hOm hW hr hDu hDv hr0
  rcases j.eq_zero_or_eq_succ with rfl | ⟨k, rfl⟩
  · exact e2_diff_triple_row1 hev hCommW hOm hW hr hr0
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  exact e2_diff_triple_row2 hev hComm_r hCommOm hOm hDuuOm hDvOm hDuvr hr hW
    hDu hDv hr0 hOm0

/-- 一意性への組立て: 実効係数による系を満たし、同じ特性データをもつ
    他の三つ組は、実際の三つ組に一致する (2c-8 の抽象形の適用)。
    実際の三つ組の C2Data は仮定として置く。 -/
theorem e2_diff_triple_unique {F : CFT.Wedge.WedgeFields}
    {a b M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ M ∧ |e2DiffEffB F i j u v| ≤ M
        ∧ |e2DiffEffC F i j u v| ≤ M)
    {d' du' dv' duv' : Fin 3 → ℝ → ℝ → ℝ}
    (hC : ∀ i, CFT.CharUniqueness.C2Data a b (e2DiffD F i) (e2DiffDu F i)
      (e2DiffDv F i) (e2DiffDuv F i))
    (hC' : ∀ i, CFT.CharUniqueness.C2Data a b (d' i) (du' i) (dv' i) (duv' i))
    (hsys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2DiffDuv F i u v = ∑ j, (e2DiffEffA F i j u v * e2DiffD F j u v
        + e2DiffEffB F i j u v * e2DiffDu F j u v
        + e2DiffEffC F i j u v * e2DiffDv F j u v))
    (hsys' : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv' i u v = ∑ j, (e2DiffEffA F i j u v * d' j u v
        + e2DiffEffB F i j u v * du' j u v
        + e2DiffEffC F i j u v * dv' j u v))
    (hu0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, e2DiffD F i u 0 = d' i u 0)
    (hv0 : ∀ i, ∀ v ∈ Icc (0:ℝ) b, e2DiffD F i 0 v = d' i 0 v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2DiffD F i u v = d' i u v :=
  e2_diff_system_uniqueness hM hbound hC hC' hsys hsys' hu0 hv0

/-- まとめ: 発展方程式・交換・微分可能性・非零のもとで、実際の三つ組は
    実効係数による系を満たし、同じ系・同じ特性データをもつ他の三つ組は
    実際の三つ組に一致する。すなわち 1 階微分は光線上のデータで一意に
    決まることが、行列形への同一視を経て確定した。 -/
theorem e2_diff_system_identify_summary {F : CFT.Wedge.WedgeFields}
    {a b M : ℝ} (hM : 0 ≤ M)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hComm_r : ∀ v, ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hCommW : ∀ v, ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hCommOm : ∀ v, ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hdiff : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      DifferentiableAt ℝ (fun u' => F.Om u' v) u
        ∧ DifferentiableAt ℝ (fun u' => F.W u' v) u
        ∧ DifferentiableAt ℝ (fun u' => F.r u' v) u
        ∧ DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u
        ∧ DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u
        ∧ DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u
        ∧ DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u
        ∧ DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hne : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, F.r u v ≠ 0 ∧ F.Om u v ≠ 0)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ M ∧ |e2DiffEffB F i j u v| ≤ M
        ∧ |e2DiffEffC F i j u v| ≤ M)
    {d' du' dv' duv' : Fin 3 → ℝ → ℝ → ℝ}
    (hC : ∀ i, CFT.CharUniqueness.C2Data a b (e2DiffD F i) (e2DiffDu F i)
      (e2DiffDv F i) (e2DiffDuv F i))
    (hC' : ∀ i, CFT.CharUniqueness.C2Data a b (d' i) (du' i) (dv' i) (duv' i))
    (hsys' : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv' i u v = ∑ j, (e2DiffEffA F i j u v * d' j u v
        + e2DiffEffB F i j u v * du' j u v
        + e2DiffEffC F i j u v * dv' j u v))
    (hu0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, e2DiffD F i u 0 = d' i u 0)
    (hv0 : ∀ i, ∀ v ∈ Icc (0:ℝ) b, e2DiffD F i 0 v = d' i 0 v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2DiffD F i u v = d' i u v := by
  apply e2_diff_triple_unique hM hbound hC hC' _ hsys' hu0 hv0
  intro i u hu v hv
  obtain ⟨hOm, hW, hr, hDu, hDv, hDuuOm, hDvOm, hDuvr⟩ := hdiff u hu v hv
  obtain ⟨hr0, hOm0⟩ := hne u hu v hv
  exact e2_diff_triple_system hev (hComm_r v) (hCommW v) (hCommOm v)
    hOm hW hr hDu hDv hDuuOm hDvOm hDuvr hr0 hOm0 i

end CFT.E2
