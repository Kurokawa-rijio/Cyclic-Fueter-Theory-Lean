import CFT.Junction.E2DiffRayData
import CFT.Foundations.CharacteristicUniqueness

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第8段 (E2-2c-8) (2026-11-23 夜間): 微分した線形 Goursat 系の一意性。

  E2-2c-5/6 で 1 階微分 (p, q, s) := (Du r, Du W, Du Om) が線形 Goursat 系を
  満たすこと、E2-2c-7 で両光線上の特性データが揃った。この段では、その系の
  一意性を組み立てる。すなわち「同じ係数・同じ特性データをもつ 2 つの解は
  一致する」ことを示す。これで、1 階微分は光線上のデータで一意に決まる
  ことが確定し、残るのは「実際の 1 階微分がこの系を満たすことの行列形への
  同一視 (E2-2c-9)」と「解の存在 (Goursat の存在定理への帰着)」になる。

  (a) 抽象形: 係数 A・B・C が長方形の上で M で抑えられる線形系
        ∂_u∂_v d_i = Σ_j (A_ij·d_j + B_ij·∂_u d_j + C_ij·∂_v d_j)
      について、同じ特性データをもつ 2 つの混合 C² 解は一致する。
      差を取って `CFT.CharUniqueness.char_uniqueness` (4-7 の一意性) に入れる。
      リプシッツ定数は L = M で取れる (各項が M·(成分) で抑えられるため)。
  (b) 具体形: E2-2c-5/6 の偏微分から係数行列 A・B・C を定義する。
      行 = 方程式 (r, W, Om)、列 = 未知関数 (p, q, s)。
        A 0 * = (∂rhsR/∂r, ∂rhsR/∂W, ∂rhsR/∂Om)、B 0 0 = ∂rhsR/∂ru、
        C 0 0 = ∂rhsR/∂rv、A 1 * = (∂rhsW/∂r, ∂rhsW/∂W, ∂rhsW/∂Om)、
        A 2 * = (∂rhsOm/∂r, ∂rhsOm/∂W, ∂rhsOm/∂Om)、B 2 2 = ∂rhsOm/∂Ou、
        C 2 0 = ∂rhsOm/∂ruv、C 2 2 = ∂rhsOm/∂Ov、その他は 0。
      係数の値は sympy で偏微分から照合済み (/tmp/e2_2c8_check.py、14 件)。
  (c) 長方形の上で連続な関数は有界 (コンパクト性による)。係数の有界性を
      連続性から取るための補題。

  仮定について (正直に記録する): この段は「一意性」のみで、「存在」は扱わない。
  実際の 1 階微分がこの系を満たすことの行列形への同一視も次段に回す。
  係数の有界性は仮定として置く (連続性からの導出は (c) の補題で橋をかけた)。
  C² 性そのものの導出 (発展方程式からの正則性の伝播) は依然として残る。

  数値・代数の照合: sympy (/tmp/e2_2c8_check.py) で rhsR・rhsW・rhsOm の
  偏微分 14 件と行列の各成分の一致を確認。角での値も一致
  (A 1 1 = 1/2 より Duv q (0,0) = 1/(2√2)、A 0 1 = 0 より Duv p (0,0) = 0)。
  フロートの桁は証明に使わず、Lean の定理が本体。
  残り: 実際の 1 階微分がこの系を満たすことの行列形への同一視、
  解の存在 (Goursat の存在定理への帰着)、C² 性そのものの導出、
  内部での D̃ < 0 の符号の解析的な証明。
-/

open Real Set

namespace CFT.E2

/-- 長方形の上で連続な関数は有界 (コンパクト性による)。 -/
theorem e2_continuousOn_bounded_rect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)) :
    ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, |f u v| ≤ M := by
  have hcomp : IsCompact (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩
  obtain ⟨x, -, hxmax⟩ := hcomp.exists_isMaxOn hne hf.abs
  refine ⟨|f x.1 x.2|, abs_nonneg _, ?_⟩
  intro u hu v hv
  have hmem : (u, v) ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b := ⟨hu, hv⟩
  have h := hxmax hmem
  exact h

/-- 線形 Goursat 系の一意性 (抽象形): 係数が長方形の上で M で抑えられ、
    2 つの解が同じ特性データをもてば、解は一致する。
    `CFT.CharUniqueness.char_uniqueness` の差への適用。 -/
theorem e2_diff_system_uniqueness {n : ℕ} {a b M : ℝ} (hM : 0 ≤ M)
    {A B C : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |A i j u v| ≤ M ∧ |B i j u v| ≤ M ∧ |C i j u v| ≤ M)
    {d du dv duv d' du' dv' duv' : Fin n → ℝ → ℝ → ℝ}
    (hC : ∀ i, CFT.CharUniqueness.C2Data a b (d i) (du i) (dv i) (duv i))
    (hC' : ∀ i, CFT.CharUniqueness.C2Data a b (d' i) (du' i) (dv' i) (duv' i))
    (hsys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv i u v = ∑ j, (A i j u v * d j u v + B i j u v * du j u v
        + C i j u v * dv j u v))
    (hsys' : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv' i u v = ∑ j, (A i j u v * d' j u v + B i j u v * du' j u v
        + C i j u v * dv' j u v))
    (hu0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, d i u 0 = d' i u 0)
    (hv0 : ∀ i, ∀ v ∈ Icc (0:ℝ) b, d i 0 v = d' i 0 v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, d i u v = d' i u v := by
  have hsub : ∀ i, CFT.CharUniqueness.C2Data a b
      (fun s t => d i s t - d' i s t) (fun s t => du i s t - du' i s t)
      (fun s t => dv i s t - dv' i s t) (fun s t => duv i s t - duv' i s t) :=
    fun i => (hC i).sub (hC' i)
  have hzero := CFT.CharUniqueness.char_uniqueness (n := n) hM
    (fun i => fun s t => d i s t - d' i s t)
    (fun i => fun s t => du i s t - du' i s t)
    (fun i => fun s t => dv i s t - dv' i s t)
    (fun i => fun s t => duv i s t - duv' i s t)
    hsub
    (fun i u hu => sub_eq_zero.mpr (hu0 i u hu))
    (fun i v hv => sub_eq_zero.mpr (hv0 i v hv))
    (by
      intro i u hu v hv
      have hdiff : duv i u v - duv' i u v
          = ∑ j, (A i j u v * (d j u v - d' j u v)
              + B i j u v * (du j u v - du' j u v)
              + C i j u v * (dv j u v - dv' j u v)) := by
        rw [hsys i u hu v hv, hsys' i u hu v hv, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      calc |duv i u v - duv' i u v|
          = |∑ j, (A i j u v * (d j u v - d' j u v)
              + B i j u v * (du j u v - du' j u v)
              + C i j u v * (dv j u v - dv' j u v))| := by rw [hdiff]
        _ ≤ ∑ j, |A i j u v * (d j u v - d' j u v)
              + B i j u v * (du j u v - du' j u v)
              + C i j u v * (dv j u v - dv' j u v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (M * |d j u v - d' j u v| + M * |du j u v - du' j u v|
              + M * |dv j u v - dv' j u v|) := by
            apply Finset.sum_le_sum
            intro j _
            have hA := (hbound i j u hu v hv).1
            have hB := (hbound i j u hu v hv).2.1
            have hC := (hbound i j u hu v hv).2.2
            calc |A i j u v * (d j u v - d' j u v)
                    + B i j u v * (du j u v - du' j u v)
                    + C i j u v * (dv j u v - dv' j u v)|
                ≤ |A i j u v * (d j u v - d' j u v)|
                    + |B i j u v * (du j u v - du' j u v)|
                    + |C i j u v * (dv j u v - dv' j u v)| :=
                  (abs_add_le _ _).trans
                    (add_le_add_right (abs_add_le _ _) _)
              _ = |A i j u v| * |d j u v - d' j u v|
                    + |B i j u v| * |du j u v - du' j u v|
                    + |C i j u v| * |dv j u v - dv' j u v| := by
                    rw [abs_mul, abs_mul, abs_mul]
              _ ≤ M * |d j u v - d' j u v| + M * |du j u v - du' j u v|
                    + M * |dv j u v - dv' j u v| := by
                    exact add_le_add (add_le_add
                      (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
                      (mul_le_mul_of_nonneg_right hB (abs_nonneg _)))
                      (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
        _ = M * ∑ j, (|d j u v - d' j u v| + |du j u v - du' j u v|
              + |dv j u v - dv' j u v|) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring)
  intro i u hu v hv
  have h0 := hzero i u hu v hv
  exact sub_eq_zero.mp h0

/-- 微分した系の係数行列 A (値の係数): 行 = 方程式 (r, W, Om)、列 = 未知関数 (p, q, s)。
    E2-2c-5/6 の偏微分 (e2_rhsR_partial_* / e2_rhsW_partial_* / e2_rhsOm_partial_*) の値。 -/
noncomputable def e2DiffCoeffA (F : CFT.Wedge.WedgeFields) :
    Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  ![![fun u v => (1 / 2) * F.Om u v
        * (1 / (F.r u v) ^ 2 - 3 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
        + (CFT.Wedge.Du F.r u v) * (CFT.Wedge.Dv F.r u v) / (F.r u v) ^ 2,
      fun u v => -2 * F.Om u v * F.W u v * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3,
      fun u v => (1 / 2) * ((1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 2 - 1)
        / (F.r u v)],
    ![fun u v => -(F.Om u v) * F.W u v * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3,
      fun u v => (1 / 2) * F.Om u v * (1 - 3 * (F.W u v) ^ 2) / (F.r u v) ^ 2,
      fun u v => (1 / 2) * F.W u v * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 2],
    ![fun u v => 2 * F.Om u v * (CFT.Wedge.Duv F.r u v) / (F.r u v) ^ 2
        + 4 * (F.Om u v) ^ 2 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 5,
      fun u v => 4 * (F.Om u v) ^ 2 * F.W u v * (1 - (F.W u v) ^ 2)
        / (F.r u v) ^ 4,
      fun u v => -(CFT.Wedge.Du F.Om u v) * (CFT.Wedge.Dv F.Om u v)
          / (F.Om u v) ^ 2
        - 2 * (CFT.Wedge.Duv F.r u v) / (F.r u v)
        - 2 * F.Om u v * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4]]

/-- 微分した系の係数行列 B (∂_u の係数)。r 方程式では Du p の係数 −(Dv r)/r、
    Om 方程式では Du s の係数 (Dv Om)/Om のみ非零。 -/
noncomputable def e2DiffCoeffB (F : CFT.Wedge.WedgeFields) :
    Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  ![![fun u v => -(CFT.Wedge.Dv F.r u v) / (F.r u v), fun _ _ => 0, fun _ _ => 0],
    ![fun _ _ => 0, fun _ _ => 0, fun _ _ => 0],
    ![fun _ _ => 0, fun _ _ => 0,
      fun u v => (CFT.Wedge.Dv F.Om u v) / (F.Om u v)]]

/-- 微分した系の係数行列 C (∂_v の係数)。r 方程式では Dv p の係数 −(Du r)/r、
    Om 方程式では Dv p の係数 −2·Om/r と Dv s の係数 (Du Om)/Om。 -/
noncomputable def e2DiffCoeffC (F : CFT.Wedge.WedgeFields) :
    Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  ![![fun u v => -(CFT.Wedge.Du F.r u v) / (F.r u v), fun _ _ => 0, fun _ _ => 0],
    ![fun _ _ => 0, fun _ _ => 0, fun _ _ => 0],
    ![fun u v => -2 * (F.Om u v) / (F.r u v), fun _ _ => 0,
      fun u v => (CFT.Wedge.Du F.Om u v) / (F.Om u v)]]

/-- 微分した系の一意性 (具体形): 係数行列 A・B・C が長方形の上で M で抑えられ、
    2 つの混合 C² の三つ組が同じ系と同じ特性データを満たせば一致する。
    E2-2c-7 の特性データと合わせると、1 階微分は光線上のデータで一意に決まる。 -/
theorem e2_diff_system_uniqueness_concrete {F : CFT.Wedge.WedgeFields}
    {a b M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    {d du dv duv d' du' dv' duv' : Fin 3 → ℝ → ℝ → ℝ}
    (hC : ∀ i, CFT.CharUniqueness.C2Data a b (d i) (du i) (dv i) (duv i))
    (hC' : ∀ i, CFT.CharUniqueness.C2Data a b (d' i) (du' i) (dv' i) (duv' i))
    (hsys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv i u v = ∑ j, (e2DiffCoeffA F i j u v * d j u v
        + e2DiffCoeffB F i j u v * du j u v
        + e2DiffCoeffC F i j u v * dv j u v))
    (hsys' : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv' i u v = ∑ j, (e2DiffCoeffA F i j u v * d' j u v
        + e2DiffCoeffB F i j u v * du' j u v
        + e2DiffCoeffC F i j u v * dv' j u v))
    (hu0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, d i u 0 = d' i u 0)
    (hv0 : ∀ i, ∀ v ∈ Icc (0:ℝ) b, d i 0 v = d' i 0 v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, d i u v = d' i u v :=
  e2_diff_system_uniqueness hM hbound hC hC' hsys hsys' hu0 hv0

/-- 角での係数の値: W 方程式の q 係数は 1/2 (e2_diff_W_corner の 1/(2√2) の源)。
    r 方程式の q 係数は W = 0 のため 0 (e2_diff_r_corner の源)。 -/
theorem e2_diff_coeff_corner {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F) :
    e2DiffCoeffA F 1 1 0 0 = 1 / 2 ∧ e2DiffCoeffA F 0 1 0 0 = 0 := by
  have h1 := (CFT.WedgeCorner.data_values hdata).1
  have h2 := (CFT.WedgeCorner.data_values hdata).2.1
  have h3 := (CFT.WedgeCorner.data_values hdata).2.2
  constructor
  · simp [e2DiffCoeffA, h1, h2, h3]
  · simp [e2DiffCoeffA, h1, h2, h3]

/-- まとめ: 微分した線形 Goursat 系は、係数が長方形の上で有界なら、
    特性データから一意に決まる。 -/
theorem e2_diff_system_uniqueness_summary {F : CFT.Wedge.WedgeFields}
    {a b M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M) :
    ∀ {d du dv duv d' du' dv' duv' : Fin 3 → ℝ → ℝ → ℝ},
    (∀ i, CFT.CharUniqueness.C2Data a b (d i) (du i) (dv i) (duv i)) →
    (∀ i, CFT.CharUniqueness.C2Data a b (d' i) (du' i) (dv' i) (duv' i)) →
    (∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv i u v = ∑ j, (e2DiffCoeffA F i j u v * d j u v
        + e2DiffCoeffB F i j u v * du j u v
        + e2DiffCoeffC F i j u v * dv j u v)) →
    (∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      duv' i u v = ∑ j, (e2DiffCoeffA F i j u v * d' j u v
        + e2DiffCoeffB F i j u v * du' j u v
        + e2DiffCoeffC F i j u v * dv' j u v)) →
    (∀ i, ∀ u ∈ Icc (0:ℝ) a, d i u 0 = d' i u 0) →
    (∀ i, ∀ v ∈ Icc (0:ℝ) b, d i 0 v = d' i 0 v) →
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, d i u v = d' i u v :=
  fun hC hC' hsys hsys' hu0 hv0 =>
    e2_diff_system_uniqueness_concrete hM hbound hC hC' hsys hsys' hu0 hv0

end CFT.E2
