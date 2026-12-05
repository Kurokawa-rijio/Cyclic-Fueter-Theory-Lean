import CFT.Junction.E2DiffVolterraB23
import CFT.Junction.E2DiffVolterraB4
import CFT.Junction.E2DiffVolterraB23Lip
import CFT.Junction.E2DiffVolterraB4Lip
import CFT.Junction.E2DiffLocalize

/-
  R1-5 の局所化・第8段 (2026-12-03 深掘り): Volterra B2・B3 と
  B4 の行 2 (Om) の `WedgeEqsOn` 版 (16c-2 (a) 側の組立ての半分)。

  監査のまとめ (deep_log.md 2026-12-03 12:26 の節が正本):
  大域の発展方程式 `WedgeEvolutionEqs F` の使用箇所は次のとおり。
  - `e2_ruv_diff_le` (B4Lip): `(hEv u v).1` (r 方程式を点 (u, v) で)
    のみ。`WedgeEqsOn a b F` + 所属で置き換え可 (このモジュール)。
  - `e2_rhsR_cand_le` / `e2_rhsW_cand_le` (B23Lip): `hEv` は
    シグネチャにあるだけで証明では使われていない。写しで置き換えるだけ。
  - `e2_rhsOm_cand_le` (B23Lip): `e2_ruv_diff_le` 経由でのみ使う。
  - `e2_rhs_cand_le` / `e2_volterra_duv_sub_le` (B23): 上の三つと
    `e2_volterra_duv_eq_rhsF` (点。第5段で `WedgeEqsOn` 版が済み)
    経由でのみ使う。
  - `e2_volterra_b2` / `b3` (B23): `duv_eq_rhsF` と `duv_sub_le` 経由
    でのみ使う。ただし可積分性の段では原本が大域の funext 等式で
    Duv 切片を e2RhsF 切片に書き換えているため、区間版では
    `ContinuousOn.congr` で区間上の一致に直す必要がある。
    `hData` (帽子・首データ) は `hEv` を使わないのでそのまま。
  - `e2_resOm_deriv_abs_le` (B4Lip): `e2_ruv_diff_le` 経由でのみ使う。
  - `e2_volterra_b4_Om` (B4): `e2_resOm_deriv_abs_le` 経由でのみ使う。
    `hNeck` は仮説のまま (首の残差族の局所化は次の段)。
  - `e2_volterra_b4_R` / `b4_W` (B4): `hEv` をそもそも取らない
    (`e2_resR/W_deriv_abs_le` も `hEv` を取らない) ので、
    `_on` 版は要らない。原本がそのまま局所化された組立てで使える。
  - 残るもの: 首の残差族 `e2_volterra_res_neck_family` の
    `WedgeDataOn` 版 (Om 成分は v = 0 での両側微分の論点あり。
    次の段で検討) と、それを使った `e2_volterra_b4_on` の組立て、
    さらに `e2_volterra_assemble` / `e2_du_eq_of_globalC2` の
    `WedgeEqsOn` 版と角の値・GlobalC2 の露出。

  写しの方法: 原本の証明文をスクリプトで抽出し、上の置換だけを施した
  (`hidden_files/gen_e2_volterra_localize.py` が正本)。
  定理文は仮説 (`hEv` → `hEqs`) 以外は原本と同一である。
  既存の定理名・名前空間は変更しない (追加のみ)。
-/

open Real Set MeasureTheory

namespace CFT.E2


/-- ruv の差の評価の `WedgeEqsOn` 版: |Duv F.r − Uv 0| ≤ K_Ruv·W。
    原本で `(hEv u v).1` (r 方程式を点で) を使う唯一の箇所を
    `(hEqs u hu v hv).1` に置き換えた。 -/
theorem e2_ruv_diff_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |CFT.Wedge.Duv F.r u v - Uv 0 u v|
      ≤ e2KRuv M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hmFr, hmFOm, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm,
    hDuvr, hCand, hmCr, hmCOm, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  set W := e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
    (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) with hWdef
  have hWnn : 0 ≤ W u v := e2VolterraW_nonneg u v
  have hKRnn : 0 ≤ e2KRhsR M m := by
    unfold e2KRhsR
    positivity
  have hCr : |e2IntCand U 0 u v| ≤ M := hCand 0
  have hCW : |e2IntCand U 1 u v| ≤ M := hCand 1
  have hCOm : |e2IntCand U 2 u v| ≤ M := hCand 2
  have hδ0 : |e2VolterraDelta F U 0 u v| ≤ W u v := (e2_volterraW_ge_component 0 u v).1
  have hδ1 : |e2VolterraDelta F U 1 u v| ≤ W u v := (e2_volterraW_ge_component 1 u v).1
  have hδ2 : |e2VolterraDelta F U 2 u v| ≤ W u v := (e2_volterraW_ge_component 2 u v).1
  have hdu0 : |e2VolterraDeltaU F U 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.1
  have hdv0 : |e2VolterraDeltaV F U Uv 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.2.1
  have hD0 : |e2VolterraRes U Uv 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.2.2
  have hd0 : |F.r u v - e2IntCand U 0 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 0 u v = e2IntCand U 0 u v - F.r u v :=
      congrFun (congrFun (e2VolterraDelta_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ0
  have hd1 : |F.W u v - e2IntCand U 1 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 1 u v = e2IntCand U 1 u v - F.W u v :=
      congrFun (congrFun (e2VolterraDelta_one F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ1
  have hd2 : |F.Om u v - e2IntCand U 2 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 2 u v = e2IntCand U 2 u v - F.Om u v :=
      congrFun (congrFun (e2VolterraDelta_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ2
  have hdu0' : |CFT.Wedge.Du F.r u v - U 0 u v| ≤ W u v := by
    have h : e2VolterraDeltaU F U 0 u v = U 0 u v - CFT.Wedge.Du F.r u v :=
      congrFun (congrFun (e2VolterraDeltaU_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hdu0
  have hdv0' : |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v| ≤ W u v := by
    have h : e2VolterraDeltaV F U Uv 0 u v
        = e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v :=
      congrFun (congrFun (e2VolterraDeltaV_zero F U Uv) u) v
    rw [abs_sub_comm, ← h]
    exact hdv0
  have hDuv : CFT.Wedge.Duv F.r u v
      = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v) := (hEqs u hu v hv).1
  have hRes : e2VolterraRes U Uv 0 u v
      = Uv 0 u v - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v) := by
    have h : e2VolterraRes U Uv 0 u v = e2ResR U Uv u v :=
      congrFun (congrFun (e2VolterraRes_zero U Uv) u) v
    rw [h]
    rfl
  have hident : CFT.Wedge.Duv F.r u v - Uv 0 u v
      = (CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v))
        - e2VolterraRes U Uv 0 u v := by
    rw [hDuv, hRes]
    ring
  have hRhs : |CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
        (CFT.Wedge.Dv F.r u v) (F.r u v)
      - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
      ≤ e2KRhsR M m * (|F.Om u v - e2IntCand U 2 u v|
        + |F.W u v - e2IntCand U 1 u v|
        + |CFT.Wedge.Du F.r u v - U 0 u v|
        + |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v|
        + |F.r u v - e2IntCand U 0 u v|) := by
    apply e2_rhsR_lip hm hM hFOm hCOm hFW hCW hDur (hU 0) hDvr (hCandV 0)
      hmFr hmCr hFr hCr
  calc |CFT.Wedge.Duv F.r u v - Uv 0 u v|
      = |(CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v))
        - e2VolterraRes U Uv 0 u v| := by rw [hident]
    _ ≤ |CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
        + |e2VolterraRes U Uv 0 u v| := e2_abs_sub_le
    _ ≤ e2KRhsR M m * (|F.Om u v - e2IntCand U 2 u v|
          + |F.W u v - e2IntCand U 1 u v|
          + |CFT.Wedge.Du F.r u v - U 0 u v|
          + |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v|
          + |F.r u v - e2IntCand U 0 u v|) + W u v := by
        exact add_le_add hRhs hD0
    _ ≤ e2KRhsR M m * (5 * W u v) + W u v := by
        apply add_le_add _ (le_refl _)
        apply mul_le_mul_of_nonneg_left _ hKRnn
        linarith [hd0, hd1, hd2, hdu0', hdv0']
    _ = e2KRuv M m * W u v := by
        unfold e2KRuv
        ring

/-- 行 0: |rhsR(候補) − rhsR(F)| ≤ L23·W の `WedgeEqsOn` 版。
    原本は `hEv` を使っていない (シグネチャのみ)。 -/
theorem e2_rhsR_cand_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2RhsCand U Uv 0 u v - e2RhsF F 0 u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hFr0, hFOm0, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm, hDuvr,
    hCand, hCandR0, hCandOm0, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  rw [e2RhsCand_zero, e2RhsF_zero]
  have hlip := e2_rhsR_lip hm hM (hCand 2) hFOm (hCand 1) hFW (hU 0) hDur
    (hCandV 0) hDvr hCandR0 hFr0 (hCand 0) hFr
  have eδ2 : e2IntCand U 2 u v - F.Om u v = e2VolterraDelta F U 2 u v := by
    rw [e2VolterraDelta_two]
  have eδ1 : e2IntCand U 1 u v - F.W u v = e2VolterraDelta F U 1 u v := by
    rw [e2VolterraDelta_one]
  have eδ0 : e2IntCand U 0 u v - F.r u v = e2VolterraDelta F U 0 u v := by
    rw [e2VolterraDelta_zero]
  have edu0 : U 0 u v - CFT.Wedge.Du F.r u v = e2VolterraDeltaU F U 0 u v := by
    rw [e2VolterraDeltaU_zero]
  have edv0 : e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v
      = e2VolterraDeltaV F U Uv 0 u v := by
    rw [e2VolterraDeltaV_zero]
  rw [eδ2, eδ1, edu0, edv0, eδ0] at hlip
  have h1 : |e2VolterraDelta F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).1
  have h2 : |e2VolterraDelta F U 1 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 1 u v).1
  have h3 : |e2VolterraDeltaU F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).2.1
  have h4 : |e2VolterraDeltaV F U Uv 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).2.2.1
  have h5 : |e2VolterraDelta F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).1
  have hsum : |e2VolterraDelta F U 2 u v| + |e2VolterraDelta F U 1 u v|
      + |e2VolterraDeltaU F U 0 u v| + |e2VolterraDeltaV F U Uv 0 u v|
      + |e2VolterraDelta F U 0 u v|
      ≤ 5 * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
    linarith
  calc |CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
        (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)
        - CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)|
      ≤ e2KRhsR M m * (|e2VolterraDelta F U 2 u v|
          + |e2VolterraDelta F U 1 u v| + |e2VolterraDeltaU F U 0 u v|
          + |e2VolterraDeltaV F U Uv 0 u v| + |e2VolterraDelta F U 0 u v|) := hlip
    _ ≤ e2KRhsR M m * (5 * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v) :=
        mul_le_mul_of_nonneg_left hsum (e2KRhsR_nonneg M m hm hM)
    _ = 5 * e2KRhsR M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by ring
    _ ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        mul_le_mul_of_nonneg_right (e2KRhsR_mul5_le_LB23 M m hm hM)
          (e2VolterraW_nonneg _ _)

/-- 行 1: |rhsW(候補) − rhsW(F)| ≤ L23·W の `WedgeEqsOn` 版。
    原本は `hEv` を使っていない (シグネチャのみ)。 -/
theorem e2_rhsW_cand_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2RhsCand U Uv 1 u v - e2RhsF F 1 u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hFr0, hFOm0, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm, hDuvr,
    hCand, hCandR0, hCandOm0, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  rw [e2RhsCand_one, e2RhsF_one]
  have hlip := e2_rhsW_lip hm hM (hCand 2) hFOm (hCand 1) hFW
    hCandR0 hFr0 (hCand 0) hFr
  have eδ2 : e2IntCand U 2 u v - F.Om u v = e2VolterraDelta F U 2 u v := by
    rw [e2VolterraDelta_two]
  have eδ1 : e2IntCand U 1 u v - F.W u v = e2VolterraDelta F U 1 u v := by
    rw [e2VolterraDelta_one]
  have eδ0 : e2IntCand U 0 u v - F.r u v = e2VolterraDelta F U 0 u v := by
    rw [e2VolterraDelta_zero]
  rw [eδ2, eδ1, eδ0] at hlip
  have h1 : |e2VolterraDelta F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).1
  have h2 : |e2VolterraDelta F U 1 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 1 u v).1
  have h3 : |e2VolterraDelta F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).1
  have hsum : |e2VolterraDelta F U 2 u v| + |e2VolterraDelta F U 1 u v|
      + |e2VolterraDelta F U 0 u v|
      ≤ 3 * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
    linarith
  calc |CFT.Wedge.rhsW (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (e2IntCand U 0 u v)
        - CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v)|
      ≤ e2KRhsW M m * (|e2VolterraDelta F U 2 u v|
          + |e2VolterraDelta F U 1 u v| + |e2VolterraDelta F U 0 u v|) := hlip
    _ ≤ e2KRhsW M m * (3 * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v) :=
        mul_le_mul_of_nonneg_left hsum (e2KRhsW_nonneg M m hm hM)
    _ = 3 * e2KRhsW M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by ring
    _ ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        mul_le_mul_of_nonneg_right (e2KRhsW_mul3_le_LB23 M m hm hM)
          (e2VolterraW_nonneg _ _)

/-- 行 2: |rhsOm(候補) − rhsOm(F)| ≤ L23·W の `WedgeEqsOn` 版。
    ruv の差は `e2_ruv_diff_le_on` で抑える。 -/
theorem e2_rhsOm_cand_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2RhsCand U Uv 2 u v - e2RhsF F 2 u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  have hBcopy := hB
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hFr0, hFOm0, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm, hDuvr,
    hCand, hCandR0, hCandOm0, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  rw [e2RhsCand_two, e2RhsF_two]
  have hlip := e2_rhsOm_lip hm hM (hCand 2) hFOm (hU 2) hDuOm (hCandV 2) hDvOm
    (hUv 0) hDuvr hCandR0 hFr0 (hCand 0) hFr hCandOm0 hFOm0 (hCand 1) hFW
  have eδ2 : e2IntCand U 2 u v - F.Om u v = e2VolterraDelta F U 2 u v := by
    rw [e2VolterraDelta_two]
  have eδ1 : e2IntCand U 1 u v - F.W u v = e2VolterraDelta F U 1 u v := by
    rw [e2VolterraDelta_one]
  have eδ0 : e2IntCand U 0 u v - F.r u v = e2VolterraDelta F U 0 u v := by
    rw [e2VolterraDelta_zero]
  have edu2 : U 2 u v - CFT.Wedge.Du F.Om u v = e2VolterraDeltaU F U 2 u v := by
    rw [e2VolterraDeltaU_two]
  have edv2 : e2IntCandV Uv 2 u v - CFT.Wedge.Dv F.Om u v
      = e2VolterraDeltaV F U Uv 2 u v := by
    rw [e2VolterraDeltaV_two]
  rw [eδ2, eδ1, eδ0, edu2, edv2] at hlip
  have hruv : |Uv 0 u v - CFT.Wedge.Duv F.r u v|
      ≤ e2KRuv M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
    rw [abs_sub_comm]
    exact e2_ruv_diff_le_on hBcopy hEqs hu hv
  have h1 : |e2VolterraDelta F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).1
  have h2 : |e2VolterraDeltaU F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).2.1
  have h3 : |e2VolterraDeltaV F U Uv 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).2.2.1
  have h4 : |e2VolterraDelta F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).1
  have h5 : |e2VolterraDelta F U 1 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 1 u v).1
  have hsum : |e2VolterraDelta F U 2 u v| + |e2VolterraDeltaU F U 2 u v|
      + |e2VolterraDeltaV F U Uv 2 u v| + |Uv 0 u v - CFT.Wedge.Duv F.r u v|
      + |e2VolterraDelta F U 0 u v| + |e2VolterraDelta F U 1 u v|
      ≤ (5 + e2KRuv M m) * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by
    linarith
  calc |CFT.Wedge.rhsOm (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
        (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)
        - CFT.Wedge.rhsOm (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)|
      ≤ e2KRhsOm M m * (|e2VolterraDelta F U 2 u v|
          + |e2VolterraDeltaU F U 2 u v| + |e2VolterraDeltaV F U Uv 2 u v|
          + |Uv 0 u v - CFT.Wedge.Duv F.r u v|
          + |e2VolterraDelta F U 0 u v| + |e2VolterraDelta F U 1 u v|) := hlip
    _ ≤ e2KRhsOm M m * ((5 + e2KRuv M m) * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v) :=
        mul_le_mul_of_nonneg_left hsum (e2KRhsOm_nonneg M m hm hM)
    _ = e2KRhsOm M m * (5 + e2KRuv M m) * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by ring
    _ ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        mul_le_mul_of_nonneg_right (e2KRhsOm_mul_le_LB23 M m hm hM)
          (e2VolterraW_nonneg _ _)

/-- まとめ: |rhs_i(候補) − rhs_i(F)| ≤ L23·W の `WedgeEqsOn` 版。 -/
theorem e2_rhs_cand_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    ∀ i, |e2RhsCand U Uv i u v - e2RhsF F i u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  apply e2_forall_fin_three
  · exact e2_rhsR_cand_le_on hB hEqs hu hv
  · exact e2_rhsW_cand_le_on hB hEqs hu hv
  · exact e2_rhsOm_cand_le_on hB hEqs hu hv

/-- 核心の点ごとの評価: |Uv_i − Duv F_i| ≤ |D_i| + L23·W の
    `WedgeEqsOn` 版。 -/
theorem e2_volterra_duv_sub_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v|
        ≤ |e2VolterraRes U Uv i u v| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  intro i u hu v hv
  have hid : Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v
      = e2VolterraRes U Uv i u v
        + (e2RhsCand U Uv i u v - e2RhsF F i u v) := by
    rw [e2_volterra_duv_eq_rhsF_on hEqs hu hv, e2_volterra_res_eq]
    ring
  calc |Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v|
      = |e2VolterraRes U Uv i u v
          + (e2RhsCand U Uv i u v - e2RhsF F i u v)| := by rw [hid]
    _ ≤ |e2VolterraRes U Uv i u v|
          + |e2RhsCand U Uv i u v - e2RhsF F i u v| := abs_add_le _ _
    _ ≤ |e2VolterraRes U Uv i u v| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        add_le_add_left (e2_rhs_cand_le_on hB hEqs hu hv i) _

/-- B2: |Duδ_i(u,v)| ≤ ∫₀^v (|D_i(u,s)| + L23·W(u,s)) ds の
    `WedgeEqsOn` 版。可積分性の段は区間上の一致 (`ContinuousOn.congr`)
    で Duv 切片を e2RhsF 切片に結ぶ。 -/
theorem e2_volterra_b2_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hU0 : ∀ i u, U i u 0 = e2CapData i u)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaU F U i u v|
        ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
  intro i u hu v hv
  have hv0 : (0:ℝ) ≤ v := hv.1
  have hg0 : (fun s => e2VolterraDeltaU F U i u s) 0 = 0 :=
    e2_volterra_deltaU_cap hData hU0 i u
  have hder : ∀ s ∈ uIcc (0:ℝ) v, HasDerivAt (fun s' => e2VolterraDeltaU F U i u s')
      (Uv i u s - CFT.Wedge.Duv (e2Fields F i) u s) s := by
    intro s hs
    rw [Set.uIcc_of_le hv0] at hs
    exact e2_volterra_deltaU_hasDerivAt_v hC2 hComm i u s
  have hint : IntervalIntegrable
      (fun s => Uv i u s - CFT.Wedge.Duv (e2Fields F i) u s) volume 0 v := by
    have hUv : IntervalIntegrable (fun s => Uv i u s) volume 0 v :=
      ((((hC2 i).cont_v.comp (continuous_const.prod_mk continuous_id)).continuousOn).mono
        (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0
    have hDuv : IntervalIntegrable (fun s => CFT.Wedge.Duv (e2Fields F i) u s)
        volume 0 v := by
      have hcont : ContinuousOn (fun s => CFT.Wedge.Duv (e2Fields F i) u s)
          (Icc (0:ℝ) v) := by
        have hbase := (e2_rhsF_v_continuousOn hreg hu i).mono
          (Set.Icc_subset_Icc le_rfl hv.2)
        apply hbase.congr
        intro s hs
        exact e2_volterra_duv_eq_rhsF_on hEqs hu
          ⟨hs.1, le_trans hs.2 hv.2⟩ i
      exact hcont.intervalIntegrable_of_Icc hv0
    exact hUv.sub hDuv
  have hftc := e2_volterra_ftc_u hv0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun s => |e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
        (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) volume 0 v := by
    apply IntervalIntegrable.add
    · have hDc : ContinuousOn (fun s => e2VolterraRes U Uv i u s) (Icc (0:ℝ) b) :=
        (e2_volterra_res_contOn hreg hC2 hR hOm i).comp
          ((continuous_const.prod_mk continuous_id).continuousOn)
          (fun s hs => ⟨hu, hs⟩)
      exact ((hDc.abs.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0)
    · apply IntervalIntegrable.const_mul
      exact ((e2_volterra_W_continuousOn_v hreg hC1 hC2 hR hOm hu).mono
        (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0
  have hle : ∫ s in (0:ℝ)..v, |Uv i u s - CFT.Wedge.Duv (e2Fields F i) u s|
      ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
    apply intervalIntegral.integral_mono_on hv0 hint.abs hWint
    intro s hs
    have hsIcc : s ∈ Icc (0:ℝ) b := ⟨hs.1, le_trans hs.2 hv.2⟩
    exact e2_volterra_duv_sub_le_on hB hEqs i u hu s hsIcc
  exact le_trans hftc hle

/-- B3: |Dvδ_i(u,v)| ≤ ∫₀^u (|D_i(t,v)| + L23·W(t,v)) dt の
    `WedgeEqsOn` 版。可積分性の段は B2 と同じく区間上の一致による。 -/
theorem e2_volterra_b3_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaV F U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, (|e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) := by
  intro i u hu v hv
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraDeltaV F U Uv i t v) 0 = 0 :=
    e2_volterra_deltaV_neck hData i v
  have hder : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt (fun t' => e2VolterraDeltaV F U Uv i t' v)
      (Uv i t v - CFT.Wedge.Duv (e2Fields F i) t v) t := by
    intro t ht
    rw [Set.uIcc_of_le hu0] at ht
    exact e2_volterra_deltaV_hasDerivAt_u hC2 hDv i t v
  have hint : IntervalIntegrable
      (fun t => Uv i t v - CFT.Wedge.Duv (e2Fields F i) t v) volume 0 u := by
    have hUv : IntervalIntegrable (fun t => Uv i t v) volume 0 u :=
      ((((hC2 i).cont_v.comp (continuous_id.prod_mk continuous_const)).continuousOn).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
    have hDuv : IntervalIntegrable (fun t => CFT.Wedge.Duv (e2Fields F i) t v)
        volume 0 u := by
      have hcont : ContinuousOn (fun t => CFT.Wedge.Duv (e2Fields F i) t v)
          (Icc (0:ℝ) u) := by
        have hbase := (e2_rhsF_u_continuousOn hreg hv i).mono
          (Set.Icc_subset_Icc le_rfl hu.2)
        apply hbase.congr
        intro t ht
        exact e2_volterra_duv_eq_rhsF_on hEqs
          ⟨ht.1, le_trans ht.2 hu.2⟩ hv i
      exact hcont.intervalIntegrable_of_Icc hu0
    exact hUv.sub hDuv
  have hftc := e2_volterra_ftc_u hu0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun t => |e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
        (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u := by
    apply IntervalIntegrable.add
    · have hDc : ContinuousOn (fun t => e2VolterraRes U Uv i t v) (Icc (0:ℝ) a) :=
        (e2_volterra_res_contOn hreg hC2 hR hOm i).comp
          ((continuous_id.prod_mk continuous_const).continuousOn)
          (fun t ht => ⟨ht, hv⟩)
      exact ((hDc.abs.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0)
    · apply IntervalIntegrable.const_mul
      exact ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hle : ∫ t in (0:ℝ)..u, |Uv i t v - CFT.Wedge.Duv (e2Fields F i) t v|
      ≤ ∫ t in (0:ℝ)..u, (|e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) := by
    apply intervalIntegral.integral_mono_on hu0 hint.abs hWint
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hu.2⟩
    exact e2_volterra_duv_sub_le_on hB hEqs i t htIcc v hv
  exact le_trans hftc hle

/-- 残差 D_Om の u 微分の絶対値の評価 |Du D_Om| ≤ L2·W の
    `WedgeEqsOn` 版。ruv の差は `e2_ruv_diff_le_on` で抑える。 -/
theorem e2_resOm_deriv_abs_le_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2ResOmDerivExpr F U Uu Uv u v|
      ≤ e2LB2 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hmFr, hmFOm, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm,
    hDuvr, hCand, hmCr, hmCOm, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  set W := e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
    (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) with hWdef
  have hWnn : 0 ≤ W u v := e2VolterraW_nonneg u v
  have hCr : |e2IntCand U 0 u v| ≤ M := hCand 0
  have hCW : |e2IntCand U 1 u v| ≤ M := hCand 1
  have hCOm : |e2IntCand U 2 u v| ≤ M := hCand 2
  have hδ0 : |e2VolterraDelta F U 0 u v| ≤ W u v := (e2_volterraW_ge_component 0 u v).1
  have hδ1 : |e2VolterraDelta F U 1 u v| ≤ W u v := (e2_volterraW_ge_component 1 u v).1
  have hδ2 : |e2VolterraDelta F U 2 u v| ≤ W u v := (e2_volterraW_ge_component 2 u v).1
  have hdu2 : |e2VolterraDeltaU F U 2 u v| ≤ W u v :=
    (e2_volterraW_ge_component 2 u v).2.1
  have hdv2 : |e2VolterraDeltaV F U Uv 2 u v| ≤ W u v :=
    (e2_volterraW_ge_component 2 u v).2.2.1
  have hd0 : |F.r u v - e2IntCand U 0 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 0 u v = e2IntCand U 0 u v - F.r u v :=
      congrFun (congrFun (e2VolterraDelta_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ0
  have hd1 : |F.W u v - e2IntCand U 1 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 1 u v = e2IntCand U 1 u v - F.W u v :=
      congrFun (congrFun (e2VolterraDelta_one F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ1
  have hd2 : |F.Om u v - e2IntCand U 2 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 2 u v = e2IntCand U 2 u v - F.Om u v :=
      congrFun (congrFun (e2VolterraDelta_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ2
  have hdu2' : |CFT.Wedge.Du F.Om u v - U 2 u v| ≤ W u v := by
    have h : e2VolterraDeltaU F U 2 u v = U 2 u v - CFT.Wedge.Du F.Om u v :=
      congrFun (congrFun (e2VolterraDeltaU_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hdu2
  have hdv2' : |CFT.Wedge.Dv F.Om u v - e2IntCandV Uv 2 u v| ≤ W u v := by
    have h : e2VolterraDeltaV F U Uv 2 u v
        = e2IntCandV Uv 2 u v - CFT.Wedge.Dv F.Om u v :=
      congrFun (congrFun (e2VolterraDeltaV_two F U Uv) u) v
    rw [abs_sub_comm, ← h]
    exact hdv2
  have hRuv : |CFT.Wedge.Duv F.r u v - Uv 0 u v| ≤ e2KRuv M m * W u v :=
    e2_ruv_diff_le_on ⟨hm, hM, hb⟩ hEqs hu hv
  have hrow0 : (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
        + e2DiffCoeffB F 0 j u v * Uu j u v
        + e2DiffCoeffC F 0 j u v * Uv j u v)) = Uuv 0 u v := by
    rw [hSys 0 u hu v hv]
    rfl
  have hrow0abs : |(∑ j, (e2DiffCoeffA F 0 j u v * U j u v
        + e2DiffCoeffB F 0 j u v * Uu j u v
        + e2DiffCoeffC F 0 j u v * Uv j u v))| ≤ M := by
    rw [hrow0]
    exact hUuv 0
  have hOmOm : |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
        - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
          (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)|
      ≤ ((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
          + M / m ^ 2 + (2 / m) * e2KRuv M m
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
          + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v := by
    have h := e2_coeff_Om_Om_lip hm hM hmFOm hmCOm hFOm hCOm hmFr hmCr hFr hCr
      hDuOm (hU 2) hDvOm (hCandV 2) hDuvr (hUv 0) hFW hCW
    calc |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
            (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
            (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)|
        ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4)
            * |F.Om u v - e2IntCand U 2 u v|
          + (M / m ^ 2) * |CFT.Wedge.Du F.Om u v - U 2 u v|
          + (M / m ^ 2) * |CFT.Wedge.Dv F.Om u v - e2IntCandV Uv 2 u v|
          + (2 / m) * |CFT.Wedge.Duv F.r u v - Uv 0 u v|
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
            * |F.r u v - e2IntCand U 0 u v|
          + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4)
            * |F.W u v - e2IntCand U 1 u v| := h
      _ ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) * W u v
          + (M / m ^ 2) * W u v + (M / m ^ 2) * W u v
          + (2 / m) * (e2KRuv M m * W u v)
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * W u v
          + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v := by
          apply add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hdu2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hdv2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hRuv (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = ((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
          + M / m ^ 2 + (2 / m) * e2KRuv M m
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
          + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v := by ring
  have hOmW : |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
        - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (e2IntCand U 0 u v)|
      ≤ (8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
          + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v := by
    have h := e2_coeff_Om_W_lip hm hM hmFr hmCr hFr hCr hFOm hCOm hFW hCW
    calc |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)|
        ≤ (8 * M * (M + M ^ 3) / m ^ 4) * |F.Om u v - e2IntCand U 2 u v|
          + (4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4)
            * |F.W u v - e2IntCand U 1 u v|
          + (16 * M ^ 5 * (M + M ^ 3) / m ^ 8)
            * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (8 * M * (M + M ^ 3) / m ^ 4) * W u v
          + (4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v
          + (16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
          + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v := by ring
  have hOmr : |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
        - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
          (e2IntCand U 1 u v)|
      ≤ ((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
          + (2 * M / m ^ 2) * e2KRuv M m
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
          + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v := by
    have h := e2_coeff_Om_r_lip hm hM hmFOm hmCOm hFOm hCOm hmFr hmCr hFr hCr
      hDuvr (hUv 0) hFW hCW
    calc |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
              (e2IntCand U 1 u v)|
        ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
            * |F.Om u v - e2IntCand U 2 u v|
          + (2 * M / m ^ 2) * |CFT.Wedge.Duv F.r u v - Uv 0 u v|
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
            * |F.r u v - e2IntCand U 0 u v|
          + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5)
            * |F.W u v - e2IntCand U 1 u v| := h
      _ ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * W u v
          + (2 * M / m ^ 2) * (e2KRuv M m * W u v)
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * W u v
          + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v := by
          apply add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hRuv (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = ((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
          + (2 * M / m ^ 2) * e2KRuv M m
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
          + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v := by ring
  have hOmOu : |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
        - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)|
      ≤ (1 / m + M / m ^ 2) * W u v := by
    have h := e2_coeff_Om_Ou_lip hm hM hmFOm hmCOm hFOm hCOm hDvOm (hCandV 2)
    calc |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
            - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)|
        ≤ (1 / m) * |CFT.Wedge.Dv F.Om u v - e2IntCandV Uv 2 u v|
          + (M / m ^ 2) * |F.Om u v - e2IntCand U 2 u v| := h
      _ ≤ (1 / m) * W u v + (M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hdv2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = (1 / m + M / m ^ 2) * W u v := by ring
  have hOmOv : |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
        - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)|
      ≤ (1 / m + M / m ^ 2) * W u v := by
    have h := e2_coeff_Om_Ov_lip hm hM hmFOm hmCOm hFOm hCOm hDuOm (hU 2)
    calc |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
            - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)|
        ≤ (1 / m) * |CFT.Wedge.Du F.Om u v - U 2 u v|
          + (M / m ^ 2) * |F.Om u v - e2IntCand U 2 u v| := h
      _ ≤ (1 / m) * W u v + (M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hdu2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = (1 / m + M / m ^ 2) * W u v := by ring
  have hOmruv : |e2CoeffOm_ruv (F.Om u v) (F.r u v)
        - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
      ≤ (2 / m + 2 * M / m ^ 2) * W u v := by
    have h := e2_coeff_Om_ruv_lip hm hM hmFr hmCr hFr hCr hFOm hCOm
    calc |e2CoeffOm_ruv (F.Om u v) (F.r u v)
            - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
        ≤ (2 / m) * |F.Om u v - e2IntCand U 2 u v|
          + (2 * M / m ^ 2) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (2 / m) * W u v + (2 * M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (2 / m + 2 * M / m ^ 2) * W u v := by ring
  unfold e2ResOmDerivExpr
  calc |(e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
        - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
          (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)) * U 2 u v
        + (e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
          - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (e2IntCand U 0 u v)) * U 1 u v
        + (e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
            (e2IntCand U 1 u v)) * U 0 u v
        + (e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
          - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)) * Uu 2 u v
        + (e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
          - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)) * Uv 2 u v
        + (e2CoeffOm_ruv (F.Om u v) (F.r u v)
          - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v))
          * (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
            + e2DiffCoeffB F 0 j u v * Uu j u v
            + e2DiffCoeffC F 0 j u v * Uv j u v))|
      ≤ |(e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
            (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
            (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)) * U 2 u v|
        + |(e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)) * U 1 u v|
        + |(e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
              (e2IntCand U 1 u v)) * U 0 u v|
        + |(e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
            - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)) * Uu 2 u v|
        + |(e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
            - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)) * Uv 2 u v|
        + |(e2CoeffOm_ruv (F.Om u v) (F.r u v)
            - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v))
            * (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
              + e2DiffCoeffB F 0 j u v * Uu j u v
              + e2DiffCoeffC F 0 j u v * Uv j u v))| := e2_abs_sum6
    _ = |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
            (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
            (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)| * |U 2 u v|
        + |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)| * |U 1 u v|
        + |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
              (e2IntCand U 1 u v)| * |U 0 u v|
        + |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
            - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)| * |Uu 2 u v|
        + |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
            - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)| * |Uv 2 u v|
        + |e2CoeffOm_ruv (F.Om u v) (F.r u v)
            - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
          * |(∑ j, (e2DiffCoeffA F 0 j u v * U j u v
            + e2DiffCoeffB F 0 j u v * Uu j u v
            + e2DiffCoeffC F 0 j u v * Uv j u v))| := by
        simp only [abs_mul]
    _ ≤ (((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
            + M / m ^ 2 + (2 / m) * e2KRuv M m
            + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
            + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v) * M
        + ((8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
            + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v) * M
        + (((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
            + (2 * M / m ^ 2) * e2KRuv M m
            + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
            + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v) * M
        + ((1 / m + M / m ^ 2) * W u v) * M
        + ((1 / m + M / m ^ 2) * W u v) * M
        + ((2 / m + 2 * M / m ^ 2) * W u v) * M := by
        have hK1nn : (0:ℝ) ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
            + M / m ^ 2 + (2 / m) * e2KRuv M m
            + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
            + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4 := by
          have hA : (0:ℝ) ≤ 2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4 := by
            positivity
          have hB : (0:ℝ) ≤ M / m ^ 2 := by positivity
          have hD : (0:ℝ) ≤ (2 / m) * e2KRuv M m :=
            mul_nonneg (by positivity) (e2KRuv_nonneg M m hm hM)
          have hE : (0:ℝ) ≤ 2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8 := by
            positivity
          have hF : (0:ℝ) ≤ 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4 := by positivity
          exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hA hB) hB) hD) hE) hF
        have hK3nn : (0:ℝ) ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
            + (2 * M / m ^ 2) * e2KRuv M m
            + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
            + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5 := by
          have hA : (0:ℝ) ≤ 2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5 := by
            positivity
          have hD : (0:ℝ) ≤ (2 * M / m ^ 2) * e2KRuv M m :=
            mul_nonneg (by positivity) (e2KRuv_nonneg M m hm hM)
          have hE : (0:ℝ) ≤ 4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10 := by
            positivity
          have hF : (0:ℝ) ≤ 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5 := by positivity
          exact add_nonneg (add_nonneg (add_nonneg hA hD) hE) hF
        have b1 : |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
              (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
              (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)| * |U 2 u v|
            ≤ (((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
              + M / m ^ 2 + (2 / m) * e2KRuv M m
              + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
              + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v) * M :=
          mul_le_mul hOmOm (hU 2) (abs_nonneg _)
            (mul_nonneg hK1nn hWnn)
        have b2 : |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
              - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
                (e2IntCand U 0 u v)| * |U 1 u v|
            ≤ ((8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
              + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v) * M :=
          mul_le_mul hOmW (hU 1) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b3 : |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
              - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
                (e2IntCand U 1 u v)| * |U 0 u v|
            ≤ (((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
              + (2 * M / m ^ 2) * e2KRuv M m
              + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
              + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v) * M :=
          mul_le_mul hOmr (hU 0) (abs_nonneg _)
            (mul_nonneg hK3nn hWnn)
        have b4 : |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
              - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)| * |Uu 2 u v|
            ≤ ((1 / m + M / m ^ 2) * W u v) * M :=
          mul_le_mul hOmOu (hUu 2) (abs_nonneg _)
            (mul_nonneg (add_nonneg (one_div_nonneg.mpr (le_of_lt hm))
              (div_nonneg hM (pow_nonneg (le_of_lt hm) 2))) hWnn)
        have b5 : |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
              - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)| * |Uv 2 u v|
            ≤ ((1 / m + M / m ^ 2) * W u v) * M :=
          mul_le_mul hOmOv (hUv 2) (abs_nonneg _)
            (mul_nonneg (add_nonneg (one_div_nonneg.mpr (le_of_lt hm))
              (div_nonneg hM (pow_nonneg (le_of_lt hm) 2))) hWnn)
        have b6 : |e2CoeffOm_ruv (F.Om u v) (F.r u v)
              - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
            * |(∑ j, (e2DiffCoeffA F 0 j u v * U j u v
              + e2DiffCoeffB F 0 j u v * Uu j u v
              + e2DiffCoeffC F 0 j u v * Uv j u v))|
            ≤ ((2 / m + 2 * M / m ^ 2) * W u v) * M :=
          mul_le_mul hOmruv hrow0abs (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6
    _ = e2LB2 M m * W u v := by
        unfold e2LB2
        ring

/-- 行 2 の B4 評価: |D_Ω| ≤ ∫₀ᵘ L4·W の `WedgeEqsOn` 版。
    `hNeck` (首で D = 0) は仮説のまま。 -/
theorem e2_volterra_b4_Om_on {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hNeck : ∀ v ∈ Icc (0:ℝ) b, ∀ i, e2VolterraRes U Uv i 0 v = 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2VolterraRes U Uv 2 u v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraRes U Uv 2 t v) 0 = 0 := hNeck v hv 2
  have hder : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt (fun t' => e2VolterraRes U Uv 2 t' v)
      (e2ResOmDerivExpr F U Uu Uv t v) t := by
    intro t ht
    rw [Set.uIcc_of_le hu0] at ht
    exact e2_volterra_resOm_hasDerivAt_u hC2 hSys ⟨ht.1, le_trans ht.2 hu.2⟩ hv
      (hR t ⟨ht.1, le_trans ht.2 hu.2⟩ v hv)
      (hOm t ⟨ht.1, le_trans ht.2 hu.2⟩ v hv)
  have hint : IntervalIntegrable (fun t => e2ResOmDerivExpr F U Uu Uv t v)
      volume 0 u :=
    ((e2_resOm_deriv_expr_continuousOn hreg hC2 hv hR hOm).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hintAbs : IntervalIntegrable (fun t => |e2ResOmDerivExpr F U Uu Uv t v|)
      volume 0 u :=
    hint.abs
  have hftc := e2_volterra_ftc_u hu0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun t => e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
        (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
        (e2VolterraRes U Uv) t v) volume 0 u := by
    apply IntervalIntegrable.const_mul
    exact ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hle : ∫ t in (0:ℝ)..u, |e2ResOmDerivExpr F U Uu Uv t v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
    apply intervalIntegral.integral_mono_on hu0 hintAbs hWint
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hu.2⟩
    calc |e2ResOmDerivExpr F U Uu Uv t v|
        ≤ e2LB2 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          e2_resOm_deriv_abs_le_on hB hEqs hSys htIcc hv
      _ ≤ e2LB4 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          mul_le_mul_of_nonneg_right (e2LB2_le_LB4 M m hB.1 hB.2.1) (e2VolterraW_nonneg t v)
  exact le_trans hftc hle

end CFT.E2
