import CFT.Junction.E2DiffSystemRect
import CFT.Junction.E2DiffRayDataC1
import CFT.Junction.E2DiffSystemUniqueness

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第15段 (E2-2c-15) (2026-11-23 日中): 微分した系の解の存在と
  一意性 (光線データへの特殊化)。

  2c-13 の `e2_diff_system_exists_rect` は特性データを一般の仮定として
  置き、2c-14 の `e2_diff_ray_data_c1` は 2c-7 の光線データがその仮定を
  満たすことを示した。この段では両者を組み合わせ、光線データをもつ
  微分した系の混合 C² 解の存在を閉じる。さらに 2c-8 の抽象一意性を
  実効係数に適用し、同じ光線データをもつ解の一意性も閉じる。

  (a) 存在: `e2_diff_system_exists_ray_data` — 2c-13 に 2c-14 の
      五つの仮定を渡すだけの組立て。
  (b) 一意性: `e2_diff_ray_solution_unique` — 2c-8 の抽象形に実効係数
      A'・B'・C' を入れ、bound は (1+K)*M (2c-10b の実効 bound を
      長方形上で使う)。C2Data は GlobalC2.toC2Data から。
  (c) まとめ: `e2_diff_ray_solution_unique_data` — 光線データを共有する
      二つの混合 C² 解は長方形の上で一致する。すなわち微分した系の解は
      存在 (a) のものに限る。

  仮定について (正直に記録する): 首光線側の C¹ 性は 2c-14 と同じく
  hRu・hQu・hSo・hComm_r・hCommW・hCommOm を仮定として明示する。
  すなわちこの段で得られるのは「背景場の正則性 + 光線上の横断微分の
  C¹ 性・交換」のもとでの、微分した系の解の存在と一意性である。
  実際の 1 階微分 (Du r, Du W, Du Om) との同一視は次の段に残る。
  C² 性そのものの導出も残る。

  数値・代数の照合: この段は組立てのみで、新しい代数はない。
  光線データの角での値 (0, 1/√2, 0) と微分 (-1, 0) は 2c-14 で
  sympy 照合済みで、この段でも再確認した (/tmp/e2_2c15_check.py:
  p(0) = 0、q(0) = √2/2、p'(0) = -1、q'(0) = 0、首側 s'(0) = -1)。
  実効 bound (1+K)*M は 2c-10 で sympy 照合済み (乱数 200 例でも再確認)。
  フロートの桁は証明に使わず、Lean の定理が本体。
  残り: 適用と同一視による C² 性の導出、内部での D̃ < 0 の符号の
  解析的な証明。
-/

open Real Set

namespace CFT.E2

/-- (a) 光線データをもつ微分した系の解の存在: 2c-13 に 2c-14 の
    データを渡す。 -/
theorem e2_diff_system_exists_ray_data {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreg : E2BackgroundReg F)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm_r : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v) :
    ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i u, U i u 0 = e2CapData i u)
      ∧ (∀ i v, U i 0 v = e2NeckData F i v)
      ∧ ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
          (fun j => Uv j u v) := by
  obtain ⟨hφ, hψ, hφc, hψc, h00⟩ :=
    e2_diff_ray_data_c1 hEv hData hRu hComm_r hQu hCommW hSo hCommOm
  exact e2_diff_system_exists_rect ha hb hreg e2CapData (e2NeckData F)
    e2CapData' (e2NeckData' F) hφ hψ hφc hψc h00

/-- (b) 同じ系・同じ特性データをもつ二つの混合 C² 解は一致する
    (実効係数版の一意性)。 -/
theorem e2_diff_ray_solution_unique {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv U' Uu' Uv' Uuv' : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hC2' : ∀ i, CFT.Goursat.GlobalC2 (U' i) (Uu' i) (Uv' i) (Uuv' i))
    (hsys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hsys' : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv' i u v = e2DiffRHSof F i u v (fun j => U' j u v) (fun j => Uu' j u v)
        (fun j => Uv' j u v))
    (hu0 : ∀ i u, U i u 0 = U' i u 0)
    (hv0 : ∀ i v, U i 0 v = U' i 0 v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, U i u v = U' i u v := by
  obtain ⟨M, hM, hbound⟩ := e2_diff_coeff_rect_bound ha hb hreg
  obtain ⟨K, hK, hfac⟩ := e2_diff_factor_rect_bound ha hb hreg
  have hMeff : 0 ≤ (1 + K) * M := mul_nonneg (by linarith) hM
  have hbeff : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ (1 + K) * M
        ∧ |e2DiffEffB F i j u v| ≤ (1 + K) * M
        ∧ |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
    intro i j u hu v hv
    exact e2_diff_eff_bound_at hM hK (fun i' j' => hbound i' j' u hu v hv)
      (hfac u hu v hv) i j
  apply e2_diff_system_uniqueness hMeff hbeff
    (fun i => (hC2 i).toC2Data a b) (fun i => (hC2' i).toC2Data a b)
  · intro i u hu v hv
    rw [hsys i u hu v hv]
    rfl
  · intro i u hu v hv
    rw [hsys' i u hu v hv]
    rfl
  · intro i u hu
    exact hu0 i u
  · intro i v hv
    exact hv0 i v

/-- (c) まとめ: 光線データを共有する二つの混合 C² 解は長方形の上で
    一致する。すなわち微分した系の解は存在 (a) のものに限る。 -/
theorem e2_diff_ray_solution_unique_data {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv U' Uu' Uv' Uuv' : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hC2' : ∀ i, CFT.Goursat.GlobalC2 (U' i) (Uu' i) (Uv' i) (Uuv' i))
    (hsys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hsys' : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv' i u v = e2DiffRHSof F i u v (fun j => U' j u v) (fun j => Uu' j u v)
        (fun j => Uv' j u v))
    (hU0 : ∀ i u, U i u 0 = e2CapData i u)
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v)
    (hU0' : ∀ i u, U' i u 0 = e2CapData i u)
    (hV0' : ∀ i v, U' i 0 v = e2NeckData F i v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, U i u v = U' i u v := by
  apply e2_diff_ray_solution_unique ha hb hreg hC2 hC2' hsys hsys'
  · intro i u
    exact (hU0 i u).trans (hU0' i u).symm
  · intro i v
    exact (hV0 i v).trans (hV0' i v).symm

end CFT.E2
