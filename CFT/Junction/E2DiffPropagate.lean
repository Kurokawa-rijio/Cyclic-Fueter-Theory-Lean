import CFT.Junction.E2DiffIntCand
import CFT.Junction.E2DiffRayDataC1

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第1部 (E2-2c-16b-1) (2026-11-23 日中):
  候補が元の (非線形) 発展方程式を満たすこと (方程式の伝播) のうち、
  残差の定義と首の光線 (u = 0) 上での消滅。

  16b の細分:
  - 16b-1 [この段]: 残差 D_r・D_W・D_Om の定義と、首の光線 u = 0 上での
    消滅 D(0, v) = 0 (三成分とも)。
  - 16b-2 [次回以降]: 残差の u 微分の公式。Du D_r は微分した系の行 0
    (F での偏微分) と候補での鎖則 (候補での偏微分) の差で、係数差の形
    (F での偏微分 − 候補での偏微分)·(U, Uu, Uv) になる。
    sympy で照合済み (/tmp/e2_2c16b_check.py: 偏微分 14 件、
    Du D_r の係数差の形を記号的・数値的に確認)。
  - 16b-3 [次回以降]: 残差と差分 δ := 候補 − F の連立 Volterra 系に
    よる一意性 (D ≡ 0 かつ δ ≡ 0)。注意: Du D は残差だけの斉次方程式
    にはならない。係数差は (δ, Du δ, Dv δ) の線形結合 (+ 二次項) で
    あるため、伝播は残差単独の ODE ではなく (δ, D) の連立系として
    扱う必要がある。これが 16b の残る核心である。
  - 16b-4 [次回以降]: 組立て (候補が WedgeEvolutionEqs を満たすこと)。

  残差の定義 (候補の混合微分は 16a の C2Data により Uv i):
      D_r  := Uv 0 − rhsR(Õ, W̃, p, R̃_v, R̃),
      D_W  := Uv 1 − rhsW(Õ, W̃, R̃),
      D_Om := Uv 2 − rhsOm(Õ, s, Õ_v, Uv 0, R̃, W̃).
  首の光線では候補は首データそのもの (r = 1、W = 0、Om = neckOm) で、
  U 0 ≡ 0、U 1 ≡ 1/√2 (定数なので Uv は 0)、U 2 の v 微分は 2c-7 の
  ODE の右辺 (neckOm′/neckOm)·s − neckOm² である。rhs の首での値は
  rhsR = 0、rhsW = 0、rhsOm = s·neckOm′/neckOm − neckOm²
  (sympy で照合済み) なので、三成分とも D(0, v) = 0 になる。

  仮定について: 首データの C¹ 性は 2c-14/15 と同じく hSo・hCommOm を
  仮定として明示する (Om 成分のみ要る)。r・W 成分は hEv・hSo・hCommOm
  を要しない。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 残差 (r 方程式): 候補の混合微分 Uv 0 と rhsR (候補の値) の差。 -/
noncomputable def e2ResR (U Uv : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  Uv 0 u v - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
    (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)

/-- 残差 (W 方程式)。 -/
noncomputable def e2ResW (U Uv : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  Uv 1 u v - CFT.Wedge.rhsW (e2IntCand U 2 u v) (e2IntCand U 1 u v)
    (e2IntCand U 0 u v)

/-- 残差 (Om 方程式)。ruv スロットは候補の混合微分 Uv 0。 -/
noncomputable def e2ResOm (U Uv : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  Uv 2 u v - CFT.Wedge.rhsOm (e2IntCand U 2 u v) (U 2 u v)
    (e2IntCandV Uv 2 u v) (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)

/-- primU は u = 0 で 0。 -/
theorem e2_primU_zero (f : ℝ → ℝ → ℝ) (v : ℝ) :
    CFT.Goursat.primU f 0 v = 0 := by
  show ∫ t in (0:ℝ)..(0:ℝ), f t v = 0
  exact intervalIntegral.integral_same

/-- 候補の v 微分 (r 成分) は首の光線上で 0。 -/
theorem e2_intCandV_zero_neck (Uv : Fin 3 → ℝ → ℝ → ℝ) (v : ℝ) :
    e2IntCandV Uv 0 0 v = 0 := by
  simp only [e2IntCandV_zero]
  exact e2_primU_zero _ v

/-- 候補の v 微分 (Om 成分) は首の光線上で deriv neckOm。 -/
theorem e2_intCandV_two_neck (Uv : Fin 3 → ℝ → ℝ → ℝ) (v : ℝ) :
    e2IntCandV Uv 2 0 v = deriv CFT.Wedge.neckOm v := by
  simp only [e2IntCandV_two, e2_primU_zero, add_zero]

/-- Uv 0 は首の光線上で 0 (U 0 は首の光線上で恒等的に 0)。 -/
theorem e2_uv_zero_neck {F : CFT.Wedge.WedgeFields}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    Uv 0 0 v = 0 := by
  have h1 : deriv (fun s => U 0 0 s) v = Uv 0 0 v := ((hC2 0).deriv_v 0 v).deriv
  have hfun : (fun s => U 0 0 s) = fun _ => (0 : ℝ) := by
    funext s
    rw [hV0 0 s, e2NeckData_zero]
  have h2 : deriv (fun s => U 0 0 s) v = 0 := by
    rw [hfun]
    exact deriv_const v (0 : ℝ)
  rw [h2] at h1
  exact h1.symm

/-- Uv 1 は首の光線上で 0 (U 1 は首の光線上で恒等的に 1/√2)。 -/
theorem e2_uv_one_neck {F : CFT.Wedge.WedgeFields}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    Uv 1 0 v = 0 := by
  have h1 : deriv (fun s => U 1 0 s) v = Uv 1 0 v := ((hC2 1).deriv_v 0 v).deriv
  have hfun : (fun s => U 1 0 s) = fun _ => (1 / Real.sqrt 2 : ℝ) := by
    funext s
    rw [hV0 1 s, e2NeckData_one]
  have h2 : deriv (fun s => U 1 0 s) v = 0 := by
    rw [hfun]
    exact deriv_const v (1 / Real.sqrt 2 : ℝ)
  rw [h2] at h1
  exact h1.symm

/-- Uv 2 は首の光線上で 2c-7 の ODE の右辺 (e2NeckData' F 2 v)。 -/
theorem e2_uv_two_neck {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    Uv 2 0 v = e2NeckData' F 2 v := by
  have h1 : deriv (fun s => U 2 0 s) v = Uv 2 0 v := ((hC2 2).deriv_v 0 v).deriv
  have hfun : (fun s => U 2 0 s) = e2NeckData F 2 := funext fun s => hV0 2 s
  have h2 : deriv (e2NeckData F 2) v = e2NeckData' F 2 v :=
    (e2_neck_data_hasDerivAt hEv hData hSo hCommOm 2 v).deriv
  rw [hfun] at h1
  rw [h2] at h1
  exact h1.symm

/-- 残差 D_r は首の光線上で 0。 -/
theorem e2_res_neck_r {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    e2ResR U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck hData v
  have hU0 : U 0 0 v = 0 := by rw [hV0 0 v, e2NeckData_zero]
  have huv : Uv 0 0 v = 0 := e2_uv_zero_neck hC2 hV0 v
  have hrv : e2IntCandV Uv 0 0 v = 0 := e2_intCandV_zero_neck Uv v
  have hd := hData.2 v
  unfold e2ResR
  rw [huv, hneck.2.2, hneck.2.1, hU0, hrv, hneck.1, hd.2.1, hd.2.2, hd.1]
  simp [CFT.Wedge.rhsR]

/-- 残差 D_W は首の光線上で 0。 -/
theorem e2_res_neck_W {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    e2ResW U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck hData v
  have huv : Uv 1 0 v = 0 := e2_uv_one_neck hC2 hV0 v
  have hd := hData.2 v
  unfold e2ResW
  rw [huv, hneck.2.2, hneck.2.1, hneck.1, hd.2.1, hd.2.2, hd.1]
  simp [CFT.Wedge.rhsW]

/-- 残差 D_Om は首の光線上で 0。 -/
theorem e2_res_neck_Om {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    e2ResOm U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck hData v
  have huv2 : Uv 2 0 v = e2NeckData' F 2 v :=
    e2_uv_two_neck hEv hData hSo hCommOm hC2 hV0 v
  have huv0 : Uv 0 0 v = 0 := e2_uv_zero_neck hC2 hV0 v
  have hOv : e2IntCandV Uv 2 0 v = deriv CFT.Wedge.neckOm v :=
    e2_intCandV_two_neck Uv v
  have hU2 : U 2 0 v = CFT.Wedge.Du F.Om 0 v := by
    rw [hV0 2 v, e2NeckData_two]
  have hd := hData.2 v
  unfold e2ResOm
  rw [huv2, hU2, hOv, huv0, hneck.2.2, hneck.1, hneck.2.1,
    hd.2.1, hd.2.2, hd.1, e2NeckData'_two]
  simp only [CFT.Wedge.rhsOm]
  ring

/-- まとめ: 三つの残差はすべて首の光線上で 0。 -/
theorem e2_res_neck {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    e2ResR U Uv 0 v = 0 ∧ e2ResW U Uv 0 v = 0 ∧ e2ResOm U Uv 0 v = 0 :=
  ⟨e2_res_neck_r hData hC2 hV0 v, e2_res_neck_W hData hC2 hV0 v,
    e2_res_neck_Om hEv hData hSo hCommOm hC2 hV0 v⟩

end CFT.E2
