import CFT.Junction.E2DiffRaySolution
import CFT.Junction.E2DiffRayData
import CFT.Junction.E2RayODE
import CFT.Foundations.GoursatExistence
import CFT.Spherical.WedgeExistence

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (a) (E2-2c-16a) (2026-11-23 日中): 積分による候補関数の構成。

  2c-15 までで、微分した線形 Goursat 系の混合 C² 解 U (成分は (p, q, s) の
  候補) が、光線データ (e2CapData / e2NeckData F) をもって存在し一意で
  あることが閉じた。残るのは実際の 1 階微分 (Du r, Du W, Du Om) との
  同一視による C² 性そのものの導出である。この段ではその第一歩として、
  U から積分で候補関数 (r̃, W̃, Õm) を構成し、混合 C² 正則性と両光線
  上での F との一致を示す。

  構成 (首の光線 u = 0 から u 方向に積分する):
      r̃(u,v) = 1 + ∫₀^u U 0 t v dt,
      W̃(u,v) = ∫₀^u U 1 t v dt,
      Õm(u,v) = neckOm v + ∫₀^u U 2 t v dt.
  v = 0 の光線から積分する形では D_u 候補が U にならない (積分の中身が
  Uv と Uuv でずれる) ため、この向きが正しい。首の光線上の値は明示形
  (r = 1、W = 0、Om = neckOm) を使う。

  主な内容:
  (a) U の v 方向の基本定理と primU の分割
      (primU (U i) u v = ∫₀^u U i t 0 dt + primUV (Uv i) u v)。
      分割の第一項は v に依らない (u 0 の形で書く) ため、v 微分は
      primUV_deriv_v だけで取れる。
  (b) 候補関数の微分: D_u 候補 = U i、D_v 候補 = e2IntCandV Uv i、
      混合微分は両順序とも Uv i (Uuv i ではないことに注意)。
      すなわち候補の C2Data は (候補, U, e2IntCandV, Uv) の四つ組である。
  (c) 両光線上の一致: u = 0 では首のデータそのもの (primU の積分は 0)、
      v = 0 では帽子データの微分の基本定理
      (∫₀^u e2CapData 0 = capR u − 1、∫₀^u e2CapData 1 = capW u、
      ∫₀^u e2CapData 2 = capOm u − 1; sympy で照合済み)。
  (d) まとめ: 候補は混合 C² 級で両光線上で F と一致する。

  残り: (16b) 候補が元の (非線形) 発展方程式を満たすこと (方程式の伝播)、
  (16c) 元の系の一意性 (4-7) への帰着による候補 = F の同一視、すなわち
  実際の 1 階微分 = U と C² 性の導出。内部での D̃ < 0 の符号の解析的な
  証明も残る。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 積分による候補関数: 首の光線 (u = 0) の値から、微分した系の解 U を
    u 方向に積分したもの。第 i 成分は F の第 i 場 (r, W, Om) に対応する。 -/
noncomputable def e2IntCand (U : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => 1 + CFT.Goursat.primU (U 0) u v,
    fun u v => CFT.Goursat.primU (U 1) u v,
    fun u v => CFT.Wedge.neckOm v + CFT.Goursat.primU (U 2) u v]

/-- 候補関数の v 微分の族: 首の光線の v 微分 + primU (Uv i)。
    成分 0・1 では首の光線は定数 (1・0) なので v 微分は 0、
    成分 2 では deriv neckOm v が残る。 -/
noncomputable def e2IntCandV (Uv : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Goursat.primU (Uv 0) u v,
    fun u v => CFT.Goursat.primU (Uv 1) u v,
    fun u v => deriv CFT.Wedge.neckOm v + CFT.Goursat.primU (Uv 2) u v]

/-- 成分 0 の評価。 -/
theorem e2IntCand_zero (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCand U 0 = fun u v => 1 + CFT.Goursat.primU (U 0) u v :=
  Matrix.cons_val_zero _ _

/-- 成分 1 の評価。 -/
theorem e2IntCand_one (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCand U 1 = fun u v => CFT.Goursat.primU (U 1) u v :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 成分 2 の評価。 -/
theorem e2IntCand_two (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCand U 2
      = fun u v => CFT.Wedge.neckOm v + CFT.Goursat.primU (U 2) u v :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- v 微分の成分 0 の評価。 -/
theorem e2IntCandV_zero (Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCandV Uv 0 = fun u v => CFT.Goursat.primU (Uv 0) u v :=
  Matrix.cons_val_zero _ _

/-- v 微分の成分 1 の評価。 -/
theorem e2IntCandV_one (Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCandV Uv 1 = fun u v => CFT.Goursat.primU (Uv 1) u v :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- v 微分の成分 2 の評価。 -/
theorem e2IntCandV_two (Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2IntCandV Uv 2
      = fun u v => deriv CFT.Wedge.neckOm v + CFT.Goursat.primU (Uv 2) u v :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 帽子データは連続 (微分可能性から)。 -/
theorem e2_cap_data_cont : ∀ i, Continuous (e2CapData i) := by
  intro i
  exact continuous_iff_continuousAt.mpr fun x => (e2_cap_data_hasDerivAt i x).continuousAt

/-- 帽子データ成分 0 の基本定理: ∫₀^u (−√2 cos sin) = capR u − 1。 -/
theorem e2_int_ftc_capR (u : ℝ) :
    ∫ t in (0:ℝ)..u, e2CapData 0 t = CFT.Wedge.capR u - 1 := by
  have hderiv : ∀ x ∈ uIcc (0:ℝ) u,
      HasDerivAt CFT.Wedge.capR (e2CapData 0 x) x := by
    intro x _
    have hd : HasDerivAt CFT.Wedge.capR (deriv CFT.Wedge.capR x) x :=
      ((e2_cap_cos_hasDerivAt x).pow 2).differentiableAt.hasDerivAt
    rw [e2_cap_deriv_capR x] at hd
    have heq : e2CapData 0 x
        = -Real.sqrt 2 * Real.cos (x / Real.sqrt 2) * Real.sin (x / Real.sqrt 2) := by
      simp only [e2CapData_zero]
    rw [heq]
    exact hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((e2_cap_data_cont 0).intervalIntegrable 0 u)
  rw [h, CFT.Wedge.corner_values.1]

/-- 帽子データ成分 1 の基本定理: ∫₀^u (cos/√2) = capW u。 -/
theorem e2_int_ftc_capW (u : ℝ) :
    ∫ t in (0:ℝ)..u, e2CapData 1 t = CFT.Wedge.capW u := by
  have hderiv : ∀ x ∈ uIcc (0:ℝ) u,
      HasDerivAt CFT.Wedge.capW (e2CapData 1 x) x := by
    intro x _
    have hd : HasDerivAt CFT.Wedge.capW (deriv CFT.Wedge.capW x) x :=
      (e2_cap_sin_hasDerivAt x).differentiableAt.hasDerivAt
    rw [e2_cap_deriv_capW x] at hd
    have heq : e2CapData 1 x = Real.cos (x / Real.sqrt 2) / Real.sqrt 2 := by
      simp only [e2CapData_one]
    rw [heq]
    exact hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((e2_cap_data_cont 1).intervalIntegrable 0 u)
  rw [h]
  simp [CFT.Wedge.capW]

/-- 帽子データ成分 2 の基本定理: ∫₀^u (−√2 cos sin) = capOm u − 1。 -/
theorem e2_int_ftc_capOm (u : ℝ) :
    ∫ t in (0:ℝ)..u, e2CapData 2 t = CFT.Wedge.capOm u - 1 := by
  have hderiv : ∀ x ∈ uIcc (0:ℝ) u,
      HasDerivAt CFT.Wedge.capOm (e2CapData 2 x) x := by
    intro x _
    have hd : HasDerivAt CFT.Wedge.capOm (deriv CFT.Wedge.capOm x) x :=
      ((e2_cap_cos_hasDerivAt x).pow 2).differentiableAt.hasDerivAt
    have hder : deriv CFT.Wedge.capOm x
        = -Real.sqrt 2 * Real.cos (x / Real.sqrt 2) * Real.sin (x / Real.sqrt 2) :=
      e2_cap_deriv_capR x
    rw [hder] at hd
    have heq : e2CapData 2 x
        = -Real.sqrt 2 * Real.cos (x / Real.sqrt 2) * Real.sin (x / Real.sqrt 2) := by
      simp only [e2CapData_two]
    rw [heq]
    exact hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((e2_cap_data_cont 2).intervalIntegrable 0 u)
  rw [h, CFT.Wedge.corner_values.2.1]

/-- U の v 方向の基本定理: U i t v = U i t 0 + ∫₀^v Uv i t s ds。 -/
theorem e2_int_cand_ftc_v {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (i : Fin 3) (t v : ℝ) :
    U i t v = U i t 0 + CFT.Goursat.primV (Uv i) t v := by
  have hcont : Continuous (fun s => Uv i t s) :=
    (hC2 i).cont_v.comp (continuous_const.prod_mk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hC2 i).deriv_v t s) (hcont.intervalIntegrable 0 v)
  show U i t v = U i t 0 + ∫ s in (0:ℝ)..v, Uv i t s
  rw [h]
  ring

/-- primU の分割: U i の u 積分は、v = 0 での値の積分と primUV (Uv i) の和。
    第一項は v に依らないので、u 0 の形で書く (v 微分の段で定数として扱うため)。 -/
theorem e2_int_cand_primU_split {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Goursat.primU (U i) u v
      = CFT.Goursat.primU (fun t _ => U i t 0) u 0
        + CFT.Goursat.primUV (Uv i) u v := by
  have hsplit : ∀ t, U i t v = U i t 0 + CFT.Goursat.primV (Uv i) t v :=
    fun t => e2_int_cand_ftc_v hC2 i t v
  have hcont1 : Continuous (fun t => U i t 0) :=
    CFT.Goursat.slice_u (hC2 i).cont 0
  have hcont2 : Continuous (fun t => CFT.Goursat.primV (Uv i) t v) :=
    CFT.Goursat.slice_u (CFT.Goursat.primV_cont (hC2 i).cont_v) v
  have hint1 : IntervalIntegrable (fun t => U i t 0) volume 0 u :=
    hcont1.intervalIntegrable 0 u
  have hint2 : IntervalIntegrable (fun t => CFT.Goursat.primV (Uv i) t v) volume 0 u :=
    hcont2.intervalIntegrable 0 u
  calc CFT.Goursat.primU (U i) u v
      = ∫ t in (0:ℝ)..u, U i t v := rfl
    _ = ∫ t in (0:ℝ)..u, (U i t 0 + CFT.Goursat.primV (Uv i) t v) :=
        intervalIntegral.integral_congr (fun t _ => hsplit t)
    _ = (∫ t in (0:ℝ)..u, U i t 0)
          + ∫ t in (0:ℝ)..u, CFT.Goursat.primV (Uv i) t v :=
        intervalIntegral.integral_add hint1 hint2
    _ = CFT.Goursat.primU (fun t _ => U i t 0) u 0
          + CFT.Goursat.primUV (Uv i) u v := rfl

/-- 候補関数の u 微分は U i そのもの。 -/
theorem e2_int_cand_hasDerivAt_u {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i u v, HasDerivAt (fun t => e2IntCand U i t v) (U i u v) u := by
  apply e2_forall_fin_three
  · intro u v
    rw [e2IntCand_zero]
    simpa using (hasDerivAt_const u (1 : ℝ)).add
      (CFT.Goursat.primU_deriv (hC2 0).cont v u)
  · intro u v
    rw [e2IntCand_one]
    exact CFT.Goursat.primU_deriv (hC2 1).cont v u
  · intro u v
    rw [e2IntCand_two]
    simpa using (hasDerivAt_const u (CFT.Wedge.neckOm v)).add
      (CFT.Goursat.primU_deriv (hC2 2).cont v u)

/-- 候補関数の v 微分は e2IntCandV Uv i (首の光線の微分 + primU (Uv i))。 -/
theorem e2_int_cand_hasDerivAt_v {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i u v, HasDerivAt (fun s => e2IntCand U i u s) (e2IntCandV Uv i u v) v := by
  apply e2_forall_fin_three
  · intro u v
    rw [e2IntCand_zero, e2IntCandV_zero]
    have hfun : (fun s => 1 + CFT.Goursat.primU (U 0) u s)
        = fun s => (1 + CFT.Goursat.primU (fun t _ => U 0 t 0) u 0)
          + CFT.Goursat.primUV (Uv 0) u s := by
      funext s
      rw [e2_int_cand_primU_split hC2 0 u s]
      ring
    rw [hfun]
    simpa using (hasDerivAt_const v
      (1 + CFT.Goursat.primU (fun t _ => U 0 t 0) u 0)).add
      (CFT.Goursat.primUV_deriv_v (hC2 0).cont_v u v)
  · intro u v
    rw [e2IntCand_one, e2IntCandV_one]
    have hfun : (fun s => CFT.Goursat.primU (U 1) u s)
        = fun s => CFT.Goursat.primU (fun t _ => U 1 t 0) u 0
          + CFT.Goursat.primUV (Uv 1) u s := by
      funext s
      exact e2_int_cand_primU_split hC2 1 u s
    rw [hfun]
    simpa using (hasDerivAt_const v
      (CFT.Goursat.primU (fun t _ => U 1 t 0) u 0)).add
      (CFT.Goursat.primUV_deriv_v (hC2 1).cont_v u v)
  · intro u v
    rw [e2IntCand_two, e2IntCandV_two]
    have hfun : (fun s => CFT.Wedge.neckOm s + CFT.Goursat.primU (U 2) u s)
        = fun s => (CFT.Wedge.neckOm s + CFT.Goursat.primU (fun t _ => U 2 t 0) u 0)
          + CFT.Goursat.primUV (Uv 2) u s := by
      funext s
      rw [e2_int_cand_primU_split hC2 2 u s]
      ring
    rw [hfun]
    have hneck : HasDerivAt (fun s => CFT.Wedge.neckOm s
        + CFT.Goursat.primU (fun t _ => U 2 t 0) u 0) (deriv CFT.Wedge.neckOm v) v := by
      have hd : DifferentiableAt ℝ CFT.Wedge.neckOm v :=
        (CFT.WedgeExist.neckOm_cd.differentiable le_rfl).differentiableAt
      simpa using (hd.hasDerivAt).add
        (hasDerivAt_const v (CFT.Goursat.primU (fun t _ => U 2 t 0) u 0))
    simpa using hneck.add (CFT.Goursat.primUV_deriv_v (hC2 2).cont_v u v)

/-- e2IntCandV の u 微分は Uv i (混合微分は Uv i で両順序一致する)。 -/
theorem e2_int_candV_hasDerivAt_u {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i u v, HasDerivAt (fun t => e2IntCandV Uv i t v) (Uv i u v) u := by
  apply e2_forall_fin_three
  · intro u v
    rw [e2IntCandV_zero]
    exact CFT.Goursat.primU_deriv (hC2 0).cont_v v u
  · intro u v
    rw [e2IntCandV_one]
    exact CFT.Goursat.primU_deriv (hC2 1).cont_v v u
  · intro u v
    rw [e2IntCandV_two]
    simpa using (hasDerivAt_const u (deriv CFT.Wedge.neckOm v)).add
      (CFT.Goursat.primU_deriv (hC2 2).cont_v v u)

/-- 候補関数の連続性。 -/
theorem e2_int_cand_cont {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, Continuous (Function.uncurry (e2IntCand U i)) := by
  apply e2_forall_fin_three
  · rw [e2IntCand_zero]
    exact continuous_const.add (CFT.Goursat.primU_cont (hC2 0).cont)
  · rw [e2IntCand_one]
    exact CFT.Goursat.primU_cont (hC2 1).cont
  · rw [e2IntCand_two]
    exact (CFT.WedgeExist.neckOm_cd.continuous.comp continuous_snd).add
      (CFT.Goursat.primU_cont (hC2 2).cont)

/-- e2IntCandV の連続性。 -/
theorem e2_int_candV_cont {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, Continuous (Function.uncurry (e2IntCandV Uv i)) := by
  apply e2_forall_fin_three
  · rw [e2IntCandV_zero]
    exact CFT.Goursat.primU_cont (hC2 0).cont_v
  · rw [e2IntCandV_one]
    exact CFT.Goursat.primU_cont (hC2 1).cont_v
  · rw [e2IntCandV_two]
    exact ((CFT.WedgeExist.neckOm_cd.continuous_deriv le_rfl).comp
      continuous_snd).add (CFT.Goursat.primU_cont (hC2 2).cont_v)

/-- 候補関数は混合 C² 級: C2Data は (候補, U, e2IntCandV, Uv) の四つ組。
    混合微分は Uv i で、Uuv i ではない (D_u(D_v 候補) = D_v(D_u 候補) = Uv i)。 -/
theorem e2_int_cand_c2data {a b : ℝ} {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, CFT.CharUniqueness.C2Data a b (e2IntCand U i) (U i)
      (e2IntCandV Uv i) (Uv i) := by
  intro i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (e2_int_cand_cont hC2 i).continuousOn
  · exact (hC2 i).cont.continuousOn
  · exact (e2_int_candV_cont hC2 i).continuousOn
  · exact (hC2 i).cont_v.continuousOn
  · intro u _ v _
    exact e2_int_cand_hasDerivAt_u hC2 i u v
  · intro u _ v _
    exact e2_int_cand_hasDerivAt_v hC2 i u v
  · intro u _ v _
    exact e2_int_candV_hasDerivAt_u hC2 i u v
  · intro u _ v _
    exact (hC2 i).deriv_v u v

/-- v = 0 での primU: U i の光線データを e2CapData に置き換える。 -/
theorem e2_int_cand_primU_v0 {U : Fin 3 → ℝ → ℝ → ℝ}
    (hU0 : ∀ i u, U i u 0 = e2CapData i u) (i : Fin 3) (u : ℝ) :
    CFT.Goursat.primU (U i) u 0 = ∫ t in (0:ℝ)..u, e2CapData i t := by
  show ∫ t in (0:ℝ)..u, U i t 0 = ∫ t in (0:ℝ)..u, e2CapData i t
  apply intervalIntegral.integral_congr
  intro t _
  exact hU0 i t

/-- 候補関数は首の光線 (u = 0) 上で F と一致する。 -/
theorem e2_int_cand_ray_neck {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) {U : Fin 3 → ℝ → ℝ → ℝ} (v : ℝ) :
    e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := by
  have hprim : ∀ f : ℝ → ℝ → ℝ, CFT.Goursat.primU f 0 v = 0 := by
    intro f
    show ∫ t in (0:ℝ)..(0:ℝ), f t v = 0
    exact intervalIntegral.integral_same
  refine ⟨?_, ?_, ?_⟩
  · simp only [e2IntCand_zero, hprim, add_zero]
    exact (hData.2 v).1.symm
  · simp only [e2IntCand_one, hprim]
    exact (hData.2 v).2.2.symm
  · simp only [e2IntCand_two, hprim, add_zero]
    exact (hData.2 v).2.1.symm

/-- 候補関数は帽子の光線 (v = 0) 上で F と一致する。 -/
theorem e2_int_cand_ray_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU0 : ∀ i u, U i u 0 = e2CapData i u) (u : ℝ) :
    e2IntCand U 0 u 0 = F.r u 0 ∧ e2IntCand U 1 u 0 = F.W u 0
      ∧ e2IntCand U 2 u 0 = F.Om u 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [e2IntCand_zero]
    rw [e2_int_cand_primU_v0 hU0 0 u, e2_int_ftc_capR u, (hData.1 u).1]
    ring
  · simp only [e2IntCand_one]
    rw [e2_int_cand_primU_v0 hU0 1 u, e2_int_ftc_capW u]
    exact (hData.1 u).2.2.symm
  · simp only [e2IntCand_two]
    rw [e2_int_cand_primU_v0 hU0 2 u, e2_int_ftc_capOm u,
      CFT.Wedge.corner_values.2.2.2, (hData.1 u).2.1]
    ring

/-- まとめ: 積分による候補関数は混合 C² 級で、両光線上で F と一致する。
    すなわち微分した系の解 U から作った候補は、元の系の解の候補として
    正則性とデータをすべて満たす。方程式の伝播と元の系の一意性への
    帰着は次の段に残る。 -/
theorem e2_int_cand_summary {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hData : CFT.Wedge.HasWedgeData F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hU0 : ∀ i u, U i u 0 = e2CapData i u) :
    (∀ i, CFT.CharUniqueness.C2Data a b (e2IntCand U i) (U i)
        (e2IntCandV Uv i) (Uv i))
      ∧ (∀ u, e2IntCand U 0 u 0 = F.r u 0 ∧ e2IntCand U 1 u 0 = F.W u 0
          ∧ e2IntCand U 2 u 0 = F.Om u 0)
      ∧ (∀ v, e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
          ∧ e2IntCand U 2 0 v = F.Om 0 v) :=
  ⟨e2_int_cand_c2data hC2,
    fun u => e2_int_cand_ray_cap hData hC2 hU0 u,
    fun v => e2_int_cand_ray_neck hData v⟩

end CFT.E2
