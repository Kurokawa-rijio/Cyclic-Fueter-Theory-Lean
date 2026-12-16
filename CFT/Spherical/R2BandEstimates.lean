import CFT.Spherical.R1HatConstraint
import CFT.Spherical.WedgeUniqueness

/-
  命題帳 R2（地平線の分類の対応仮説）第14段:
  R2-L18-leaf-B1-step —— 帯の反復写像の積分表示。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、W ∈ [0,1] の証明（B1-step）のための帯の見積もりの
  解析核。混合微分が制御する 1 階微分は方向が決まっている：
  * W_u は帽子から v 方向に積分する ((★)、R2StationarySource)。
  * W_v は首から u 方向に積分する (dv_W_eq_neck_add_source)。
  * r_u は帽子から v 方向に積分する (du_r_eq_cap_add_source)。
  * r_v は首から u 方向に積分する (dv_r_eq_neck_add_source)。
  W_v・r_v を界面から v 方向に積分するのは誤りである（v 方向の積分が与えるのは
  W_u・r_u の変化であって W_v・r_v ではない。数値解での確認：
  W_v(0.5,0.5) − W_v(0.5,0) = −0.0095 に対し ∫₀^0.5 W_uv(0.5,t) dt = +0.0754。
  正しくは W_v(0.5,0.5) = ∫₀^0.5 W_uv(s,0.5) ds = 0.0342）。
  帯の反復写像の初稿 (v1) はこの方向を誤っており、このモジュールで正す。

  帽子での e の消滅 (e_cap_eq_zero / eu_cap_eq_zero):
  e = (1−W²)² − r² は帽子 (v = 0) の上で恒等的に 0
  （帽子データ (1−W²)² = cos⁴ = r²）。よって e_u(u,0) = 0 であり、
  帯の e 評価は界面の e_u の三角不等式ではなく帽子からの積分でできる
  （B10：帽子では −4WW_u(1−W²) と −2rr_u の二つの ~0.8 の項が相殺する）。
  なお以前の J2a の閉形式 W_v(s,0) = (√2/6)(1−cos³(s/√2)) は誤りで、
  正しくは W_v(s,0) = (1/√2)(1−cos(s/√2))（数値解と 1.8e-7 で一致。
  誤った形は r² = cos² を仮定したもの。帽子データは r = cos²、r² = cos⁴）。
  ただし interval3/4 で使われた上界 W_v(s,0) ≤ √2 s²/8 は正しい形でも成り立つので、
  [0,0.5]² の閉じには影響しない。

  帯の反復写像そのもの (検証スクリプト) はこの回では閉じていない：
  r の三つ組 (Rumax, Rvmax, Ruvmax) の固定点が a = 0.6 でも存在しない
  （判別式 < 0。E3 = Emax/(2rmin³) ≈ 0.18 が大きすぎる）。
  残る核心は S = ((1−W²)²)_uv の joint bound（B1-step-2）。
  このモジュールの積分表示はその解析核として残る。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2BandEstimates

/-- v 方向の `mem_Ioo_of_ball`（R1HatConstraint の u 版の双対）。 -/
theorem mem_Ioo_of_ball_v {a v v' : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) a)
    (hv' : v' ∈ Metric.ball v (min v (a - v))) : v' ∈ Set.Ioo (0 : ℝ) a := by
  rw [Metric.mem_ball, Real.dist_eq] at hv'
  have h1 : |v' - v| < v := lt_of_lt_of_le hv' (min_le_left _ _)
  have h2 : |v' - v| < a - v := lt_of_lt_of_le hv' (min_le_right _ _)
  constructor <;> linarith [abs_lt.mp h1, abs_lt.mp h2]

/-- W_v の首からの積分表示：W_v(u,v) = ∫₀^u rhsW(s,v) ds。
    首データ W(0,v) ≡ 0 より Dv F.W 0 v = 0。帽子からの (★) の双対で、
    W_v を界面から v 方向に積分する誤りを正す。 -/
theorem dv_W_eq_neck_add_source {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.W)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Ioo (0:ℝ) a) :
    Dv F.W u v = ∫ s in (0:ℝ)..u, rhsW (F.Om s v) (F.W s v) (F.r s v) := by
  have hvIcc : v ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hv
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun t => Dv F.W t v) (Duv F.W s v) s := by
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact hC.deriv_uv_u s ⟨hs.1, hs.2.trans hu.2⟩ v hvIcc
  have hcont : ContinuousOn (fun s => Duv F.W s v) (Icc (0:ℝ) u) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.W) ∘ fun s => (s, v))
        (Icc (0:ℝ) u) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hvIcc⟩
    exact hcomp
  have hint : IntervalIntegrable (fun s => Duv F.W s v) MeasureTheory.volume (0:ℝ) u :=
    hcont.intervalIntegrable_of_Icc hu.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hDv0 : Dv F.W 0 v = 0 := by
    have hδ : (0:ℝ) < min v (a - v) := lt_min hv.1 (sub_pos.mpr hv.2)
    have hloc : (fun t => F.W 0 t) =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds v hδ] with t ht
      exact (hData.2 t (Set.Ioo_subset_Icc_self (mem_Ioo_of_ball_v hv ht))).2.2
    have h := Filter.EventuallyEq.deriv_eq hloc
    rw [deriv_const] at h
    exact h
  have hcong : (∫ s in (0:ℝ)..u, Duv F.W s v)
      = ∫ s in (0:ℝ)..u, rhsW (F.Om s v) (F.W s v) (F.r s v) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact (hEqs s ⟨hs.1, hs.2.trans hu.2⟩ v hvIcc).2.2
  rw [hcong, hDv0] at hFTC
  linarith [hFTC]

/-- r_v の首からの積分表示：r_v(u,v) = ∫₀^u rhsR(s,v) ds。
    首データ r(0,v) ≡ 1 より Dv F.r 0 v = 0。 -/
theorem dv_r_eq_neck_add_source {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Ioo (0:ℝ) a) :
    Dv F.r u v
      = ∫ s in (0:ℝ)..u, rhsR (F.Om s v) (F.W s v) (Du F.r s v) (Dv F.r s v) (F.r s v) := by
  have hvIcc : v ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hv
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun t => Dv F.r t v) (Duv F.r s v) s := by
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact hC.deriv_uv_u s ⟨hs.1, hs.2.trans hu.2⟩ v hvIcc
  have hcont : ContinuousOn (fun s => Duv F.r s v) (Icc (0:ℝ) u) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.r) ∘ fun s => (s, v))
        (Icc (0:ℝ) u) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hvIcc⟩
    exact hcomp
  have hint : IntervalIntegrable (fun s => Duv F.r s v) MeasureTheory.volume (0:ℝ) u :=
    hcont.intervalIntegrable_of_Icc hu.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hDv0 : Dv F.r 0 v = 0 := by
    have hδ : (0:ℝ) < min v (a - v) := lt_min hv.1 (sub_pos.mpr hv.2)
    have hloc : (fun t => F.r 0 t) =ᶠ[𝓝 v] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds v hδ] with t ht
      exact (hData.2 t (Set.Ioo_subset_Icc_self (mem_Ioo_of_ball_v hv ht))).1
    have h := Filter.EventuallyEq.deriv_eq hloc
    rw [deriv_const] at h
    exact h
  have hcong : (∫ s in (0:ℝ)..u, Duv F.r s v)
      = ∫ s in (0:ℝ)..u, rhsR (F.Om s v) (F.W s v) (Du F.r s v) (Dv F.r s v) (F.r s v) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact (hEqs s ⟨hs.1, hs.2.trans hu.2⟩ v hvIcc).1
  rw [hcong, hDv0] at hFTC
  linarith [hFTC]

/-- r_u の帽子からの積分表示：r_u(u,v) = capR′(u) + ∫₀^v rhsR(u,t) dt。
    (★) (wu_eq_cap_slope_add_source) の r 版。 -/
theorem du_r_eq_cap_add_source {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Ioo (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a) :
    Du F.r u v = deriv capR u
      + ∫ t in (0:ℝ)..v, rhsR (F.Om u t) (F.W u t) (Du F.r u t) (Dv F.r u t) (F.r u t) := by
  have huIcc : u ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hu
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) v,
      HasDerivAt (fun s => Du F.r u s) (Duv F.r u t) t := by
    intro t ht
    rw [Set.uIcc_of_le hv.1] at ht
    exact hC.deriv_uv_v u huIcc t ⟨ht.1, ht.2.trans hv.2⟩
  have hcont : ContinuousOn (fun t => Duv F.r u t) (Icc (0:ℝ) v) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.r) ∘ fun t => (u, t))
        (Icc (0:ℝ) v) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨huIcc, ⟨ht.1, ht.2.trans hv.2⟩⟩
    exact hcomp
  have hint : IntervalIntegrable (fun t => Duv F.r u t) MeasureTheory.volume (0:ℝ) v :=
    hcont.intervalIntegrable_of_Icc hv.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hDu0 : Du F.r u 0 = deriv capR u := CFT.R1.Du_r_hat hData hu
  have hcong : (∫ t in (0:ℝ)..v, Duv F.r u t)
      = ∫ t in (0:ℝ)..v, rhsR (F.Om u t) (F.W u t) (Du F.r u t) (Dv F.r u t) (F.r u t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hv.1] at ht
    exact (hEqs u huIcc t ⟨ht.1, ht.2.trans hv.2⟩).1
  rw [hcong, hDu0] at hFTC
  linarith [hFTC]

/-- e = (1−W²)² − r² は帽子の上で恒等的に 0（帽子データ (1−W²)² = cos⁴ = r²）。 -/
theorem e_cap_eq_zero {F : WedgeFields} {a u : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F) (hu : u ∈ Icc (0:ℝ) a) :
    (1 - F.W u 0 ^ 2) ^ 2 - F.r u 0 ^ 2 = 0 := by
  rw [(hData.1 u hu).2.2, (hData.1 u hu).1]
  show (1 - Real.sin (u / Real.sqrt 2) ^ 2) ^ 2 - (Real.cos (u / Real.sqrt 2) ^ 2) ^ 2 = 0
  have h : Real.sin (u / Real.sqrt 2) ^ 2 + Real.cos (u / Real.sqrt 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h1 : (1:ℝ) - Real.sin (u / Real.sqrt 2) ^ 2 = Real.cos (u / Real.sqrt 2) ^ 2 := by
    linarith
  rw [h1]
  ring

/-- e の u 微分は帽子の上で 0（e(·,0) ≡ 0 の微分）。B10 の帽子での相殺の Lean 化。 -/
theorem eu_cap_eq_zero {F : WedgeFields} {a u : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F) (hu : u ∈ Ioo (0:ℝ) a) :
    deriv (fun u' => (1 - F.W u' 0 ^ 2) ^ 2 - F.r u' 0 ^ 2) u = 0 := by
  have hδ : (0:ℝ) < min u (a - u) := lt_min hu.1 (sub_pos.mpr hu.2)
  have hloc : (fun u' => (1 - F.W u' 0 ^ 2) ^ 2 - F.r u' 0 ^ 2) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with u' hu'
    exact e_cap_eq_zero hData (Set.Ioo_subset_Icc_self (CFT.R1.mem_Ioo_of_ball hu hu'))
  have h := Filter.EventuallyEq.deriv_eq hloc
  rw [deriv_const] at h
  exact h

end CFT.R2BandEstimates
