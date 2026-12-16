import CFT.Spherical.R1HatConstraint
import CFT.Spherical.WedgeHorizonDvWGrowth
import CFT.Spherical.WedgeUniqueness

/-
  命題帳 R2（地平線の分類の対応仮説）第11段:
  R2-L18-leaf —— W の停留領域の不在の証明の穴の埋め方。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  実際の解の W が開領域の上で止まる (W ≡ c) ことはない、という主張。
  以前の「解析として解決」は、特性線への伝播ステップ (3) に
  穴があったため撤回された（反例 ψ = (u−a₂)₊³：C² 級で
  ψ_uv = 0 = bψ をみたし、開集合 {u < a₂} で消えるが全体では消えない）。
  正しくは、方程式 ψ_uv = bψ が制御するのは
  * 垂直線 u = const に沿った ψ_u（下の du_along_vertical）、
  * 水平線 v = const に沿った ψ_v（下の dv_along_horizontal）
  であって、ψ 自身の線に沿った伝播ではない。

  このモジュールの新しい議論（蓄積ソース恒等式）:
  W の方程式を帽子データから積分すると、内部の点で
    W_u(u,v) = cos(u/√2)/√2 + ∫₀^v (Ω/(2r²))·W(1−W²)(u,t) dt   (★)
  が成り立つ（wu_eq_cap_slope_add_source）。
  W ≡ c の開矩形 U = (a1,a2)×(b1,b2) があれば (u,v) ∈ U で W_u = 0 なので、
  右辺の積分は −cos(u/√2)/√2 < 0 でなければならない。
  ところが W ∈ [0,1] なら被積分関数は至るところ ≥ 0 で積分も ≥ 0 —— 矛盾。
  すなわち「W ∈ [0,1] on the square」さえあれば停留領域は存在しない
  （主定理 no_stationary_of_W_range）。W ∈ [0,1] 自体の証明は
  定量評価（r の下界・Ω の上界・∫∫f の評価とブートストラップ）を要し、
  別葉 R2-L18-leaf-B として残る。数値解では W ∈ [0, 0.764]、
  (★) の誤差は 1.1e-12（DIAGNOSTIC、検証記録）。
  代数は sympy で厳密に照合済み（因数分解・ソースの符号領域・反例の微分）。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2StationarySource

/-- 垂直線に沿った Du の制御：ψ_u(u0, ·) の v 微分は Duv = bψ。
    以前のステップ (3) の正しい内容はこれであって、
    ψ 自身の水平線に沿った伝播ではない。 -/
theorem du_along_vertical {a b : ℝ} {ψ : ℝ → ℝ → ℝ} {bnd : ℝ → ℝ → ℝ}
    (hC : CFT.WedgeUniq.C2On a b ψ)
    (hEq : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, Duv ψ u v = bnd u v * ψ u v)
    {u0 v0 v : ℝ} (hu0 : u0 ∈ Icc (0:ℝ) a) (hv0 : v0 ∈ Icc (0:ℝ) b)
    (hv : v ∈ Icc (0:ℝ) b) (hv0v : v0 ≤ v) :
    Du ψ u0 v = Du ψ u0 v0 + ∫ t in v0..v, bnd u0 t * ψ u0 t := by
  have hderiv : ∀ t ∈ Set.uIcc v0 v,
      HasDerivAt (fun s => Du ψ u0 s) (Duv ψ u0 t) t := by
    intro t ht
    rw [Set.uIcc_of_le hv0v] at ht
    exact hC.deriv_uv_v u0 hu0 t ⟨le_trans hv0.1 ht.1, ht.2.trans hv.2⟩
  have hcont : ContinuousOn (fun t => Duv ψ u0 t) (Icc (0:ℝ) v) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv ψ) ∘ fun t => (u0, t))
        (Icc (0:ℝ) v) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨hu0, ⟨ht.1, ht.2.trans hv.2⟩⟩
    exact hcomp
  have hint : IntervalIntegrable (fun t => Duv ψ u0 t) MeasureTheory.volume v0 v :=
    (hcont.mono (Set.Icc_subset_Icc hv0.1 le_rfl)).intervalIntegrable_of_Icc hv0v
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcong : (∫ t in v0..v, Duv ψ u0 t) = ∫ t in v0..v, bnd u0 t * ψ u0 t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hv0v] at ht
    exact hEq u0 hu0 t ⟨le_trans hv0.1 ht.1, ht.2.trans hv.2⟩
  rw [hcong] at hFTC
  linarith [hFTC]

/-- 水平線に沿った Dv の制御：ψ_v(·, v0) の u 微分は Duv = bψ。
    以前のステップ (3) の正しい内容のもう半分。 -/
theorem dv_along_horizontal {a b : ℝ} {ψ : ℝ → ℝ → ℝ} {bnd : ℝ → ℝ → ℝ}
    (hC : CFT.WedgeUniq.C2On a b ψ)
    (hEq : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, Duv ψ u v = bnd u v * ψ u v)
    {u0 u v0 : ℝ} (hu0 : u0 ∈ Icc (0:ℝ) a) (hu : u ∈ Icc (0:ℝ) a)
    (hv0 : v0 ∈ Icc (0:ℝ) b) (hu0u : u0 ≤ u) :
    Dv ψ u v0 = Dv ψ u0 v0 + ∫ s in u0..u, bnd s v0 * ψ s v0 := by
  have hderiv : ∀ s ∈ Set.uIcc u0 u,
      HasDerivAt (fun t => Dv ψ t v0) (Duv ψ s v0) s := by
    intro s hs
    rw [Set.uIcc_of_le hu0u] at hs
    exact hC.deriv_uv_u s ⟨le_trans hu0.1 hs.1, hs.2.trans hu.2⟩ v0 hv0
  have hcont : ContinuousOn (fun s => Duv ψ s v0) (Icc (0:ℝ) u) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv ψ) ∘ fun s => (s, v0))
        (Icc (0:ℝ) u) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hv0⟩
    exact hcomp
  have hint : IntervalIntegrable (fun s => Duv ψ s v0) MeasureTheory.volume u0 u :=
    (hcont.mono (Set.Icc_subset_Icc hu0.1 le_rfl)).intervalIntegrable_of_Icc hu0u
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcong : (∫ s in u0..u, Duv ψ s v0) = ∫ s in u0..u, bnd s v0 * ψ s v0 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu0u] at hs
    exact hEq s ⟨le_trans hu0.1 hs.1, hs.2.trans hu.2⟩ v0 hv0
  rw [hcong] at hFTC
  linarith [hFTC]

/-- 蓄積ソース恒等式 (★)：W_u(u,v) は帽子の傾きと、
    垂直切片に沿ったソース rhsW の蓄積の和に等しい。
    微分は C2Data の deriv_uv_v（u 微分の v 微分 = Duv）から出るので、
    混合微分の交換を別に証明する必要はない。 -/
theorem wu_eq_cap_slope_add_source {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.W)
    (hu : u ∈ Ioo (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a) :
    Du F.W u v = Real.cos (u / Real.sqrt 2) / Real.sqrt 2
      + ∫ t in (0:ℝ)..v, rhsW (F.Om u t) (F.W u t) (F.r u t) := by
  have huIcc : u ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hu
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) v,
      HasDerivAt (fun s => Du F.W u s) (Duv F.W u t) t := by
    intro t ht
    rw [Set.uIcc_of_le hv.1] at ht
    exact hC.deriv_uv_v u huIcc t ⟨ht.1, ht.2.trans hv.2⟩
  have hcont : ContinuousOn (fun t => Duv F.W u t) (Icc (0:ℝ) v) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.W) ∘ fun t => (u, t))
        (Icc (0:ℝ) v) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨huIcc, ⟨ht.1, ht.2.trans hv.2⟩⟩
    exact hcomp
  have hint : IntervalIntegrable (fun t => Duv F.W u t) MeasureTheory.volume (0:ℝ) v :=
    hcont.intervalIntegrable_of_Icc hv.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hDu0 : Du F.W u 0 = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
    rw [CFT.R1.Du_W_hat hData hu, CFT.R1.capW_deriv]
  have hcong : (∫ t in (0:ℝ)..v, Duv F.W u t)
      = ∫ t in (0:ℝ)..v, rhsW (F.Om u t) (F.W u t) (F.r u t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hv.1] at ht
    exact (hEqs u huIcc t ⟨ht.1, ht.2.trans hv.2⟩).2.2
  rw [hcong, hDu0] at hFTC
  linarith [hFTC]

/-- ソース rhsW = (1/2)·Ω·W(1−W²)/r² の符号：W ∈ [0,1]、Ω > 0 なら ≥ 0。 -/
theorem rhsW_nonneg {Om W r : ℝ} (hOm : 0 < Om) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hr : r ≠ 0) : 0 ≤ rhsW Om W r := by
  have h1 : (0:ℝ) ≤ 1 - W ^ 2 := by
    nlinarith [mul_nonneg hW0 (sub_nonneg.mpr hW1)]
  have h2 : (0:ℝ) ≤ (1 / 2) * Om * W * (1 - W ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hOm.le) hW0) h1
  unfold rhsW
  exact div_nonneg h2 (sq_nonneg r)

/-- 主定理（条件付き）：W ∈ [0,1] on the square なら、
    W が開矩形の上で定数になることはない。
    c の値（0, ±1 の制限）は要らない：矛盾は帽子の傾きの正値と
    ソースの非負性だけから出る。W ∈ [0,1] の証明は別葉
    R2-L18-leaf-B（定量評価＋ブートストラップ）に残る。 -/
theorem no_stationary_of_W_range {F : WedgeFields}
    {a a1 a2 b1 b2 u v c : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.W)
    (ha2 : a < Real.pi / Real.sqrt 2)
    (hW01 : ∀ s ∈ Icc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) a, 0 ≤ F.W s t ∧ F.W s t ≤ 1)
    (hOm : ∀ s ∈ Icc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) a, 0 < F.Om s t)
    (hr : ∀ s ∈ Icc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) a, F.r s t ≠ 0)
    (hU : ∀ s ∈ Ioo a1 a2, ∀ t ∈ Ioo b1 b2, F.W s t = c)
    (ha1 : 0 ≤ a1) (ha2' : a2 ≤ a) (hb1 : 0 ≤ b1) (hb2 : b2 ≤ a)
    (hu : u ∈ Ioo a1 a2) (hv : v ∈ Ioo b1 b2) :
    False := by
  have huIoo : u ∈ Ioo (0:ℝ) a :=
    ⟨lt_of_le_of_lt ha1 hu.1, lt_of_lt_of_le hu.2 ha2'⟩
  have hvIcc : v ∈ Icc (0:ℝ) a :=
    ⟨le_of_lt (lt_of_le_of_lt hb1 hv.1), le_of_lt (lt_of_lt_of_le hv.2 hb2)⟩
  have huIcc : u ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self huIoo
  have hDu : Du F.W u v = 0 := by
    have hδ : (0:ℝ) < min (u - a1) (a2 - u) :=
      lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
    have hloc : (fun s => F.W s v) =ᶠ[𝓝 u] fun _ => c := by
      filter_upwards [Metric.ball_mem_nhds u hδ] with s hs
      have hsI : s ∈ Ioo a1 a2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have h1 : |s - u| < u - a1 := lt_of_lt_of_le hs (min_le_left _ _)
        have h2 : |s - u| < a2 - u := lt_of_lt_of_le hs (min_le_right _ _)
        constructor <;> linarith [abs_lt.mp h1, abs_lt.mp h2]
      exact hU s hsI v hv
    have h := Filter.EventuallyEq.deriv_eq hloc
    rw [deriv_const] at h
    exact h
  have hstar := wu_eq_cap_slope_add_source hEqs hData hC huIoo hvIcc
  rw [hDu] at hstar
  have hint : (0:ℝ) ≤ ∫ t in (0:ℝ)..v, rhsW (F.Om u t) (F.W u t) (F.r u t) := by
    apply intervalIntegral.integral_nonneg hvIcc.1
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, ht.2.trans hvIcc.2⟩
    exact rhsW_nonneg (hOm u huIcc t htIcc) (hW01 u huIcc t htIcc).1
      (hW01 u huIcc t htIcc).2 (hr u huIcc t htIcc)
  have hcos : (0:ℝ) < Real.cos (u / Real.sqrt 2) / Real.sqrt 2 :=
    div_pos (CFT.WedgeDvWGrowth.cos_pos_of_mem_Icc ha2 huIcc)
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  linarith [hstar, hint, hcos]

end CFT.R2StationarySource
