import CFT.Spherical.R2BandEstimates

/-
  命題帳 R2 第16段:
  R2-L18-leaf-B1-step-3 —— r ≤ 1 の符号の鎖。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、実際の解について r ≤ 1 を
  符号の鎖で導く段。W ∈ [0,1] の証明（B1-step）のための
  r の上界で、区間演算の反復写像では smin の計算に rmax = 1 を使う
  （RMAX1）。鎖は次のとおり：
    e = (1−W²)² − r² ≤ 0 かつ r_u·r_v ≥ 0 かつ Ω ≥ 0 かつ r > 0
      ⟹ r_uv = (Ω/2)·e/r³ − r_u·r_v/r ≤ 0   (rhsR の e 形)
      ⟹ r_v ≤ 0（首で r_v(0,v) = 0 からの単調性）
      ⟹ r_u ≤ 0（帽子で r_u(u,0) = capR′ = −√2 sin cos ≤ 0 からの単調性）
      ⟹ r ≤ 1（帽子で r(u,0) = cos² ≤ 1 からの単調性）。
  すべて条件付きの定理である：最初のリンク S ≤ 0 ⟹ e ≤ 0 は
  Riemann 関数の正値性を要する別葉（B1-sharp-2、FND-171 の変数係数への
  拡張は解析として済み）で、ここでは e ≤ 0 を仮定に取る。
  端点の扱い：単調性は `antitoneOn_of_deriv_nonpos`（内部での微分の符号
  のみでよい）で示すので、v = 0 での両側微分の値は要らない。
  これは第4段の区間版の定数性と同じ流儀である。

  区間演算の診断（`検証スクリプト`、v4）:
  帯積分のプロファイル化（同段のもう半分）と合わせての結果は
  joint プロファイルは v3 と同等、
  帽子プロファイル（S_v ≥ 0 が条件）は [0,0.6]² を Emax 0.1083・
  Ruv 0.2351 と改善するが、0.63 は E3 = 0.144 対 閾値 0.140 で
  判別式 −0.0073 と失敗（r ≤ 1 を入れても iteration 2 まで）。
  残る差は 2.5% で、次葉は joint S 上界そのものの鋭い化（B1-step-4）。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SignChain

/-- rhsR の e 形：rhsR = (Ω/2)·e/r³ − r_u·r_v/r、e = (1−W²)² − r²。 -/
theorem rhsR_eq_e_form {Om W ru rv r : ℝ} (hr : r ≠ 0) :
    rhsR Om W ru rv r
      = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / r ^ 3 - ru * rv / r := by
  unfold rhsR
  field_simp
  ring

/-- e ≤ 0 なら r_uv ≤ 0（r 方程式の符号）。 -/
theorem ruv_nonpos_of_e_nonpos {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (he : (1 - F.W u v ^ 2) ^ 2 - F.r u v ^ 2 ≤ 0)
    (hOm : 0 ≤ F.Om u v) (hr : 0 < F.r u v)
    (hruv : 0 ≤ Du F.r u v * Dv F.r u v) :
    Duv F.r u v ≤ 0 := by
  have hEq := (hEqs u hu v hv).1
  rw [rhsR_eq_e_form (ne_of_gt hr)] at hEq
  have h1 : (1 / 2) * F.Om u v * ((1 - F.W u v ^ 2) ^ 2 - F.r u v ^ 2)
      / F.r u v ^ 3 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hOm) he
    · exact pow_nonneg (le_of_lt hr) 3
  have h2 : 0 ≤ Du F.r u v * Dv F.r u v / F.r u v :=
    div_nonneg hruv (le_of_lt hr)
  linarith [hEq, h1, h2]

/-- 首での r_v の値：Dv F.r 0 v = 0（首データ r(0,v) ≡ 1）。 -/
theorem dv_r_neck_eq_zero {F : WedgeFields} {a v : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F) (hv : v ∈ Ioo (0:ℝ) a) :
    Dv F.r 0 v = 0 := by
  have hδ : (0:ℝ) < min v (a - v) := lt_min hv.1 (sub_pos.mpr hv.2)
  have hloc : (fun t => F.r 0 t) =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [Metric.ball_mem_nhds v hδ] with t ht
    exact (hData.2 t (Set.Ioo_subset_Icc_self
      (CFT.R2BandEstimates.mem_Ioo_of_ball_v hv ht))).1
  have h := Filter.EventuallyEq.deriv_eq hloc
  rw [deriv_const] at h
  exact h

/-- r_uv ≤ 0 なら r_v ≤ 0（首からの単調性）。 -/
theorem dv_r_nonpos_of_ruv_nonpos {F : WedgeFields} {a u v : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hruv : ∀ s ∈ Icc (0:ℝ) u, Duv F.r s v ≤ 0)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Ioo (0:ℝ) a) :
    Dv F.r u v ≤ 0 := by
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hvIcc : v ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hv
  have hcont : ContinuousOn (fun s => Dv F.r s v) (Icc (0:ℝ) u) := by
    have hcomp : ContinuousOn (Function.uncurry (Dv F.r) ∘ fun s => (s, v))
        (Icc (0:ℝ) u) := by
      apply hC.cont_v.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hvIcc⟩
    exact hcomp
  have hdiff : DifferentiableOn ℝ (fun s => Dv F.r s v) (interior (Icc (0:ℝ) u)) := by
    rw [interior_Icc]
    intro s hs
    exact (hC.deriv_uv_u s ⟨hs.1.le, hs.2.le.trans hu.2⟩ v hvIcc).differentiableAt
      |>.differentiableWithinAt
  have hderiv : ∀ s ∈ interior (Icc (0:ℝ) u), deriv (fun t => Dv F.r t v) s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    rw [(hC.deriv_uv_u s ⟨hs.1.le, hs.2.le.trans hu.2⟩ v hvIcc).deriv]
    exact hruv s ⟨hs.1.le, hs.2.le⟩
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) u) hcont hdiff hderiv
  have hle := hanti (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hle' : Dv F.r u v ≤ Dv F.r 0 v := hle
  rw [dv_r_neck_eq_zero hData hv] at hle'
  exact hle'

/-- 帽子の r_u の符号：u/√2 ∈ [0, π/2] なら deriv capR u ≤ 0。 -/
theorem capR_deriv_nonpos {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.pi / Real.sqrt 2) :
    deriv capR u ≤ 0 := by
  have hsqrtpos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hdiv0 : 0 ≤ u / Real.sqrt 2 := div_nonneg hu0 (le_of_lt hsqrtpos)
  have heq : Real.pi / 2 * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2))]
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hdivle : u / Real.sqrt 2 ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hsqrtpos, heq]
    exact hu
  have hsin : 0 ≤ Real.sin (u / Real.sqrt 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨hdiv0, le_trans hdivle (by linarith [Real.pi_pos])⟩
  have hcos : 0 ≤ Real.cos (u / Real.sqrt 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hdiv0], hdivle⟩
  rw [CFT.R1.capR_deriv]
  have hprod : 0 ≤ Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2) :=
    mul_nonneg (mul_nonneg (le_of_lt hsqrtpos) hsin) hcos
  linarith [hprod]

/-- r_uv ≤ 0 なら r_u ≤ 0（帽子からの単調性）。 -/
theorem du_r_nonpos_of_ruv_nonpos {F : WedgeFields} {a u v : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hruv : ∀ t ∈ Icc (0:ℝ) v, Duv F.r u t ≤ 0)
    (hu : u ∈ Ioo (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (ha : a ≤ Real.pi / Real.sqrt 2) :
    Du F.r u v ≤ 0 := by
  have hv0 : (0:ℝ) ≤ v := hv.1
  have huIcc : u ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hu
  have hcont : ContinuousOn (fun t => Du F.r u t) (Icc (0:ℝ) v) := by
    have hcomp : ContinuousOn (Function.uncurry (Du F.r) ∘ fun t => (u, t))
        (Icc (0:ℝ) v) := by
      apply hC.cont_u.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨huIcc, ⟨ht.1, ht.2.trans hv.2⟩⟩
    exact hcomp
  have hdiff : DifferentiableOn ℝ (fun t => Du F.r u t) (interior (Icc (0:ℝ) v)) := by
    rw [interior_Icc]
    intro t ht
    exact (hC.deriv_uv_v u huIcc t ⟨ht.1.le, ht.2.le.trans hv.2⟩).differentiableAt
      |>.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0:ℝ) v), deriv (fun s => Du F.r u s) t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    rw [(hC.deriv_uv_v u huIcc t ⟨ht.1.le, ht.2.le.trans hv.2⟩).deriv]
    exact hruv t ⟨ht.1.le, ht.2.le⟩
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) v) hcont hdiff hderiv
  have hle := hanti (Set.left_mem_Icc.mpr hv0) (Set.right_mem_Icc.mpr hv0) hv0
  have hle' : Du F.r u v ≤ Du F.r u 0 := hle
  rw [CFT.R1.Du_r_hat hData hu] at hle'
  exact le_trans hle' (capR_deriv_nonpos hu.1.le (le_trans hu.2.le ha))

/-- r_v ≤ 0 なら r ≤ 1（帽子からの単調性）。 -/
theorem r_le_one_of_dv_r_nonpos {F : WedgeFields} {a u v : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hDv : ∀ t ∈ Ioo (0:ℝ) v, Dv F.r u t ≤ 0)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a) :
    F.r u v ≤ 1 := by
  have hv0 : (0:ℝ) ≤ v := hv.1
  have hcont : ContinuousOn (fun t => F.r u t) (Icc (0:ℝ) v) := by
    have hcomp : ContinuousOn (Function.uncurry F.r ∘ fun t => (u, t))
        (Icc (0:ℝ) v) := by
      apply hC.cont.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨hu, ⟨ht.1, ht.2.trans hv.2⟩⟩
    exact hcomp
  have hdiff : DifferentiableOn ℝ (fun t => F.r u t) (interior (Icc (0:ℝ) v)) := by
    rw [interior_Icc]
    intro t ht
    exact (hC.deriv_v u hu t ⟨ht.1.le, ht.2.le.trans hv.2⟩).differentiableAt
      |>.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0:ℝ) v), deriv (fun s => F.r u s) t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    rw [(hC.deriv_v u hu t ⟨ht.1.le, ht.2.le.trans hv.2⟩).deriv]
    exact hDv t ht
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) v) hcont hdiff hderiv
  have hle := hanti (Set.left_mem_Icc.mpr hv0) (Set.right_mem_Icc.mpr hv0) hv0
  have hcap : F.r u 0 = capR u := (hData.1 u hu).1
  have hle' : F.r u v ≤ F.r u 0 := hle
  rw [hcap] at hle'
  have hcos : Real.cos (u / Real.sqrt 2) ^ 2 ≤ 1 := by
    have h := Real.sin_sq_add_cos_sq (u / Real.sqrt 2)
    nlinarith [sq_nonneg (Real.sin (u / Real.sqrt 2))]
  exact le_trans hle' hcos

/-- 符号の鎖の組立て：e ≤ 0 かつ r_u·r_v ≥ 0 かつ Ω ≥ 0 かつ r > 0 なら、
    内部の点で r_uv ≤ 0 かつ r_v ≤ 0 かつ r_u ≤ 0 かつ r ≤ 1。 -/
theorem r_sign_chain {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hE : ∀ u' ∈ Icc (0:ℝ) a, ∀ v' ∈ Icc (0:ℝ) a,
      (1 - F.W u' v' ^ 2) ^ 2 - F.r u' v' ^ 2 ≤ 0)
    (hRV : ∀ u' ∈ Icc (0:ℝ) a, ∀ v' ∈ Icc (0:ℝ) a,
      0 ≤ Du F.r u' v' * Dv F.r u' v')
    (hOm : ∀ u' ∈ Icc (0:ℝ) a, ∀ v' ∈ Icc (0:ℝ) a, 0 ≤ F.Om u' v')
    (hR : ∀ u' ∈ Icc (0:ℝ) a, ∀ v' ∈ Icc (0:ℝ) a, 0 < F.r u' v')
    (ha : a ≤ Real.pi / Real.sqrt 2)
    (hu : u ∈ Ioo (0:ℝ) a) (hv : v ∈ Ioo (0:ℝ) a) :
    Duv F.r u v ≤ 0 ∧ Dv F.r u v ≤ 0 ∧ Du F.r u v ≤ 0 ∧ F.r u v ≤ 1 := by
  have huIcc : u ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hu
  have hvIcc : v ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hv
  have hruv : ∀ u' ∈ Icc (0:ℝ) a, ∀ v' ∈ Icc (0:ℝ) a, Duv F.r u' v' ≤ 0 := by
    intro u' hu' v' hv'
    exact ruv_nonpos_of_e_nonpos hEqs hu' hv' (hE u' hu' v' hv') (hOm u' hu' v' hv')
      (hR u' hu' v' hv') (hRV u' hu' v' hv')
  have hruv_u : ∀ s ∈ Icc (0:ℝ) u, Duv F.r s v ≤ 0 := by
    intro s hs
    exact hruv s ⟨hs.1, hs.2.trans hu.2.le⟩ v hvIcc
  have hruv_v : ∀ t ∈ Icc (0:ℝ) v, Duv F.r u t ≤ 0 := by
    intro t ht
    exact hruv u huIcc t ⟨ht.1, ht.2.trans hv.2.le⟩
  have hDv : Dv F.r u v ≤ 0 := dv_r_nonpos_of_ruv_nonpos hData hC hruv_u huIcc hv
  have hDu : Du F.r u v ≤ 0 := du_r_nonpos_of_ruv_nonpos hData hC hruv_v hu hvIcc ha
  have hDv' : ∀ t ∈ Ioo (0:ℝ) v, Dv F.r u t ≤ 0 := by
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1.le, ht.2.le.trans hv.2.le⟩
    have hruv_t : ∀ s ∈ Icc (0:ℝ) u, Duv F.r s t ≤ 0 := by
      intro s hs
      exact hruv s ⟨hs.1, hs.2.trans hu.2.le⟩ t htIcc
    exact dv_r_nonpos_of_ruv_nonpos hData hC hruv_t huIcc ⟨ht.1, ht.2.trans hv.2⟩
  have hr1 : F.r u v ≤ 1 := r_le_one_of_dv_r_nonpos hData hC hDv' huIcc hvIcc
  exact ⟨hruv u huIcc v hvIcc, hDv, hDu, hr1⟩

end CFT.R2SignChain
