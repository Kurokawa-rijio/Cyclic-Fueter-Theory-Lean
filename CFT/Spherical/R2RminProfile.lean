import CFT.Spherical.R2CapProfiles
import CFT.Spherical.R2RiemannProfile3
import CFT.Spherical.R2SignChain

/-
  命題帳 R2（一般相対論の閉じ）第25段:
  R2-L18-leaf-B1-R-smin / RMINPROF —— rmin のプロファイルアンカーと
  smin の二脚輸送。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、W ∈ [0,1] の証明（B1-step）のための r の
  下界。区間演算 v14で
  無条件 [0,0.755]²・単調性条件付き [0,0.785]²・S_v ≥ 0 条件付き
  [0,0.81]² まで伸びたが、'b' 0.815 は収束した反復で rmin = 0.4884
  ≤ 1/2 のゲートのみが切れた（a²C = 1.425 は通過、Wmax = 0.7137）。
  smin 経路は構造的に行き詰まる：内側 rmin0 = 0.5030 から 1/2 までの
  予算は s で 0.0030 しかないのに、真の微分を使っても帯の輸送損失は
  2·rmax·capRu·d ≈ 0.0046 ある（capRu = √2 sinθ cosθ は帽子で厳密）。
  ゆるさは帯ではなく内側 rmin0 の継承である。

  この段の二つの改良（区間演算 v15 で実装・検証）:
  (A) RMINPROF：セルごとの r の下界 rlow = max(rmin, lb1, lb2, lb3)
      （lb1 = 帽子アンカー cos² − v·Rvmax、lb2 = 首アンカー 1 − u·Rumax、
      lb3 = Ruv プロファイル輸送アンカー）は各セルで r の有効な下界で、
      そのセル上の最小値 rmin_prof は [0,a]² 全体での r の下界になる。
      帽子・首の厳密データに錨を下ろすので、内側のゆるさを継承しない。
      角での lb1 の最小値は cos²(a/√2) − a·Rvmax（このモジュールの
      `r_ge_lb1_corner`・`r_ge_lb2_corner`・`r_ge_lb3_corner`）。
      'b' 0.815 では角の lb1 ≈ 0.70 − 0.815·0.129 ≈ 0.598 > 1/2。
  (B) SMIN2LEG：smin の輸送は角の二脚 (a0,a0) → (u,a0) → (u,v) の
      両方を課す。旧式は u 脚だけ（Rumax）で、角の正方形では v 脚
      （Rvmax）の分だけ過小評価していた。s 形の微分上界を使うので
      追加コストは小さい（'b' 0.815 で s で 0.0013）。
      （`smin_two_leg`、一脚版は `sq_transport_le`。）
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2RminProf

/-- (P0) 帽子半径 capR の単調性：u ≤ a（両方とも [0, π/√2]）なら
    capR a ≤ capR u。cos の [0, π] 上での反単調性から。 -/
theorem capR_le_of_le {u a : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ a)
    (ha : a / Real.sqrt 2 ≤ Real.pi / 2) :
    capR a ≤ capR u := by
  have hsqrtpos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hu2 : (0:ℝ) ≤ u / Real.sqrt 2 := div_nonneg hu0 (le_of_lt hsqrtpos)
  have ha2 : u / Real.sqrt 2 ≤ a / Real.sqrt 2 :=
    div_le_div_of_nonneg_right hua (le_of_lt hsqrtpos)
  have hcos : Real.cos (a / Real.sqrt 2) ≤ Real.cos (u / Real.sqrt 2) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hu2, le_trans ha2 (le_trans ha (by linarith [Real.pi_pos]))⟩ ⟨by linarith [Real.pi_pos], le_trans ha (by linarith [Real.pi_pos])⟩ ha2
  have hcos0 : (0:ℝ) ≤ Real.cos (a / Real.sqrt 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu2], ha⟩
  have hcos0' : (0:ℝ) ≤ Real.cos (u / Real.sqrt 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu2],
      le_trans ha2 ha⟩
  unfold capR
  exact pow_le_pow_left₀ hcos0 hcos 2

/-- (P1) lb1 の角での最小値：[0,a]² 上で capR u − v·Rvmax の最小値は
    角 (a,a) での capR a − a·Rvmax（Rvmax ≥ 0、capR の単調性）。 -/
theorem lb1_min_on_square {u v a Rvmax : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ a)
    (hv0 : 0 ≤ v) (hva : v ≤ a) (hRv0 : 0 ≤ Rvmax)
    (ha : a / Real.sqrt 2 ≤ Real.pi / 2) :
    capR a - a * Rvmax ≤ capR u - v * Rvmax := by
  have h1 := capR_le_of_le hu0 hua ha
  have h2 : v * Rvmax ≤ a * Rvmax := mul_le_mul_of_nonneg_right hva hRv0
  linarith [h1, h2]

/-- (P2) lb1 の角形：|r_v| ≤ Rvmax なら、[0,a]² 上で
    r(u,v) ≥ capR a − a·Rvmax。帽子データと (P1) から。 -/
theorem r_ge_lb1_corner {F : WedgeFields} {a u v Rvmax : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hrv : ∀ t ∈ Icc (0:ℝ) a, |Dv F.r u t| ≤ Rvmax)
    (hRv0 : 0 ≤ Rvmax) (ha : a / Real.sqrt 2 ≤ Real.pi / 2) :
    capR a - a * Rvmax ≤ F.r u v := by
  have h1 := CFT.R2CapProfiles.r_ge_cap_sub_rvmax hC hu hv hrv
  have hcap : F.r u 0 = capR u := (hData.1 u hu).1
  rw [hcap] at h1
  exact le_trans (lb1_min_on_square hu.1 hu.2 hv.1 hv.2 hRv0 ha) h1

/-- (P3) 首からの u 方向 FTC：|r_u| ≤ Rumax なら
    r(a0,v) − (u − a0)·Rumax ≤ r(u,v)。`r_ge_cap_sub_rvmax` の双対。 -/
theorem r_ge_neck_sub_rumax {F : WedgeFields} {a a0 u v Rumax : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (ha0 : a0 ∈ Icc (0:ℝ) a) (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (ha0u : a0 ≤ u)
    (hru : ∀ s ∈ Icc a0 u, |Du F.r s v| ≤ Rumax) :
    F.r a0 v - (u - a0) * Rumax ≤ F.r u v := by
  have hderiv : ∀ s ∈ Set.uIcc a0 u,
      HasDerivAt (fun t => F.r t v) (Du F.r s v) s := by
    intro s hs
    rw [Set.uIcc_of_le ha0u] at hs
    exact hC.deriv_u s ⟨ha0.1.trans hs.1, hs.2.trans hu.2⟩ v hv
  have hcont : ContinuousOn (fun t => Du F.r t v) (Icc a0 u) := by
    have hcomp : ContinuousOn (Function.uncurry (Du F.r) ∘ fun t => (t, v))
        (Icc a0 u) := by
      apply hC.cont_u.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro t ht
        exact ⟨⟨ha0.1.trans ht.1, ht.2.trans hu.2⟩, hv⟩
    exact hcomp
  have hint : IntervalIntegrable (fun t => Du F.r t v)
      MeasureTheory.volume a0 u :=
    hcont.intervalIntegrable_of_Icc ha0u
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_const : IntervalIntegrable (fun _ : ℝ => -Rumax)
      MeasureTheory.volume a0 u :=
    (continuous_const.neg).intervalIntegrable a0 u
  have hmono : (∫ _t in a0..u, (-Rumax))
      ≤ ∫ t in a0..u, Du F.r t v :=
    intervalIntegral.integral_mono_on ha0u hint_const hint (fun t ht => by
      have htIcc : t ∈ Icc a0 u := ⟨ht.1, ht.2⟩
      have h := hru t htIcc
      have h1 := (abs_le.mp h).1
      linarith [h1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [hFTC] at hmono
  linarith [hmono]

/-- (P4) lb2 の角形：|r_u| ≤ Rumax なら、[0,a]² 上で
    r(u,v) ≥ 1 − a·Rumax。首データ r(0,v) = 1 と (P3) から。 -/
theorem r_ge_lb2_corner {F : WedgeFields} {a u v Rumax : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hru : ∀ s ∈ Icc (0:ℝ) a, |Du F.r s v| ≤ Rumax)
    (hRu0 : 0 ≤ Rumax) :
    1 - a * Rumax ≤ F.r u v := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) a := ⟨le_rfl, hu.1.trans hu.2⟩
  have h1 := r_ge_neck_sub_rumax hC h0 hu hv hu.1 (fun s hs => hru s ⟨hs.1, hs.2.trans hu.2⟩)
  have hneck : F.r 0 v = 1 := (hData.2 v hv).1
  rw [hneck] at h1
  have h2 : u * Rumax ≤ a * Rumax := mul_le_mul_of_nonneg_right hu.2 hRu0
  simp only [sub_zero] at h1
  linarith [h1, h2]

/-- (P5) lb3 の角形：|r_uv| ≤ M(s)（M ≥ 0）なら、[0,a]² 上で
    r(u,v) ≥ capR a − a·∫₀^a M。R3b のプロファイル版と積分の単調性から。 -/
theorem r_ge_lb3_corner {F : WedgeFields} {a u v : ℝ} {M : ℝ → ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hRvInt : ∀ t ∈ Icc (0:ℝ) a, Dv F.r u t = ∫ s in (0:ℝ)..u, Duv F.r s t)
    (hMint : IntervalIntegrable M MeasureTheory.volume (0:ℝ) a)
    (hM : ∀ s ∈ Icc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) a, |Duv F.r s t| ≤ M s)
    (hM0 : ∀ s ∈ Icc (0:ℝ) a, 0 ≤ M s)
    (ha : a / Real.sqrt 2 ≤ Real.pi / 2) :
    capR a - a * (∫ s in (0:ℝ)..a, M s) ≤ F.r u v := by
  have ha0 : (0:ℝ) ≤ a := hu.1.trans hu.2
  have hMint_u : IntervalIntegrable M MeasureTheory.volume (0:ℝ) u := by
    apply hMint.mono_set
    rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le ha0]
    exact Set.Icc_subset_Icc le_rfl hu.2
  have h1 := CFT.R2RiemProf3.r_ge_cap_sub_ruv_profile hC hu hv hRvInt hMint_u
    (fun s hs t ht => hM s ⟨hs.1, hs.2.trans hu.2⟩ t ht)
  have hcap : F.r u 0 = capR u := (hData.1 u hu).1
  rw [hcap] at h1
  -- ∫₀^u M ≤ ∫₀^a M（M ≥ 0、区間の分割）。
  have hMint_ua : IntervalIntegrable M MeasureTheory.volume u a := by
    apply hMint.mono_set
    rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le ha0]
    exact Set.Icc_subset_Icc hu.1 le_rfl
  have hsplit : (∫ s in (0:ℝ)..a, M s)
      = (∫ s in (0:ℝ)..u, M s) + ∫ s in u..a, M s :=
    (intervalIntegral.integral_add_adjacent_intervals hMint_u hMint_ua).symm
  have hnn : (0:ℝ) ≤ ∫ s in u..a, M s := by
    have hz : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) MeasureTheory.volume u a :=
      (continuous_const).intervalIntegrable u a
    have hm := intervalIntegral.integral_mono_on hu.2 hz hMint_ua (fun s hs => by
      have hsIcc : s ∈ Icc (0:ℝ) a := ⟨hu.1.trans hs.1, hs.2⟩
      exact hM0 s hsIcc)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hm
    exact hm
  have hI : (∫ s in (0:ℝ)..u, M s) ≤ ∫ s in (0:ℝ)..a, M s := by
    rw [hsplit]; linarith [hnn]
  have h2 : v * (∫ s in (0:ℝ)..u, M s) ≤ a * (∫ s in (0:ℝ)..a, M s) := by
    have hI0 : (0:ℝ) ≤ ∫ s in (0:ℝ)..u, M s := by
      have hz : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) MeasureTheory.volume (0:ℝ) u :=
        (continuous_const).intervalIntegrable 0 u
      have hm := intervalIntegral.integral_mono_on hu.1 hz hMint_u (fun s hs => by
        have hsIcc : s ∈ Icc (0:ℝ) a := ⟨hs.1, hs.2.trans hu.2⟩
        exact hM0 s hsIcc)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hm
      exact hm
    exact mul_le_mul hv.2 hI hI0 ha0
  have h3 := capR_le_of_le hu.1 hu.2 ha
  linarith [h1, h2, h3]

/-- (P6) s = r² の一脚輸送：u 方向の FTC から
    |(r(u,v))² − (r(a0,v))²| ≤ 2·rmax·Rumax·(u − a0)。
    （v 方向も同じ形で使う。） -/
theorem sq_transport_le {F : WedgeFields} {a a0 u v rmax Rumax : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (ha0 : a0 ∈ Icc (0:ℝ) a) (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (ha0u : a0 ≤ u)
    (hru : ∀ s ∈ Icc a0 u, |Du F.r s v| ≤ Rumax)
    (hrm : ∀ s ∈ Icc a0 u, |F.r s v| ≤ rmax)
    (hrm0 : 0 ≤ rmax) :
    |(F.r u v) ^ 2 - (F.r a0 v) ^ 2| ≤ 2 * rmax * Rumax * (u - a0) := by
  have hderiv : ∀ s ∈ Set.uIcc a0 u,
      HasDerivAt (fun t => (F.r t v) ^ 2) (2 * F.r s v * Du F.r s v) s := by
    intro s hs
    rw [Set.uIcc_of_le ha0u] at hs
    exact ((hC.deriv_u s ⟨ha0.1.trans hs.1, hs.2.trans hu.2⟩ v hv).pow 2).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t => 2 * F.r t v * Du F.r t v) (Icc a0 u) := by
    have hc1 : ContinuousOn (fun t => F.r t v) (Icc a0 u) := by
      have hcomp : ContinuousOn (Function.uncurry F.r ∘ fun t => (t, v))
          (Icc a0 u) := by
        apply hC.cont.comp _ _
        · exact continuousOn_id.prod continuousOn_const
        · intro t ht
          exact ⟨⟨ha0.1.trans ht.1, ht.2.trans hu.2⟩, hv⟩
      exact hcomp
    have hc2 : ContinuousOn (fun t => Du F.r t v) (Icc a0 u) := by
      have hcomp : ContinuousOn (Function.uncurry (Du F.r) ∘ fun t => (t, v))
          (Icc a0 u) := by
        apply hC.cont_u.comp _ _
        · exact continuousOn_id.prod continuousOn_const
        · intro t ht
          exact ⟨⟨ha0.1.trans ht.1, ht.2.trans hu.2⟩, hv⟩
      exact hcomp
    exact (continuousOn_const.mul hc1).mul hc2
  have hint : IntervalIntegrable (fun t => 2 * F.r t v * Du F.r t v)
      MeasureTheory.volume a0 u :=
    hcont.intervalIntegrable_of_Icc ha0u
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_const : IntervalIntegrable (fun _ : ℝ => 2 * rmax * Rumax)
      MeasureTheory.volume a0 u :=
    (continuous_const).intervalIntegrable a0 u
  have hint_neg_const : IntervalIntegrable (fun _ : ℝ => -(2 * rmax * Rumax))
      MeasureTheory.volume a0 u :=
    (continuous_const.neg).intervalIntegrable a0 u
  have hle : (∫ t in a0..u, 2 * F.r t v * Du F.r t v)
      ≤ ∫ _t in a0..u, (2 * rmax * Rumax) :=
    intervalIntegral.integral_mono_on ha0u hint hint_const (fun t ht => by
      have htIcc : t ∈ Icc a0 u := ⟨ht.1, ht.2⟩
      have h1 := hru t htIcc
      have h2 := hrm t htIcc
      have h3 : 2 * F.r t v * Du F.r t v ≤ 2 * rmax * Rumax := by
        have habs : |2 * F.r t v * Du F.r t v| ≤ 2 * rmax * Rumax := by
          rw [abs_mul, abs_mul]
          have h4 : |(2:ℝ)| = 2 := abs_two
          rw [h4]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
            h1 (abs_nonneg _) (mul_nonneg (by norm_num) hrm0)
        exact le_trans (le_abs_self _) habs
      exact h3)
  have hge : (∫ _t in a0..u, (-(2 * rmax * Rumax)))
      ≤ ∫ t in a0..u, 2 * F.r t v * Du F.r t v :=
    intervalIntegral.integral_mono_on ha0u hint_neg_const hint (fun t ht => by
      have htIcc : t ∈ Icc a0 u := ⟨ht.1, ht.2⟩
      have h1 := hru t htIcc
      have h2 := hrm t htIcc
      have habs : |2 * F.r t v * Du F.r t v| ≤ 2 * rmax * Rumax := by
        rw [abs_mul, abs_mul]
        have h4 : |(2:ℝ)| = 2 := abs_two
        rw [h4]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
          h1 (abs_nonneg _) (mul_nonneg (by norm_num) hrm0)
      have h3 := (abs_le.mp habs).1
      linarith [h3])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle hge
  rw [hFTC] at hle hge
  rw [abs_le]
  constructor <;> linarith [hle, hge]

/-- (P6') s = r² の一脚輸送（v 方向）：(P6) の双対。 -/
theorem sq_transport_le_v {F : WedgeFields} {a a0 u v rmax Rvmax : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (ha0 : a0 ∈ Icc (0:ℝ) a) (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (ha0v : a0 ≤ v)
    (hrv : ∀ t ∈ Icc a0 v, |Dv F.r u t| ≤ Rvmax)
    (hrm : ∀ t ∈ Icc a0 v, |F.r u t| ≤ rmax)
    (hrm0 : 0 ≤ rmax) :
    |(F.r u v) ^ 2 - (F.r u a0) ^ 2| ≤ 2 * rmax * Rvmax * (v - a0) := by
  have hderiv : ∀ t ∈ Set.uIcc a0 v,
      HasDerivAt (fun s => (F.r u s) ^ 2) (2 * F.r u t * Dv F.r u t) t := by
    intro t ht
    rw [Set.uIcc_of_le ha0v] at ht
    exact ((hC.deriv_v u hu t ⟨ha0.1.trans ht.1, ht.2.trans hv.2⟩).pow 2).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t => 2 * F.r u t * Dv F.r u t) (Icc a0 v) := by
    have hc1 : ContinuousOn (fun t => F.r u t) (Icc a0 v) := by
      have hcomp : ContinuousOn (Function.uncurry F.r ∘ fun t => (u, t))
          (Icc a0 v) := by
        apply hC.cont.comp _ _
        · exact continuousOn_const.prod continuousOn_id
        · intro t ht
          exact ⟨hu, ⟨ha0.1.trans ht.1, ht.2.trans hv.2⟩⟩
      exact hcomp
    have hc2 : ContinuousOn (fun t => Dv F.r u t) (Icc a0 v) := by
      have hcomp : ContinuousOn (Function.uncurry (Dv F.r) ∘ fun t => (u, t))
          (Icc a0 v) := by
        apply hC.cont_v.comp _ _
        · exact continuousOn_const.prod continuousOn_id
        · intro t ht
          exact ⟨hu, ⟨ha0.1.trans ht.1, ht.2.trans hv.2⟩⟩
      exact hcomp
    exact (continuousOn_const.mul hc1).mul hc2
  have hint : IntervalIntegrable (fun t => 2 * F.r u t * Dv F.r u t)
      MeasureTheory.volume a0 v :=
    hcont.intervalIntegrable_of_Icc ha0v
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_const : IntervalIntegrable (fun _ : ℝ => 2 * rmax * Rvmax)
      MeasureTheory.volume a0 v :=
    (continuous_const).intervalIntegrable a0 v
  have hint_neg_const : IntervalIntegrable (fun _ : ℝ => -(2 * rmax * Rvmax))
      MeasureTheory.volume a0 v :=
    (continuous_const.neg).intervalIntegrable a0 v
  have hle : (∫ t in a0..v, 2 * F.r u t * Dv F.r u t)
      ≤ ∫ _t in a0..v, (2 * rmax * Rvmax) :=
    intervalIntegral.integral_mono_on ha0v hint hint_const (fun t ht => by
      have htIcc : t ∈ Icc a0 v := ⟨ht.1, ht.2⟩
      have h1 := hrv t htIcc
      have h2 := hrm t htIcc
      have habs : |2 * F.r u t * Dv F.r u t| ≤ 2 * rmax * Rvmax := by
        rw [abs_mul, abs_mul]
        have h4 : |(2:ℝ)| = 2 := abs_two
        rw [h4]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
          h1 (abs_nonneg _) (mul_nonneg (by norm_num) hrm0)
      exact le_trans (le_abs_self _) habs)
  have hge : (∫ _t in a0..v, (-(2 * rmax * Rvmax)))
      ≤ ∫ t in a0..v, 2 * F.r u t * Dv F.r u t :=
    intervalIntegral.integral_mono_on ha0v hint_neg_const hint (fun t ht => by
      have htIcc : t ∈ Icc a0 v := ⟨ht.1, ht.2⟩
      have h1 := hrv t htIcc
      have h2 := hrm t htIcc
      have habs : |2 * F.r u t * Dv F.r u t| ≤ 2 * rmax * Rvmax := by
        rw [abs_mul, abs_mul]
        have h4 : |(2:ℝ)| = 2 := abs_two
        rw [h4]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
          h1 (abs_nonneg _) (mul_nonneg (by norm_num) hrm0)
      have h3 := (abs_le.mp habs).1
      linarith [h3])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle hge
  rw [hFTC] at hle hge
  rw [abs_le]
  constructor <;> linarith [hle, hge]

/-- (P7) smin の二脚輸送：帯 [a0,a]² の角 (u,v) で
    (r(u,v))² ≥ (r(a0,a0))² − 2·rmax·(Rumax + Rvmax)·(a − a0)。
    二脚の経路 (a0,a0) → (u,a0) → (u,v) に (P6)(P6') を適用。 -/
theorem smin_two_leg {F : WedgeFields} {a a0 u v rmax Rumax Rvmax : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (ha0 : a0 ∈ Icc (0:ℝ) a) (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (ha0u : a0 ≤ u) (ha0v : a0 ≤ v)
    (hru : ∀ s ∈ Icc a0 a, |Du F.r s a0| ≤ Rumax)
    (hrv : ∀ t ∈ Icc a0 a, |Dv F.r u t| ≤ Rvmax)
    (hrm : ∀ s ∈ Icc a0 a, ∀ t ∈ Icc a0 a, |F.r s t| ≤ rmax)
    (hRu0 : 0 ≤ Rumax) (hRv0 : 0 ≤ Rvmax) (hrm0 : 0 ≤ rmax) :
    (F.r a0 a0) ^ 2 - 2 * rmax * (Rumax + Rvmax) * (a - a0)
      ≤ (F.r u v) ^ 2 := by
  have hu_a0 : u ∈ Icc a0 a := ⟨ha0u, hu.2⟩
  have hv_a0 : v ∈ Icc a0 a := ⟨ha0v, hv.2⟩
  have ha0_a0 : a0 ∈ Icc a0 a := ⟨le_rfl, ha0.2⟩
  have hleg1 := sq_transport_le hC ha0 hu ha0 ha0u
    (fun s hs => hru s ⟨hs.1, hs.2.trans hu.2⟩)
    (fun s hs => hrm s ⟨hs.1, hs.2.trans hu.2⟩ a0 ha0_a0) hrm0
  -- hleg1 : |(F.r u a0)^2 - (F.r a0 a0)^2| ≤ 2 rmax Rumax (u - a0)
  have hleg2 := sq_transport_le_v hC ha0 hu hv ha0v
    (fun t ht => hrv t ⟨ht.1, ht.2.trans hv.2⟩)
    (fun t ht => hrm u hu_a0 t ⟨ht.1, ht.2.trans hv.2⟩) hrm0
  -- hleg2 : |(F.r u v)^2 - (F.r u a0)^2| ≤ 2 rmax Rvmax (v - a0)
  have h1 := (abs_le.mp hleg1).1
  have h2 := (abs_le.mp hleg2).1
  have hdu : u - a0 ≤ a - a0 := by linarith [hu.2]
  have hdv : v - a0 ≤ a - a0 := by linarith [hv.2]
  have hda : (0:ℝ) ≤ a - a0 := by linarith [ha0.2, hu.1.trans hu.2]
  have e1 : 2 * rmax * Rumax * (u - a0) ≤ 2 * rmax * Rumax * (a - a0) :=
    mul_le_mul_of_nonneg_left hdu (mul_nonneg (mul_nonneg (by norm_num) hrm0) hRu0)
  have e2 : 2 * rmax * Rvmax * (v - a0) ≤ 2 * rmax * Rvmax * (a - a0) :=
    mul_le_mul_of_nonneg_left hdv (mul_nonneg (mul_nonneg (by norm_num) hrm0) hRv0)
  linarith [h1, h2, e1, e2]

/-- (P8) 組立て：帯の角での r の下界は smin の平方根とプロファイル
    アンカー（lb1・lb2）の最大値で抑えられる。 -/
theorem rmin_ge_max {F : WedgeFields} {a a0 u v rmin0 rmax Rumax Rvmax : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (ha0 : a0 ∈ Icc (0:ℝ) a) (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (ha0u : a0 ≤ u) (ha0v : a0 ≤ v)
    (hrv : ∀ t ∈ Icc (0:ℝ) a, |Dv F.r u t| ≤ Rvmax)
    (hru : ∀ s ∈ Icc (0:ℝ) a, |Du F.r s v| ≤ Rumax)
    (hru_band : ∀ s ∈ Icc a0 a, |Du F.r s a0| ≤ Rumax)
    (hrv_band : ∀ t ∈ Icc a0 a, |Dv F.r u t| ≤ Rvmax)
    (hrm : ∀ s ∈ Icc a0 a, ∀ t ∈ Icc a0 a, |F.r s t| ≤ rmax)
    (hRv0 : 0 ≤ Rvmax) (hRu0 : 0 ≤ Rumax) (hrm0 : 0 ≤ rmax)
    (hrmin0 : rmin0 ≤ F.r a0 a0) (hrmin00 : 0 ≤ rmin0)
    (hsmin : 0 ≤ rmin0 ^ 2 - 2 * rmax * (Rumax + Rvmax) * (a - a0))
    (hrpos : 0 ≤ F.r u v)
    (ha : a / Real.sqrt 2 ≤ Real.pi / 2) :
    max (Real.sqrt (rmin0 ^ 2 - 2 * rmax * (Rumax + Rvmax) * (a - a0)))
        (max (capR a - a * Rvmax) (1 - a * Rumax)) ≤ F.r u v := by
  have hsq : (F.r a0 a0) ^ 2 - 2 * rmax * (Rumax + Rvmax) * (a - a0)
      ≤ (F.r u v) ^ 2 :=
    smin_two_leg hC ha0 hu hv ha0u ha0v hru_band hrv_band hrm hRu0 hRv0 hrm0
  have hsq0 : rmin0 ^ 2 ≤ (F.r a0 a0) ^ 2 :=
    pow_le_pow_left₀ hrmin00 hrmin0 2
  have hsqrt : Real.sqrt (rmin0 ^ 2 - 2 * rmax * (Rumax + Rvmax) * (a - a0))
      ≤ F.r u v := by
    rw [Real.sqrt_le_left hrpos]
    linarith [hsq, hsq0]
  have hlb1 := r_ge_lb1_corner hData hC hu hv hrv hRv0 ha
  have hlb2 := r_ge_lb2_corner hData hC hu hv hru hRu0
  exact max_le hsqrt (max_le hlb1 hlb2)

end CFT.R2RminProf
