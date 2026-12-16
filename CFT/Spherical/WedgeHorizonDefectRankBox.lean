/-
  R2-L19f-box（R2 最終プッシュ）：組立て定理
  `CFT.WedgeDefectRank.cap_eventually_ne_zero_and_jacobian` の
  箱形への再局所化。

  大域版は仮定として大域の発展方程式 `WedgeEvolutionEqs`・大域の
  特性データ `HasWedgeData`・平面全体の `GlobalC2` の証人を取る。
  ここでは存在定理のパッケージが実際に与える箱形の仮定
    `WedgeEqsOn a b F`（方程式は箱 [0,a]×[0,b] の上だけ）、
    `WedgeDataOn a b F`（データは箱の 2 辺の上だけ）、
    `C2On a b F.r`・`C2On a b F.Om`・`C2On a b F.W`
    （箱の上での混合 C² 級。ただし C2Data は辺の点でも両側の
     HasDerivAt を仮定する）
  だけから、帽子アンカー (u₀, 0)（u₀ ∈ (0, min a 1)）の箱相対
  近傍で RN 版 S ≠ 0 かつ (r, W) のヤコビアン ≠ 0 を導く
  （`cap_ne_zero_and_jacobian_on`）。結論は箱の中での δ 形：
  箱の外（v < 0 側）については箱形の仮定は何も言わないので、
  全近傍の結論は箱形からは従わない——それがこの再局所化の
  正直な形である。大域版が使えるのは、強化版の存在定理
  (`wedge_local_existence_globalC2`) が GlobalC2 の証人を
  別途与えるからである。

  さらに系として、元の（強化されていない）存在定理
  `CFT.WedgeExist.wedge_local_existence` の解そのものに対して、
  RN 参照 (r₊, r₋) = (2, 1/2) では層の条件 capR u₀ ∉ {2, 1/2} が
  帽子データの評価 1/2 < capR u₀ < 1 から自動的に落ちることを
  含む形で結論を述べる（`exists_cap_ne_zero_and_jacobian_rn`）。

  部品はすべて大域版の証明の箱版である：
  - 角の横断微分 Dv F.r 0 0 = 0・Dv F.W 0 0 = 0 は、首データと
    C2Data の辺での微分から `edge_deriv_zero` で落とす。
  - 帽子面の Du の値は、C2Data の HasDerivAt と「箱の内部では
    データ関数と近傍一致すること」から落とす。
  - 光線 ODE と Rv ≡ 0 は [0, u₀] の上だけで平均値定理を回す。
  - S の連続性は ContinuousWithinAt 版を別途用意する
    （`defectSource_continuousWithinAt`）。
-/
import CFT.Spherical.WedgeHorizonDefectRank
import CFT.Spherical.WedgeUniqueness
import CFT.Junction.E2RayUniqueness

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeDefectTransport CFT.WedgeDefectSource CFT.RNLogDeriv
open CFT.WedgeUniq

namespace CFT.WedgeDefectRankBox

/-! ### 角の値（首データ＋辺での微分） -/

/-- 角での横断微分 Dv F.r 0 0 = 0（箱版）：首データ F.r 0 v = 1
    （v ∈ [0,b]）と C2Data の v 微分から `edge_deriv_zero` で従う。 -/
theorem Dv_r_corner_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {F : WedgeFields}
    (hData : WedgeDataOn a b F) (hCr : C2On a b F.r) :
    Dv F.r 0 0 = 0 := by
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have ha0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_refl 0, le_of_lt ha⟩
  have hd : HasDerivAt (fun s => F.r 0 s) (Dv F.r 0 0) 0 :=
    hCr.deriv_v 0 ha0 0 hb0
  have hd' : HasDerivAt (fun s => F.r 0 s - 1) (Dv F.r 0 0) 0 := by
    have h := hd.sub_const (1 : ℝ)
    simpa using h
  exact CFT.CharUniqueness.edge_deriv_zero hb hb0
    (fun t ht => by rw [(hData.2 t ht).1]; simp) hd'

/-- 角での横断微分 Dv F.W 0 0 = 0（箱版）：首データ F.W 0 v = 0 から。 -/
theorem Dv_W_corner_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {F : WedgeFields}
    (hData : WedgeDataOn a b F) (hCW : C2On a b F.W) :
    Dv F.W 0 0 = 0 := by
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have ha0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_refl 0, le_of_lt ha⟩
  have hd : HasDerivAt (fun s => F.W 0 s) (Dv F.W 0 0) 0 :=
    hCW.deriv_v 0 ha0 0 hb0
  exact CFT.CharUniqueness.edge_deriv_zero hb hb0
    (fun t ht => (hData.2 t ht).2.2) hd

/-! ### 帽子面の Du の値（箱版） -/

/-- 帽子面での Du r は帽子データの微分（箱版）：x ∈ (0, a) では
    Icc 0 a が x の近傍なので、切片関数は capR と近傍一致する。 -/
theorem Du_r_cap_on {a b : ℝ} (hb : 0 < b) {F : WedgeFields}
    (hData : WedgeDataOn a b F) (hCr : C2On a b F.r)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) a) :
    Du F.r x 0 = deriv capR x := by
  have hxI : x ∈ Icc (0 : ℝ) a := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have h1 : HasDerivAt (fun t => F.r t 0) (Du F.r x 0) x :=
    hCr.deriv_u x hxI 0 hb0
  have heq : (fun t => F.r t 0) =ᶠ[𝓝 x] capR :=
    eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun t ht => (hData.1 t ht).1
  have h2 : HasDerivAt capR (Du F.r x 0) x :=
    h1.congr_of_eventuallyEq heq.symm
  exact h2.unique (CFT.E2.e2_capR_hasDerivAt x)

/-- 帽子面での Du W は帽子データの微分 cos(x/√2)/√2（箱版）。 -/
theorem Du_W_cap_on {a b : ℝ} (hb : 0 < b) {F : WedgeFields}
    (hData : WedgeDataOn a b F) (hCW : C2On a b F.W)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) a) :
    Du F.W x 0 = cos (x / √2) / √2 := by
  have hxI : x ∈ Icc (0 : ℝ) a := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have h1 : HasDerivAt (fun t => F.W t 0) (Du F.W x 0) x :=
    hCW.deriv_u x hxI 0 hb0
  have heq : (fun t => F.W t 0) =ᶠ[𝓝 x] capW :=
    eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun t ht => (hData.1 t ht).2.2
  have h2 : HasDerivAt capW (Du F.W x 0) x :=
    h1.congr_of_eventuallyEq heq.symm
  have hderiv : deriv capW x = cos (x / √2) / √2 := by
    have hlin : HasDerivAt (fun u' => u' / √2) (1 / √2) x := by
      simpa using (hasDerivAt_id x).div_const √2
    have hsin : HasDerivAt (fun u' => sin (u' / √2))
        (cos (x / √2) * (1 / √2)) x := by
      have h := (hasDerivAt_sin (x / √2)).comp x hlin
      simpa [Function.comp] using h
    have hd := hsin.deriv
    have hcap : deriv capW x = deriv (fun u' => sin (u' / √2)) x := rfl
    rw [hcap, hd]
    ring
  rw [← hderiv]
  exact h2.deriv.symm

/-! ### 光線 ODE と Rv ≡ 0（箱版、[0, u₀] の上だけ） -/

/-- 光線 v = 0 上の Rv の ODE（箱版）：方程式とデータは
    x ∈ (0, a) の範囲でのみ使う。 -/
theorem ray_rv_ode_on {a b : ℝ} (hb : 0 < b) {F : WedgeFields}
    (hEv : WedgeEqsOn a b F) (hData : WedgeDataOn a b F)
    (hCr : C2On a b F.r) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) a)
    (hR : capR x ≠ 0) :
    deriv (fun u' => Dv F.r u' 0) x
      = -(deriv capR x / capR x) * Dv F.r x 0 := by
  have hxI : x ∈ Icc (0 : ℝ) a := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have hev := (hEv x hxI 0 hb0).1
  have hOm : F.Om x 0 = capOm x := (hData.1 x hxI).2.1
  have hW : F.W x 0 = capW x := (hData.1 x hxI).2.2
  have hFr : F.r x 0 = capR x := (hData.1 x hxI).1
  have hDu : Du F.r x 0 = deriv capR x := Du_r_cap_on hb hData hCr hx
  have hDuv : Duv F.r x 0 = deriv (fun u' => Dv F.r u' 0) x := rfl
  rw [hDuv, hOm, hW, hDu, hFr] at hev
  rw [hev]
  have h1w : 1 - capW x ^ 2 = capR x := CFT.E2.e2_capW_sq x
  have hOmR : capOm x = capR x := rfl
  have hrhs : rhsR (capOm x) (capW x) (deriv capR x) (Dv F.r x 0) (capR x)
      = -(deriv capR x / capR x) * Dv F.r x 0 := by
    simp only [rhsR, hOmR, h1w]
    rw [div_self (pow_ne_zero 2 hR)]
    field_simp
  exact hrhs

/-- 1 < π/√2（帽子アンカーの範囲の確認に使う）。 -/
theorem one_lt_pi_div_sqrt2 : (1 : ℝ) < π / √2 := by
  have hsq2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hsq2pos]
  have hsq2lt2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num
  linarith [Real.pi_gt_three, hsq2lt2]

/-- 光線 v = 0 上で Rv(u₀) = 0（箱版）：積分因子 P = capR·Rv の
    微分が [0, u₀] の内部で 0、P(0) = 0 から従う。 -/
theorem ray_rv_eq_zero_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : WedgeFields}
    (hEv : WedgeEqsOn a b F) (hData : WedgeDataOn a b F)
    (hCr : C2On a b F.r)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) (min a 1)) :
    Dv F.r u₀ 0 = 0 := by
  have hu0a : u₀ < a := lt_of_lt_of_le hu.2 (min_le_left a 1)
  have hu01 : u₀ < 1 := lt_of_lt_of_le hu.2 (min_le_right a 1)
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have hIoo : ∀ x ∈ Ioo (0 : ℝ) u₀, x ∈ Ioo (-(π / √2)) (π / √2) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < π / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
      linarith [hx.1]
    · calc x < u₀ := hx.2
        _ < 1 := hu01
        _ < π / √2 := one_lt_pi_div_sqrt2
  set P : ℝ → ℝ := fun u' => capR u' * Dv F.r u' 0 with hPdef
  have hRvAt : ∀ x ∈ Icc (0 : ℝ) a,
      HasDerivAt (fun t => Dv F.r t 0) (Duv F.r x 0) x :=
    fun x hx => hCr.deriv_uv_u x hx 0 hb0
  have hP0 : P 0 = 0 := by
    simp only [hPdef]
    rw [Dv_r_corner_on ha hb hData hCr, mul_zero]
  have hdiff : ∀ x ∈ Icc (0 : ℝ) u₀, DifferentiableAt ℝ P x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) a := ⟨hx.1, le_trans hx.2 (le_of_lt hu0a)⟩
    exact ((CFT.E2.e2_capR_hasDerivAt x).mul (hRvAt x hxI)).differentiableAt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u₀, HasDerivAt P 0 x := by
    intro x hx
    have hxIoo : x ∈ Ioo (0 : ℝ) a := ⟨hx.1, lt_trans hx.2 hu0a⟩
    have hxI : x ∈ Icc (0 : ℝ) a := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
    have hR : capR x ≠ 0 := CFT.E2.e2_capR_ne_zero_of_mem_Ioo (hIoo x hx)
    have hcap : HasDerivAt capR (deriv capR x) x := CFT.E2.e2_capR_hasDerivAt x
    have hrv : HasDerivAt (fun u' => Dv F.r u' 0)
        (deriv (fun u' => Dv F.r u' 0) x) x := (hRvAt x hxI).differentiableAt.hasDerivAt
    have hmul := hcap.mul hrv
    have hode := ray_rv_ode_on hb hEv hData hCr hxIoo hR
    rw [hode] at hmul
    have hval : deriv capR x * Dv F.r x 0
        + capR x * (-(deriv capR x / capR x) * Dv F.r x 0) = 0 := by
      field_simp
      ring
    rwa [hval] at hmul
  have hPeq : P u₀ = P 0 := by
    have hdiffOn : DifferentiableOn ℝ P (Icc 0 u₀) :=
      fun x hx => (hdiff x hx).differentiableWithinAt
    have hcont : ContinuousOn P (Icc 0 u₀) := hdiffOn.continuousOn
    obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope P (fun _ => 0) hu.1 hcont hderiv
    change (0 : ℝ) = (P u₀ - P 0) / (u₀ - 0) at hceq
    have hsub : P u₀ - P 0 = 0 := by
      have hne : (u₀ : ℝ) - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu.1)
      exact (div_eq_zero_iff.mp hceq.symm).resolve_right hne
    linarith
  have hPu : P u₀ = 0 := by rw [hPeq, hP0]
  have hR0 : capR u₀ ≠ 0 := by
    apply CFT.E2.e2_capR_ne_zero_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < π / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
      linarith [hu.1]
    · calc u₀ < 1 := hu01
        _ < π / √2 := one_lt_pi_div_sqrt2
  have hPu' : capR u₀ * Dv F.r u₀ 0 = 0 := hPu
  exact (mul_eq_zero.mp hPu').resolve_left hR0

/-! ### 帽子面の Dv W と S の値、ヤコビアン（箱版） -/

/-- 光線 v = 0 上の横断微分 Dv W の帽子値（箱版）：
    Dv F.W u₀ 0 = (√2/2)(1 − cos(u₀/√2))。
    ∂_u(Dv W) = rhsW を帽子上で積分し、角の値 0 から決まる。 -/
theorem Dv_W_cap_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {F : WedgeFields}
    (hEv : WedgeEqsOn a b F) (hData : WedgeDataOn a b F)
    (hCW : C2On a b F.W)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) (min a 1)) :
    Dv F.W u₀ 0 = (√2 / 2) * (1 - cos (u₀ / √2)) := by
  have hu0a : u₀ < a := lt_of_lt_of_le hu.2 (min_le_left a 1)
  have hu01 : u₀ < 1 := lt_of_lt_of_le hu.2 (min_le_right a 1)
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  set φ : ℝ → ℝ := fun u' => (√2 / 2) * (1 - cos (u' / √2)) with hφdef
  have hφder : ∀ x : ℝ, HasDerivAt φ ((1 / 2) * sin (x / √2)) x := by
    intro x
    have hlin : HasDerivAt (fun u' => u' / √2) (1 / √2) x := by
      simpa using (hasDerivAt_id x).div_const √2
    have hcos : HasDerivAt (fun u' => cos (u' / √2))
        (-sin (x / √2) * (1 / √2)) x := by
      have h := (hasDerivAt_cos (x / √2)).comp x hlin
      simpa [Function.comp] using h
    have h1 : HasDerivAt (fun u' => 1 - cos (u' / √2))
        (sin (x / √2) * (1 / √2)) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub hcos
      simpa using h
    have h2 := h1.const_mul (√2 / 2)
    have hval : √2 / 2 * (sin (x / √2) * (1 / √2)) = (1 / 2) * sin (x / √2) := by
      have hs : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp
      ring
    rw [hval] at h2
    exact h2
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u₀,
      deriv (fun u' => Dv F.W u' 0) x = (1 / 2) * sin (x / √2) := by
    intro x hx
    have hxIoo : x ∈ Ioo (0 : ℝ) a := ⟨hx.1, lt_trans hx.2 hu0a⟩
    have hxI : x ∈ Icc (0 : ℝ) a := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
    have h1 : deriv (fun u' => Dv F.W u' 0) x = Duv F.W x 0 := rfl
    rw [h1, (hEv x hxI 0 hb0).2.2, (hData.1 x hxI).1, (hData.1 x hxI).2.1,
      (hData.1 x hxI).2.2]
    apply CFT.WedgeDefectRank.rhsW_cap
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < π / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
      linarith [hx.1]
    · calc x < u₀ := hx.2
        _ < 1 := hu01
        _ < π / √2 := one_lt_pi_div_sqrt2
  have hwder : ∀ x ∈ Ioo (0 : ℝ) u₀,
      HasDerivAt (fun u' => Dv F.W u' 0) ((1 / 2) * sin (x / √2)) x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) a :=
      ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) (le_of_lt hu0a)⟩
    have hd : DifferentiableAt ℝ (fun u' => Dv F.W u' 0) x :=
      (hCW.deriv_uv_u x hxI 0 hb0).differentiableAt
    rw [← hderiv x hx]
    exact hd.hasDerivAt
  set P : ℝ → ℝ := fun u' => Dv F.W u' 0 - φ u' with hPdef
  have hhder : ∀ x ∈ Ioo (0 : ℝ) u₀, HasDerivAt P 0 x := by
    intro x hx
    have h := (hwder x hx).sub (hφder x)
    simpa using h
  have hhdiff : ∀ x ∈ Icc (0 : ℝ) u₀, DifferentiableAt ℝ P x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) a := ⟨hx.1, le_trans hx.2 (le_of_lt hu0a)⟩
    have h1 : DifferentiableAt ℝ (fun u' => Dv F.W u' 0) x :=
      (hCW.deriv_uv_u x hxI 0 hb0).differentiableAt
    exact h1.sub (hφder x).differentiableAt
  have hwv0 : Dv F.W 0 0 = 0 := Dv_W_corner_on ha hb hData hCW
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  have hP0 : P 0 = 0 := by rw [hPdef]; simp [hwv0, hφ0]
  have hPeq : P u₀ = P 0 := by
    have hdiffOn : DifferentiableOn ℝ P (Icc 0 u₀) :=
      fun x hx => (hhdiff x hx).differentiableWithinAt
    have hcont : ContinuousOn P (Icc 0 u₀) := hdiffOn.continuousOn
    obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope P (fun _ => 0) hu.1 hcont hhder
    change (0 : ℝ) = (P u₀ - P 0) / (u₀ - 0) at hceq
    have hsub : P u₀ - P 0 = 0 := by
      have hne : (u₀ : ℝ) - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu.1)
      exact (div_eq_zero_iff.mp hceq.symm).resolve_right hne
    linarith
  have hPu : P u₀ = 0 := by rw [hPeq, hP0]
  have hsub : Dv F.W u₀ 0 - φ u₀ = 0 := hPu
  have hφu : φ u₀ = (√2 / 2) * (1 - cos (u₀ / √2)) := by simp only [hφdef]
  linarith

/-- 帽子面でのソース項の値（箱版）：S(u₀, 0) = −1 / r(u₀, 0)
    （任意の g, g'）。 -/
theorem defectSource_cap_slice_eq_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : WedgeFields} {g g' : ℝ → ℝ}
    (hEv : WedgeEqsOn a b F) (hData : WedgeDataOn a b F)
    (hCr : C2On a b F.r)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) (min a 1)) :
    defectSource F g g' u₀ 0 = -1 / (F.r u₀ 0) := by
  have huI : u₀ ∈ Icc (0 : ℝ) a :=
    ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) (min_le_left a 1)⟩
  have hrv : Dv F.r u₀ 0 = 0 := ray_rv_eq_zero_on ha hb hEv hData hCr hu
  have hr0 : F.r u₀ 0 = capR u₀ := (hData.1 u₀ huI).1
  have hOm : F.Om u₀ 0 = capR u₀ := (hData.1 u₀ huI).2.1
  have hW : F.W u₀ 0 = capW u₀ := (hData.1 u₀ huI).2.2
  have hcapR : capR u₀ ≠ 0 := by
    apply CFT.E2.e2_capR_ne_zero_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < π / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
      linarith [hu.1]
    · calc u₀ < 1 := lt_of_lt_of_le hu.2 (min_le_right a 1)
        _ < π / √2 := one_lt_pi_div_sqrt2
  have hr : F.r u₀ 0 ≠ 0 := hr0.symm ▸ hcapR
  rw [defectSource_eq hr, hr0, hOm, hW, hrv,
    CFT.WedgeDefectCapSlice.one_sub_capW_sq]
  field_simp
  ring

/-- 帽子面での (r, W) のヤコビアン行列式は箱版の仮定でも
    u₀ ∈ (0, min a 1) で消えない。 -/
theorem jacobian_cap_ne_zero_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : WedgeFields}
    (hEv : WedgeEqsOn a b F) (hData : WedgeDataOn a b F)
    (hCr : C2On a b F.r) (hCW : C2On a b F.W)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) (min a 1)) :
    Du F.r u₀ 0 * Dv F.W u₀ 0 - Dv F.r u₀ 0 * Du F.W u₀ 0 ≠ 0 := by
  have hu0a : u₀ < a := lt_of_lt_of_le hu.2 (min_le_left a 1)
  have huIoo : u₀ ∈ Ioo (0 : ℝ) a := ⟨hu.1, hu0a⟩
  have hrv : Dv F.r u₀ 0 = 0 := ray_rv_eq_zero_on ha hb hEv hData hCr hu
  have hDu : Du F.r u₀ 0 = -√2 * sin (u₀ / √2) * cos (u₀ / √2) := by
    rw [Du_r_cap_on hb hData hCr huIoo, CFT.WedgeDefectRank.deriv_capR_eq]
  have hDv : Dv F.W u₀ 0 = (√2 / 2) * (1 - cos (u₀ / √2)) :=
    Dv_W_cap_on ha hb hEv hData hCW hu
  have hDuW : Du F.W u₀ 0 = cos (u₀ / √2) / √2 := Du_W_cap_on hb hData hCW huIoo
  rw [hrv, hDu, hDv, hDuW, zero_mul, sub_zero]
  have hθ1 : (0 : ℝ) < u₀ / √2 := div_pos hu.1 (Real.sqrt_pos.mpr (by norm_num))
  have hθ2 : u₀ / √2 < π / 2 := by
    have h1 : u₀ / √2 < (π / √2) / √2 := by
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr (by norm_num))
      calc u₀ < 1 := lt_of_lt_of_le hu.2 (min_le_right a 1)
        _ < π / √2 := one_lt_pi_div_sqrt2
    rwa [div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have hsin : 0 < sin (u₀ / √2) :=
    Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [hθ2, Real.pi_pos])
  have hcos : 0 < cos (u₀ / √2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ1], hθ2⟩
  have h1mc : 0 < 1 - cos (u₀ / √2) := by
    have hlt : cos (u₀ / √2) < cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
        (by linarith [hθ2, Real.pi_pos]) hθ1
    simpa using hlt
  have hne1 : -√2 * sin (u₀ / √2) * cos (u₀ / √2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by norm_num))) hsin.ne') hcos.ne'
  have hne2 : (√2 / 2) * (1 - cos (u₀ / √2)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num))
      h1mc.ne'
  exact mul_ne_zero hne1 hne2

/-! ### S の箱相対連続性（ContinuousWithinAt 版） -/

/-- `rhsR` の箱相対連続性（`rhsR_continuousAt` の WithinAt 版）。 -/
theorem rhsR_continuousWithinAt {F : WedgeFields} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hOm : ContinuousWithinAt (fun q : ℝ × ℝ => F.Om q.1 q.2) s p)
    (hW : ContinuousWithinAt (fun q : ℝ × ℝ => F.W q.1 q.2) s p)
    (hru : ContinuousWithinAt (fun q : ℝ × ℝ => Du F.r q.1 q.2) s p)
    (hrv : ContinuousWithinAt (fun q : ℝ × ℝ => Dv F.r q.1 q.2) s p)
    (hr : ContinuousWithinAt (fun q : ℝ × ℝ => F.r q.1 q.2) s p)
    (hr0 : F.r p.1 p.2 ≠ 0) :
    ContinuousWithinAt (fun q : ℝ × ℝ => rhsR (F.Om q.1 q.2) (F.W q.1 q.2)
      (Du F.r q.1 q.2) (Dv F.r q.1 q.2) (F.r q.1 q.2)) s p := by
  have hr2ne : (F.r p.1 p.2) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hW2 : ContinuousWithinAt (fun q : ℝ × ℝ => (F.W q.1 q.2) ^ 2) s p := hW.pow 2
  have h1m : ContinuousWithinAt (fun q : ℝ × ℝ => 1 - (F.W q.1 q.2) ^ 2) s p :=
    continuousWithinAt_const.sub hW2
  have hsq : ContinuousWithinAt (fun q : ℝ × ℝ => (1 - (F.W q.1 q.2) ^ 2) ^ 2) s p :=
    h1m.pow 2
  have hdiv : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 2) s p :=
    hsq.div (hr.pow 2) hr2ne
  have hsub : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 2 - 1) s p :=
    hdiv.sub continuousWithinAt_const
  have hfirst : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1 / 2) * F.Om q.1 q.2
        * ((1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 2 - 1)
        / F.r q.1 q.2) s p :=
    ((continuousWithinAt_const.mul hOm).mul hsub).div hr hr0
  have hsecond : ContinuousWithinAt (fun q : ℝ × ℝ =>
      Du F.r q.1 q.2 * Dv F.r q.1 q.2 / F.r q.1 q.2) s p :=
    (hru.mul hrv).div hr hr0
  have h := hfirst.sub hsecond
  unfold rhsR
  exact h

/-- S の箱相対連続性（`defectSource_continuousAt` の WithinAt 版）：
    成分の箱相対連続性と r ≠ 0、g, g′ の r での連続性から従う。 -/
theorem defectSource_continuousWithinAt {F : WedgeFields} {g g' : ℝ → ℝ}
    {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hOm : ContinuousWithinAt (fun q : ℝ × ℝ => F.Om q.1 q.2) s p)
    (hr : ContinuousWithinAt (fun q : ℝ × ℝ => F.r q.1 q.2) s p)
    (hW : ContinuousWithinAt (fun q : ℝ × ℝ => F.W q.1 q.2) s p)
    (hru : ContinuousWithinAt (fun q : ℝ × ℝ => Du F.r q.1 q.2) s p)
    (hrv : ContinuousWithinAt (fun q : ℝ × ℝ => Dv F.r q.1 q.2) s p)
    (hr0 : F.r p.1 p.2 ≠ 0)
    (hg : ContinuousAt g (F.r p.1 p.2))
    (hg' : ContinuousAt g' (F.r p.1 p.2)) :
    ContinuousWithinAt (fun q : ℝ × ℝ => defectSource F g g' q.1 q.2) s p := by
  have hr2ne : (F.r p.1 p.2) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hr4ne : (F.r p.1 p.2) ^ 4 ≠ 0 := pow_ne_zero 4 hr0
  have hgc : ContinuousWithinAt (fun q : ℝ × ℝ => g (F.r q.1 q.2)) s p :=
    hg.comp_continuousWithinAt (f := fun q : ℝ × ℝ => F.r q.1 q.2) hr
  have hgc' : ContinuousWithinAt (fun q : ℝ × ℝ => g' (F.r q.1 q.2)) s p :=
    hg'.comp_continuousWithinAt (f := fun q : ℝ × ℝ => F.r q.1 q.2) hr
  have hRHS : ContinuousWithinAt (fun q : ℝ × ℝ => rhsR (F.Om q.1 q.2)
      (F.W q.1 q.2) (Du F.r q.1 q.2) (Dv F.r q.1 q.2) (F.r q.1 q.2)) s p :=
    rhsR_continuousWithinAt hOm hW hru hrv hr hr0
  have hA : ContinuousWithinAt (fun q : ℝ × ℝ =>
      F.Om q.1 q.2 / (F.r q.1 q.2) ^ 2) s p :=
    hOm.div (hr.pow 2) hr2ne
  have hB : ContinuousWithinAt (fun q : ℝ × ℝ =>
      2 * Du F.r q.1 q.2 * Dv F.r q.1 q.2 / (F.r q.1 q.2) ^ 2) s p :=
    ((continuousWithinAt_const.mul hru).mul hrv).div (hr.pow 2) hr2ne
  have hW2 : ContinuousWithinAt (fun q : ℝ × ℝ => (F.W q.1 q.2) ^ 2) s p := hW.pow 2
  have h1m : ContinuousWithinAt (fun q : ℝ × ℝ => 1 - (F.W q.1 q.2) ^ 2) s p :=
    continuousWithinAt_const.sub hW2
  have hsq : ContinuousWithinAt (fun q : ℝ × ℝ => (1 - (F.W q.1 q.2) ^ 2) ^ 2) s p :=
    h1m.pow 2
  have hC : ContinuousWithinAt (fun q : ℝ × ℝ =>
      2 * F.Om q.1 q.2 * (1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 4) s p :=
    ((continuousWithinAt_const.mul hOm).mul hsq).div (hr.pow 4) hr4ne
  have hD : ContinuousWithinAt (fun q : ℝ × ℝ =>
      g' (F.r q.1 q.2) * Dv F.r q.1 q.2 * Du F.r q.1 q.2) s p :=
    (hgc'.mul hrv).mul hru
  have hE : ContinuousWithinAt (fun q : ℝ × ℝ => g (F.r q.1 q.2)
      * rhsR (F.Om q.1 q.2) (F.W q.1 q.2) (Du F.r q.1 q.2) (Dv F.r q.1 q.2)
        (F.r q.1 q.2)) s p :=
    hgc.mul hRHS
  have h := ((hA.add hB).sub hC).sub (hD.add hE)
  unfold defectSource
  exact h

/-! ### 組立て（L19f-box の完結形） -/

/-- 組立て（箱版）：箱形の仮定（`WedgeEqsOn`・`WedgeDataOn`・
    箱の上での C² 性）だけから、u₀ ∈ (0, min a 1) の帽子点
    (u₀, 0) の箱相対近傍全体で RN 版 S ≠ 0 かつ (r, W) の
    ヤコビアン ≠ 0 が成り立つ。結論は δ 形で述べる：
    ある δ > 0 があって、箱の中の点 (u, v) で |u − u₀| < δ
    かつ |v| < δ なら両方が成り立つ。したがって S ≡ 0 は
    箱とこの近傍の共通部分を含む集合では成り立たず、解の像は
    そこでは判別式軌跡 {F₃ = 0} に入らない。 -/
theorem cap_ne_zero_and_jacobian_on {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : WedgeFields} {rp rm : ℝ}
    (hEv : WedgeEqsOn a b F) (hData : WedgeDataOn a b F)
    (hCr : C2On a b F.r) (hCOm : C2On a b F.Om) (hCW : C2On a b F.W)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) (min a 1))
    (hrp : capR u₀ ≠ rp) (hrm : capR u₀ ≠ rm) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b,
      |u - u₀| < δ → |v| < δ →
      defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) u v ≠ 0
      ∧ Du F.r u v * Dv F.W u v - Dv F.r u v * Du F.W u v ≠ 0 := by
  set s : Set (ℝ × ℝ) := Icc 0 a ×ˢ Icc 0 b with hsdef
  have huI : u₀ ∈ Icc (0 : ℝ) a :=
    ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) (min_le_left a 1)⟩
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_refl 0, le_of_lt hb⟩
  have hp : (u₀, (0 : ℝ)) ∈ s := ⟨huI, hb0⟩
  have hu01 : u₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right a 1)⟩
  have hr00 : F.r u₀ 0 = capR u₀ := (hData.1 u₀ huI).1
  have hr0 : F.r u₀ 0 ≠ 0 := by
    rw [hr00]
    exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
      (CFT.WedgeDefectRank.capR_gt_half hu01))
  have hrp' : F.r u₀ 0 ≠ rp := by rw [hr00]; exact hrp
  have hrm' : F.r u₀ 0 ≠ rm := by rw [hr00]; exact hrm
  have hScont : ContinuousWithinAt (fun q : ℝ × ℝ =>
      defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) q.1 q.2)
      s (u₀, 0) :=
    defectSource_continuousWithinAt
      (hCOm.cont (u₀, 0) hp) (hCr.cont (u₀, 0) hp) (hCW.cont (u₀, 0) hp)
      (hCr.cont_u (u₀, 0) hp) (hCr.cont_v (u₀, 0) hp) hr0
      (rnLogDeriv_hasDerivAt hr0 hrp' hrm').continuousAt
      (CFT.WedgeDefectSourceDeriv.rnLogDeriv'_hasDerivAt hr0 hrp' hrm').continuousAt
  have hSneg : defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) u₀ 0 < 0 := by
    have hval := defectSource_cap_slice_eq_on ha hb hEv hData hCr hu
      (g := rnLogDeriv rp rm) (g' := rnLogDeriv' rp rm)
    rw [hval]
    have hpos : (0 : ℝ) < F.r u₀ 0 := by
      rw [hr00]
      exact lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
        (CFT.WedgeDefectRank.capR_gt_half hu01)
    exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos
  have hSval : defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) u₀ 0 ≠ 0 :=
    ne_of_lt hSneg
  have hJcont : ContinuousWithinAt (fun q : ℝ × ℝ =>
      Du F.r q.1 q.2 * Dv F.W q.1 q.2
        - Dv F.r q.1 q.2 * Du F.W q.1 q.2) s (u₀, 0) :=
    ((hCr.cont_u (u₀, 0) hp).mul (hCW.cont_v (u₀, 0) hp)).sub
      ((hCr.cont_v (u₀, 0) hp).mul (hCW.cont_u (u₀, 0) hp))
  have hJval : Du F.r u₀ 0 * Dv F.W u₀ 0 - Dv F.r u₀ 0 * Du F.W u₀ 0 ≠ 0 :=
    jacobian_cap_ne_zero_on ha hb hEv hData hCr hCW hu
  obtain ⟨δS, hδSpos, hSδ⟩ := Metric.continuousWithinAt_iff.mp hScont
    _ (abs_pos.mpr hSval)
  obtain ⟨δJ, hδJpos, hJδ⟩ := Metric.continuousWithinAt_iff.mp hJcont
    _ (abs_pos.mpr hJval)
  refine ⟨min δS δJ, lt_min hδSpos hδJpos, fun u huI' v hvI huδ hvδ => ?_⟩
  have hmem : (u, v) ∈ s := ⟨huI', hvI⟩
  have hdist : dist (u, v) (u₀, (0 : ℝ)) < min δS δJ := by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    exact max_lt huδ hvδ
  have hdistS : dist (u, v) (u₀, (0 : ℝ)) < δS := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistJ : dist (u, v) (u₀, (0 : ℝ)) < δJ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hSne : defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) u v ≠ 0 := by
    intro hzero
    have h1 := hSδ hmem hdistS
    simp only [Real.dist_eq, hzero, zero_sub, abs_neg] at h1
    exact lt_irrefl _ h1
  have hJne : Du F.r u v * Dv F.W u v - Dv F.r u v * Du F.W u v ≠ 0 := by
    intro hzero
    have h1 := hJδ hmem hdistJ
    simp only [Real.dist_eq, hzero, zero_sub, abs_neg] at h1
    exact lt_irrefl _ h1
  exact ⟨hSne, hJne⟩

/-- 系：元の存在定理 `wedge_local_existence` の解そのものに
    対して、RN 参照 (r₊, r₋) = (2, 1/2) の組立てが箱形で成り立つ。
    層の条件 capR u₀ ≠ 2・≠ 1/2 は帽子データの評価
    1/2 < capR u₀ < 1（u₀ ∈ (0, 1)）から自動的に従う。 -/
theorem exists_cap_ne_zero_and_jacobian_rn :
    ∃ ε > 0, ∃ F : WedgeFields, WedgeEqsOn ε ε F ∧ WedgeDataOn ε ε F
      ∧ ∀ u₀ ∈ Ioo (0 : ℝ) (min ε 1), ∃ δ > 0,
        ∀ u ∈ Icc (0 : ℝ) ε, ∀ v ∈ Icc (0 : ℝ) ε,
          |u - u₀| < δ → |v| < δ →
          defectSource F (rnLogDeriv 2 (1 / 2)) (rnLogDeriv' 2 (1 / 2)) u v ≠ 0
          ∧ Du F.r u v * Dv F.W u v - Dv F.r u v * Du F.W u v ≠ 0 := by
  obtain ⟨ε, hε, F, hEq, hData, hCr, hCOm, hCW, _⟩ :=
    CFT.WedgeExist.wedge_local_existence
  refine ⟨ε, hε, F, hEq, hData, fun u₀ hu₀ => ?_⟩
  have hu01 : u₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu₀.1, lt_of_lt_of_le hu₀.2 (min_le_right ε 1)⟩
  have hrp : capR u₀ ≠ 2 :=
    ne_of_lt (lt_trans (CFT.WedgeDefectRank.capR_lt_one hu01)
      (by norm_num : (1 : ℝ) < 2))
  have hrm : capR u₀ ≠ 1 / 2 :=
    ne_of_gt (CFT.WedgeDefectRank.capR_gt_half hu01)
  exact cap_ne_zero_and_jacobian_on hε hε hEq hData hCr hCOm hCW hu₀ hrp hrm

end CFT.WedgeDefectRankBox
