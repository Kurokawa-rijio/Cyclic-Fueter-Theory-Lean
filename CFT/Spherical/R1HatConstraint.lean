import CFT.Spherical.R1ConstraintRegularity
import CFT.Spherical.WedgeUniqueness

/-
  命題帳 R1（拘束の伝播を実際の解に当てはめる）第3段 (2026-12-03 深掘り):
  橋 R1-5 の残り (2) —— 帽子データが C_u = 0 をみたすことの確認。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  帽子 (v = 0、トールマン宇宙の半分) の特性データ
    r = Ω = cos²(u/√2)、W = sin(u/√2)
  が u 方向の拘束 C_u = r_uu − (Ω_u/Ω) r_u + 2W_u²/r をみたすこと。
  手計算では C_u = (sin²−cos²) − 2sin² + 1 = 0。
  これが通れば、輸送方程式 (第2段 `cuA_transport_interior`) と合わせて
  「初期面で C_u = 0」という組立て `duu_eq_candidate` の仮定が
  実際の解のデータで満たされる (内部の点での話。次段の組立てへ)。

  証明の要点:
  * 帽子データの微分は明示的な三角関数 (capR_deriv / capR_deriv2 /
    capW_deriv)。sympy で厳密に照合済み (/tmp/r1_hat_check.py、全 PASS):
    capR′ = −√2 sin cos、capR″ = sin² − cos²、capW′ = cos/√2、
    (capOm′/capOm)·capR′ = 2sin²、2(capW′)²/capR = 1。
  * 実際の解への適用は、微分が点の近傍の値だけで決まることによる:
    u が長方形の内部 (Ioo 0 ε) にあれば、スライス u' ↦ F.r u' 0 は
    u の近傍で帽子データ capR に一致するので、Du / Duu の値が
    capR の微分に一致する (Du_r_hat / Duu_r_hat)。
    端点 u = 0・u = ε ではこの議論は使えない (データは [0, ε] の上でしか
    課されていないので、両側微分は長方形の外の値に依存する)。
    組立てに要るのは内部の u だけで十分なので、主定理は内部の点での形。
  * capR u ≠ 0 (すなわち cos(u/√2) ≠ 0) を仮定する。
    ε ≤ π/√2 なら内部ではつねに成り立つ (capR_pos_of_lt)。

  正直な記録 — R1-5 の残り:
  (1) 局所化: 第2段の輸送定理の大域の発展方程式の仮定を
      `WedgeEqsOn` に置き換えた版 (実際の C2On 解への適用のため)。
  (3) 内部版の組立て: 輸送 + 初期 0 ⟹ 内部の点で Duu r = candRuu F
      (第1段の `duu_eq_candidate` は全域の輸送を仮定しているので、
      区間版への作り直しが要る)。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R1

/-- 2/√2 = √2。 -/
theorem two_div_sqrt_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
  exact (Real.mul_self_sqrt (by norm_num)).symm

/-- 帽子データの W の微分: capW′ = cos(u/√2)/√2。 -/
theorem capW_deriv (u : ℝ) :
    deriv capW u = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  have hlin : HasDerivAt (fun x : ℝ => x / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have h := (hasDerivAt_sin (u / Real.sqrt 2)).comp u hlin
  have hderiv := h.deriv
  rw [mul_one_div] at hderiv
  exact hderiv

/-- 帽子データの r の微分: capR′ = −√2 sin(u/√2) cos(u/√2)。 -/
theorem capR_deriv (u : ℝ) :
    deriv capR u
      = -Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2) := by
  have hlin : HasDerivAt (fun x : ℝ => x / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have hcos0 := (hasDerivAt_cos (u / Real.sqrt 2)).comp u hlin
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x / Real.sqrt 2))
      (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := hcos0
  have hmul := hcos.mul hcos
  have hderiv := hmul.deriv
  have hval : (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2))
        * Real.cos (u / Real.sqrt 2)
        + Real.cos (u / Real.sqrt 2)
          * (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2))
      = -Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2) := by
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have e : (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2))
          * Real.cos (u / Real.sqrt 2)
          + Real.cos (u / Real.sqrt 2)
            * (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2))
          = -(2 / Real.sqrt 2) * Real.sin (u / Real.sqrt 2)
            * Real.cos (u / Real.sqrt 2) := by
      field_simp
      ring
    rw [e, two_div_sqrt_two]
  rw [show capR = fun x : ℝ =>
      Real.cos (x / Real.sqrt 2) * Real.cos (x / Real.sqrt 2) from by
    funext x; simp only [capR, pow_two]]
  exact hderiv.trans hval

/-- 帽子データの r の2階微分: capR″ = sin²(u/√2) − cos²(u/√2)。 -/
theorem capR_deriv2 (u : ℝ) :
    deriv (deriv capR) u
      = Real.sin (u / Real.sqrt 2) ^ 2 - Real.cos (u / Real.sqrt 2) ^ 2 := by
  have hfun : deriv capR = fun x : ℝ =>
      -Real.sqrt 2 * (Real.sin (x / Real.sqrt 2) * Real.cos (x / Real.sqrt 2)) := by
    funext x
    rw [capR_deriv]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ => x / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have hsin0 := (hasDerivAt_sin (u / Real.sqrt 2)).comp u hlin
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / Real.sqrt 2))
      (Real.cos (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := hsin0
  have hcos0 := (hasDerivAt_cos (u / Real.sqrt 2)).comp u hlin
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x / Real.sqrt 2))
      (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := hcos0
  have hmul := hsin.mul hcos
  have hcm := hmul.const_mul (-Real.sqrt 2)
  have hderiv2 := hcm.deriv
  have hval : Real.cos (u / Real.sqrt 2) * (1 / Real.sqrt 2)
        * Real.cos (u / Real.sqrt 2)
        + Real.sin (u / Real.sqrt 2)
          * (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2))
      = (Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2)
        / Real.sqrt 2 := by
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    ring
  have hval2 : -Real.sqrt 2
        * ((Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2)
          / Real.sqrt 2)
      = Real.sin (u / Real.sqrt 2) ^ 2 - Real.cos (u / Real.sqrt 2) ^ 2 := by
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    ring
  rw [hval] at hderiv2
  rw [hval2] at hderiv2
  exact hderiv2

/-- capOm と capR は同じ関数。 -/
theorem capOm_deriv (u : ℝ) : deriv capOm u = deriv capR u := rfl

/-- capOm と capR は同じ値。 -/
theorem capOm_eq_capR (u : ℝ) : capOm u = capR u := rfl

/-- 帽子データの C_u: capR″ − (capOm′/capOm)·capR′ + 2(capW′)²/capR。 -/
noncomputable def capCu (u : ℝ) : ℝ :=
  deriv (deriv capR) u - (deriv capOm u / capOm u) * deriv capR u
    + 2 * (deriv capW u) ^ 2 / capR u

/-- 帽子データは拘束 C_u = 0 をみたす (capR ≠ 0 のもとで)。
    内訳: capR″ = sin² − cos²、(capOm′/capOm)·capR′ = 2sin²、
    2(capW′)²/capR = 1 なので、合計は 1 − (sin² + cos²) = 0。 -/
theorem capCu_eq_zero {u : ℝ} (hR : capR u ≠ 0) : capCu u = 0 := by
  have hsc : Real.sin (u / Real.sqrt 2) ^ 2 + Real.cos (u / Real.sqrt 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2 : Real.cos (u / Real.sqrt 2) ^ 2 ≠ 0 := by
    intro h
    apply hR
    simp only [capR]
    exact h
  have ht2 : (deriv capOm u / capOm u) * deriv capR u
      = 2 * Real.sin (u / Real.sqrt 2) ^ 2 := by
    rw [capOm_deriv, capOm_eq_capR, capR_deriv]
    simp only [capR]
    rw [div_mul_eq_mul_div]
    have hnum : (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
          * (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
        = (2 * Real.sin (u / Real.sqrt 2) ^ 2)
          * Real.cos (u / Real.sqrt 2) ^ 2 := by
      have e : (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
            * (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2))
          = (Real.sqrt 2) ^ 2
            * (Real.sin (u / Real.sqrt 2) ^ 2 * Real.cos (u / Real.sqrt 2) ^ 2) := by
        ring
      rw [e, hq]
      ring
    rw [hnum, mul_div_cancel_right₀ _ hc2]
  have ht3 : 2 * (deriv capW u) ^ 2 / capR u = 1 := by
    rw [capW_deriv]
    simp only [capR]
    have hc : Real.cos (u / Real.sqrt 2) ≠ 0 := by
      intro h
      apply hc2
      rw [h]
      simp
    rw [div_pow, hq]
    rw [show (2 : ℝ) * (Real.cos (u / Real.sqrt 2) ^ 2 / 2)
        = Real.cos (u / Real.sqrt 2) ^ 2 by ring]
    exact div_self hc2
  unfold capCu
  rw [capR_deriv2, ht2, ht3]
  linarith [hsc]

/-- 内部の点の近傍は長方形の内部に収まる。 -/
theorem mem_Ioo_of_ball {ε u u' : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) ε)
    (hu' : u' ∈ Metric.ball u (min u (ε - u))) : u' ∈ Set.Ioo (0 : ℝ) ε := by
  rw [Metric.mem_ball, Real.dist_eq] at hu'
  have h1 : |u' - u| < u := lt_of_lt_of_le hu' (min_le_left _ _)
  have h2 : |u' - u| < ε - u := lt_of_lt_of_le hu' (min_le_right _ _)
  constructor <;> linarith [abs_lt.mp h1, abs_lt.mp h2]

/-- 帽子の上での Du r は帽子データの微分に等しい (内部の点)。 -/
theorem Du_r_hat {F : WedgeFields} {ε u : ℝ}
    (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) (hu : u ∈ Set.Ioo (0 : ℝ) ε) :
    Du F.r u 0 = deriv capR u := by
  have hδ : 0 < min u (ε - u) := lt_min hu.1 (sub_pos.mpr hu.2)
  have hloc : (fun u' => F.r u' 0) =ᶠ[𝓝 u] capR := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with u' hu'
    exact (hdata.1 u' (Set.Ioo_subset_Icc_self (mem_Ioo_of_ball hu hu'))).1
  exact Filter.EventuallyEq.deriv_eq hloc

/-- 帽子の上での Du Ω は帽子データの微分に等しい (内部の点)。 -/
theorem Du_Om_hat {F : WedgeFields} {ε u : ℝ}
    (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) (hu : u ∈ Set.Ioo (0 : ℝ) ε) :
    Du F.Om u 0 = deriv capOm u := by
  have hδ : 0 < min u (ε - u) := lt_min hu.1 (sub_pos.mpr hu.2)
  have hloc : (fun u' => F.Om u' 0) =ᶠ[𝓝 u] capOm := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with u' hu'
    exact (hdata.1 u' (Set.Ioo_subset_Icc_self (mem_Ioo_of_ball hu hu'))).2.1
  exact Filter.EventuallyEq.deriv_eq hloc

/-- 帽子の上での Du W は帽子データの微分に等しい (内部の点)。 -/
theorem Du_W_hat {F : WedgeFields} {ε u : ℝ}
    (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) (hu : u ∈ Set.Ioo (0 : ℝ) ε) :
    Du F.W u 0 = deriv capW u := by
  have hδ : 0 < min u (ε - u) := lt_min hu.1 (sub_pos.mpr hu.2)
  have hloc : (fun u' => F.W u' 0) =ᶠ[𝓝 u] capW := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with u' hu'
    exact (hdata.1 u' (Set.Ioo_subset_Icc_self (mem_Ioo_of_ball hu hu'))).2.2
  exact Filter.EventuallyEq.deriv_eq hloc

/-- 帽子の上での Duu r は帽子データの2階微分に等しい (内部の点)。 -/
theorem Duu_r_hat {F : WedgeFields} {ε u : ℝ}
    (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) (hu : u ∈ Set.Ioo (0 : ℝ) ε) :
    Duu F.r u 0 = deriv (deriv capR) u := by
  have hδ : 0 < min u (ε - u) := lt_min hu.1 (sub_pos.mpr hu.2)
  have hloc : (fun u' => Du F.r u' 0) =ᶠ[𝓝 u] deriv capR := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with u' hu'
    exact Du_r_hat hdata (mem_Ioo_of_ball hu hu')
  exact Filter.EventuallyEq.deriv_eq hloc

/-- 主定理: 帽子データをもつ場は、帽子の内部の点で C_u = 0 をみたす。 -/
theorem cuA_hat_eq_zero {F : WedgeFields} {ε u : ℝ}
    (hdata : CFT.WedgeUniq.WedgeDataOn ε ε F) (hu : u ∈ Set.Ioo (0 : ℝ) ε)
    (hR : capR u ≠ 0) : cuA F u 0 = 0 := by
  have hI : u ∈ Set.Icc (0 : ℝ) ε := Set.Ioo_subset_Icc_self hu
  have hr : F.r u 0 = capR u := (hdata.1 u hI).1
  have hOm : F.Om u 0 = capOm u := (hdata.1 u hI).2.1
  unfold cuA
  rw [Duu_r_hat hdata hu, Du_Om_hat hdata hu, Du_r_hat hdata hu, Du_W_hat hdata hu,
    hr, hOm]
  exact capCu_eq_zero hR

/-- 実際の解 (wedge_local_existence) は帽子の内部の点で C_u = 0 をみたす。 -/
theorem actual_hat_cu_zero :
    ∃ ε > 0, ∃ F : WedgeFields,
      CFT.WedgeUniq.WedgeDataOn ε ε F ∧
        ∀ u ∈ Set.Ioo (0 : ℝ) ε, capR u ≠ 0 → cuA F u 0 = 0 := by
  obtain ⟨ε, hε, F, -, hData, -, -, -, -⟩ := actual_solution_exists
  exact ⟨ε, hε, F, hData, fun u hu hR => cuA_hat_eq_zero hData hu hR⟩

/-- ε ≤ π/√2 なら帽子の内部では capR > 0 (cos(u/√2) > 0)。 -/
theorem capR_pos_of_lt {u ε : ℝ} (hε : ε ≤ Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Ioo (0 : ℝ) ε) : 0 < capR u := by
  have hq : (Real.pi / 2) * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [eq_div_iff h2ne, mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h1 : 0 < u / Real.sqrt 2 := div_pos hu.1 (Real.sqrt_pos.mpr (by norm_num))
  have h2 : u / Real.sqrt 2 < Real.pi / 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), hq]
    exact lt_of_lt_of_le hu.2 hε
  have hcos : 0 < Real.cos (u / Real.sqrt 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h1], h2⟩
  simp only [capR]
  exact pow_pos hcos 2

end CFT.R1
