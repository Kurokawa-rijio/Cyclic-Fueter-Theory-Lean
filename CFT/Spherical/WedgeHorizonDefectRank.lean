/-
  R2-L19f の完結に向けた部品（全力プッシュ）：

  (I) 帽子面での (r, W) のヤコビアン（L19f-rank の解析核）。
  帽子データ r = cos²(u/√2), W = sin(u/√2) と発展方程式から、
  光線 v = 0 上の横断微分は
    Dv F.r u 0 = 0（既存 `CFT.E2.e2_ray_rv_eq_zero`）、
    Dv F.W u 0 = (√2/2)(1 − cos(u/√2))（本モジュール `Dv_W_cap`：
      ∂_u Dv W = rhsW を帽子上で積分したもの）
  となり、ヤコビアン行列式は
    J(u, 0) = −sin(u/√2)·cos(u/√2)·(1 − cos(u/√2)) ≠ 0
      (u ∈ (0, π/√2))
  と確定する（`jacobian_cap_ne_zero`）。必要な正則性は C¹
  （偏微分の連続性）＋光線微分の微分可能性で、存在定理の
  GlobalC2 パッケージがそれより強い形で与える。

  (II) 欠陥ソース S の 2 変数連続性（L19f-cont）。
  `defectSource_eq` の明示形より、S は Ω, r, W, Du r, Dv r と
  g(r), g′(r) の有理式なので、成分の連続性と r ≠ 0、g, g′ の
  r での連続性から (u, v) の関数としての連続性が従う
  （`defectSource_continuousAt`）。GlobalC2 の証人からは成分の
  連続性が平面全体で得られる（`components_continuousAt_of_globalC2`）
  ので、実際の解については RN の g, g′ に対して帽子点で S が
  連続になる（`defectSource_continuousAt_of_globalC2`）。

  (III) 組立て（`cap_eventually_ne_zero_and_jacobian`）：
  u₀ ∈ (0, 1) なら、(u₀, 0) の近傍全体で S ≠ 0（帽子面の値
  S(u₀, 0) = −1/r < 0 と (II) の連続性）かつ J ≠ 0（(I) と
  J の連続性）が成り立つ。帽子区間 u ∈ [4/5, 1] では層の条件
  （r ∉ {0, 1/2, 2}、K(r) > 0、F₁ ≠ 0、F₂ ≠ 0）も厳密に検証済み
  （検証記録 scriptA* 参照）で、L19 の延長塔＋ランク論法の
  帽子アンカーがこの近傍に確定する。
-/
import CFT.Spherical.WedgeHorizonDefectCapSlice
import CFT.Spherical.WedgeHorizonDefectContinuity
import CFT.Junction.E2DiffVolterraB1
import CFT.Foundations.GoursatExistence

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeDefectTransport CFT.WedgeDefectSource CFT.RNLogDeriv

namespace CFT.WedgeDefectRank

/-- 帽子データ r = cos²(u/√2) の微分。 -/
theorem deriv_capR_eq (u : ℝ) :
    deriv capR u = -√2 * sin (u / √2) * cos (u / √2) := by
  have hlin : HasDerivAt (fun u' => u' / √2) (1 / √2) u := by
    simpa using (hasDerivAt_id u).div_const √2
  have hcos : HasDerivAt (fun u' => cos (u' / √2))
      (-sin (u / √2) * (1 / √2)) u := by
    have h := (hasDerivAt_cos (u / √2)).comp u hlin
    simpa [Function.comp] using h
  have hmul : HasDerivAt (fun u' => cos (u' / √2) * cos (u' / √2))
      (-sin (u / √2) * (1 / √2) * cos (u / √2)
        + cos (u / √2) * (-sin (u / √2) * (1 / √2))) u := hcos.mul hcos
  have hfun : (fun u' => (cos (u' / √2)) ^ 2)
      = (fun u' => cos (u' / √2) * cos (u' / √2)) := by
    funext y; rw [sq]
  have hcap : deriv capR u = deriv (fun u' => (cos (u' / √2)) ^ 2) u := rfl
  have hs : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsc : (√2 : ℝ) / 2 = 1 / √2 := by
    rw [div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hs,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hd : deriv capR u
      = -sin (u / √2) * (1 / √2) * cos (u / √2)
        + cos (u / √2) * (-sin (u / √2) * (1 / √2)) := by
    rw [hcap, hfun]; exact hmul.deriv
  rw [hd, ← hsc]
  ring

/-- 帽子面での Du r は帽子データの微分。 -/
theorem Du_r_cap {F : WedgeFields} (hData : HasWedgeData F) (u : ℝ) :
    Du F.r u 0 = deriv capR u := by
  have hfun : (fun u' => F.r u' 0) = capR := funext fun u' => (hData.1 u').1
  show deriv (fun u' => F.r u' 0) u = deriv capR u
  rw [hfun]

/-- 帽子面での Du W は帽子データの微分 cos(u/√2)/√2。 -/
theorem Du_W_cap {F : WedgeFields} (hData : HasWedgeData F) (u : ℝ) :
    Du F.W u 0 = cos (u / √2) / √2 := by
  have hfun : (fun u' => F.W u' 0) = capW := funext fun u' => (hData.1 u').2.2
  have hlin : HasDerivAt (fun u' => u' / √2) (1 / √2) u := by
    simpa using (hasDerivAt_id u).div_const √2
  have hsin : HasDerivAt (fun u' => sin (u' / √2))
      (cos (u / √2) * (1 / √2)) u := by
    have h := (hasDerivAt_sin (u / √2)).comp u hlin
    simpa [Function.comp] using h
  have hd := hsin.deriv
  have hcap : deriv capW u = deriv (fun u' => sin (u' / √2)) u := rfl
  show deriv (fun u' => F.W u' 0) u = cos (u / √2) / √2
  rw [hfun, hcap, hd]
  ring

/-- 帽子上での rhsW の値：(1/2) sin(u/√2)。 -/
theorem rhsW_cap (x : ℝ)
    (hx : x ∈ Ioo (-(π / √2)) (π / √2)) :
    rhsW (capOm x) (capW x) (capR x) = (1 / 2) * sin (x / √2) := by
  have hcos : cos (x / √2) ≠ 0 :=
    ne_of_gt (CFT.E2.e2_cos_pos_of_mem_Ioo hx)
  have h2 : (1 : ℝ) - sin (x / √2) ^ 2 = cos (x / √2) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (x / √2)
    linarith
  show (1 / 2) * capOm x * capW x * (1 - capW x ^ 2) / capR x ^ 2
      = (1 / 2) * sin (x / √2)
  rw [CFT.WedgeDefectCapSlice.one_sub_capW_sq]
  show (1 / 2) * cos (x / √2) ^ 2 * sin (x / √2) * cos (x / √2) ^ 2
      / (cos (x / √2) ^ 2) ^ 2 = (1 / 2) * sin (x / √2)
  field_simp
  ring

/-- 光線 v = 0 上の横断微分 Dv W の帽子値：
    Dv F.W u 0 = (√2/2)(1 − cos(u/√2))。
    ∂_u(Dv W) = Duv W = rhsW を帽子上で積分し、角の値
    Dv F.W 0 0 = 0（首データ W(0, ·) ≡ 0）から決まる。 -/
theorem Dv_W_cap {F : WedgeFields}
    (hEv : WedgeEvolutionEqs F) (hData : HasWedgeData F)
    (hWv : ∀ u ∈ Ioo (-(π / √2)) (π / √2),
      DifferentiableAt ℝ (fun u' => Dv F.W u' 0) u)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (π / √2)) :
    Dv F.W u 0 = (√2 / 2) * (1 - cos (u / √2)) := by
  -- φ(u) = (√2/2)(1 − cos(u/√2))、φ' = (1/2) sin(u/√2)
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
  -- 光線微分の微分：deriv (Dv W · 0) = (1/2) sin(·/√2)（区間 I 上）
  have hderiv : ∀ x ∈ Ioo (-(π / √2)) (π / √2),
      deriv (fun u' => Dv F.W u' 0) x = (1 / 2) * sin (x / √2) := by
    intro x hx
    have h1 : deriv (fun u' => Dv F.W u' 0) x = Duv F.W x 0 := rfl
    rw [h1, (hEv x 0).2.2, (hData.1 x).1, (hData.1 x).2.1, (hData.1 x).2.2]
    exact rhsW_cap x hx
  have hwder : ∀ x ∈ Ioo (-(π / √2)) (π / √2),
      HasDerivAt (fun u' => Dv F.W u' 0) ((1 / 2) * sin (x / √2)) x :=
    fun x hx => by
      rw [← hderiv x hx]
      exact (hWv x hx).hasDerivAt
  -- 差 h = Dv W · 0 − φ は区間 I で微分 0
  set P : ℝ → ℝ := fun u' => Dv F.W u' 0 - φ u' with hPdef
  have hhder : ∀ x ∈ Ioo (-(π / √2)) (π / √2), HasDerivAt P 0 x := by
    intro x hx
    have h := (hwder x hx).sub (hφder x)
    simpa using h
  have hhdiff : ∀ x ∈ Ioo (-(π / √2)) (π / √2), DifferentiableAt ℝ P x :=
    fun x hx => (hhder x hx).differentiableAt
  -- 角の値
  have hwv0 : Dv F.W 0 0 = 0 := by
    have hfun : (fun v' => F.W 0 v') = fun _ => (0 : ℝ) :=
      funext fun v' => (hData.2 v').2.2
    show deriv (fun v' => F.W 0 v') 0 = 0
    rw [hfun]
    simp
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  have hP0 : P 0 = 0 := by rw [hPdef]; simp [hwv0, hφ0]
  -- P u = P 0（平均値定理、e2_ray_product_eq_zero と同じ型）
  have hpi2 : (0 : ℝ) < π / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have hPeq : P u = P 0 := by
    rcases eq_or_lt_of_le hu.1 with hzero | hpos
    · rw [← hzero]
    · have hdiffOn : DifferentiableOn ℝ P (Icc 0 u) := by
        intro x hx
        exact (hhdiff x ⟨by linarith [hx.1], by linarith [hx.2, hu.2]⟩).differentiableWithinAt
      have hcont : ContinuousOn P (Icc 0 u) := hdiffOn.continuousOn
      have hff' : ∀ x ∈ Ioo 0 u, HasDerivAt P 0 x :=
        fun x hx => hhder x ⟨by linarith [hx.1], by linarith [hx.2, hu.2]⟩
      obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope P (fun _ => 0) hpos hcont hff'
      change (0 : ℝ) = (P u - P 0) / (u - 0) at hceq
      have hsub : P u - P 0 = 0 := by
        have hne : (u : ℝ) - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpos)
        exact (div_eq_zero_iff.mp hceq.symm).resolve_right hne
      linarith
  have hPu : P u = 0 := by rw [hPeq, hP0]
  have hsub : Dv F.W u 0 - φ u = 0 := hPu
  have hφu : φ u = (√2 / 2) * (1 - cos (u / √2)) := by simp only [hφdef]
  linarith

/-- 帽子面での (r, W) のヤコビアン行列式は u ∈ (0, π/√2) で消えない：
    J(u, 0) = −sin(u/√2)·cos(u/√2)·(1 − cos(u/√2)) < 0。 -/
theorem jacobian_cap_ne_zero {F : WedgeFields}
    (hEv : WedgeEvolutionEqs F) (hData : HasWedgeData F)
    (hRv : ∀ u ∈ Ioo (-(π / √2)) (π / √2),
      DifferentiableAt ℝ (fun u' => Dv F.r u' 0) u)
    (hWv : ∀ u ∈ Ioo (-(π / √2)) (π / √2),
      DifferentiableAt ℝ (fun u' => Dv F.W u' 0) u)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (π / √2)) :
    Du F.r u 0 * Dv F.W u 0 - Dv F.r u 0 * Du F.W u 0 ≠ 0 := by
  have hpi2 : (0 : ℝ) < π / √2 := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have huI : u ∈ Ioo (-(π / √2)) (π / √2) := ⟨by linarith [hu.1], hu.2⟩
  have hrv : Dv F.r u 0 = 0 := CFT.E2.e2_ray_rv_eq_zero hEv hData hRv u huI
  have hDu : Du F.r u 0 = -√2 * sin (u / √2) * cos (u / √2) := by
    rw [Du_r_cap hData, deriv_capR_eq]
  have hDv : Dv F.W u 0 = (√2 / 2) * (1 - cos (u / √2)) :=
    Dv_W_cap hEv hData hWv ⟨le_of_lt hu.1, hu.2⟩
  rw [hrv, hDu, hDv, zero_mul, sub_zero]
  have hθ1 : (0 : ℝ) < u / √2 := div_pos hu.1 (Real.sqrt_pos.mpr (by norm_num))
  have hθ2 : u / √2 < π / 2 := by
    have h1 : u / √2 < (π / √2) / √2 := by
      apply div_lt_div_of_pos_right hu.2 (Real.sqrt_pos.mpr (by norm_num))
    rwa [div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have hsin : 0 < sin (u / √2) :=
    Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [hθ2, Real.pi_pos])
  have hcos : 0 < cos (u / √2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ1], hθ2⟩
  have h1mc : 0 < 1 - cos (u / √2) := by
    have hlt : cos (u / √2) < cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
        (by linarith [hθ2, Real.pi_pos]) hθ1
    simpa using hlt
  have hne1 : -√2 * sin (u / √2) * cos (u / √2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by norm_num))) hsin.ne') hcos.ne'
  have hne2 : (√2 / 2) * (1 - cos (u / √2)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num))
      h1mc.ne'
  exact mul_ne_zero hne1 hne2

/-- ヤコビアンが 1 点で消えず、4 つの偏微分がその点で連続なら、
    ヤコビアンは近傍全体で消えない（ランク 2 の開集合性）。 -/
theorem jacobian_eventually_ne_zero {F : WedgeFields} {p : ℝ × ℝ}
    (h1 : ContinuousAt (fun q : ℝ × ℝ => Du F.r q.1 q.2) p)
    (h2 : ContinuousAt (fun q : ℝ × ℝ => Dv F.W q.1 q.2) p)
    (h3 : ContinuousAt (fun q : ℝ × ℝ => Dv F.r q.1 q.2) p)
    (h4 : ContinuousAt (fun q : ℝ × ℝ => Du F.W q.1 q.2) p)
    (hJ : Du F.r p.1 p.2 * Dv F.W p.1 p.2
        - Dv F.r p.1 p.2 * Du F.W p.1 p.2 ≠ 0) :
    ∀ᶠ q in 𝓝 p,
      Du F.r q.1 q.2 * Dv F.W q.1 q.2
        - Dv F.r q.1 q.2 * Du F.W q.1 q.2 ≠ 0 :=
  ((h1.mul h2).sub (h3.mul h4)).eventually_ne hJ

/-! ### (II) S の 2 変数連続性（L19f-cont） -/

/-- `rhsR` の 2 変数連続性（切片版 `continuousOn_rhsR` の点版）。 -/
theorem rhsR_continuousAt {F : WedgeFields} {p : ℝ × ℝ}
    (hOm : ContinuousAt (fun q : ℝ × ℝ => F.Om q.1 q.2) p)
    (hW : ContinuousAt (fun q : ℝ × ℝ => F.W q.1 q.2) p)
    (hru : ContinuousAt (fun q : ℝ × ℝ => Du F.r q.1 q.2) p)
    (hrv : ContinuousAt (fun q : ℝ × ℝ => Dv F.r q.1 q.2) p)
    (hr : ContinuousAt (fun q : ℝ × ℝ => F.r q.1 q.2) p)
    (hr0 : F.r p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => rhsR (F.Om q.1 q.2) (F.W q.1 q.2)
      (Du F.r q.1 q.2) (Dv F.r q.1 q.2) (F.r q.1 q.2)) p := by
  have hr2ne : (F.r p.1 p.2) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hW2 : ContinuousAt (fun q : ℝ × ℝ => (F.W q.1 q.2) ^ 2) p := hW.pow 2
  have h1m : ContinuousAt (fun q : ℝ × ℝ => 1 - (F.W q.1 q.2) ^ 2) p :=
    continuousAt_const.sub hW2
  have hsq : ContinuousAt (fun q : ℝ × ℝ => (1 - (F.W q.1 q.2) ^ 2) ^ 2) p :=
    h1m.pow 2
  have hdiv : ContinuousAt (fun q : ℝ × ℝ =>
      (1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 2) p :=
    hsq.div (hr.pow 2) hr2ne
  have hsub : ContinuousAt (fun q : ℝ × ℝ =>
      (1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 2 - 1) p :=
    hdiv.sub continuousAt_const
  have hfirst : ContinuousAt (fun q : ℝ × ℝ =>
      (1 / 2) * F.Om q.1 q.2
        * ((1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 2 - 1)
        / F.r q.1 q.2) p :=
    ((continuousAt_const.mul hOm).mul hsub).div hr hr0
  have hsecond : ContinuousAt (fun q : ℝ × ℝ =>
      Du F.r q.1 q.2 * Dv F.r q.1 q.2 / F.r q.1 q.2) p :=
    (hru.mul hrv).div hr hr0
  have h := hfirst.sub hsecond
  unfold rhsR
  exact h

/-- S の 2 変数連続性：`defectSource` の定義は Ω, r, W とその
    1 階微分 Du r, Dv r および g(r), g′(r) と rhsR の代数式なので、
    成分の 2 変数連続性と r ≠ 0、g, g′ の r での連続性から従う。
    切片版（`CFT.WedgeDefectContinuity.defectSource_continuousOn`）の
    2 変数・点版。 -/
theorem defectSource_continuousAt {F : WedgeFields} {g g' : ℝ → ℝ} {p : ℝ × ℝ}
    (hOm : ContinuousAt (fun q : ℝ × ℝ => F.Om q.1 q.2) p)
    (hr : ContinuousAt (fun q : ℝ × ℝ => F.r q.1 q.2) p)
    (hW : ContinuousAt (fun q : ℝ × ℝ => F.W q.1 q.2) p)
    (hru : ContinuousAt (fun q : ℝ × ℝ => Du F.r q.1 q.2) p)
    (hrv : ContinuousAt (fun q : ℝ × ℝ => Dv F.r q.1 q.2) p)
    (hr0 : F.r p.1 p.2 ≠ 0)
    (hg : ContinuousAt g (F.r p.1 p.2))
    (hg' : ContinuousAt g' (F.r p.1 p.2)) :
    ContinuousAt (fun q : ℝ × ℝ => defectSource F g g' q.1 q.2) p := by
  have hr2ne : (F.r p.1 p.2) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hr4ne : (F.r p.1 p.2) ^ 4 ≠ 0 := pow_ne_zero 4 hr0
  have hgc : ContinuousAt (fun q : ℝ × ℝ => g (F.r q.1 q.2)) p :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => F.r q.1 q.2) hg hr
  have hgc' : ContinuousAt (fun q : ℝ × ℝ => g' (F.r q.1 q.2)) p :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => F.r q.1 q.2) hg' hr
  have hRHS : ContinuousAt (fun q : ℝ × ℝ => rhsR (F.Om q.1 q.2)
      (F.W q.1 q.2) (Du F.r q.1 q.2) (Dv F.r q.1 q.2) (F.r q.1 q.2)) p :=
    rhsR_continuousAt hOm hW hru hrv hr hr0
  have hA : ContinuousAt (fun q : ℝ × ℝ =>
      F.Om q.1 q.2 / (F.r q.1 q.2) ^ 2) p :=
    hOm.div (hr.pow 2) hr2ne
  have hB : ContinuousAt (fun q : ℝ × ℝ =>
      2 * Du F.r q.1 q.2 * Dv F.r q.1 q.2 / (F.r q.1 q.2) ^ 2) p :=
    ((continuousAt_const.mul hru).mul hrv).div (hr.pow 2) hr2ne
  have hW2 : ContinuousAt (fun q : ℝ × ℝ => (F.W q.1 q.2) ^ 2) p := hW.pow 2
  have h1m : ContinuousAt (fun q : ℝ × ℝ => 1 - (F.W q.1 q.2) ^ 2) p :=
    continuousAt_const.sub hW2
  have hsq : ContinuousAt (fun q : ℝ × ℝ => (1 - (F.W q.1 q.2) ^ 2) ^ 2) p :=
    h1m.pow 2
  have hC : ContinuousAt (fun q : ℝ × ℝ =>
      2 * F.Om q.1 q.2 * (1 - (F.W q.1 q.2) ^ 2) ^ 2 / (F.r q.1 q.2) ^ 4) p :=
    ((continuousAt_const.mul hOm).mul hsq).div (hr.pow 4) hr4ne
  have hD : ContinuousAt (fun q : ℝ × ℝ =>
      g' (F.r q.1 q.2) * Dv F.r q.1 q.2 * Du F.r q.1 q.2) p :=
    (hgc'.mul hrv).mul hru
  have hE : ContinuousAt (fun q : ℝ × ℝ => g (F.r q.1 q.2)
      * rhsR (F.Om q.1 q.2) (F.W q.1 q.2) (Du F.r q.1 q.2) (Dv F.r q.1 q.2)
        (F.r q.1 q.2)) p :=
    hgc.mul hRHS
  have h := ((hA.add hB).sub hC).sub (hD.add hE)
  unfold defectSource
  exact h

/-- GlobalC2 の証人のもとでは Du は証人の du に一致する。 -/
theorem Du_eq_of_globalC2 {d du dv duv : ℝ → ℝ → ℝ}
    (h : CFT.Goursat.GlobalC2 d du dv duv) (u v : ℝ) :
    Du d u v = du u v := (h.deriv_u u v).deriv

/-- GlobalC2 の証人のもとでは Dv は証人の dv に一致する。 -/
theorem Dv_eq_of_globalC2 {d du dv duv : ℝ → ℝ → ℝ}
    (h : CFT.Goursat.GlobalC2 d du dv duv) (u v : ℝ) :
    Dv d u v = dv u v := (h.deriv_v u v).deriv

/-- GlobalC2 の証人から、値と 1 階偏微分の 2 変数連続性が
    平面全体の各点で得られる。 -/
theorem continuousAt_uncurry_of_globalC2 {d du dv duv : ℝ → ℝ → ℝ}
    (h : CFT.Goursat.GlobalC2 d du dv duv) (p : ℝ × ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => d q.1 q.2) p
    ∧ ContinuousAt (fun q : ℝ × ℝ => Du d q.1 q.2) p
    ∧ ContinuousAt (fun q : ℝ × ℝ => Dv d q.1 q.2) p :=
  ⟨h.cont.continuousAt,
   by
     have hfun : (fun q : ℝ × ℝ => Du d q.1 q.2) = Function.uncurry du :=
       funext fun q => Du_eq_of_globalC2 h q.1 q.2
     rw [hfun]; exact h.cont_u.continuousAt,
   by
     have hfun : (fun q : ℝ × ℝ => Dv d q.1 q.2) = Function.uncurry dv :=
       funext fun q => Dv_eq_of_globalC2 h q.1 q.2
     rw [hfun]; exact h.cont_v.continuousAt⟩

/-- 実際の解の正則性（GlobalC2）から RN 版 S の 2 変数連続性が従う：
    連続性仮定は解の C² 級パッケージで完全に置き換えられる。 -/
theorem defectSource_continuousAt_of_globalC2 {F : WedgeFields} {rp rm : ℝ}
    {dur dvr duvr duOm dvOm duvOm duW dvW duvW : ℝ → ℝ → ℝ}
    (hGr : CFT.Goursat.GlobalC2 F.r dur dvr duvr)
    (hGOm : CFT.Goursat.GlobalC2 F.Om duOm dvOm duvOm)
    (hGW : CFT.Goursat.GlobalC2 F.W duW dvW duvW)
    (p : ℝ × ℝ) (hr0 : F.r p.1 p.2 ≠ 0) (hrp : F.r p.1 p.2 ≠ rp)
    (hrm : F.r p.1 p.2 ≠ rm) :
    ContinuousAt (fun q : ℝ × ℝ => defectSource F (rnLogDeriv rp rm)
      (rnLogDeriv' rp rm) q.1 q.2) p :=
  defectSource_continuousAt
    (continuousAt_uncurry_of_globalC2 hGOm p).1
    (continuousAt_uncurry_of_globalC2 hGr p).1
    (continuousAt_uncurry_of_globalC2 hGW p).1
    (continuousAt_uncurry_of_globalC2 hGr p).2.1
    (continuousAt_uncurry_of_globalC2 hGr p).2.2
    hr0
    (rnLogDeriv_hasDerivAt hr0 hrp hrm).continuousAt
    (CFT.WedgeDefectSourceDeriv.rnLogDeriv'_hasDerivAt hr0 hrp hrm).continuousAt

/-! ### (III) 組立てと帽子データの評価 -/

/-- 帽子データの下界：u₀ ∈ (0, 1) では capR u₀ > 1/2
    （u₀/√2 < π/4 で cos が √2/2 より大きい）。 -/
theorem capR_gt_half {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) 1) :
    (1 : ℝ) / 2 < capR u₀ := by
  have hsq2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2lt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num
  have hθpos : (0 : ℝ) < u₀ / √2 := div_pos hu.1 hsq2pos
  have hθ : u₀ / √2 < π / 4 := by
    have h1 : u₀ / √2 < 1 / √2 := by
      rw [div_lt_div_iff_of_pos_right hsq2pos]; exact hu.2
    have hsc : (√2 : ℝ) / 2 = 1 / √2 := by
      rw [div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)
        (Real.sqrt_ne_zero'.mpr (by norm_num)),
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h2 : (1 : ℝ) / √2 < π / 4 := by
      rw [← hsc, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 4)]
      linarith [Real.pi_gt_three, hsq2lt]
    exact h1.trans h2
  have hcos : √2 / 2 < cos (u₀ / √2) := by
    have hlt : cos (π / 4) < cos (u₀ / √2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hθpos)
        (by linarith [Real.pi_pos]) hθ
    rwa [Real.cos_pi_div_four] at hlt
  have hsq : (√2 / 2) ^ 2 < cos (u₀ / √2) ^ 2 := by
    have hpos : (0 : ℝ) < cos (u₀ / √2) + √2 / 2 := by
      linarith [hcos, hsq2pos]
    nlinarith [mul_pos (sub_pos.mpr hcos) hpos]
  have hhalf : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hhalf] at hsq
  exact hsq

/-- 帽子データの上界：u₀ ∈ (0, 1) では capR u₀ < 1
    （sin(u₀/√2) > 0）。 -/
theorem capR_lt_one {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) 1) :
    capR u₀ < 1 := by
  have hsq2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hθpos : (0 : ℝ) < u₀ / √2 := div_pos hu.1 hsq2pos
  have hθlt : u₀ / √2 < π := by
    have h1 : u₀ / √2 < 1 / √2 := by
      rw [div_lt_div_iff_of_pos_right hsq2pos]; exact hu.2
    have h2 : (1 : ℝ) / √2 < π := by
      rw [div_lt_iff₀ hsq2pos]
      have hsq2gt1 : (1 : ℝ) < √2 := by
        rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
      calc (1 : ℝ) < 3 := by norm_num
        _ < π := Real.pi_gt_three
        _ = π * 1 := (mul_one π).symm
        _ < π * √2 := mul_lt_mul_of_pos_left hsq2gt1 Real.pi_pos
    exact h1.trans h2
  have hsin : (0 : ℝ) < sin (u₀ / √2) :=
    Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have h := Real.sin_sq_add_cos_sq (u₀ / √2)
  have hsq : (0 : ℝ) < sin (u₀ / √2) ^ 2 := pow_pos hsin 2
  show cos (u₀ / √2) ^ 2 < 1
  linarith

/-- 組立て（L19f-rank + L19f-cont の完結形）：大域の発展方程式・
    特性データと GlobalC2 の証人を持つ場では、u₀ ∈ (0, 1) の
    帽子点 (u₀, 0) の近傍全体で RN 版 S ≠ 0 かつ (r, W) の
    ヤコビアン ≠ 0（ランク 2）が成り立つ。したがって S ≡ 0 は
    この近傍を含む開集合では成り立たず、解の像はこの近傍では
    判別式軌跡 {F₃ = 0} に入らない。連続性・微分可能性の仮定は
    すべて GlobalC2 から落とした。 -/
theorem cap_eventually_ne_zero_and_jacobian {F : WedgeFields} {rp rm : ℝ}
    {dur dvr duvr duOm dvOm duvOm duW dvW duvW : ℝ → ℝ → ℝ}
    (hEv : WedgeEvolutionEqs F) (hData : HasWedgeData F)
    (hGr : CFT.Goursat.GlobalC2 F.r dur dvr duvr)
    (hGOm : CFT.Goursat.GlobalC2 F.Om duOm dvOm duvOm)
    (hGW : CFT.Goursat.GlobalC2 F.W duW dvW duvW)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) 1)
    (hrp : capR u₀ ≠ rp) (hrm : capR u₀ ≠ rm) :
    (∀ᶠ p in 𝓝 (u₀, 0), defectSource F (rnLogDeriv rp rm)
        (rnLogDeriv' rp rm) p.1 p.2 ≠ 0)
    ∧ (∀ᶠ q in 𝓝 (u₀, 0), Du F.r q.1 q.2 * Dv F.W q.1 q.2
        - Dv F.r q.1 q.2 * Du F.W q.1 q.2 ≠ 0) := by
  have hsq2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have huI : u₀ ∈ Ioo (-(π / √2)) (π / √2) := by
    constructor
    · have hpos : (0 : ℝ) < π / √2 := div_pos Real.pi_pos hsq2pos
      linarith [hu.1]
    · have hpi : (1 : ℝ) < π / √2 := by
        rw [lt_div_iff₀ hsq2pos]
        have hsq2lt2 : √2 < 2 := by
          rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num
        linarith [Real.pi_gt_three, hsq2lt2]
      linarith [hu.2]
  have hRv : ∀ u ∈ Ioo (-(π / √2)) (π / √2),
      DifferentiableAt ℝ (fun u' => Dv F.r u' 0) u := by
    intro u _
    have hfun : (fun u' => Dv F.r u' 0) = (fun u' => dvr u' 0) :=
      funext fun u' => Dv_eq_of_globalC2 hGr u' 0
    rw [hfun]
    exact (hGr.deriv_uv_u u 0).differentiableAt
  have hWv : ∀ u ∈ Ioo (-(π / √2)) (π / √2),
      DifferentiableAt ℝ (fun u' => Dv F.W u' 0) u := by
    intro u _
    have hfun : (fun u' => Dv F.W u' 0) = (fun u' => dvW u' 0) :=
      funext fun u' => Dv_eq_of_globalC2 hGW u' 0
    rw [hfun]
    exact (hGW.deriv_uv_u u 0).differentiableAt
  have hr00 : F.r u₀ 0 = capR u₀ := (hData.1 u₀).1
  have hr0 : F.r u₀ 0 ≠ 0 := by
    rw [hr00]
    exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (capR_gt_half hu))
  have hrp' : F.r u₀ 0 ≠ rp := by rw [hr00]; exact hrp
  have hrm' : F.r u₀ 0 ≠ rm := by rw [hr00]; exact hrm
  have hScont : ContinuousAt (fun q : ℝ × ℝ => defectSource F (rnLogDeriv rp rm)
      (rnLogDeriv' rp rm) q.1 q.2) (u₀, 0) :=
    defectSource_continuousAt_of_globalC2 hGr hGOm hGW (u₀, 0) hr0 hrp' hrm'
  have hS : ∀ᶠ p in 𝓝 (u₀, 0), defectSource F (rnLogDeriv rp rm)
      (rnLogDeriv' rp rm) p.1 p.2 ≠ 0 :=
    CFT.WedgeDefectCapSlice.defectSource_eventually_ne_zero_of_cap
      hEv hData hRv huI hScont
  have hJ0 : Du F.r u₀ 0 * Dv F.W u₀ 0 - Dv F.r u₀ 0 * Du F.W u₀ 0 ≠ 0 :=
    jacobian_cap_ne_zero hEv hData hRv hWv ⟨hu.1, huI.2⟩
  have hJ : ∀ᶠ q in 𝓝 (u₀, 0), Du F.r q.1 q.2 * Dv F.W q.1 q.2
      - Dv F.r q.1 q.2 * Du F.W q.1 q.2 ≠ 0 :=
    jacobian_eventually_ne_zero
      (continuousAt_uncurry_of_globalC2 hGr (u₀, 0)).2.1
      (continuousAt_uncurry_of_globalC2 hGW (u₀, 0)).2.2
      (continuousAt_uncurry_of_globalC2 hGr (u₀, 0)).2.2
      (continuousAt_uncurry_of_globalC2 hGW (u₀, 0)).2.1
      hJ0
  exact ⟨hS, hJ⟩

end CFT.WedgeDefectRank
