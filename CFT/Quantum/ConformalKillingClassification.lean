/-
  球対称な共形 Killing ベクトル場の分類。

  計量 `-dη² + dχ² + sin²χ dΩ²`（共形平坦・球対称な部分）に対して、
  球対称なベクトル場 `X = A ∂_η + B ∂_χ`（`A, B` は `(η, χ)` の関数）が
  共形 Killing 方程式 `L_X g = 2φ g` をみたすことは、成分ごとに
  `φ = A_η = B_χ`、`B_η = A_χ`、および角方向の成分
  `sin χ · A_η = cos χ · B` と同値である。
  このファイルでは、正則性の仮定（下の構造体の各欄）のもとで、
  解がちょうど三つの生成子 `ξ₀ = ∂_η`、
  `ξ₁ = (sin η cos χ, cos η sin χ)`、`ξ₂ = (cos η cos χ, −sin η sin χ)`
  の実線形結合であることを示す。すなわち、球対称な部門で残る対称性は
  この三つで尽き、三つは一次独立である。

  ここで扱うのは球対称な部門の分類だけである。球対称でない成分が
  残らないことと、中心拡大の不存在は含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import CFT.Quantum.ConformalKillingBracket

open Real
open scoped Topology

namespace CFT.ConformalKilling

/-- 三つの生成子の線形結合の `η` 成分：
`a + (b sin η + c cos η) cos χ` -/
noncomputable def ckA (a b c : ℝ) : ℝ → ℝ → ℝ :=
  fun η χ => a + (b * sin η + c * cos η) * cos χ

/-- 三つの生成子の線形結合の `χ` 成分：
`(b cos η − c sin η) sin χ` -/
noncomputable def ckB (_a b c : ℝ) : ℝ → ℝ → ℝ :=
  fun η χ => (b * cos η - c * sin η) * sin χ

/-- 球対称な共形 Killing ベクトル場：正則性と三つの成分方程式。
`eq_eta_chi` は `A_η = B_χ`、`eq_chi_eta` は `B_η = A_χ`、
`eq_angular` は角方向の成分 `sin χ · A_η = cos χ · B`。 -/
structure IsSphericallySymmetricConformalKilling (A B : ℝ → ℝ → ℝ) : Prop where
  diff_A_eta : ∀ χ, Differentiable ℝ fun η => A η χ
  diff_A_chi : ∀ η, Differentiable ℝ fun χ => A η χ
  diff_B_eta : ∀ χ, Differentiable ℝ fun η => B η χ
  diff_B_chi : ∀ η, Differentiable ℝ fun χ => B η χ
  diff_A_eta_eta : ∀ χ, Differentiable ℝ fun η => deriv (fun t => A t χ) η
  diff_A_eta_chi : ∀ η, Differentiable ℝ fun χ => deriv (fun t => A t χ) η
  cont_A_eta_chi : ∀ η, Continuous fun χ => deriv (fun t => deriv (fun s => A s t) η) χ
  eq_eta_chi : ∀ η χ, deriv (fun t => A t χ) η = deriv (fun t => B η t) χ
  eq_chi_eta : ∀ η χ, deriv (fun t => B t χ) η = deriv (fun t => A η t) χ
  eq_angular : ∀ η χ, sin χ * deriv (fun t => A t χ) η = cos χ * B η χ

/-- 調和振動子の解：`φ'' + φ = 0` なら
`φ x = φ 0 cos x + φ' 0 sin x`（エネルギー `ψ² + (ψ')²` の保存による） -/
theorem eq_cos_add_sin_of_second_deriv_add_self_eq_zero {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (h : ∀ x, deriv (deriv φ) x + φ x = 0) (x : ℝ) :
    φ x = φ 0 * cos x + deriv φ 0 * sin x := by
  set ψ : ℝ → ℝ := fun x => φ x - φ 0 * cos x - deriv φ 0 * sin x with hψdef
  have hψ : Differentiable ℝ ψ := by
    rw [hψdef]
    exact (hφ.sub ((differentiable_const _).mul differentiable_cos)).sub
      ((differentiable_const _).mul differentiable_sin)
  have hderivψ : deriv ψ = fun x => deriv φ x + φ 0 * sin x - deriv φ 0 * cos x := by
    funext x
    have h1 : HasDerivAt ψ (deriv φ x + φ 0 * sin x - deriv φ 0 * cos x) x := by
      rw [hψdef]
      convert ((hφ x).hasDerivAt.sub ((hasDerivAt_cos x).const_mul (φ 0))).sub
        ((hasDerivAt_sin x).const_mul (deriv φ 0)) using 1
      ring
    exact h1.deriv
  have hψ' : Differentiable ℝ (deriv ψ) := by
    rw [hderivψ]
    exact (hφ'.add ((differentiable_const _).mul differentiable_sin)).sub
      ((differentiable_const _).mul differentiable_cos)
  have hψeq : ∀ x, deriv (deriv ψ) x + ψ x = 0 := by
    intro x
    have h1 : HasDerivAt (deriv ψ)
        (deriv (deriv φ) x + φ 0 * cos x + deriv φ 0 * sin x) x := by
      rw [hderivψ]
      convert ((hφ' x).hasDerivAt.add ((hasDerivAt_sin x).const_mul (φ 0))).sub
        ((hasDerivAt_cos x).const_mul (deriv φ 0)) using 1
      ring
    rw [h1.deriv]
    show deriv (deriv φ) x + φ 0 * cos x + deriv φ 0 * sin x + ψ x = 0
    rw [hψdef]
    show deriv (deriv φ) x + φ 0 * cos x + deriv φ 0 * sin x
        + (φ x - φ 0 * cos x - deriv φ 0 * sin x) = 0
    linear_combination h x
  have hE : ∀ x, ψ x ^ 2 + deriv ψ x ^ 2 = ψ 0 ^ 2 + deriv ψ 0 ^ 2 := by
    intro x
    apply is_const_of_deriv_eq_zero (f := fun x => ψ x ^ 2 + deriv ψ x ^ 2) _ _ x 0
    · exact (hψ.pow 2).add (hψ'.pow 2)
    · intro y
      have h1 : HasDerivAt (fun x => ψ x ^ 2 + deriv ψ x ^ 2)
          (2 * ψ y * deriv ψ y + 2 * deriv ψ y * deriv (deriv ψ) y) y := by
        convert ((hψ y).hasDerivAt.pow 2).add ((hψ' y).hasDerivAt.pow 2) using 1
        ring
      rw [h1.deriv]
      linear_combination (2 * deriv ψ y) * hψeq y
  have hψ0 : ψ 0 = 0 := by
    rw [hψdef]
    simp
  have hderivψ0 : deriv ψ 0 = 0 := by
    rw [hderivψ]
    simp
  have hψx : ψ x = 0 := by
    have hEx := hE x
    rw [hψ0, hderivψ0] at hEx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hEx
    have hsq : ψ x ^ 2 = 0 :=
      ((add_eq_zero_iff_of_nonneg (sq_nonneg (ψ x)) (sq_nonneg (deriv ψ x))).mp hEx).1
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
  rw [hψdef] at hψx
  show φ x = φ 0 * cos x + deriv φ 0 * sin x
  have hψx' : φ x - φ 0 * cos x - deriv φ 0 * sin x = 0 := hψx
  linarith [hψx']

/-- 連続関数 `f` が `sin x · f x = 0` を全ての `x` でみたせば `f = 0`。
`sin` の零点でも連続性により値が決まる。 -/
theorem eq_zero_of_continuous_of_sin_mul_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, sin x * f x = 0) (x : ℝ) : f x = 0 := by
  by_contra hx
  have hev : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuousAt.eventually_ne hx
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ'⟩ := hev
  set t := min (δ / 2) (π / 4) with htdef
  have htpos : 0 < t := lt_min (by linarith) (by positivity)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htπ : t ≤ π / 4 := min_le_right _ _
  have hdist1 : dist (x + t) x = t := by
    rw [Real.dist_eq]
    simp [abs_of_pos htpos]
  have hdist2 : dist (x - t) x = t := by
    rw [Real.dist_eq]
    simp [abs_of_pos htpos]
  have hsin1 : sin (x + t) = 0 :=
    (mul_eq_zero.mp (h (x + t))).resolve_right (hδ' (by rw [hdist1]; exact htδ))
  have hsin2 : sin (x - t) = 0 :=
    (mul_eq_zero.mp (h (x - t))).resolve_right (hδ' (by rw [hdist2]; exact htδ))
  have hcos_t : cos t ≠ 0 :=
    ne_of_gt (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  have hsin_t : sin t ≠ 0 :=
    ne_of_gt (sin_pos_of_pos_of_lt_pi htpos (by linarith [pi_pos]))
  have e1 : sin x * cos t + cos x * sin t = 0 := by
    rw [← sin_add]
    exact hsin1
  have e2 : sin x * cos t - cos x * sin t = 0 := by
    rw [← sin_sub]
    exact hsin2
  have hsinx : sin x = 0 := by
    have hsc : sin x * cos t = 0 := by linarith [e1, e2]
    exact (mul_eq_zero.mp hsc).resolve_right hcos_t
  have hcosx : cos x = 0 := by
    have hcs : cos x * sin t = 0 := by linarith [e1, e2]
    exact (mul_eq_zero.mp hcs).resolve_right hsin_t
  have hsc := sin_sq_add_cos_sq x
  rw [hsinx, hcosx] at hsc
  norm_num at hsc

/-- `ckA` の `η` 微分 -/
theorem hasDerivAt_ckA_eta (a b c η χ : ℝ) :
    HasDerivAt (fun t => ckA a b c t χ) ((b * cos η - c * sin η) * cos χ) η := by
  have h := (hasDerivAt_const η a).add
    ((((hasDerivAt_sin η).const_mul b).add ((hasDerivAt_cos η).const_mul c)).mul_const (cos χ))
  have hfun : (fun t => ckA a b c t χ)
      = fun t => a + (b * sin t + c * cos t) * cos χ := rfl
  rw [hfun]
  convert h using 1
  ring

/-- `ckA` の `χ` 微分 -/
theorem hasDerivAt_ckA_chi (a b c η χ : ℝ) :
    HasDerivAt (fun t => ckA a b c η t) (-(b * sin η + c * cos η) * sin χ) χ := by
  have h := (hasDerivAt_const χ a).add
    ((hasDerivAt_cos χ).const_mul (b * sin η + c * cos η))
  have hfun : (fun t => ckA a b c η t)
      = fun t => a + (b * sin η + c * cos η) * cos t := rfl
  rw [hfun]
  convert h using 1
  ring

/-- `ckB` の `η` 微分 -/
theorem hasDerivAt_ckB_eta (a b c η χ : ℝ) :
    HasDerivAt (fun t => ckB a b c t χ) (-(b * sin η + c * cos η) * sin χ) η := by
  have h := (((hasDerivAt_cos η).const_mul b).sub
    ((hasDerivAt_sin η).const_mul c)).mul_const (sin χ)
  have hfun : (fun t => ckB a b c t χ)
      = fun t => (b * cos t - c * sin t) * sin χ := rfl
  rw [hfun]
  convert h using 1
  ring

/-- `ckB` の `χ` 微分 -/
theorem hasDerivAt_ckB_chi (a b c η χ : ℝ) :
    HasDerivAt (fun t => ckB a b c η t) ((b * cos η - c * sin η) * cos χ) χ := by
  have h := (hasDerivAt_sin χ).const_mul (b * cos η - c * sin η)
  have hfun : (fun t => ckB a b c η t)
      = fun t => (b * cos η - c * sin η) * sin t := rfl
  rw [hfun]
  convert h using 1

/-- 三つの生成子の線形結合は球対称な共形 Killing 方程式をみたす -/
theorem isCK_ck (a b c : ℝ) :
    IsSphericallySymmetricConformalKilling (ckA a b c) (ckB a b c) where
  diff_A_eta χ := fun η => (hasDerivAt_ckA_eta a b c η χ).differentiableAt
  diff_A_chi η := fun χ => (hasDerivAt_ckA_chi a b c η χ).differentiableAt
  diff_B_eta χ := fun η => (hasDerivAt_ckB_eta a b c η χ).differentiableAt
  diff_B_chi η := fun χ => (hasDerivAt_ckB_chi a b c η χ).differentiableAt
  diff_A_eta_eta χ := by
    have hfun : (fun η => deriv (fun t => ckA a b c t χ) η)
        = fun η => (b * cos η - c * sin η) * cos χ :=
      funext fun η => (hasDerivAt_ckA_eta a b c η χ).deriv
    rw [hfun]
    exact ((differentiable_cos.const_mul b).sub
      (differentiable_sin.const_mul c)).mul_const _
  diff_A_eta_chi η := by
    have hfun : (fun χ => deriv (fun t => ckA a b c t χ) η)
        = fun χ => (b * cos η - c * sin η) * cos χ :=
      funext fun χ => (hasDerivAt_ckA_eta a b c η χ).deriv
    rw [hfun]
    exact differentiable_cos.const_mul _
  cont_A_eta_chi η := by
    have hfun : (fun χ => deriv (fun t => deriv (fun s => ckA a b c s t) η) χ)
        = fun χ => (b * cos η - c * sin η) * (-sin χ) := by
      funext χ
      have hinner : (fun t => deriv (fun s => ckA a b c s t) η)
          = fun t => (b * cos η - c * sin η) * cos t :=
        funext fun t => (hasDerivAt_ckA_eta a b c η t).deriv
      rw [hinner]
      exact ((hasDerivAt_cos χ).const_mul _).deriv
    rw [hfun]
    exact continuous_const.mul continuous_sin.neg
  eq_eta_chi η χ := by
    rw [(hasDerivAt_ckA_eta a b c η χ).deriv, (hasDerivAt_ckB_chi a b c η χ).deriv]
  eq_chi_eta η χ := by
    rw [(hasDerivAt_ckB_eta a b c η χ).deriv, (hasDerivAt_ckA_chi a b c η χ).deriv]
  eq_angular η χ := by
    rw [(hasDerivAt_ckA_eta a b c η χ).deriv]
    show sin χ * ((b * cos η - c * sin η) * cos χ)
        = cos χ * ((b * cos η - c * sin η) * sin χ)
    ring

/-- `ckA` は三つの生成子の `η` 成分の線形結合 -/
theorem ckA_eq_combination (a b c η χ : ℝ) :
    ckA a b c η χ = a * xiEta.1 η χ + b * xi1.1 η χ + c * xi2.1 η χ := by
  simp only [ckA, xiEta, xi1, xi2]
  ring

/-- `ckB` は三つの生成子の `χ` 成分の線形結合 -/
theorem ckB_eq_combination (a b c η χ : ℝ) :
    ckB a b c η χ = a * xiEta.2 η χ + b * xi1.2 η χ + c * xi2.2 η χ := by
  simp only [ckB, xiEta, xi1, xi2]
  ring

/-- 三つの生成子は一次独立である（`η` 成分だけから係数が決まる） -/
theorem eq_zero_of_ckA_eq_zero {a b c : ℝ}
    (h : ∀ η χ, ckA a b c η χ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := h 0 0
  have h2 := h (π / 2) 0
  have h3 := h 0 π
  simp only [ckA, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, sin_pi, cos_pi] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- 分類：球対称な共形 Killing ベクトル場は三つの生成子の線形結合で尽きる -/
theorem exists_ck_of_isCK {A B : ℝ → ℝ → ℝ}
    (h : IsSphericallySymmetricConformalKilling A B) :
    ∃ a b c, (∀ η χ, A η χ = ckA a b c η χ) ∧ ∀ η χ, B η χ = ckB a b c η χ := by
  -- 角方向の方程式を `χ` で微分すると `A_ηχ + B = 0` が出る
  have key : ∀ η χ, deriv (fun t => deriv (fun s => A s t) η) χ = -B η χ := by
    intro η χ
    have hcont : Continuous
        fun χ => deriv (fun t => deriv (fun s => A s t) η) χ + B η χ :=
      (h.cont_A_eta_chi η).add (h.diff_B_chi η).continuous
    have hsin : ∀ χ, sin χ
        * (deriv (fun t => deriv (fun s => A s t) η) χ + B η χ) = 0 := by
      intro χ
      have hL : HasDerivAt (fun χ => sin χ * deriv (fun t => A t χ) η)
          (cos χ * deriv (fun t => A t χ) η
            + sin χ * deriv (fun t => deriv (fun s => A s t) η) χ) χ := by
        convert (hasDerivAt_sin χ).mul (h.diff_A_eta_chi η χ).hasDerivAt using 1
      have hR : HasDerivAt (fun χ => cos χ * B η χ)
          (-sin χ * B η χ + cos χ * deriv (fun t => B η t) χ) χ := by
        convert (hasDerivAt_cos χ).mul (h.diff_B_chi η χ).hasDerivAt using 1
      have hfun : (fun χ => sin χ * deriv (fun t => A t χ) η)
          = fun χ => cos χ * B η χ :=
        funext fun χ => h.eq_angular η χ
      have hderiv : cos χ * deriv (fun t => A t χ) η
            + sin χ * deriv (fun t => deriv (fun s => A s t) η) χ
          = -sin χ * B η χ + cos χ * deriv (fun t => B η t) χ := by
        have hcong := congrFun (congrArg deriv hfun) χ
        rwa [hL.deriv, hR.deriv] at hcong
      linear_combination hderiv - cos χ * h.eq_eta_chi η χ
    have hzero := eq_zero_of_continuous_of_sin_mul_eq_zero hcont hsin χ
    linarith [hzero]
  have hB0 : ∀ η, B η 0 = 0 := by
    intro η
    have h0 := h.eq_angular η 0
    simpa using h0.symm
  set Q : ℝ → ℝ := fun η => deriv (fun t => A t 0) η with hQdef
  have hQdiff : Differentiable ℝ Q := h.diff_A_eta_eta 0
  -- `χ ↦ A_η` は `χ` の調和振動子で、`B(η, 0) = 0` から `A_η = Q(η) cos χ`
  have hI : ∀ η χ, deriv (fun t => A t χ) η = Q η * cos χ := by
    intro η χ
    have hderivφ : deriv (fun χ => deriv (fun t => A t χ) η) = fun χ => -B η χ :=
      funext fun χ => key η χ
    have hφ' : Differentiable ℝ (deriv fun χ => deriv (fun t => A t χ) η) := by
      rw [hderivφ]
      exact (h.diff_B_chi η).neg
    have heq : ∀ χ, deriv (deriv fun χ => deriv (fun t => A t χ) η) χ
        + deriv (fun t => A t χ) η = 0 := by
      intro χ
      rw [hderivφ, ((h.diff_B_chi η χ).hasDerivAt.neg).deriv, ← h.eq_eta_chi η χ]
      ring
    have hsol := eq_cos_add_sin_of_second_deriv_add_self_eq_zero
      (h.diff_A_eta_chi η) hφ' heq χ
    simpa [hQdef, hderivφ, hB0 η] using hsol
  -- `B = −A_ηχ` から `B = Q(η) sin χ`
  have hII : ∀ η χ, B η χ = Q η * sin χ := by
    intro η χ
    have hφfun : (fun χ => deriv (fun t => A t χ) η) = fun χ => Q η * cos χ :=
      funext fun χ => hI η χ
    have hD : deriv (fun t => deriv (fun s => A s t) η) χ = Q η * -sin χ := by
      have hD' : deriv (fun χ => deriv (fun t => A t χ) η) χ = Q η * -sin χ := by
        rw [hφfun]
        exact ((hasDerivAt_cos χ).const_mul _).deriv
      exact hD'
    rw [key η χ] at hD
    linear_combination -hD
  -- `A_χ = B_η = Q'(η) sin χ`
  have hIV : ∀ η χ, deriv (fun t => A η t) χ = deriv Q η * sin χ := by
    intro η χ
    rw [← h.eq_chi_eta η χ]
    have hfun : (fun t => B t χ) = fun t => Q t * sin χ :=
      funext fun t => hII t χ
    rw [hfun]
    exact ((hQdiff η).hasDerivAt.mul_const (sin χ)).deriv
  -- `χ` 方向に積分して `A = R(η) − Q'(η) cos χ`
  set R : ℝ → ℝ := fun η => A η 0 + deriv Q η with hRdef
  have hIII : ∀ η χ, A η χ = R η - deriv Q η * cos χ := by
    intro η χ
    have hψdiff : Differentiable ℝ fun χ => A η χ + deriv Q η * cos χ :=
      (h.diff_A_chi η).add (differentiable_cos.const_mul _)
    have hψderiv : ∀ χ, deriv (fun χ => A η χ + deriv Q η * cos χ) χ = 0 := by
      intro χ
      have h1 : HasDerivAt (fun χ => A η χ + deriv Q η * cos χ)
          (deriv (fun t => A η t) χ + deriv Q η * -sin χ) χ :=
        (h.diff_A_chi η χ).hasDerivAt.add ((hasDerivAt_cos χ).const_mul _)
      rw [h1.deriv, hIV η χ]
      ring
    have hconst := is_const_of_deriv_eq_zero hψdiff hψderiv χ 0
    simp only [cos_zero, mul_one] at hconst
    show A η χ = (A η 0 + deriv Q η) - deriv Q η * cos χ
    linarith [hconst]
  -- `R(η) = A(η, π/2)` で、その `η` 微分は `Q(η) cos (π/2) = 0`。よって `R` は定数
  have hReq : ∀ η, R η = A η (π / 2) := by
    intro η
    have hπ := hIII η (π / 2)
    simp only [cos_pi_div_two, mul_zero, sub_zero] at hπ
    exact hπ.symm
  have hRfun : R = fun η => A η (π / 2) := funext hReq
  have hRdiff : Differentiable ℝ R := by
    rw [hRfun]
    exact h.diff_A_eta (π / 2)
  have hRderiv : ∀ η, deriv R η = 0 := by
    intro η
    rw [hRfun, hI η (π / 2)]
    simp
  have hRconst : ∀ η, R η = R 0 :=
    fun η => is_const_of_deriv_eq_zero hRdiff hRderiv η 0
  -- `P = −Q'` と置くと `A = R(0) + P(η) cos χ`、`P' = Q`、`P'' + P = 0`
  set P : ℝ → ℝ := fun η => -deriv Q η with hPdef
  have hV : ∀ η χ, A η χ = R 0 + P η * cos χ := by
    intro η χ
    rw [hIII η χ, hRconst η]
    show R 0 - deriv Q η * cos χ = R 0 + (-deriv Q η) * cos χ
    ring
  have hPeq : ∀ η, P η = A η 0 - R 0 := by
    intro η
    have h0 := hV η 0
    simp only [cos_zero, mul_one] at h0
    linarith [h0]
  have hPfun' : P = fun η => A η 0 - R 0 := funext hPeq
  have hPdiff : Differentiable ℝ P := by
    rw [hPfun']
    exact (h.diff_A_eta 0).sub (differentiable_const _)
  have hPderiv : deriv P = Q := by
    funext η
    rw [hPfun', deriv_sub (h.diff_A_eta 0 η) (differentiableAt_const _)]
    simp [hQdef]
  have hPdiff' : Differentiable ℝ (deriv P) := by
    rw [hPderiv]
    exact hQdiff
  have hPeq2 : ∀ η, deriv (deriv P) η + P η = 0 := by
    intro η
    rw [hPderiv]
    show deriv Q η + (-deriv Q η) = 0
    ring
  have hPsol : ∀ η, P η = P 0 * cos η + deriv P 0 * sin η :=
    fun η => eq_cos_add_sin_of_second_deriv_add_self_eq_zero hPdiff hPdiff' hPeq2 η
  refine ⟨R 0, deriv P 0, P 0, ?_, ?_⟩
  · intro η χ
    rw [hV η χ, hPsol η]
    show R 0 + (P 0 * cos η + deriv P 0 * sin η) * cos χ
        = ckA (R 0) (deriv P 0) (P 0) η χ
    simp only [ckA]
    ring
  · intro η χ
    rw [hII η χ]
    have hQeq : Q η = deriv P η := by rw [← hPderiv]
    rw [hQeq]
    have hPfun : P = fun η => P 0 * cos η + deriv P 0 * sin η := funext hPsol
    have hderivP : deriv P η = deriv P 0 * cos η - P 0 * sin η := by
      have h1 : HasDerivAt P (deriv P 0 * cos η - P 0 * sin η) η := by
        have h2 := ((hasDerivAt_cos η).const_mul (P 0)).add
          ((hasDerivAt_sin η).const_mul (deriv P 0))
        have h3 := h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hPfun)
        convert h3 using 1
        ring
      exact h1.deriv
    rw [hderivP]
    show (deriv P 0 * cos η - P 0 * sin η) * sin χ
        = ckB (R 0) (deriv P 0) (P 0) η χ
    simp only [ckB]

/-- 分類の組立て：解は三つの生成子の線形結合とちょうど一致する -/
theorem isCK_iff_exists_ck {A B : ℝ → ℝ → ℝ} :
    IsSphericallySymmetricConformalKilling A B
      ↔ ∃ a b c, A = ckA a b c ∧ B = ckB a b c := by
  constructor
  · intro h
    obtain ⟨a, b, c, hA, hB⟩ := exists_ck_of_isCK h
    exact ⟨a, b, c, funext fun η => funext fun χ => hA η χ,
      funext fun η => funext fun χ => hB η χ⟩
  · rintro ⟨a, b, c, rfl, rfl⟩
    exact isCK_ck a b c

/-- 分類（生成子の形）：解は `ξ₀, ξ₁, ξ₂` の線形結合で尽きる -/
theorem exists_combination_of_isCK {A B : ℝ → ℝ → ℝ}
    (h : IsSphericallySymmetricConformalKilling A B) :
    ∃ a b c, ∀ η χ,
      A η χ = a * xiEta.1 η χ + b * xi1.1 η χ + c * xi2.1 η χ
        ∧ B η χ = a * xiEta.2 η χ + b * xi1.2 η χ + c * xi2.2 η χ := by
  obtain ⟨a, b, c, hA, hB⟩ := exists_ck_of_isCK h
  refine ⟨a, b, c, fun η χ => ⟨?_, ?_⟩⟩
  · rw [hA η χ, ckA_eq_combination]
  · rw [hB η χ, ckB_eq_combination]

end CFT.ConformalKilling
