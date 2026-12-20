/-
  球対称でない成分の排除と、局所的な拘束との接続。

  座標 `(η, χ, θ)` と計量 `-dη² + dχ² + sin²χ dθ²` に対して、
  一般のベクトル場 `X = A ∂_η + B ∂_χ + C ∂_θ`（`A, B, C` は
  `(η, χ, θ)` の関数）の共形 Killing 方程式 `L_X g = 2φ g` は、
  `φ = A_η` と置いて φ を消去すると、成分ごとに
  `A_η = B_χ`、`B_η = A_χ`、`sin²χ · C_η = A_θ`、
  `sin²χ · C_χ + B_θ = 0`、
  `sin χ cos χ · B + sin²χ · C_θ = sin²χ · A_η`
  と書ける。ここでは角方向を一つだけ取り出す。4 次元では角成分が
  もう一つあり、その成分との結合の形式化は含まない。

  共形 Killing 方程式だけでは角成分は排除できない。回転
  `X = ∂_θ`（`A = B = 0`、`C = 1`）は Killing ベクトル場であり、
  角成分は消えない。また `η, χ` 成分の回転不変性という前提を外すと、
  `sin χ ≠ 0` の領域では
  `A = sin η sin χ cos θ`、`B = -cos η cos χ cos θ`、
  `C = cos η sin θ / sin χ` のように `θ` に依存する解も存在する
  （この例の形式化は含まない）。

  このファイルで示すのは、前提を最小化した条件付きの排除である。
  `η, χ` 成分が回転不変（`θ` に依存しない）であることだけを仮定し、
  角成分 `C` には何も仮定しない。このとき `ηθ` 成分と `χθ` 成分から
  `C_η = C_χ = 0` が従い（`sin χ = 0` の点では連続性による）、
  `θθ` 成分から `C_θ` は定数になる。その定数は、角方向の方程式を
  `χ = 0` で微分することにより零でなければならない。したがって
  `C` は定数であり、`A, B` は球対称な部門の分類により三つの生成子
  `ξ₀, ξ₁, ξ₂` の線形結合で尽きる。残る自由度は定数の回転だけであり、
  それも一点で `C = 0` と置けば消える。定数の回転は球対称な関数
  （`θ` に依存しない関数）への作用には現れないので、球対称な
  アンザッツの場への残るゲージの作用は三つの生成子の作用に一致する。

  局所的な拘束については、拘束が `Ω` から `W` を決めることを
  「拘束の解集合が関数のグラフである」という形の入力として明示し、
  その入力のもとで `W` に独立な局所自由度が残らないことを示す。
  拘束 `N±, M` と線形の剛性からこのグラフの性質を導くことは含まない。
  `η, χ` 成分の回転不変性を、球対称なアンザッツの保存や回転全体との
  可換性から導くことも含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import CFT.Quantum.ConformalKillingGaugeAlgebra

open Real

namespace CFT.ConformalKilling

/-! ### 一般の成分に対する共形 Killing 方程式 -/

/-- 一般のベクトル場 `X = A ∂_η + B ∂_χ + C ∂_θ` の共形 Killing
方程式（`φ = A_η` として φ を消去した成分の形）と、その正則性。
`eq_eta_theta` は `sin²χ · C_η = A_θ`、`eq_chi_theta` は
`sin²χ · C_χ + B_θ = 0`、`eq_angular` は `θθ` 成分
`sin χ cos χ · B + sin²χ · C_θ = sin²χ · A_η` である。 -/
structure IsGeneralConformalKilling (A B C : ℝ → ℝ → ℝ → ℝ) : Prop where
  diff_A_eta : ∀ χ θ, Differentiable ℝ fun η => A η χ θ
  diff_A_chi : ∀ η θ, Differentiable ℝ fun χ => A η χ θ
  diff_A_theta : ∀ η χ, Differentiable ℝ fun θ => A η χ θ
  diff_B_eta : ∀ χ θ, Differentiable ℝ fun η => B η χ θ
  diff_B_chi : ∀ η θ, Differentiable ℝ fun χ => B η χ θ
  diff_B_theta : ∀ η χ, Differentiable ℝ fun θ => B η χ θ
  diff_C_eta : ∀ χ θ, Differentiable ℝ fun η => C η χ θ
  diff_C_chi : ∀ η θ, Differentiable ℝ fun χ => C η χ θ
  diff_C_theta : ∀ η χ, Differentiable ℝ fun θ => C η χ θ
  diff_A_eta_eta : ∀ χ θ, Differentiable ℝ fun η => deriv (fun t => A t χ θ) η
  diff_A_eta_chi : ∀ η θ, Differentiable ℝ fun χ => deriv (fun t => A t χ θ) η
  cont_A_eta_chi : ∀ η θ,
    Continuous fun χ => deriv (fun t => deriv (fun s => A s t θ) η) χ
  cont_C_eta_chi : ∀ η θ, Continuous fun χ => deriv (fun t => C t χ θ) η
  cont_C_chi_chi : ∀ η θ, Continuous fun χ => deriv (fun t => C η t θ) χ
  eq_eta_chi : ∀ η χ θ, deriv (fun t => A t χ θ) η = deriv (fun t => B η t θ) χ
  eq_chi_eta : ∀ η χ θ, deriv (fun t => B t χ θ) η = deriv (fun t => A η t θ) χ
  eq_eta_theta : ∀ η χ θ,
    sin χ ^ 2 * deriv (fun t => C t χ θ) η = deriv (fun t => A η χ t) θ
  eq_chi_theta : ∀ η χ θ,
    sin χ ^ 2 * deriv (fun t => C η t θ) χ + deriv (fun t => B η χ t) θ = 0
  eq_angular : ∀ η χ θ,
    sin χ * cos χ * B η χ θ + sin χ ^ 2 * deriv (fun t => C η χ t) θ
      = sin χ ^ 2 * deriv (fun t => A t χ θ) η

/-- `θ` に依存しない成分の `θ` 微分は零である -/
theorem deriv_theta_eq_zero_of_theta_indep {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ η χ θ, F η χ θ = F η χ 0) (η χ θ : ℝ) :
    deriv (fun t => F η χ t) θ = 0 := by
  have hfun : (fun t => F η χ t) = fun _ => F η χ 0 :=
    funext fun t => hF η χ t
  rw [hfun]
  simp

/-- 連続関数 `f` が `sin²x · f x = 0` を全ての `x` でみたせば `f = 0` -/
theorem eq_zero_of_continuous_of_sin_sq_mul_eq_zero {f : ℝ → ℝ}
    (hf : Continuous f) (h : ∀ x, sin x ^ 2 * f x = 0) (x : ℝ) :
    f x = 0 := by
  have hsin : ∀ x, sin x * f x = 0 := by
    apply eq_zero_of_continuous_of_sin_mul_eq_zero
      (f := fun x => sin x * f x) (continuous_sin.mul hf)
    intro y
    linear_combination h y
  exact eq_zero_of_continuous_of_sin_mul_eq_zero hf hsin x

/-! ### 回転不変な `η, χ` 成分のもとでの角成分の排除 -/

/-- `A` が `θ` に依存しなければ、`ηθ` 成分から `C_η = 0` である。
`sin χ = 0` の点では `C_η` の連続性により回復する -/
theorem deriv_C_eta_eq_zero_of_theta_indep {A B C : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hA : ∀ η χ θ, A η χ θ = A η χ 0) (η χ θ : ℝ) :
    deriv (fun t => C t χ θ) η = 0 := by
  apply eq_zero_of_continuous_of_sin_sq_mul_eq_zero (h.cont_C_eta_chi η θ)
  intro χ
  rw [h.eq_eta_theta η χ θ, deriv_theta_eq_zero_of_theta_indep hA η χ θ]

/-- `B` が `θ` に依存しなければ、`χθ` 成分から `C_χ = 0` である。
`sin χ = 0` の点では `C_χ` の連続性により回復する -/
theorem deriv_C_chi_eq_zero_of_theta_indep {A B C : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hB : ∀ η χ θ, B η χ θ = B η χ 0) (η χ θ : ℝ) :
    deriv (fun t => C η t θ) χ = 0 := by
  apply eq_zero_of_continuous_of_sin_sq_mul_eq_zero (h.cont_C_chi_chi η θ)
  intro χ
  have heq := h.eq_chi_theta η χ θ
  rw [deriv_theta_eq_zero_of_theta_indep hB η χ θ, add_zero] at heq
  exact heq

/-- 角成分は `η` と `χ` のどちらにも依存しない：
`C η χ θ = C 0 0 θ` -/
theorem C_eq_C_zero_zero_theta_of_theta_indep {A B C : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hA : ∀ η χ θ, A η χ θ = A η χ 0)
    (hB : ∀ η χ θ, B η χ θ = B η χ 0) (η χ θ : ℝ) :
    C η χ θ = C 0 0 θ := by
  have hη : C η χ θ = C 0 χ θ :=
    is_const_of_deriv_eq_zero (h.diff_C_eta χ θ)
      (fun η => deriv_C_eta_eq_zero_of_theta_indep h hA η χ θ) η 0
  have hχ : C 0 χ θ = C 0 0 θ :=
    is_const_of_deriv_eq_zero (h.diff_C_chi 0 θ)
      (fun χ => deriv_C_chi_eq_zero_of_theta_indep h hB 0 χ θ) χ 0
  rw [hη, hχ]

/-- 角方向の方程式の回復と `C_θ = 0`：
`θθ` 成分から `C_θ` は定数 `k` になり、角方向の方程式
`cos χ · B + k sin χ = sin χ · A_η` が全ての `χ` で成り立つ
（`sin χ = 0` の点では連続性による）。この式を `χ = 0` で微分すると
`B_χ + k = A_η` となり、`A_η = B_χ` と合わせて `k = 0` が出る -/
theorem angular_eq_and_deriv_C_theta_eq_zero_of_theta_indep
    {A B C : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hA : ∀ η χ θ, A η χ θ = A η χ 0)
    (hB : ∀ η χ θ, B η χ θ = B η χ 0) :
    (∀ η χ, sin χ * deriv (fun t => A t χ 0) η = cos χ * B η χ 0)
      ∧ ∀ η χ θ, deriv (fun t => C η χ t) θ = 0 := by
  set k : ℝ := deriv (fun t => A t (π / 2) 0) 0 with hkdef
  -- `C_θ` は定数 `k` である（`χ = π / 2` での `θθ` 成分による）
  have hCθ : ∀ η χ θ, deriv (fun t => C η χ t) θ = k := by
    intro η χ θ
    have hfun : (fun t => C η χ t) = fun t => C 0 (π / 2) t :=
      funext fun t => by
        rw [C_eq_C_zero_zero_theta_of_theta_indep h hA hB η χ t,
          C_eq_C_zero_zero_theta_of_theta_indep h hA hB 0 (π / 2) t]
    have heq := h.eq_angular 0 (π / 2) θ
    simp only [sin_pi_div_two, cos_pi_div_two] at heq
    have hAη : deriv (fun t => A t (π / 2) θ) 0 = k := by
      rw [hkdef]
      congr 1
      exact funext fun t => hA t (π / 2) θ
    rw [hfun]
    linarith [heq, hAη]
  -- 角方向の方程式 `cos χ · B + k sin χ = sin χ · A_η`
  have hstar : ∀ η χ,
      cos χ * B η χ 0 + k * sin χ = sin χ * deriv (fun t => A t χ 0) η := by
    intro η χ
    have hcont : Continuous fun χ =>
        cos χ * B η χ 0 + k * sin χ - sin χ * deriv (fun t => A t χ 0) η :=
      ((continuous_cos.mul (h.diff_B_chi η 0).continuous).add
        (continuous_const.mul continuous_sin)).sub
        (continuous_sin.mul (h.diff_A_eta_chi η 0).continuous)
    have hsin : ∀ χ, sin χ
        * (cos χ * B η χ 0 + k * sin χ
          - sin χ * deriv (fun t => A t χ 0) η) = 0 := by
      intro χ
      have heq := h.eq_angular η χ 0
      rw [hCθ η χ 0] at heq
      linear_combination heq
    have hzero := eq_zero_of_continuous_of_sin_mul_eq_zero hcont hsin χ
    linarith [hzero]
  -- `χ = 0` で微分して `k = 0` を得る
  have hk : k = 0 := by
    have hfun : (fun χ => cos χ * B 0 χ 0 + k * sin χ)
        = fun χ => sin χ * deriv (fun t => A t χ 0) 0 :=
      funext fun χ => hstar 0 χ
    have hL : HasDerivAt (fun χ => cos χ * B 0 χ 0 + k * sin χ)
        (-sin 0 * B 0 0 0 + cos 0 * deriv (fun t => B 0 t 0) 0
          + k * cos 0) 0 := by
      convert ((hasDerivAt_cos 0).mul (h.diff_B_chi 0 0 0).hasDerivAt).add
        ((hasDerivAt_sin 0).const_mul k) using 1
    have hR : HasDerivAt (fun χ => sin χ * deriv (fun t => A t χ 0) 0)
        (cos 0 * deriv (fun t => A t 0 0) 0
          + sin 0 * deriv (fun χ => deriv (fun t => A t χ 0) 0) 0) 0 := by
      convert (hasDerivAt_sin 0).mul (h.diff_A_eta_chi 0 0 0).hasDerivAt
        using 1
    have hderiv : -sin 0 * B 0 0 0 + cos 0 * deriv (fun t => B 0 t 0) 0
          + k * cos 0
        = cos 0 * deriv (fun t => A t 0 0) 0
          + sin 0 * deriv (fun χ => deriv (fun t => A t χ 0) 0) 0 := by
      have hcong := congrFun (congrArg deriv hfun) 0
      rwa [hL.deriv, hR.deriv] at hcong
    simp only [sin_zero, cos_zero] at hderiv
    have heq := h.eq_eta_chi 0 0 0
    linarith [hderiv, heq]
  refine ⟨fun η χ => by have := hstar η χ; rw [hk] at this; linarith [this],
    fun η χ θ => by rw [hCθ η χ θ, hk]⟩

/-- 条件付き分類：`η, χ` 成分が回転不変な共形 Killing ベクトル場は、
三つの生成子の線形結合と定数の回転で尽きる。角成分への仮定はない -/
theorem exists_ck_and_const_C_of_theta_indep {A B C : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hA : ∀ η χ θ, A η χ θ = A η χ 0)
    (hB : ∀ η χ θ, B η χ θ = B η χ 0) :
    ∃ a b c k, (∀ η χ θ, A η χ θ = ckA a b c η χ)
      ∧ (∀ η χ θ, B η χ θ = ckB a b c η χ)
      ∧ ∀ η χ θ, C η χ θ = k := by
  obtain ⟨hang, hCθ⟩ :=
    angular_eq_and_deriv_C_theta_eq_zero_of_theta_indep h hA hB
  have hslice : IsSphericallySymmetricConformalKilling
      (fun η χ => A η χ 0) (fun η χ => B η χ 0) :=
    ⟨fun χ => h.diff_A_eta χ 0, fun η => h.diff_A_chi η 0,
      fun χ => h.diff_B_eta χ 0, fun η => h.diff_B_chi η 0,
      fun χ => h.diff_A_eta_eta χ 0, fun η => h.diff_A_eta_chi η 0,
      fun η => h.cont_A_eta_chi η 0,
      fun η χ => h.eq_eta_chi η χ 0, fun η χ => h.eq_chi_eta η χ 0,
      fun η χ => hang η χ⟩
  obtain ⟨a, b, c, hA', hB'⟩ := exists_ck_of_isCK hslice
  refine ⟨a, b, c, C 0 0 0, fun η χ θ => by rw [hA η χ θ]; exact hA' η χ,
    fun η χ θ => by rw [hB η χ θ]; exact hB' η χ, fun η χ θ => ?_⟩
  rw [C_eq_C_zero_zero_theta_of_theta_indep h hA hB η χ θ]
  exact is_const_of_deriv_eq_zero (h.diff_C_theta 0 0)
    (fun θ => hCθ 0 0 θ) θ 0

/-- 定数の回転も一点で消えれば、残るのは三つの生成子ちょうどである -/
theorem exists_ck_of_theta_indep_of_C_eq_zero {A B C : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hA : ∀ η χ θ, A η χ θ = A η χ 0)
    (hB : ∀ η χ θ, B η χ θ = B η χ 0)
    {η₀ χ₀ θ₀ : ℝ} (hC : C η₀ χ₀ θ₀ = 0) :
    ∃ a b c, (∀ η χ θ, A η χ θ = ckA a b c η χ)
      ∧ (∀ η χ θ, B η χ θ = ckB a b c η χ)
      ∧ ∀ η χ θ, C η χ θ = 0 := by
  obtain ⟨a, b, c, k, hA', hB', hC'⟩ :=
    exists_ck_and_const_C_of_theta_indep h hA hB
  have hk : k = 0 := by rw [← hC' η₀ χ₀ θ₀]; exact hC
  exact ⟨a, b, c, hA', hB', fun η χ θ => by rw [hC' η χ θ, hk]⟩

/-! ### 回転は共形 Killing 方程式だけでは排除できない -/

/-- 回転 `X = ∂_θ` は共形 Killing ベクトル場である -/
theorem isGeneralConformalKilling_rotation :
    IsGeneralConformalKilling (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ _ => 1) where
  diff_A_eta _ _ := differentiable_const _
  diff_A_chi _ _ := differentiable_const _
  diff_A_theta _ _ := differentiable_const _
  diff_B_eta _ _ := differentiable_const _
  diff_B_chi _ _ := differentiable_const _
  diff_B_theta _ _ := differentiable_const _
  diff_C_eta _ _ := differentiable_const _
  diff_C_chi _ _ := differentiable_const _
  diff_C_theta _ _ := differentiable_const _
  diff_A_eta_eta _ _ := by
    simp only [deriv_const]
    exact differentiable_const _
  diff_A_eta_chi _ _ := by
    simp only [deriv_const]
    exact differentiable_const _
  cont_A_eta_chi _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_C_eta_chi _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_C_chi_chi _ _ := by
    simp only [deriv_const]
    exact continuous_const
  eq_eta_chi _ _ _ := by simp
  eq_chi_eta _ _ _ := by simp
  eq_eta_theta _ _ _ := by simp
  eq_chi_theta _ _ _ := by simp
  eq_angular _ _ _ := by simp

/-- 角成分は共形 Killing 方程式だけでは排除できない：
`η, χ` 成分が回転不変でも、角成分が恒等的に `1` の解が存在する -/
theorem exists_angular_component_not_excluded :
    ∃ A B C : ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling A B C
      ∧ (∀ η χ θ, A η χ θ = A η χ 0)
      ∧ (∀ η χ θ, B η χ θ = B η χ 0)
      ∧ ∀ η χ θ, C η χ θ = 1 :=
  ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 1,
    isGeneralConformalKilling_rotation,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### 球対称な関数への作用 -/

/-- ベクトル場の関数への作用 `X(f) = A f_η + B f_χ + C f_θ` -/
noncomputable def actionOn (A B C f : ℝ → ℝ → ℝ → ℝ) (η χ θ : ℝ) : ℝ :=
  A η χ θ * deriv (fun t => f t χ θ) η
    + B η χ θ * deriv (fun t => f η t θ) χ
    + C η χ θ * deriv (fun t => f η χ t) θ

/-- 球対称な関数（`θ` に依存しない関数）への作用には定数の回転は
現れず、三つの生成子の線形結合の作用に一致する。球対称な
アンザッツの場 `Ω, W` への残るゲージの作用はこの形である -/
theorem actionOn_eq_ck_of_theta_indep {A B C f : ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling A B C)
    (hA : ∀ η χ θ, A η χ θ = A η χ 0)
    (hB : ∀ η χ θ, B η χ θ = B η χ 0)
    (hf : ∀ η χ θ, f η χ θ = f η χ 0) :
    ∃ a b c k, (∀ η χ θ, A η χ θ = ckA a b c η χ)
      ∧ (∀ η χ θ, B η χ θ = ckB a b c η χ)
      ∧ (∀ η χ θ, C η χ θ = k)
      ∧ ∀ η χ θ, actionOn A B C f η χ θ
          = ckA a b c η χ * deriv (fun t => f t χ 0) η
            + ckB a b c η χ * deriv (fun t => f η t 0) χ := by
  obtain ⟨a, b, c, k, hA', hB', hC'⟩ :=
    exists_ck_and_const_C_of_theta_indep h hA hB
  refine ⟨a, b, c, k, hA', hB', hC', fun η χ θ => ?_⟩
  have e1 : deriv (fun t => f t χ θ) η = deriv (fun t => f t χ 0) η :=
    congrArg (fun g => deriv g η) (funext fun t => hf t χ θ)
  have e2 : deriv (fun t => f η t θ) χ = deriv (fun t => f η t 0) χ :=
    congrArg (fun g => deriv g χ) (funext fun t => hf η t θ)
  have e3 : deriv (fun t => f η χ t) θ = 0 :=
    deriv_theta_eq_zero_of_theta_indep hf η χ θ
  simp only [actionOn]
  rw [hA' η χ θ, hB' η χ θ, hC' η χ θ, e1, e2, e3]
  ring

/-! ### 局所的な拘束との接続 -/

/-- 局所的な拘束が `Ω` から `W` を決めることの入力の形：
拘束の解集合が関数のグラフである。拘束 `N±, M` と線形の剛性から
この性質を導くことは、ここでは入力として残す -/
def ConstraintDeterminesW
    (Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop) : Prop :=
  ∃ F : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ),
    ∀ Ω W, Constraint Ω W ↔ W = F Ω

/-- 拘束が `W` を決めれば、同じ `Ω` に対する `W` は一意である：
`W` に独立な局所自由度は残らない -/
theorem eq_of_constraintDeterminesW
    {Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop}
    (h : ConstraintDeterminesW Constraint) {Ω W W' : ℝ → ℝ → ℝ}
    (hW : Constraint Ω W) (hW' : Constraint Ω W') : W = W' := by
  obtain ⟨F, hF⟩ := h
  rw [(hF Ω W).mp hW, (hF Ω W').mp hW']

/-- 拘束が `W` を決めれば、各 `Ω` に対して拘束をみたす `W` が
ちょうど一つ存在する。ゲージ変換で `Ω` が移っても、移った先の
`W` は拘束により一意に決まる -/
theorem existsUnique_W_of_constraintDeterminesW
    {Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop}
    (h : ConstraintDeterminesW Constraint) (Ω : ℝ → ℝ → ℝ) :
    ∃! W, Constraint Ω W := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F Ω, (hF Ω (F Ω)).mpr rfl,
    fun W hW => (hF Ω W).mp hW⟩

/-! ### 組立て -/

/-- 組立て：角成分は共形 Killing 方程式だけでは排除できないこと、
`η, χ` 成分の回転不変性のもとでは三つの生成子と定数の回転で
尽きること、拘束がグラフの形で `W` を決める入力のもとでは
`W` が一意に決まること -/
theorem conformal_killing_angular_assembly :
    (∃ A B C : ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling A B C
        ∧ (∀ η χ θ, A η χ θ = A η χ 0)
        ∧ (∀ η χ θ, B η χ θ = B η χ 0)
        ∧ ∀ η χ θ, C η χ θ = 1)
      ∧ (∀ A B C : ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling A B C
          → (∀ η χ θ, A η χ θ = A η χ 0)
          → (∀ η χ θ, B η χ θ = B η χ 0)
          → ∃ a b c k, (∀ η χ θ, A η χ θ = ckA a b c η χ)
              ∧ (∀ η χ θ, B η χ θ = ckB a b c η χ)
              ∧ ∀ η χ θ, C η χ θ = k)
      ∧ (∀ Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop,
          ConstraintDeterminesW Constraint
            → ∀ Ω, ∃! W, Constraint Ω W) :=
  ⟨exists_angular_component_not_excluded,
    fun _ _ _ h hA hB => exists_ck_and_const_C_of_theta_indep h hA hB,
    fun _ h Ω => existsUnique_W_of_constraintDeterminesW h Ω⟩

end CFT.ConformalKilling
