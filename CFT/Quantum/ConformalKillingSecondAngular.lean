/-
  第 2 の角成分を含む分類と、無限小の回転不変性からの導出。

  座標 `(η, χ, θ, φ)` と計量
  `-dη² + dχ² + sin²χ (dθ² + sin²θ dφ²)` に対して、一般のベクトル場
  `X = A ∂_η + B ∂_χ + C ∂_θ + D ∂_φ`（成分は `(η, χ, θ, φ)` の関数）の
  共形 Killing 方程式 `L_X g = 2φ g` は、`φ = A_η` と置いて φ を消去すると
  成分ごとに
  `A_η = B_χ`、`B_η = A_χ`、
  `sin²χ · C_η = A_θ`、`sin²χ · C_χ + B_θ = 0`、
  `sin²χ sin²θ · D_η = A_φ`、`sin²χ sin²θ · D_χ + B_φ = 0`、
  `sin²χ sin²θ · D_θ + sin²χ · C_φ = 0`、
  `sin χ cos χ · B + sin²χ · C_θ = sin²χ · A_η`、
  `sin χ cos χ sin²θ · B + sin²χ sin θ cos θ · C
    + sin²χ sin²θ · D_φ = sin²χ sin²θ · A_η`
  と書ける。

  角方向が一つだけの場合は、回転不変な `η, χ` 成分のもとでも定数の
  角成分が残った。角方向が二つあると事情が変わる。`θθ` 成分と `χ = 0`
  での微分から `C_θ = 0`、`θφ` 成分を `θ = 0` で見ると `C_φ = 0` となり
  `C` は定数になるが、`φφ` 成分の `sin θ cos θ · C` の項がその定数を
  零に強制する。すなわち `∂_θ` は球面の Killing ベクトル場ではなく、
  残る角成分は `φ` 方向の定数の回転 `D = const` だけである。
  `X = ∂_φ` は実際に解であり、この残りは排除できない。

  回転不変性については、`η, χ` 成分の `θ` 微分と `φ` 微分が零である
  という無限小の形（回転の生成子との交換子が零であること）から、
  有限の回転不変性（`θ, φ` に依存しないこと）を導く。無限小の形そのものを、
  球対称なアンザッツの保存や回転全体との可換性から導くことは含まない。
  局所的な拘束からグラフの性質を導くことも含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import CFT.Quantum.ConformalKillingAngularExclusion

open Real

namespace CFT.ConformalKilling

/-! ### 二つの角成分に対する共形 Killing 方程式 -/

/-- 一般のベクトル場 `X = A ∂_η + B ∂_χ + C ∂_θ + D ∂_φ` の共形 Killing
方程式（`φ = A_η` として φ を消去した成分の形）と、その正則性 -/
structure IsGeneralConformalKilling4 (A B C D : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  diff_A_eta : ∀ χ θ φ, Differentiable ℝ fun η => A η χ θ φ
  diff_A_chi : ∀ η θ φ, Differentiable ℝ fun χ => A η χ θ φ
  diff_A_theta : ∀ η χ φ, Differentiable ℝ fun θ => A η χ θ φ
  diff_A_phi : ∀ η χ θ, Differentiable ℝ fun φ => A η χ θ φ
  diff_B_eta : ∀ χ θ φ, Differentiable ℝ fun η => B η χ θ φ
  diff_B_chi : ∀ η θ φ, Differentiable ℝ fun χ => B η χ θ φ
  diff_B_theta : ∀ η χ φ, Differentiable ℝ fun θ => B η χ θ φ
  diff_B_phi : ∀ η χ θ, Differentiable ℝ fun φ => B η χ θ φ
  diff_C_eta : ∀ χ θ φ, Differentiable ℝ fun η => C η χ θ φ
  diff_C_chi : ∀ η θ φ, Differentiable ℝ fun χ => C η χ θ φ
  diff_C_theta : ∀ η χ φ, Differentiable ℝ fun θ => C η χ θ φ
  diff_C_phi : ∀ η χ θ, Differentiable ℝ fun φ => C η χ θ φ
  diff_D_eta : ∀ χ θ φ, Differentiable ℝ fun η => D η χ θ φ
  diff_D_chi : ∀ η θ φ, Differentiable ℝ fun χ => D η χ θ φ
  diff_D_theta : ∀ η χ φ, Differentiable ℝ fun θ => D η χ θ φ
  diff_D_phi : ∀ η χ θ, Differentiable ℝ fun φ => D η χ θ φ
  diff_A_eta_eta : ∀ χ θ φ, Differentiable ℝ fun η => deriv (fun t => A t χ θ φ) η
  diff_A_eta_chi : ∀ η θ φ, Differentiable ℝ fun χ => deriv (fun t => A t χ θ φ) η
  cont_A_eta_chi : ∀ η θ φ,
    Continuous fun χ => deriv (fun t => deriv (fun s => A s t θ φ) η) χ
  cont_C_eta_chi : ∀ η θ φ, Continuous fun χ => deriv (fun t => C t χ θ φ) η
  cont_C_chi_chi : ∀ η θ φ, Continuous fun χ => deriv (fun t => C η t θ φ) χ
  cont_C_phi_chi : ∀ η θ φ, Continuous fun χ => deriv (fun t => C η χ θ t) φ
  cont_D_eta_chi : ∀ η θ φ, Continuous fun χ => deriv (fun t => D t χ θ φ) η
  cont_D_eta_theta : ∀ η χ φ, Continuous fun θ => deriv (fun t => D t χ θ φ) η
  cont_D_chi_chi : ∀ η θ φ, Continuous fun χ => deriv (fun t => D η t θ φ) χ
  cont_D_chi_theta : ∀ η χ φ, Continuous fun θ => deriv (fun t => D η t θ φ) χ
  cont_D_theta_chi : ∀ η θ φ, Continuous fun χ => deriv (fun t => D η χ t φ) θ
  cont_D_theta_theta : ∀ η χ φ, Continuous fun θ => deriv (fun t => D η χ t φ) θ
  cont_D_phi_theta : ∀ η χ φ, Continuous fun θ => deriv (fun t => D η χ θ t) φ
  eq_eta_chi : ∀ η χ θ φ,
    deriv (fun t => A t χ θ φ) η = deriv (fun t => B η t θ φ) χ
  eq_chi_eta : ∀ η χ θ φ,
    deriv (fun t => B t χ θ φ) η = deriv (fun t => A η t θ φ) χ
  eq_eta_theta : ∀ η χ θ φ,
    sin χ ^ 2 * deriv (fun t => C t χ θ φ) η = deriv (fun t => A η χ t φ) θ
  eq_chi_theta : ∀ η χ θ φ,
    sin χ ^ 2 * deriv (fun t => C η t θ φ) χ + deriv (fun t => B η χ t φ) θ = 0
  eq_eta_phi : ∀ η χ θ φ,
    sin χ ^ 2 * sin θ ^ 2 * deriv (fun t => D t χ θ φ) η
      = deriv (fun t => A η χ θ t) φ
  eq_chi_phi : ∀ η χ θ φ,
    sin χ ^ 2 * sin θ ^ 2 * deriv (fun t => D η t θ φ) χ
      + deriv (fun t => B η χ θ t) φ = 0
  eq_theta_phi : ∀ η χ θ φ,
    sin χ ^ 2 * sin θ ^ 2 * deriv (fun t => D η χ t φ) θ
      + sin χ ^ 2 * deriv (fun t => C η χ θ t) φ = 0
  eq_angular : ∀ η χ θ φ,
    sin χ * cos χ * B η χ θ φ + sin χ ^ 2 * deriv (fun t => C η χ t φ) θ
      = sin χ ^ 2 * deriv (fun t => A t χ θ φ) η
  eq_phi_phi : ∀ η χ θ φ,
    sin χ * cos χ * sin θ ^ 2 * B η χ θ φ
      + sin χ ^ 2 * sin θ * cos θ * C η χ θ φ
      + sin χ ^ 2 * sin θ ^ 2 * deriv (fun t => D η χ θ t) φ
      = sin χ ^ 2 * sin θ ^ 2 * deriv (fun t => A t χ θ φ) η

/-- `θ, φ` に依存しない成分の `θ` 微分は零である -/
theorem deriv_theta_eq_zero_of_theta_phi_indep {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ η χ θ φ, F η χ θ φ = F η χ 0 0) (η χ θ φ : ℝ) :
    deriv (fun t => F η χ t φ) θ = 0 := by
  have hfun : (fun t => F η χ t φ) = fun _ => F η χ 0 0 :=
    funext fun t => hF η χ t φ
  rw [hfun]
  simp

/-- `θ, φ` に依存しない成分の `φ` 微分は零である -/
theorem deriv_phi_eq_zero_of_theta_phi_indep {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ η χ θ φ, F η χ θ φ = F η χ 0 0) (η χ θ φ : ℝ) :
    deriv (fun t => F η χ θ t) φ = 0 := by
  have hfun : (fun t => F η χ θ t) = fun _ => F η χ 0 0 :=
    funext fun t => hF η χ θ t
  rw [hfun]
  simp

/-! ### 無限小の回転不変性から有限の回転不変性へ -/

/-- `θ` 微分と `φ` 微分がともに零なら、成分は `θ, φ` に依存しない。
回転の生成子との交換子が零であるという無限小の不変性から、
有限の回転不変性が従う -/
theorem theta_phi_indep_of_deriv_eq_zero {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hθdiff : ∀ η χ φ, Differentiable ℝ fun θ => F η χ θ φ)
    (hφdiff : ∀ η χ θ, Differentiable ℝ fun φ => F η χ θ φ)
    (hθ : ∀ η χ θ φ, deriv (fun t => F η χ t φ) θ = 0)
    (hφ : ∀ η χ θ φ, deriv (fun t => F η χ θ t) φ = 0)
    (η χ θ φ : ℝ) :
    F η χ θ φ = F η χ 0 0 := by
  have h1 : F η χ θ φ = F η χ 0 φ :=
    is_const_of_deriv_eq_zero (hθdiff η χ φ) (fun θ => hθ η χ θ φ) θ 0
  have h2 : F η χ 0 φ = F η χ 0 0 :=
    is_const_of_deriv_eq_zero (hφdiff η χ 0) (fun φ => hφ η χ 0 φ) φ 0
  rw [h1, h2]

/-! ### 回転不変な `η, χ` 成分のもとでの角成分の排除 -/

/-- `A` が `θ, φ` に依存しなければ、`ηθ` 成分から `C_η = 0` である -/
theorem deriv_C_eta_eq_zero_of_theta_phi_indep4 {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0) (η χ θ φ : ℝ) :
    deriv (fun t => C t χ θ φ) η = 0 := by
  apply eq_zero_of_continuous_of_sin_sq_mul_eq_zero (h.cont_C_eta_chi η θ φ)
  intro χ
  rw [h.eq_eta_theta η χ θ φ, deriv_theta_eq_zero_of_theta_phi_indep hA η χ θ φ]

/-- `B` が `θ, φ` に依存しなければ、`χθ` 成分から `C_χ = 0` である -/
theorem deriv_C_chi_eq_zero_of_theta_phi_indep4 {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) (η χ θ φ : ℝ) :
    deriv (fun t => C η t θ φ) χ = 0 := by
  apply eq_zero_of_continuous_of_sin_sq_mul_eq_zero (h.cont_C_chi_chi η θ φ)
  intro χ
  have heq := h.eq_chi_theta η χ θ φ
  rw [deriv_theta_eq_zero_of_theta_phi_indep hB η χ θ φ, add_zero] at heq
  exact heq

/-- `A` が `θ, φ` に依存しなければ、`ηφ` 成分から `D_η = 0` である。
`sin χ = 0` と `sin θ = 0` の点では連続性により回復する -/
theorem deriv_D_eta_eq_zero_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0) (η χ θ φ : ℝ) :
    deriv (fun t => D t χ θ φ) η = 0 := by
  have h1 : ∀ θ, sin θ ^ 2 * deriv (fun t => D t χ θ φ) η = 0 := by
    intro θ
    apply eq_zero_of_continuous_of_sin_sq_mul_eq_zero
      (f := fun χ => sin θ ^ 2 * deriv (fun t => D t χ θ φ) η)
      (continuous_const.mul (h.cont_D_eta_chi η θ φ))
    intro χ
    have heq := h.eq_eta_phi η χ θ φ
    rw [deriv_phi_eq_zero_of_theta_phi_indep hA η χ θ φ] at heq
    linear_combination heq
  exact eq_zero_of_continuous_of_sin_sq_mul_eq_zero
    (h.cont_D_eta_theta η χ φ) h1 θ

/-- `B` が `θ, φ` に依存しなければ、`χφ` 成分から `D_χ = 0` である。
`sin χ = 0` と `sin θ = 0` の点では連続性により回復する -/
theorem deriv_D_chi_eq_zero_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) (η χ θ φ : ℝ) :
    deriv (fun t => D η t θ φ) χ = 0 := by
  have h1 : ∀ θ, sin θ ^ 2 * deriv (fun t => D η t θ φ) χ = 0 := by
    intro θ
    apply eq_zero_of_continuous_of_sin_sq_mul_eq_zero
      (f := fun χ => sin θ ^ 2 * deriv (fun t => D η t θ φ) χ)
      (continuous_const.mul (h.cont_D_chi_chi η θ φ))
    intro χ
    have heq := h.eq_chi_phi η χ θ φ
    rw [deriv_phi_eq_zero_of_theta_phi_indep hB η χ θ φ, add_zero] at heq
    linear_combination heq
  exact eq_zero_of_continuous_of_sin_sq_mul_eq_zero
    (h.cont_D_chi_theta η χ φ) h1 θ

/-- 第 1 の角成分は `η` と `χ` のどちらにも依存しない -/
theorem C_eq_C_zero_zero_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) (η χ θ φ : ℝ) :
    C η χ θ φ = C 0 0 θ φ := by
  have hη : C η χ θ φ = C 0 χ θ φ :=
    is_const_of_deriv_eq_zero (h.diff_C_eta χ θ φ)
      (fun η => deriv_C_eta_eq_zero_of_theta_phi_indep4 h hA η χ θ φ) η 0
  have hχ : C 0 χ θ φ = C 0 0 θ φ :=
    is_const_of_deriv_eq_zero (h.diff_C_chi 0 θ φ)
      (fun χ => deriv_C_chi_eq_zero_of_theta_phi_indep4 h hB 0 χ θ φ) χ 0
  rw [hη, hχ]

/-- 第 2 の角成分は `η` と `χ` のどちらにも依存しない -/
theorem D_eq_D_zero_zero_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) (η χ θ φ : ℝ) :
    D η χ θ φ = D 0 0 θ φ := by
  have hη : D η χ θ φ = D 0 χ θ φ :=
    is_const_of_deriv_eq_zero (h.diff_D_eta χ θ φ)
      (fun η => deriv_D_eta_eq_zero_of_theta_phi_indep h hA η χ θ φ) η 0
  have hχ : D 0 χ θ φ = D 0 0 θ φ :=
    is_const_of_deriv_eq_zero (h.diff_D_chi 0 θ φ)
      (fun χ => deriv_D_chi_eq_zero_of_theta_phi_indep h hB 0 χ θ φ) χ 0
  rw [hη, hχ]

/-- `θθ` 成分の回復と `C_θ = 0`、`A_η` の値：
角方向の方程式 `cos χ · B = sin χ · A_η` が全ての `χ` で成り立ち、
`A_η` は `(0, π / 2)` で零である -/
theorem angular_eq_and_deriv_C_theta_eq_zero_of_theta_phi_indep
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) :
    (∀ η χ, sin χ * deriv (fun t => A t χ 0 0) η = cos χ * B η χ 0 0)
      ∧ (∀ η χ θ φ, deriv (fun t => C η χ t φ) θ = 0)
      ∧ deriv (fun t => A t (π / 2) 0 0) 0 = 0 := by
  set k : ℝ := deriv (fun t => A t (π / 2) 0 0) 0 with hkdef
  -- `C_θ` は定数 `k` である（`χ = π / 2` での `θθ` 成分による）
  have hCθ : ∀ η χ θ φ, deriv (fun t => C η χ t φ) θ = k := by
    intro η χ θ φ
    have hfun : (fun t => C η χ t φ) = fun t => C 0 (π / 2) t φ :=
      funext fun t => by
        rw [C_eq_C_zero_zero_of_theta_phi_indep h hA hB η χ t φ,
          C_eq_C_zero_zero_of_theta_phi_indep h hA hB 0 (π / 2) t φ]
    have heq := h.eq_angular 0 (π / 2) θ φ
    simp only [sin_pi_div_two, cos_pi_div_two] at heq
    have hAη : deriv (fun t => A t (π / 2) θ φ) 0 = k := by
      rw [hkdef]
      congr 1
      exact funext fun t => hA t (π / 2) θ φ
    rw [hfun]
    linarith [heq, hAη]
  -- 角方向の方程式 `cos χ · B + k sin χ = sin χ · A_η`
  have hstar : ∀ η χ,
      cos χ * B η χ 0 0 + k * sin χ = sin χ * deriv (fun t => A t χ 0 0) η := by
    intro η χ
    have hcont : Continuous fun χ =>
        cos χ * B η χ 0 0 + k * sin χ - sin χ * deriv (fun t => A t χ 0 0) η :=
      ((continuous_cos.mul (h.diff_B_chi η 0 0).continuous).add
        (continuous_const.mul continuous_sin)).sub
        (continuous_sin.mul (h.diff_A_eta_chi η 0 0).continuous)
    have hsin : ∀ χ, sin χ
        * (cos χ * B η χ 0 0 + k * sin χ
          - sin χ * deriv (fun t => A t χ 0 0) η) = 0 := by
      intro χ
      have heq := h.eq_angular η χ 0 0
      rw [hCθ η χ 0 0] at heq
      linear_combination heq
    have hzero := eq_zero_of_continuous_of_sin_mul_eq_zero hcont hsin χ
    linarith [hzero]
  -- `χ = 0` で微分して `k = 0` を得る
  have hk : k = 0 := by
    have hfun : (fun χ => cos χ * B 0 χ 0 0 + k * sin χ)
        = fun χ => sin χ * deriv (fun t => A t χ 0 0) 0 :=
      funext fun χ => hstar 0 χ
    have hL : HasDerivAt (fun χ => cos χ * B 0 χ 0 0 + k * sin χ)
        (-sin 0 * B 0 0 0 0 + cos 0 * deriv (fun t => B 0 t 0 0) 0
          + k * cos 0) 0 := by
      convert ((hasDerivAt_cos 0).mul (h.diff_B_chi 0 0 0 0).hasDerivAt).add
        ((hasDerivAt_sin 0).const_mul k) using 1
    have hR : HasDerivAt (fun χ => sin χ * deriv (fun t => A t χ 0 0) 0)
        (cos 0 * deriv (fun t => A t 0 0 0) 0
          + sin 0 * deriv (fun χ => deriv (fun t => A t χ 0 0) 0) 0) 0 := by
      convert (hasDerivAt_sin 0).mul (h.diff_A_eta_chi 0 0 0 0).hasDerivAt
        using 1
    have hderiv : -sin 0 * B 0 0 0 0 + cos 0 * deriv (fun t => B 0 t 0 0) 0
          + k * cos 0
        = cos 0 * deriv (fun t => A t 0 0 0) 0
          + sin 0 * deriv (fun χ => deriv (fun t => A t χ 0 0) 0) 0 := by
      have hcong := congrFun (congrArg deriv hfun) 0
      rwa [hL.deriv, hR.deriv] at hcong
    simp only [sin_zero, cos_zero] at hderiv
    have heq := h.eq_eta_chi 0 0 0 0
    linarith [hderiv, heq]
  refine ⟨fun η χ => by have := hstar η χ; rw [hk] at this; linarith [this],
    fun η χ θ φ => by rw [hCθ η χ θ φ, hk], hk⟩

/-- `θφ` 成分の回復：`sin²θ · D_θ + C_φ = 0`。
`sin χ = 0` の点では連続性により回復する -/
theorem theta_phi_eq_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D) (η χ θ φ : ℝ) :
    sin θ ^ 2 * deriv (fun t => D η χ t φ) θ
      + deriv (fun t => C η χ θ t) φ = 0 := by
  have hcont : Continuous fun χ =>
      sin θ ^ 2 * deriv (fun t => D η χ t φ) θ
        + deriv (fun t => C η χ θ t) φ :=
    (continuous_const.mul (h.cont_D_theta_chi η θ φ)).add
      (h.cont_C_phi_chi η θ φ)
  have hsin : ∀ χ, sin χ ^ 2
      * (sin θ ^ 2 * deriv (fun t => D η χ t φ) θ
        + deriv (fun t => C η χ θ t) φ) = 0 := by
    intro χ
    linear_combination h.eq_theta_phi η χ θ φ
  have hzero := eq_zero_of_continuous_of_sin_sq_mul_eq_zero hcont hsin χ
  exact hzero

/-- 第 1 の角成分は消え、第 2 の角成分は定数である：
`C_θ = 0` と `θφ` 成分から `C` は定数になり、`φφ` 成分の
`sin θ cos θ · C` の項がその定数を零に強制し、あわせて `D_φ = 0`、
`θφ` 成分から `D_θ = 0` が出る -/
theorem C_eq_zero_and_D_const_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) :
    (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = D 0 0 0 0 := by
  obtain ⟨-, hCθ, hk⟩ :=
    angular_eq_and_deriv_C_theta_eq_zero_of_theta_phi_indep h hA hB
  -- `C` は `θ` に依存しない
  have hCθindep : ∀ η χ θ φ, C η χ θ φ = C η χ 0 φ := by
    intro η χ θ φ
    exact is_const_of_deriv_eq_zero (h.diff_C_theta η χ φ)
      (fun θ => hCθ η χ θ φ) θ 0
  -- `θφ` 成分を `θ = 0` で見ると `C_φ = 0` で、`C` は定数である
  have hCφ : ∀ η χ θ φ, deriv (fun t => C η χ θ t) φ = 0 := by
    intro η χ θ φ
    have h0 : deriv (fun t => C η χ 0 t) φ = 0 := by
      have h0' := theta_phi_eq_of_theta_phi_indep h η χ 0 φ
      simpa using h0'
    have hfun : (fun t => C η χ θ t) = fun t => C η χ 0 t :=
      funext fun t => hCθindep η χ θ t
    rw [hfun]
    exact h0
  have hCconst : ∀ η χ θ φ, C η χ θ φ = C 0 0 0 0 := by
    intro η χ θ φ
    rw [C_eq_C_zero_zero_of_theta_phi_indep h hA hB η χ θ φ,
      hCθindep 0 0 θ φ]
    exact is_const_of_deriv_eq_zero (h.diff_C_phi 0 0 0)
      (fun φ => hCφ 0 0 0 φ) φ 0
  -- `φφ` 成分（`η = 0, χ = π / 2`）から
  -- `sin θ cos θ · C + sin²θ · D_φ = 0`
  have hφφ : ∀ θ φ, sin θ * cos θ * C 0 0 0 0
      + sin θ ^ 2 * deriv (fun t => D 0 (π / 2) θ t) φ = 0 := by
    intro θ φ
    have heq := h.eq_phi_phi 0 (π / 2) θ φ
    have hAη : deriv (fun t => A t (π / 2) θ φ) 0 = 0 := by
      have hfun : (fun t => A t (π / 2) θ φ) = fun t => A t (π / 2) 0 0 :=
        funext fun t => hA t (π / 2) θ φ
      rw [hfun]
      exact hk
    rw [hCconst 0 (π / 2) θ φ, hAη] at heq
    simp only [sin_pi_div_two, cos_pi_div_two] at heq
    linear_combination heq
  -- `cos θ · C + sin θ · D_φ = 0` が全ての `θ` で成り立ち、
  -- `θ = 0` で `C` の定数が零になる
  have hC0 : C 0 0 0 0 = 0 := by
    have hcont : ∀ φ, Continuous fun θ =>
        cos θ * C 0 0 0 0 + sin θ * deriv (fun t => D 0 (π / 2) θ t) φ :=
      fun φ => (continuous_cos.mul continuous_const).add
        (continuous_sin.mul (h.cont_D_phi_theta 0 (π / 2) φ))
    have hsin : ∀ θ φ, sin θ
        * (cos θ * C 0 0 0 0 + sin θ * deriv (fun t => D 0 (π / 2) θ t) φ)
        = 0 := by
      intro θ φ
      linear_combination hφφ θ φ
    have hzero := eq_zero_of_continuous_of_sin_mul_eq_zero (hcont 0)
      (fun θ => hsin θ 0) 0
    simpa using hzero
  have hC : ∀ η χ θ φ, C η χ θ φ = 0 := by
    intro η χ θ φ
    rw [hCconst η χ θ φ, hC0]
  -- `D_φ = 0`：`sin θ · D_φ = 0` と連続性による
  have hDφ : ∀ η χ θ φ, deriv (fun t => D η χ θ t) φ = 0 := by
    intro η χ θ φ
    have hfun : (fun t => D η χ θ t) = fun t => D 0 (π / 2) θ t :=
      funext fun t => by
        rw [D_eq_D_zero_zero_of_theta_phi_indep h hA hB η χ θ t,
          D_eq_D_zero_zero_of_theta_phi_indep h hA hB 0 (π / 2) θ t]
    rw [hfun]
    have hsin : ∀ θ, sin θ * deriv (fun t => D 0 (π / 2) θ t) φ = 0 := by
      intro θ
      have heq := hφφ θ φ
      rw [hC0] at heq
      simp only [mul_zero, zero_add] at heq
      -- `sin²θ · D_φ = 0` から、連続性で `sin θ · D_φ = 0` を回復する
      exact eq_zero_of_continuous_of_sin_mul_eq_zero
        (f := fun θ => sin θ * deriv (fun t => D 0 (π / 2) θ t) φ)
        (continuous_sin.mul (h.cont_D_phi_theta 0 (π / 2) φ))
        (fun θ => by
          have heq' := hφφ θ φ
          rw [hC0] at heq'
          simp only [mul_zero, zero_add] at heq'
          linear_combination heq') θ
    exact eq_zero_of_continuous_of_sin_mul_eq_zero
      (h.cont_D_phi_theta 0 (π / 2) φ) hsin θ
  -- `D_θ = 0`：`θφ` 成分と `C_φ = 0`、連続性による
  have hDθ : ∀ η χ θ φ, deriv (fun t => D η χ t φ) θ = 0 := by
    intro η χ θ φ
    have hsin : ∀ θ, sin θ ^ 2 * deriv (fun t => D η χ t φ) θ = 0 := by
      intro θ
      have heq := theta_phi_eq_of_theta_phi_indep h η χ θ φ
      rw [hCφ η χ θ φ, add_zero] at heq
      exact heq
    exact eq_zero_of_continuous_of_sin_sq_mul_eq_zero
      (h.cont_D_theta_theta η χ φ) hsin θ
  refine ⟨hC, fun η χ θ φ => ?_⟩
  rw [D_eq_D_zero_zero_of_theta_phi_indep h hA hB η χ θ φ]
  have h1 : D 0 0 θ φ = D 0 0 0 φ :=
    is_const_of_deriv_eq_zero (h.diff_D_theta 0 0 φ)
      (fun θ => hDθ 0 0 θ φ) θ 0
  have h2 : D 0 0 0 φ = D 0 0 0 0 :=
    is_const_of_deriv_eq_zero (h.diff_D_phi 0 0 0)
      (fun φ => hDφ 0 0 0 φ) φ 0
  rw [h1, h2]

/-- 分類：`η, χ` 成分が回転不変な共形 Killing ベクトル場は、三つの
生成子の線形結合と `φ` 方向の定数の回転で尽き、第 1 の角成分は消える。
角成分への仮定はない -/
theorem exists_ck_and_const_D_of_theta_phi_indep {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) :
    ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = k := by
  obtain ⟨hang, -, -⟩ :=
    angular_eq_and_deriv_C_theta_eq_zero_of_theta_phi_indep h hA hB
  obtain ⟨hC, hD⟩ := C_eq_zero_and_D_const_of_theta_phi_indep h hA hB
  have hslice : IsSphericallySymmetricConformalKilling
      (fun η χ => A η χ 0 0) (fun η χ => B η χ 0 0) :=
    ⟨fun χ => h.diff_A_eta χ 0 0, fun η => h.diff_A_chi η 0 0,
      fun χ => h.diff_B_eta χ 0 0, fun η => h.diff_B_chi η 0 0,
      fun χ => h.diff_A_eta_eta χ 0 0, fun η => h.diff_A_eta_chi η 0 0,
      fun η => h.cont_A_eta_chi η 0 0,
      fun η χ => h.eq_eta_chi η χ 0 0, fun η χ => h.eq_chi_eta η χ 0 0,
      fun η χ => hang η χ⟩
  obtain ⟨a, b, c, hA', hB'⟩ := exists_ck_of_isCK hslice
  exact ⟨a, b, c, D 0 0 0 0,
    fun η χ θ φ => by rw [hA η χ θ φ]; exact hA' η χ,
    fun η χ θ φ => by rw [hB η χ θ φ]; exact hB' η χ,
    hC, hD⟩

/-- 分類（無限小の形）：`η, χ` 成分の `θ` 微分と `φ` 微分が零であれば、
有限の回転不変性を経由して同じ分類が得られる -/
theorem exists_ck_and_const_D_of_deriv_eq_zero {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hAθ : ∀ η χ θ φ, deriv (fun t => A η χ t φ) θ = 0)
    (hAφ : ∀ η χ θ φ, deriv (fun t => A η χ θ t) φ = 0)
    (hBθ : ∀ η χ θ φ, deriv (fun t => B η χ t φ) θ = 0)
    (hBφ : ∀ η χ θ φ, deriv (fun t => B η χ θ t) φ = 0) :
    ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = k :=
  exists_ck_and_const_D_of_theta_phi_indep h
    (fun η χ θ φ => theta_phi_indep_of_deriv_eq_zero
      h.diff_A_theta h.diff_A_phi hAθ hAφ η χ θ φ)
    (fun η χ θ φ => theta_phi_indep_of_deriv_eq_zero
      h.diff_B_theta h.diff_B_phi hBθ hBφ η χ θ φ)

/-- 定数の回転も一点で消えれば、残るのは三つの生成子ちょうどである -/
theorem exists_ck_of_theta_phi_indep_of_D_eq_zero {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0)
    {η₀ χ₀ θ₀ φ₀ : ℝ} (hD : D η₀ χ₀ θ₀ φ₀ = 0) :
    ∃ a b c, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = 0 := by
  obtain ⟨a, b, c, k, hA', hB', hC', hD'⟩ :=
    exists_ck_and_const_D_of_theta_phi_indep h hA hB
  have hk : k = 0 := by rw [← hD' η₀ χ₀ θ₀ φ₀]; exact hD
  exact ⟨a, b, c, hA', hB', hC', fun η χ θ φ => by rw [hD' η χ θ φ, hk]⟩

/-! ### `φ` 方向の回転は排除できない -/

/-- 回転 `X = ∂_φ` は共形 Killing ベクトル場である -/
theorem isGeneralConformalKilling4_rotation :
    IsGeneralConformalKilling4 (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 1) where
  diff_A_eta _ _ _ := differentiable_const _
  diff_A_chi _ _ _ := differentiable_const _
  diff_A_theta _ _ _ := differentiable_const _
  diff_A_phi _ _ _ := differentiable_const _
  diff_B_eta _ _ _ := differentiable_const _
  diff_B_chi _ _ _ := differentiable_const _
  diff_B_theta _ _ _ := differentiable_const _
  diff_B_phi _ _ _ := differentiable_const _
  diff_C_eta _ _ _ := differentiable_const _
  diff_C_chi _ _ _ := differentiable_const _
  diff_C_theta _ _ _ := differentiable_const _
  diff_C_phi _ _ _ := differentiable_const _
  diff_D_eta _ _ _ := differentiable_const _
  diff_D_chi _ _ _ := differentiable_const _
  diff_D_theta _ _ _ := differentiable_const _
  diff_D_phi _ _ _ := differentiable_const _
  diff_A_eta_eta _ _ _ := by
    simp only [deriv_const]
    exact differentiable_const _
  diff_A_eta_chi _ _ _ := by
    simp only [deriv_const]
    exact differentiable_const _
  cont_A_eta_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_C_eta_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_C_chi_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_C_phi_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_eta_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_eta_theta _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_chi_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_chi_theta _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_theta_chi _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_theta_theta _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  cont_D_phi_theta _ _ _ := by
    simp only [deriv_const]
    exact continuous_const
  eq_eta_chi _ _ _ _ := by simp
  eq_chi_eta _ _ _ _ := by simp
  eq_eta_theta _ _ _ _ := by simp
  eq_chi_theta _ _ _ _ := by simp
  eq_eta_phi _ _ _ _ := by simp
  eq_chi_phi _ _ _ _ := by simp
  eq_theta_phi _ _ _ _ := by simp
  eq_angular _ _ _ _ := by simp
  eq_phi_phi _ _ _ _ := by simp

/-- 第 2 の角成分は共形 Killing 方程式だけでは排除できない：
`η, χ` 成分が回転不変でも、第 2 の角成分が恒等的に `1` の解が存在する -/
theorem exists_second_angular_component_not_excluded :
    ∃ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling4 A B C D
      ∧ (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
      ∧ (∀ η χ θ φ, B η χ θ φ = B η χ 0 0)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = 1 :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 1,
    isGeneralConformalKilling4_rotation,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

/-! ### 球対称な関数への作用 -/

/-- ベクトル場の関数への作用
`X(f) = A f_η + B f_χ + C f_θ + D f_φ` -/
noncomputable def actionOn4 (A B C D f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η χ θ φ : ℝ) : ℝ :=
  A η χ θ φ * deriv (fun t => f t χ θ φ) η
    + B η χ θ φ * deriv (fun t => f η t θ φ) χ
    + C η χ θ φ * deriv (fun t => f η χ t φ) θ
    + D η χ θ φ * deriv (fun t => f η χ θ t) φ

/-- 球対称な関数（`θ, φ` に依存しない関数）への作用には定数の回転は
現れず、三つの生成子の線形結合の作用に一致する -/
theorem actionOn4_eq_ck_of_theta_phi_indep {A B C D f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0)
    (hf : ∀ η χ θ φ, f η χ θ φ = f η χ 0 0) :
    ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ (∀ η χ θ φ, D η χ θ φ = k)
      ∧ ∀ η χ θ φ, actionOn4 A B C D f η χ θ φ
          = ckA a b c η χ * deriv (fun t => f t χ 0 0) η
            + ckB a b c η χ * deriv (fun t => f η t 0 0) χ := by
  obtain ⟨a, b, c, k, hA', hB', hC', hD'⟩ :=
    exists_ck_and_const_D_of_theta_phi_indep h hA hB
  refine ⟨a, b, c, k, hA', hB', hC', hD', fun η χ θ φ => ?_⟩
  have e1 : deriv (fun t => f t χ θ φ) η = deriv (fun t => f t χ 0 0) η :=
    congrArg (fun g => deriv g η) (funext fun t => hf t χ θ φ)
  have e2 : deriv (fun t => f η t θ φ) χ = deriv (fun t => f η t 0 0) χ :=
    congrArg (fun g => deriv g χ) (funext fun t => hf η t θ φ)
  have e3 : deriv (fun t => f η χ t φ) θ = 0 :=
    deriv_theta_eq_zero_of_theta_phi_indep hf η χ θ φ
  have e4 : deriv (fun t => f η χ θ t) φ = 0 :=
    deriv_phi_eq_zero_of_theta_phi_indep hf η χ θ φ
  simp only [actionOn4]
  rw [hA' η χ θ φ, hB' η χ θ φ, hC' η χ θ φ, hD' η χ θ φ, e1, e2, e3, e4]
  ring

/-! ### 組立て -/

/-- 組立て：第 2 の角成分は共形 Killing 方程式だけでは排除できないこと、
`η, χ` 成分の回転不変性のもとでは三つの生成子と `φ` 方向の定数の回転で
尽き第 1 の角成分は消えること、無限小の回転不変性からも同じ分類が
得られること -/
theorem conformal_killing_second_angular_assembly :
    (∃ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling4 A B C D
        ∧ (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
        ∧ (∀ η χ θ φ, B η χ θ φ = B η χ 0 0)
        ∧ (∀ η χ θ φ, C η χ θ φ = 0)
        ∧ ∀ η χ θ φ, D η χ θ φ = 1)
      ∧ (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling4 A B C D
          → (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
          → (∀ η χ θ φ, B η χ θ φ = B η χ 0 0)
          → ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
              ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
              ∧ (∀ η χ θ φ, C η χ θ φ = 0)
              ∧ ∀ η χ θ φ, D η χ θ φ = k)
      ∧ (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ, IsGeneralConformalKilling4 A B C D
          → (∀ η χ θ φ, deriv (fun t => A η χ t φ) θ = 0)
          → (∀ η χ θ φ, deriv (fun t => A η χ θ t) φ = 0)
          → (∀ η χ θ φ, deriv (fun t => B η χ t φ) θ = 0)
          → (∀ η χ θ φ, deriv (fun t => B η χ θ t) φ = 0)
          → ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
              ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
              ∧ (∀ η χ θ φ, C η χ θ φ = 0)
              ∧ ∀ η χ θ φ, D η χ θ φ = k) :=
  ⟨exists_second_angular_component_not_excluded,
    fun _ _ _ _ h hA hB => exists_ck_and_const_D_of_theta_phi_indep h hA hB,
    fun _ _ _ _ h hAθ hAφ hBθ hBφ =>
      exists_ck_and_const_D_of_deriv_eq_zero h hAθ hAφ hBθ hBφ⟩

end CFT.ConformalKilling
