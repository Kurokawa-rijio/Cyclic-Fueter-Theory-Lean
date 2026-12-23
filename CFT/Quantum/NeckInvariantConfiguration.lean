/-
  不変な配位の分類：生成子の作用から不変性の式を導く

  球対称な部門の三つの共形 Killing ベクトル場
  `ξ₀ = ∂_η`、`ξ₁ = sin η cos χ ∂_η + cos η sin χ ∂_χ`、
  `ξ₂ = cos η cos χ ∂_η − sin η sin χ ∂_χ` に対して、共形因子は
  それぞれ `0`、`cos η cos χ`、`−sin η cos χ` である。
  倍率 `Ω(η, χ)` への作用は `δΩ = ξ(Ω) + φΩ`、Yang–Mills の
  プロファイル `W(η, χ)` への作用はスカラーとして `δW = ξ(W)` と置く。

  このファイルでは、不変性の点ごとの式
  `sin χ · Ω_χ + cos χ · Ω = 0` を仮定として受けず、
  `ξ₀` と `ξ₁` での不変性 `δΩ = 0` から導く。帰結として、
  一般の `Ω(η, χ)` が不変なら `η` によらず、開区間 `(0, π)` では
  首の形 `Ω = a/sin χ` であり、`ξ₂` での不変性は自動的に従う。
  さらに極 `χ = 0` を含めて正則（`χ` 方向に微分可能）なら
  `Ω` は恒等的に `0` であり、正則な配位は非自明な不変配位に
  なれない。首の形そのものは三つの生成子すべてで不変であり、
  `W = 0` も不変である。

  `W` については、不変性だけでは `W` は定数までしか決まらず、
  `W = 0` は従わない（定数 `W = 1` も不変である）。同様に首の
  定数 `a` の値も不変性では決まらない。`W = 0` と `a = ℓ` の選択は
  場の方程式の側の入力である。帽子 `Ω = ℓ cos η`、`W = cos χ` は
  不変ではなく、`ξ₁` の作用で実際に動くことを示す。

  ここでは、球対称なアンザッツ自体、`δΩ`、`δW` の表示が計量と
  Yang–Mills 場のゲージ作用から出ること、有限の流れによる軌道の
  記述、首の AdS₂ 等長変換との同定は扱わない。それらはこの
  組立ての外にある。
-/
import CFT.Quantum.ClaimAssemblyXV5To9
import CFT.Spherical.SliceIntervalForms
import Mathlib.Tactic

open Real Set

namespace CFT.NeckInvariant

/-- 倍率への作用 `δΩ = A·Ω_η + B·Ω_χ + φ·Ω`。
`A, B` は生成子の `(η, χ)` 成分、`φ` は共形因子、
`Ωe, Ωc, Ωv` は `Ω_η, Ω_χ, Ω` の値 -/
def deltaOmega (A B φ Ωe Ωc Ωv : ℝ) : ℝ :=
  A * Ωe + B * Ωc + φ * Ωv

/-- プロファイルへの作用 `δW = A·W_η + B·W_χ`（スカラーとして）。
`We, Wc` は `W_η, W_χ` の値 -/
def deltaW (A B We Wc : ℝ) : ℝ :=
  A * We + B * Wc

/-- `ξ₀ = ∂_η` の作用は `Ω_η` そのもの -/
theorem deltaOmega_xi0 (Ωe Ωc Ωv : ℝ) :
    deltaOmega 1 0 0 Ωe Ωc Ωv = Ωe := by
  unfold deltaOmega
  ring

/-- `ξ₁` の作用は `sin η cos χ · Ω_η` と
`cos η · (sin χ · Ω_χ + cos χ · Ω)` の和に分かれる -/
theorem deltaOmega_xi1 (η χ Ωe Ωc Ωv : ℝ) :
    deltaOmega (sin η * cos χ) (cos η * sin χ) (cos η * cos χ) Ωe Ωc Ωv
      = sin η * cos χ * Ωe + cos η * (sin χ * Ωc + cos χ * Ωv) := by
  unfold deltaOmega
  ring

/-- `ξ₂` の作用は `cos η cos χ · Ω_η` と
`−sin η · (sin χ · Ω_χ + cos χ · Ω)` の和に分かれる -/
theorem deltaOmega_xi2 (η χ Ωe Ωc Ωv : ℝ) :
    deltaOmega (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ)) Ωe Ωc Ωv
      = cos η * cos χ * Ωe - sin η * (sin χ * Ωc + cos χ * Ωv) := by
  unfold deltaOmega
  ring

/-- 種類：組立て定理（不変な倍率は首の形だけ）。
    強さ：一般の `Ω(η, χ)` に対する主張。不変性の式
    `sin χ · Ω_χ + cos χ · Ω = 0` は仮定せず、`ξ₀` と `ξ₁` での
    不変性から導く。`ξ₂` での不変性は仮定せず結論として従う。
    定数 `a` の値は決まらない。
    仮定：`Ω` の両方向の偏微分可能性と、`ξ₀`、`ξ₁` での
    `δΩ = 0`（すべての `η, χ`）。
    結論：`Ω` は `η` によらず、不変性の式がすべての点で成り立ち、
    開区間 `(0, π)` では定数 `a` により `Ω η χ = a/sin χ` で、
    `ξ₂` でも `δΩ = 0` である。
    注意：微分をすべての実数 χ（χ = 0 を含む）で仮定しているので、実際には a = 0 しか出ない。
    帯 0 < χ < π の上の分類は `CFT.NeckIsometry.invariant_iff`（NeckUniqueOnStrip.lean） -/
theorem invariant_omega_eq_neck {Ω Ωe Ωc : ℝ → ℝ → ℝ}
    (hΩe : ∀ η χ, HasDerivAt (fun t => Ω t χ) (Ωe η χ) η)
    (hΩc : ∀ η χ, HasDerivAt (fun t => Ω η t) (Ωc η χ) χ)
    (hinv0 : ∀ η χ, deltaOmega 1 0 0 (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
    (hinv1 : ∀ η χ, deltaOmega (sin η * cos χ) (cos η * sin χ)
      (cos η * cos χ) (Ωe η χ) (Ωc η χ) (Ω η χ) = 0) :
    (∀ η χ, Ω η χ = Ω 0 χ)
      ∧ (∀ η χ, sin χ * Ωc η χ + cos χ * Ω η χ = 0)
      ∧ (∃ a, ∀ η χ, χ ∈ Ioo 0 π → Ω η χ = a / sin χ)
      ∧ (∀ η χ, deltaOmega (cos η * cos χ) (-(sin η * sin χ))
          (-(sin η * cos χ)) (Ωe η χ) (Ωc η χ) (Ω η χ) = 0) := by
  have hΩe0 : ∀ η χ, Ωe η χ = 0 := by
    intro η χ
    have h := hinv0 η χ
    rwa [deltaOmega_xi0] at h
  have hbracket0 : ∀ χ, sin χ * Ωc 0 χ + cos χ * Ω 0 χ = 0 := by
    intro χ
    have h := hinv1 0 χ
    rw [deltaOmega_xi1] at h
    simpa using h
  have hstatic : ∀ η χ, Ω η χ = Ω 0 χ := by
    intro η χ
    exact is_const_of_deriv_eq_zero
      (fun t => (hΩe t χ).differentiableAt)
      (fun t => by rw [(hΩe t χ).deriv]; exact hΩe0 t χ) η 0
  have hΩc_eq : ∀ η χ, Ωc η χ = Ωc 0 χ := by
    intro η χ
    have h1 := (hΩc η χ).deriv
    have h2 := (hΩc 0 χ).deriv
    have hfun : (fun t => Ω η t) = (fun t => Ω 0 t) :=
      funext fun t => hstatic η t
    rw [hfun] at h1
    rw [← h1]
    exact h2
  have hbracket : ∀ η χ, sin χ * Ωc η χ + cos χ * Ω η χ = 0 := by
    intro η χ
    rw [hΩc_eq η χ, hstatic η χ]
    exact hbracket0 χ
  refine ⟨hstatic, hbracket, ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := CFT.ClaimAssemblyXV.xv7_neck_unique_and_invariant
      (Ω := fun χ => Ω 0 χ) (Ωc := fun χ => Ωc 0 χ)
      (fun χ _ => hΩc 0 χ) (fun χ _ => hbracket0 χ)
    exact ⟨a, fun η χ hχ => by rw [hstatic η χ]; exact ha χ hχ⟩
  · intro η χ
    rw [deltaOmega_xi2, hΩe0 η χ, hbracket η χ]
    ring

/-- 種類：組立て定理（不変で正則な倍率は恒等的に零）。
    強さ：一般の `Ω(η, χ)` に対する主張。極 `χ = 0` を含む
    すべての `χ` で微分可能であることが正則性の入力であり、
    首 `a/sin χ`（`a ≠ 0`）は極で微分可能でないので排除されない。
    仮定：`Ω` の両方向の偏微分可能性（すべての `η, χ`）と、
    `ξ₀`、`ξ₁` での `δΩ = 0`。
    結論：`Ω η χ = 0` がすべての点で成り立つ。面積半径
    `r = Ω sin χ` も恒等的に `0` である -/
theorem invariant_regular_omega_eq_zero {Ω Ωe Ωc : ℝ → ℝ → ℝ}
    (hΩe : ∀ η χ, HasDerivAt (fun t => Ω t χ) (Ωe η χ) η)
    (hΩc : ∀ η χ, HasDerivAt (fun t => Ω η t) (Ωc η χ) χ)
    (hinv0 : ∀ η χ, deltaOmega 1 0 0 (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
    (hinv1 : ∀ η χ, deltaOmega (sin η * cos χ) (cos η * sin χ)
      (cos η * cos χ) (Ωe η χ) (Ωc η χ) (Ω η χ) = 0) :
    ∀ η χ, Ω η χ = 0 := by
  obtain ⟨hstatic, hbracket, -, -⟩ :=
    invariant_omega_eq_neck hΩe hΩc hinv0 hinv1
  have hxv5 := CFT.ClaimAssemblyXV.xv5_invariant_regular_zero
    (Ω := fun χ => Ω 0 χ) (Ωc := fun χ => Ωc 0 χ)
    (fun χ => hΩc 0 χ) (fun χ => hbracket 0 χ)
  intro η χ
  rw [hstatic η χ]
  by_cases hs : sin χ = 0
  · have hb := hbracket 0 χ
    rw [hs] at hb
    simp only [zero_mul, zero_add] at hb
    have hcos : cos χ ≠ 0 := by
      intro hc
      have hsc := sin_sq_add_cos_sq χ
      rw [hs, hc] at hsc
      norm_num at hsc
    exact (mul_eq_zero.mp hb).resolve_left hcos
  · exact (hxv5 χ).2 hs

/-- 種類：組立て定理（首は三つの生成子すべてで不変）。
    強さ：首の形 `Ω = a/sin χ`（`sin χ ≠ 0`）と `W = 0` に対する
    点ごとの主張。偏微分の値が実際の偏微分であることも含む。
    定数 `a` は任意であり、`a = ℓ` の選択は含まない。
    仮定：`sin χ ≠ 0`。
    結論：`Ω` の偏微分は `Ω_η = 0`、`Ω_χ = −a cos χ/sin²χ` で、
    `ξ₀`、`ξ₁`、`ξ₂` のいずれでも `δΩ = 0` であり、
    `W = 0` の偏微分は両方向とも `0` で、任意の生成子成分に
    対して `δW = 0` である -/
theorem neck_invariant_all (a η χ : ℝ) (hs : sin χ ≠ 0) :
    HasDerivAt (fun _ => a / sin χ) 0 η
      ∧ HasDerivAt (fun t => a / sin t) (-(a * cos χ) / sin χ ^ 2) χ
      ∧ deltaOmega 1 0 0 0 (-(a * cos χ) / sin χ ^ 2) (a / sin χ) = 0
      ∧ deltaOmega (sin η * cos χ) (cos η * sin χ) (cos η * cos χ)
          0 (-(a * cos χ) / sin χ ^ 2) (a / sin χ) = 0
      ∧ deltaOmega (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ))
          0 (-(a * cos χ) / sin χ ^ 2) (a / sin χ) = 0
      ∧ (∀ A B : ℝ, deltaW A B 0 0 = 0) := by
  have hderiv : HasDerivAt (fun t => a / sin t)
      (-(a * cos χ) / sin χ ^ 2) χ := by
    have h := (hasDerivAt_const χ a).div (hasDerivAt_sin χ) hs
    convert h using 1
    ring
  have hinv := CFT.OQ.oq_neck_invariant a (cos η) (sin η) (cos χ) (sin χ) hs
  refine ⟨hasDerivAt_const η (a / sin χ), hderiv, ?_, ?_, ?_, ?_⟩
  · rw [deltaOmega_xi0]
  · unfold deltaOmega
    linear_combination hinv.1
  · unfold deltaOmega
    linear_combination hinv.2
  · intro A B
    unfold deltaW
    ring

/-- 種類：組立て定理（不変なプロファイルは定数）。
    強さ：一般の `W(η, χ)` に対する主張。不変性だけでは
    `W = 0` は従わず、定数の値が残る。
    仮定：`W` の両方向の偏微分可能性と、`ξ₀`、`ξ₁` での
    `δW = 0`（すべての `η, χ`）。
    結論：定数 `c` が存在して、開区間 `(0, π)` では
    `W η χ = c` である -/
theorem invariant_w_const {W We Wc : ℝ → ℝ → ℝ}
    (hWe : ∀ η χ, HasDerivAt (fun t => W t χ) (We η χ) η)
    (hWc : ∀ η χ, HasDerivAt (fun t => W η t) (Wc η χ) χ)
    (hinv0 : ∀ η χ, deltaW 1 0 (We η χ) (Wc η χ) = 0)
    (hinv1 : ∀ η χ, deltaW (sin η * cos χ) (cos η * sin χ)
      (We η χ) (Wc η χ) = 0) :
    ∃ c, ∀ η χ, χ ∈ Ioo 0 π → W η χ = c := by
  have hWe0 : ∀ η χ, We η χ = 0 := by
    intro η χ
    have h := hinv0 η χ
    unfold deltaW at h
    simpa using h
  have hstatic : ∀ η χ, W η χ = W 0 χ := by
    intro η χ
    exact is_const_of_deriv_eq_zero
      (fun t => (hWe t χ).differentiableAt)
      (fun t => by rw [(hWe t χ).deriv]; exact hWe0 t χ) η 0
  have hWc0 : ∀ χ ∈ Ioo 0 π, Wc 0 χ = 0 := by
    intro χ hχ
    have h := hinv1 0 χ
    unfold deltaW at h
    simp only [sin_zero, cos_zero, zero_mul, one_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left
      (sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
  refine ⟨W 0 (π / 2), fun η χ hχ => ?_⟩
  rw [hstatic η χ]
  have hmid : π / 2 ∈ Ioo 0 π := ⟨half_pos pi_pos, by linarith [pi_pos]⟩
  exact CFT.SliceInterval.const_on_Ioo 0 π (fun t => W 0 t)
    (fun t ht => by
      have h := hWc 0 t
      rwa [hWc0 t ht] at h) χ hχ (π / 2) hmid

/-- 不変性だけでは `W = 0` は従わない：定数 `W = 1` は
三つの生成子すべてで不変である。`W = 0` の選択は場の方程式の
側の入力である -/
theorem invariant_w_not_forced_zero :
    ∃ W We Wc : ℝ → ℝ → ℝ,
      (∀ η χ, HasDerivAt (fun t => W t χ) (We η χ) η
        ∧ HasDerivAt (fun t => W η t) (Wc η χ) χ)
      ∧ (∀ η χ, deltaW 1 0 (We η χ) (Wc η χ) = 0
          ∧ deltaW (sin η * cos χ) (cos η * sin χ) (We η χ) (Wc η χ) = 0
          ∧ deltaW (cos η * cos χ) (-(sin η * sin χ)) (We η χ) (Wc η χ) = 0)
      ∧ W 0 (π / 2) ≠ 0 :=
  ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => 0,
    fun η χ => ⟨hasDerivAt_const η 1, hasDerivAt_const χ 1⟩,
    fun η χ => ⟨by simp [deltaW], by simp [deltaW], by simp [deltaW]⟩,
    one_ne_zero⟩

/-- 帽子 `Ω = ℓ cos η`、`W = cos χ` の偏微分：
`Ω_η = −ℓ sin η`、`Ω_χ = 0`、`W_η = 0`、`W_χ = −sin χ` -/
theorem cap_partial_derivs (l η χ : ℝ) :
    HasDerivAt (fun t => l * cos t) (-(l * sin η)) η
      ∧ HasDerivAt (fun _ => l * cos η) 0 χ
      ∧ HasDerivAt (fun _ => cos χ) 0 η
      ∧ HasDerivAt (fun t => cos t) (-sin χ) χ := by
  refine ⟨?_, hasDerivAt_const χ (l * cos η),
    hasDerivAt_const η (cos χ), hasDerivAt_cos χ⟩
  convert (hasDerivAt_cos η).const_mul l using 1
  ring

/-- 帽子への `ξ₁` の作用：`δΩ = ℓ cos χ (cos²η − sin²η)` -/
theorem cap_deltaOmega_xi1 (l η χ : ℝ) :
    deltaOmega (sin η * cos χ) (cos η * sin χ) (cos η * cos χ)
        (-(l * sin η)) 0 (l * cos η)
      = l * cos χ * (cos η ^ 2 - sin η ^ 2) := by
  unfold deltaOmega
  ring

/-- 帽子への `ξ₂` の作用：`δΩ = −2ℓ sin η cos η cos χ` -/
theorem cap_deltaOmega_xi2 (l η χ : ℝ) :
    deltaOmega (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ))
        (-(l * sin η)) 0 (l * cos η)
      = -(2 * l * sin η * cos η * cos χ) := by
  unfold deltaOmega
  ring

/-- 帽子のプロファイルへの `ξ₁` の作用：`δW = −cos η sin²χ` -/
theorem cap_deltaW_xi1 (η χ : ℝ) :
    deltaW (sin η * cos χ) (cos η * sin χ) 0 (-sin χ)
      = -(cos η * sin χ ^ 2) := by
  unfold deltaW
  ring

/-- 帽子のプロファイルへの `ξ₂` の作用：`δW = sin η sin²χ` -/
theorem cap_deltaW_xi2 (η χ : ℝ) :
    deltaW (cos η * cos χ) (-(sin η * sin χ)) 0 (-sin χ)
      = sin η * sin χ ^ 2 := by
  unfold deltaW
  ring

/-- 種類：組立て定理（帽子は不変でない）。
    強さ：無限小の作用の主張。有限の流れによる軌道の記述は
    含まない。
    仮定：`ℓ ≠ 0`。
    結論：帽子への `ξ₁` の作用は点 `(η, χ) = (0, 0)` で
    `δΩ = ℓ ≠ 0` であり、プロファイルへの作用は点
    `(0, π/2)` で `δW = −1 ≠ 0` である。帽子は不変配位ではなく、
    対称性の作用で動く -/
theorem cap_not_invariant (l : ℝ) (hl : l ≠ 0) :
    deltaOmega (sin 0 * cos 0) (cos 0 * sin 0) (cos 0 * cos 0)
        (-(l * sin 0)) 0 (l * cos 0) ≠ 0
      ∧ deltaW (sin 0 * cos (π / 2)) (cos 0 * sin (π / 2))
          0 (-sin (π / 2)) ≠ 0 := by
  constructor
  · rw [cap_deltaOmega_xi1]
    simp [hl]
  · rw [cap_deltaW_xi1]
    simp

end CFT.NeckInvariant
