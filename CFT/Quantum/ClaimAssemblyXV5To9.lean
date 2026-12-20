/-
  不変な配位、縮約した作用の密度、重力波のモードの組立て

  静的で `ξ₁` で不変な `Ω` については、点ごとの微分の消滅を区間全体へ
  持上げ、面積半径 `r = Ω sin χ` が定数であること、極まで正則なら
  `r` が恒等的に `0` であること、開区間 `(0, π)` では
  `Ω = a/sin χ`（首の形）であることを示す。首の形そのものは
  二つの生成子 `ξ₁`、`ξ₂` のどちらでも不変である。

  球対称に縮約した作用の密度については、半径の波動方程式の関係を
  代入して仮定を消し、密度が `6r(r_ηη − r_χχ)` に等しいことと、
  密度の消滅が波動方程式 `r_ηη = r_χχ` と同値であることを示す。

  重力波については、点ごとの二階微分の恒等式を関数の主張へ持上げ、
  `μ = a h` が `μ″ = −n²μ` をみたすことと、縮退度 `2(n² − 4)` が
  `n ≥ 3` で最低値 `10` 以上であることを示す。

  ここでは、拘束による局所自由度の排除、状態の一意性、
  Wheeler–DeWitt 方程式の解の形、Fock 空間の構成、テンソル調和関数の
  固有値と表現の分解は扱わない。それらは仮定として残るか、
  この組立ての外にある。
-/
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.OmegaLastItems
import CFT.Spherical.OpenItemsSplit
import CFT.Spherical.SliceIntervalForms
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open Real Set

namespace CFT.ClaimAssemblyXV

/-- 種類：組立て定理（不変で正則な配位は自明）。
    強さ：`Ω` が実数全体で微分可能で、不変性の式
    `sin χ · Ω_χ + cos χ · Ω = 0` がすべての `χ` で成り立つ場合の主張。
    極で特異な首 `Ω = ℓ/sin χ` はこの仮定をみたさないので排除されない。
    三つの生成子すべての不変性ではなく、`ξ₁` の式だけを使う。
    仮定：すべての `χ` で `HasDerivAt Ω (Ωc χ) χ` と不変性の式。
    結論：面積半径 `Ω χ · sin χ` は恒等的に `0` で、`sin χ ≠ 0` の
    ところでは `Ω χ = 0`。正則な配位は非自明な不変配位になれない -/
theorem xv5_invariant_regular_zero {Ω Ωc : ℝ → ℝ}
    (hΩ : ∀ χ, HasDerivAt Ω (Ωc χ) χ)
    (hinv : ∀ χ, sin χ * Ωc χ + cos χ * Ω χ = 0) :
    ∀ χ, Ω χ * sin χ = 0 ∧ (sin χ ≠ 0 → Ω χ = 0) := by
  have hr : ∀ t, HasDerivAt (fun t => Ω t * sin t) 0 t :=
    fun t => CFT.OQ.oq_neck_unique t (hΩ t) (hinv t)
  have hconst : ∀ t, Ω t * sin t = Ω 0 * sin 0 :=
    fun t => is_const_of_deriv_eq_zero
      (fun t => (hr t).differentiableAt) (fun t => (hr t).deriv) t 0
  have hzero := CFT.OC.oc_invariant_not_regular
    (fun t => Ω t * sin t) (Ω 0 * sin 0) hconst (by simp)
  intro χ
  exact ⟨hzero χ, fun hs => (mul_eq_zero.mp (hzero χ)).resolve_right hs⟩

/-- 種類：組立て定理（首は不変なただ一つの形）。
    強さ：静的な `Ω` に対する `ξ₁` 不変性の帰結として、開区間
    `(0, π)` の上で `Ω = a/sin χ` であることまで。`W = 0` の不変性、
    首の AdS₂ 等長変換との同定、帽子が軌道を動くことは含まない。
    不変性の確認は、微分の値 `−a cos χ/sin²χ` を入れた
    `δΩ = ξ(Ω) + ψΩ` の式が二つの生成子で消えることまで。
    仮定：区間 `(0, π)` の各点で `HasDerivAt Ω (Ωc χ) χ` と
    不変性の式 `sin χ · Ω_χ + cos χ · Ω = 0`。
    結論：定数 `a` が存在して区間上で `Ω χ = a/sin χ` であり、
    その形の微分は `−a cos χ/sin²χ`、`ξ₁` と `ξ₂` のどちらの
    `δΩ` の式も `sin χ ≠ 0` で `0` になる -/
theorem xv7_neck_unique_and_invariant {Ω Ωc : ℝ → ℝ}
    (hΩ : ∀ χ ∈ Ioo 0 π, HasDerivAt Ω (Ωc χ) χ)
    (hinv : ∀ χ ∈ Ioo 0 π, sin χ * Ωc χ + cos χ * Ω χ = 0) :
    ∃ a, (∀ χ ∈ Ioo 0 π, Ω χ = a / sin χ)
      ∧ ∀ η χ, sin χ ≠ 0 →
          HasDerivAt (fun t => a / sin t) (-(a * cos χ) / sin χ ^ 2) χ
            ∧ (cos η * sin χ) * (-(a * cos χ / sin χ ^ 2))
                + (cos η * cos χ) * (a / sin χ) = 0
            ∧ (-(sin η * sin χ)) * (-(a * cos χ / sin χ ^ 2))
                + (-(sin η * cos χ)) * (a / sin χ) = 0 := by
  have hr : ∀ χ ∈ Ioo 0 π, HasDerivAt (fun t => Ω t * sin t) 0 χ :=
    fun χ hχ => CFT.OQ.oq_neck_unique χ (hΩ χ hχ) (hinv χ hχ)
  refine ⟨Ω (π / 2) * sin (π / 2), ?_, ?_⟩
  · intro χ hχ
    have hsin : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
    have hmid : π / 2 ∈ Ioo 0 π := ⟨half_pos pi_pos, by linarith [pi_pos]⟩
    have hEq := CFT.SliceInterval.const_on_Ioo 0 π
      (fun t => Ω t * sin t) hr χ hχ (π / 2) hmid
    rw [eq_div_iff hsin]
    exact hEq
  · intro η χ hs
    have hderiv : HasDerivAt
        (fun t => Ω (π / 2) * sin (π / 2) / sin t)
        (-(Ω (π / 2) * sin (π / 2) * cos χ) / sin χ ^ 2) χ := by
      have h := (hasDerivAt_const χ (Ω (π / 2) * sin (π / 2))).div
        (hasDerivAt_sin χ) hs
      convert h using 1
      field_simp
    have hinv' := CFT.OQ.oq_neck_invariant
      (Ω (π / 2) * sin (π / 2)) (cos η) (sin η) (cos χ) (sin χ) hs
    exact ⟨hderiv, hinv'.1, hinv'.2⟩

/-- 種類：組立て定理（縮約した作用の密度は半径の波動の形）。
    強さ：点ごとの代数的な恒等式。`□̂Ω` の値は
    `−Ω_ηη + Ω_χχ + 2(cos χ/sin χ)Ω_χ` と置き、半径の二階微分は
    `r_ηη = Ω_ηη sin χ`、`r_χχ = Ω_χχ sin χ + 2Ω_χ cos χ − Ω sin χ`
    と置く。作用の積分表示や拘束による自由度の排除は含まない。
    仮定：`S = sin χ ≠ 0`。
    結論：密度 `sin²χ(6Ω² − 6Ω□̂Ω)` は `6r(r_ηη − r_χχ)` に等しい。
    途中の関係 `r_ηη − r_χχ = −sin χ(□̂Ω − Ω)` は仮定ではなく
    半径の微分の式から代入される -/
theorem xv8_reduced_density_eq_wave (S C Ω0 Ωc Ωcc Ωee : ℝ) (hS : S ≠ 0) :
    S ^ 2 * (6 * Ω0 ^ 2 - 6 * Ω0 * (-Ωee + Ωcc + 2 * (C / S) * Ωc))
      = 6 * (Ω0 * S) * ((Ωee * S) - (Ωcc * S + 2 * Ωc * C - Ω0 * S)) :=
  CFT.OL.ol_reduced_action S Ω0 (-Ωee + Ωcc + 2 * (C / S) * Ωc)
    (Ωee * S) (Ωcc * S + 2 * Ωc * C - Ω0 * S)
    (CFT.OQ.oq_radius_wave S C Ω0 Ωc Ωcc Ωee hS)

/-- 種類：組立て定理（密度の消滅と波動方程式の同値）。
    強さ：前定理の密度の表示のもとでの点ごとの同値。
    量子論の剛性、状態の一意性、結合定数の量子化の有無は含まない。
    仮定：`S = sin χ ≠ 0`、`Ω ≠ 0`。
    結論：縮約した作用の密度が `0` であることと、半径が平らな
    2 次元の波動方程式 `r_ηη − r_χχ = 0` をみたすことは同値 -/
theorem xv8_reduced_density_zero_iff (S C Ω0 Ωc Ωcc Ωee : ℝ)
    (hS : S ≠ 0) (hΩ0 : Ω0 ≠ 0) :
    S ^ 2 * (6 * Ω0 ^ 2 - 6 * Ω0 * (-Ωee + Ωcc + 2 * (C / S) * Ωc)) = 0
      ↔ (Ωee * S) - (Ωcc * S + 2 * Ωc * C - Ω0 * S) = 0 := by
  rw [xv8_reduced_density_eq_wave S C Ω0 Ωc Ωcc Ωee hS]
  have hcoeff : 6 * (Ω0 * S) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero hΩ0 hS)
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hcoeff
  · intro h
    rw [h, mul_zero]

/-- 種類：組立て定理（重力波のモードは整数振動数の振動子）。
    強さ：関数の主張への持上げ。テンソル摂動の方程式
    `h″ = −2(a′/a)h′ − (n² − 1)h` 自体（固有値 `n² − 1` と
    非等方な応力の摂動がないこと）は仮定として受ける。
    `a ≠ 0` をすべての点で仮定するので、`a` の零点を越えた延長と
    Fock 空間による量子化は含まない。
    仮定：`n ≥ 3`、`a` と `h` の一階・二階の微分可能性、
    `a″ = −a`、各点で `a ≠ 0` とテンソル摂動の方程式。
    結論：`μ = a h` の一階微分 `a′h + a h′` の微分は
    `−n²(a h)` であり、縮退度 `2(n² − 4)` は最低の `n = 3` の値
    `10` 以上である -/
theorem xv9_graviton_mode {a a1 a2 h h1 h2 : ℝ → ℝ} {n : ℕ} (hn : 3 ≤ n)
    (ha : ∀ η, HasDerivAt a (a1 η) η)
    (ha1 : ∀ η, HasDerivAt a1 (a2 η) η)
    (hh : ∀ η, HasDerivAt h (h1 η) η)
    (hh1 : ∀ η, HasDerivAt h1 (h2 η) η)
    (hcap : ∀ η, a2 η = -a η)
    (hmode : ∀ η, a η ≠ 0
      ∧ h2 η = -(2 * (a1 η / a η) * h1 η) - ((n : ℝ) ^ 2 - 1) * h η) :
    (∀ η, HasDerivAt (fun e => a1 e * h e + a e * h1 e)
        (-(n : ℝ) ^ 2 * (a η * h η)) η)
      ∧ 10 ≤ 2 * (n ^ 2 - 4) := by
  constructor
  · intro η
    have hderiv := ((ha1 η).mul (hh η)).add ((ha η).mul (hh1 η))
    have key := CFT.OS.os_graviton (a η) (a1 η) (a2 η) (h η) (h1 η) (h2 η)
      (n : ℝ) (hmode η).1 (hcap η) (hmode η).2
    convert hderiv using 1
    linear_combination -key
  · have h9 : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    have hcount := CFT.OS.os_graviton_count
    omega

end CFT.ClaimAssemblyXV
