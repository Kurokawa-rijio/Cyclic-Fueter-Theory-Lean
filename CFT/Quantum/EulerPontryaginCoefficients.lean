/-
  重力の位相項（Euler 項・Pontryagin 項）の係数の地位についての
  代数核。Euclid 的な四次元では Hodge 星作用素は 2 形式上で
  二乗すると恒等作用素になり、2 形式の空間は自己双対部分と
  反自己双対部分に分かれる。曲率型の量について

    a = ‖F⁺‖²（自己双対部分の二乗ノルム）、
    b = ‖F⁻‖²（反自己双対部分の二乗ノルム）

  と置くと、偶の密度（Euler 型）と奇の密度（Pontryagin 型）は
  共通の規格化を除いて q = a + b、p = a − b の形をもつ。本ファイル
  ではこの形を入力として、係数 α_E（偶の密度の係数）と
  Θ_grav（奇の密度の係数）について次を証明する。θ = arg c および
  θ_YM とは別物である。

  * 密度 α_E·q + Θ_grav·p は部門係数 (α_E + Θ_grav, α_E − Θ_grav)
    を用いて (α_E + Θ_grav)·a + (α_E − Θ_grav)·b と書ける。
    係数の組と部門係数の組の対応は全単射であり（行列式 −2）、
    二つの実係数は二つの部門係数とちょうど同じ自由度をもつ。
  * 自己双対部門だけ（b = 0）では和 α_E + Θ_grav しか見えず、
    (α_E, Θ_grav) と (α_E + t, Θ_grav − t) は区別できない。
    反自己双対部門だけでは差 α_E − Θ_grav しか見えない。
    両部門がそろって初めて係数の組が決まる。すなわち自己双対
    射影は二係数を一つの組合せに束ねるが、それは情報の損失で
    あって、二係数がもともと一つであることではない。
  * 一つの複素係数 ζ による表示 Re(ζ·(q + i·p)) は
    α_E = Re ζ、Θ_grav = −Im ζ と置くことと等しく、二つの実
    自由度の詰め替えにすぎない。
  * パリティ（a と b の交換）は p の符号を変える。密度のレベルで
    パリティ不変であるのは Θ_grav = 0 の場合に限る。一方、整数の
    位相不変量 (χ, τ) に対する量子論的な重み
    exp(i(α_E·χ + Θ_grav·τ)) のレベルでは、パリティ不変性は
    Θ_grav ∈ πℤ と同値であり、Θ_grav = π の符号 (−1)^τ が
    残りうる。密度の条件と重みの条件は異なる。
  * 重みは α_E、Θ_grav のそれぞれについて 2π 周期をもつ。
    τ = 0 の配位の重みは Θ_grav に依らず、χ = 0 の配位の重みは
    α_E に依らない。

  留保：q = a + b、p = a − b という形（共通の規格化を除く）と
  整数の位相不変量 (χ, τ) の存在は入力であり、ここでは導出しない。
  自己双対作用が暗に含む係数の読み取り（規格化と境界項を含む）、
  実条件・τ 構造による固定の判定、正準構造への反映、鞍点の
  相対重みとエントロピーの定数ずれは残る。係数の値は固定しない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Complex

namespace CFT.QG23EulerPontryagin

/-- 偶の密度（Euler 型）。a、b は自己双対・反自己双対部分の
    二乗ノルム。 -/
def evenDensity (a b : ℝ) : ℝ := a + b

/-- 奇の密度（Pontryagin 型）。 -/
def oddDensity (a b : ℝ) : ℝ := a - b

/-- 位相密度 α_E·q + Θ_grav·p。 -/
def topoDensity (α Θ a b : ℝ) : ℝ :=
  α * evenDensity a b + Θ * oddDensity a b

/-- 整数の位相不変量 (χ, τ) に対する重み exp(i(α_E·χ + Θ_grav·τ))。 -/
noncomputable def topoWeight (α Θ : ℝ) (χ τ : ℤ) : ℂ :=
  Complex.exp ((α * χ + Θ * τ) * Complex.I)

theorem topoDensity_sector (α Θ a b : ℝ) :
    topoDensity α Θ a b = (α + Θ) * a + (α - Θ) * b := by
  simp [topoDensity, evenDensity, oddDensity]; ring

theorem ab_of_qp (a b : ℝ) :
    (evenDensity a b + oddDensity a b) / 2 = a ∧
    (evenDensity a b - oddDensity a b) / 2 = b := by
  constructor <;> simp only [evenDensity, oddDensity] <;> ring

theorem qp_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |oddDensity a b| ≤ evenDensity a b ∧ 0 ≤ evenDensity a b := by
  constructor
  · simp [evenDensity, oddDensity, abs_le]
    constructor <;> linarith
  · simp [evenDensity]; linarith

theorem odd_eq_even_iff (a b : ℝ) :
    oddDensity a b = evenDensity a b ↔ b = 0 := by
  simp [evenDensity, oddDensity]
  constructor <;> intro h <;> linarith

theorem odd_eq_neg_even_iff (a b : ℝ) :
    oddDensity a b = -evenDensity a b ↔ a = 0 := by
  simp [evenDensity, oddDensity]
  constructor <;> intro h <;> linarith

/-- 係数の組から部門係数の組への対応は単射である。 -/
theorem coeff_map_injective {α Θ α' Θ' : ℝ}
    (h₁ : α + Θ = α' + Θ') (h₂ : α - Θ = α' - Θ') :
    α = α' ∧ Θ = Θ' := by
  constructor <;> linarith

/-- 部門係数の組は任意に実現できる。 -/
theorem coeff_map_surjective (u v : ℝ) :
    ∃ α Θ : ℝ, α + Θ = u ∧ α - Θ = v :=
  ⟨(u + v) / 2, (u - v) / 2, by ring, by ring⟩

theorem coeff_recover (α Θ : ℝ) :
    ((α + Θ) + (α - Θ)) / 2 = α ∧ ((α + Θ) - (α - Θ)) / 2 = Θ := by
  constructor <;> ring

/-- 自己双対部門だけでは和 α_E + Θ_grav しか見えない。 -/
theorem sd_only_sum (α Θ a : ℝ) :
    topoDensity α Θ a 0 = (α + Θ) * a := by
  rw [topoDensity_sector]; ring

theorem sd_indistinguishable (α Θ t a : ℝ) :
    topoDensity α Θ a 0 = topoDensity (α + t) (Θ - t) a 0 := by
  rw [sd_only_sum, sd_only_sum]; ring_nf

theorem sd_determines_sum {α Θ α' Θ' a : ℝ} (ha : a ≠ 0)
    (h : topoDensity α Θ a 0 = topoDensity α' Θ' a 0) :
    α + Θ = α' + Θ' := by
  rw [sd_only_sum, sd_only_sum] at h
  exact mul_right_cancel₀ ha h

/-- 自己双対部門だけでは係数の組は決まらない。 -/
theorem sd_not_determine_pair :
    ∃ α Θ α' Θ' : ℝ, (α, Θ) ≠ (α', Θ') ∧
      ∀ a : ℝ, topoDensity α Θ a 0 = topoDensity α' Θ' a 0 :=
  ⟨0, 0, 1, -1, by intro h; exact one_ne_zero (congrArg Prod.fst h).symm,
   fun a => by simpa using sd_indistinguishable 0 0 1 a⟩

/-- 反自己双対部門だけでは差 α_E − Θ_grav しか見えない。 -/
theorem asd_only_diff (α Θ b : ℝ) :
    topoDensity α Θ 0 b = (α - Θ) * b := by
  rw [topoDensity_sector]; ring

theorem asd_indistinguishable (α Θ t b : ℝ) :
    topoDensity α Θ 0 b = topoDensity (α + t) (Θ + t) 0 b := by
  rw [asd_only_diff, asd_only_diff]; ring_nf

theorem asd_determines_diff {α Θ α' Θ' b : ℝ} (hb : b ≠ 0)
    (h : topoDensity α Θ 0 b = topoDensity α' Θ' 0 b) :
    α - Θ = α' - Θ' := by
  rw [asd_only_diff, asd_only_diff] at h
  exact mul_right_cancel₀ hb h

/-- 両部門がそろえば係数の組が決まる。 -/
theorem both_sectors_determine {α Θ α' Θ' : ℝ}
    (h₁ : topoDensity α Θ 1 0 = topoDensity α' Θ' 1 0)
    (h₂ : topoDensity α Θ 0 1 = topoDensity α' Θ' 0 1) :
    α = α' ∧ Θ = Θ' :=
  coeff_map_injective
    (sd_determines_sum one_ne_zero h₁)
    (asd_determines_diff one_ne_zero h₂)

/-- パリティは奇の密度の符号を変える。 -/
theorem parity_density (α Θ a b : ℝ) :
    topoDensity α Θ b a = topoDensity α (-Θ) a b := by
  simp [topoDensity, evenDensity, oddDensity]; ring

/-- 密度のレベルでパリティ不変であるのは Θ_grav = 0 の場合に限る。 -/
theorem parity_invariant_iff (α Θ : ℝ) :
    (∀ a b : ℝ, topoDensity α Θ b a = topoDensity α Θ a b) ↔ Θ = 0 := by
  constructor
  · intro h
    have h₁ := h 1 0
    rw [parity_density] at h₁
    simp [topoDensity, evenDensity, oddDensity] at h₁
    linarith
  · intro h a b
    rw [parity_density, h]; simp

/-- 一つの複素係数による表示は二つの実自由度の詰め替えである。 -/
theorem complex_bundling (ζ : ℂ) (a b : ℝ) :
    (ζ * ((evenDensity a b : ℂ) + (oddDensity a b : ℂ) * Complex.I)).re
      = ζ.re * evenDensity a b - ζ.im * oddDensity a b := by
  simp [Complex.mul_re, Complex.mul_im]

theorem complex_bundling_surjective (α Θ : ℝ) :
    ∃ ζ : ℂ, ζ.re = α ∧ ζ.im = -Θ :=
  ⟨⟨α, -Θ⟩, rfl, rfl⟩

theorem topoWeight_periodic_alpha (α Θ : ℝ) (χ τ : ℤ) :
    topoWeight (α + 2 * Real.pi) Θ χ τ = topoWeight α Θ χ τ := by
  simp only [topoWeight]
  rw [show (((α + 2 * Real.pi : ℝ) : ℂ) * χ + Θ * τ) * Complex.I
        = (α * χ + Θ * τ) * Complex.I + χ * (2 * Real.pi * Complex.I) by
      push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem topoWeight_periodic_theta (α Θ : ℝ) (χ τ : ℤ) :
    topoWeight α (Θ + 2 * Real.pi) χ τ = topoWeight α Θ χ τ := by
  simp only [topoWeight]
  rw [show (α * χ + ((Θ + 2 * Real.pi : ℝ) : ℂ) * τ) * Complex.I
        = (α * χ + Θ * τ) * Complex.I + τ * (2 * Real.pi * Complex.I) by
      push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem topoWeight_tau_zero (α Θ Θ' : ℝ) (χ : ℤ) :
    topoWeight α Θ χ 0 = topoWeight α Θ' χ 0 := by
  simp [topoWeight]

theorem topoWeight_chi_zero (α α' Θ : ℝ) (τ : ℤ) :
    topoWeight α Θ 0 τ = topoWeight α' Θ 0 τ := by
  simp [topoWeight]

/-- Θ_grav = kπ のとき重みは符号 (−1)^(kτ) である。 -/
theorem topoWeight_pi_mul (α : ℝ) (k τ : ℤ) :
    topoWeight α (k * Real.pi) 0 τ = (-1 : ℂ) ^ (k * τ) := by
  simp only [topoWeight]
  rw [show (α * (0 : ℤ) + ((k * Real.pi : ℝ) : ℂ) * τ) * Complex.I
        = (k * τ) * (Real.pi * Complex.I) by push_cast; ring]
  rw [show (k : ℂ) * τ * (Real.pi * Complex.I)
        = ((k * τ : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- 重みのレベルでのパリティ不変性は Θ_grav ∈ πℤ と同値である。
    密度のレベルの条件 Θ_grav = 0 より弱い。 -/
theorem weight_parity_iff (α Θ : ℝ) :
    (∀ τ : ℤ, topoWeight α Θ 0 τ = topoWeight α Θ 0 (-τ)) ↔
      ∃ k : ℤ, Θ = k * Real.pi := by
  constructor
  · intro h
    have h₁ := h 1
    simp only [topoWeight] at h₁
    norm_num at h₁
    rw [show (-((Θ : ℂ) * Complex.I)) = ((-Θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I] at h₁
    have him : Real.sin Θ = -Real.sin Θ := by
      have h2 := congrArg Complex.im h₁
      simp [← Complex.ofReal_sin, Real.sin_neg] at h2
      linarith
    have hsin : Real.sin Θ = 0 := by linarith
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩ τ
    rw [topoWeight_pi_mul, topoWeight_pi_mul, mul_neg]
    conv_rhs => rw [zpow_neg, ← inv_zpow]
    norm_num

/-- 組立て：二係数は部門係数と等価であり、自己双対射影はその
    一つの組合せだけを残し、パリティの条件は密度と重みで異なる。 -/
theorem euler_pontryagin_assembly (α Θ : ℝ) :
    (∀ a b : ℝ, topoDensity α Θ a b = (α + Θ) * a + (α - Θ) * b) ∧
    (∀ a : ℝ, topoDensity α Θ a 0 = topoDensity (α + 1) (Θ - 1) a 0) ∧
    ((∀ a b : ℝ, topoDensity α Θ b a = topoDensity α Θ a b) ↔ Θ = 0) ∧
    ((∀ τ : ℤ, topoWeight α Θ 0 τ = topoWeight α Θ 0 (-τ)) ↔
      ∃ k : ℤ, Θ = k * Real.pi) :=
  ⟨fun a b => topoDensity_sector α Θ a b,
   fun a => sd_indistinguishable α Θ 1 a,
   parity_invariant_iff α Θ,
   weight_parity_iff α Θ⟩

end CFT.QG23EulerPontryagin
