/-
  重力の位相項の係数の読み取りについての代数核。四次元では曲率の
  二次密度は、自己双対・反自己双対 Weyl 部分の二乗ノルム
  x = ‖W⁺‖²、y = ‖W⁻‖²、トレースなし Ricci 部分の二乗ノルム
  z = ‖Ric₀‖²、スカラー曲率の二乗 s = R² の一次結合で書ける。
  本ファイルでは次の形を入力とする（共通の規格化を除く）。

    Euler 型密度（Gauss–Bonnet 型）: E = x + y − 2z + s/6
    Pontryagin 型密度:               P = x − y

  一般の二次密度 D = p·x + q·y + r·z + t·s について、係数の
  読み取り α_E = (p+q)/2、Θ_grav = (p−q)/2（Weyl 部門の係数
  から決まる）と、その剰余

    D − α_E·E − Θ_grav·P = (r + p + q)·z + (t − (p+q)/12)·s

  を証明する。帰結として、読み取りが剰余なしに成り立つのは
  r = −(p+q) かつ t = (p+q)/12 の場合に限る。一般の二次作用は
  Euler 項と Pontryagin 項の結合だけでは表せず、Ricci 部門の
  剰余が残る。剰余は z = 0 かつ s = 0（Ricci 平坦）の場合に
  消える。すなわち係数の読み取りは、運動方程式の上では剰余
  なしに成り立つが、配位一般では剰余を伴う。自己双対 Weyl
  部門のみの項 p·x は α_E = Θ_grav = p/2 と読めるが、剰余
  p·z − (p/12)·s を伴う。

  留保：E、P の形と既約分解そのものは入力であり、ここでは
  導出しない。実際の作用の二次項がどの係数 (p, q, r, t) を
  もつかの同定、境界項の寄与、規格化の確定は残る。係数の
  値は固定しない。
-/

import Mathlib.Tactic

namespace CFT.QG23Reading

/-- Euler 型密度（Gauss–Bonnet 型）。x、y は自己双対・反自己双対
    Weyl 部分、z はトレースなし Ricci 部分の二乗ノルム、
    s はスカラー曲率の二乗。 -/
noncomputable def eulerDensity (x y z s : ℝ) : ℝ := x + y - 2 * z + s / 6

/-- Pontryagin 型密度。Weyl 部門のみに依存する。 -/
def pontryaginDensity (x y : ℝ) : ℝ := x - y

/-- 一般の二次密度 D = p·x + q·y + r·z + t·s。 -/
def quadDensity (p q r t x y z s : ℝ) : ℝ :=
  p * x + q * y + r * z + t * s

/-- Weyl 部門の係数からの読み取り α_E = (p+q)/2。 -/
noncomputable def readAlpha (p q : ℝ) : ℝ := (p + q) / 2

/-- Weyl 部門の係数からの読み取り Θ_grav = (p−q)/2。 -/
noncomputable def readTheta (p q : ℝ) : ℝ := (p - q) / 2

/-- 読み取りの剰余。Ricci 部門のみに依存する。 -/
noncomputable def remainder (p q r t z s : ℝ) : ℝ :=
  (r + p + q) * z + (t - (p + q) / 12) * s

theorem decomposition (p q r t x y z s : ℝ) :
    quadDensity p q r t x y z s =
      readAlpha p q * eulerDensity x y z s +
        readTheta p q * pontryaginDensity x y +
        remainder p q r t z s := by
  simp only [quadDensity, readAlpha, readTheta, eulerDensity,
    pontryaginDensity, remainder]; ring

theorem readAlpha_add_readTheta (p q : ℝ) :
    readAlpha p q + readTheta p q = p := by
  simp only [readAlpha, readTheta]; ring

theorem readAlpha_sub_readTheta (p q : ℝ) :
    readAlpha p q - readTheta p q = q := by
  simp only [readAlpha, readTheta]; ring

/-- 読み取りは Weyl 部門の係数で一意に決まる：x、y の係数が
    α + Θ、α − Θ である表示は α = (p+q)/2、Θ = (p−q)/2 に限る。 -/
theorem reading_unique {p q α Θ : ℝ}
    (h₁ : α + Θ = p) (h₂ : α - Θ = q) :
    α = readAlpha p q ∧ Θ = readTheta p q := by
  constructor <;> simp only [readAlpha, readTheta] <;> linarith

/-- 剰余がすべての Ricci 部門の値で消えるのは、係数条件
    r = −(p+q) かつ t = (p+q)/12 の場合に限る。 -/
theorem remainder_zero_iff {p q r t : ℝ} :
    (∀ z s : ℝ, remainder p q r t z s = 0) ↔
      r = -(p + q) ∧ t = (p + q) / 12 := by
  constructor
  · intro h
    have h₁ := h 1 0
    have h₂ := h 0 1
    simp only [remainder] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hr, ht⟩ z s
    simp only [remainder, hr, ht]; ring

/-- Ricci 平坦（z = 0 かつ s = 0）では剰余は消え、読み取りは
    剰余なしに成り立つ。 -/
theorem on_shell_exact (p q r t x y : ℝ) :
    quadDensity p q r t x y 0 0 =
      readAlpha p q * eulerDensity x y 0 0 +
        readTheta p q * pontryaginDensity x y := by
  have h := decomposition p q r t x y 0 0
  simp only [remainder] at h
  linarith [h]

/-- z = 0 だけでは剰余は消えない：s の係数が残る。 -/
theorem remainder_z_zero (p q r t s : ℝ) :
    remainder p q r t 0 s = (t - (p + q) / 12) * s := by
  simp only [remainder]; ring

/-- s = 0 だけでは剰余は消えない：z の係数が残る。 -/
theorem remainder_s_zero (p q r t z : ℝ) :
    remainder p q r t z 0 = (r + p + q) * z := by
  simp only [remainder]; ring

/-- 自己双対 Weyl 部門のみの項 p·x は α_E = Θ_grav = p/2 と
    読める。 -/
theorem sd_weyl_reading (p : ℝ) :
    readAlpha p 0 = p / 2 ∧ readTheta p 0 = p / 2 := by
  constructor <;> simp only [readAlpha, readTheta] <;> ring

/-- 自己双対 Weyl 部門のみの項の剰余は p·z − (p/12)·s であり、
    p ≠ 0 では配位一般に消えない。 -/
theorem sd_weyl_remainder (p z s : ℝ) :
    remainder p 0 0 0 z s = p * z - p / 12 * s := by
  simp only [remainder]; ring

theorem sd_weyl_remainder_ne {p : ℝ} (hp : p ≠ 0) :
    remainder p 0 0 0 1 0 ≠ 0 := by
  rw [sd_weyl_remainder]; simp [hp]

/-- 反自己双対 Weyl 部門のみの項 q·y は α_E = q/2、
    Θ_grav = −q/2 と読める。 -/
theorem asd_weyl_reading (q : ℝ) :
    readAlpha 0 q = q / 2 ∧ readTheta 0 q = -q / 2 := by
  constructor <;> simp only [readAlpha, readTheta] <;> ring

/-- 両部門が等しい係数 p = q では Θ_grav = 0 と読めるが、
    剰余は一般に残る。 -/
theorem equal_sectors_theta_zero (p : ℝ) :
    readTheta p p = 0 ∧ readAlpha p p = p := by
  constructor <;> simp only [readAlpha, readTheta] <;> ring

/-- Euler 密度そのものは α_E = 1、Θ_grav = 0、剰余なしと
    読める。 -/
theorem euler_reading :
    readAlpha 1 1 = 1 ∧ readTheta 1 1 = 0 ∧
      ∀ z s : ℝ, remainder 1 1 (-2) (1 / 6) z s = 0 := by
  refine ⟨by simp [readAlpha], by simp [readTheta], ?_⟩
  rw [remainder_zero_iff]; constructor <;> norm_num

/-- Pontryagin 密度そのものは α_E = 0、Θ_grav = 1、剰余なしと
    読める。 -/
theorem pontryagin_reading :
    readAlpha 1 (-1) = 0 ∧ readTheta 1 (-1) = 1 ∧
      ∀ z s : ℝ, remainder 1 (-1) 0 0 z s = 0 := by
  refine ⟨by simp [readAlpha], by simp [readTheta], ?_⟩
  rw [remainder_zero_iff]; constructor <;> norm_num

/-- トレースなし Ricci 部門のみの項 z は、Euler 項と
    Pontryagin 項の結合では表せない。 -/
theorem ricci_only_not_representable :
    ¬ ∃ α Θ : ℝ, ∀ x y z s : ℝ,
      z = α * eulerDensity x y z s + Θ * pontryaginDensity x y := by
  rintro ⟨α, Θ, h⟩
  have h₁ := h 1 0 0 0
  have h₂ := h 0 1 0 0
  have h₃ := h 0 0 1 0
  simp only [eulerDensity, pontryaginDensity] at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  linarith

/-- スカラー部門のみの項 s も同様に表せない。 -/
theorem scalar_only_not_representable :
    ¬ ∃ α Θ : ℝ, ∀ x y z s : ℝ,
      s = α * eulerDensity x y z s + Θ * pontryaginDensity x y := by
  rintro ⟨α, Θ, h⟩
  have h₁ := h 1 0 0 0
  have h₂ := h 0 1 0 0
  have h₃ := h 0 0 0 6
  simp only [eulerDensity, pontryaginDensity] at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  linarith

/-- Euler 項の追加は α_E のみをずらし、Pontryagin 項の追加は
    Θ_grav のみをずらし、どちらも剰余を変えない。 -/
theorem adding_euler_shifts_alpha (p q r t c z s : ℝ) :
    readAlpha (p + c) (q + c) = readAlpha p q + c ∧
    readTheta (p + c) (q + c) = readTheta p q ∧
    remainder (p + c) (q + c) (r - 2 * c) (t + c / 6) z s =
      remainder p q r t z s := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [readAlpha, readTheta, remainder] <;> ring

theorem adding_pontryagin_shifts_theta (p q r t c z s : ℝ) :
    readAlpha (p + c) (q - c) = readAlpha p q ∧
    readTheta (p + c) (q - c) = readTheta p q + c ∧
    remainder (p + c) (q - c) r t z s = remainder p q r t z s := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [readAlpha, readTheta, remainder] <;> ring

/-- Ricci 部門の係数 r、t の変更は読み取り α_E、Θ_grav を
    変えず、剰余だけを変える。読み取りだけでは作用の二次項は
    決まらない。 -/
theorem ricci_coeffs_invisible_to_reading (p q r t r' t' z s : ℝ) :
    remainder p q r' t' z s - remainder p q r t z s =
      (r' - r) * z + (t' - t) * s := by
  simp only [remainder]; ring

/-- 全体の規格化の変更は読み取りと剰余を同じ倍率で変える。
    規格化を固定しない限り係数の絶対値は読めない。 -/
theorem scaling (p q r t c z s : ℝ) :
    readAlpha (c * p) (c * q) = c * readAlpha p q ∧
    readTheta (c * p) (c * q) = c * readTheta p q ∧
    remainder (c * p) (c * q) (c * r) (c * t) z s =
      c * remainder p q r t z s := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [readAlpha, readTheta, remainder] <;> ring

/-- 向きの反転（x と y の交換）は α_E を変えず Θ_grav の符号を
    変える。 -/
theorem orientation_reversal (p q : ℝ) :
    readAlpha q p = readAlpha p q ∧
    readTheta q p = -readTheta p q := by
  constructor <;> simp only [readAlpha, readTheta] <;> ring

theorem reading_assembly (p q r t x y z s : ℝ) :
    quadDensity p q r t x y z s =
        readAlpha p q * eulerDensity x y z s +
          readTheta p q * pontryaginDensity x y +
          remainder p q r t z s ∧
      readAlpha p q + readTheta p q = p ∧
      readAlpha p q - readTheta p q = q := by
  exact ⟨decomposition p q r t x y z s,
    readAlpha_add_readTheta p q, readAlpha_sub_readTheta p q⟩

end CFT.QG23Reading
