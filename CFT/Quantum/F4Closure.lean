/-
  F4 の閉じ（2026-11-25）：S³ の真空エネルギーとトレースアノマリーの照合の結論

  F4CasimirAnomalyMatch で残っていた三点を閉じる。

  (1) 「E は (a, c) の普遍な線形関数ではない」を、数値の切り分けではなく
      存在の否定として示す（`f4_no_universal_linear`）。
      スカラー・Weyl・ベクトルの三本の式 E = α·a + β·c を同時にみたす
      有理数 (α, β) は存在しない。

  (2) 方式依存の正体。有限の局所対抗項 λ∫√g R² を作用に足すと、
      応力に ⁽¹⁾H_μν = 2R R_μν − ½ g_μν R² + （R の微分の項）が加わる。
      アインシュタイン静的宇宙 ℝ × S³（半径 1）では R = 6（定数）、R_00 = 0、
      g_00 = −1 なので微分の項は消え、⁽¹⁾H_00 = R²/2 = 18、跡は 0
      （`f4_r2_counterterm_H00`、`f4_r2_counterterm_traceless`）。
      体積 2π² を掛けたエネルギーのずれは 36π²·λ で 0 でない
      （`f4_r2_shift_energy`、`f4_r2_shift_ne_zero`）。
      したがって各場ごとに、E + 36π²λ = (3/4)a をみたす λ がちょうど一つある
      （`f4_scheme_absorbs`）。単一の数としての E は方式に依存し、方式に依らない
      内容は係数 a（と c）の側にある。ゼータ値と (3/4)a のずれ
      （スカラー +1/480、ベクトル −3/80、Weyl −1/384）は、この λ の値の違いである。

  (3) 入力値の導出。ゼータ値 ζ(−1) = −1/12、ζ(−3) = 1/120 を仮定として、
      スペクトル（振動数と縮退）から零点エネルギー ½Σ ω·(縮退) を組み立てる。
      * スカラー（共形結合）：ω = n、縮退 n²       → ½ζ(−3) = 1/240
      * ベクトル（1 本）：ω = n、縮退 2(n² − 1)     → ζ(−3) − ζ(−1) = 11/120
      * SU(2) YM：ベクトル 3 本                      → 11/40
      * 重力子（トールマン宇宙の横波・トレースなし）：ω = n（n ≥ 3）、縮退 2(n² − 4)
        → Σ_{n≥3}(n³ − 4n) = ζ(−3) − 4ζ(−1) − [(1 − 4) + (8 − 8)] = 401/120
      ゼータ値そのものを定理にするのは次の段（ζ の値の段）で行う。
      重力子は共形場でないので、(3/4)a の関係はもともと適用されない。

  これで F4 の問い（照合）は閉じる。結論：共形な場のカシミールエネルギーは
  R² 対抗項の分だけ方式に依存し、(3/4)a はその一つの方式での値である。
  全場のゼータ方式での和は 1/240 + 11/120 + 11/40 + 401/120 = 297/80。
-/
import CFT.Quantum.F4CasimirAnomalyMatch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace CFT.F4Closure

open CFT.F4

/-! ### (1) 普遍な線形関係の否定 -/

/-- 【F4C-1】スカラー（a = 1/360, c = 1/120）・Weyl（11/720, 1/40）・ベクトル（31/180, 1/10）の
    三本の式 E = α·a + β·c を同時にみたす有理数 (α, β) は存在しない -/
theorem f4_no_universal_linear :
    ¬ ∃ α β : ℚ,
      ecasScalar = α * aScalar + β * (1 / 120) ∧
      ecasWeyl = α * aWeyl + β * (1 / 40) ∧
      ecasVector = α * aVector + β * (1 / 10) := by
  rintro ⟨α, β, h1, h2, h3⟩
  simp only [ecasScalar, ecasWeyl, ecasVector, aScalar, aWeyl, aVector] at h1 h2 h3
  linarith

/-- 【F4C-2】スカラーと Weyl の二本だけなら (α, β) = (−21/40, 27/40) に一意に決まる
    （F4CasimirAnomalyMatch のフィット (3/40)(−7a + 9c) と同じ） -/
theorem f4_two_field_fit_unique (α β : ℚ)
    (h1 : ecasScalar = α * aScalar + β * (1 / 120))
    (h2 : ecasWeyl = α * aWeyl + β * (1 / 40)) :
    α = -21 / 40 ∧ β = 27 / 40 := by
  simp only [ecasScalar, ecasWeyl, aScalar, aWeyl] at h1 h2
  constructor <;> linarith

/-! ### (2) R² 対抗項による方式依存 -/

/-- 【F4C-3】R² 対抗項の応力の 00 成分：R が定数のとき微分の項は消え、
    R_00 = 0、g_00 = −1 から ⁽¹⁾H_00 = 2R·R_00 − ½ g_00 R² = R²/2 -/
theorem f4_r2_counterterm_H00 (Rs R00 g00 : ℝ) (h0 : R00 = 0) (hg : g00 = -1) :
    2 * Rs * R00 - (1 / 2) * g00 * Rs ^ 2 = Rs ^ 2 / 2 := by
  subst h0; subst hg; ring

/-- 【F4C-4】同じ応力の跡は 0（4 次元で g^μν g_μν = 4、g^μν R_μν = R）。
    したがってこのずれはトレースアノマリーを変えず、エネルギーだけを動かす -/
theorem f4_r2_counterterm_traceless (Rs : ℝ) :
    2 * Rs * Rs - (1 / 2) * 4 * Rs ^ 2 = 0 := by
  ring

/-- 【F4C-5】アインシュタイン静的宇宙（半径 1、R = 6、体積 2π²）でのエネルギーのずれの係数：
    (6²/2)·2π² = 36π² -/
theorem f4_r2_shift_energy :
    ((6 : ℝ) ^ 2 / 2) * (2 * Real.pi ^ 2) = 36 * Real.pi ^ 2 := by
  ring

/-- 【F4C-6】ずれの係数 36π² は 0 でない -/
theorem f4_r2_shift_ne_zero : (36 : ℝ) * Real.pi ^ 2 ≠ 0 := by
  positivity

/-- 【F4C-7】どの値 E と目標 p にも、E + 36π²·λ = p をみたす λ がちょうど一つある。
    つまり単一の数としてのカシミールエネルギーは方式（λ）の選び方で任意に動く -/
theorem f4_scheme_absorbs (E p : ℝ) :
    ∃! lam : ℝ, E + lam * (36 * Real.pi ^ 2) = p := by
  have hne : (36 : ℝ) * Real.pi ^ 2 ≠ 0 := f4_r2_shift_ne_zero
  generalize (36 : ℝ) * Real.pi ^ 2 = c at hne ⊢
  refine ⟨(p - E) / c, ?_, ?_⟩
  · have h : (p - E) / c * c = p - E := by field_simp
    linarith
  · intro y hy
    rw [eq_div_iff hne]
    linarith

/-- 【F4C-8】ゼータ値を (3/4)a に合わせる λ は場ごとに違う：
    36π²·λ = (3/4)a − E は、スカラー −1/480、ベクトル +3/80、Weyl +1/384 -/
theorem f4_scheme_shift_values :
    predA aScalar - ecasScalar = -1 / 480 ∧
    predA aVector - ecasVector = 3 / 80 ∧
    predA aWeyl - ecasWeyl = 1 / 384 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [predA, aScalar, ecasScalar, aVector, ecasVector, aWeyl, ecasWeyl]

/-! ### (3) スペクトルとゼータ値からの入力値の導出 -/

/-- 【F4C-9】スカラー：½ Σ n·n² = ½ζ(−3) = 1/240 -/
theorem f4_scalar_from_zeta (z3 : ℚ) (h3 : z3 = 1 / 120) :
    (1 / 2) * z3 = ecasScalar := by
  subst h3; norm_num [ecasScalar]

/-- 【F4C-10】ベクトル 1 本：½ Σ n·2(n² − 1) = ζ(−3) − ζ(−1) = 11/120
    （n = 1 の項は縮退 0 なので和を n ≥ 1 に広げてよい） -/
theorem f4_vector_from_zeta (z1 z3 : ℚ) (h1 : z1 = -1 / 12) (h3 : z3 = 1 / 120) :
    z3 - z1 = ecasVector := by
  subst h1; subst h3; norm_num [ecasVector]

/-- 【F4C-11】ベクトルの n = 1 の項は 0：1·2(1² − 1) = 0 -/
theorem f4_vector_n1_zero : (1 : ℚ) * (2 * (1 ^ 2 - 1)) = 0 := by norm_num

/-- 【F4C-12】SU(2) YM：ベクトル 3 本で 3(ζ(−3) − ζ(−1)) = 11/40 -/
theorem f4_ym_from_zeta (z1 z3 : ℚ) (h1 : z1 = -1 / 12) (h3 : z3 = 1 / 120) :
    3 * (z3 - z1) = ecasYM := by
  subst h1; subst h3; norm_num [ecasYM]

/-- 【F4C-13】重力子（横波・トレースなし、ω = n、縮退 2(n² − 4)、n ≥ 3）：
    ½ Σ_{n≥3} n·2(n² − 4) = Σ_{n≥3}(n³ − 4n)
    = ζ(−3) − 4ζ(−1) − [(1³ − 4·1) + (2³ − 4·2)] = 401/120 -/
theorem f4_graviton_from_zeta (z1 z3 : ℚ) (h1 : z1 = -1 / 12) (h3 : z3 = 1 / 120) :
    (z3 - 4 * z1) - (((1 : ℚ) ^ 3 - 4 * 1) + ((2 : ℚ) ^ 3 - 4 * 2)) = ecasGraviton := by
  subst h1; subst h3; norm_num [ecasGraviton]

/-- 【F4C-14】重力子の n = 2 の項は縮退 2(2² − 4) = 0 で消え、n = 1 の項（縮退 −6）は
    物理的なモードでないので引く。引く量は (1 − 4) + (8 − 8) = −3 -/
theorem f4_graviton_low_modes :
    (2 : ℚ) * (2 ^ 2 - 4) = 0 ∧ ((1 : ℚ) ^ 3 - 4 * 1) + ((2 : ℚ) ^ 3 - 4 * 2) = -3 := by
  constructor <;> norm_num

/-- 【F4C-15】F4 の結論のまとめ：普遍な線形関係はなく、方式のずれは R² 対抗項で
    吸収され、ゼータ方式の全場の和は 297/80（YM は 11/40） -/
theorem f4_closed :
    (¬ ∃ α β : ℚ,
      ecasScalar = α * aScalar + β * (1 / 120) ∧
      ecasWeyl = α * aWeyl + β * (1 / 40) ∧
      ecasVector = α * aVector + β * (1 / 10)) ∧
    (36 : ℝ) * Real.pi ^ 2 ≠ 0 ∧
    ecasYM = 11 / 40 ∧
    ecasScalar + ecasVector + ecasYM + ecasGraviton = 297 / 80 := by
  refine ⟨f4_no_universal_linear, f4_r2_shift_ne_zero, rfl, ?_⟩
  norm_num [ecasScalar, ecasVector, ecasYM, ecasGraviton]

end CFT.F4Closure
