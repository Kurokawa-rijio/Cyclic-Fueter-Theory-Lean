/-
  段5・A2 の第1段：共形の幾何を止めたときの、球対称な磁気的摂動のモード分解

  ■ 幾何。トールマン宇宙は g = Ω²ĝ、ĝ = −dη² + dχ² + sin²χ dΩ²（ℝ × 単位 S³）。四次元の YM の作用は
    共形変換で不変なので、計量を止めた YM の摂動の方程式は ĝ の上の方程式と同じ（η は共形時間）。
    背景の YM はメロン（κ = ½、球対称の磁気的な形で W₀ = cos χ）。静的な YM の方程式
        W_ηη − W_χχ = W(1 − W²)/sin²χ
    を W₀ = cos χ が満たすことは、W₀″ = −cos χ と cos χ(1 − cos²χ)/sin²χ = cos χ から。
  ■ 線形化。W = cos χ + φ(χ)e^{iωη} とおくと
        −φ″ + (3cos²χ − 1)/sin²χ · φ = ω²φ、  (3cos²χ − 1)/sin²χ = 2/sin²χ − 3   （`potential_rewrite`）
    すなわち −φ″ + 2φ/sin²χ = (ω² + 3)φ（ℓ = 1 のペシュル–テラーの形）。正則な固有関数は
    φ₀ = sin²χ（固有値 4）、φ₁ = sin²χ cos χ（固有値 9）、一般に (n + 2)²（`mode0`・`mode1`）。
    したがって ω² = (n + 2)² − 3 = 1, 6, 13, 22, …（差分法で 10⁻⁴ まで照合）。
  ■ 結論。
    * この部分（計量を止めた球対称の磁気的な摂動）には成長するモードがない（`magnetic_no_growth`：ω² ≥ 1）。
    * これは F7 のメロンのスペクトルの枝 (k + 1)² − 3 の k ≥ 1 の部分と一致する（`branch_match`）。
    * 同じ枝の k = 0（ω² = −2、`CFT.F7Meron.meron_negative_mode`）は一様なモード A = (½ + δ)θ_L で、
      成長率 √2（命題帳 A0）。四元数で q = cos χ + sin χ·n̂ とおくと θ_L = n̂dχ + sc·dn̂ − s²·n̂×dn̂。
      球対称の一般形を w = W + iW₂（dn̂ と n̂×dn̂ の係数）と a_χ（n̂dχ の係数）で書き、U(1) の回転 α = −χ を
      施すと A = κθ_L は w = cos χ + i(2κ − 1) sin χ、a_χ = 2κ − 1（κ について厳密に一次）。
      κ = ½ + δ では (δW, δW₂, δa_χ) = (0, 2δ·sin χ, 2δ)（`uniform_mode_components`）。
      つまり一様なモードは W には入らず、パリティ P（w ↦ w̄、a ↦ −a）で奇の部分にある。
    * 奇の部分（u = δW₂、b = δa_χ）：ガウスの法則 (s²b)′ = 2cu と共変微分 u′ − cb を (u, b) = (s, 1) が
      満たし（`uniform_gauss_law`）、成長率は √2。奇の部分の全スペクトルは
      ω² = (2n + 1)² − 3 = −2, 6, 22, …、(2n + 4)² − 3 = 13, 33, …、合わせて (k + 1)² − 3（k ≠ 1）
      （`odd_values`。y = s²b、z = y/cos χ の −z″ + (2/s² + 2/c²)z = (ω² + 3)z の正則解から。解析解と数値で照合）。
    * 偶（W）と奇を合わせると、計量を止めた球対称の部分は F7 の枝 (k + 1)² − 3 を k = 0 で 1 個、k = 1 で 1 個、
      k ≥ 2 で 2 個ずつ与える。
    * 重力からの切り離し：球対称の計量の摂動はパリティ P で偶なので、奇の物質の摂動は一次でエネルギー
      運動量を変えない（例：一様なエネルギーの変化は (κ² − κ)(2κ − 1)·δκ に比例し、κ = ½ で 0、
      `odd_decouples`）。したがって重力の反作用を入れても一次では成長率 √2 が残る——この議論は
      エネルギー運動量の全成分については未確認。
  規約：メロンを W = cos χ とするゲージ（α = −χ）は χ = π で特異で、このゲージでの正則な境界条件は
  W(0) = 1、W(π) = −1。二つの真空はこのゲージでは w = e^{∓iχ}、a = ∓1（N = 0, 1）。
  範囲：偶の部分（W）では重力の反作用（δr・δΩ）を止めている。A1 の楔の系（r、Ω、実数の W）は偶の部分
  だけを扱う。偶の部分と重力の結合（A2 の第2段）は、共形不変な組 X = δ log(Ω/r²) を拘束で決めて閉じる見込み。
-/
import Mathlib

namespace CFT.TolmanModes

/-- ポテンシャルの書き換え：(3c² − 1)/s² = 2/s² − 3（s² + c² = 1） -/
theorem potential_rewrite (s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) (hs : s ≠ 0) :
    (3 * c ^ 2 - 1) / s ^ 2 = 2 / s ^ 2 - 3 := by
  have h2 : 3 * c ^ 2 - 1 = 2 - 3 * s ^ 2 := by linarith
  rw [h2, sub_div, mul_div_assoc, div_self (pow_ne_zero 2 hs), mul_one]

/-- 背景：W₀ = cos χ は静的な YM の方程式を満たす（−W₀″ = cos χ = W₀(1 − W₀²)/sin²χ） -/
theorem meron_static (s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) (hs : s ≠ 0) :
    c * (1 - c ^ 2) / s ^ 2 = c := by
  have h2 : 1 - c ^ 2 = s ^ 2 := by linarith
  rw [h2, mul_div_assoc, div_self (pow_ne_zero 2 hs), mul_one]

/-- 最低のモード φ₀ = s²（φ₀″ = 2(c² − s²)）：−φ₀″ + 2φ₀/s² = 4φ₀ -/
theorem mode0 (s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) (hs : s ≠ 0) :
    -(2 * (c ^ 2 - s ^ 2)) + 2 * s ^ 2 / s ^ 2 = 4 * s ^ 2 := by
  rw [mul_div_assoc, div_self (pow_ne_zero 2 hs)]
  linarith

/-- 次のモード φ₁ = s²c（φ₁″ = 2c³ − 7s²c）：−φ₁″ + 2φ₁/s² = 9φ₁ -/
theorem mode1 (s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) (hs : s ≠ 0) :
    -(2 * c ^ 3 - 7 * s ^ 2 * c) + 2 * (s ^ 2 * c) / s ^ 2 = 9 * (s ^ 2 * c) := by
  have h3 : 2 * (s ^ 2 * c) / s ^ 2 = 2 * c := by
    rw [mul_comm (s ^ 2) c, ← mul_assoc, mul_div_assoc, div_self (pow_ne_zero 2 hs), mul_one]
  rw [h3]
  linear_combination (-2 * c) * h

/-- 振動数：ω² = (n + 2)² − 3。n = 0, 1 で 1, 6 -/
noncomputable def omegaSq (n : ℝ) : ℝ := (n + 2) ^ 2 - 3

theorem omegaSq_values : omegaSq 0 = 1 ∧ omegaSq 1 = 6 ∧ omegaSq 2 = 13 ∧ omegaSq 3 = 22 := by
  unfold omegaSq; norm_num

/-- 計量を止めた球対称の磁気的な摂動に成長するモードはない（n ≥ 0 で ω² ≥ 1） -/
theorem magnetic_no_growth (n : ℝ) (hn : 0 ≤ n) : 1 ≤ omegaSq n := by
  unfold omegaSq; nlinarith

/-- F7 のメロンの枝 (k + 1)² − 3 と k = n + 1 で一致し、k = 0 の −2 だけが欠ける -/
theorem branch_match (n : ℝ) :
    ((n + 1) + 1) ^ 2 - 3 = omegaSq n ∧ ((0 : ℝ) + 1) ^ 2 - 3 = -2 := by
  unfold omegaSq; constructor <;> ring

/-- 一様なモードの成分：κ = ½ + δ で δa_χ = 2δ、δW₂ = 2δ·sin χ、δW = 0 -/
theorem uniform_mode_components (δ s c : ℝ) :
    (2 * (1 / 2 + δ) - 1) * s = 2 * δ * s ∧ 2 * (1 / 2 + δ) - 1 = 2 * δ ∧
      c - c = (0 : ℝ) := by
  refine ⟨by ring, by ring, by ring⟩

/-- 奇の部分：(u, b) = (s, 1) はガウスの法則 (s²b)′ = 2cu（(s²)′ = 2sc）と D = u′ − cb = 0 を満たす -/
theorem uniform_gauss_law (s c : ℝ) : 2 * s * c * 1 = 2 * c * s ∧ c - c * 1 = 0 := by
  constructor <;> ring

/-- 奇の部分の振動数：(2n + 1)² − 3 と (2n + 4)² − 3 -/
theorem odd_values :
    ((2 * 0 + 1 : ℝ) ^ 2 - 3 = -2) ∧ ((2 * 1 + 1 : ℝ) ^ 2 - 3 = 6) ∧ ((2 * 2 + 1 : ℝ) ^ 2 - 3 = 22) ∧
      ((2 * 0 + 4 : ℝ) ^ 2 - 3 = 13) ∧ ((2 * 1 + 4 : ℝ) ^ 2 - 3 = 33) := by
  norm_num

/-- 一様なエネルギーの一次の変化 d/dκ (κ² − κ)² = 2(κ² − κ)(2κ − 1) はメロン κ = ½ で 0 -/
theorem odd_decouples : 2 * ((1 / 2 : ℝ) ^ 2 - 1 / 2) * (2 * (1 / 2) - 1) = 0 := by
  norm_num

end CFT.TolmanModes
