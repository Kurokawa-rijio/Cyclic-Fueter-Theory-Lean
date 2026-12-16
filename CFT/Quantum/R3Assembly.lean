/-
  R3 第5段 : 組立て——繰り込み済み重力子寄与の QG5 への組み込み

  命題帳 R3: 球対称でない線形摂動（重力波）。
  第1段（CFT.Quantum.QG5cGravityZeroPoint）で重力子は零点エネルギー
  S(N) = Σ_{n=3}^{N} n(n²−4) の形で QG5 のシュレディンガー方程式に
  入ったが、和は四次発散で切断依存だった。第2段
  （CFT.R3.R3GravitonExcitedLevels）で励起準位も組み込んだ。
  第3段（CFT.Quantum.R3GravitonRenormalized）で繰り込み済みの有限な
  寄与 401/120（ζ 処方、スキーム差 41/120）を定理化し、第4段
  （CFT.Quantum.ZetaSpectralValues）で ζ の解析接続そのものを形式化した。
  この段は残りだった「完全な組み込み」: 繰り込み済み寄与を QG5 の
  シュレディンガー方程式へ c₀ の確定したずれとして組み立てる。

  組立ての内容:
  (a) 繰り込み済み c₀ の定義: c₀^ren(β, E) := β·(E + 401/120)。
      すなわち QG5 の c₀ = βE（CFT.QG5b.qg5bC0）において、エネルギー E を
      重力子の繰り込み済み零点だけずらした E + 401/120 に置き換えたもの。
      定理 `r3asm_c0_ren_is_qg5bC0` がこの同定そのもの:
      c₀^ren(ℓ²/ħ, E) = qg5bC0 ℓ (E + 401/120) ħ。
  (b) ずれの確定: c₀^ren = βE + β·(401/120)。切断形 β·S(N) はどの N でも
      繰り込み済みのずれと一致しない（`r3asm_c0_cutoff_ne_ren`）。
      切断の有限部分 β·3 との差はちょうど β·(41/120)
      （`r3asm_scheme_gap_c0`、スキーム依存性の c₀ レベルでの定理化）。
  (c) 波束の発展への波及: ずらしたエネルギーでの半周期・一周期の発展は
      繰り込み済み c₀ の位相 e^{−iπc₀^ren}・e^{−2iπc₀^ren} で書ける
      （`r3asm_half_period_phase`・`r3asm_full_period_phase`）。
      β = k + 1/2 で YM 側がスピノル的でも、繰り込み済みの全 c₀ は整数にも
      半整数にもならず、一周期の位相は +1 にも −1 にもならない
      （`r3asm_phase_not_one`・`r3asm_phase_not_neg_one`）。
      これは切断 N を含まない文で、第1・2段の N mod 4 依存の結論を置き換える。
  (d) EYM の和との整合: YM の零点 11/40 も入れた全 c₀ は
      β·(E + 217/60)（`r3asm_eym_total`）。
      数値: β = 7/2、E = 1 ではずれ 2807/240、全 c₀ 3647/240、
      EYM 合計では 1939/120。
  (e) 正値性: β > 0、E ≥ 0 なら c₀^ren > 0。

  検証方法: 401/120・2807/240・3647/240・41/120・217/60・1939/120 の
  有理数の恒等式を sympy で照合（検証スクリプト 全 PASS）。
  フロートの桁は根拠にしていない（すべて有理数の恒等式）。
  残り: 励起準位（波束）の繰り込み（R3-L11）、処方の選択と WDW の
  ½ シフト（R3-L12、QG5b の量子化の選択＝未決定の選択と連動）。
-/
import CFT.Quantum.R3GravitonRenormalized
import CFT.Quantum.QG5bBouncePhase

open Real Complex

namespace CFT.R3

/-- 繰り込み済みの c₀: QG5 の c₀ = βE において、エネルギー E を重力子の
    繰り込み済み零点 401/120 だけずらしたもの（切断形 β·S(N) の置き換え） -/
noncomputable def r3asmC0Ren (β E : ℝ) : ℝ :=
  β * (E + (CFT.R3.r3renGravitonZP : ℝ))

/-- 切断形の c₀: 第1段の形 β·(E + S(N))（四次発散、切断依存）。対照用 -/
noncomputable def r3asmC0Cutoff (β E : ℝ) (N : ℕ) : ℝ :=
  β * (E + (CFT.QG5c.qg5cGravitonZP N : ℝ))

/-- 繰り込み済み c₀ の値: β·(E + 401/120) -/
theorem r3asm_c0_ren_value (β E : ℝ) :
    r3asmC0Ren β E = β * (E + 401 / 120) := by
  unfold r3asmC0Ren
  rw [CFT.R3.r3ren_graviton_zp_value_real]

/-- 組立ての中心: 繰り込み済み c₀ は βE に確定したずれ β·(401/120) を加えたもの -/
theorem r3asm_c0_ren_shift (β E : ℝ) :
    r3asmC0Ren β E = β * E + β * (401 / 120 : ℝ) := by
  rw [r3asm_c0_ren_value]
  ring

/-- 組立ての同定: 繰り込み済み c₀ は、QG5b の c₀ をずらしたエネルギー
    E + 401/120 で評価したものに等しい（シュレディンガー方程式への組み込み） -/
theorem r3asm_c0_ren_is_qg5bC0 (l h E : ℝ) (hh : h ≠ 0) :
    r3asmC0Ren (l ^ 2 / h) E = CFT.QG5b.qg5bC0 l (E + 401 / 120) h := by
  rw [r3asm_c0_ren_value]
  simp only [CFT.QG5b.qg5bC0]
  rw [div_mul_eq_mul_div]

/-- 切断形の c₀ はどの N でも繰り込み済み c₀ と一致しない（β ≠ 0） -/
theorem r3asm_c0_cutoff_ne_ren (β : ℝ) (hβ : β ≠ 0) (E : ℝ) (N : ℕ) :
    r3asmC0Cutoff β E N ≠ r3asmC0Ren β E := by
  intro h
  have h2 : E + (CFT.QG5c.qg5cGravitonZP N : ℝ) = E + (401 / 120 : ℝ) := by
    apply mul_left_cancel₀ hβ
    have h' := h
    simp only [r3asmC0Cutoff, r3asm_c0_ren_value] at h'
    exact h'
  have hS : (CFT.QG5c.qg5cGravitonZP N : ℝ) = (401 / 120 : ℝ) := by linarith
  have hZ : CFT.QG5c.qg5cGravitonZP N * 120 = 401 := by
    have h1 : (CFT.QG5c.qg5cGravitonZP N : ℝ) * 120 = 401 := by
      rw [hS]; norm_num
    exact_mod_cast h1
  have hQ : (CFT.QG5c.qg5cGravitonZP N : ℚ) = 401 / 120 := by
    have h2q : (CFT.QG5c.qg5cGravitonZP N : ℚ) * 120 = 401 := by
      exact_mod_cast hZ
    rw [eq_div_iff (by norm_num : (120 : ℚ) ≠ 0)]
    exact h2q
  exact CFT.R3.r3ren_ne_cutoff_sum N (by
    rw [CFT.R3.r3ren_graviton_zp_value]
    exact hQ)

/-- 切断の有限部分（3）が与えるずれ: β·3 -/
theorem r3asm_cutoff_finite_shift (β : ℝ) :
    β * (CFT.R3.r3renCutoffFinite : ℝ) = β * 3 := by
  norm_num [CFT.R3.r3renCutoffFinite]

/-- スキーム差の c₀ レベルでの定理化: 繰り込み済み c₀ と切断の有限部分
    による c₀ の差はちょうど β·(41/120) -/
theorem r3asm_scheme_gap_c0 (β E : ℝ) :
    r3asmC0Ren β E - (β * E + β * (CFT.R3.r3renCutoffFinite : ℝ))
      = β * (41 / 120 : ℝ) := by
  have hfin : (CFT.R3.r3renCutoffFinite : ℝ) = 3 := by
    norm_num [CFT.R3.r3renCutoffFinite]
  rw [r3asm_c0_ren_value, hfin]
  ring

/-- 数値: β = 7/2、E = 1 では切断形 N = 3 の c₀ は 56
    （ずれ β·S(3) = 105/2、繰り込み済みの全 c₀ 3647/240 とは異なる） -/
theorem r3asm_c0_cutoff_three :
    r3asmC0Cutoff (7 / 2 : ℝ) 1 3 = 56 := by
  unfold r3asmC0Cutoff
  rw [CFT.QG5c.qg5c_graviton_zp_three]
  norm_num

/-- 数値: β = 7/2、E = 1 では繰り込んだずれ Δc₀ = 2807/240 -/
theorem r3asm_shift_beta_seven_halves :
    r3asmC0Ren (7 / 2 : ℝ) 1 - (7 / 2 : ℝ) * 1 = 2807 / 240 := by
  rw [r3asm_c0_ren_value]
  norm_num

/-- 数値: β = 7/2、E = 1 では繰り込み済みの全 c₀ = 3647/240 -/
theorem r3asm_c0_ren_beta_seven_halves :
    r3asmC0Ren (7 / 2 : ℝ) 1 = 3647 / 240 := by
  rw [r3asm_c0_ren_value]
  norm_num

/-- YM 側がスピノル的（βE = j + 1/2）でも、繰り込み済みの全 c₀ は整数にならない -/
theorem r3asm_c0_ren_not_int (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = (j : ℝ) + 1 / 2) (m : ℤ) :
    r3asmC0Ren ((k : ℝ) + 1 / 2) E ≠ (m : ℝ) := by
  rw [r3asm_c0_ren_value]
  have h := CFT.R3.r3ren_total_not_int k j E hE m
  rwa [CFT.R3.r3ren_graviton_zp_value_real] at h

/-- YM 側がスピノル的でも、繰り込み済みの全 c₀ は半整数にもならない -/
theorem r3asm_c0_ren_not_half_int (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = (j : ℝ) + 1 / 2) (m : ℤ) :
    r3asmC0Ren ((k : ℝ) + 1 / 2) E ≠ (m : ℝ) + 1 / 2 := by
  rw [r3asm_c0_ren_value]
  have h := CFT.R3.r3ren_total_not_half_int k j E hE m
  rwa [CFT.R3.r3ren_graviton_zp_value_real] at h

/-- 繰り込み済みの全 c₀ では、一周期の位相は +1 にならない -/
theorem r3asm_phase_not_one (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = (j : ℝ) + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (r3asmC0Ren ((k : ℝ) + 1 / 2) E)) ≠ 1 := by
  rw [r3asm_c0_ren_value]
  have h := CFT.R3.r3ren_phase_not_one k j E hE
  rwa [CFT.R3.r3ren_graviton_zp_value_real] at h

/-- 繰り込み済みの全 c₀ では、一周期の位相は −1 にもならない -/
theorem r3asm_phase_not_neg_one (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = (j : ℝ) + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (r3asmC0Ren ((k : ℝ) + 1 / 2) E)) ≠ -1 := by
  rw [r3asm_c0_ren_value]
  have h := CFT.R3.r3ren_phase_not_neg_one k j E hE
  rwa [CFT.R3.r3ren_graviton_zp_value_real] at h

/-- 波束の半周期の発展: ずらしたエネルギーでの発展は繰り込み済み c₀ の
    位相 e^{−iπc₀^ren} で書ける -/
theorem r3asm_half_period_phase (σ ε l h η E : ℝ) (hh : h ≠ 0) :
    CFT.QG8.qg8Psi σ ε l h (η + Real.pi) (E + 401 / 120)
      = Complex.exp (-(Real.pi : ℂ) * Complex.I
          * (r3asmC0Ren (l ^ 2 / h) E : ℂ)) *
        CFT.QG8.qg8Psi σ ε l h η (E + 401 / 120) := by
  rw [r3asm_c0_ren_is_qg5bC0 l h E hh]
  exact CFT.QG5b.qg5b_psi_half_period σ ε l h η (E + 401 / 120)

/-- 波束の一周期の発展: ずらしたエネルギーでの発展は繰り込み済み c₀ の
    位相 e^{−2iπc₀^ren} で書ける -/
theorem r3asm_full_period_phase (σ ε l h η E : ℝ) (hh : h ≠ 0) :
    CFT.QG8.qg8Psi σ ε l h (η + 2 * Real.pi) (E + 401 / 120)
      = Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
          * (r3asmC0Ren (l ^ 2 / h) E : ℂ)) *
        CFT.QG8.qg8Psi σ ε l h η (E + 401 / 120) := by
  rw [r3asm_c0_ren_is_qg5bC0 l h E hh]
  exact CFT.QG5b.qg5b_psi_full_period σ ε l h η (E + 401 / 120)

/-- EYM の和との整合: YM の零点 11/40 も入れた全 c₀ は β·(E + 217/60) -/
theorem r3asm_eym_total (β E : ℝ) :
    r3asmC0Ren β (E + 11 / 40) = β * (E + 217 / 60) := by
  rw [r3asm_c0_ren_value]
  ring

/-- 数値: β = 7/2、E = 1 では YM の零点も入れた全 c₀ = 1939/120 -/
theorem r3asm_eym_total_beta_seven_halves :
    r3asmC0Ren (7 / 2 : ℝ) (1 + 11 / 40) = 1939 / 120 := by
  rw [r3asm_c0_ren_value]
  norm_num

/-- 正値性: β > 0、E ≥ 0 なら繰り込み済み c₀ > 0 -/
theorem r3asm_c0_ren_pos_of_pos (β E : ℝ) (hβ : 0 < β) (hE : 0 ≤ E) :
    0 < r3asmC0Ren β E := by
  rw [r3asm_c0_ren_value]
  exact mul_pos hβ (by linarith)

end CFT.R3
