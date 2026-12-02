/-
  H1 BR 側の 1 次元の双対（シュワルツィアン）とミニ超空間の照合・第1段 (H1-1)
  (2026-11-22 日中): パラメータ辞書とセクターの区別

  命題帳 H1: BR 側の 1 次元の双対（シュワルツィアン）と、ミニ超空間の結果
  （QG4・QG5 の構造）を照合する。足場は JTFromReduction (IX.10〜IX.15)、
  SchwarzianDensityEnsembles (IX.29)、QG6。
  樹にすでにあるもの:
  * S₀ = πℓ²/G = 4π²/g²、インスタントンの作用 8π²/g² の半分
    (CFT.JT.ground_entropy, IX.13)。
  * Schwarzian の熱力学 log Z = S₀ + (3/2)log C − (3/2)log β + 2π²C/β、
    E = 3/(2β) + 2π²C/β²、S = S₀ + 4π²CT + (3/2)log T + (3/2)(1 + log C)、
    比熱 dE/dT = 3/2 + 4π²CT > 0
    (CFT.JT.schwarzian_energy / schwarzian_entropy /
    schwarzian_heat_capacity, IX.14)。
  * 厳密な状態密度 ρ(E) ∝ sinh(2π√(2CE))、微視的と正準の一致
    (CFT.FixDyn.micro_exact_deriv 他、IX.29)。
  この段では、原典 (MSY 2016) の辞書を本の変数 (ℓ, g, G) に翻訳し、
  ミニ超空間の β との関係を付ける。

  原典 (Maldacena–Stanford–Yang, PTEP 2016, 12C104):
  * (2.3) I = −(φ₀/16πG)∫d²x√g(R + …)、S₀ = φ₀/(4G)。
  * (3.7)–(3.9) I_TJ → −(1/8πG)∫du φ_r(u) K、K = 1 + ε²Sch(t, u) より
    I = −(1/8πG)∫du φ_r(u) Sch(t, u)。φ_r(u) はディラトンの境界値
    （外部の結合定数）。
  * (3.12) C ≡ φ̄_r/(8πG)、I = −C∫du Sch(τ, u) + (τ₂²/2)·…。
  * (3.13) log Z = 2π²C/β、S = S₀ + 4π²CT（β は逆温度）。
  * (3.15) M = C·Sch(t, u)。
  * 脚注 11: 有効結合は β/C で、近極限エントロピーの逆数と同じ
    （4π² の普遍因子を除いて — この段で明示する）。

  辞書（この段の選択）: 繰り込まれた境界ディラトン φ̄_r が首の値 ℓ² を
  取る（φ̄_r = ℓ²）と置く。これは境界条件の選択であって、バルクからの
  導出ではない。JT では境界のディラトンは切断に依存して発散し、
  φ̄_r は繰り込み後の有限な値として自由なパラメータであるため、
  以下の辞書はすべてこの選択のもとでの条件付きのもの。
  ℓ² = 4πG/g² (磁気型 WGC の長さ) のもとで:
  * C = ℓ²/(8πG) = 1/(2g²) (h1_C_neck)。
  * S₀ = 4π²/g² = 8π²C (h1_S0_eq_8pi2C)。
  * ミニ超空間の β (QG5, ħ = 1 単位): β = ℓ²/ħ_eff = 3π²/g²
    (ħ_eff = 4Għ/(3π) より β = 3π²/(g²ħ)。本の β = 3π²/g² は ħ = 1)。
    β = 6π²C (h1_beta_eq_6pi2C)、S₀ = (4/3)β (h1_S0_eq_4_3_beta)。
  * 状態密度の引数 2π√(2CE) = 2π√E/g (h1_density_arg)。
    YM の基底エネルギー E₀ ∈ (1.1377, 1.1379) (QG5b-2a の数値診断、
    ここでは仮定) での評価も付ける (h1_density_at_YM_ground)。
  * 有効結合 (β_T/C)·(S − S₀) = 4π² (h1_effective_coupling):
    MSY 脚注 11 の「β/C は近極限エントロピーの逆数」の正確な形。
  * インスタントンの作用 8π²/g² = 16π²C (h1_instanton_eq_16pi2C):
    S₀ はその半分 (ground_entropy と整合)。

  セクターの区別（照合の結論・定理ではなく記録）:
  * Schwarzian 側は AdS₂ の首の境界の再パラメータ化モード
    （境界グラビトン）で、スペクトルは連続、状態密度は
    ρ(E) ∝ sinh(2π√(2CE)) (IX.29)。
  * ミニ超空間側 (QG4・QG5) は一様な YM モード c で、スペクトルは
    離散（E₀ ≈ 1.138、E₁ ≈ 2.713、QG5b-2a）、ヒルベルト空間は
    L²(ℝ, dK) (QG4)。
  * したがって二つの 1 次元理論は同じヒルベルト空間として一致
    しない。照合が成り立つのはパラメータのレベル
    （S₀、C ↔ β）と、共有する構造（ともに 1 次元の量子力学で結合
    定数が一つ）のレベルである。橋は S₀ = 4π²/g² が両側に現れること。
  * Schwarzian の 1 ループ項の 3/2 (SL(2, ℝ) の零モード 3 個分) に
    対応するものはミニ超空間側にはない（波束はガウス型）。
    β の混同に注意: QG5 の β は結合定数 (ℓ²/ħ_eff)、Schwarzian
    の β_T は逆温度 (1/T) で、別物である。
  sympy で照合済み (/tmp/h1_check.py)。
  定理 14 件、定義 4 件。
-/
import CFT.Quantum.JTFromReduction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace CFT.H1

open Real

/-- MSY (3.12): Schwarzian の結合定数 C = φ̄_r/(8πG)。 -/
noncomputable def h1SchwarzianC (G φr : ℝ) : ℝ := φr / (8 * π * G)

/-- 選択 φ̄_r = ℓ² のもとでの C (g のみで書いた形)。 -/
noncomputable def h1Cneck (g : ℝ) : ℝ := 1 / (2 * g ^ 2)

/-- 基底のエントロピー S₀ = 4π²/g² (IX.13)。 -/
noncomputable def h1S0 (g : ℝ) : ℝ := 4 * π ^ 2 / g ^ 2

/-- ミニ超空間の β (QG5、ħ = 1 単位): β = 3π²/g²。 -/
noncomputable def h1BetaQG5 (g : ℝ) : ℝ := 3 * π ^ 2 / g ^ 2

/-- 【H1-1】S₀ = πℓ²/G は樹の ground_entropy の形と一致する。 -/
theorem h1_S0_eq_pi_l2_over_G (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) : π * l ^ 2 / G = h1S0 g :=
  (CFT.JT.ground_entropy G g l hG hg hl).2.1

/-- 【H1-1】選択 φ̄_r = ℓ² のもとで C = 1/(2g²)。 -/
theorem h1_C_neck (G g l φr : ℝ) (hG : G ≠ 0) (hg : g ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) (hφ : φr = l ^ 2) :
    h1SchwarzianC G φr = h1Cneck g := by
  have hπ := Real.pi_pos.ne'
  simp only [h1SchwarzianC, h1Cneck, hφ, hl]
  field_simp
  ring

/-- 【H1-1】C > 0 (g ≠ 0)。 -/
theorem h1_C_neck_pos (g : ℝ) (hg : g ≠ 0) : 0 < h1Cneck g := by
  have h2 : (0 : ℝ) < 2 * g ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hg)
  exact one_div_pos.mpr h2

/-- 【H1-1】S₀ = 8π²C。 -/
theorem h1_S0_eq_8pi2C (g : ℝ) (hg : g ≠ 0) : h1S0 g = 8 * π ^ 2 * h1Cneck g := by
  have hπ := Real.pi_pos.ne'
  simp only [h1S0, h1Cneck]
  field_simp
  ring

/-- 【H1-1】ミニ超空間の β = 6π²C。 -/
theorem h1_beta_eq_6pi2C (g : ℝ) (hg : g ≠ 0) :
    h1BetaQG5 g = 6 * π ^ 2 * h1Cneck g := by
  have hπ := Real.pi_pos.ne'
  simp only [h1BetaQG5, h1Cneck]
  field_simp
  ring

/-- 【H1-1】S₀ = (4/3)β。 -/
theorem h1_S0_eq_4_3_beta (g : ℝ) (hg : g ≠ 0) :
    h1S0 g = (4 / 3) * h1BetaQG5 g := by
  have hπ := Real.pi_pos.ne'
  simp only [h1S0, h1BetaQG5]
  field_simp
  ring

/-- 【H1-1】状態密度の引数 2π√(2CE) = 2π√E/g。 -/
theorem h1_density_arg (g E : ℝ) (hg : 0 < g) (hE : 0 ≤ E) :
    2 * π * Real.sqrt (2 * h1Cneck g * E) = 2 * π * Real.sqrt E / g := by
  have hg' := ne_of_gt hg
  have h1 : 2 * h1Cneck g * E = E / g ^ 2 := by
    simp only [h1Cneck]
    field_simp
    ring
  rw [h1, Real.sqrt_div hE, Real.sqrt_sq hg.le]
  ring

/-- 【H1-1】Schwarzian のエネルギー (IX.14) を辞書の C で書く:
    E = 3/(2β_T) + π²/(g²β_T²)。 -/
theorem h1_schwarzian_energy_neck (S0 g βT : ℝ) (hg : g ≠ 0) (hβ : 0 < βT) :
    HasDerivAt (CFT.JT.logZ S0 (h1Cneck g))
      (-(3 / (2 * βT) + π ^ 2 / (g ^ 2 * βT ^ 2))) βT := by
  have h := CFT.JT.schwarzian_energy S0 (h1Cneck g) βT hβ
  have heq : 2 * π ^ 2 * h1Cneck g / βT ^ 2 = π ^ 2 / (g ^ 2 * βT ^ 2) := by
    have hβ' := hβ.ne'
    have hπ := Real.pi_pos.ne'
    simp only [h1Cneck]
    field_simp
    ring
  rw [heq] at h
  exact h

/-- 【H1-1】近極限エントロピーの T 線形の部分: 4π²CT = (2π²/g²)T。 -/
theorem h1_entropy_linear_neck (g T : ℝ) (hg : g ≠ 0) :
    4 * π ^ 2 * h1Cneck g * T = 2 * π ^ 2 / g ^ 2 * T := by
  have hπ := Real.pi_pos.ne'
  simp only [h1Cneck]
  field_simp
  ring

/-- 【H1-1】有効結合 (MSY 脚注 11 の正確な形):
    (β_T/C)·(S − S₀) = 4π² (S − S₀ = 4π²CT、T = 1/β_T)。 -/
theorem h1_effective_coupling (g βT : ℝ) (hg : g ≠ 0) (hβ : βT ≠ 0) :
    (βT / h1Cneck g) * (4 * π ^ 2 * h1Cneck g * (1 / βT)) = 4 * π ^ 2 := by
  have hC : h1Cneck g ≠ 0 := (h1_C_neck_pos g hg).ne'
  simp only [h1Cneck] at hC ⊢
  field_simp
  ring

/-- 【H1-1】インスタントンの作用 8π²/g² = 16π²C (S₀ はその半分)。 -/
theorem h1_instanton_eq_16pi2C (g : ℝ) (hg : g ≠ 0) :
    8 * π ^ 2 / g ^ 2 = 16 * π ^ 2 * h1Cneck g := by
  have hπ := Real.pi_pos.ne'
  simp only [h1Cneck]
  field_simp
  ring

/-- 【H1-1】β_T/C = 2g²β_T。 -/
theorem h1_betaT_over_C (g βT : ℝ) (hg : g ≠ 0) :
    βT / h1Cneck g = 2 * g ^ 2 * βT := by
  have hπ := Real.pi_pos.ne'
  simp only [h1Cneck]
  field_simp
  ring

/-- 【H1-1】比熱 (IX.14) を辞書の C で書く:
    E(T) = (3/2)T + (π²/g²)T²、dE/dT = 3/2 + (2π²/g²)T > 0。 -/
theorem h1_heat_capacity_neck (g T : ℝ) (hg : g ≠ 0) (hT : 0 < T) :
    HasDerivAt (fun x => 3 / 2 * x + π ^ 2 / g ^ 2 * x ^ 2)
      (3 / 2 + 2 * π ^ 2 / g ^ 2 * T) T ∧
    0 < 3 / 2 + 2 * π ^ 2 / g ^ 2 * T := by
  have hC : 0 < h1Cneck g := h1_C_neck_pos g hg
  have h := CFT.JT.schwarzian_heat_capacity (h1Cneck g) T hC hT
  have heq1 : 2 * π ^ 2 * h1Cneck g = π ^ 2 / g ^ 2 := by
    have hπ := Real.pi_pos.ne'
    simp only [h1Cneck]
    field_simp
    ring
  have heq2 : 4 * π ^ 2 * h1Cneck g * T = 2 * π ^ 2 / g ^ 2 * T :=
    h1_entropy_linear_neck g T hg
  refine ⟨?_, ?_⟩
  · rw [heq1, heq2] at h
    exact h.1
  · rw [heq2] at h
    exact h.2

/-- 【H1-1】YM の基底エネルギー E₀ ∈ (1.1377, 1.1379) (QG5b-2a の数値診断、
    ここでは仮定) での状態密度の引数の評価:
    2π√(2CE₀) は 2π·1.0666/g と 2π·1.0671/g の間。 -/
theorem h1_density_at_YM_ground (g E0 : ℝ) (hg : 0 < g)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) :
    2 * π * 1.0666 / g < 2 * π * Real.sqrt (2 * h1Cneck g * E0) ∧
    2 * π * Real.sqrt (2 * h1Cneck g * E0) < 2 * π * 1.0671 / g := by
  have hE0nn : 0 ≤ E0 := by linarith [hE0.1]
  have harg := h1_density_arg g E0 hg hE0nn
  rw [harg]
  have h1 : (1.0666 : ℝ) < Real.sqrt E0 := by
    have h2 : (1.0666 : ℝ) < Real.sqrt 1.1377 := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1.0666)]
      norm_num
    exact lt_trans h2 (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1.1377) hE0.1)
  have h2 : Real.sqrt E0 < (1.0671 : ℝ) := by
    have h3 : Real.sqrt 1.1379 < (1.0671 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1.0671)]
      norm_num
    exact lt_trans (Real.sqrt_lt_sqrt hE0nn hE0.2) h3
  have hπ : (0 : ℝ) < 2 * π := by have := Real.pi_pos; linarith
  constructor
  · rw [div_lt_div_iff_of_pos_right hg]
    exact mul_lt_mul_of_pos_left h1 hπ
  · rw [div_lt_div_iff_of_pos_right hg]
    exact mul_lt_mul_of_pos_left h2 hπ

end CFT.H1
