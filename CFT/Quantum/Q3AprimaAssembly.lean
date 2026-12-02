/-
Q3:水素原子 ― 第49段(波束上の期待値としての古典対応・第16段:
⟨A'⟩ = ⟨sym⟩ - mk⟨r̂⟩ の等方組立てと ħ → 0 の古典極限)

第41段の ⟨sym⟩ のベクトル閉形と第47・48段の ⟨r̂⟩ の等方閉形を
組み合わせ、等方的な場合 σ₀=σ₁=σ₂=σ、a = |x₀| について
⟨A'⟩ の閉形を Lean に載せる。

  ⟨A'_j⟩ = ⟨sym_j⟩ - mk·⟨r̂_j⟩
         = (p₀×L₀)_j + ħ²·x₀_j/(2σ²) - mk·(x₀_j/a)·g(a, σ)

ここで ⟨sym_j⟩ は第41段の積分表示のベクトル、
⟨r̂_j⟩ = ∫ (x_j/|x|)·|ψ₃|² dx は第48段の単位ベクトル積分。
r̂ 側が本当に波束の期待値であることは、密度の橋
|ψ₃|² = (2πσ²)^(-3/2)·exp(-|x-x₀|²/(2σ²)) (等方) から
q3_rhat_expectation として示す。
ħ → 0 では ⟨A'⟩ → (p₀×L₀) - mk·g(a,σ)·(x₀/a):
古典 LRL ベクトル A = p×L - mk r̂ の r̂ が量子補正 g(a,σ) を
受けた形になる (a → ∞ で g → 1 なので古典の r̂ に戻る)。

sympy/mpmath による照合 (/tmp/q3_49_sympy.py):
等方簡約 1/(4σ²)+1/(4σ²) = 1/(2σ²) は記号差 0。
(x₀,p₀,σ,ħ,mk) = ((1,2,3),(0.5,1,2),1,0.1,1) での組み立てた閉形は
[0.7568222453, 1.5136444907, -1.9795332638]、
ħ → 0 の極限との差はちょうど ħ²x₀/(2σ²) = [0.005, 0.01, 0.015]。
密度の橋は点での数値で差 0 (1次元密度の積 = 3次元ガウス密度)。
g(√14,1) = 0.9285961288 (第48段の scipy 値と一致)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):
sym 側の作用素同定 ∫ conj(ψ)·symC ψ = sym 積分表示は、
積分の線形性 (integral_sub) に各 pOpC・LGenC 項の可積分性
(termA〜termD 補題の組立て) が要るため次段以降。
作用素ノルムでの一様な極限も未形式化。
異方的な場合 (σ₀, σ₁, σ₂ が別々) の ⟨r̂⟩ は初等閉形を持たない
(楕円積分的な構造) ため等方的な場合が先。
-/
import CFT.Quantum.Q3WavePacketSymVector
import CFT.Quantum.Q3UnitVectorMean3D
import CFT.Quantum.Q3LRLRadialUnit

open Real
open MeasureTheory
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### 単位ベクトルと密度の橋 -/

/-- dot3 x x = ∑ j, (x j)^2 -/
theorem q3_dot3_eq_sum (x : Fin 3 → ℝ) :
    dot3 x x = ∑ j, (x j) ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [dot3]
  ring

/-- radUnit x j = x j / √(∑ i, (x i)^2) -/
theorem q3_radUnit_eq (x : Fin 3 → ℝ) (j : Fin 3) :
    radUnit x j = x j / Real.sqrt (∑ i, (x i) ^ 2) := by
  rw [radUnit, radR, q3_dot3_eq_sum]

/-- 等方的な場合の密度の橋: (x j/|x|)·|ψ₃|² = q3UnitVecIntegrand -/
theorem q3_unitVec_density {σ : ℝ} (hσ : 0 < σ) (x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    (x j / Real.sqrt (∑ i, (x i) ^ 2))
        * Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
      = q3UnitVecIntegrand σ x₀ j x := by
  have hpos : (0 : ℝ) ≤ 2 * Real.pi * σ ^ 2 := by positivity
  have h1 : ∀ i : Fin 3, Complex.normSq (q3Psi σ (x₀ i) (p₀ i) hbar (x i))
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(x i - x₀ i) ^ 2 / (2 * σ ^ 2)) :=
    fun i => q3_psi_density σ (x₀ i) (p₀ i) hbar (ne_of_gt hσ) (x i)
  have hprod : (∏ i, Complex.normSq (q3Psi σ (x₀ i) (p₀ i) hbar (x i)))
      = (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) *
        Real.exp (-(∑ i, (x i - x₀ i) ^ 2) / (2 * σ ^ 2)) := by
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 1
    · have hexp : (-1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = -3 / 2 := by norm_num
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos, hexp]
    · congr 1
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [q3_psi3_density, hprod]
  unfold q3UnitVecIntegrand
  ring

/-- ⟨r̂_j⟩ は波束の期待値: ∫ conj(ψ)·(r̂_j ψ) = ↑(∫ q3UnitVecIntegrand) -/
theorem q3_rhat_expectation {σ : ℝ} (hσ : 0 < σ) (x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
        (((radUnit x j : ℝ) : ℂ) * q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
      = ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ j x : ℝ) : ℂ) := by
  have hconj : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
        * q3Psi3 (fun _ => σ) x₀ p₀ hbar x
      = ((Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) : ℝ) : ℂ) := by
    intro x
    rw [mul_comm, Complex.mul_conj]
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
        (((radUnit x j : ℝ) : ℂ) * q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
      = ((radUnit x j * Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) : ℝ) : ℂ) := by
    intro x
    calc starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
            (((radUnit x j : ℝ) : ℂ) * q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
        = ((radUnit x j : ℝ) : ℂ) * (starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
            q3Psi3 (fun _ => σ) x₀ p₀ hbar x) := by ring
      _ = ((radUnit x j : ℝ) : ℂ) *
            ((Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) : ℝ) : ℂ) := by
          rw [hconj x]
      _ = ((radUnit x j * Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) : ℝ) : ℂ) := by
          push_cast
          ring
  have hof : (∫ x : Fin 3 → ℝ, ((radUnit x j
        * Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((∫ x : Fin 3 → ℝ, radUnit x j
          * Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) : ℝ) : ℂ) :=
    integral_ofReal
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint), hof]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    show radUnit x j * Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
      = q3UnitVecIntegrand σ x₀ j x
    rw [q3_radUnit_eq, q3_unitVec_density hσ x₀ p₀ hbar j x]))

/-! ### ⟨A'⟩ の等方閉形 -/

/-- ⟨A'⟩ の等方閉形: ⟨sym⟩ の等方閉形から mk·⟨r̂⟩ の閉形を引いたもの -/
noncomputable def q3AprimaClosed (σ : ℝ) (x₀ p₀ : Fin 3 → ℝ) (hbar m k a : ℝ) :
    Fin 3 → ℂ :=
  ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
        + hbar ^ 2 * x₀ 0 / (2 * σ ^ 2) : ℝ) : ℂ)
      - ((m * k : ℝ) : ℂ) * (((x₀ 0 / a) * q3UnitG a σ : ℝ) : ℂ),
    ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
        + hbar ^ 2 * x₀ 1 / (2 * σ ^ 2) : ℝ) : ℂ)
      - ((m * k : ℝ) : ℂ) * (((x₀ 1 / a) * q3UnitG a σ : ℝ) : ℂ),
    ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
        + hbar ^ 2 * x₀ 2 / (2 * σ ^ 2) : ℝ) : ℂ)
      - ((m * k : ℝ) : ℂ) * (((x₀ 2 / a) * q3UnitG a σ : ℝ) : ℂ) ]

/-- 主定理: ⟨A'⟩ = ⟨sym⟩ - mk⟨r̂⟩ の等方閉形 (ベクトル形) -/
theorem q3_aprima_isotropic {σ : ℝ} (hσ : 0 < σ) (x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hh : hbar ≠ 0) (m k a : ℝ) (ha : 0 < a)
    (hx₀ : Real.sqrt (∑ i, (x₀ i) ^ 2) = a) :
    ![ ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 0 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 1 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 2 x : ℝ) : ℂ) ]
      = q3AprimaClosed σ x₀ p₀ hbar m k a := by
  have hhalf : (1 : ℝ) / (4 * σ ^ 2) + 1 / (4 * σ ^ 2) = 1 / (2 * σ ^ 2) := by
    field_simp
    ring
  have hunit : ∀ i : Fin 3, (∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ i x : ℝ)
      = (x₀ i / a) * q3UnitG a σ := fun i => q3_unitVec_isotropic ha hσ x₀ hx₀ i
  -- 成分ごとの等式 (ベクトルへの適用は `exact` の defeq 照合で閉じる。
  -- `simp only [Matrix.cons_val_zero, …]` は `⟨0, ⋯⟩` 形の添字を簡約しない
  -- ため、成分の等式を先に補題として用意する。第41段と同じ型の証明。)
  have h0 : ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 0 x : ℝ) : ℂ)
      = ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 0 / (2 * σ ^ 2) : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * (((x₀ 0 / a) * q3UnitG a σ : ℝ) : ℂ) := by
    rw [q3_psi3_sym0_expectation (fun _ => σ) x₀ p₀ hbar (fun _ => hσ) hh, hunit 0,
      hhalf]
    push_cast
    ring
  have h1 : ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 1 x : ℝ) : ℂ)
      = ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 1 / (2 * σ ^ 2) : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * (((x₀ 1 / a) * q3UnitG a σ : ℝ) : ℂ) := by
    rw [q3_psi3_sym1_expectation (fun _ => σ) x₀ p₀ hbar (fun _ => hσ) hh, hunit 1,
      hhalf]
    push_cast
    ring
  have h2 : ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 2 x : ℝ) : ℂ)
      = ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + hbar ^ 2 * x₀ 2 / (2 * σ ^ 2) : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * (((x₀ 2 / a) * q3UnitG a σ : ℝ) : ℂ) := by
    rw [q3_psi3_sym2_expectation (fun _ => σ) x₀ p₀ hbar (fun _ => hσ) hh, hunit 2,
      hhalf]
    push_cast
    ring
  funext i
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.tail_cons, Matrix.cons_val_two, q3AprimaClosed]
  · exact h0
  · exact h1
  · exact h2

/-- ħ = 0 での ⟨A'⟩ 閉形: 古典 LRL から mk·g·(x₀/a) を引いた形 -/
theorem q3_aprima_closed_zero {σ : ℝ} (x₀ p₀ : Fin 3 → ℝ) (m k a : ℝ) :
    q3AprimaClosed σ x₀ p₀ 0 m k a
      = ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
            - ((m * k : ℝ) : ℂ) * (((x₀ 0 / a) * q3UnitG a σ : ℝ) : ℂ),
          ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
            - ((m * k : ℝ) : ℂ) * (((x₀ 1 / a) * q3UnitG a σ : ℝ) : ℂ),
          ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ)
            - ((m * k : ℝ) : ℂ) * (((x₀ 2 / a) * q3UnitG a σ : ℝ) : ℂ) ] := by
  simp [q3AprimaClosed]

/-- ⟨A'⟩ → (p₀×L₀) - mk·g(a,σ)·(x₀/a) (ħ → 0): 古典 LRL に量子補正つきでなぞる -/
theorem q3_aprima_isotropic_tendsto (σ : ℝ) (x₀ p₀ : Fin 3 → ℝ) (m k a : ℝ) :
    Tendsto (fun hbar : ℝ => q3AprimaClosed σ x₀ p₀ hbar m k a) (𝓝 0)
      (𝓝 ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
            - ((m * k : ℝ) : ℂ) * (((x₀ 0 / a) * q3UnitG a σ : ℝ) : ℂ),
          ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
            - ((m * k : ℝ) : ℂ) * (((x₀ 1 / a) * q3UnitG a σ : ℝ) : ℂ),
          ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ)
            - ((m * k : ℝ) : ℂ) * (((x₀ 2 / a) * q3UnitG a σ : ℝ) : ℂ) ]) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.tail_cons, Matrix.cons_val_two, q3AprimaClosed]
  · have hcont : Continuous (fun hbar : ℝ =>
        ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 0 / (2 * σ ^ 2) : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * (((x₀ 0 / a) * q3UnitG a σ : ℝ) : ℂ)) := by
      apply Continuous.sub
      · exact Complex.continuous_ofReal.comp
          (continuous_const.add (((continuous_pow 2).mul continuous_const).mul continuous_const))
      · exact continuous_const
    have h := hcont.tendsto (0 : ℝ)
    simpa using h
  · have hcont : Continuous (fun hbar : ℝ =>
        ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 1 / (2 * σ ^ 2) : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * (((x₀ 1 / a) * q3UnitG a σ : ℝ) : ℂ)) := by
      apply Continuous.sub
      · exact Complex.continuous_ofReal.comp
          (continuous_const.add (((continuous_pow 2).mul continuous_const).mul continuous_const))
      · exact continuous_const
    have h := hcont.tendsto (0 : ℝ)
    simpa using h
  · have hcont : Continuous (fun hbar : ℝ =>
        ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + hbar ^ 2 * x₀ 2 / (2 * σ ^ 2) : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * (((x₀ 2 / a) * q3UnitG a σ : ℝ) : ℂ)) := by
      apply Continuous.sub
      · exact Complex.continuous_ofReal.comp
          (continuous_const.add (((continuous_pow 2).mul continuous_const).mul continuous_const))
      · exact continuous_const
    have h := hcont.tendsto (0 : ℝ)
    simpa using h

/-- 波束上の ⟨A'⟩ の組立て: 等方閉形と ħ → 0 の古典極限 -/
theorem q3_wavepacket3_aprima_all {σ : ℝ} (hσ : 0 < σ) (x₀ p₀ : Fin 3 → ℝ)
    (hbar : ℝ) (hh : hbar ≠ 0) (m k a : ℝ) (ha : 0 < a)
    (hx₀ : Real.sqrt (∑ i, (x₀ i) ^ 2) = a) :
    ![ ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 0 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 1 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 2 x : ℝ) : ℂ) ]
      = q3AprimaClosed σ x₀ p₀ hbar m k a
      ∧ Tendsto (fun h : ℝ => q3AprimaClosed σ x₀ p₀ h m k a) (𝓝 0)
        (𝓝 ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
              - ((m * k : ℝ) : ℂ) * (((x₀ 0 / a) * q3UnitG a σ : ℝ) : ℂ),
            ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
              - ((m * k : ℝ) : ℂ) * (((x₀ 1 / a) * q3UnitG a σ : ℝ) : ℂ),
            ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ)
              - ((m * k : ℝ) : ℂ) * (((x₀ 2 / a) * q3UnitG a σ : ℝ) : ℂ) ]) :=
  ⟨q3_aprima_isotropic hσ x₀ p₀ hbar hh m k a ha hx₀,
   q3_aprima_isotropic_tendsto σ x₀ p₀ m k a⟩

end CFT.Q3
