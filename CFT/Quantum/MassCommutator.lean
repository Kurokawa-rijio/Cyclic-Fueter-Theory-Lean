/-
  XV.13 の部品：別々の点の質量の交換子を計算するための、代数の補題。

  格子で、点 y₁ の左のエネルギーを X_a（先端 a から y₁ まで。最後の辺は φ(y₁) を含む）、y₁ から y₂ までを Z とする。
  1. `junction_ccr`：正準交換関係 [φ₁, p₁] = iħ、[φ₀, p₁] = 0 だけから、[(φ₁ − φ₀)²/2η, p₁²/2η] = iħ·θ、
     θ = ½{(φ₁ − φ₀)/η, p₁/η}（任意の環。有界性は使わない）
  2. `exp_mul_sub`：e^A B − B e^A = ∫₀¹ e^{(1−s)A}[A, B]e^{sA} ds（Banach 代数）
  3. `exp_split`：e^A e^B − e^{A+B} = ∫₀¹ e^{(1−s)(A+B)}(e^{sA}B − B e^{sA})e^{sB} ds
  4. `commutator_core`：μ₁ = Σ_a E_a S_a E_a、K = e^{−Z/2} が S_a と交換するとき、μ₂ = Σ_a (E_aK + D_a) S_a (K E_a + D′_a) について
     [μ₁, μ₂] = [μ₁, K]μ₁K + Kμ₁[μ₁, K] + [μ₁, 残り]。残りは D, D′ を含む項だけ
  5. `commute_zero`：X_a と Z が交換すれば（[X, Z] = 0）、[μ₁, μ₂] = 0

  読み方（文章）：1〜5 を合わせると、格子では交換子は継ぎ目の [X, Z] = iħθ(y₁) からだけ出る。
  ただし、交換子を θ の積分で書いた式そのものは、ここでは定理にしていない。`commutator_core` の D, D′ は任意で、[X, Z] とは結びつけていない。
  μ₂ は先端が y₁ より左の項だけで、[S_a, Z] = 0 を仮定する（`commute_zero` も同じ）。
  断り：2〜5 は有界な作用素（Banach 代数）と環の恒等式。正準交換関係をみたす φ, p は有界でないので、1 と 2〜5 を直接つなぐことはできない。
  X, Z ≥ 0 の半群での同じ式、連続の極限、くりこみは、ここでは証明していない。
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.NoncommRing

namespace CFT.MassCommutator

open NormedSpace MeasureTheory

/-! ### 継ぎ目の交換関係 -/

/-- 継ぎ目：[(φ₁ − φ₀)²/2η, p₁²/2η] = iħ·½{(φ₁ − φ₀)/η, p₁/η} -/
theorem junction_ccr {R : Type*} [Ring R] [Algebra ℂ R] (φ₀ φ₁ p : R) (hb η : ℂ)
    (h1 : φ₁ * p - p * φ₁ = (Complex.I * hb) • (1 : R)) (h0 : φ₀ * p = p * φ₀) :
    ((1 / (2 * η)) • ((φ₁ - φ₀) * (φ₁ - φ₀))) * ((1 / (2 * η)) • (p * p)) - ((1 / (2 * η)) • (p * p)) * ((1 / (2 * η)) • ((φ₁ - φ₀) * (φ₁ - φ₀)))
      = (Complex.I * hb) • ((1 / 2 : ℂ) • (((1 / η) • (φ₁ - φ₀)) * ((1 / η) • p) + ((1 / η) • p) * ((1 / η) • (φ₁ - φ₀)))) := by
  set d := φ₁ - φ₀ with hd
  have h : d * p = p * d + (Complex.I * hb) • (1 : R) := by
    rw [hd, sub_mul, mul_sub, h0, ← h1]; abel
  have e1 : d * d * (p * p) - p * p * (d * d) = (2 * (Complex.I * hb)) • (d * p + p * d) := by
    have a1 : d * (p * p) = p * p * d + (2 * (Complex.I * hb)) • p := by
      rw [← mul_assoc, h, add_mul, mul_assoc, h, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← mul_assoc, two_mul, add_smul]
      abel
    rw [mul_assoc, a1, mul_add, ← mul_assoc, ← mul_assoc, mul_assoc (d * p) p d]
    have a2 : d * p * (p * d) = d * (p * p) * d := by noncomm_ring
    rw [a2, a1, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    have a3 : p * p * d * d = p * p * (d * d) := by noncomm_ring
    rw [a3]
    abel
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, e1, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-! ### Duhamel の公式 -/

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_cont (A : 𝔸) : Continuous fun s : ℝ => exp ℝ (s • A) :=
  (exp_continuous (𝕂 := ℝ) (𝔸 := 𝔸)).comp (continuous_id.smul continuous_const)

theorem exp_rev (A : 𝔸) (s : ℝ) : HasDerivAt (fun s : ℝ => exp ℝ ((1 - s) • A)) (-(exp ℝ ((1 - s) • A) * A)) s := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (1 - s)).scomp s ((hasDerivAt_id s).const_sub 1)
  simpa using h

/-- e^A B − B e^A = ∫₀¹ e^{(1−s)A}(A B − B A)e^{sA} ds -/
theorem exp_mul_sub (A B : 𝔸) :
    exp ℝ A * B - B * exp ℝ A = ∫ s in (0 : ℝ)..1, exp ℝ ((1 - s) • A) * (A * B - B * A) * exp ℝ (s • A) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => -(exp ℝ ((1 - s) • A) * B * exp ℝ (s • A)))
      (exp ℝ ((1 - s) • A) * (A * B - B * A) * exp ℝ (s • A)) s := fun s _ => by
    have h := (((exp_rev A s).mul_const B).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s)).neg
    refine h.congr_deriv ?_
    noncomm_ring
  have hc : Continuous fun s : ℝ => exp ℝ ((1 - s) • A) * (A * B - B * A) * exp ℝ (s • A) :=
    (((exp_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont A)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  simp
  abel

/-- e^A e^B − e^{A+B} = ∫₀¹ e^{(1−s)(A+B)}(e^{sA}B − B e^{sA})e^{sB} ds -/
theorem exp_split (A B : 𝔸) :
    exp ℝ A * exp ℝ B - exp ℝ (A + B)
      = ∫ s in (0 : ℝ)..1, exp ℝ ((1 - s) • (A + B)) * (exp ℝ (s • A) * B - B * exp ℝ (s • A)) * exp ℝ (s • B) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => exp ℝ ((1 - s) • (A + B)) * (exp ℝ (s • A) * exp ℝ (s • B)))
      (exp ℝ ((1 - s) • (A + B)) * (exp ℝ (s • A) * B - B * exp ℝ (s • A)) * exp ℝ (s • B)) s := fun s _ => by
    have h := (exp_rev (A + B) s).mul ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s))
    refine h.congr_deriv ?_
    noncomm_ring
  have hc : Continuous fun s : ℝ => exp ℝ ((1 - s) • (A + B)) * (exp ℝ (s • A) * B - B * exp ℝ (s • A)) * exp ℝ (s • B) :=
    (((exp_cont (A + B)).comp (continuous_const.sub continuous_id)).mul
      (((exp_cont A).mul continuous_const).sub (continuous_const.mul (exp_cont A)))).mul (exp_cont B)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  simp

/-! ### 質量の交換子 -/

/-- 交換子は、[μ₁, K] と、E_aK と e^{−(X_a+Z)/2} の差 D, D′ からだけ出る -/
theorem commutator_core {R ι : Type*} [Ring R] (T : Finset ι) (E S D D' : ι → R) (K : R) (hS : ∀ a, S a * K = K * S a) :
    let μ₁ := ∑ a ∈ T, E a * S a * E a
    let μ₂ := ∑ a ∈ T, (K * E a + D a) * S a * (E a * K + D' a)
    let ρ := ∑ a ∈ T, (D a * S a * (E a * K + D' a) + K * E a * S a * D' a)
    μ₁ * μ₂ - μ₂ * μ₁ = (μ₁ * K - K * μ₁) * μ₁ * K + K * μ₁ * (μ₁ * K - K * μ₁) + (μ₁ * ρ - ρ * μ₁) := by
  intro μ₁ μ₂ ρ
  have e : μ₂ = K * μ₁ * K + ρ := by
    simp only [μ₁, μ₂, ρ]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by noncomm_ring
  rw [e]
  noncomm_ring

/-- 継ぎ目の交換子が 0 なら、質量どうしは交換する -/
theorem commute_zero {ι : Type*} (T : Finset ι) (X S : ι → 𝔸) (Z : 𝔸) (hX : ∀ a, Commute (X a) Z) (hS : ∀ a, Commute (S a) Z) :
    Commute (∑ a ∈ T, exp ℝ (X a) * S a * exp ℝ (X a)) (∑ a ∈ T, exp ℝ (X a + Z) * S a * exp ℝ (X a + Z)) := by
  have hK : ∀ a, Commute (exp ℝ (X a)) (exp ℝ Z) := fun a => (hX a).exp ℝ
  have hSK : ∀ a, Commute (S a) (exp ℝ Z) := fun a => (hS a).exp_right ℝ
  have e : ∑ a ∈ T, exp ℝ (X a + Z) * S a * exp ℝ (X a + Z) = (∑ a ∈ T, exp ℝ (X a) * S a * exp ℝ (X a)) * (exp ℝ Z * exp ℝ Z) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [exp_add_of_commute (hX a)]
    calc exp ℝ (X a) * exp ℝ Z * S a * (exp ℝ (X a) * exp ℝ Z)
        = exp ℝ (X a) * (exp ℝ Z * S a) * exp ℝ (X a) * exp ℝ Z := by noncomm_ring
      _ = exp ℝ (X a) * S a * (exp ℝ Z * exp ℝ (X a)) * exp ℝ Z := by rw [← (hSK a).eq]; noncomm_ring
      _ = exp ℝ (X a) * S a * exp ℝ (X a) * (exp ℝ Z * exp ℝ Z) := by rw [← (hK a).eq]; noncomm_ring
  rw [e]
  have hm : Commute (∑ a ∈ T, exp ℝ (X a) * S a * exp ℝ (X a)) (exp ℝ Z) :=
    Finset.sum_induction _ (fun x => Commute x (exp ℝ Z)) (fun _ _ h1 h2 => h1.add_left h2) (Commute.zero_left _)
      fun a _ => ((hK a).mul_left (hSK a)).mul_left (hK a)
  exact (Commute.refl _).mul_right (hm.mul_right hm)

end CFT.MassCommutator
