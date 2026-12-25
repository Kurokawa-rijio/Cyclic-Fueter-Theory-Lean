import CFT.Quantum.FRWCurvature
import CFT.Quantum.QuantumStressJTZeroModeClassification
import CFT.Foundations.HypothesisType

/-!
# V.7：帽子の上の量子応力と反作用（組立て）

共形結合のスカラー場 n_S 個、質量 0 の Dirac 場 n_D 個、自由なゲージ場 n_V 本（背景の SU(2) に結合しない）。
α = n_S + 11n_D + 62n_V、β = n_S + 6n_D − 18n_V、a_E = α/360。
状態は共形真空：静的な宇宙 ℝ × S³ の正の振動数のモードの真空。
エネルギー密度は、モードの和から断熱展開の 4 次まで（S³ の曲率は 2 次に数える）の積分を引き、時間方向に ε 離して
m → +0、ε → +0 の順に極限を取ったもの（定義）。
-/

open Real Filter Topology

namespace CFT.CapStress

open CFT.ScalarTraceAnomaly CFT.ConformalTrace

/-- α = n_S + 11n_D + 62n_V（定義） -/
def al (nS nD nV : ℕ) : ℝ := nS + 11 * nD + 62 * nV
/-- β = n_S + 6n_D − 18n_V（定義） -/
def be (nS nD nV : ℕ) : ℝ := nS + 6 * nD - 18 * nV

/-- 三種類の場のエネルギー密度の和（ħ をつけたもの、定義） -/
noncomputable def total (hb : ℝ) (nS nD nV : ℕ) (a a1 a2 a3 : ℝ) : ℝ :=
  hb * (nS * rho a a1 a2 a3 + nD * DiracStressCap.rho a a1 a2 a3 + nV * VectorStressCap.rho a a1 a2 a3)

theorem total_eq (hb : ℝ) (nS nD nV : ℕ) {a : ℝ} (h : a ≠ 0) (a1 a2 a3 : ℝ) :
    total hb nS nD nV a a1 a2 a3 = hb * rhoC (al nS nD nV) (be nS nD nV) a a1 a2 a3 := by
  unfold total
  rw [scalar_form h, dirac_form h, vector_form h]
  unfold rhoC al be
  ring

/-- 膨張率と曲率：X = ((a′/a)² + 1)/a²（定義）。帽子では ℓ²/a⁴ -/
noncomputable def X (a a1 : ℝ) : ℝ := ((a1 / a) ^ 2 + 1) / a ^ 2

/-- 反作用の結合定数 γ = (8πG/3)·ħα/(960π²) = ħGa_E/π（定義） -/
noncomputable def gam (hb G : ℝ) (nS nD nV : ℕ) : ℝ := 8 * π * G / 3 * (hb * al nS nD nV / (960 * π ^ 2))

/-- V.7（定理・重）：帽子の上の量子応力と反作用。
    (1) 三つの場の 2π²a⁴ρ は、モードの和から引く項の積分を引いたものの極限である。
    (2) どの a(η) でも、和の ρ は保存則をみたし、跡は T = ħ(β□R − (α/2)E)/(2880π²)。
    (3) 帽子 a = ℓ cos η では ρ = ħ(3a_E/8π²)X²、X = ℓ²/a⁴、a_E = α/360。a⁻⁴ の項（状態の定数）はなく、β（R² の対項の選び方）によらない。
    (4) R² の対項を β の部分が消えるように選んだとき、古典の輻射 3L/(8πGa⁴) を加えた Friedmann 方程式は
        x = a²X について γx² − a²x + L = 0 で、実数解は 4γL ≤ a⁴ のときに限ってある。
    (5) そのとき小さい方の根 x₋ は L/a² < x₋ ≤ 2L/a² をみたす（古典の値 L/a² より大きい） -/
theorem v7_headline :
    (∀ a a1 a2 a3 : ℝ, 0 < a →
      (∃ R : ℝ → ℝ, (∀ ε, 0 < ε → Tendsto (ScalarStressCap.reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
        Tendsto R (𝓝[>] 0) (𝓝 (2 * π ^ 2 * a ^ 4 * rho a a1 a2 a3))) ∧
      (∃ R : ℝ → ℝ, (∀ ε, 0 < ε → Tendsto (DiracStressCap.reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
        Tendsto R (𝓝[>] 0) (𝓝 (2 * π ^ 2 * a ^ 4 * DiracStressCap.rho a a1 a2 a3))) ∧
      (∃ R : ℝ → ℝ, (∀ ε, 0 < ε → Tendsto (VectorStressCap.reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
        Tendsto R (𝓝[>] 0) (𝓝 (2 * π ^ 2 * a ^ 4 * VectorStressCap.rho a a1 a2 a3)))) ∧
    (∀ (hb : ℝ) (nS nD nV : ℕ) (a a1 a2 a3 : ℝ → ℝ) (a4 t : ℝ), (∀ s, HasDerivAt a (a1 s) s) → (∀ s, HasDerivAt a1 (a2 s) s) →
      (∀ s, HasDerivAt a2 (a3 s) s) → HasDerivAt a3 a4 t → (∀ s, a s ≠ 0) →
      HasDerivAt (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
        (-(a1 t / a t) * (4 * total hb nS nD nV (a t) (a1 t) (a2 t) (a3 t)
          + hb * (be nS nD nV * boxR (a t) (a1 t) (a2 t) (a3 t) a4 - al nS nD nV / 2 * GB (a t) (a1 t) (a2 t)) / (2880 * π ^ 2))) t) ∧
    (∀ (hb : ℝ) (nS nD nV : ℕ) (l η : ℝ), 0 < l → 0 < cos η →
      total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
          = hb * (3 * (al nS nD nV / 360) / (8 * π ^ 2)) * (l ^ 2 / (l * cos η) ^ 4) ^ 2 ∧
        X (l * cos η) (-(l * sin η)) = l ^ 2 / (l * cos η) ^ 4 ∧
        ∀ β' : ℝ, total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
            + β' * rhoB (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
          = total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)) ∧
    (∀ (hb G L : ℝ) (nS nD nV : ℕ), 0 < hb → 0 < G → 0 < L → 0 < nS + nD + nV →
      0 < gam hb G nS nD nV ∧ gam hb G nS nD nV = hb * G * (al nS nD nV / 360) / π ∧
      (∀ a a1 a2 a3 : ℝ, a ≠ 0 →
        (X a a1 = 8 * π * G / 3 * (3 * L / (8 * π * G * a ^ 4)
            + (total hb nS nD nV a a1 a2 a3 - hb * be nS nD nV * rhoB a a1 a2 a3 / (2880 * π ^ 2)))
          ↔ gam hb G nS nD nV * (a ^ 2 * X a a1) ^ 2 - a ^ 2 * (a ^ 2 * X a a1) + L = 0)) ∧
      ∀ a : ℝ, a ≠ 0 →
        ((∃ x : ℝ, gam hb G nS nD nV * x ^ 2 - a ^ 2 * x + L = 0) ↔ 4 * gam hb G nS nD nV * L ≤ (a ^ 2) ^ 2) ∧
        (4 * gam hb G nS nD nV * L ≤ (a ^ 2) ^ 2 →
          ∃ x : ℝ, gam hb G nS nD nV * x ^ 2 - a ^ 2 * x + L = 0 ∧ L / a ^ 2 < x ∧ x ≤ 2 * L / a ^ 2)) := by
  have hp := pi_ne_zero
  have key : ∀ (c a : ℝ), 0 < a → 2 * π ^ 2 * a ^ 4 * (c / (2 * π ^ 2 * a ^ 4)) = c := fun c a ha =>
    mul_div_cancel₀ c (by positivity)
  refine ⟨fun a a1 a2 a3 ha => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold rho; rw [key _ _ ha]; exact ScalarStressCap.scalar_energy ha
  · unfold DiracStressCap.rho; rw [key _ _ ha]; exact DiracStressCap.dirac_energy ha
  · unfold VectorStressCap.rho; rw [key _ _ ha]; exact VectorStressCap.vector_energy ha
  · intro hb nS nD nV a a1 a2 a3 a4 t h h1 h2 h3 h0
    have e : (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
        = fun s => hb * rhoC (al nS nD nV) (be nS nD nV) (a s) (a1 s) (a2 s) (a3 s) :=
      funext fun s => total_eq hb nS nD nV (h0 s) _ _ _
    rw [e]
    refine ((conserved (al nS nD nV) (be nS nD nV) h h1 h2 h3 h0).const_mul hb).congr_deriv ?_
    rw [total_eq hb nS nD nV (h0 t)]
    unfold ConformalTrace.TC
    ring
  · intro hb nS nD nV l η hl hc
    have hB := (cap_scheme_free 0 l η).1
    refine ⟨?_, ?_, fun β' => by rw [hB, mul_zero, add_zero]⟩
    · rw [total_eq hb nS nD nV (mul_pos hl hc).ne', cap_rho _ _ hl hc]
      ring
    · have h2 := sin_sq_add_cos_sq η
      unfold X
      field_simp
      linear_combination (l ^ 6 * cos η ^ 4) * h2
  · intro hb G L nS nD nV hhb hG hL hn
    have hal : 0 < al nS nD nV := by
      unfold al
      have h1 : (1 : ℝ) ≤ (nS : ℝ) + nD + nV := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ nD := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ nV := Nat.cast_nonneg _
      linarith
    have hg : 0 < gam hb G nS nD nV := by unfold gam; positivity
    refine ⟨hg, ?_, ?_, ?_⟩
    · unfold gam; field_simp; ring
    · intro a a1 a2 a3 ha
      have e : total hb nS nD nV a a1 a2 a3 - hb * be nS nD nV * rhoB a a1 a2 a3 / (2880 * π ^ 2)
          = hb * al nS nD nV / (960 * π ^ 2) * X a a1 ^ 2 := by
        rw [total_eq hb nS nD nV ha]; unfold rhoC X; ring
      rw [e]
      have e2 : 8 * π * G / 3 * (3 * L / (8 * π * G * a ^ 4) + hb * al nS nD nV / (960 * π ^ 2) * X a a1 ^ 2)
          = L / a ^ 4 + gam hb G nS nD nV * X a a1 ^ 2 := by
        have : 8 * π * G / 3 * (3 * L / (8 * π * G * a ^ 4)) = L / a ^ 4 := by field_simp; ring
        rw [mul_add, this]; unfold gam; ring
      rw [e2]
      generalize X a a1 = x
      generalize gam hb G nS nD nV = γ
      have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
      have hd : L / a ^ 4 * a ^ 4 = L := div_mul_cancel₀ L ha4
      constructor
      · intro h
        linear_combination (-(a ^ 4)) * h - hd
      · intro h
        have : (x - (L / a ^ 4 + γ * x ^ 2)) * a ^ 4 = 0 := by linear_combination (-1) * h - hd
        have := (mul_eq_zero.mp this).resolve_right ha4
        linarith
    · intro a ha
      refine ⟨(QuantumStressJTZeroMode.v7_backreaction_threshold _ L a hg).1, fun hb' => ?_⟩
      obtain ⟨r1, -, -, -, -, r2, r3, -⟩ := QuantumStressJTZeroMode.v7_backreaction_roots _ L a hg hL ha hb'
      exact ⟨_, r1, r2, r3⟩

end CFT.CapStress
