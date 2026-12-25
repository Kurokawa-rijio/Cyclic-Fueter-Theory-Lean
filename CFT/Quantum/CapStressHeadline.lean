import CFT.Quantum.FRWCurvature
import CFT.Quantum.QuantumStressJTZeroModeClassification
import CFT.Foundations.HypothesisType

/-!
# V.7：帽子の上の量子応力と反作用（組立て）

共形結合のスカラー場 n_S 個、質量 0 の Dirac 場 n_D 個、自由なゲージ場 n_V 本（背景の SU(2) に結合しない）。
α = n_S + 11n_D + 62n_V、β = n_S + 6n_D − 18n_V、a_E = α/360。
状態は共形真空：静的な宇宙 ℝ × S³ の正の振動数のモードの真空。
エネルギー密度は、モードの和から断熱展開の 4 次まで（S³ の曲率は 2 次に数える）の積分を引き、時間方向に ε 離して
m → +0、ε → +0 の順に極限を取ったもの（定義。和は質量 0 の値、引く項は質量 m の値なので、m → +0 を先に取る）。
ゲージ場は、質量 m のベクトル場から最小結合のスカラー場 1 個を引いて m → +0 としたもの（定義）：モードの和では、横波と、
縦波 − スカラーのうち κ² = n² − 1 ≠ 0 のモードの組は、m → 0 で打ち消し合うものとして 0 とする（定義。一つのモードのエネルギーの式が
m → 0 で一致することは `goldstone`）。引く積分は両方とも重み n² で取る。スカラーだけにある κ = 0 のモードは、縦波に相手がないので除く（定義）。
圧力はモードから計算せず、保存則から決める。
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

/-- 定理（中）：縦波は m → 0 で最小結合のスカラー場になる。縦波のエネルギー ½Z²(β′² + Ω²β²)、Z² = κ²m²a²/Ω²、Ω² = κ² + m²a² は、
    β = φ/m と書くと（φ、φ′ は m によらない）、一つのモードごとに m → 0 で最小結合のスカラー場のエネルギー ½a²(φ′² + κ²φ²) に等しくなる（κ ≠ 0） -/
theorem goldstone {κ : ℝ} (hκ : κ ≠ 0) (a φ φ1 : ℝ) :
    Tendsto (fun m : ℝ => 1 / 2 * (κ ^ 2 * (m * a) ^ 2 / (κ ^ 2 + (m * a) ^ 2)) * ((φ1 / m) ^ 2 + (κ ^ 2 + (m * a) ^ 2) * (φ / m) ^ 2))
      (𝓝[≠] 0) (𝓝 (1 / 2 * a ^ 2 * (φ1 ^ 2 + κ ^ 2 * φ ^ 2))) := by
  have hk : 0 < κ ^ 2 := by positivity
  have hd : ∀ m : ℝ, κ ^ 2 + (m * a) ^ 2 ≠ 0 := fun m => by positivity
  have hc : Continuous fun m : ℝ => 1 / 2 * (κ ^ 2 * a ^ 2 / (κ ^ 2 + (m * a) ^ 2)) * (φ1 ^ 2 + (κ ^ 2 + (m * a) ^ 2) * φ ^ 2) := by
    refine (continuous_const.mul (continuous_const.div (by fun_prop) hd)).mul (by fun_prop)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have e : 1 / 2 * (κ ^ 2 * a ^ 2 / (κ ^ 2 + ((0 : ℝ) * a) ^ 2)) * (φ1 ^ 2 + (κ ^ 2 + ((0 : ℝ) * a) ^ 2) * φ ^ 2)
      = 1 / 2 * a ^ 2 * (φ1 ^ 2 + κ ^ 2 * φ ^ 2) := by
    have := hk.ne'
    rw [zero_mul, zero_pow two_ne_zero, add_zero, mul_div_cancel_left₀ _ this]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm : m ≠ 0 := hm
  have := hd m
  field_simp
  ring

/-- 定理（易）：二次方程式の根のうち、小さい方の式で書いた根はどの根以下 -/
theorem small_le {γ A L y : ℝ} (hγ : 0 < γ) (hb : 4 * γ * L ≤ A ^ 2) (hy : γ * y ^ 2 - A * y + L = 0) :
    (A - √(A ^ 2 - 4 * γ * L)) / (2 * γ) ≤ y := by
  rw [div_le_iff₀ (by positivity)]
  have h0 := Real.sqrt_nonneg (A ^ 2 - 4 * γ * L)
  have h2 := Real.sq_sqrt (show 0 ≤ A ^ 2 - 4 * γ * L by linarith)
  have h3 : (2 * γ * y - A) ^ 2 = √(A ^ 2 - 4 * γ * L) ^ 2 := by rw [h2]; linear_combination (4 * γ) * hy
  have h4 := abs_le_of_sq_le_sq' h3.le h0
  linarith [h4.1]

/-- V.7（定理・重）：帽子の上の量子応力と反作用。
    (1) 三つの場の 2π²a⁴ρ は、モードの和から引く項の積分を引いたものの極限である。
    (2) どの a(η) でも、和の ρ は保存則をみたし、跡は T = ħ(β□R − (α/2)E)/(2880π²)。
    (3) 帽子 a = ℓ cos η では ρ = ħ(3a_E/8π²)X²、X = ℓ²/a⁴、a_E = α/360。a⁻⁴ の項（状態の定数）はなく、β（R² の対項の選び方）によらない。
    (4) R² の対項を β の部分が消えるように選んだとき、古典の輻射 3L/(8πGa⁴) を加えた Friedmann 方程式は
        x = a²X = (a′/a)² + 1 についての二次方程式 γx² − a²x + L = 0 で、x の実数解は 4γL ≤ a⁴ のときに限ってある。
    (5) そのとき小さい方の根 x₋ は L/a² < x₋ ≤ 2L/a² をみたす（古典の値 L/a² より大きい）。
    (6) a′ が実数（x ≥ 1）で γx² ≤ L（小さい方の根の枝）なら a² ≤ L + γ：(L + γ − a²)x = (x − 1)(L − γx)。
        γ ≤ L のとき、a² = L + γ は x = 1（a′ = 0）でこの枝の上にあるので、最大の a² は古典の値 L から γ だけ増える。
    (2) の跡は、保存則を課すとただ一つに決まる（a′ ≠ 0） -/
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
          + hb * (be nS nD nV * boxR (a t) (a1 t) (a2 t) (a3 t) a4 - al nS nD nV / 2 * GB (a t) (a1 t) (a2 t)) / (2880 * π ^ 2))) t ∧
      ∀ τ : ℝ, a1 t ≠ 0 → HasDerivAt (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
          (-(a1 t / a t) * (4 * total hb nS nD nV (a t) (a1 t) (a2 t) (a3 t) + τ)) t →
        τ = hb * (be nS nD nV * boxR (a t) (a1 t) (a2 t) (a3 t) a4 - al nS nD nV / 2 * GB (a t) (a1 t) (a2 t)) / (2880 * π ^ 2)) ∧
    (∀ (hb : ℝ) (nS nD nV : ℕ) (l η : ℝ), 0 < l → 0 < cos η →
      total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
          = hb * (3 * (al nS nD nV / 360) / (8 * π ^ 2)) * (l ^ 2 / (l * cos η) ^ 4) ^ 2 ∧
        X (l * cos η) (-(l * sin η)) = l ^ 2 / (l * cos η) ^ 4 ∧
        ∀ β' : ℝ, total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
            + β' * rhoB (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
          = total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)) ∧
    (∀ (hb G L : ℝ) (nS nD nV : ℕ), 0 < hb → 0 < G → 0 < L → 0 < nS + nD + nV →
      0 < gam hb G nS nD nV ∧ gam hb G nS nD nV = hb * G * (al nS nD nV / 360) / π ∧
      (gam hb G nS nD nV ≤ L → gam hb G nS nD nV * 1 ^ 2 - (L + gam hb G nS nD nV) * 1 + L = 0 ∧ gam hb G nS nD nV * 1 ^ 2 ≤ L) ∧
      (∀ a a1 a2 a3 : ℝ, a ≠ 0 →
        (X a a1 = 8 * π * G / 3 * (3 * L / (8 * π * G * a ^ 4)
            + (total hb nS nD nV a a1 a2 a3 - hb * be nS nD nV * rhoB a a1 a2 a3 / (2880 * π ^ 2)))
          ↔ gam hb G nS nD nV * (a ^ 2 * X a a1) ^ 2 - a ^ 2 * (a ^ 2 * X a a1) + L = 0)) ∧
      ∀ a : ℝ, a ≠ 0 →
        ((∃ x : ℝ, gam hb G nS nD nV * x ^ 2 - a ^ 2 * x + L = 0) ↔ 4 * gam hb G nS nD nV * L ≤ (a ^ 2) ^ 2) ∧
        (4 * gam hb G nS nD nV * L ≤ (a ^ 2) ^ 2 →
          ∃ x : ℝ, gam hb G nS nD nV * x ^ 2 - a ^ 2 * x + L = 0 ∧ L / a ^ 2 < x ∧ x ≤ 2 * L / a ^ 2 ∧
              ∀ y : ℝ, gam hb G nS nD nV * y ^ 2 - a ^ 2 * y + L = 0 → x ≤ y) ∧
        ∀ x : ℝ, gam hb G nS nD nV * x ^ 2 - a ^ 2 * x + L = 0 →
          (L + gam hb G nS nD nV - a ^ 2) * x = (x - 1) * (L - gam hb G nS nD nV * x) ∧
          (1 ≤ x → gam hb G nS nD nV * x ^ 2 ≤ L → a ^ 2 ≤ L + gam hb G nS nD nV)) := by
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
    have k : HasDerivAt (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
        (-(a1 t / a t) * (4 * total hb nS nD nV (a t) (a1 t) (a2 t) (a3 t)
          + hb * (be nS nD nV * boxR (a t) (a1 t) (a2 t) (a3 t) a4 - al nS nD nV / 2 * GB (a t) (a1 t) (a2 t)) / (2880 * π ^ 2))) t := by
      rw [e]
      refine ((conserved (al nS nD nV) (be nS nD nV) h h1 h2 h3 h0).const_mul hb).congr_deriv ?_
      rw [total_eq hb nS nD nV (h0 t)]
      unfold ConformalTrace.TC
      ring
    refine ⟨k, fun τ hd hτ => ?_⟩
    have hq := mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hd (h0 t))) (hτ.unique k)
    linarith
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
    refine ⟨hg, ?_, fun hl => ⟨by ring, by linarith⟩, ?_, ?_⟩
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
      refine ⟨(QuantumStressJTZeroMode.v7_backreaction_threshold _ L a hg).1, fun hb' => ?_, fun x hx => ?_⟩
      · obtain ⟨r1, -, -, -, -, r2, r3, -⟩ := QuantumStressJTZeroMode.v7_backreaction_roots _ L a hg hL ha hb'
        exact ⟨_, r1, r2, r3, fun y hy => small_le hg hb' hy⟩
      · have hf : (L + gam hb G nS nD nV - a ^ 2) * x = (x - 1) * (L - gam hb G nS nD nV * x) := by linear_combination hx
        refine ⟨hf, fun h1 h2 => ?_⟩
        have h3 : 0 ≤ (x - 1) * (L - gam hb G nS nD nV * x) :=
          mul_nonneg (by linarith) (by nlinarith [mul_nonneg hg.le (mul_nonneg (by linarith : (0 : ℝ) ≤ x) (sub_nonneg.mpr h1))])
        rw [← hf] at h3
        have := nonneg_of_mul_nonneg_left h3 (by linarith)
        linarith

end CFT.CapStress
