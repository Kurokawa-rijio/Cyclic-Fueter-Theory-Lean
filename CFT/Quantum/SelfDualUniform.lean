/-
  鍵 K3（XII.3）：自己双対接続 A = Γ + iK で、一様等方な宇宙と帽子を書く。

  計量 g = Ω(η)²(−dη² + dΩ₃²) の四脚 E⁰ = Ω dη、E^a = Ω e^a（e^a は S³ の左不変な枠）をとる。
  * ねじれのない接続はただ一つで、ω^a_0 = (Ω′/Ω) e^a、ω^a_b = −ε_abc e^c（`lc_iff`）。四脚の実際の偏微分から解く。
  * その自己双対の部分は Γ^a = e^a、K^a = ȧ e^a なので A^a = c e^a、c = 1 + iȧ（`sd_connection`）。
    ȧ は固有時 dτ = Ω dη での半径 a = Ω の微分 Ω′/Ω（`proper_time`）。
  * A の曲率は F^a = c′ dη ∧ e^a + ½(c² − 2c) (e × e)^a で、時空の曲率 R = dω + ω ∧ ω の自己双対の部分に等しい
    （`cF_eq`、`sd_curvature`）。c² − 2c = c(c − 2) = −c·c̄ = −|c|²。
  * Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束の左辺は −6|c|²/Ω² = −2G_00（`scalar_eq`）。
    したがって、自己双対の変数でのスカラーの拘束 ⇔ |c|² = (8πG/3)ρa² ⇔ Friedmann の式（`friedmann_iff`）。
  * 帽子 Ω = ℓ cos η では c cos η = e^{−iη}：大きさは |c| = ℓ/a、位相は共形時間 arg c = −η（`cap_phase`）。
    帽子の Yang–Mills 場は、自己双対接続の実部 Γ（`ym_eq_re`）。
  種類：定理。微分はすべて実際の偏微分。外部の定理は使わない。土台は `SelfDualCurvature`。
-/
import CFT.Quantum.SelfDualCurvature
import CFT.Unification.SelfDualPhaseClassification
import CFT.Unification.SelfDualCapAssembly
import Mathlib.Analysis.Complex.RealDeriv

set_option maxHeartbeats 1000000

namespace CFT.SelfDual4

open Real CFT.YMAnsatz CFT.NeckSpin CFT.UniformEYM CFT.DiagonalMetricCurvature CFT.ConformalEinstein

/-! ### 枠を 4 次元の添字で書く -/

/-- dη の成分（定義） -/
def tt : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- 左不変な枠 e^a_μ（定義、e^a_η = 0） -/
noncomputable def eX (μ : Fin 4) (a : Fin 3) (χ θ φ : ℝ) : ℝ :=
  (![0, frame 0 a χ θ φ, frame 1 a χ θ φ, frame 2 a χ θ φ] : Fin 4 → ℝ) μ

/-- 枠の偏微分 ∂_μ e^a_ν（定義。実際の微分であることは `eX_chi` ほか） -/
noncomputable def dX (μ ν : Fin 4) (a : Fin 3) (χ θ φ : ℝ) : ℝ :=
  (![![0, 0, 0, 0],
    ![0, dframe 0 0 a χ θ φ, dframe 0 1 a χ θ φ, dframe 0 2 a χ θ φ],
    ![0, dframe 1 0 a χ θ φ, dframe 1 1 a χ θ φ, dframe 1 2 a χ θ φ],
    ![0, dframe 2 0 a χ θ φ, dframe 2 1 a χ θ φ, dframe 2 2 a χ θ φ]] : Fin 4 → Fin 4 → ℝ) μ ν

theorem eX_chi (ν : Fin 4) (a : Fin 3) (χ θ φ : ℝ) :
    HasDerivAt (fun t => eX ν a t θ φ) (dX 1 ν a χ θ φ) χ := by
  fin_cases ν
  · exact hasDerivAt_const χ (0 : ℝ)
  · exact frame_chi 0 a χ θ φ
  · exact frame_chi 1 a χ θ φ
  · exact frame_chi 2 a χ θ φ

theorem eX_theta (ν : Fin 4) (a : Fin 3) (χ θ φ : ℝ) :
    HasDerivAt (fun t => eX ν a χ t φ) (dX 2 ν a χ θ φ) θ := by
  fin_cases ν
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact frame_theta 0 a χ θ φ
  · exact frame_theta 1 a χ θ φ
  · exact frame_theta 2 a χ θ φ

theorem eX_phi (ν : Fin 4) (a : Fin 3) (χ θ φ : ℝ) :
    HasDerivAt (fun t => eX ν a χ θ t) (dX 3 ν a χ θ φ) φ := by
  fin_cases ν
  · exact hasDerivAt_const φ (0 : ℝ)
  · exact frame_phi 0 a χ θ φ
  · exact frame_phi 1 a χ θ φ
  · exact frame_phi 2 a χ θ φ

/-- Maurer–Cartan：∂_μe_ν − ∂_νe_μ = −2 e_μ × e_ν（4 次元の添字） -/
theorem dX_curl (μ ν : Fin 4) (a : Fin 3) (χ θ φ : ℝ) :
    dX μ ν a χ θ φ - dX ν μ a χ θ φ = -2 * cr (fun b => eX μ b χ θ φ) (fun b => eX ν b χ θ φ) a := by
  fin_cases μ <;> fin_cases ν
  · show (0 : ℝ) - 0 = -2 * cr (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => (0 : ℝ)) a
    rw [cr_zero_left]
    ring
  · show (0 : ℝ) - 0 = -2 * cr (fun _ : Fin 3 => (0 : ℝ)) (fun b => frame 0 b χ θ φ) a
    rw [cr_zero_left]
    ring
  · show (0 : ℝ) - 0 = -2 * cr (fun _ : Fin 3 => (0 : ℝ)) (fun b => frame 1 b χ θ φ) a
    rw [cr_zero_left]
    ring
  · show (0 : ℝ) - 0 = -2 * cr (fun _ : Fin 3 => (0 : ℝ)) (fun b => frame 2 b χ θ φ) a
    rw [cr_zero_left]
    ring
  · show (0 : ℝ) - 0 = -2 * cr (fun b => frame 0 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a
    rw [cr_zero_right]
    ring
  · exact frame_curl χ θ φ 0 0 a
  · exact frame_curl χ θ φ 0 1 a
  · exact frame_curl χ θ φ 0 2 a
  · show (0 : ℝ) - 0 = -2 * cr (fun b => frame 1 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a
    rw [cr_zero_right]
    ring
  · exact frame_curl χ θ φ 1 0 a
  · exact frame_curl χ θ φ 1 1 a
  · exact frame_curl χ θ φ 1 2 a
  · show (0 : ℝ) - 0 = -2 * cr (fun b => frame 2 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a
    rw [cr_zero_right]
    ring
  · exact frame_curl χ θ φ 2 0 a
  · exact frame_curl χ θ φ 2 1 a
  · exact frame_curl χ θ φ 2 2 a

theorem tt_succ (i : Fin 3) : tt i.succ = 0 := by fin_cases i <;> rfl

theorem eX_succ (i a : Fin 3) (χ θ φ : ℝ) : eX i.succ a χ θ φ = frame i a χ θ φ := by fin_cases i <;> rfl

/-- 枠の直交性（4 次元の添字） -/
theorem eX_orth (μ ν : Fin 4) (χ θ φ : ℝ) : ∑ a, eX μ a χ θ φ * eX ν a χ θ φ
    = if μ = ν then (![0, 1, sin χ * sin χ, sin χ * sin χ * sin θ * sin θ] : Fin 4 → ℝ) μ else 0 := by
  fin_cases μ <;> fin_cases ν
  · show ∑ a : Fin 3, (0 : ℝ) * (0 : ℝ) = 0
    exact Finset.sum_eq_zero fun a _ => zero_mul _
  · show ∑ a : Fin 3, (0 : ℝ) * frame 0 a χ θ φ = 0
    exact Finset.sum_eq_zero fun a _ => zero_mul _
  · show ∑ a : Fin 3, (0 : ℝ) * frame 1 a χ θ φ = 0
    exact Finset.sum_eq_zero fun a _ => zero_mul _
  · show ∑ a : Fin 3, (0 : ℝ) * frame 2 a χ θ φ = 0
    exact Finset.sum_eq_zero fun a _ => zero_mul _
  · show ∑ a : Fin 3, frame 0 a χ θ φ * (0 : ℝ) = 0
    exact Finset.sum_eq_zero fun a _ => mul_zero _
  · show ∑ a : Fin 3, frame 0 a χ θ φ * frame 0 a χ θ φ = 1
    exact (frame_orth χ θ φ 0 0).trans (if_pos rfl)
  · show ∑ a : Fin 3, frame 0 a χ θ φ * frame 1 a χ θ φ = 0
    exact (frame_orth χ θ φ 0 1).trans (if_neg (by decide))
  · show ∑ a : Fin 3, frame 0 a χ θ φ * frame 2 a χ θ φ = 0
    exact (frame_orth χ θ φ 0 2).trans (if_neg (by decide))
  · show ∑ a : Fin 3, frame 1 a χ θ φ * (0 : ℝ) = 0
    exact Finset.sum_eq_zero fun a _ => mul_zero _
  · show ∑ a : Fin 3, frame 1 a χ θ φ * frame 0 a χ θ φ = 0
    exact (frame_orth χ θ φ 1 0).trans (if_neg (by decide))
  · show ∑ a : Fin 3, frame 1 a χ θ φ * frame 1 a χ θ φ = sin χ * sin χ
    exact (frame_orth χ θ φ 1 1).trans (if_pos rfl)
  · show ∑ a : Fin 3, frame 1 a χ θ φ * frame 2 a χ θ φ = 0
    exact (frame_orth χ θ φ 1 2).trans (if_neg (by decide))
  · show ∑ a : Fin 3, frame 2 a χ θ φ * (0 : ℝ) = 0
    exact Finset.sum_eq_zero fun a _ => mul_zero _
  · show ∑ a : Fin 3, frame 2 a χ θ φ * frame 0 a χ θ φ = 0
    exact (frame_orth χ θ φ 2 0).trans (if_neg (by decide))
  · show ∑ a : Fin 3, frame 2 a χ θ φ * frame 1 a χ θ φ = 0
    exact (frame_orth χ θ φ 2 1).trans (if_neg (by decide))
  · show ∑ a : Fin 3, frame 2 a χ θ φ * frame 2 a χ θ φ = sin χ * sin χ * sin θ * sin θ
    exact (frame_orth χ θ φ 2 2).trans (if_pos rfl)

/-! ### 偏微分 -/

/-- 複素数値の関数の実際の偏微分 ∂_μ（定義） -/
noncomputable def cdd (g : ℝ → ℝ → ℝ → ℝ → ℂ) (η χ θ φ : ℝ) (μ : Fin 4) : ℂ :=
  (![deriv (fun t => g t χ θ φ) η, deriv (fun t => g η t θ φ) χ, deriv (fun t => g η χ t φ) θ,
    deriv (fun t => g η χ θ t) φ] : Fin 4 → ℂ) μ

/-- 補題（中）：∂_μ(g(η) e^a_ν) -/
theorem dd_prod {g : ℝ → ℝ} {g1 η : ℝ} (hg : HasDerivAt g g1 η) (χ θ φ : ℝ) (μ ν : Fin 4) (a : Fin 3) :
    dd (fun η χ θ φ => g η * eX ν a χ θ φ) η χ θ φ μ = g1 * tt μ * eX ν a χ θ φ + g η * dX μ ν a χ θ φ := by
  fin_cases μ
  · show deriv (fun t => g t * eX ν a χ θ φ) η = g1 * 1 * eX ν a χ θ φ + g η * dX 0 ν a χ θ φ
    have z : dX 0 ν a χ θ φ = 0 := by fin_cases ν <;> rfl
    rw [(hg.mul_const _).deriv, z]
    ring
  · show deriv (fun t => g η * eX ν a t θ φ) χ = g1 * 0 * eX ν a χ θ φ + g η * dX 1 ν a χ θ φ
    rw [((eX_chi ν a χ θ φ).const_mul (g η)).deriv]
    ring
  · show deriv (fun t => g η * eX ν a χ t φ) θ = g1 * 0 * eX ν a χ θ φ + g η * dX 2 ν a χ θ φ
    rw [((eX_theta ν a χ θ φ).const_mul (g η)).deriv]
    ring
  · show deriv (fun t => g η * eX ν a χ θ t) φ = g1 * 0 * eX ν a χ θ φ + g η * dX 3 ν a χ θ φ
    rw [((eX_phi ν a χ θ φ).const_mul (g η)).deriv]
    ring

/-- 補題（中）：∂_μ(g(η) e^a_ν)、g は複素数値 -/
theorem cdd_prod {g : ℝ → ℂ} {g1 : ℂ} {η : ℝ} (hg : HasDerivAt g g1 η) (χ θ φ : ℝ) (μ ν : Fin 4) (a : Fin 3) :
    cdd (fun η χ θ φ => g η * ((eX ν a χ θ φ : ℝ) : ℂ)) η χ θ φ μ
      = g1 * ((tt μ * eX ν a χ θ φ : ℝ) : ℂ) + g η * ((dX μ ν a χ θ φ : ℝ) : ℂ) := by
  fin_cases μ
  · show deriv (fun t => g t * ((eX ν a χ θ φ : ℝ) : ℂ)) η
      = g1 * ((1 * eX ν a χ θ φ : ℝ) : ℂ) + g η * ((dX 0 ν a χ θ φ : ℝ) : ℂ)
    have z : dX 0 ν a χ θ φ = 0 := by fin_cases ν <;> rfl
    rw [(hg.mul_const _).deriv, z, one_mul, Complex.ofReal_zero, mul_zero, add_zero]
  · show deriv (fun t => g η * ((eX ν a t θ φ : ℝ) : ℂ)) χ
      = g1 * ((0 * eX ν a χ θ φ : ℝ) : ℂ) + g η * ((dX 1 ν a χ θ φ : ℝ) : ℂ)
    rw [((eX_chi ν a χ θ φ).ofReal_comp.const_mul (g η)).deriv, zero_mul, Complex.ofReal_zero, mul_zero, zero_add]
  · show deriv (fun t => g η * ((eX ν a χ t φ : ℝ) : ℂ)) θ
      = g1 * ((0 * eX ν a χ θ φ : ℝ) : ℂ) + g η * ((dX 2 ν a χ θ φ : ℝ) : ℂ)
    rw [((eX_theta ν a χ θ φ).ofReal_comp.const_mul (g η)).deriv, zero_mul, Complex.ofReal_zero, mul_zero, zero_add]
  · show deriv (fun t => g η * ((eX ν a χ θ t : ℝ) : ℂ)) φ
      = g1 * ((0 * eX ν a χ θ φ : ℝ) : ℂ) + g η * ((dX 3 ν a χ θ φ : ℝ) : ℂ)
    rw [((eX_phi ν a χ θ φ).ofReal_comp.const_mul (g η)).deriv, zero_mul, Complex.ofReal_zero, mul_zero, zero_add]

theorem dd_eX (χ θ φ η : ℝ) (μ ν : Fin 4) (a : Fin 3) :
    dd (fun _ χ θ φ => eX ν a χ θ φ) η χ θ φ μ = dX μ ν a χ θ φ := by
  have h := dd_prod (hasDerivAt_const η (1 : ℝ)) χ θ φ μ ν a
  simp only [one_mul, zero_mul, zero_add] at h
  exact h

theorem dd_neg (g : ℝ → ℝ → ℝ → ℝ → ℝ) (η χ θ φ : ℝ) (μ : Fin 4) :
    dd (fun η χ θ φ => -g η χ θ φ) η χ θ φ μ = -dd g η χ θ φ μ := by
  fin_cases μ
  · exact deriv.neg
  · exact deriv.neg
  · exact deriv.neg
  · exact deriv.neg

theorem dd_zero (η χ θ φ : ℝ) (μ : Fin 4) : dd (fun _ _ _ _ => 0) η χ θ φ μ = 0 := by
  fin_cases μ
  · exact deriv_const η (0 : ℝ)
  · exact deriv_const χ (0 : ℝ)
  · exact deriv_const θ (0 : ℝ)
  · exact deriv_const φ (0 : ℝ)

/-! ### 四脚と、ねじれのない接続 -/

/-- 四脚 E⁰ = Ω dη、E^a = Ω e^a（定義） -/
noncomputable def uE (Om : ℝ → ℝ) (A μ : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  (![Om η * tt μ, Om η * eX μ 0 χ θ φ, Om η * eX μ 1 χ θ φ, Om η * eX μ 2 χ θ φ] : Fin 4 → ℝ) A

/-- 種類：定理。四脚は計量 Ω²(−dη² + dΩ₃²) を与える：Σ_A η_A E^A_μ E^A_ν = g_μν。仮定なし -/
theorem tetrad_metric (Om : ℝ → ℝ) (η χ θ φ : ℝ) (μ ν : Fin 4) :
    ∑ A, eta A * uE Om A μ η χ θ φ * uE Om A ν η χ θ φ
      = diagMetric (sphH (Om η) (Om η) (Om η * sin χ) (sin θ)) μ ν := by
  have h := eX_orth μ ν χ θ φ
  rw [Fin.sum_univ_three] at h
  rw [Fin.sum_univ_four]
  show -1 * (Om η * tt μ) * (Om η * tt ν) + 1 * (Om η * eX μ 0 χ θ φ) * (Om η * eX ν 0 χ θ φ)
    + 1 * (Om η * eX μ 1 χ θ φ) * (Om η * eX ν 1 χ θ φ) + 1 * (Om η * eX μ 2 χ θ φ) * (Om η * eX ν 2 χ θ φ)
    = if μ = ν then sphH (Om η) (Om η) (Om η * sin χ) (sin θ) μ else 0
  by_cases e : μ = ν
  · subst e
    rw [if_pos rfl] at h ⊢
    have t : -(tt μ * tt μ) * Om η ^ 2 + Om η ^ 2 * (![0, 1, sin χ * sin χ, sin χ * sin χ * sin θ * sin θ] : Fin 4 → ℝ) μ
        = sphH (Om η) (Om η) (Om η * sin χ) (sin θ) μ := by
      fin_cases μ
      · show -((1 : ℝ) * 1) * Om η ^ 2 + Om η ^ 2 * 0 = -Om η ^ 2; ring
      · show -((0 : ℝ) * 0) * Om η ^ 2 + Om η ^ 2 * 1 = Om η ^ 2; ring
      · show -((0 : ℝ) * 0) * Om η ^ 2 + Om η ^ 2 * (sin χ * sin χ) = (Om η * sin χ) ^ 2; ring
      · show -((0 : ℝ) * 0) * Om η ^ 2 + Om η ^ 2 * (sin χ * sin χ * sin θ * sin θ) = (Om η * sin χ) ^ 2 * sin θ ^ 2; ring
    linear_combination t + Om η ^ 2 * h
  · rw [if_neg e] at h ⊢
    have t : tt μ * tt ν = 0 := by
      by_cases m : μ = 0
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (fun n : ν = 0 => e (m.trans n.symm))
        rw [tt_succ, mul_zero]
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr m
        rw [tt_succ, zero_mul]
    linear_combination Om η ^ 2 * h - Om η ^ 2 * t

/-- so(3,1) の元の表（定義）：ブースト M^a_0 = P^a、回転 M^a_b = −ε_abc X^c -/
def soT (P X : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, P 0, P 1, P 2], ![P 0, 0, -X 2, X 1], ![P 1, X 2, 0, -X 0], ![P 2, -X 1, X 0, 0]]

theorem soT_isSo (P X : Fin 3 → ℝ) : IsSo (soT P X) := by
  intro A B
  fin_cases A <;> fin_cases B
  · show (-1 : ℝ) * (0) + (-1 : ℝ) * (0) = 0; ring
  · show (-1 : ℝ) * (P 0) + (1 : ℝ) * (P 0) = 0; ring
  · show (-1 : ℝ) * (P 1) + (1 : ℝ) * (P 1) = 0; ring
  · show (-1 : ℝ) * (P 2) + (1 : ℝ) * (P 2) = 0; ring
  · show (1 : ℝ) * (P 0) + (-1 : ℝ) * (P 0) = 0; ring
  · show (1 : ℝ) * (0) + (1 : ℝ) * (0) = 0; ring
  · show (1 : ℝ) * (-X 2) + (1 : ℝ) * (X 2) = 0; ring
  · show (1 : ℝ) * (X 1) + (1 : ℝ) * (-X 1) = 0; ring
  · show (1 : ℝ) * (P 1) + (-1 : ℝ) * (P 1) = 0; ring
  · show (1 : ℝ) * (X 2) + (1 : ℝ) * (-X 2) = 0; ring
  · show (1 : ℝ) * (0) + (1 : ℝ) * (0) = 0; ring
  · show (1 : ℝ) * (-X 0) + (1 : ℝ) * (X 0) = 0; ring
  · show (1 : ℝ) * (P 2) + (-1 : ℝ) * (P 2) = 0; ring
  · show (1 : ℝ) * (-X 1) + (1 : ℝ) * (X 1) = 0; ring
  · show (1 : ℝ) * (X 0) + (1 : ℝ) * (-X 0) = 0; ring
  · show (1 : ℝ) * (0) + (1 : ℝ) * (0) = 0; ring

/-- 計算（軽）：soT の自己双対の部分は X^a + iP^a -/
theorem sd_soT (P X : Fin 3 → ℝ) (a : Fin 3) : sd (soT P X) a = ((X a : ℝ) : ℂ) + Complex.I * ((P a : ℝ) : ℂ) := by
  fin_cases a
  · show ((-(1 / 2) * (-X 0 - X 0) : ℝ) : ℂ) + Complex.I * ((P 0 : ℝ) : ℂ) = ((X 0 : ℝ) : ℂ) + Complex.I * ((P 0 : ℝ) : ℂ)
    push_cast; ring
  · show ((-(1 / 2) * (-X 1 - X 1) : ℝ) : ℂ) + Complex.I * ((P 1 : ℝ) : ℂ) = ((X 1 : ℝ) : ℂ) + Complex.I * ((P 1 : ℝ) : ℂ)
    push_cast; ring
  · show ((-(1 / 2) * (-X 2 - X 2) : ℝ) : ℂ) + Complex.I * ((P 2 : ℝ) : ℂ) = ((X 2 : ℝ) : ℂ) + Complex.I * ((P 2 : ℝ) : ℂ)
    push_cast; ring

/-- 接続 ω^a_0 = (Ω′/Ω) e^a、ω^a_b = −ε_abc e^c（定義） -/
noncomputable def stO (Om : ℝ → ℝ) (A B μ : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  soT (fun a => deriv Om η / Om η * eX μ a χ θ φ) (fun a => eX μ a χ θ φ) A B

/-- 四脚の実際の偏微分 ∂_μE^A_ν（定義） -/
noncomputable def dE (Om : ℝ → ℝ) (η χ θ φ : ℝ) (μ A ν : Fin 4) : ℝ := dd (uE Om A ν) η χ θ φ μ

theorem dE_zero {Om : ℝ → ℝ} {O1 η : ℝ} (h : HasDerivAt Om O1 η) (χ θ φ : ℝ) (μ ν : Fin 4) :
    dE Om η χ θ φ μ 0 ν = O1 * tt μ * tt ν := by
  unfold dE
  fin_cases μ
  · show deriv (fun t => Om t * tt ν) η = O1 * 1 * tt ν
    rw [(h.mul_const _).deriv, mul_one]
  · show deriv (fun _ : ℝ => Om η * tt ν) χ = O1 * 0 * tt ν
    rw [deriv_const]; ring
  · show deriv (fun _ : ℝ => Om η * tt ν) θ = O1 * 0 * tt ν
    rw [deriv_const]; ring
  · show deriv (fun _ : ℝ => Om η * tt ν) φ = O1 * 0 * tt ν
    rw [deriv_const]; ring

/-- 種類：定理（重）。stO は四脚の Levi-Civita のスピン接続：計量との両立と、ねじれ 0。
    仮定：Ω は η で微分可能、Ω(η) ≠ 0 -/
theorem stO_lc {Om : ℝ → ℝ} {η : ℝ} (h : DifferentiableAt ℝ Om η) (hO : Om η ≠ 0) (χ θ φ : ℝ) :
    IsLeviCivita (dE Om η χ θ φ) (fun A μ => uE Om A μ η χ θ φ) (fun A B μ => stO Om A B μ η χ θ φ) := by
  refine ⟨fun A B μ => soT_isSo _ _ A B, fun A μ ν => ?_⟩
  have hk : deriv Om η / Om η * Om η = deriv Om η := div_mul_cancel₀ _ hO
  have hd := h.hasDerivAt
  have c := fun a => dX_curl μ ν a χ θ φ
  have c0 : dX μ ν 0 χ θ φ - dX ν μ 0 χ θ φ
      = -2 * (eX μ 1 χ θ φ * eX ν 2 χ θ φ - eX μ 2 χ θ φ * eX ν 1 χ θ φ) := c 0
  have c1 : dX μ ν 1 χ θ φ - dX ν μ 1 χ θ φ
      = -2 * (eX μ 2 χ θ φ * eX ν 0 χ θ φ - eX μ 0 χ θ φ * eX ν 2 χ θ φ) := c 1
  have c2 : dX μ ν 2 χ θ φ - dX ν μ 2 χ θ φ
      = -2 * (eX μ 0 χ θ φ * eX ν 1 χ θ φ - eX μ 1 χ θ φ * eX ν 0 χ θ φ) := c 2
  have d : ∀ a m n, dd (fun η χ θ φ => Om η * eX n a χ θ φ) η χ θ φ m
      = deriv Om η * tt m * eX n a χ θ φ + Om η * dX m n a χ θ φ := fun a m n => dd_prod hd χ θ φ m n a
  rw [Fin.sum_univ_four]
  fin_cases A
  · show dE Om η χ θ φ μ 0 ν - dE Om η χ θ φ ν 0 μ
      + (0 * (Om η * tt ν) - 0 * (Om η * tt μ)
        + (deriv Om η / Om η * eX μ 0 χ θ φ * (Om η * eX ν 0 χ θ φ) - deriv Om η / Om η * eX ν 0 χ θ φ * (Om η * eX μ 0 χ θ φ))
        + (deriv Om η / Om η * eX μ 1 χ θ φ * (Om η * eX ν 1 χ θ φ) - deriv Om η / Om η * eX ν 1 χ θ φ * (Om η * eX μ 1 χ θ φ))
        + (deriv Om η / Om η * eX μ 2 χ θ φ * (Om η * eX ν 2 χ θ φ) - deriv Om η / Om η * eX ν 2 χ θ φ * (Om η * eX μ 2 χ θ φ)))
      = 0
    rw [dE_zero hd, dE_zero hd]
    ring
  · show dd (fun η χ θ φ => Om η * eX ν 0 χ θ φ) η χ θ φ μ - dd (fun η χ θ φ => Om η * eX μ 0 χ θ φ) η χ θ φ ν
      + ((deriv Om η / Om η * eX μ 0 χ θ φ * (Om η * tt ν) - deriv Om η / Om η * eX ν 0 χ θ φ * (Om η * tt μ))
        + (0 * (Om η * eX ν 0 χ θ φ) - 0 * (Om η * eX μ 0 χ θ φ))
        + ((-eX μ 2 χ θ φ) * (Om η * eX ν 1 χ θ φ) - (-eX ν 2 χ θ φ) * (Om η * eX μ 1 χ θ φ))
        + (eX μ 1 χ θ φ * (Om η * eX ν 2 χ θ φ) - eX ν 1 χ θ φ * (Om η * eX μ 2 χ θ φ))) = 0
    rw [d, d]
    linear_combination Om η * c0 + (eX μ 0 χ θ φ * tt ν - eX ν 0 χ θ φ * tt μ) * hk
  · show dd (fun η χ θ φ => Om η * eX ν 1 χ θ φ) η χ θ φ μ - dd (fun η χ θ φ => Om η * eX μ 1 χ θ φ) η χ θ φ ν
      + ((deriv Om η / Om η * eX μ 1 χ θ φ * (Om η * tt ν) - deriv Om η / Om η * eX ν 1 χ θ φ * (Om η * tt μ))
        + (eX μ 2 χ θ φ * (Om η * eX ν 0 χ θ φ) - eX ν 2 χ θ φ * (Om η * eX μ 0 χ θ φ))
        + (0 * (Om η * eX ν 1 χ θ φ) - 0 * (Om η * eX μ 1 χ θ φ))
        + ((-eX μ 0 χ θ φ) * (Om η * eX ν 2 χ θ φ) - (-eX ν 0 χ θ φ) * (Om η * eX μ 2 χ θ φ))) = 0
    rw [d, d]
    linear_combination Om η * c1 + (eX μ 1 χ θ φ * tt ν - eX ν 1 χ θ φ * tt μ) * hk
  · show dd (fun η χ θ φ => Om η * eX ν 2 χ θ φ) η χ θ φ μ - dd (fun η χ θ φ => Om η * eX μ 2 χ θ φ) η χ θ φ ν
      + ((deriv Om η / Om η * eX μ 2 χ θ φ * (Om η * tt ν) - deriv Om η / Om η * eX ν 2 χ θ φ * (Om η * tt μ))
        + ((-eX μ 1 χ θ φ) * (Om η * eX ν 0 χ θ φ) - (-eX ν 1 χ θ φ) * (Om η * eX μ 0 χ θ φ))
        + (eX μ 0 χ θ φ * (Om η * eX ν 1 χ θ φ) - eX ν 0 χ θ φ * (Om η * eX μ 1 χ θ φ))
        + (0 * (Om η * eX ν 2 χ θ φ) - 0 * (Om η * eX μ 2 χ θ φ))) = 0
    rw [d, d]
    linear_combination Om η * c2 + (eX μ 2 χ θ φ * tt ν - eX ν 2 χ θ φ * tt μ) * hk

/-- 補題（中）：3 × 3 の行列が行列式 ≠ 0 なら核は 0 -/
theorem inj3 {e : Fin 3 → Fin 3 → ℝ} {D x y z : ℝ}
    (hD : e 0 0 * (e 1 1 * e 2 2 - e 1 2 * e 2 1) + e 0 1 * (e 1 2 * e 2 0 - e 1 0 * e 2 2)
      + e 0 2 * (e 1 0 * e 2 1 - e 1 1 * e 2 0) = D) (h0 : D ≠ 0)
    (h : ∀ i, x * e i 0 + y * e i 1 + z * e i 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨mul_left_cancel₀ h0 ?_, mul_left_cancel₀ h0 ?_, mul_left_cancel₀ h0 ?_⟩
  · linear_combination (-x) * hD + (e 1 1 * e 2 2 - e 1 2 * e 2 1) * h 0 + (e 2 1 * e 0 2 - e 2 2 * e 0 1) * h 1
      + (e 0 1 * e 1 2 - e 0 2 * e 1 1) * h 2
  · linear_combination (-y) * hD + (e 1 2 * e 2 0 - e 1 0 * e 2 2) * h 0 + (e 2 2 * e 0 0 - e 2 0 * e 0 2) * h 1
      + (e 0 2 * e 1 0 - e 0 0 * e 1 2) * h 2
  · linear_combination (-z) * hD + (e 1 0 * e 2 1 - e 1 1 * e 2 0) * h 0 + (e 2 0 * e 0 1 - e 2 1 * e 0 0) * h 1
      + (e 0 0 * e 1 1 - e 0 1 * e 1 0) * h 2

/-- 補題（中）：四脚は退化していない。仮定：Ω, sin χ, sin θ ≠ 0 -/
theorem uE_inj {Om : ℝ → ℝ} {η χ θ : ℝ} (hO : Om η ≠ 0) (hS : sin χ ≠ 0) (hs : sin θ ≠ 0) (φ : ℝ) (v : Fin 4 → ℝ)
    (h : ∀ μ, ∑ A, v A * uE Om A μ η χ θ φ = 0) : ∀ A, v A = 0 := by
  have g : ∀ μ, v 0 * (Om η * tt μ) + v 1 * (Om η * eX μ 0 χ θ φ) + v 2 * (Om η * eX μ 1 χ θ φ)
      + v 3 * (Om η * eX μ 2 χ θ φ) = 0 := fun μ => by
    have k := h μ
    rw [Fin.sum_univ_four] at k
    exact k
  have g0 : v 0 * (Om η * 1) + v 1 * (Om η * 0) + v 2 * (Om η * 0) + v 3 * (Om η * 0) = 0 := g 0
  have v0 : v 0 = 0 := mul_left_cancel₀ hO (by linear_combination g0)
  have gi : ∀ i, v 1 * frame i 0 χ θ φ + v 2 * frame i 1 χ θ φ + v 3 * frame i 2 χ θ φ = 0 := fun i => by
    have k := g i.succ
    rw [tt_succ, eX_succ, eX_succ, eX_succ] at k
    exact mul_left_cancel₀ hO (by linear_combination k)
  have o1 : ∑ a, frame 0 a χ θ φ * frame 0 a χ θ φ = 1 := (frame_orth χ θ φ 0 0).trans (if_pos rfl)
  rw [Fin.sum_univ_three] at o1
  have q0 : 1 * (frame 1 1 χ θ φ * frame 2 2 χ θ φ - frame 1 2 χ θ φ * frame 2 1 χ θ φ)
      = sin χ * sin χ * sin θ * frame 0 0 χ θ φ := frame_cof12 χ θ φ 0
  have q1 : 1 * (frame 1 2 χ θ φ * frame 2 0 χ θ φ - frame 1 0 χ θ φ * frame 2 2 χ θ φ)
      = sin χ * sin χ * sin θ * frame 0 1 χ θ φ := frame_cof12 χ θ φ 1
  have q2 : 1 * (frame 1 0 χ θ φ * frame 2 1 χ θ φ - frame 1 1 χ θ φ * frame 2 0 χ θ φ)
      = sin χ * sin χ * sin θ * frame 0 2 χ θ φ := frame_cof12 χ θ φ 2
  obtain ⟨v1, v2, v3⟩ := inj3 (e := fun i a => frame i a χ θ φ) (D := sin χ * sin χ * sin θ)
    (by
      show frame 0 0 χ θ φ * (frame 1 1 χ θ φ * frame 2 2 χ θ φ - frame 1 2 χ θ φ * frame 2 1 χ θ φ)
        + frame 0 1 χ θ φ * (frame 1 2 χ θ φ * frame 2 0 χ θ φ - frame 1 0 χ θ φ * frame 2 2 χ θ φ)
        + frame 0 2 χ θ φ * (frame 1 0 χ θ φ * frame 2 1 χ θ φ - frame 1 1 χ θ φ * frame 2 0 χ θ φ)
        = sin χ * sin χ * sin θ
      linear_combination frame 0 0 χ θ φ * q0 + frame 0 1 χ θ φ * q1 + frame 0 2 χ θ φ * q2
        + sin χ * sin χ * sin θ * o1)
    (mul_ne_zero (mul_ne_zero hS hS) hs) gi
  intro A
  fin_cases A
  · exact v0
  · exact v1
  · exact v2
  · exact v3

/-- 種類：定理（重）。退化しない四脚の、ねじれのない接続はただ一つ（対角でなくてよい） -/
theorem lc_unique_gen {d : Fin 4 → Fin 4 → Fin 4 → ℝ} {E : Fin 4 → Fin 4 → ℝ}
    (hE : ∀ v : Fin 4 → ℝ, (∀ μ, ∑ A, v A * E A μ = 0) → ∀ A, v A = 0) {ω ω' : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : IsLeviCivita d E ω) (h' : IsLeviCivita d E ω') : ω = ω' := by
  have heta : ∀ A, eta A ≠ 0 := by
    intro A
    fin_cases A
    · show (-1 : ℝ) ≠ 0
      norm_num
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  have key := antisymm_symm_zero
    (S := fun a b c => ∑ A, ∑ B, eta A * E A a * (ω A B c - ω' A B c) * E B b)
    (by
      intro a b c
      show (∑ A, ∑ B, eta A * E A a * (ω A B c - ω' A B c) * E B b)
        = -∑ A, ∑ B, eta A * E A b * (ω A B c - ω' A B c) * E B a
      rw [eq_neg_iff_add_eq_zero, Finset.sum_comm (f := fun A B => eta A * E A b * (ω A B c - ω' A B c) * E B a),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun A _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun B _ => ?_
      linear_combination (E A a * E B b) * h.1 A B c - (E A a * E B b) * h'.1 A B c)
    (by
      intro a b c
      show (∑ A, ∑ B, eta A * E A a * (ω A B c - ω' A B c) * E B b)
        = ∑ A, ∑ B, eta A * E A a * (ω A B b - ω' A B b) * E B c
      refine Finset.sum_congr rfl fun A _ => ?_
      have k1 := h.2 A c b
      have k2 := h'.2 A c b
      simp only [Fin.sum_univ_four] at k1 k2 ⊢
      linear_combination (eta A * E A a) * k1 - (eta A * E A a) * k2)
  have s1 : ∀ A b c, ∑ B, (ω A B c - ω' A B c) * E B b = 0 := by
    intro A b c
    have k := hE (fun A => eta A * ∑ B, (ω A B c - ω' A B c) * E B b) (fun a => by
      rw [← key a b c]
      refine Finset.sum_congr rfl fun A _ => ?_
      beta_reduce
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      ring) A
    exact (mul_eq_zero.mp k).resolve_left (heta A)
  funext A B c
  exact sub_eq_zero.mp (hE (fun B => ω A B c - ω' A B c) (fun b => s1 A b c) B)

/-- 種類：定理。四脚の Levi-Civita のスピン接続はただ一つで、stO。仮定：Ω は微分可能、Ω, sin χ, sin θ ≠ 0 -/
theorem lc_iff {Om : ℝ → ℝ} {η χ θ : ℝ} (h : DifferentiableAt ℝ Om η) (hO : Om η ≠ 0) (hS : sin χ ≠ 0)
    (hs : sin θ ≠ 0) (φ : ℝ) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    IsLeviCivita (dE Om η χ θ φ) (fun A μ => uE Om A μ η χ θ φ) ω ↔ ω = fun A B μ => stO Om A B μ η χ θ φ :=
  ⟨fun k => lc_unique_gen (uE_inj hO hS hs φ) k (stO_lc h hO χ θ φ), fun k => k ▸ stO_lc h hO χ θ φ⟩

/-! ### 自己双対接続とその曲率 -/

/-- 係数 c = 1 + iΩ′/Ω（定義） -/
noncomputable def cc (Om : ℝ → ℝ) (η : ℝ) : ℂ := 1 + Complex.I * ((deriv Om η / Om η : ℝ) : ℂ)

/-- 1 形式 A^a_μ = c(η) e^a_μ（定義） -/
noncomputable def cA (Om : ℝ → ℝ) (a : Fin 3) (μ : Fin 4) (η χ θ φ : ℝ) : ℂ := cc Om η * ((eX μ a χ θ φ : ℝ) : ℂ)

/-- 種類：定理。スピン接続の自己双対の部分 Γ^a + iK^a は c e^a。仮定なし -/
theorem sd_connection (Om : ℝ → ℝ) (a : Fin 3) (μ : Fin 4) (η χ θ φ : ℝ) :
    sd (fun A B => stO Om A B μ η χ θ φ) a = cA Om a μ η χ θ φ := by
  refine (sd_soT _ _ a).trans ?_
  unfold cA cc
  rw [Complex.ofReal_mul]
  ring

/-- 種類：定理。Γ^a = e^a（実部）、K^a = (Ω′/Ω) e^a（虚部） -/
theorem re_im_connection (Om : ℝ → ℝ) (a : Fin 3) (μ : Fin 4) (η χ θ φ : ℝ) :
    (cA Om a μ η χ θ φ).re = eX μ a χ θ φ ∧ (cA Om a μ η χ θ φ).im = deriv Om η / Om η * eX μ a χ θ φ := by
  have e : cA Om a μ η χ θ φ
      = ((eX μ a χ θ φ : ℝ) : ℂ) + ((deriv Om η / Om η * eX μ a χ θ φ : ℝ) : ℂ) * Complex.I := by
    unfold cA cc
    rw [Complex.ofReal_mul]
    ring
  rw [e]
  exact ⟨by rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero],
    by rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]⟩

/-- 種類：定理。固有時 τ（dτ = Ω dη）の関数としての半径 a(τ) の微分 ȧ は Ω′/Ω -/
theorem proper_time {Om a τ : ℝ → ℝ} {ad η : ℝ} (hτ : HasDerivAt τ (Om η) η) (ha : HasDerivAt a ad (τ η))
    (h : ∀ s, Om s = a (τ s)) (hO : Om η ≠ 0) : ad = deriv Om η / Om η := by
  have e : Om = a ∘ τ := funext h
  have d : deriv Om η = ad * Om η := by
    conv_lhs => rw [e]
    exact (ha.comp η hτ).deriv
  rw [d, mul_div_cancel_right₀ _ hO]

/-- 自己双対接続の曲率 F^a_μν = ∂_μA^a_ν − ∂_νA^a_μ + ε_abc A^b_μ A^c_ν（定義、実際の微分） -/
noncomputable def cF (Om : ℝ → ℝ) (a : Fin 3) (μ ν : Fin 4) (η χ θ φ : ℝ) : ℂ :=
  cdd (cA Om a ν) η χ θ φ μ - cdd (cA Om a μ) η χ θ φ ν
    + ccr (fun b => cA Om b μ η χ θ φ) (fun b => cA Om b ν η χ θ φ) a

/-- 補題（軽）：(c u) × (c v) = c² (u × v)、u, v は実 -/
theorem ccr_real (c : ℂ) (u v : Fin 3 → ℝ) (a : Fin 3) :
    ccr (fun b => c * ((u b : ℝ) : ℂ)) (fun b => c * ((v b : ℝ) : ℂ)) a = c ^ 2 * ((cr u v a : ℝ) : ℂ) := by
  fin_cases a
  · show c * ((u 1 : ℝ) : ℂ) * (c * ((v 2 : ℝ) : ℂ)) - c * ((u 2 : ℝ) : ℂ) * (c * ((v 1 : ℝ) : ℂ))
      = c ^ 2 * ((u 1 * v 2 - u 2 * v 1 : ℝ) : ℂ)
    push_cast; ring
  · show c * ((u 2 : ℝ) : ℂ) * (c * ((v 0 : ℝ) : ℂ)) - c * ((u 0 : ℝ) : ℂ) * (c * ((v 2 : ℝ) : ℂ))
      = c ^ 2 * ((u 2 * v 0 - u 0 * v 2 : ℝ) : ℂ)
    push_cast; ring
  · show c * ((u 0 : ℝ) : ℂ) * (c * ((v 1 : ℝ) : ℂ)) - c * ((u 1 : ℝ) : ℂ) * (c * ((v 0 : ℝ) : ℂ))
      = c ^ 2 * ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ)
    push_cast; ring

/-- 補題（軽）：c の微分は iκ′、κ = Ω′/Ω -/
theorem cc_deriv {Om : ℝ → ℝ} {k1 η : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) :
    HasDerivAt (cc Om) (Complex.I * ((k1 : ℝ) : ℂ)) η :=
  (h.ofReal_comp.const_mul Complex.I).const_add 1

/-- 種類：定理（重）。曲率の係数の導出：F^a_μν = c′(dη_μ e_ν − dη_ν e_μ)^a + (c² − 2c)(e_μ × e_ν)^a。
    仮定：Ω′/Ω は η で微分可能 -/
theorem cF_eq {Om : ℝ → ℝ} {k1 η : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) (χ θ φ : ℝ) (a : Fin 3)
    (μ ν : Fin 4) : cF Om a μ ν η χ θ φ
      = Complex.I * ((k1 : ℝ) : ℂ) * ((tt μ * eX ν a χ θ φ - tt ν * eX μ a χ θ φ : ℝ) : ℂ)
        + (cc Om η ^ 2 - 2 * cc Om η) * ((cr (fun b => eX μ b χ θ φ) (fun b => eX ν b χ θ φ) a : ℝ) : ℂ) := by
  have c := congrArg (fun x : ℝ => (x : ℂ)) (dX_curl μ ν a χ θ φ)
  have e1 : cdd (cA Om a ν) η χ θ φ μ = _ := cdd_prod (cc_deriv h) χ θ φ μ ν a
  have e2 : cdd (cA Om a μ) η χ θ φ ν = _ := cdd_prod (cc_deriv h) χ θ φ ν μ a
  have e3 : ccr (fun b => cA Om b μ η χ θ φ) (fun b => cA Om b ν η χ θ φ) a = _ :=
    ccr_real (cc Om η) (fun b => eX μ b χ θ φ) (fun b => eX ν b χ θ φ) a
  unfold cF
  rw [e1, e2, e3]
  beta_reduce at c
  push_cast at c ⊢
  linear_combination cc Om η * c

/-- 時空の曲率 R^A_Bμν = ∂_μω_ν − ∂_νω_μ + ω_μω_ν − ω_νω_μ（定義、実際の微分） -/
noncomputable def stR (Om : ℝ → ℝ) (A B μ ν : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  dd (stO Om A B ν) η χ θ φ μ - dd (stO Om A B μ) η χ θ φ ν
    + ∑ C, (stO Om A C μ η χ θ φ * stO Om C B ν η χ θ φ - stO Om A C ν η χ θ φ * stO Om C B μ η χ θ φ)

/-- 補題（中）：スピン接続の偏微分の表 -/
theorem dd_stO {Om : ℝ → ℝ} {k1 η : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) (χ θ φ : ℝ)
    (A B μ ν : Fin 4) : dd (stO Om A B ν) η χ θ φ μ
      = soT (fun a => k1 * tt μ * eX ν a χ θ φ + deriv Om η / Om η * dX μ ν a χ θ φ) (fun a => dX μ ν a χ θ φ) A B := by
  have p := fun a => dd_prod h χ θ φ μ ν a
  have x := fun a => dd_eX χ θ φ η μ ν a
  have n := fun a => (dd_neg (fun _ χ θ φ => eX ν a χ θ φ) η χ θ φ μ).trans (congrArg Neg.neg (x a))
  have z := dd_zero η χ θ φ μ
  fin_cases A <;> fin_cases B
  · exact z
  · exact p 0
  · exact p 1
  · exact p 2
  · exact p 0
  · exact z
  · exact n 2
  · exact x 1
  · exact p 1
  · exact x 2
  · exact z
  · exact n 0
  · exact p 2
  · exact n 1
  · exact x 0
  · exact z

/-- 種類：定理（重）。時空の曲率の自己双対の部分は、自己双対接続の曲率 F に等しい（16 個の μν すべて）。
    仮定：Ω′/Ω は η で微分可能 -/
theorem sd_curvature {Om : ℝ → ℝ} {k1 η : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) (χ θ φ : ℝ)
    (a : Fin 3) (μ ν : Fin 4) : sd (fun A B => stR Om A B μ ν η χ θ φ) a = cF Om a μ ν η χ θ φ := by
  have s : ∀ m n, sd (fun A B => dd (stO Om A B n) η χ θ φ m) a = cdd (cA Om a n) η χ θ φ m := by
    intro m n
    have e1 : (fun A B => dd (stO Om A B n) η χ θ φ m) = soT _ _ :=
      funext fun A => funext fun B => dd_stO h χ θ φ A B m n
    have e2 : cdd (cA Om a n) η χ θ φ m = _ := cdd_prod (cc_deriv h) χ θ φ m n a
    rw [e1, e2, sd_soT]
    unfold cc
    push_cast
    ring
  have k := sd_curv (u := fun A B => stO Om A B μ η χ θ φ) (v := fun A B => stO Om A B ν η χ θ φ)
    (soT_isSo _ _) (soT_isSo _ _) (fun A B => dd (stO Om A B ν) η χ θ φ μ) (fun A B => dd (stO Om A B μ) η χ θ φ ν) a
  have c : ∀ m, sd (fun A B => stO Om A B m η χ θ φ) = fun b => cA Om b m η χ θ φ := fun m =>
    funext fun b => sd_connection Om b m η χ θ φ
  rw [s, s, c, c] at k
  exact k

/-- 種類：定理（因数分解）。c² − 2c = c(c − 2) = −c·c̄ = −|c|²。c の実部が 1 なので c − 2 = −c̄ -/
theorem coeff_factor (Om : ℝ → ℝ) (η : ℝ) :
    cc Om η ^ 2 - 2 * cc Om η = cc Om η * (cc Om η - 2) ∧ cc Om η - 2 = -(starRingEnd ℂ) (cc Om η) ∧
      cc Om η ^ 2 - 2 * cc Om η = -((Complex.normSq (cc Om η) : ℝ) : ℂ) ∧
      Complex.normSq (cc Om η) = 1 + (deriv Om η / Om η) ^ 2 := by
  refine ⟨by ring, ?_, CFT.SelfDualCapAssembly.xii3_curvature_eq_neg_normSq _, CFT.SelfDual.norm_c _⟩
  unfold cc
  rw [map_add, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal]
  ring

/-! ### 拘束 -/

/-- S³ の計量の逆の対角成分（定義） -/
noncomputable def hI (χ θ : ℝ) : Fin 3 → ℝ := ![1, (sin χ * sin χ)⁻¹, (sin χ * sin χ * sin θ * sin θ)⁻¹]

/-- 三脚の逆 E_a^i = Ω⁻¹ h^ii e^a_i（定義） -/
noncomputable def trE (Om : ℝ → ℝ) (i a : Fin 3) (η χ θ φ : ℝ) : ℝ := (Om η)⁻¹ * hI χ θ i * frame i a χ θ φ

/-- 補題（中）：e^a_i E_a^j = δ_ij/（Ω で割った形）。仮定：sin χ, sin θ ≠ 0 -/
theorem frame_trE {Om : ℝ → ℝ} {η χ θ : ℝ} (hS : sin χ ≠ 0) (hs : sin θ ≠ 0) (φ : ℝ) (i j : Fin 3) :
    ∑ a, frame i a χ θ φ * trE Om j a η χ θ φ = if i = j then (Om η)⁻¹ else 0 := by
  have e : ∑ a, frame i a χ θ φ * trE Om j a η χ θ φ
      = (Om η)⁻¹ * hI χ θ j * ∑ a, frame i a χ θ φ * frame j a χ θ φ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold trE
    ring
  rw [e, frame_orth]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have q : hI χ θ i * (![1, sin χ * sin χ, sin χ * sin χ * sin θ * sin θ] : Fin 3 → ℝ) i = 1 := by
      fin_cases i
      · exact mul_one 1
      · exact inv_mul_cancel₀ (mul_ne_zero hS hS)
      · exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hS hS) hs) hs)
    rw [mul_assoc, q, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- 三脚の逆は、空間の成分について四脚の逆：E^b_i E_c^i = δ_bc の転置の形 Σ_a E^a_i E_a^j = δ_ij -/
theorem triad_inverse {Om : ℝ → ℝ} {η χ θ : ℝ} (hO : Om η ≠ 0) (hS : sin χ ≠ 0) (hs : sin θ ≠ 0) (φ : ℝ)
    (i j : Fin 3) : ∑ a : Fin 3, uE Om a.succ i.succ η χ θ φ * trE Om j a η χ θ φ = if i = j then 1 else 0 := by
  have e : ∑ a : Fin 3, uE Om a.succ i.succ η χ θ φ * trE Om j a η χ θ φ
      = Om η * ∑ a, frame i a χ θ φ * trE Om j a η χ θ φ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have u : uE Om a.succ i.succ η χ θ φ = Om η * eX i.succ a χ θ φ := by fin_cases a <;> rfl
    rw [u, eX_succ]
    ring
  rw [e, frame_trE hS hs]
  by_cases h : i = j
  · rw [if_pos h, if_pos h, mul_inv_cancel₀ hO]
  · rw [if_neg h, if_neg h, mul_zero]

/-- スカラーの拘束の左辺 ε_abc F^a_ij E_b^i E_c^j（定義） -/
noncomputable def scalC (Om : ℝ → ℝ) (η χ θ φ : ℝ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, cF Om a i.succ j.succ η χ θ φ
    * ((cr (fun b => trE Om i b η χ θ φ) (fun b => trE Om j b η χ θ φ) a : ℝ) : ℂ)

/-- ベクトルの拘束の左辺 F^a_ij E_a^i（定義） -/
noncomputable def vecC (Om : ℝ → ℝ) (j : Fin 3) (η χ θ φ : ℝ) : ℂ :=
  ∑ i : Fin 3, ∑ a : Fin 3, cF Om a i.succ j.succ η χ θ φ * ((trE Om i a η χ θ φ : ℝ) : ℂ)

/-- 密度をかけた三脚 𝔈^i_a = √h E_a^i、√h = Ω³ sin²χ sin θ（定義。`dens_eq`） -/
noncomputable def dens (Om : ℝ → ℝ) (i a : Fin 3) (η χ θ φ : ℝ) : ℝ :=
  Om η ^ 2 * (![sin χ * sin χ * sin θ, sin θ, (sin θ)⁻¹] : Fin 3 → ℝ) i * frame i a χ θ φ

theorem dens_eq {Om : ℝ → ℝ} {η χ θ : ℝ} (hO : Om η ≠ 0) (hS : sin χ ≠ 0) (hs : sin θ ≠ 0) (φ : ℝ) (i a : Fin 3) :
    dens Om i a η χ θ φ = Om η ^ 3 * (sin χ * sin χ * sin θ) * trE Om i a η χ θ φ := by
  have io : Om η * (Om η)⁻¹ = 1 := mul_inv_cancel₀ hO
  have q : (![sin χ * sin χ * sin θ, sin θ, (sin θ)⁻¹] : Fin 3 → ℝ) i = sin χ * sin χ * sin θ * hI χ θ i := by
    fin_cases i
    · show sin χ * sin χ * sin θ = sin χ * sin χ * sin θ * 1
      ring
    · show sin θ = sin χ * sin χ * sin θ * (sin χ * sin χ)⁻¹
      field_simp
    · show (sin θ)⁻¹ = sin χ * sin χ * sin θ * (sin χ * sin χ * sin θ * sin θ)⁻¹
      field_simp
  unfold dens trE
  rw [q]
  linear_combination (-(Om η ^ 2 * (sin χ * sin χ * sin θ) * hI χ θ i * frame i a χ θ φ)) * io

/-- Gauss の拘束の左辺 ∂_i𝔈^i_a + ε_abc A^b_i 𝔈^i_c（定義、実際の微分） -/
noncomputable def gaussC (Om : ℝ → ℝ) (a : Fin 3) (η χ θ φ : ℝ) : ℂ :=
  ∑ i : Fin 3, (cdd (fun η χ θ φ => ((dens Om i a η χ θ φ : ℝ) : ℂ)) η χ θ φ i.succ
    + ccr (fun b => cA Om b i.succ η χ θ φ) (fun b => ((dens Om i b η χ θ φ : ℝ) : ℂ)) a)

/-- 種類：定理（中）。Gauss の拘束は恒等的に成り立つ。仮定：sin θ ≠ 0 -/
theorem gauss_zero (Om : ℝ → ℝ) {θ : ℝ} (hs : sin θ ≠ 0) (η χ φ : ℝ) (a : Fin 3) : gaussC Om a η χ θ φ = 0 := by
  have w : ∀ i, ccr (fun b => cA Om b i.succ η χ θ φ) (fun b => ((dens Om i b η χ θ φ : ℝ) : ℂ)) a = 0 := by
    intro i
    unfold cA dens
    simp only [eX_succ]
    generalize Om η ^ 2 * (![sin χ * sin χ * sin θ, sin θ, (sin θ)⁻¹] : Fin 3 → ℝ) i = k
    generalize cc Om η = c
    fin_cases a
    · show c * ((frame i 1 χ θ φ : ℝ) : ℂ) * ((k * frame i 2 χ θ φ : ℝ) : ℂ)
        - c * ((frame i 2 χ θ φ : ℝ) : ℂ) * ((k * frame i 1 χ θ φ : ℝ) : ℂ) = 0
      push_cast; ring
    · show c * ((frame i 2 χ θ φ : ℝ) : ℂ) * ((k * frame i 0 χ θ φ : ℝ) : ℂ)
        - c * ((frame i 0 χ θ φ : ℝ) : ℂ) * ((k * frame i 2 χ θ φ : ℝ) : ℂ) = 0
      push_cast; ring
    · show c * ((frame i 0 χ θ φ : ℝ) : ℂ) * ((k * frame i 1 χ θ φ : ℝ) : ℂ)
        - c * ((frame i 1 χ θ φ : ℝ) : ℂ) * ((k * frame i 0 χ θ φ : ℝ) : ℂ) = 0
      push_cast; ring
  have hSx := Real.hasDerivAt_sin χ
  have hsx := Real.hasDerivAt_sin θ
  have d0 : HasDerivAt (fun t => dens Om 0 a η t θ φ)
      (Om η ^ 2 * (2 * sin χ * cos χ * sin θ * frame 0 a χ θ φ + sin χ * sin χ * sin θ * dframe 0 0 a χ θ φ)) χ := by
    show HasDerivAt (fun t => Om η ^ 2 * (sin t * sin t * sin θ) * frame 0 a t θ φ) _ χ
    refine ((((hSx.mul hSx).mul_const (sin θ)).const_mul (Om η ^ 2)).mul (frame_chi 0 a χ θ φ)).congr_deriv ?_
    beta_reduce
    ring
  have d1 : HasDerivAt (fun t => dens Om 1 a η χ t φ)
      (Om η ^ 2 * (cos θ * frame 1 a χ θ φ + sin θ * dframe 1 1 a χ θ φ)) θ := by
    show HasDerivAt (fun t => Om η ^ 2 * sin t * frame 1 a χ t φ) _ θ
    refine ((hsx.const_mul (Om η ^ 2)).mul (frame_theta 1 a χ θ φ)).congr_deriv ?_
    ring
  have d2 : HasDerivAt (fun t => dens Om 2 a η χ θ t) (Om η ^ 2 * (sin θ)⁻¹ * dframe 2 2 a χ θ φ) φ :=
    (frame_phi 2 a χ θ φ).const_mul (Om η ^ 2 * (sin θ)⁻¹)
  unfold gaussC
  rw [Fin.sum_univ_three, w, w, w]
  have c0 : cdd (fun η χ θ φ => ((dens Om 0 a η χ θ φ : ℝ) : ℂ)) η χ θ φ (Fin.succ 0) = _ := d0.ofReal_comp.deriv
  have c1 : cdd (fun η χ θ φ => ((dens Om 1 a η χ θ φ : ℝ) : ℂ)) η χ θ φ (Fin.succ 1) = _ := d1.ofReal_comp.deriv
  have c2 : cdd (fun η χ θ φ => ((dens Om 2 a η χ θ φ : ℝ) : ℂ)) η χ θ φ (Fin.succ 2) = _ := d2.ofReal_comp.deriv
  rw [c0, c1, c2, add_zero, add_zero, add_zero, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_zero,
    Complex.ofReal_inj]
  have is : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have k := frame_div χ θ φ a
  linear_combination (Om η ^ 2 * (sin θ)⁻¹) * k - (Om η ^ 2 * (2 * sin χ * cos χ * sin θ * frame 0 a χ θ φ
    + sin χ * sin χ * sin θ * dframe 0 0 a χ θ φ + cos θ * frame 1 a χ θ φ + sin θ * dframe 1 1 a χ θ φ)) * is

/-- 補題（中）：曲率の空間の成分 F^a_ij = (c² − 2c)(e_i × e_j)^a -/
theorem cF_space {Om : ℝ → ℝ} {k1 η : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) (χ θ φ : ℝ)
    (a i j : Fin 3) : cF Om a i.succ j.succ η χ θ φ
      = (cc Om η ^ 2 - 2 * cc Om η) * ((cr (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) a : ℝ) : ℂ) := by
  rw [cF_eq h]
  simp only [tt_succ, eX_succ, zero_mul, sub_zero, Complex.ofReal_zero, mul_zero, zero_add]

/-- 補題（軽）：Lagrange の恒等式と、同じベクトルとの混合積が 0 であること -/
theorem lagrange (u v w z : Fin 3 → ℝ) :
    ∑ a, cr u v a * cr w z a = (∑ a, u a * w a) * (∑ a, v a * z a) - (∑ a, u a * z a) * (∑ a, v a * w a) := by
  simp only [Fin.sum_univ_three]
  show (u 1 * v 2 - u 2 * v 1) * (w 1 * z 2 - w 2 * z 1) + (u 2 * v 0 - u 0 * v 2) * (w 2 * z 0 - w 0 * z 2)
    + (u 0 * v 1 - u 1 * v 0) * (w 0 * z 1 - w 1 * z 0) = _
  ring

theorem mixed_zero (u v : Fin 3 → ℝ) (k : ℝ) : ∑ a, cr u v a * (k * u a) = 0 := by
  rw [Fin.sum_univ_three]
  show (u 1 * v 2 - u 2 * v 1) * (k * u 0) + (u 2 * v 0 - u 0 * v 2) * (k * u 1) + (u 0 * v 1 - u 1 * v 0) * (k * u 2) = 0
  ring

/-- 種類：定理（中）。ベクトルの拘束は恒等的に成り立つ。仮定：Ω′/Ω は η で微分可能 -/
theorem vector_zero {Om : ℝ → ℝ} {k1 η : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) (χ θ φ : ℝ)
    (j : Fin 3) : vecC Om j η χ θ φ = 0 := by
  unfold vecC
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := mixed_zero (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) ((Om η)⁻¹ * hI χ θ i)
  have e : ∀ a, cF Om a i.succ j.succ η χ θ φ * ((trE Om i a η χ θ φ : ℝ) : ℂ)
      = (cc Om η ^ 2 - 2 * cc Om η) * ((cr (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) a
        * ((Om η)⁻¹ * hI χ θ i * frame i a χ θ φ) : ℝ) : ℂ) := fun a => by
    rw [cF_space h, Complex.ofReal_mul]
    exact mul_assoc _ _ _
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, ← Complex.ofReal_sum, m, Complex.ofReal_zero, mul_zero]

/-- 種類：定理（重）。スカラーの拘束の左辺は 6(c² − 2c)/Ω²。仮定：Ω′/Ω は微分可能、sin χ, sin θ ≠ 0 -/
theorem scalC_eq {Om : ℝ → ℝ} {k1 η χ θ : ℝ} (h : HasDerivAt (fun t => deriv Om t / Om t) k1 η) (hS : sin χ ≠ 0)
    (hs : sin θ ≠ 0) (φ : ℝ) :
    scalC Om η χ θ φ = (cc Om η ^ 2 - 2 * cc Om η) * ((6 * (Om η)⁻¹ ^ 2 : ℝ) : ℂ) := by
  have e : ∀ i j : Fin 3, ∑ a : Fin 3, cF Om a i.succ j.succ η χ θ φ
      * ((cr (fun b => trE Om i b η χ θ φ) (fun b => trE Om j b η χ θ φ) a : ℝ) : ℂ)
      = (cc Om η ^ 2 - 2 * cc Om η) * (((Om η)⁻¹ * (Om η)⁻¹
        - (if i = j then (Om η)⁻¹ else 0) * (if j = i then (Om η)⁻¹ else 0) : ℝ) : ℂ) := by
    intro i j
    have L := lagrange (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) (fun b => trE Om i b η χ θ φ)
      (fun b => trE Om j b η χ θ φ)
    rw [frame_trE hS hs, frame_trE hS hs, frame_trE hS hs, frame_trE hS hs, if_pos rfl, if_pos rfl] at L
    rw [← L, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cF_space h, Complex.ofReal_mul]
    exact mul_assoc _ _ _
  unfold scalC
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
  simp only [← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 2
  simp only [Fin.sum_univ_three]
  have n01 : ¬((0 : Fin 3) = 1) := by decide
  have n02 : ¬((0 : Fin 3) = 2) := by decide
  have n10 : ¬((1 : Fin 3) = 0) := by decide
  have n12 : ¬((1 : Fin 3) = 2) := by decide
  have n20 : ¬((2 : Fin 3) = 0) := by decide
  have n21 : ¬((2 : Fin 3) = 1) := by decide
  simp only [if_neg n01, if_neg n02, if_neg n10, if_neg n12, if_neg n20, if_neg n21, eq_self_iff_true, if_true]
  ring

/-- C² 級で Ω ≠ 0 なら Ω′/Ω は微分可能 -/
theorem kappa_deriv {Om : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) {η : ℝ} (hO : Om η ≠ 0) :
    ∃ k1, HasDerivAt (fun t => deriv Om t / Om t) k1 η := by
  have hD : ContDiff ℝ 1 (deriv Om) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Om by rw [one_add_one_eq_two]; exact hOm)).2.2
  exact ⟨_, ((hD.differentiable le_rfl η).hasDerivAt).div ((hOm.differentiable (by norm_num) η).hasDerivAt) hO⟩

/-- 種類：定理（重）。スカラーの拘束の左辺 = −6|c|²/Ω² = −2G_00。G_00 = G_ηη/Ω² は計量の Einstein テンソル
    （実際の微分）の、四脚で見た 00 成分。仮定：Ω は C² 級、Ω(η) ≠ 0、0 < χ < π、sin θ ≠ 0 -/
theorem scalar_eq {Om : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) {η χ θ : ℝ} (hO : Om η ≠ 0) (h0 : 0 < χ) (h1 : χ < π)
    (hs : sin θ ≠ 0) (φ : ℝ) :
    scalC Om η χ θ φ = ((-(6 * Complex.normSq (cc Om η) * (Om η)⁻¹ ^ 2) : ℝ) : ℂ) ∧
      6 * Complex.normSq (cc Om η) * (Om η)⁻¹ ^ 2 = 2 * (einStrip (liftO Om) (η, χ) θ 0 0 * (Om η)⁻¹ ^ 2) := by
  obtain ⟨k1, hk⟩ := kappa_deriv hOm hO
  obtain ⟨-, -, f3, f4⟩ := coeff_factor Om η
  constructor
  · rw [scalC_eq hk (sin_pos_of_pos_of_lt_pi h0 h1).ne' hs, f3]
    push_cast
    ring
  · rw [einstein_uniform hOm hO h0 h1 hs, if_pos rfl, f4]
    show 6 * (1 + (deriv Om η / Om η) ^ 2) * (Om η)⁻¹ ^ 2
      = 2 * (3 * (Om η ^ 2 + deriv Om η ^ 2) * (Om η)⁻¹ ^ 2 * (Om η)⁻¹ ^ 2)
    have io : Om η * (Om η)⁻¹ = 1 := mul_inv_cancel₀ hO
    rw [div_eq_mul_inv]
    linear_combination (-(6 * (Om η)⁻¹ ^ 2 * (Om η * (Om η)⁻¹ + 1))) * io

/-- 種類：定理。Friedmann の式 = 自己双対の変数でのスカラーの拘束：密度 ρ について
    ε F E E = −16πGρ ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρΩ²。仮定は `scalar_eq` と同じ -/
theorem friedmann_iff {Om : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) {η χ θ : ℝ} (hO : Om η ≠ 0) (h0 : 0 < χ) (h1 : χ < π)
    (hs : sin θ ≠ 0) (φ G ρ : ℝ) :
    (scalC Om η χ θ φ = ((-(16 * π * G * ρ) : ℝ) : ℂ) ↔ einStrip (liftO Om) (η, χ) θ 0 0 * (Om η)⁻¹ ^ 2 = 8 * π * G * ρ) ∧
    (scalC Om η χ θ φ = ((-(16 * π * G * ρ) : ℝ) : ℂ) ↔ Complex.normSq (cc Om η) = 8 * π * G / 3 * ρ * Om η ^ 2) := by
  obtain ⟨e1, e2⟩ := scalar_eq hOm hO h0 h1 hs φ
  have io : Om η * (Om η)⁻¹ = 1 := mul_inv_cancel₀ hO
  rw [e1, Complex.ofReal_inj]
  constructor
  · rw [e2]
    constructor <;> intro k <;> linarith
  · constructor
    · intro k
      linear_combination (-(Om η ^ 2 / 6)) * k - Complex.normSq (cc Om η) * (Om η * (Om η)⁻¹ + 1) * io
    · intro k
      linear_combination (-(6 * (Om η)⁻¹ ^ 2)) * k - 16 * π * G * ρ * (Om η * (Om η)⁻¹ + 1) * io

/-! ### Einstein–Yang–Mills の解と帽子 -/

/-- 種類：定理。Yang–Mills 場 A^a = (1 + f)e^a は、f = 0 のとき、自己双対接続の実部 Γ -/
theorem ym_eq_re (Om : ℝ → ℝ) (a : Fin 3) (μ : Fin 4) (η χ θ φ : ℝ) :
    uA (fun _ => 0) a μ η χ θ φ = (cA Om a μ η χ θ φ).re := by
  rw [(re_im_connection Om a μ η χ θ φ).1]
  fin_cases μ
  · rfl
  · show (1 + 0) * frame 0 a χ θ φ = frame 0 a χ θ φ; ring
  · show (1 + 0) * frame 1 a χ θ φ = frame 1 a χ θ φ; ring
  · show (1 + 0) * frame 2 a χ θ φ = frame 2 a χ θ φ; ring

/-- 種類：定理。一様な Einstein–Yang–Mills の解では |c|²Ω² = ℓ²(f′² + (1 − f²)²) -/
theorem eym_modulus {l : ℝ} {Om f : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) (hf : ContDiff ℝ 2 f) {η : ℝ} (hO : Om η ≠ 0)
    (h : UniformEYM l Om f η) :
    Complex.normSq (cc Om η) * Om η ^ 2 = l ^ 2 * (deriv f η ^ 2 + (1 - f η ^ 2) ^ 2) := by
  have k := ((uniform_eym_iff l hOm hf hO).mp h).2.2
  have io : Om η * (Om η)⁻¹ = 1 := mul_inv_cancel₀ hO
  rw [(coeff_factor Om η).2.2.2, ← k, div_eq_mul_inv]
  linear_combination (deriv Om η ^ 2 * (Om η * (Om η)⁻¹ + 1)) * io

/-- 帽子 Ω = ℓ cos η の 1 階・2 階の微分 -/
theorem cap_derivs (l : ℝ) : (deriv fun t => l * cos t) = (fun t => l * -sin t) ∧
    (deriv (deriv fun t => l * cos t)) = fun t => -(l * cos t) := by
  have a : (deriv fun t => l * cos t) = fun t => l * -sin t :=
    funext fun t => ((Real.hasDerivAt_cos t).const_mul l).deriv
  refine ⟨a, ?_⟩
  rw [a]
  exact funext fun t => (((Real.hasDerivAt_sin t).neg.const_mul l).deriv).trans (by ring)

/-- 種類：定理。帽子（Ω = ℓ cos η、f = 0）は 4 次元の Einstein–Yang–Mills の全成分の解。仮定：ℓ, cos η ≠ 0 -/
theorem cap_eym {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) : UniformEYM l (fun t => l * cos t) (fun _ => 0) η := by
  obtain ⟨d1, d2⟩ := cap_derivs l
  have f1 : (deriv fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun t => deriv_const t (0 : ℝ)
  refine (uniform_eym_iff l (contDiff_const.mul Real.contDiff_cos) contDiff_const (mul_ne_zero hl hc)).mpr ⟨?_, ?_, ?_⟩
  · rw [f1, f1]
    ring
  · rw [d2]
  · rw [d1, f1]
    beta_reduce
    linear_combination l ^ 2 * sin_sq_add_cos_sq η

/-- 種類：定理。帽子の自己双対接続の係数：c cos η = e^{−iη}、|c| = ℓ/Ω（ℓ > 0）、arg c = −η。
    位相は共形時間。仮定：ℓ ≠ 0、−π/2 < η < π/2 -/
theorem cap_phase {l η : ℝ} (hl : 0 < l) (h : η ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    cc (fun t => l * cos t) η * ((cos η : ℝ) : ℂ) = Complex.exp (-(η : ℂ) * Complex.I) ∧
      Complex.abs (cc (fun t => l * cos t) η) = l / (l * cos η) ∧ Complex.arg (cc (fun t => l * cos t) η) = -η := by
  have hc := cos_pos_of_mem_Ioo h
  have e : cc (fun t => l * cos t) η = 1 + Complex.I * ((-(sin η / cos η) : ℝ) : ℂ) := by
    unfold cc
    rw [(cap_derivs l).1]
    beta_reduce
    rw [mul_div_mul_left _ _ hl.ne', neg_div]
  have k := CFT.SelfDualPhaseClassification.xii4_neck_phase_arg_abs 1 η one_ne_zero (by rw [div_one]; exact h)
  simp only [div_one] at k
  rw [e]
  refine ⟨CFT.SelfDual.phase_lemma η hc.ne', ?_, k.2.1⟩
  rw [k.2.2.1, div_mul_eq_div_div, div_self hl.ne']

/-! ### 見出し -/

/-- 種類：組立て定理（α-XII.3 の見出し）。計量 Ω(η)²(−dη² + dΩ₃²)、四脚 E⁰ = Ω dη、E^a = Ω e^a について、
    (1) 四脚は計量を与え、ねじれのない接続はただ一つ（stO）。
    (2) その自己双対の部分 Γ + iK は A^a = c e^a、c = 1 + iΩ′/Ω。実部 Γ^a = e^a は回転、虚部 K^a = (Ω′/Ω)e^a はブースト。
        A の曲率は時空の曲率の自己双対の部分で、空間の成分は (c² − 2c)(e_i × e_j)^a（時間の成分は実数でない。`cF_eq`）、c² − 2c = c(c − 2) = −|c|²（実数）。
    (3) Gauss とベクトルの拘束は恒等的に成り立つ。スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρΩ²（Friedmann）。
    (4) 一般に、Riemann テンソルの対称性をもつ曲率では、自己双対の変数のスカラー・ベクトルの拘束 ⇔
        Einstein 方程式の 00・0b 成分（1 点の代数。Ashtekar の形式の位相空間や計量の再構成は含まない）。
        (3) は (4) を使わず、実際の微分から直接示す。sdR が A の曲率であることは一般に `sd_curv`。
    (5) 帽子 Ω = ℓ cos η（f = 0 の Yang–Mills 場と合わせて Einstein–Yang–Mills の解）では c cos η = e^{−iη}：
        |c| = ℓ/Ω、arg c = −η（共形時間）。帽子の Yang–Mills 場は A の実部 Γ。
    Ω′/Ω が固有時での ȧ であることは `proper_time`。仮定：Ω は C² 級、Ω ≠ 0、極を除く -/
theorem xii3_headline :
    (∀ (Om : ℝ → ℝ), ContDiff ℝ 2 Om → ∀ η χ θ φ : ℝ, Om η ≠ 0 → 0 < χ → χ < π → sin θ ≠ 0 →
      (∀ μ ν, ∑ A, eta A * uE Om A μ η χ θ φ * uE Om A ν η χ θ φ
        = diagMetric (sphH (Om η) (Om η) (Om η * sin χ) (sin θ)) μ ν) ∧
      (∀ ω : Fin 4 → Fin 4 → Fin 4 → ℝ, IsLeviCivita (dE Om η χ θ φ) (fun A μ => uE Om A μ η χ θ φ) ω ↔
        ω = fun A B μ => stO Om A B μ η χ θ φ) ∧
      (∀ a μ, sd (fun A B => stO Om A B μ η χ θ φ) a = cc Om η * ((eX μ a χ θ φ : ℝ) : ℂ) ∧
        (cA Om a μ η χ θ φ).re = eX μ a χ θ φ ∧ (cA Om a μ η χ θ φ).im = deriv Om η / Om η * eX μ a χ θ φ) ∧
      (∀ a μ ν, sd (fun A B => stR Om A B μ ν η χ θ φ) a = cF Om a μ ν η χ θ φ) ∧
      (∀ a i j : Fin 3, cF Om a i.succ j.succ η χ θ φ
        = (cc Om η ^ 2 - 2 * cc Om η) * ((cr (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) a : ℝ) : ℂ)) ∧
      (cc Om η ^ 2 - 2 * cc Om η = cc Om η * (cc Om η - 2) ∧
        cc Om η ^ 2 - 2 * cc Om η = -((Complex.normSq (cc Om η) : ℝ) : ℂ) ∧
        Complex.normSq (cc Om η) = 1 + (deriv Om η / Om η) ^ 2) ∧
      ((∀ a, gaussC Om a η χ θ φ = 0) ∧ (∀ j, vecC Om j η χ θ φ = 0) ∧ ∀ G ρ : ℝ,
        (scalC Om η χ θ φ = ((-(16 * π * G * ρ) : ℝ) : ℂ) ↔
          einStrip (liftO Om) (η, χ) θ 0 0 * (Om η)⁻¹ ^ 2 = 8 * π * G * ρ) ∧
        (scalC Om η χ θ φ = ((-(16 * π * G * ρ) : ℝ) : ℂ) ↔
          Complex.normSq (cc Om η) = 8 * π * G / 3 * ρ * Om η ^ 2))) ∧
    (∀ R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, IsCurv R → ∀ (G ρ : ℝ) (j : Fin 3 → ℝ),
      (sCon (sdR R) = ((-(16 * π * G * ρ) : ℝ) : ℂ) ∧
          ∀ b, vCon (sdR R) b = Complex.I * ((8 * π * G * j b : ℝ) : ℂ)) ↔
        (ein R 0 0 = 8 * π * G * ρ ∧ ∀ b : Fin 3, ein R 0 b.succ = 8 * π * G * j b)) ∧
    (∀ l η : ℝ, 0 < l → η ∈ Set.Ioo (-(π / 2)) (π / 2) →
      UniformEYM l (fun t => l * cos t) (fun _ => 0) η ∧
      cc (fun t => l * cos t) η * ((cos η : ℝ) : ℂ) = Complex.exp (-(η : ℂ) * Complex.I) ∧
      Complex.abs (cc (fun t => l * cos t) η) = l / (l * cos η) ∧
      Complex.arg (cc (fun t => l * cos t) η) = -η ∧
      ∀ a μ χ θ φ, uA (fun _ => 0) a μ η χ θ φ = (cA (fun t => l * cos t) a μ η χ θ φ).re) := by
  refine ⟨fun Om hOm η χ θ φ hO h0 h1 hs => ?_, fun R hR G ρ j => constraints_iff hR G ρ j, fun l η hl h => ?_⟩
  · obtain ⟨k1, hk⟩ := kappa_deriv hOm hO
    have hS := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
    obtain ⟨f1, -, f3, f4⟩ := coeff_factor Om η
    exact ⟨fun μ ν => tetrad_metric Om η χ θ φ μ ν,
      fun ω => lc_iff (hOm.differentiable (by norm_num) η) hO hS hs φ ω,
      fun a μ => ⟨sd_connection Om a μ η χ θ φ, re_im_connection Om a μ η χ θ φ⟩,
      fun a μ ν => sd_curvature hk χ θ φ a μ ν, fun a i j => cF_space hk χ θ φ a i j, ⟨f1, f3, f4⟩,
      fun a => gauss_zero Om hs η χ φ a, fun j => vector_zero hk χ θ φ j,
      fun G ρ => friedmann_iff hOm hO h0 h1 hs φ G ρ⟩
  · obtain ⟨p1, p2, p3⟩ := cap_phase hl h
    exact ⟨cap_eym hl.ne' (cos_pos_of_mem_Ioo h).ne', p1, p2, p3,
      fun a μ χ θ φ => ym_eq_re (fun t => l * cos t) a μ η χ θ φ⟩

end CFT.SelfDual4
