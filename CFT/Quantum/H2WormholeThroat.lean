/-
  H2 トールマン側のユークリッド・ワームホール・第1段 (H2-1)
  (2026-11-22 日中): ワームホール a(τ) = ℓ cosh τ の古典解の確認と喉

  命題帳 H2: トールマン側：ユークリッドのワームホール a = ℓ cosh τ
  （喉の半径 ℓ）を位相の和として入れると、QG4・QG5 のヒルベルト空間が
  どう変わるか（1 次元になるか）。足場は QG1、QG7、文献（閉じた宇宙の
  ヒルベルト空間）。
  この段では、ワームホールが古典解であること（ユークリッド・フリードマン
  方程式 a'' = a と第一積分 (a')² − a² = −ℓ²、喉 a(0) = ℓ・a'(0) = 0、
  両端 τ → ±∞ への発散）と、トールマン解 a = ℓ cos η からのユークリッド
  接続 η = iτ（cos(iτ) = cosh τ）を確認する。ローレンツ側の a'' + a = 0
  との符号の反転が Wick 回転であることも並べて示す。
  ヒルベルト空間が 1 次元になるか（位相の和・ベビー宇宙）という H2 本来の
  問いは、この段では証明せず H2-2 以降に残す。半ワームホールの作用の
  対数発散と有限部分 (3/8)S₀（QG7c-2c）との接続も残る。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace CFT.H2

/-- ユークリッド・ワームホールの半径 a(τ) = ℓ cosh τ -/
noncomputable def h2WormholeA (ℓ τ : ℝ) : ℝ := ℓ * Real.cosh τ

/-- トールマン宇宙の半径 a(η) = ℓ cos η（ローレンツ側） -/
noncomputable def h2TolmanA (ℓ η : ℝ) : ℝ := ℓ * Real.cos η

/-- ワームホールの 1 階微分: a'(τ) = ℓ sinh τ -/
theorem h2_wormhole_hasDerivAt (ℓ τ : ℝ) :
    HasDerivAt (h2WormholeA ℓ) (ℓ * Real.sinh τ) τ :=
  (Real.hasDerivAt_cosh τ).const_mul ℓ

/-- ワームホールの微分 -/
theorem h2_wormhole_deriv (ℓ τ : ℝ) :
    deriv (h2WormholeA ℓ) τ = ℓ * Real.sinh τ :=
  (h2_wormhole_hasDerivAt ℓ τ).deriv

/-- ワームホールの微分を関数等式として -/
theorem h2_wormhole_deriv_fun (ℓ : ℝ) :
    deriv (h2WormholeA ℓ) = fun τ => ℓ * Real.sinh τ := by
  funext τ
  exact h2_wormhole_deriv ℓ τ

/-- ワームホールの 2 階微分: a''(τ) = a(τ)（ユークリッド・フリードマン方程式） -/
theorem h2_wormhole_second_deriv (ℓ τ : ℝ) :
    deriv (deriv (h2WormholeA ℓ)) τ = h2WormholeA ℓ τ := by
  rw [h2_wormhole_deriv_fun]
  have h : HasDerivAt (fun τ => ℓ * Real.sinh τ) (ℓ * Real.cosh τ) τ :=
    (Real.hasDerivAt_sinh τ).const_mul ℓ
  rw [h.deriv]
  rfl

/-- ワームホールの第一積分: (a')² − a² = −ℓ² -/
theorem h2_wormhole_first_integral (ℓ τ : ℝ) :
    (deriv (h2WormholeA ℓ) τ) ^ 2 - (h2WormholeA ℓ τ) ^ 2 = -ℓ ^ 2 := by
  rw [h2_wormhole_deriv]
  show (ℓ * Real.sinh τ) ^ 2 - (ℓ * Real.cosh τ) ^ 2 = -ℓ ^ 2
  have h : (ℓ * Real.sinh τ) ^ 2 - (ℓ * Real.cosh τ) ^ 2
      = -ℓ ^ 2 * (Real.cosh τ ^ 2 - Real.sinh τ ^ 2) := by ring
  rw [h, Real.cosh_sq_sub_sinh_sq]
  ring

/-- 喉の値: a(0) = ℓ -/
theorem h2_wormhole_throat_value (ℓ : ℝ) : h2WormholeA ℓ 0 = ℓ := by
  simp [h2WormholeA]

/-- 喉で微分は 0: a'(0) = 0 -/
theorem h2_wormhole_throat_deriv_zero (ℓ : ℝ) :
    deriv (h2WormholeA ℓ) 0 = 0 := by
  rw [h2_wormhole_deriv]
  simp

/-- 喉が最小: a(τ) ≥ ℓ（ℓ > 0） -/
theorem h2_wormhole_ge_neck {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) :
    ℓ ≤ h2WormholeA ℓ τ := by
  have h := mul_le_mul_of_nonneg_left (Real.one_le_cosh τ) hℓ.le
  simpa [h2WormholeA] using h

/-- ワームホールの半径は正（ℓ > 0） -/
theorem h2_wormhole_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) :
    0 < h2WormholeA ℓ τ := by
  simp only [h2WormholeA]
  exact mul_pos hℓ (Real.cosh_pos τ)

/-- ワームホールは偶関数: 両端は対称 -/
theorem h2_wormhole_even (ℓ τ : ℝ) :
    h2WormholeA ℓ (-τ) = h2WormholeA ℓ τ := by
  simp only [h2WormholeA, Real.cosh_neg]

/-- ワームホールは両端で発散する -/
theorem h2_wormhole_tendsto_atTop {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Filter.Tendsto (h2WormholeA ℓ) Filter.atTop Filter.atTop := by
  have hexp : Filter.Tendsto (fun τ : ℝ => (ℓ / 2) * Real.exp τ)
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (by linarith : (0:ℝ) < ℓ / 2)
  refine Filter.tendsto_atTop_mono (fun τ => ?_) hexp
  show (ℓ / 2) * Real.exp τ ≤ ℓ * Real.cosh τ
  rw [Real.cosh_eq]
  have hpos : (0:ℝ) ≤ (ℓ / 2) * Real.exp (-τ) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have heq : ℓ * ((Real.exp τ + Real.exp (-τ)) / 2)
      = (ℓ / 2) * Real.exp τ + (ℓ / 2) * Real.exp (-τ) := by ring
  rw [heq]
  linarith

/-- トールマン宇宙の 1 階微分: a'(η) = −ℓ sin η -/
theorem h2_tolman_hasDerivAt (ℓ η : ℝ) :
    HasDerivAt (h2TolmanA ℓ) (-ℓ * Real.sin η) η := by
  have h := (Real.hasDerivAt_cos η).const_mul ℓ
  have heq : ℓ * -Real.sin η = -ℓ * Real.sin η := by ring
  rw [heq] at h
  exact h

/-- トールマン宇宙の微分を関数等式として -/
theorem h2_tolman_deriv_fun (ℓ : ℝ) :
    deriv (h2TolmanA ℓ) = fun η => -ℓ * Real.sin η := by
  funext η
  exact (h2_tolman_hasDerivAt ℓ η).deriv

/-- トールマン宇宙の 2 階微分: a''(η) = −a(η)（ローレンツ・フリードマン方程式） -/
theorem h2_tolman_second_deriv (ℓ η : ℝ) :
    deriv (deriv (h2TolmanA ℓ)) η = -h2TolmanA ℓ η := by
  rw [h2_tolman_deriv_fun]
  have h : HasDerivAt (fun η => -ℓ * Real.sin η) (-ℓ * Real.cos η) η :=
    (Real.hasDerivAt_sin η).const_mul (-ℓ)
  rw [h.deriv]
  simp only [h2TolmanA]
  ring

/-- トールマン宇宙の第一積分: (a')² + a² = ℓ² -/
theorem h2_tolman_first_integral (ℓ η : ℝ) :
    (deriv (h2TolmanA ℓ) η) ^ 2 + (h2TolmanA ℓ η) ^ 2 = ℓ ^ 2 := by
  rw [h2_tolman_deriv_fun]
  show (-ℓ * Real.sin η) ^ 2 + (ℓ * Real.cos η) ^ 2 = ℓ ^ 2
  calc (-ℓ * Real.sin η) ^ 2 + (ℓ * Real.cos η) ^ 2
      = ℓ ^ 2 * (Real.sin η ^ 2 + Real.cos η ^ 2) := by ring
    _ = ℓ ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring

/-- ユークリッド接続: トールマン解 a = ℓ cos η に η = iτ を代入すると
    ワームホール a = ℓ cosh τ になる (cos(iτ) = cosh τ) -/
theorem h2_wormhole_euclidean_continuation (ℓ τ : ℝ) :
    (ℓ : ℂ) * Complex.cos (↑τ * Complex.I) = ↑(ℓ * Real.cosh τ) := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  push_cast
  ring

/-- Wick 回転の符号の反転: ユークリッド側は a'' − a = 0、ローレンツ側は a'' + a = 0 -/
theorem h2_wormhole_vs_tolman (ℓ τ η : ℝ) :
    deriv (deriv (h2WormholeA ℓ)) τ - h2WormholeA ℓ τ = 0 ∧
      deriv (deriv (h2TolmanA ℓ)) η + h2TolmanA ℓ η = 0 := by
  constructor
  · rw [h2_wormhole_second_deriv]
    ring
  · rw [h2_tolman_second_deriv]
    ring

/-- H2-1 のまとめ: ワームホールは喉 ℓ をもつユークリッド解で、両端へ発散する -/
theorem h2_wormhole_summary {ℓ : ℝ} (hℓ : 0 < ℓ) :
    h2WormholeA ℓ 0 = ℓ ∧ deriv (h2WormholeA ℓ) 0 = 0 ∧
      (∀ τ : ℝ, ℓ ≤ h2WormholeA ℓ τ) ∧
      Filter.Tendsto (h2WormholeA ℓ) Filter.atTop Filter.atTop := by
  refine ⟨h2_wormhole_throat_value ℓ, h2_wormhole_throat_deriv_zero ℓ, ?_, ?_⟩
  · exact fun τ => h2_wormhole_ge_neck hℓ τ
  · exact h2_wormhole_tendsto_atTop hℓ

end CFT.H2
