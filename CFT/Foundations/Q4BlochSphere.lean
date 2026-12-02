/-
  Q4 第3段: Bloch 球との対応 (CP¹)
  (2026-11-24、qg-propositions-25min 17:56 の回)

  命題帳 Q4 の残り(第1段 Q4FubiniStudy.lean、第2段 Q4QuantumGeometricTensor.lean
  の後)のうち、「Bloch 球との対応」を形式化する。量子状態 ψ(θ,φ) =
  (cos(θ/2), e^{iφ} sin(θ/2)) と単位球面 S² 上の点 n(θ,φ) =
  (sinθ cosφ, sinθ sinφ, cosθ) の対応について、以下を示す。

  ## 主結果
  - `bloch_overlap`: 重なり |⟨ψ₁|ψ₂⟩|² = (1 + n₁·n₂)/2。
    すなわち重なりは Bloch ベクトルの内積だけの関数。
  - `bloch_overlap_antipodal`: 対蹠点 ⟺ 直交状態(重なり 0)。
  - `bloch_fsDist`: FS 距離 d(ψ₁,ψ₂) = γ/2。γ は Bloch ベクトルのなす角。
    すなわち FS 計量は Bloch 球の round 計量の 1/4 倍。
  - `bloch_fsDist_north_pole`: 北極からの FS 距離は θ/2。
  - `meridian_fs_speed` / `meridian_fs_length`: 子午線 z(t) = tan(t/2) に沿う
    FS 線素は ds = dt/2 で、北極からの FS 弧長は θ/2。計量の 1/4 倍の
    微分幾何的な形(子午線に沿うもの)。Q5 の「FS 距離と測地距離の同一視」
    (子午線に沿う場合)も同時に与える。

  ## 検証
  - 重なり恒等式・子午線の比 1/2・対蹠点のドット −1 は sympy で照合済み。
  - 半角公式 cos²(γ/2) = (1 + cos γ)/2 は cos_two_mul から導出
    (Mathlib に cos_sq_half_angle は無い)。

  ## 残り
  - 一般の CPⁿ (n ≥ 2): Gram 行列式のランク論法が要るため未着手。
  - 距離の三角不等式・一般の測地線方程式。
  - 足場の Berry 接続 A_B との直接の接続は別系のため扱わない。
-/
import CFT.Foundations.Q4FubiniStudy
import CFT.Foundations.Q5BornRule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral

namespace CFT.Q4

/-! ### Bloch ベクトルと Bloch 状態の定義 -/

/-- Bloch ベクトル n(θ,φ) ∈ S² -/
noncomputable def blochVec (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Bloch 状態 ψ(θ,φ) = (cos(θ/2), e^{iφ} sin(θ/2)) ∈ ℂ² -/
noncomputable def blochState (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ),
    Complex.exp (↑φ * Complex.I) * (Real.sin (θ / 2) : ℂ)]

/-- ℝ³ のドット積 (Fin 3) -/
def dot3 (v w : Fin 3 → ℝ) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- 二つの Bloch ベクトルのなす角 γ ∈ [0,π] -/
noncomputable def blochAngle (θ₁ φ₁ θ₂ φ₂ : ℝ) : ℝ :=
  Real.arccos (dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂))

/-! ### Bloch ベクトルの幾何 -/

/-- Bloch ベクトルは単位ベクトル -/
theorem blochVec_dot_self (θ φ : ℝ) : dot3 (blochVec θ φ) (blochVec θ φ) = 1 := by
  have hφ := Real.sin_sq_add_cos_sq φ
  have hθ := Real.sin_sq_add_cos_sq θ
  show Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ)
      + Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ)
      + Real.cos θ * Real.cos θ = 1
  linear_combination (Real.sin θ ^ 2) * hφ + hθ

/-- Bloch ベクトルのドット積の明示式 -/
theorem blochVec_dot (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂)
      = Real.sin θ₁ * Real.sin θ₂ * Real.cos (φ₂ - φ₁)
        + Real.cos θ₁ * Real.cos θ₂ := by
  show Real.sin θ₁ * Real.cos φ₁ * (Real.sin θ₂ * Real.cos φ₂)
      + Real.sin θ₁ * Real.sin φ₁ * (Real.sin θ₂ * Real.sin φ₂)
      + Real.cos θ₁ * Real.cos θ₂ = _
  rw [Real.cos_sub]
  ring

/-! ### Bloch 状態は単位ベクトル -/

/-- Bloch 状態は単位ベクトル -/
theorem blochState_unit (θ φ : ℝ) : normSq2 (blochState θ φ) = 1 := by
  have h1 : Complex.normSq ((Real.cos (θ / 2) : ℂ)) = Real.cos (θ / 2) ^ 2 := by
    rw [Complex.normSq_ofReal]; ring
  have h2 : Complex.normSq (Complex.exp (↑φ * Complex.I) * (Real.sin (θ / 2) : ℂ))
      = Real.sin (θ / 2) ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_eq_abs, Complex.abs_exp_ofReal_mul_I,
      Complex.normSq_ofReal]
    ring
  show Complex.normSq ((Real.cos (θ / 2) : ℂ))
      + Complex.normSq (Complex.exp (↑φ * Complex.I) * (Real.sin (θ / 2) : ℂ)) = 1
  rw [h1, h2]
  exact Real.cos_sq_add_sin_sq _

/-- 北極の Bloch 状態は基底状態 e₁ -/
theorem blochState_zero (φ : ℝ) : blochState 0 φ = ![1, 0] := by
  funext i
  fin_cases i <;> simp [blochState]

/-! ### 補助補題 -/

/-- e^{iφ} の共役は e^{-iφ} -/
theorem star_exp_ofReal_mul_I (φ : ℝ) :
    star (Complex.exp (↑φ * Complex.I)) = Complex.exp (↑(-φ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

/-- 実数の共役はそれ自身 -/
theorem star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def]; exact Complex.conj_ofReal r

/-- ↑X + ↑Y·i のノルム二乗 -/
theorem normSq_ofReal_add_mul_I (X Y : ℝ) :
    Complex.normSq (↑X + ↑Y * Complex.I) = X ^ 2 + Y ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring

/-- 半角公式 cos²(x/2) = (1 + cos x)/2 -/
theorem cos_sq_half (x : ℝ) : Real.cos (x / 2) ^ 2 = (1 + Real.cos x) / 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

/-! ### 内積と重なり -/

/-- Bloch 状態同士の内積の明示式 -/
theorem blochState_ip (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    ip2 (blochState θ₁ φ₁) (blochState θ₂ φ₂)
      = ↑(Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2)
          + Real.cos (φ₂ - φ₁) * (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)))
        + ↑(Real.sin (φ₂ - φ₁) * (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)))
          * Complex.I := by
  have hexp : Complex.exp (↑(φ₂ - φ₁) * Complex.I)
      = ↑(Real.cos (φ₂ - φ₁)) + ↑(Real.sin (φ₂ - φ₁)) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (↑(-φ₁) * Complex.I) * Complex.exp (↑φ₂ * Complex.I)
      = Complex.exp (↑(φ₂ - φ₁) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hregroup : (Real.sin (θ₁ / 2) : ℂ) * Complex.exp (↑(-φ₁) * Complex.I)
        * (Complex.exp (↑φ₂ * Complex.I) * (Real.sin (θ₂ / 2) : ℂ))
      = (Complex.exp (↑(-φ₁) * Complex.I) * Complex.exp (↑φ₂ * Complex.I))
        * ((Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ)) := by ring
  show star ((Real.cos (θ₁ / 2) : ℂ)) * (Real.cos (θ₂ / 2) : ℂ)
      + star (Complex.exp (↑φ₁ * Complex.I) * (Real.sin (θ₁ / 2) : ℂ))
        * (Complex.exp (↑φ₂ * Complex.I) * (Real.sin (θ₂ / 2) : ℂ)) = _
  rw [star_mul, star_exp_ofReal_mul_I, star_ofReal', star_ofReal']
  rw [hregroup, hexp2, hexp]
  push_cast
  ring

/-- 重なりは Bloch ベクトルの内積だけの関数: |⟨ψ₁|ψ₂⟩|² = (1 + n₁·n₂)/2 -/
theorem bloch_overlap (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    overlapNorm (blochState θ₁ φ₁) (blochState θ₂ φ₂)
      = (1 + dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂)) / 2 := by
  have hns : Complex.normSq (ip2 (blochState θ₁ φ₁) (blochState θ₂ φ₂))
      = (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2)
          + Real.cos (φ₂ - φ₁) * (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2))) ^ 2
        + (Real.sin (φ₂ - φ₁) * (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2))) ^ 2 := by
    rw [blochState_ip, normSq_ofReal_add_mul_I]
  have e1 : Real.sin θ₁ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := by
    have h := Real.sin_two_mul (θ₁ / 2)
    rwa [show 2 * (θ₁ / 2) = θ₁ by ring] at h
  have e2 : Real.cos θ₁ = 2 * Real.cos (θ₁ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ₁ / 2)
    rwa [show 2 * (θ₁ / 2) = θ₁ by ring] at h
  have e3 : Real.sin θ₂ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := by
    have h := Real.sin_two_mul (θ₂ / 2)
    rwa [show 2 * (θ₂ / 2) = θ₂ by ring] at h
  have e4 : Real.cos θ₂ = 2 * Real.cos (θ₂ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ₂ / 2)
    rwa [show 2 * (θ₂ / 2) = θ₂ by ring] at h
  have e5 := Real.sin_sq_add_cos_sq (θ₁ / 2)
  have e6 := Real.sin_sq_add_cos_sq (θ₂ / 2)
  have e7 := Real.sin_sq_add_cos_sq (φ₂ - φ₁)
  rw [overlapNorm, blochState_unit, blochState_unit, mul_one, div_one, hns, blochVec_dot,
    e1, e2, e3, e4]
  linear_combination
    (Real.sin (θ₁ / 2) ^ 2 * Real.sin (θ₂ / 2) ^ 2) * e7
      + (Real.sin (θ₂ / 2) ^ 2) * e5
      + (1 - Real.cos (θ₁ / 2) ^ 2) * e6

/-- 自己重なりは 1 -/
theorem bloch_overlap_self (θ φ : ℝ) :
    overlapNorm (blochState θ φ) (blochState θ φ) = 1 := by
  rw [bloch_overlap, blochVec_dot_self]
  norm_num

/-! ### 対蹠点と直交 -/

/-- 対蹠点の Bloch ベクトルのドット積は −1 -/
theorem blochVec_dot_antipodal (θ φ : ℝ) :
    dot3 (blochVec θ φ) (blochVec (Real.pi - θ) (φ + Real.pi)) = -1 := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [blochVec_dot, Real.sin_pi_sub, Real.cos_pi_sub]
  have hcos : Real.cos (φ + Real.pi - φ) = -1 := by
    rw [show φ + Real.pi - φ = Real.pi by ring, Real.cos_pi]
  rw [hcos]
  linear_combination -h

/-- 対蹠点の Bloch 状態は直交する -/
theorem bloch_overlap_antipodal (θ φ : ℝ) :
    overlapNorm (blochState θ φ) (blochState (Real.pi - θ) (φ + Real.pi)) = 0 := by
  rw [bloch_overlap, blochVec_dot_antipodal]
  norm_num

/-! ### 重なりと Bloch 角 -/

/-- 重なり = cos²(γ/2)。γ は Bloch ベクトルのなす角 -/
theorem bloch_overlap_cos_half (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    overlapNorm (blochState θ₁ φ₁) (blochState θ₂ φ₂)
      = Real.cos (blochAngle θ₁ φ₁ θ₂ φ₂ / 2) ^ 2 := by
  have hle : overlapNorm (blochState θ₁ φ₁) (blochState θ₂ φ₂) ≤ 1 :=
    overlapNorm_le_one _ _
      (by rw [blochState_unit]; norm_num) (by rw [blochState_unit]; norm_num)
  have hnn : 0 ≤ overlapNorm (blochState θ₁ φ₁) (blochState θ₂ φ₂) :=
    overlapNorm_nonneg _ _
  have hov := bloch_overlap θ₁ φ₁ θ₂ φ₂
  have hdot1 : -1 ≤ dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂) := by linarith
  have hdot2 : dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂) ≤ 1 := by linarith
  rw [bloch_overlap, blochAngle, cos_sq_half, Real.cos_arccos hdot1 hdot2]

/-- Q5 の内積と Q4 の内積は Fin 2 では同じ -/
theorem innC_eq_ip2 (ψ φ : Fin 2 → ℂ) : CFT.Q5.innC ψ φ = ip2 ψ φ := by
  simp [CFT.Q5.innC, ip2, Fin.sum_univ_two, Complex.star_def]

/-- FS 距離は Bloch 角の半分: d(ψ₁,ψ₂) = γ/2 -/
theorem bloch_fsDist (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    CFT.Q5.fsDist (blochState θ₁ φ₁) (blochState θ₂ φ₂)
      = blochAngle θ₁ φ₁ θ₂ φ₂ / 2 := by
  have hdot : -1 ≤ dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂)
      ∧ dot3 (blochVec θ₁ φ₁) (blochVec θ₂ φ₂) ≤ 1 := by
    have hov := bloch_overlap θ₁ φ₁ θ₂ φ₂
    have hle := overlapNorm_le_one (blochState θ₁ φ₁) (blochState θ₂ φ₂)
      (by rw [blochState_unit]; norm_num) (by rw [blochState_unit]; norm_num)
    have hnn := overlapNorm_nonneg (blochState θ₁ φ₁) (blochState θ₂ φ₂)
    constructor <;> linarith
  have hγ : 0 ≤ blochAngle θ₁ φ₁ θ₂ φ₂ ∧ blochAngle θ₁ φ₁ θ₂ φ₂ ≤ Real.pi := by
    rw [blochAngle]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have habs : Complex.abs (ip2 (blochState θ₁ φ₁) (blochState θ₂ φ₂))
      = Real.cos (blochAngle θ₁ φ₁ θ₂ φ₂ / 2) := by
    have hsq : Complex.abs (ip2 (blochState θ₁ φ₁) (blochState θ₂ φ₂)) ^ 2
        = Real.cos (blochAngle θ₁ φ₁ θ₂ φ₂ / 2) ^ 2 := by
      rw [Complex.sq_abs]
      have h1 : Complex.normSq (ip2 (blochState θ₁ φ₁) (blochState θ₂ φ₂))
          = overlapNorm (blochState θ₁ φ₁) (blochState θ₂ φ₂) := by
        rw [overlapNorm, blochState_unit, blochState_unit, mul_one, div_one]
      rw [h1, bloch_overlap_cos_half]
    have hnn1 : 0 ≤ Complex.abs (ip2 (blochState θ₁ φ₁) (blochState θ₂ φ₂)) := by
      rw [Complex.abs_apply]; exact Real.sqrt_nonneg _
    have hnn2 : 0 ≤ Real.cos (blochAngle θ₁ φ₁ θ₂ φ₂ / 2) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have h1 := hγ.1
        have hpi := Real.pi_nonneg
        linarith
      · have h2 := hγ.2
        have hpi := Real.pi_nonneg
        linarith
    exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
  rw [CFT.Q5.fsDist, innC_eq_ip2, habs, Real.arccos_cos]
  · have h1 := hγ.1
    have hpi := Real.pi_nonneg
    linarith
  · have h2 := hγ.2
    have hpi := Real.pi_nonneg
    linarith

/-- 北極からの FS 距離は θ/2 -/
theorem bloch_fsDist_north_pole {θ φ₁ φ₂ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    CFT.Q5.fsDist (blochState 0 φ₁) (blochState θ φ₂) = θ / 2 := by
  rw [bloch_fsDist]
  have hdot : dot3 (blochVec 0 φ₁) (blochVec θ φ₂) = Real.cos θ := by
    rw [blochVec_dot]
    simp
  rw [blochAngle, hdot, Real.arccos_cos hθ0 hθπ]

/-! ### 子午線に沿う FS 計量の 1/4 倍 -/

/-- 子午線の実数値パラメトライズ z(t) = tan(t/2) -/
noncomputable def meridian (t : ℝ) : ℝ := Real.tan (t / 2)

/-- 子午線の微分 -/
theorem meridian_hasDerivAt {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    HasDerivAt meridian (1 / (2 * Real.cos (t / 2) ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have h2 := (Real.hasDerivAt_tan ht).comp t h1
  have h3 : (1 / Real.cos (t / 2) ^ 2) * (1 / 2) = 1 / (2 * Real.cos (t / 2) ^ 2) := by
    rw [div_mul_div_comm, one_mul, mul_comm]
  rw [h3] at h2
  exact h2

/-- 子午線の導関数の値 -/
theorem meridian_deriv {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    deriv meridian t = 1 / (2 * Real.cos (t / 2) ^ 2) :=
  (meridian_hasDerivAt ht).deriv

/-- 1 + tan²(t/2) = 1/cos²(t/2) -/
theorem meridian_one_add_sq {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    1 + meridian t ^ 2 = 1 / Real.cos (t / 2) ^ 2 := by
  have hc2 : Real.cos (t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  show 1 + Real.tan (t / 2) ^ 2 = 1 / Real.cos (t / 2) ^ 2
  rw [Real.tan_eq_sin_div_cos, div_pow, eq_div_iff hc2, add_mul, one_mul,
    div_mul_cancel₀ _ hc2]
  exact Real.cos_sq_add_sin_sq _

/-- 子午線に沿う FS 線素は ds = dt/2: √(fsCoeff)·|z'| = 1/2 -/
theorem meridian_fs_speed {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    Real.sqrt (fsCoeff (↑(meridian t))) * |deriv meridian t| = 1 / 2 := by
  have hc2 : (0:ℝ) < Real.cos (t / 2) ^ 2 := sq_pos_of_ne_zero ht
  have hc2' : Real.cos (t / 2) ^ 2 ≠ 0 := ne_of_gt hc2
  have hm : Complex.normSq (↑(meridian t) : ℂ) = meridian t ^ 2 := by
    rw [Complex.normSq_ofReal]; ring
  rw [meridian_deriv ht, fsCoeff, hm, meridian_one_add_sq ht]
  have h1 : (1:ℝ) / (1 / Real.cos (t / 2) ^ 2) ^ 2 = (Real.cos (t / 2) ^ 2) ^ 2 := by
    rw [one_div, one_div, inv_pow, inv_inv]
  rw [h1, Real.sqrt_sq (le_of_lt hc2)]
  rw [abs_of_pos (div_pos one_pos (mul_pos (by norm_num : (0:ℝ) < 2) hc2))]
  rw [mul_one_div, div_eq_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hc2')]
  ring

/-- 北極からの子午線の FS 弧長は θ/2 -/
theorem meridian_fs_length {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∫ t in (0)..θ, Real.sqrt (fsCoeff (↑(meridian t))) * |deriv meridian t|
      = θ / 2 := by
  have hcong : Set.EqOn
      (fun t => Real.sqrt (fsCoeff (↑(meridian t))) * |deriv meridian t|)
      (fun _ => (1:ℝ) / 2) (Set.uIcc 0 θ) := by
    intro t ht
    apply meridian_fs_speed
    have htmem : t ∈ Set.Ioo (-Real.pi) Real.pi := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · have hpi := Real.pi_pos
          linarith
        · linarith [hθ.2]
      · constructor
        · linarith [hθ.1]
        · have hpi := Real.pi_pos
          linarith
    have ht2 : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [htmem.1, htmem.2, Real.pi_pos]
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ht2)
  rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  ring

end CFT.Q4
