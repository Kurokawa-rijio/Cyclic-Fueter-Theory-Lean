/-
Q3:水素原子 ― Fock の立体射影、第20段(超球座標での Δ_{S³} の全表示と
ambient 表示の同一視、一般の滑らかな f に対する橋・第1段)

命題帳 Q3 の残りだった「一般の関数に対する LB の発散形と ambient 表示との
同一視(全表示への拡張)」の第1段。g(χ, θ, φ) = f(ξ₀, ξ₁, ξ₂, ξ₃)
(f : (Fin 4 → ℝ) → ℝ) に対し、座標表示 coordLapFull と ambient 表示
  ambLapFull f ξ = Σᵢ f_ii − Σ_{i,j} ξ_i ξ_j f_ij − 3 Σᵢ ξ_i f_i
の同一視を目指す。第14段の軸対称版では差が sin χ cos χ cos θ · (f_uv − f_vu)
となって Clairaut が要ったが、全表示では sympy による照合で差が恒等的に
0 になることが分かった。理由は計量恒等式
  ∂χξ_i ∂χξ_j + (1/sin²χ)(∂θξ_i ∂θξ_j + (1/sin²θ) ∂φξ_i ∂φξ_j)
    = δ_ij − ξ_i ξ_j
が「行列として」成り立つためで、混合偏微分の順序の問題がそもそも現れない。
すなわち全表示への橋は Clairaut の仮定なしで成り立つ。本段ではその第1段
として、4 変数の偏微分・fderiv の表示・χ/θ/φ 方向の 1 階連鎖律と、橋の
代数核である計量恒等式・ξ_i の固有値 −3 を形式化する。主定理
coordLapFull g = ambLapFull f は第2段(2 階連鎖律と組立て)に回す。

* 数値・代数照合(2026-11-25):計量恒等式の係数行列 C = 0 と B_i = −3ξ_i を
  sympy で記号的に確認。f = ξ₀²ξ₁ + ξ₂ξ₃²、ξ₀ξ₁ξ₂ξ₃ + ξ₁³、
  ξ₁sin ξ₀ + ξ₂² の 3 例で coordLapFull と ambLapFull の数値が一致
  (誤差 ~1e-16、`/tmp/q3_20_num.py`)。フロートの桁は証明に使わず、
  Lean の定理が本体。
-/
import CFT.Quantum.Q3SphericalLaplacianPhi
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace CFT.Q3

/-! ### 超球座標とその微分 -/

/-- 超球座標 ξ(χ, θ, φ) : S³ ⊂ ℝ⁴. -/
noncomputable def sphCoord (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![Real.cos χ, Real.sin χ * Real.sin θ * Real.cos φ,
    Real.sin χ * Real.sin θ * Real.sin φ, Real.sin χ * Real.cos θ]

/-- ξ の χ 微分. -/
noncomputable def dChiVec (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin χ, Real.cos χ * Real.sin θ * Real.cos φ,
    Real.cos χ * Real.sin θ * Real.sin φ, Real.cos χ * Real.cos θ]

/-- ξ の θ 微分. -/
noncomputable def dThetaVec (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![0, Real.sin χ * Real.cos θ * Real.cos φ,
    Real.sin χ * Real.cos θ * Real.sin φ, Real.sin χ * (-Real.sin θ)]

/-- ξ の φ 微分. -/
noncomputable def dPhiVec (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![0, Real.sin χ * Real.sin θ * (-Real.sin φ),
    Real.sin χ * Real.sin θ * Real.cos φ, 0]

/-- ξ の χ 2 階微分 (= −ξ). -/
noncomputable def d2ChiVec (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![-Real.cos χ, -Real.sin χ * Real.sin θ * Real.cos φ,
    -Real.sin χ * Real.sin θ * Real.sin φ, -Real.sin χ * Real.cos θ]

/-- ξ の θ 2 階微分. -/
noncomputable def d2ThetaVec (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![0, -Real.sin χ * Real.sin θ * Real.cos φ,
    -Real.sin χ * Real.sin θ * Real.sin φ, -Real.sin χ * Real.cos θ]

/-- ξ の φ 2 階微分. -/
noncomputable def d2PhiVec (χ θ φ : ℝ) : Fin 4 → ℝ :=
  ![0, -Real.sin χ * Real.sin θ * Real.cos φ,
    -Real.sin χ * Real.sin θ * Real.sin φ, 0]

/-! ### 4 変数関数の偏微分と ambient 表示 -/

/-- i 方向の偏微分. -/
noncomputable def partialI (f : (Fin 4 → ℝ) → ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- 2 階偏微分 f_ij. -/
noncomputable def partialIJ (f : (Fin 4 → ℝ) → ℝ) (i j : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t => partialI f i (Function.update x j t)) (x j)

/-- ambient 表示の全表示版:
    Σᵢ f_ii − Σ_{i,j} ξ_i ξ_j f_ij − 3 Σᵢ ξ_i f_i. -/
noncomputable def ambLapFull (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (∑ i, partialIJ f i i x)
    - (∑ i, ∑ j, x i * x j * partialIJ f i j x)
    - 3 * ∑ i, x i * partialI f i x

/-! ### 4 変数関数の fderiv と偏微分 -/

/-- fderiv を基底ベクトルでの偏微分で表す(4 変数版). -/
theorem fderiv_apply4 (G : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ)
    (hG : DifferentiableAt ℝ G p)
    (hGi : ∀ i, DifferentiableAt ℝ (fun t => G (Function.update p i t)) (p i))
    (v : Fin 4 → ℝ) :
    fderiv ℝ G p v
      = ∑ i, v i * deriv (fun t => G (Function.update p i t)) (p i) := by
  have hsingle : ∀ i, fderiv ℝ G p ((Pi.single i (1 : ℝ) : Fin 4 → ℝ))
      = deriv (fun t => G (Function.update p i t)) (p i) := by
    intro i
    have hα : HasDerivAt (fun (t : ℝ) => p + t • (Pi.single i (1 : ℝ) : Fin 4 → ℝ))
        ((Pi.single i (1 : ℝ) : Fin 4 → ℝ)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((Pi.single i (1 : ℝ) : Fin 4 → ℝ))).const_add p
      simpa using h
    have hcomp : HasDerivAt (fun t => G (Function.update p i (p i + t)))
        (fderiv ℝ G p ((Pi.single i (1 : ℝ) : Fin 4 → ℝ))) 0 := by
      have hc : HasDerivAt (G ∘ fun (t : ℝ) => p + t • (Pi.single i (1 : ℝ) : Fin 4 → ℝ))
          (fderiv ℝ G p ((Pi.single i (1 : ℝ) : Fin 4 → ℝ))) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hα (by simp)
      simp only [Function.comp_apply] at hc
      have heq : ∀ t : ℝ, p + t • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)
          = Function.update p i (p i + t) := by
        intro t
        funext j
        by_cases hji : j = i
        · subst hji
          simp [Pi.single_eq_same]
        · rw [Function.update_noteq hji]
          simp [Pi.single_eq_of_ne hji]
      simpa only [heq] using hc
    have hslice : HasDerivAt (fun t => G (Function.update p i (p i + t)))
        (deriv (fun t => G (Function.update p i t)) (p i)) 0 := by
      have hc := HasDerivAt.comp_of_eq 0 (hGi i).hasDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add (p i)) (by simp)
      simpa using hc
    exact hcomp.unique hslice
  have hdecomp : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  conv_lhs => rw [hdecomp, map_sum]
  simp only [map_smul, hsingle, smul_eq_mul]

/-! ### χ/θ/φ 方向の連鎖律(1 階) -/

/-- χ 方向の連鎖律:経路 t ↦ ξ(t, θ, φ) に沿う微分. -/
theorem deriv_comp_chi4 (G : (Fin 4 → ℝ) → ℝ) (θ φ : ℝ)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ G p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => G (Function.update p i t)) (p i))
    (χ : ℝ) :
    deriv (fun t => G (sphCoord t θ φ)) χ
      = ∑ i, partialI G i (sphCoord χ θ φ) * dChiVec χ θ φ i := by
  have hγ : HasDerivAt (fun t => sphCoord t θ φ) (dChiVec χ θ φ) χ := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i <;>
      simp only [sphCoord, dChiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first
        | exact Real.hasDerivAt_cos χ
        | exact ((Real.hasDerivAt_sin χ).mul_const (Real.sin θ)).mul_const (Real.cos φ)
        | exact ((Real.hasDerivAt_sin χ).mul_const (Real.sin θ)).mul_const (Real.sin φ)
        | exact (Real.hasDerivAt_sin χ).mul_const (Real.cos θ)
  have hcomp : HasDerivAt (G ∘ fun t => sphCoord t θ φ)
      (fderiv ℝ G (sphCoord χ θ φ) (dChiVec χ θ φ)) χ :=
    HasFDerivAt.comp_hasDerivAt χ (hG _).hasFDerivAt hγ
  have happ : fderiv ℝ G (sphCoord χ θ φ) (dChiVec χ θ φ)
      = ∑ i, partialI G i (sphCoord χ θ φ) * dChiVec χ θ φ i := by
    rw [fderiv_apply4 G _ (hG _) (hGi _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (dChiVec χ θ φ i)]
    rfl
  rw [happ] at hcomp
  exact hcomp.deriv

/-- θ 方向の連鎖律:経路 t ↦ ξ(χ, t, φ) に沿う微分. -/
theorem deriv_comp_theta4 (G : (Fin 4 → ℝ) → ℝ) (χ φ : ℝ)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ G p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => G (Function.update p i t)) (p i))
    (θ : ℝ) :
    deriv (fun t => G (sphCoord χ t φ)) θ
      = ∑ i, partialI G i (sphCoord χ θ φ) * dThetaVec χ θ φ i := by
  have hγ : HasDerivAt (fun t => sphCoord χ t φ) (dThetaVec χ θ φ) θ := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i <;>
      simp only [sphCoord, dThetaVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first
        | exact hasDerivAt_const θ _
        | exact ((Real.hasDerivAt_sin θ).const_mul (Real.sin χ)).mul_const (Real.cos φ)
        | exact ((Real.hasDerivAt_sin θ).const_mul (Real.sin χ)).mul_const (Real.sin φ)
        | exact (Real.hasDerivAt_cos θ).const_mul (Real.sin χ)
  have hcomp : HasDerivAt (G ∘ fun t => sphCoord χ t φ)
      (fderiv ℝ G (sphCoord χ θ φ) (dThetaVec χ θ φ)) θ :=
    HasFDerivAt.comp_hasDerivAt θ (hG _).hasFDerivAt hγ
  have happ : fderiv ℝ G (sphCoord χ θ φ) (dThetaVec χ θ φ)
      = ∑ i, partialI G i (sphCoord χ θ φ) * dThetaVec χ θ φ i := by
    rw [fderiv_apply4 G _ (hG _) (hGi _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (dThetaVec χ θ φ i)]
    rfl
  rw [happ] at hcomp
  exact hcomp.deriv

/-- φ 方向の連鎖律:経路 t ↦ ξ(χ, θ, t) に沿う微分. -/
theorem deriv_comp_phi4 (G : (Fin 4 → ℝ) → ℝ) (χ θ : ℝ)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ G p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => G (Function.update p i t)) (p i))
    (φ : ℝ) :
    deriv (fun t => G (sphCoord χ θ t)) φ
      = ∑ i, partialI G i (sphCoord χ θ φ) * dPhiVec χ θ φ i := by
  have hγ : HasDerivAt (fun t => sphCoord χ θ t) (dPhiVec χ θ φ) φ := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i <;>
      simp only [sphCoord, dPhiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first
        | exact hasDerivAt_const φ _
        | exact (Real.hasDerivAt_cos φ).const_mul (Real.sin χ * Real.sin θ)
        | exact (Real.hasDerivAt_sin φ).const_mul (Real.sin χ * Real.sin θ)
  have hcomp : HasDerivAt (G ∘ fun t => sphCoord χ θ t)
      (fderiv ℝ G (sphCoord χ θ φ) (dPhiVec χ θ φ)) φ :=
    HasFDerivAt.comp_hasDerivAt φ (hG _).hasFDerivAt hγ
  have happ : fderiv ℝ G (sphCoord χ θ φ) (dPhiVec χ θ φ)
      = ∑ i, partialI G i (sphCoord χ θ φ) * dPhiVec χ θ φ i := by
    rw [fderiv_apply4 G _ (hG _) (hGi _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (dPhiVec χ θ φ i)]
    rfl
  rw [happ] at hcomp
  exact hcomp.deriv

/-! ### 橋の代数核:計量恒等式と ξ_i の固有値 -/

/-- 計量恒等式:超球座標の微分の 2 次形式は接空間への射影 δ_ij − ξ_i ξ_j
    に等しい。これが全表示の橋で Clairaut が要らない理由である. -/
theorem sphCoord_metric (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) (i j : Fin 4) :
    dChiVec χ θ φ i * dChiVec χ θ φ j
      + (1 / Real.sin χ ^ 2)
        * (dThetaVec χ θ φ i * dThetaVec χ θ φ j
          + (1 / Real.sin θ ^ 2) * (dPhiVec χ θ φ i * dPhiVec χ θ φ j))
      = (if i = j then (1 : ℝ) else 0) - sphCoord χ θ φ i * sphCoord χ θ φ j := by
  have hcχ : Real.cos χ ^ 2 = 1 - Real.sin χ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq χ
    linarith
  have hcθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  have hcφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq φ
    linarith
  fin_cases i <;> fin_cases j <;>
    simp only [dChiVec, dThetaVec, dPhiVec, sphCoord, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Fin.isValue] <;>
    split_ifs with h <;> simp at h <;>
    field_simp <;>
    ring_nf <;>
    try simp only [hcχ, hcθ, hcφ] <;>
    ring

/-- ξ_i は Δ_{S³} の固有値 −3 の固有関数:座標ラプラシアンの 1 階・2 階の
    括弧が −3ξ_i になる. -/
theorem sphCoord_lap_xi (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) (i : Fin 4) :
    d2ChiVec χ θ φ i + 2 * (Real.cos χ / Real.sin χ) * dChiVec χ θ φ i
      + (1 / Real.sin χ ^ 2)
        * (d2ThetaVec χ θ φ i + (Real.cos θ / Real.sin θ) * dThetaVec χ θ φ i
          + (1 / Real.sin θ ^ 2) * d2PhiVec χ θ φ i)
      = -3 * sphCoord χ θ φ i := by
  have hcχ : Real.cos χ ^ 2 = 1 - Real.sin χ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq χ
    linarith
  have hcθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  have hcφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq φ
    linarith
  fin_cases i <;>
    simp only [d2ChiVec, dChiVec, d2ThetaVec, dThetaVec, d2PhiVec, sphCoord,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    field_simp <;>
    ring_nf <;>
    try simp only [hcχ, hcθ, hcφ] <;>
    ring

end CFT.Q3
