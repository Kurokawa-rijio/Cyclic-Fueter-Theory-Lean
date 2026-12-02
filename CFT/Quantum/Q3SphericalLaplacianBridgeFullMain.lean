/-
Q3:水素原子 ― Fock の立体射影、第21段(超球座標での Δ_{S³} の全表示と
ambient 表示の同一視、一般の滑らかな f に対する橋・第2段:主定理)

命題帳 Q3 の残りだった「一般の関数に対する全表示への橋」の第2段。第20段で
用意した 1 階連鎖律・計量恒等式・ξ_i の固有値 −3 を使い、2 階連鎖律を
経て主定理
  coordLapFull (fun χ θ φ => f (sphCoord χ θ φ)) χ θ φ
    = ambLapFull f (sphCoord χ θ φ)
を証明する。微分可能性の仮定は明示する:f 自身とそのスライス、さらに
1 階偏微分 partialI f i 自身とそのスライスの微分可能性(第2階連鎖律で
partialI f i に 1 階連鎖律を適用するために要る)。グローバルな C² 性
(ContDiff ℝ 2 f)からのこれらの仮定の導出は別段に残す。

* 数値・代数照合(2026-11-25):f = ξ₀²ξ₁ + ξ₂ξ₃²、ξ₀ξ₁ξ₂ξ₃ + ξ₁³、
  ξ₁sin ξ₀ + ξ₂²、ξ₀³−3ξ₀ξ₁² の 4 例で coordLapFull と ambLapFull の
  値が記号的に一致することを sympy で確認(`/tmp/q3_21_sympy.py`)。
  計量恒等式・ξ_i の固有値 −3・χ 方向の第2階連鎖律も同ファイルで確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3SphericalLaplacianBridgeFull

namespace CFT.Q3

/-! ### 超球座標の経路の微分(HasDerivAt 版) -/

/-- χ 方向の経路の微分. -/
theorem hasDerivAt_sphCoord_chi (θ φ χ : ℝ) :
    HasDerivAt (fun t => sphCoord t θ φ) (dChiVec χ θ φ) χ := by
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

/-- θ 方向の経路の微分. -/
theorem hasDerivAt_sphCoord_theta (χ φ θ : ℝ) :
    HasDerivAt (fun t => sphCoord χ t φ) (dThetaVec χ θ φ) θ := by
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

/-- φ 方向の経路の微分. -/
theorem hasDerivAt_sphCoord_phi (χ θ φ : ℝ) :
    HasDerivAt (fun t => sphCoord χ θ t) (dPhiVec χ θ φ) φ := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i <;>
    simp only [sphCoord, dPhiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first
      | exact hasDerivAt_const φ _
      | exact (Real.hasDerivAt_cos φ).const_mul (Real.sin χ * Real.sin θ)
      | exact (Real.hasDerivAt_sin φ).const_mul (Real.sin χ * Real.sin θ)

/-! ### 座標ベクトルの 2 階微分 -/

/-- dChiVec の χ 微分は d2ChiVec. -/
theorem hasDerivAt_dChiVec (θ φ χ : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => dChiVec t θ φ i) (d2ChiVec χ θ φ i) χ := by
  fin_cases i <;>
    simp only [dChiVec, d2ChiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first
      | exact (Real.hasDerivAt_sin χ).neg
      | simpa only [mul_neg, neg_mul] using
          ((Real.hasDerivAt_cos χ).mul_const (Real.sin θ)).mul_const (Real.cos φ)
      | simpa only [mul_neg, neg_mul] using
          ((Real.hasDerivAt_cos χ).mul_const (Real.sin θ)).mul_const (Real.sin φ)
      | simpa only [mul_neg, neg_mul] using
          (Real.hasDerivAt_cos χ).mul_const (Real.cos θ)

/-- dThetaVec の θ 微分は d2ThetaVec. -/
theorem hasDerivAt_dThetaVec (χ φ θ : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => dThetaVec χ t φ i) (d2ThetaVec χ θ φ i) θ := by
  fin_cases i <;>
    simp only [dThetaVec, d2ThetaVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first
      | exact hasDerivAt_const θ _
      | simpa only [mul_neg, neg_mul] using
          ((Real.hasDerivAt_cos θ).const_mul (Real.sin χ)).mul_const (Real.cos φ)
      | simpa only [mul_neg, neg_mul] using
          ((Real.hasDerivAt_cos θ).const_mul (Real.sin χ)).mul_const (Real.sin φ)
      | simpa only [mul_neg, neg_mul] using
          ((Real.hasDerivAt_sin θ).const_mul (Real.sin χ)).neg

/-- dPhiVec の φ 微分は d2PhiVec. -/
theorem hasDerivAt_dPhiVec (χ θ φ : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => dPhiVec χ θ t i) (d2PhiVec χ θ φ i) φ := by
  fin_cases i <;>
    simp only [dPhiVec, d2PhiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first
      | exact hasDerivAt_const φ _
      | simpa only [mul_neg, neg_mul] using
          (Real.hasDerivAt_sin φ).neg.const_mul (Real.sin χ * Real.sin θ)
      | simpa only [mul_neg, neg_mul] using
          (Real.hasDerivAt_cos φ).const_mul (Real.sin χ * Real.sin θ)

/-! ### 2 階連鎖律 -/

/-- χ 方向の 2 階連鎖律. -/
theorem deriv_deriv_comp_chi4 (f : (Fin 4 → ℝ) → ℝ) (θ φ : ℝ)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ f p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => f (Function.update p i t)) (p i))
    (hG1 : ∀ (i : Fin 4) (p : Fin 4 → ℝ), DifferentiableAt ℝ (partialI f i) p)
    (hG1i : ∀ (i : Fin 4) (p : Fin 4 → ℝ) (j : Fin 4),
      DifferentiableAt ℝ (fun t => partialI f i (Function.update p j t)) (p j))
    (χ : ℝ) :
    deriv (deriv (fun t => f (sphCoord t θ φ))) χ
      = (∑ i, ∑ j, partialIJ f i j (sphCoord χ θ φ)
          * dChiVec χ θ φ i * dChiVec χ θ φ j)
        + ∑ i, partialI f i (sphCoord χ θ φ) * d2ChiVec χ θ φ i := by
  have hγ := hasDerivAt_sphCoord_chi θ φ χ
  have hfun : deriv (fun s => f (sphCoord s θ φ))
      = fun t => ∑ i, partialI f i (sphCoord t θ φ) * dChiVec t θ φ i :=
    funext fun t => deriv_comp_chi4 f θ φ hG hGi t
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      DifferentiableAt ℝ
        (fun t => partialI f i (sphCoord t θ φ) * dChiVec t θ φ i) χ := by
    intro i _
    apply DifferentiableAt.mul
    · exact (hG1 i _).comp χ hγ.differentiableAt
    · exact (hasDerivAt_dChiVec θ φ χ i).differentiableAt
  have hterm : ∀ i : Fin 4,
      deriv (fun t => partialI f i (sphCoord t θ φ) * dChiVec t θ φ i) χ
        = (∑ j, partialIJ f i j (sphCoord χ θ φ) * dChiVec χ θ φ j)
            * dChiVec χ θ φ i
          + partialI f i (sphCoord χ θ φ) * d2ChiVec χ θ φ i := by
    intro i
    have hmul : deriv (fun t => partialI f i (sphCoord t θ φ) * dChiVec t θ φ i) χ
        = deriv (fun t => partialI f i (sphCoord t θ φ)) χ * dChiVec χ θ φ i
          + partialI f i (sphCoord χ θ φ)
            * deriv (fun t => dChiVec t θ φ i) χ :=
      deriv_mul ((hG1 i _).comp χ hγ.differentiableAt)
        (hasDerivAt_dChiVec θ φ χ i).differentiableAt
    have h1 : deriv (fun t => partialI f i (sphCoord t θ φ)) χ
        = ∑ j, partialIJ f i j (sphCoord χ θ φ) * dChiVec χ θ φ j := by
      have h := deriv_comp_chi4 (partialI f i) θ φ (hG1 i) (hG1i i) χ
      have hIJ : ∀ j : Fin 4, partialI (partialI f i) j (sphCoord χ θ φ)
          = partialIJ f i j (sphCoord χ θ φ) := fun j => rfl
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      rw [hIJ j]
    rw [hmul, h1, (hasDerivAt_dChiVec θ φ χ i).deriv]
  rw [hfun, deriv_sum hdiff]
  simp only [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- θ 方向の 2 階連鎖律. -/
theorem deriv_deriv_comp_theta4 (f : (Fin 4 → ℝ) → ℝ) (χ φ : ℝ)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ f p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => f (Function.update p i t)) (p i))
    (hG1 : ∀ (i : Fin 4) (p : Fin 4 → ℝ), DifferentiableAt ℝ (partialI f i) p)
    (hG1i : ∀ (i : Fin 4) (p : Fin 4 → ℝ) (j : Fin 4),
      DifferentiableAt ℝ (fun t => partialI f i (Function.update p j t)) (p j))
    (θ : ℝ) :
    deriv (deriv (fun t => f (sphCoord χ t φ))) θ
      = (∑ i, ∑ j, partialIJ f i j (sphCoord χ θ φ)
          * dThetaVec χ θ φ i * dThetaVec χ θ φ j)
        + ∑ i, partialI f i (sphCoord χ θ φ) * d2ThetaVec χ θ φ i := by
  have hγ := hasDerivAt_sphCoord_theta χ φ θ
  have hfun : deriv (fun s => f (sphCoord χ s φ))
      = fun t => ∑ i, partialI f i (sphCoord χ t φ) * dThetaVec χ t φ i :=
    funext fun t => deriv_comp_theta4 f χ φ hG hGi t
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      DifferentiableAt ℝ
        (fun t => partialI f i (sphCoord χ t φ) * dThetaVec χ t φ i) θ := by
    intro i _
    apply DifferentiableAt.mul
    · exact (hG1 i _).comp θ hγ.differentiableAt
    · exact (hasDerivAt_dThetaVec χ φ θ i).differentiableAt
  have hterm : ∀ i : Fin 4,
      deriv (fun t => partialI f i (sphCoord χ t φ) * dThetaVec χ t φ i) θ
        = (∑ j, partialIJ f i j (sphCoord χ θ φ) * dThetaVec χ θ φ j)
            * dThetaVec χ θ φ i
          + partialI f i (sphCoord χ θ φ) * d2ThetaVec χ θ φ i := by
    intro i
    have hmul : deriv (fun t => partialI f i (sphCoord χ t φ) * dThetaVec χ t φ i) θ
        = deriv (fun t => partialI f i (sphCoord χ t φ)) θ * dThetaVec χ θ φ i
          + partialI f i (sphCoord χ θ φ)
            * deriv (fun t => dThetaVec χ t φ i) θ :=
      deriv_mul ((hG1 i _).comp θ hγ.differentiableAt)
        (hasDerivAt_dThetaVec χ φ θ i).differentiableAt
    have h1 : deriv (fun t => partialI f i (sphCoord χ t φ)) θ
        = ∑ j, partialIJ f i j (sphCoord χ θ φ) * dThetaVec χ θ φ j := by
      have h := deriv_comp_theta4 (partialI f i) χ φ (hG1 i) (hG1i i) θ
      have hIJ : ∀ j : Fin 4, partialI (partialI f i) j (sphCoord χ θ φ)
          = partialIJ f i j (sphCoord χ θ φ) := fun j => rfl
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      rw [hIJ j]
    rw [hmul, h1, (hasDerivAt_dThetaVec χ φ θ i).deriv]
  rw [hfun, deriv_sum hdiff]
  simp only [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- φ 方向の 2 階連鎖律. -/
theorem deriv_deriv_comp_phi4 (f : (Fin 4 → ℝ) → ℝ) (χ θ : ℝ)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ f p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => f (Function.update p i t)) (p i))
    (hG1 : ∀ (i : Fin 4) (p : Fin 4 → ℝ), DifferentiableAt ℝ (partialI f i) p)
    (hG1i : ∀ (i : Fin 4) (p : Fin 4 → ℝ) (j : Fin 4),
      DifferentiableAt ℝ (fun t => partialI f i (Function.update p j t)) (p j))
    (φ : ℝ) :
    deriv (deriv (fun t => f (sphCoord χ θ t))) φ
      = (∑ i, ∑ j, partialIJ f i j (sphCoord χ θ φ)
          * dPhiVec χ θ φ i * dPhiVec χ θ φ j)
        + ∑ i, partialI f i (sphCoord χ θ φ) * d2PhiVec χ θ φ i := by
  have hγ := hasDerivAt_sphCoord_phi χ θ φ
  have hfun : deriv (fun s => f (sphCoord χ θ s))
      = fun t => ∑ i, partialI f i (sphCoord χ θ t) * dPhiVec χ θ t i :=
    funext fun t => deriv_comp_phi4 f χ θ hG hGi t
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      DifferentiableAt ℝ
        (fun t => partialI f i (sphCoord χ θ t) * dPhiVec χ θ t i) φ := by
    intro i _
    apply DifferentiableAt.mul
    · exact (hG1 i _).comp φ hγ.differentiableAt
    · exact (hasDerivAt_dPhiVec χ θ φ i).differentiableAt
  have hterm : ∀ i : Fin 4,
      deriv (fun t => partialI f i (sphCoord χ θ t) * dPhiVec χ θ t i) φ
        = (∑ j, partialIJ f i j (sphCoord χ θ φ) * dPhiVec χ θ φ j)
            * dPhiVec χ θ φ i
          + partialI f i (sphCoord χ θ φ) * d2PhiVec χ θ φ i := by
    intro i
    have hmul : deriv (fun t => partialI f i (sphCoord χ θ t) * dPhiVec χ θ t i) φ
        = deriv (fun t => partialI f i (sphCoord χ θ t)) φ * dPhiVec χ θ φ i
          + partialI f i (sphCoord χ θ φ)
            * deriv (fun t => dPhiVec χ θ t i) φ :=
      deriv_mul ((hG1 i _).comp φ hγ.differentiableAt)
        (hasDerivAt_dPhiVec χ θ φ i).differentiableAt
    have h1 : deriv (fun t => partialI f i (sphCoord χ θ t)) φ
        = ∑ j, partialIJ f i j (sphCoord χ θ φ) * dPhiVec χ θ φ j := by
      have h := deriv_comp_phi4 (partialI f i) χ θ (hG1 i) (hG1i i) φ
      have hIJ : ∀ j : Fin 4, partialI (partialI f i) j (sphCoord χ θ φ)
          = partialIJ f i j (sphCoord χ θ φ) := fun j => rfl
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      rw [hIJ j]
    rw [hmul, h1, (hasDerivAt_dPhiVec χ θ φ i).deriv]
  rw [hfun, deriv_sum hdiff]
  simp only [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-! ### 組立て:2 階の和と 1 階の和 -/

/-- 2 階の和:計量恒等式により δ_ij − ξ_i ξ_j の形になる. -/
theorem sum_metric_partialIJ (f : (Fin 4 → ℝ) → ℝ) (χ θ φ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    (∑ i, ∑ j, partialIJ f i j (sphCoord χ θ φ)
        * dChiVec χ θ φ i * dChiVec χ θ φ j)
      + (1 / Real.sin χ ^ 2)
        * ((∑ i, ∑ j, partialIJ f i j (sphCoord χ θ φ)
            * dThetaVec χ θ φ i * dThetaVec χ θ φ j)
          + (1 / Real.sin θ ^ 2)
            * (∑ i, ∑ j, partialIJ f i j (sphCoord χ θ φ)
                * dPhiVec χ θ φ i * dPhiVec χ θ φ j))
      = ∑ i, ∑ j, ((if i = j then (1 : ℝ) else 0)
          - sphCoord χ θ φ i * sphCoord χ θ φ j)
          * partialIJ f i j (sphCoord χ θ φ) := by
  have hterm : ∀ i j : Fin 4,
      partialIJ f i j (sphCoord χ θ φ) * dChiVec χ θ φ i * dChiVec χ θ φ j
        + (1 / Real.sin χ ^ 2)
          * (partialIJ f i j (sphCoord χ θ φ)
              * dThetaVec χ θ φ i * dThetaVec χ θ φ j
            + (1 / Real.sin θ ^ 2)
              * (partialIJ f i j (sphCoord χ θ φ)
                  * dPhiVec χ θ φ i * dPhiVec χ θ φ j))
        = ((if i = j then (1 : ℝ) else 0)
            - sphCoord χ θ φ i * sphCoord χ θ φ j)
          * partialIJ f i j (sphCoord χ θ φ) := by
    intro i j
    have hm := sphCoord_metric χ θ φ hsin hsinθ i j
    linear_combination (partialIJ f i j (sphCoord χ θ φ)) * hm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact hterm i j

/-- 1 階の和:ξ_i の固有値 −3 により −3 Σ ξ_i f_i の形になる. -/
theorem sum_lap_partialI (f : (Fin 4 → ℝ) → ℝ) (χ θ φ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    (∑ i, partialI f i (sphCoord χ θ φ) * d2ChiVec χ θ φ i)
      + 2 * (Real.cos χ / Real.sin χ)
        * (∑ i, partialI f i (sphCoord χ θ φ) * dChiVec χ θ φ i)
      + (1 / Real.sin χ ^ 2)
        * ((∑ i, partialI f i (sphCoord χ θ φ) * d2ThetaVec χ θ φ i)
          + (Real.cos θ / Real.sin θ)
            * (∑ i, partialI f i (sphCoord χ θ φ) * dThetaVec χ θ φ i)
          + (1 / Real.sin θ ^ 2)
            * (∑ i, partialI f i (sphCoord χ θ φ) * d2PhiVec χ θ φ i))
      = ∑ i, (-3 * sphCoord χ θ φ i) * partialI f i (sphCoord χ θ φ) := by
  have hterm : ∀ i : Fin 4,
      partialI f i (sphCoord χ θ φ) * d2ChiVec χ θ φ i
        + 2 * (Real.cos χ / Real.sin χ)
          * (partialI f i (sphCoord χ θ φ) * dChiVec χ θ φ i)
        + (1 / Real.sin χ ^ 2)
          * (partialI f i (sphCoord χ θ φ) * d2ThetaVec χ θ φ i
            + (Real.cos θ / Real.sin θ)
              * (partialI f i (sphCoord χ θ φ) * dThetaVec χ θ φ i)
            + (1 / Real.sin θ ^ 2)
              * (partialI f i (sphCoord χ θ φ) * d2PhiVec χ θ φ i))
        = (-3 * sphCoord χ θ φ i) * partialI f i (sphCoord χ θ φ) := by
    intro i
    have hl := sphCoord_lap_xi χ θ φ hsin hsinθ i
    linear_combination (partialI f i (sphCoord χ θ φ)) * hl
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hterm i

/-! ### 主定理 -/

/-- 主定理:一般の滑らかな f に対し、超球座標の全表示のラプラシアンは
    ambient 表示に等しい(Clairaut の仮定なし). -/
theorem coordLapFull_eq_ambLapFull (f : (Fin 4 → ℝ) → ℝ) (χ θ φ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hG : ∀ p : Fin 4 → ℝ, DifferentiableAt ℝ f p)
    (hGi : ∀ (p : Fin 4 → ℝ) (i : Fin 4),
      DifferentiableAt ℝ (fun t => f (Function.update p i t)) (p i))
    (hG1 : ∀ (i : Fin 4) (p : Fin 4 → ℝ), DifferentiableAt ℝ (partialI f i) p)
    (hG1i : ∀ (i : Fin 4) (p : Fin 4 → ℝ) (j : Fin 4),
      DifferentiableAt ℝ (fun t => partialI f i (Function.update p j t)) (p j)) :
    coordLapFull (fun χ θ φ => f (sphCoord χ θ φ)) χ θ φ
      = ambLapFull f (sphCoord χ θ φ) := by
  have hM := sum_metric_partialIJ f χ θ φ hsin hsinθ
  have hL := sum_lap_partialI f χ θ φ hsin hsinθ
  have hdiag : (∑ i, ∑ j, ((if i = j then (1 : ℝ) else 0)
        - sphCoord χ θ φ i * sphCoord χ θ φ j)
        * partialIJ f i j (sphCoord χ θ φ))
      = (∑ i, partialIJ f i i (sphCoord χ θ φ))
        - ∑ i, ∑ j, sphCoord χ θ φ i * sphCoord χ θ φ j
            * partialIJ f i j (sphCoord χ θ φ) := by
    have h1 : ∀ i j : Fin 4,
        ((if i = j then (1 : ℝ) else 0)
          - sphCoord χ θ φ i * sphCoord χ θ φ j)
          * partialIJ f i j (sphCoord χ θ φ)
          = (if i = j then (1 : ℝ) else 0) * partialIJ f i j (sphCoord χ θ φ)
            - sphCoord χ θ φ i * sphCoord χ θ φ j
              * partialIJ f i j (sphCoord χ θ φ) := fun i j => by ring
    simp only [h1, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have h2 : ∀ j : Fin 4,
        (if i = j then (1 : ℝ) else 0) * partialIJ f i j (sphCoord χ θ φ)
          = if j = i then partialIJ f i j (sphCoord χ θ φ) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp
      · have h : i ≠ j := fun hh => hji hh.symm
        simp [hji, h]
    simp only [h2]
    rw [Finset.sum_ite_eq' Finset.univ i (fun j => partialIJ f i j (sphCoord χ θ φ))]
    simp
  have h3 : (∑ i, (-3 * sphCoord χ θ φ i) * partialI f i (sphCoord χ θ φ))
      = -3 * ∑ i, sphCoord χ θ φ i * partialI f i (sphCoord χ θ φ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcoord : coordLapFull (fun χ θ φ => f (sphCoord χ θ φ)) χ θ φ
      = deriv (deriv (fun t => f (sphCoord t θ φ))) χ
        + 2 * (Real.cos χ / Real.sin χ) * deriv (fun t => f (sphCoord t θ φ)) χ
        + (1 / Real.sin χ ^ 2)
          * (deriv (deriv (fun t => f (sphCoord χ t φ))) θ
            + (Real.cos θ / Real.sin θ) * deriv (fun t => f (sphCoord χ t φ)) θ
            + (1 / Real.sin θ ^ 2)
              * deriv (deriv (fun t => f (sphCoord χ θ t))) φ) := rfl
  have hamb : ambLapFull f (sphCoord χ θ φ)
      = (∑ i, partialIJ f i i (sphCoord χ θ φ))
        - (∑ i, ∑ j, sphCoord χ θ φ i * sphCoord χ θ φ j
            * partialIJ f i j (sphCoord χ θ φ))
        - 3 * ∑ i, sphCoord χ θ φ i * partialI f i (sphCoord χ θ φ) := rfl
  rw [hcoord, hamb,
    deriv_deriv_comp_chi4 f θ φ hG hGi hG1 hG1i χ,
    deriv_comp_chi4 f θ φ hG hGi χ,
    deriv_deriv_comp_theta4 f χ φ hG hGi hG1 hG1i θ,
    deriv_comp_theta4 f χ φ hG hGi θ,
    deriv_deriv_comp_phi4 f χ θ hG hGi hG1 hG1i φ]
  linear_combination hM + hL + hdiag + h3

end CFT.Q3
