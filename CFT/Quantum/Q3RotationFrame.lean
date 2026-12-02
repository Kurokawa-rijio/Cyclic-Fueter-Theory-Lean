/-
Q3:水素原子 ― 第45段(波束上の期待値としての古典対応・第15段:
⟨r̂⟩ の等方閉形のための正規直交枠による極軸の回転)

等方的な場合 σ₀=σ₁=σ₂=σ, a = |x₀| について、3次元ガウス波束の密度は
  (2πσ²)^(-3/2) exp(-|x-x₀|²/(2σ²)).
x₀ 方向を極軸に取る回転 (正規直交基底の第3ベクトルを x₀/a とする枠) により、
⟨r̂⟩ の期待値は中心が z 軸上 (a·e₂) にある場合と等しいことを示す。
すなわち ∫ q3RMeanIntegrand σ x₀ = ∫ q3RMeanIntegrand σ (a·e₂)。
第43段の動径組立てと第44段の球座標写像がそのまま入力になるのは次段。

sympy/scipy による照合 (/tmp/q3_45_sympy.py):
x₀=(1,2,3) と x₀=(0,0,√14) (a は同じ) で 3次元積分は一致し、
erf 閉形とも一致 (tplquad、箱 [-8,8]³ の切り捨て誤差 ~1e-4 以下)。
フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3SphericalMap
import CFT.Quantum.Q3RadialMean
import CFT.Quantum.Q3WavePacket3D
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

open Real MeasureTheory
open scoped Matrix

namespace CFT.Q3

/-- ⟨r̂⟩ の等方的な場合の被積分関数 (密度 × |x|) -/
noncomputable def q3RMeanIntegrand (σ : ℝ) (x₀ : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) *
    Real.exp (-(∑ i, (x i - x₀ i) ^ 2) / (2 * σ ^ 2))

/-- 等方的な場合の 3 次元波束の密度はガウス密度 -/
theorem q3_psi3_density_isotropic (σ : ℝ) (hσ : 0 < σ) (x₀ p₀ : Fin 3 → ℝ)
    (hbar : ℝ) (x : Fin 3 → ℝ) :
    Complex.normSq (q3Psi3 (fun _ => σ) x₀ p₀ hbar x)
      = (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) *
        Real.exp (-(∑ j, (x j - x₀ j) ^ 2) / (2 * σ ^ 2)) := by
  rw [q3_psi3_density]
  have h1 : ∀ j, Complex.normSq (q3Psi σ (x₀ j) (p₀ j) hbar (x j))
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(x j - x₀ j) ^ 2 / (2 * σ ^ 2)) :=
    fun j => q3_psi_density σ (x₀ j) (p₀ j) hbar (ne_of_gt hσ) (x j)
  simp only [h1]
  rw [Finset.prod_mul_distrib]
  have hpow : (∏ _j : Fin 3, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ))
      = (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2 * Real.pi * σ ^ 2)]
    congr 1
    norm_num
  have hexp : (∏ j, Real.exp (-(x j - x₀ j) ^ 2 / (2 * σ ^ 2)))
      = Real.exp (-(∑ j, (x j - x₀ j) ^ 2) / (2 * σ ^ 2)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hpow, hexp]

/-- 正規直交基底から作る回転行列 (列が基底ベクトル) -/
noncomputable def q3RotMatrix (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => b j i

/-- 回転行列は第 j 基底ベクトルを返す -/
theorem q3_rotMatrix_mulVec_single
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) :
    Matrix.mulVec (q3RotMatrix b) (Pi.single j (1 : ℝ)) = b j := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j
    (fun k _ hkj => by rw [Pi.single_eq_of_ne hkj, mul_zero]) (by simp)]
  simp [q3RotMatrix]

/-- 回転行列は直交行列: Mᵀ * M = 1 -/
theorem q3_rotMatrix_transpose_mul_self
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    (q3RotMatrix b)ᵀ * q3RotMatrix b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, q3RotMatrix, Matrix.of_apply]
  have hinner : inner (b i) (b j) = ∑ k, (b i) k * (b j) k := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [RCLike.inner_apply]
    simp
  rw [← hinner]
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- 回転行列は直交行列: M * Mᵀ = 1 -/
theorem q3_rotMatrix_mul_self_transpose
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    q3RotMatrix b * (q3RotMatrix b)ᵀ = 1 := by
  rw [Matrix.mul_eq_one_comm]
  exact q3_rotMatrix_transpose_mul_self b

/-- 回転行列の行列式は ±1 -/
theorem q3_rotMatrix_abs_det
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    |(q3RotMatrix b).det| = 1 := by
  have h1 : ((q3RotMatrix b).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det (q3_rotMatrix_transpose_mul_self b)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    rw [pow_two]
    exact h
  have h2 : (q3RotMatrix b).det = 1 ∨ (q3RotMatrix b).det = -1 := sq_eq_one_iff.mp h1
  rcases h2 with h | h <;> rw [h] <;> simp

/-- 回転行列はユークリッド長を保つ (Gram 行列による直接計算) -/
theorem q3_rotMatrix_norm_sq
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (x : Fin 3 → ℝ) :
    ∑ i, ((Matrix.mulVec (q3RotMatrix b) x) i) ^ 2 = ∑ i, (x i) ^ 2 := by
  have hgram : ∀ j k, ∑ i, (q3RotMatrix b) i j * (q3RotMatrix b) i k
      = if j = k then (1 : ℝ) else 0 := by
    intro j k
    have hinner : inner (b j) (b k) = ∑ i, (b j) i * (b k) i := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [RCLike.inner_apply]
      simp
    have hsum : ∑ i, (q3RotMatrix b) i j * (q3RotMatrix b) i k
        = ∑ i, (b j) i * (b k) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [q3RotMatrix, Matrix.of_apply]
    rw [hsum, ← hinner]
    exact orthonormal_iff_ite.mp b.orthonormal j k
  have hexpand : ∀ i, ((Matrix.mulVec (q3RotMatrix b) x) i) ^ 2
      = ∑ j, ∑ k, ((q3RotMatrix b) i j * x j) * ((q3RotMatrix b) i k * x k) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [pow_two, Finset.sum_mul_sum]
  calc ∑ i, ((Matrix.mulVec (q3RotMatrix b) x) i) ^ 2
      = ∑ i, ∑ j, ∑ k, ((q3RotMatrix b) i j * x j) * ((q3RotMatrix b) i k * x k) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hexpand i
    _ = ∑ j, ∑ k, ∑ i, ((q3RotMatrix b) i j * x j) * ((q3RotMatrix b) i k * x k) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, (x j * x k) * (∑ i, (q3RotMatrix b) i j * (q3RotMatrix b) i k) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ j, ∑ k, (x j * x k) * (if j = k then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [hgram j k]
    _ = ∑ j, (x j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl, mul_one, pow_two]
        · intro k _ hkj
          simp [if_neg (Ne.symm hkj)]
        · simp

/-- x₀/a を第3ベクトルとする正規直交基底が取れる -/
theorem q3_exists_frame {x₀ : Fin 3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hx₀ : ∑ i, (x₀ i) ^ 2 = a ^ 2) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b 2 = (1 / a) • x₀ := by
  set u : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ((1 / a) • x₀) with hu
  have hu_apply : ∀ i, u i = (1 / a) * x₀ i := by
    intro i
    show ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((1 / a) • x₀)) i = (1 / a) * x₀ i
    rfl
  have hnorm_u : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖u i‖ ^ 2 = 1 := by
      have hterm : ∀ i, ‖u i‖ ^ 2 = (1 / a) ^ 2 * (x₀ i) ^ 2 := by
        intro i
        rw [hu_apply i, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, hx₀,
        div_pow, one_pow, one_div_mul_cancel (pow_ne_zero 2 (ne_of_gt ha))]
    rw [hsum, Real.sqrt_one]
  have horth : Orthonormal ℝ (({2} : Set (Fin 3)).restrict (fun _ : Fin 3 => u)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · show ‖u‖ = 1
      exact hnorm_u
    · exfalso
      exact hij (Subtype.ext (by
        rw [Set.mem_singleton_iff.mp i.2, Set.mem_singleton_iff.mp j.2]))
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (ι := Fin 3)
    finrank_euclideanSpace horth
  exact ⟨b, hb 2 (by simp)⟩

/-- 回転行列は z 軸上のベクトル a·e₂ を x₀ に送る -/
theorem q3_rotMatrix_mulVec_axis {x₀ : Fin 3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hx₀ : ∑ i, (x₀ i) ^ 2 = a ^ 2)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : b 2 = (1 / a) • x₀) :
    Matrix.mulVec (q3RotMatrix b) (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) = x₀ := by
  have hsmul : Matrix.mulVec (q3RotMatrix b) (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
      = a • Matrix.mulVec (q3RotMatrix b) (Pi.single 2 (1 : ℝ)) := by
    simp only [← Matrix.toLin'_apply]
    exact map_smul _ _ _
  rw [hsmul, q3_rotMatrix_mulVec_single, hb, smul_smul,
    mul_one_div_cancel (ne_of_gt ha), one_smul]

/-- 転置は x₀ を z 軸上に送る -/
theorem q3_rotMatrix_transpose_mulVec_axis {x₀ : Fin 3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hx₀ : ∑ i, (x₀ i) ^ 2 = a ^ 2)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : b 2 = (1 / a) • x₀) :
    Matrix.mulVec (q3RotMatrix b)ᵀ x₀ = a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
  have h : Matrix.mulVec (q3RotMatrix b)ᵀ x₀
      = Matrix.mulVec (q3RotMatrix b)ᵀ
        (Matrix.mulVec (q3RotMatrix b) (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))) := by
    rw [q3_rotMatrix_mulVec_axis ha hx₀ b hb]
  rw [h, Matrix.mulVec_mulVec, q3_rotMatrix_transpose_mul_self, Matrix.one_mulVec]

/-- 極軸への回転と平行移動からなるアフィン写像 -/
noncomputable def q3RotAffine (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x₀ : Fin 3 → ℝ) (a : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun y => Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀

/-- その逆写像 -/
noncomputable def q3RotAffineInv (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x₀ : Fin 3 → ℝ) (a : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun x => Matrix.mulVec (q3RotMatrix b)ᵀ (x - x₀) + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)

/-- アフィン写像の左逆 -/
theorem q3_rotAffine_leftInverse (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x₀ : Fin 3 → ℝ) (a : ℝ) :
    Function.LeftInverse (q3RotAffineInv b x₀ a) (q3RotAffine b x₀ a) := by
  intro y
  show Matrix.mulVec (q3RotMatrix b)ᵀ
        (Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀ - x₀)
      + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = y
  rw [add_sub_cancel_right, Matrix.mulVec_mulVec, q3_rotMatrix_transpose_mul_self,
    Matrix.one_mulVec, sub_add_cancel]

/-- アフィン写像の右逆 -/
theorem q3_rotAffine_rightInverse (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x₀ : Fin 3 → ℝ) (a : ℝ) :
    Function.RightInverse (q3RotAffineInv b x₀ a) (q3RotAffine b x₀ a) := by
  intro x
  show Matrix.mulVec (q3RotMatrix b)
        (Matrix.mulVec (q3RotMatrix b)ᵀ (x - x₀) + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)
          - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀ = x
  rw [add_sub_cancel_right, Matrix.mulVec_mulVec, q3_rotMatrix_mul_self_transpose,
    Matrix.one_mulVec, sub_add_cancel]

/-- アフィン写像の微分は回転行列 -/
theorem q3_rotAffine_hasFDerivAt (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x₀ : Fin 3 → ℝ) (a : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (q3RotAffine b x₀ a)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))) y := by
  have hmul : ∀ z : Fin 3 → ℝ, HasFDerivAt (fun z => Matrix.mulVec (q3RotMatrix b) z)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))) z := by
    intro z
    have h := ContinuousLinearMap.hasFDerivAt
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))) (x := z)
    have hcoe : ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b)))
        = ⇑(Matrix.toLin' (q3RotMatrix b)) := by simp
    rw [hcoe] at h
    have hfun : (fun z => Matrix.mulVec (q3RotMatrix b) z)
        = ⇑(Matrix.toLin' (q3RotMatrix b)) := by
      funext w
      rw [Matrix.toLin'_apply]
    rw [hfun]
    exact h
  have hg : HasFDerivAt (fun z => Matrix.mulVec (q3RotMatrix b) z + x₀)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b)))
      (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) :=
    (hmul _).add_const x₀
  have hh : HasFDerivAt (fun y => y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) y := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
    have hfun : (fun y => id y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
        = (fun y => y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) := by
      funext z
      rfl
    rw [hfun] at h
    exact h
  have hcomp := hg.comp y hh
  simp only [ContinuousLinearMap.comp_id] at hcomp
  have hfun : (fun z => Matrix.mulVec (q3RotMatrix b) z + x₀) ∘
      (fun y => y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) = q3RotAffine b x₀ a := by
    funext z
    rfl
  rw [hfun] at hcomp
  exact hcomp

/-- 主定理: ⟨r̂⟩ の等方的な場合の期待値は中心の回転で変わらない -/
theorem q3_rmean_rotation {σ : ℝ} (hσ : 0 < σ) {x₀ : Fin 3 → ℝ}
    (hx₀ : 0 < Real.sqrt (∑ i, (x₀ i) ^ 2)) :
    ∫ x : Fin 3 → ℝ, q3RMeanIntegrand σ x₀ x
      = ∫ y : Fin 3 → ℝ,
        q3RMeanIntegrand σ (Real.sqrt (∑ i, (x₀ i) ^ 2) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y := by
  set a := Real.sqrt (∑ i, (x₀ i) ^ 2) with ha_def
  have ha : 0 < a := hx₀
  have hsq : ∑ i, (x₀ i) ^ 2 = a ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x₀ i)))).symm
  obtain ⟨b, hb⟩ := q3_exists_frame ha hsq
  have hinj : Function.Injective (q3RotAffine b x₀ a) :=
    (q3_rotAffine_leftInverse b x₀ a).injective
  have hsurj : Function.Surjective (q3RotAffine b x₀ a) :=
    (q3_rotAffine_rightInverse b x₀ a).surjective
  have himg : q3RotAffine b x₀ a '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr hsurj]
  have hdet :
      |(LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))).det| = 1 := by
    have hd : (LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))).det
        = (q3RotMatrix b).det := by
      rw [ContinuousLinearMap.det]
      simp [LinearMap.det_toLin']
    rw [hd]
    exact q3_rotMatrix_abs_det b
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (f := q3RotAffine b x₀ a)
    (f' := fun _ => LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b)))
    volume MeasurableSet.univ
    (fun y _ => (q3_rotAffine_hasFDerivAt b x₀ a y).hasFDerivWithinAt)
    hinj.injOn (q3RMeanIntegrand σ x₀)
  rw [himg] at hcov
  simp only [MeasureTheory.setIntegral_univ, hdet, one_smul] at hcov
  have hcomp : ∀ y : Fin 3 → ℝ,
      q3RMeanIntegrand σ x₀ (q3RotAffine b x₀ a y)
        = q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y := by
    intro y
    have hAy : q3RotAffine b x₀ a y = Matrix.mulVec (q3RotMatrix b) y := by
      show Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀
          = Matrix.mulVec (q3RotMatrix b) y
      have hsub : Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
          = Matrix.mulVec (q3RotMatrix b) y
            - Matrix.mulVec (q3RotMatrix b) (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) := by
        simp only [← Matrix.toLin'_apply]
        exact map_sub _ _ _
      rw [hsub, q3_rotMatrix_mulVec_axis ha hsq b hb, sub_add_cancel]
    have hnorm1 : ∑ i, ((q3RotAffine b x₀ a y) i) ^ 2 = ∑ i, (y i) ^ 2 := by
      rw [hAy]
      exact q3_rotMatrix_norm_sq b y
    have hnorm2 : ∑ i, ((q3RotAffine b x₀ a y) i - x₀ i) ^ 2
        = ∑ i, (y i - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2 := by
      have e : (fun i => ((q3RotAffine b x₀ a y) i - x₀ i) ^ 2)
          = fun i => ((Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))) i) ^ 2 := by
        funext i
        show ((Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀) i - x₀ i) ^ 2
            = ((Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))) i) ^ 2
        simp only [Pi.add_apply, add_sub_cancel_right]
      rw [e]
      have hns := q3_rotMatrix_norm_sq b (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
      rw [hns]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.sub_apply]
    unfold q3RMeanIntegrand
    rw [hnorm1, hnorm2]
  rw [hcov]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hcomp)

end CFT.Q3
