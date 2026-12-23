/-
  鍵 K2（VII.8-C、3/6）：Clifford の表現があること（見出しの仮定が空虚でないこと）。

  任意の N について、有限の添字の型 d（空でない）と実対称行列 g_1, …, g_N（d × d）で g_ig_j + g_jg_i = 2δ_ij となるものがある。
  N についての帰納法：g_i ↦ σ_x ⊗ g_i、加える 1 個は σ_z ⊗ 1（ブロック行列）。
  これから γ(v) = Σ_i v_i g_i が `IsCliff` をみたす（`exists_cliff`）。外の次元 N = 10（S⁹）を含む。
-/
import CFT.Quantum.EllipsoidCliffordAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block

namespace CFT.EllipsoidDirac -- Clifford 表現の存在

open Finset Matrix

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- 補題（中）：帰納法の一段。g_i ↦ [[0, g_i], [g_i, 0]]、加える 1 個は [[1, 0], [0, −1]] -/
theorem gamma_step {N : ℕ} {d : Type} [Fintype d] [DecidableEq d] (g : Fin N → Matrix d d ℝ) (hs : ∀ i, (g i)ᵀ = g i)
    (hr : ∀ i j, g i * g j + g j * g i = (if i = j then (2 : ℝ) else 0) • (1 : Matrix d d ℝ)) :
    ∃ g' : Fin (N + 1) → Matrix (d ⊕ d) (d ⊕ d) ℝ, (∀ i, (g' i)ᵀ = g' i)
      ∧ ∀ i j, g' i * g' j + g' j * g' i = (if i = j then (2 : ℝ) else 0) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
  have two : (1 : Matrix d d ℝ) + 1 = (2 : ℝ) • (1 : Matrix d d ℝ) := (two_smul ℝ _).symm
  refine ⟨Fin.cons (fromBlocks 1 0 0 (-1)) (fun i => fromBlocks 0 (g i) (g i) 0), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg, transpose_one]
    · rw [Fin.cons_succ, fromBlocks_transpose, transpose_zero, hs i]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, if_pos rfl, ← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply, fromBlocks_add]
        simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_mul_neg, smul_zero, two]
      · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm, zero_smul, fromBlocks_multiply,
          fromBlocks_multiply, fromBlocks_add]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, add_neg_cancel,
          neg_add_cancel, fromBlocks_zero]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero i), zero_smul, fromBlocks_multiply,
          fromBlocks_multiply, fromBlocks_add]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, add_neg_cancel,
          neg_add_cancel, fromBlocks_zero]
      · rw [Fin.cons_succ, Fin.cons_succ, ← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply, fromBlocks_multiply,
          fromBlocks_add]
        simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, hr i j, Fin.succ_inj]

/-- 定理（中）：任意の N で、実対称行列 g_1, …, g_N の組で g_ig_j + g_jg_i = 2δ_ij となるものがある -/
theorem exists_gamma (N : ℕ) : ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (_ : Nonempty d)
    (g : Fin N → Matrix d d ℝ), (∀ i, (g i)ᵀ = g i)
      ∧ ∀ i j, g i * g j + g j * g i = (if i = j then (2 : ℝ) else 0) • (1 : Matrix d d ℝ) := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, inferInstance, inferInstance, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨d, h1, h2, h3, g, hs, hr⟩ := ih
    obtain ⟨g', hs', hr'⟩ := gamma_step g hs hr
    exact ⟨d ⊕ d, inferInstance, inferInstance, inferInstance, g', hs', hr'⟩

section build

variable {N : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- 行列の組から γ(v) = Σ_i v_i g_i を作る（定義） -/
noncomputable def mkGamma (g : Fin N → Matrix d d ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight (toEuclideanCLM (n := d) (𝕜 := ℝ) (g i))

theorem mkGamma_apply (g : Fin N → Matrix d d ℝ) (v : EuclideanSpace ℝ (Fin N)) (s : EuclideanSpace ℝ d) :
    mkGamma g v s = ∑ i, v i • toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) s := by
  unfold mkGamma
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  rfl

/-- 補題（中）：行列の関係から作用素の関係 -/
theorem clm_rel (g : Fin N → Matrix d d ℝ)
    (hr : ∀ i j, g i * g j + g j * g i = (if i = j then (2 : ℝ) else 0) • (1 : Matrix d d ℝ)) (i j : Fin N)
    (s : EuclideanSpace ℝ d) :
    toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) (toEuclideanCLM (n := d) (𝕜 := ℝ) (g j) s)
        + toEuclideanCLM (n := d) (𝕜 := ℝ) (g j) (toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) s)
      = (if i = j then (2 : ℝ) else 0) • s := by
  show (g i *ᵥ (g j *ᵥ s) + g j *ᵥ (g i *ᵥ s) : d → ℝ) = (if i = j then (2 : ℝ) else 0) • (s : d → ℝ)
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hr, smul_mulVec_assoc, one_mulVec]

/-- 補題（中）：対称行列は自己共役 -/
theorem clm_symm {M : Matrix d d ℝ} (h : Mᵀ = M) (s r : EuclideanSpace ℝ d) :
    ⟪toEuclideanCLM (n := d) (𝕜 := ℝ) M s, r⟫ = ⟪s, toEuclideanCLM (n := d) (𝕜 := ℝ) M r⟫ := by
  have h1 : star M = M := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, h]
  have h2 : star (toEuclideanCLM (n := d) (𝕜 := ℝ) M) = toEuclideanCLM (n := d) (𝕜 := ℝ) M := by
    rw [← map_star, h1]
  rw [ContinuousLinearMap.star_eq_adjoint] at h2
  rw [← ContinuousLinearMap.adjoint_inner_right, h2]

/-- 定理（中）：γ(v) = Σ_i v_i g_i は Clifford の表現 -/
theorem mkGamma_isCliff (g : Fin N → Matrix d d ℝ) (hs : ∀ i, (g i)ᵀ = g i)
    (hr : ∀ i j, g i * g j + g j * g i = (if i = j then (2 : ℝ) else 0) • (1 : Matrix d d ℝ)) :
    IsCliff (mkGamma g) := by
  refine ⟨fun v w s => ?_, fun v s r => ?_⟩
  · have e : ∀ v w : EuclideanSpace ℝ (Fin N), mkGamma g v (mkGamma g w s) = ∑ i, ∑ j,
        (v i * w j) • toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) (toEuclideanCLM (n := d) (𝕜 := ℝ) (g j) s) := by
      intro v w
      rw [mkGamma_apply, mkGamma_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul, smul_smul]
    have e2 : mkGamma g w (mkGamma g v s) = ∑ i, ∑ j,
        (v i * w j) • toEuclideanCLM (n := d) (𝕜 := ℝ) (g j) (toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) s) := by
      rw [e w v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (w j) (v i)]
    rw [e v w, e2, ← Finset.sum_add_distrib]
    have e3 : ∀ i, (∑ j, (v i * w j) • toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) (toEuclideanCLM (n := d) (𝕜 := ℝ) (g j) s)
        + ∑ j, (v i * w j) • toEuclideanCLM (n := d) (𝕜 := ℝ) (g j) (toEuclideanCLM (n := d) (𝕜 := ℝ) (g i) s))
        = (2 * (v i * w i)) • s := by
      intro i
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · rw [← smul_add, clm_rel g hr, if_pos rfl, smul_smul, mul_comm]
      · intro j _ hj
        rw [← smul_add, clm_rel g hr, if_neg (Ne.symm hj), zero_smul, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have e4 : ⟪v, w⟫ = ∑ i, v i * w i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      first
        | exact mul_comm _ _
        | rfl
    rw [Finset.sum_congr rfl fun i _ => e3 i, ← Finset.sum_smul, ← Finset.mul_sum, e4]
  · rw [mkGamma_apply, mkGamma_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, clm_symm (hs i)]

end build

/-- 定理（中）：任意の次元 N で Clifford の表現がある。スピノルの空間は 0 でない（d は空でない） -/
theorem exists_cliff (N : ℕ) : ∃ (d : Type) (_ : Fintype d) (_ : Nonempty d)
    (γ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d), IsCliff γ := by
  obtain ⟨d, h1, h2, h3, g, hs, hr⟩ := exists_gamma N
  exact ⟨d, h1, h3, mkGamma g, mkGamma_isCliff g hs hr⟩

end CFT.EllipsoidDirac
