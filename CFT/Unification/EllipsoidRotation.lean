/-
  X.10（5）：2 次の調和関数の回転と、対称トレースレス行列の共役 S ↦ RSRᵀ の対応。

  ℝᴺ の回転 R（RRᵀ = 1）は、関数に (R·f)(x) = f(Rᵀx) = f(R⁻¹x) で働く（`rot`）。f = ⟨x, Sx⟩ なら R·f = ⟨x, RSRᵀx⟩（`rot_quad`）。
  * S は f からただ一つに決まる（`ellipsoid_harm_unique`）ので、2 次の調和関数の空間と対称トレースレス行列の空間は、
    O(10) の作用ごと同じ（逆向き S ↦ f は `ellipsoid_harm`、作用であることは `rot_mul`）
  * 無限小の形：R(0) = 1 の直交行列の曲線の微分 M は反対称で、R(t)·f の微分は ⟨x, (MS − SM)x⟩（`rot_deriv`）。
    これが X.10 で 54 への so(10) の作用としたもの。反対称な M はすべて現れる（`skew_curve`、証明では R(t) = exp(tM) をとる）
-/
import CFT.Unification.XTenHeadline
import CFT.Foundations.HypothesisType

namespace CFT.SphereVar

open Finset Matrix

set_option maxHeartbeats 1000000

variable {N : ℕ}

/-- 行列 R をベクトルに掛ける（定義） -/
noncomputable def mv (R : Matrix (Fin N) (Fin N) ℝ) (x : V N) : V N := (WithLp.equiv 2 (Fin N → ℝ)).symm (R *ᵥ x)

/-- 回転の関数への作用 (R·f)(x) = f(Rᵀx)（定義） -/
noncomputable def rot (R : Matrix (Fin N) (Fin N) ℝ) (f : V N → ℝ) (x : V N) : ℝ := f (mv Rᵀ x)

theorem quad_mulVec (S : Matrix (Fin N) (Fin N) ℝ) (x : V N) : quad S x = (x : Fin N → ℝ) ⬝ᵥ S *ᵥ x := by
  unfold quad
  show _ = ∑ i, x i * ∑ j, S i j * x j
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- 定理（中）：f = ⟨x, Sx⟩ の回転は ⟨x, RSRᵀx⟩ -/
theorem rot_quad (R S : Matrix (Fin N) (Fin N) ℝ) : rot R (quad S) = quad (R * S * Rᵀ) := by
  funext x
  show quad S (mv Rᵀ x) = _
  rw [quad_mulVec, quad_mulVec]
  show (Rᵀ *ᵥ (x : Fin N → ℝ)) ⬝ᵥ S *ᵥ (Rᵀ *ᵥ (x : Fin N → ℝ)) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (x : Fin N → ℝ) R, Matrix.mulVec_transpose]

/-- 補題（軽）：作用であること：(RR′)·f = R·(R′·f)、1·f = f -/
theorem rot_mul (R R' : Matrix (Fin N) (Fin N) ℝ) (f : V N → ℝ) : rot (R * R') f = rot R (rot R' f) ∧ rot 1 f = f := by
  constructor
  · funext x
    show f _ = f _
    congr 1
    show (WithLp.equiv 2 (Fin N → ℝ)).symm ((R * R')ᵀ *ᵥ (x : Fin N → ℝ))
      = (WithLp.equiv 2 (Fin N → ℝ)).symm (R'ᵀ *ᵥ (Rᵀ *ᵥ (x : Fin N → ℝ)))
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  · funext x
    show f _ = f _
    congr 1
    show (WithLp.equiv 2 (Fin N → ℝ)).symm ((1 : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ (x : Fin N → ℝ)) = x
    rw [Matrix.transpose_one, Matrix.one_mulVec]
    rfl

/-- 補題（中）：直交行列は内積を保つ -/
theorem mv_ip {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) (x y : V N) : ip (mv Rᵀ x) (mv Rᵀ y) = ip x y := by
  have e : ∀ a b : V N, ip a b = (a : Fin N → ℝ) ⬝ᵥ (b : Fin N → ℝ) := fun a b => ip_eq a b
  rw [e, e]
  show (Rᵀ *ᵥ (x : Fin N → ℝ)) ⬝ᵥ (Rᵀ *ᵥ (y : Fin N → ℝ)) = _
  rw [Matrix.mulVec_transpose R (x : Fin N → ℝ), ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- 補題（中）：直交行列の共役は、対称でトレースのないことを保つ -/
theorem conj_st {R S : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) (h : S ∈ CFT.Ellipsoid54.symmTracelessSubmodule (Fin N)) :
    R * S * Rᵀ ∈ CFT.Ellipsoid54.symmTracelessSubmodule (Fin N) := by
  have hR' : Rᵀ * R = 1 := Matrix.mul_eq_one_comm.1 hR
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h.1, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR', Matrix.one_mul]
    exact h.2

/-- 定理（中）：回転は 2 次の調和関数を 2 次の調和関数に移す -/
theorem rot_harm {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) {f : V N → ℝ} (hf : Harm 2 f) : Harm 2 (rot R f) := by
  obtain ⟨S, h1, h2, rfl⟩ := (harm2_iff f).1 hf
  rw [rot_quad]
  have h := conj_st hR (S := S) ⟨h1, h2⟩
  exact (harm2_iff _).2 ⟨_, h.1, h.2, rfl⟩

/-- 定理（重）：無限小の形。R(0) = 1 の直交行列の曲線の微分 M は反対称で、R(t)·f の t = 0 での微分は ⟨x, (MS − SM)x⟩ -/
theorem rot_deriv {R : ℝ → Matrix (Fin N) (Fin N) ℝ} {M : Matrix (Fin N) (Fin N) ℝ} (h1 : R 0 = 1) (h2 : ∀ t, R t * (R t)ᵀ = 1)
    (h3 : ∀ i j, HasDerivAt (fun t => R t i j) (M i j) 0) (S : Matrix (Fin N) (Fin N) ℝ) (x : V N) :
    Mᵀ = -M ∧ HasDerivAt (fun t => rot (R t) (quad S) x) (quad (M * S - S * M) x) 0 := by
  have key : ∀ (T : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N),
      HasDerivAt (fun t => (R t * T * (R t)ᵀ) a b) ((M * T + T * Mᵀ) a b) 0 := fun T a b => by
    have e : ∀ t, (R t * T * (R t)ᵀ) a b = ∑ j, (∑ i, R t a i * T i j) * R t b j := fun t => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [e]
    refine (HasDerivAt.sum fun j _ => (HasDerivAt.sum fun i _ => (h3 a i).mul_const (T i j)).mul (h3 b j)).congr_deriv ?_
    have e2 : (M * T + T * Mᵀ) a b = (M * T * (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ + (1 : Matrix (Fin N) (Fin N) ℝ) * T * Mᵀ : Matrix (Fin N) (Fin N) ℝ) a b := by
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
    rw [e2, Matrix.add_apply, ← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← sum_add_distrib]
  have sk : Mᵀ = -M := by
    ext a b
    have k := key 1 a b
    have c : (fun t => (R t * (1 : Matrix (Fin N) (Fin N) ℝ) * (R t)ᵀ : Matrix (Fin N) (Fin N) ℝ) a b) = fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) a b := funext fun t => by rw [Matrix.mul_one, h2]
    rw [c] at k
    have z := k.unique (hasDerivAt_const (0 : ℝ) _)
    rw [Matrix.mul_one, Matrix.one_mul, Matrix.add_apply] at z
    rw [Matrix.neg_apply]
    linarith
  refine ⟨sk, ?_⟩
  simp only [rot_quad]
  unfold quad
  refine HasDerivAt.sum fun a _ => HasDerivAt.sum fun b _ => ?_
  have k := key S a b
  rw [sk, Matrix.mul_neg, ← sub_eq_add_neg] at k
  exact k.mul_const _

section exp

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- 定理（中）：反対称な行列 M は、すべて直交行列の曲線 R(t) = exp(tM) の微分として現れる -/
theorem skew_curve {M : Matrix (Fin N) (Fin N) ℝ} (hM : Mᵀ = -M) : ∃ R : ℝ → Matrix (Fin N) (Fin N) ℝ,
    R 0 = 1 ∧ (∀ t, R t * (R t)ᵀ = 1) ∧ ∀ i j, HasDerivAt (fun t => R t i j) (M i j) 0 := by
  refine ⟨fun t => NormedSpace.exp ℝ (t • M), ?_, fun t => ?_, fun i j => ?_⟩
  · beta_reduce
    rw [zero_smul, NormedSpace.exp_zero]
  · beta_reduce
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hM, smul_neg,
      ← Matrix.exp_add_of_commute ℝ _ _ (Commute.refl (t • M)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  · have h : HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • M)) (NormedSpace.exp ℝ ((0 : ℝ) • M) * M) 0 := hasDerivAt_exp_smul_const M 0
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h
    exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)

end exp

end CFT.SphereVar

namespace CFT.OrthLie

open Matrix CFT.Ellipsoid54 CFT.SphereVar

/-- 添字 4 + 6 の行列を 10×10 の行列とみる（定義） -/
def up (S : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) : Matrix (Fin 10) (Fin 10) ℝ := S.submatrix idx.symm idx.symm

theorem up_mul (A B : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) : up A * up B = up (A * B) := Matrix.submatrix_mul_equiv A B _ _ _

theorem up_injective : Function.Injective up := fun A B h => by
  ext i j
  have k := congrFun (congrFun h (idx i)) (idx j)
  unfold up at k
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using k

/-- 定理（中）：2 次の調和関数 f を表す S ∈ 54 はただ一つ -/
theorem ellipsoid_harm_unique (f : V 10 → ℝ) : Harm 2 f ↔ ∃! S, S ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6) ∧ f = quad (up S) := by
  rw [ellipsoid_harm]
  constructor
  · rintro ⟨S, hS, hf⟩
    refine ⟨S, ⟨hS, hf⟩, ?_⟩
    rintro T ⟨hT, hf'⟩
    have s : ∀ A ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6), (up A)ᵀ = up A := fun A hA => by
      show (A.submatrix idx.symm idx.symm)ᵀ = _
      rw [Matrix.transpose_submatrix, hA.1]
      rfl
    exact up_injective (quad_injective (s T hT) (s S hS) (hf'.symm.trans hf))
  · rintro ⟨S, ⟨hS, hf⟩, -⟩
    exact ⟨S, hS, hf⟩

/-- X.10（組立て定理・重）：2 次の調和関数の回転と S ↦ RSRᵀ の対応。
    (1) 2 次の調和関数 f と S ∈ 54 は、f = ⟨x, Sx⟩ で一対一
    (2) O(10) の元 R の回転 (R·f)(x) = f(Rᵀx) は、S ↦ RSRᵀ にあたる。RSRᵀ は再び 54 に入り、どの S ∈ 54 も調和関数を与える
    (3) 無限小の形：直交行列の曲線 R(t)（R(0) = 1、微分 M）について、M は反対称、R(t)·f の微分は MS − SM にあたる
    (4) 反対称な M は、すべて (3) の形で現れる -/
theorem x10_rotation :
    (∀ f : V 10 → ℝ, Harm 2 f ↔ ∃! S, S ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6) ∧ f = quad (up S)) ∧
    (∀ R : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ, R * Rᵀ = 1 → ∀ S ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6),
      Harm 2 (quad (up S)) ∧ R * S * Rᵀ ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6) ∧ rot (up R) (quad (up S)) = quad (up (R * S * Rᵀ))) ∧
    (∀ (R : ℝ → Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) (M : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ), R 0 = 1 →
      (∀ t, R t * (R t)ᵀ = 1) → (∀ i j, HasDerivAt (fun t => R t i j) (M i j) 0) → Mᵀ = -M ∧
        ∀ S x, HasDerivAt (fun t => rot (up (R t)) (quad (up S)) x) (quad (up (M * S - S * M)) x) 0) ∧
    (∀ M : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ, Mᵀ = -M → ∃ R : ℝ → Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ, R 0 = 1 ∧
      (∀ t, R t * (R t)ᵀ = 1) ∧ ∀ i j, HasDerivAt (fun t => R t i j) (M i j) 0) := by
  have o : up 1 = 1 := Matrix.submatrix_one_equiv _
  have tr : ∀ A, (up A)ᵀ = up Aᵀ := fun A => rfl
  refine ⟨ellipsoid_harm_unique, fun R hR S hS => ⟨(ellipsoid_harm _).2 ⟨S, hS, rfl⟩, ⟨?_, ?_⟩, ?_⟩, fun R M h1 h2 h3 => ?_, fun M hM => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.1, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_eq_one_comm.1 hR, Matrix.one_mul]
    exact hS.2
  · rw [rot_quad, tr, up_mul, up_mul]
  · have k := fun S x => rot_deriv (R := fun t => up (R t)) (M := up M) (by beta_reduce; rw [h1, o])
      (fun t => by beta_reduce; rw [tr, up_mul, h2, o]) (fun i j => h3 _ _) (up S) x
    refine ⟨up_injective ((k 0 0).1), fun S x => ?_⟩
    have := (k S x).2
    rw [up_mul, up_mul] at this
    exact this
  · obtain ⟨R, h1, h2, h3⟩ := skew_curve (M := up M) (by rw [tr, hM]; rfl)
    have d : ∀ A : Matrix (Fin 10) (Fin 10) ℝ, up (A.submatrix idx idx) = A := fun A => by
      ext i j
      unfold up
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    refine ⟨fun t => (R t).submatrix idx idx, ?_, fun t => ?_, fun i j => ?_⟩
    · beta_reduce
      rw [h1]
      exact Matrix.submatrix_one_equiv _
    · refine up_injective ?_
      beta_reduce
      rw [← up_mul, ← tr, d, h2, o]
    · have := h3 (idx i) (idx j)
      unfold up at this
      simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using this

/-- 仮定をみたす例 -/
theorem x10_rotation_nonempty : hyp% x10_rotation := by
  have s : (0 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ)ᵀ = -0 := by rw [Matrix.transpose_zero, neg_zero]
  have o : (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) * 1ᵀ = 1 := by rw [Matrix.transpose_one, Matrix.one_mul]
  have c : ∀ i j, HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) i j) ((0 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) i j) 0 :=
    fun i j => hasDerivAt_const 0 _
  exact ⟨⟨fun _ => 0, trivial⟩, ⟨1, o, 0, Submodule.zero_mem _, trivial⟩, ⟨fun _ => 1, 0, rfl, fun _ => o, c, trivial⟩,
    ⟨fun _ => 1, 0, rfl, fun _ => o, c, 0, 0, trivial⟩, ⟨0, s, trivial⟩⟩

end CFT.OrthLie
