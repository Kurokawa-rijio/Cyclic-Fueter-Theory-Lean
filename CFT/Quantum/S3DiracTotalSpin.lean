/-
  鍵 K2（XV.20 の j）：全角運動量 G_a = K_a + σ_a/2 + τ_a/2 と D_λ の可換性、一重項の塔 ζ s の j。

  * D_λ G_a = G_a D_λ（`Gop_comm`、任意の λ）。したがって ΣG_a² = j(j + 1) とも可換（`casimir_comm`）。
  * 一重項 s は (σ_a + τ_a)s = 0 なので G_a(ζ s) = (K_aζ)s（`Gop_tower`）。ΣX_a²ζ = −κζ なら ΣG_a²(ζ s) = (κ/4)ζ s（`casimir_tower`）。
    K = 1/2（κ = 3）では j(j + 1) = 3/4、つまり j = 1/2。D(ζ s) も j = 1/2（`casimir_half`）。
    行列 [[0, √3], [√3, 0]] の基底 ζ s、D(ζ s)/√3（`cap_half_block`）は、K = 1/2、j = 1/2 の部分にある。
-/
import CFT.Quantum.S3DiracEigenfunctions

namespace CFT.S3Op -- 全角運動量（K2）

open Quaternion CFT.S3Dirac Matrix

/-- スピンとアイソスピンの和 (σ_a + τ_a)/2 の作用（定義） -/
noncomputable def mop (a : Fin 3) (v : V4) : V4 := (1 / 2 : ℂ) • (sgm a *ᵥ v) + (1 / 2 : ℂ) • (tam a *ᵥ v)

/-- 計算（中）：一点での可換性（a = 0）：X_c ↦ i Σ_d ε_c0d x_d + M x_c、M = (σ + τ)/2 -/
theorem dm_mop0 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam (fun c => ∑ d, (Complex.I * ((eps c 0 d : ℝ) : ℂ)) • x d + mop 0 (x c)) (mop 0 v) = mop 0 (dm lam x v) := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dm00]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm0, tam0, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (-Complex.I*x 2 (1, 0)) * Complex.I_sq
  · rw [dm01]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm0, tam0, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (-Complex.I*x 2 (1, 1)) * Complex.I_sq
  · rw [dm10]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm0, tam0, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (Complex.I*x 2 (0, 0)) * Complex.I_sq
  · rw [dm11]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm0, tam0, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (Complex.I*x 2 (0, 1)) * Complex.I_sq

/-- 計算（中）：一点での可換性（a = 1）：X_c ↦ i Σ_d ε_c1d x_d + M x_c、M = (σ + τ)/2 -/
theorem dm_mop1 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam (fun c => ∑ d, (Complex.I * ((eps c 1 d : ℝ) : ℂ)) • x d + mop 1 (x c)) (mop 1 v) = mop 1 (dm lam x v) := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dm00]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm1, tam1, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring1
  · rw [dm01]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm1, tam1, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring1
  · rw [dm10]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm1, tam1, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring1
  · rw [dm11]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm1, tam1, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring1

/-- 計算（中）：一点での可換性（a = 2）：X_c ↦ i Σ_d ε_c2d x_d + M x_c、M = (σ + τ)/2 -/
theorem dm_mop2 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam (fun c => ∑ d, (Complex.I * ((eps c 2 d : ℝ) : ℂ)) • x d + mop 2 (x c)) (mop 2 v) = mop 2 (dm lam x v) := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dm00]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm2, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (Complex.I*x 0 (1, 0)) * Complex.I_sq
  · rw [dm01]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm2, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (Complex.I*x 0 (1, 1)) * Complex.I_sq
  · rw [dm10]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm2, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (-Complex.I*x 0 (0, 0)) * Complex.I_sq
  · rw [dm11]
    simp only [mop, Fin.sum_univ_three, eps, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, sgm2, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (-Complex.I*x 0 (0, 1)) * Complex.I_sq

/-- 定理（中）：一点での可換性（まとめ） -/
theorem dm_mop (lam : ℂ) (x : Fin 3 → V4) (v : V4) : ∀ a : Fin 3,
    dm lam (fun c => ∑ d, (Complex.I * ((eps c a d : ℝ) : ℂ)) • x d + mop a (x c)) (mop a v) = mop a (dm lam x v)
  | 0 => dm_mop0 lam x v
  | 1 => dm_mop1 lam x v
  | 2 => dm_mop2 lam x v

/-- (σ_a + τ_a)/2 を連続な実線形写像とみたもの（定義） -/
noncomputable def mopL (a : Fin 3) : V4 →L[ℝ] V4 :=
  LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin ((1 / 2 : ℂ) • sgm a + (1 / 2 : ℂ) • tam a)).restrictScalars ℝ)

/-- 補題（軽）：`mopL` の値 -/
theorem mopL_apply (a : Fin 3) (v : V4) : mopL a v = mop a v := by
  show ((1 / 2 : ℂ) • sgm a + (1 / 2 : ℂ) • tam a) *ᵥ v = _
  rw [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc]
  rfl

/-- 一点での作用素 `dm` を連続な実線形写像とみたもの（定義） -/
noncomputable def dmL (lam : ℂ) : (Fin 3 → V4) × V4 →L[ℝ] V4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => dm lam y.1 y.2
      map_add' := fun y z => by
        have t := dm_lin lam 1 1 y.1 z.1 y.2 z.2
        simp only [one_smul] at t
        exact t
      map_smul' := fun c y => by
        refine ext4 ?_ ?_ ?_ ?_
        · show dm lam (c • y.1) (c • y.2) (0, 0) = c • dm lam y.1 y.2 (0, 0)
          rw [dm00, dm00]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring1
        · show dm lam (c • y.1) (c • y.2) (0, 1) = c • dm lam y.1 y.2 (0, 1)
          rw [dm01, dm01]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring1
        · show dm lam (c • y.1) (c • y.2) (1, 0) = c • dm lam y.1 y.2 (1, 0)
          rw [dm10, dm10]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring1
        · show dm lam (c • y.1) (c • y.2) (1, 1) = c • dm lam y.1 y.2 (1, 1)
          rw [dm11, dm11]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring1 }

/-- 補題（軽）：`dmL` の値 -/
theorem dmL_apply (lam : ℂ) (y : (Fin 3 → V4) × V4) : dmL lam y = dm lam y.1 y.2 := rfl

/-- 1 階の微分までの組 (X_cψ, ψ)（定義） -/
noncomputable def jet (ψ : S3 → V4) (p : S3) : (Fin 3 → V4) × V4 := (fun c => Xd c ψ p, ψ p)

/-- 補題（軽）：なめらか -/
theorem jet_sm {ψ : S3 → V4} (h : Sm ψ) : Sm (jet ψ) := by
  have h1 : ∀ c, Sm (Xd c ψ) := fun c => h.xd c
  choose F hF hψ using h1
  obtain ⟨F0, hF0, hψ0⟩ := h
  exact ⟨fun q => (fun c => F c q, F0 q), (contDiff_pi.mpr hF).prod hF0,
    fun p => Prod.ext (funext fun c => hψ c p) (hψ0 p)⟩

/-- 補題（中）：X_a(D_λψ) = D_λ の式に X_aX_cψ と X_aψ を入れたもの -/
theorem Xd_dirac (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (a : Fin 3) (p : S3) :
    Xd a (dirac lam ψ) p = dm lam (fun c => Xd a (Xd c ψ) p) (Xd a ψ p) := by
  have hj : Xd a (jet ψ) p = (fun c => Xd a (Xd c ψ) p, Xd a ψ p) :=
    ((hasDerivAt_pi.mpr fun c => (h.xd c).at0 a p).prod (h.at0 a p)).deriv
  have e1 : dirac lam ψ = fun q => dmL lam (jet ψ q) := by
    funext q
    rw [dmL_apply]
    rfl
  rw [e1, Xd_clm (jet_sm h) (dmL lam), hj, dmL_apply]

/-- 全角運動量 G_a = K_a + (σ_a + τ_a)/2（定義） -/
noncomputable def Gop (a : Fin 3) (ψ : S3 → V4) (p : S3) : V4 := Kop a ψ p + mop a (ψ p)

/-- 補題（軽）：なめらか -/
theorem Gop_sm {ψ : S3 → V4} (h : Sm ψ) (a : Fin 3) : Sm (Gop a ψ) := by
  have k := ((h.xd a).clm (csm (-(Complex.I / 2)))).add (h.clm (mopL a))
  have e1 : Gop a ψ = fun p => csm (-(Complex.I / 2)) (Xd a ψ p) + mopL a (ψ p) := by
    funext p
    rw [mopL_apply]
    rfl
  rw [e1]
  exact k

/-- 補題（中）：X_c(G_aψ) -/
theorem Xd_Gop {ψ : S3 → V4} (h : Sm ψ) (a c : Fin 3) (p : S3) :
    Xd c (Gop a ψ) p = (-(Complex.I / 2)) • Xd c (Xd a ψ) p + mop a (Xd c ψ p) := by
  have e1 : Gop a ψ = fun p => csm (-(Complex.I / 2)) (Xd a ψ p) + mopL a (ψ p) := by
    funext p
    rw [mopL_apply]
    rfl
  rw [e1, Xd_add ((h.xd a).clm (csm (-(Complex.I / 2)))) (h.clm (mopL a)), Xd_clm (h.xd a) (csm (-(Complex.I / 2))),
    Xd_clm h (mopL a), mopL_apply]
  rfl

/-- 定理（重）：D_λ G_a = G_a D_λ -/
theorem Gop_comm (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (a : Fin 3) (p : S3) :
    dirac lam (Gop a ψ) p = Gop a (dirac lam ψ) p := by
  have e1 : (fun c => Xd c (Gop a ψ) p) = fun c => (-(Complex.I / 2)) • Xd a (Xd c ψ) p
      + (1 : ℂ) • (∑ d, (Complex.I * ((eps c a d : ℝ) : ℂ)) • Xd d ψ p + mop a (Xd c ψ p)) := by
    funext c
    have t : Xd c (Xd a ψ) p = ∑ d, (-(2 * eps c a d)) • Xd d ψ p + Xd a (Xd c ψ) p :=
      sub_eq_iff_eq_add.mp (Xd_commutator h c a p)
    have k : (-(Complex.I / 2)) • ∑ d, (-(2 * eps c a d)) • Xd d ψ p
        = ∑ d, (Complex.I * ((eps c a d : ℝ) : ℂ)) • Xd d ψ p := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      funext i
      show -(Complex.I / 2) * ((-(2 * eps c a d)) • Xd d ψ p i) = Complex.I * ((eps c a d : ℝ) : ℂ) * Xd d ψ p i
      rw [Complex.real_smul]
      push_cast
      ring1
    rw [Xd_Gop h, t, smul_add, k, one_smul]
    abel
  have e2 : Gop a ψ p = (-(Complex.I / 2)) • Xd a ψ p + (1 : ℂ) • mop a (ψ p) := by
    rw [one_smul]
    rfl
  show dm lam (fun c => Xd c (Gop a ψ) p) (Gop a ψ p) = (-(Complex.I / 2)) • Xd a (dirac lam ψ) p + mop a (dirac lam ψ p)
  rw [e1, e2, dm_lin lam (-(Complex.I / 2)) 1 (fun c => Xd a (Xd c ψ) p)
    (fun c => ∑ d, (Complex.I * ((eps c a d : ℝ) : ℂ)) • Xd d ψ p + mop a (Xd c ψ p)) (Xd a ψ p) (mop a (ψ p)),
    dm_mop lam (fun c => Xd c ψ p) (ψ p) a, one_smul, Xd_dirac lam h]
  rfl

/-- ΣG_a²（定義、固有値は j(j + 1)） -/
noncomputable def casimir (ψ : S3 → V4) (p : S3) : V4 := ∑ a, Gop a (Gop a ψ) p

/-- 定理（中）：ΣG_a² は D_λ と可換 -/
theorem casimir_comm (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (p : S3) :
    casimir (dirac lam ψ) p = dirac lam (casimir ψ) p := by
  have k : ∀ a, Gop a (Gop a (dirac lam ψ)) p = dirac lam (Gop a (Gop a ψ)) p := by
    intro a
    have e1 : Gop a (dirac lam ψ) = dirac lam (Gop a ψ) := funext fun q => (Gop_comm lam h a q).symm
    rw [e1, Gop_comm lam (Gop_sm h a) a p]
  have s := fun a => Gop_sm (Gop_sm h a) a
  have t1 := dirac_lin lam 1 1 (s 0) (s 1) p
  have s01 : Sm fun q => (1 : ℂ) • Gop 0 (Gop 0 ψ) q + (1 : ℂ) • Gop 1 (Gop 1 ψ) q :=
    ((s 0).clm (csm 1)).add ((s 1).clm (csm 1))
  have t2 := dirac_lin lam 1 1 s01 (s 2) p
  have e2 : casimir ψ = fun q => (1 : ℂ) • ((1 : ℂ) • Gop 0 (Gop 0 ψ) q + (1 : ℂ) • Gop 1 (Gop 1 ψ) q)
      + (1 : ℂ) • Gop 2 (Gop 2 ψ) q := by
    funext q
    unfold casimir
    rw [Fin.sum_univ_three, one_smul, one_smul, one_smul, one_smul]
  rw [e2, t2, t1, ← k 0, ← k 1, ← k 2]
  unfold casimir
  rw [Fin.sum_univ_three, one_smul, one_smul, one_smul, one_smul]

/-- 補題（中）：G_a の線形性 -/
theorem Gop_lin (a : Fin 3) (c d : ℂ) {ψ φ : S3 → V4} (h : Sm ψ) (k : Sm φ) (p : S3) :
    Gop a (fun p => c • ψ p + d • φ p) p = c • Gop a ψ p + d • Gop a φ p := by
  have t := Xd_add (h.clm (csm c)) (k.clm (csm d)) a p
  rw [Xd_clm h (csm c), Xd_clm k (csm d)] at t
  have t' : Xd a (fun p => c • ψ p + d • φ p) p = c • Xd a ψ p + d • Xd a φ p := t
  have m : mop a (c • ψ p + d • φ p) = c • mop a (ψ p) + d • mop a (φ p) := by
    unfold mop
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    module
  show (-(Complex.I / 2)) • Xd a (fun p => c • ψ p + d • φ p) p + mop a (c • ψ p + d • φ p)
    = c • ((-(Complex.I / 2)) • Xd a ψ p + mop a (ψ p)) + d • ((-(Complex.I / 2)) • Xd a φ p + mop a (φ p))
  rw [t', m]
  module

/-- 補題（中）：ΣG_a² の線形性 -/
theorem casimir_lin (c d : ℂ) {ψ φ : S3 → V4} (h : Sm ψ) (k : Sm φ) (p : S3) :
    casimir (fun p => c • ψ p + d • φ p) p = c • casimir ψ p + d • casimir φ p := by
  have t : ∀ a, Gop a (Gop a (fun p => c • ψ p + d • φ p)) p = c • Gop a (Gop a ψ) p + d • Gop a (Gop a φ) p := by
    intro a
    have e1 : Gop a (fun p => c • ψ p + d • φ p) = fun q => c • Gop a ψ q + d • Gop a φ q :=
      funext fun q => Gop_lin a c d h k q
    rw [e1]
    exact Gop_lin a c d (Gop_sm h a) (Gop_sm k a) p
  unfold casimir
  rw [Finset.sum_congr rfl fun a _ => t a, Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

/-! ### 一重項の塔の j -/

/-- 計算（中）：(σ_a + τ_a) s = 0（s は一重項） -/
theorem mop_singlet (z : ℂ) : ∀ a : Fin 3, mop a (mk4 0 z (-1 * z) 0) = 0
  | 0 => by
    refine ext4 ?_ ?_ ?_ ?_ <;>
      simp only [mop, sgm0, tam0, mk4, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;> ring1
  | 1 => by
    refine ext4 ?_ ?_ ?_ ?_ <;>
      simp only [mop, sgm1, tam1, mk4, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;> ring1
  | 2 => by
    refine ext4 ?_ ?_ ?_ ?_ <;>
      simp only [mop, sgm2, tam2, mk4, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;> ring1

/-- 定理（中）：G_a(ζ s) = (K_aζ) s -/
theorem Gop_tower {ζ : S3 → ℂ} (h : Sm ζ) (a : Fin 3) : Gop a (tower ζ) = tower (Kop a ζ) := by
  funext p
  have hs := tower_sm h
  have z : ∀ b, Xd b (fun _ : S3 => (0 : ℂ)) p = 0 := fun b => Xd_const 0 b p
  show (-(Complex.I / 2)) • Xd a (tower ζ) p + mop a (mk4 0 (ζ p) (-1 * ζ p) 0) = _
  rw [mop_singlet, add_zero]
  refine ext4 ?_ ?_ ?_ ?_
  · show -(Complex.I / 2) * Xd a (tower ζ) p (0, 0) = 0
    rw [Xd_comp4 hs]
    show -(Complex.I / 2) * Xd a (fun _ => (0 : ℂ)) p = 0
    rw [z, mul_zero]
  · show -(Complex.I / 2) * Xd a (tower ζ) p (0, 1) = -(Complex.I / 2) * Xd a ζ p
    rw [Xd_comp4 hs]
    rfl
  · show -(Complex.I / 2) * Xd a (tower ζ) p (1, 0) = -1 * (-(Complex.I / 2) * Xd a ζ p)
    rw [Xd_comp4 hs]
    show -(Complex.I / 2) * Xd a (fun p => -1 * ζ p) p = _
    rw [Xd_cmul _ h]
    ring1
  · show -(Complex.I / 2) * Xd a (tower ζ) p (1, 1) = 0
    rw [Xd_comp4 hs]
    show -(Complex.I / 2) * Xd a (fun _ => (0 : ℂ)) p = 0
    rw [z, mul_zero]

/-- 補題（中）：ΣK_a²ζ = −¼ΣX_a²ζ -/
theorem Kop_sq {ζ : S3 → ℂ} (h : Sm ζ) (a : Fin 3) (p : S3) : Kop a (Kop a ζ) p = -(1 / 4) * Xd a (Xd a ζ) p := by
  show -(Complex.I / 2) * Xd a (fun p => -(Complex.I / 2) * Xd a ζ p) p = _
  rw [Xd_cmul _ (h.xd a)]
  linear_combination (1 / 4 * Xd a (Xd a ζ) p) * Complex.I_sq

/-- 定理（重）：ΣX_a²ζ = −κζ なら ΣG_a²(ζ s) = (κ/4) ζ s -/
theorem casimir_tower {ζ : S3 → ℂ} (h : Sm ζ) (κ : ℂ) (hl : ∀ p, lap ζ p = -κ * ζ p) (p : S3) :
    casimir (tower ζ) p = (κ / 4) • tower ζ p := by
  have hK : ∀ a, Sm (Kop a ζ) := fun a => Sm.cmul (-(Complex.I / 2)) (h.xd a)
  have e1 : ∀ a, Gop a (Gop a (tower ζ)) p = Kop a (Kop a ζ) p • CFT.AlphaV.singlet := by
    intro a
    rw [Gop_tower h a, Gop_tower (hK a) a, tower_eq]
  have t : Xd 0 (Xd 0 ζ) p + Xd 1 (Xd 1 ζ) p + Xd 2 (Xd 2 ζ) p = -κ * ζ p := by
    rw [← hl p]
    unfold lap
    rw [Fin.sum_univ_three]
  unfold casimir
  rw [Fin.sum_univ_three, e1 0, e1 1, e1 2, ← add_smul, ← add_smul, Kop_sq h, Kop_sq h, Kop_sq h, tower_eq, smul_smul]
  congr 1
  linear_combination (-(1 / 4 : ℂ)) * t

/-- 定理（中）：K = 1/2 の一重項の塔 ζ s と D(ζ s) はどちらも ΣG_a² = 3/4、つまり j = 1/2 -/
theorem casimir_half (lam : ℂ) {ζ : S3 → ℂ} (h : Sm ζ) (hl : ∀ p, lap ζ p = -3 * ζ p) (p : S3) :
    casimir (tower ζ) p = (3 / 4 : ℂ) • tower ζ p
      ∧ casimir (dirac lam (tower ζ)) p = (3 / 4 : ℂ) • dirac lam (tower ζ) p := by
  have hs := tower_sm h
  refine ⟨casimir_tower h 3 hl p, ?_⟩
  have e1 : casimir (tower ζ) = fun q => (3 / 4 : ℂ) • tower ζ q + (0 : ℂ) • tower ζ q := by
    funext q
    rw [casimir_tower h 3 hl q, zero_smul, add_zero]
  rw [casimir_comm lam hs, e1, dirac_lin lam (3 / 4) 0 hs hs p, zero_smul, add_zero]

end CFT.S3Op
