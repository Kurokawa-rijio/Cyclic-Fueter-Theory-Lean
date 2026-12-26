/-
  X.10（2）：54 の成分と su(2)_L ⊕ su(2)_R ⊕ su(4) の作用。

  VII.8 の Lie 環の同型 so(4) ≅ su(2)_L ⊕ su(2)_R（逆写像 `g4`）、so(6) ≅ su(4)（逆写像 `g6`）を使う。
  * 4×4 の対称トレースレス行列 ≅ su(2)_L ⊗ su(2)_R = (3, 3)：A ⊗ B ↦ g4(A, 0)g4(0, B)（`theta`、`theta_bijective`、`theta_equiv`）
  * 対角の su(2)（A = B）の随伴 3 は、その中に ι(Y)（第 4 軸と残りの軸の対称な組）として入り、[g4(X, X), ι(Y)] = ι([X, Y])（`iota_equiv`）
-/
import CFT.Unification.OrthogonalLieIrreducible
import CFT.Unification.PatiSalamLieEquiv
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace CFT.OrthLie

open Matrix CFT.Ellipsoid54 CFT.RepresentationIrreducibility CFT.PatiSalamLie TensorProduct

set_option maxHeartbeats 1000000

theorem g4_add (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : g4 (A + C) (B + D) = g4 A B + g4 C D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g4] <;> ring

theorem g4_smul (r : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 (r • A) (r • B) = r • g4 A B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g4] <;> ring

/-- 補題（中）：g4 は括弧を保つ -/
theorem g4_lie {X Y A B : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su 2) (hY : Y ∈ su 2) (hA : A ∈ su 2) (hB : B ∈ su 2) :
    g4 X Y * g4 A B - g4 A B * g4 X Y = g4 (X * A - A * X) (Y * B - B * Y) :=
  (congrArg Subtype.val (so4EquivSu2Su2.symm.map_lie ⟨(X, Y), hX, hY⟩ ⟨(A, B), hA, hB⟩)).symm

/-- 補題（中）：積は対称でトレース 0 -/
theorem prod_mem (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A 0 * g4 0 B ∈ symmTracelessSubmodule (Fin 4) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [g4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · simp [g4, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
    ring

theorem z_mem : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ su 2 := (su 2).zero_mem

theorem g4_l_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 (A + B) 0 = g4 A 0 + g4 B 0 := by
  rw [← g4_add, add_zero]
theorem g4_r_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 0 (A + B) = g4 0 A + g4 0 B := by
  rw [← g4_add, add_zero]
theorem g4_l_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : g4 (r • A) 0 = r • g4 A 0 := by
  rw [← g4_smul, smul_zero]
theorem g4_r_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : g4 0 (r • A) = r • g4 0 A := by
  rw [← g4_smul, smul_zero]

/-- su(2)_L ⊗ su(2)_R → 4×4 の対称トレースレス行列（定義） -/
noncomputable def theta : (su 2) ⊗[ℝ] (su 2) →ₗ[ℝ] symmTracelessSubmodule (Fin 4) :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun A B : su 2 => (⟨g4 A.1 0 * g4 0 B.1, prod_mem A.1 B.1⟩ : symmTracelessSubmodule (Fin 4)))
    (fun A A' B => Subtype.ext (by
      show g4 (A.1 + A'.1) 0 * g4 0 B.1 = g4 A.1 0 * g4 0 B.1 + g4 A'.1 0 * g4 0 B.1
      rw [g4_l_add, Matrix.add_mul]))
    (fun r A B => Subtype.ext (by
      show g4 (r • A.1) 0 * g4 0 B.1 = r • (g4 A.1 0 * g4 0 B.1)
      rw [g4_l_smul, Matrix.smul_mul]))
    (fun A B B' => Subtype.ext (by
      show g4 A.1 0 * g4 0 (B.1 + B'.1) = g4 A.1 0 * g4 0 B.1 + g4 A.1 0 * g4 0 B'.1
      rw [g4_r_add, Matrix.mul_add]))
    (fun r A B => Subtype.ext (by
      show g4 A.1 0 * g4 0 (r • B.1) = r • (g4 A.1 0 * g4 0 B.1)
      rw [g4_r_smul, Matrix.mul_smul])))

theorem theta_tmul (A B : su 2) : (theta (A ⊗ₜ[ℝ] B)).1 = g4 A.1 0 * g4 0 B.1 := rfl

/-- 定理（重）：作用との両立。[g4(X, Y), Θ(A ⊗ B)] = Θ([X, A] ⊗ B) + Θ(A ⊗ [Y, B]) -/
theorem theta_equiv (X Y A B : su 2) :
    g4 X.1 Y.1 * (theta (A ⊗ₜ[ℝ] B)).1 - (theta (A ⊗ₜ[ℝ] B)).1 * g4 X.1 Y.1
      = (theta (⁅X, A⁆ ⊗ₜ[ℝ] B)).1 + (theta (A ⊗ₜ[ℝ] ⁅Y, B⁆)).1 := by
  rw [theta_tmul, theta_tmul, theta_tmul]
  have h1 := g4_lie X.2 Y.2 A.2 z_mem
  have h2 := g4_lie X.2 Y.2 z_mem B.2
  rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at h1 h2
  show _ = g4 (X.1 * A.1 - A.1 * X.1) 0 * g4 0 B.1 + g4 A.1 0 * g4 0 (Y.1 * B.1 - B.1 * Y.1)
  rw [← h1, ← h2]
  noncomm_ring

/-- su(2) の座標（定義） -/
noncomputable def suCoord : su 2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im]
  map_add' A B := by
    ext i
    fin_cases i <;> rfl
  map_smul' r A := by
    show ![((r • A.1) 0 0).im, ((r • A.1) 0 1).re, ((r • A.1) 0 1).im] = r • ![(A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im]
    ext i
    fin_cases i <;> simp
  invFun u := ⟨cmat !![0, u 1; -u 1, 0] !![u 0, u 2; u 2, -u 0], su_mk
    (forall_fin2 (forall_fin2 (by simp [cmat_re]) (by simp [cmat_re])) (forall_fin2 (by simp [cmat_re]) (by simp [cmat_re])))
    (forall_fin2 (forall_fin2 (by simp [cmat_im]) (by simp [cmat_im])) (forall_fin2 (by simp [cmat_im]) (by simp [cmat_im])))
    (by rw [Matrix.trace_fin_two]; apply Complex.ext <;> simp [cmat_re, cmat_im])⟩
  left_inv A := by
    have t := congrArg Complex.im A.2.2
    rw [Matrix.trace_fin_two, Complex.add_im, Complex.zero_im] at t
    have r00 := su_re A.2 0 0
    have r11 := su_re A.2 1 1
    have r01 := su_re A.2 0 1
    have i01 := su_im A.2 0 1
    refine Subtype.ext (Matrix.ext (forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_))) <;> apply Complex.ext <;>
      simp [cmat_re, cmat_im] <;> linarith
  right_inv u := by
    ext i
    fin_cases i <;> simp [cmat_re, cmat_im]

theorem finrank_su2 : Module.finrank ℝ (su 2) = 3 := by
  rw [suCoord.finrank_eq, Module.finrank_fin_fun]

/-- 補題（中）：so(4) の生成子は g4 の像 -/
theorem skew4 (a b : Fin 4) : pairSkew a b = g4 (fL (pairSkew a b)) (fR (pairSkew a b)) := (g4_fLR (skew_trans a b)).symm

/-- 定理（重）：su(2)_L ⊕ su(2)_R の作用で、4×4 の対称トレースレス行列は既約 -/
theorem sym4_irreducible (W : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ)) (hW : W ≤ symmTracelessSubmodule (Fin 4))
    (h : ∀ X Y : su 2, ∀ S ∈ W, g4 X.1 Y.1 * S - S * g4 X.1 Y.1 ∈ W) : W = ⊥ ∨ W = symmTracelessSubmodule (Fin 4) :=
  symmTraceless_lie_irreducible (by simp) W hW fun a b S hS => by
    have k := h ⟨_, fL_mem (pairSkew a b)⟩ ⟨_, fR_mem (pairSkew a b)⟩ S hS
    unfold ad
    rw [skew4 a b]
    exact k

/-- 定理（重）：su(4) の作用で、6×6 の対称トレースレス行列（20 次元）は既約 -/
theorem sym6_irreducible (W : Submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ)) (hW : W ≤ symmTracelessSubmodule (Fin 6))
    (h : ∀ C : su 4, ∀ S ∈ W, g6 C.1 * S - S * g6 C.1 ∈ W) : W = ⊥ ∨ W = symmTracelessSubmodule (Fin 6) :=
  symmTraceless_lie_irreducible (by simp) W hW fun a b S hS => by
    have k := h ⟨_, f6_mem (pairSkew a b)⟩ S hS
    have e : g6 (f6 (pairSkew a b)) = pairSkew a b := g6_f6 (skew_trans a b)
    unfold ad
    rw [e] at k
    exact k

/-- 定理（重）：su(2)_L ⊕ su(2)_R ⊕ su(4) の作用で、4×6 の行列（24 次元）は既約 -/
theorem rect46_irreducible (W : Submodule ℝ (Matrix (Fin 4) (Fin 6) ℝ))
    (h : ∀ (X Y : su 2) (C : su 4), ∀ R ∈ W, g4 X.1 Y.1 * R - R * g6 C.1 ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have z6 : g6 (0 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g6] <;> rfl
  have z4 : g4 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g4]
  refine rect_lie_irreducible (by simp) (by simp) W (fun a b R hR => ?_) fun c d R hR => ?_
  · have k := h ⟨_, fL_mem (pairSkew a b)⟩ ⟨_, fR_mem (pairSkew a b)⟩ 0 R hR
    rw [skew4 a b]
    have e : g6 (0 : su 4).1 = 0 := z6
    rw [e, Matrix.mul_zero, sub_zero] at k
    exact k
  · have k := h 0 0 ⟨_, f6_mem (pairSkew c d)⟩ R hR
    have e : g6 (f6 (pairSkew c d)) = pairSkew c d := g6_f6 (skew_trans c d)
    have e2 : g4 (0 : su 2).1 (0 : su 2).1 = 0 := z4
    rw [e, e2, Matrix.zero_mul, zero_sub] at k
    simpa using W.neg_mem k

/-- 定理（重）：Θ は全単射。4×4 の対称トレースレス行列は (3, 3) -/
theorem theta_bijective : Function.Bijective theta := by
  have hs : Function.Surjective theta := by
    let W : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) := (LinearMap.range theta).map (symmTracelessSubmodule (Fin 4)).subtype
    have mem : ∀ x, (theta x).1 ∈ W := fun x => ⟨theta x, ⟨x, rfl⟩, rfl⟩
    have hW : W ≤ symmTracelessSubmodule (Fin 4) := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hinv : ∀ X Y : su 2, ∀ S ∈ W, g4 X.1 Y.1 * S - S * g4 X.1 Y.1 ∈ W := by
      rintro X Y _ ⟨_, ⟨x, rfl⟩, rfl⟩
      show g4 X.1 Y.1 * (theta x).1 - (theta x).1 * g4 X.1 Y.1 ∈ W
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        show g4 X.1 Y.1 * 0 - 0 * g4 X.1 Y.1 ∈ W
        rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
        exact W.zero_mem
      | tmul A B =>
        rw [theta_equiv]
        exact W.add_mem (mem _) (mem _)
      | add x y hx hy =>
        rw [map_add]
        have e : g4 X.1 Y.1 * (theta x + theta y).1 - (theta x + theta y).1 * g4 X.1 Y.1
            = (g4 X.1 Y.1 * (theta x).1 - (theta x).1 * g4 X.1 Y.1) + (g4 X.1 Y.1 * (theta y).1 - (theta y).1 * g4 X.1 Y.1) := by
          show g4 X.1 Y.1 * ((theta x).1 + (theta y).1) - ((theta x).1 + (theta y).1) * g4 X.1 Y.1 = _
          rw [Matrix.mul_add, Matrix.add_mul]
          abel
        rw [e]
        exact W.add_mem hx hy
    have hne : W ≠ ⊥ := fun h => by
      have k := mem (suCoord.symm ![1, 0, 0] ⊗ₜ[ℝ] suCoord.symm ![1, 0, 0])
      rw [h, Submodule.mem_bot, theta_tmul] at k
      have k0 := congrFun (congrFun k 0) 0
      simp [suCoord, g4, Matrix.mul_apply, Fin.sum_univ_four, cmat_re, cmat_im] at k0
    intro y
    have ht := (sym4_irreducible W hW hinv).resolve_left hne
    have hy : y.1 ∈ W := by rw [ht]; exact y.2
    obtain ⟨y', ⟨x, rfl⟩, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hd : Module.finrank ℝ ((su 2) ⊗[ℝ] (su 2)) = Module.finrank ℝ (symmTracelessSubmodule (Fin 4)) := by
    rw [Module.finrank_tensorProduct, finrank_su2, finrank_symmTraceless_fin4]
  haveI : FiniteDimensional ℝ (su 2) := Module.Finite.equiv suCoord.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩

/-- 対角の su(2) の随伴表現の、4×4 の対称トレースレス行列への入り方（定義） -/
def iotaM (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, (A 0 1).im; 0, 0, 0, (A 0 1).re; 0, 0, 0, (A 0 0).im; (A 0 1).im, (A 0 1).re, (A 0 0).im, 0]

theorem iotaM_mem (A : Matrix (Fin 2) (Fin 2) ℂ) : iotaM A ∈ symmTracelessSubmodule (Fin 4) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [iotaM]
  · simp [iotaM, Matrix.trace, Fin.sum_univ_four]

/-- ι : su(2) → 4×4 の対称トレースレス行列（定義） -/
def iota : su 2 →ₗ[ℝ] symmTracelessSubmodule (Fin 4) where
  toFun A := ⟨iotaM A.1, iotaM_mem A.1⟩
  map_add' A B := Subtype.ext (by
    show iotaM (A.1 + B.1) = iotaM A.1 + iotaM B.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [iotaM])
  map_smul' r A := Subtype.ext (by
    show iotaM (r • A.1) = r • iotaM A.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [iotaM])

theorem iota_injective : Function.Injective iota := fun A B h => by
  have k := congrArg Subtype.val h
  have h0 : (A.1 0 1).im = (B.1 0 1).im := congrFun (congrFun k 0) 3
  have h1 : (A.1 0 1).re = (B.1 0 1).re := congrFun (congrFun k 1) 3
  have h2 : (A.1 0 0).im = (B.1 0 0).im := congrFun (congrFun k 2) 3
  refine suCoord.injective ?_
  show ![(A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im] = ![(B.1 0 0).im, (B.1 0 1).re, (B.1 0 1).im]
  rw [h0, h1, h2]

/-- 補題（中）：su(2) の括弧の成分 -/
theorem su2_bracket {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su 2) (hY : Y ∈ su 2) :
    ((X * Y - Y * X) 0 0).im = 2 * ((X 0 1).re * (Y 0 1).im - (X 0 1).im * (Y 0 1).re) ∧
    ((X * Y - Y * X) 0 1).re = 2 * ((X 0 1).im * (Y 0 0).im - (X 0 0).im * (Y 0 1).im) ∧
    ((X * Y - Y * X) 0 1).im = 2 * ((X 0 0).im * (Y 0 1).re - (X 0 1).re * (Y 0 0).im) := by
  have f : ∀ {A : Matrix (Fin 2) (Fin 2) ℂ}, A ∈ su 2 → (A 0 0).re = 0 ∧ (A 1 1).re = 0 ∧ (A 1 1).im = -(A 0 0).im ∧
      (A 1 0).re = -(A 0 1).re ∧ (A 1 0).im = (A 0 1).im := fun {A} hA => by
    have t := congrArg Complex.im hA.2
    rw [Matrix.trace_fin_two, Complex.add_im, Complex.zero_im] at t
    have r00 := su_re hA 0 0
    have r11 := su_re hA 1 1
    exact ⟨by linarith, by linarith, by linarith, su_re hA 0 1, su_im hA 0 1⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := f hX
  obtain ⟨b1, b2, b3, b4, b5⟩ := f hY
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  refine ⟨by ring, by ring, by ring⟩

/-- 定理（重）：対角の su(2) の作用で、ι(Y) は随伴として変わる：[g4(X, X), ι(Y)] = ι([X, Y]) -/
theorem iota_equiv (X Y : su 2) : g4 X.1 X.1 * (iota Y).1 - (iota Y).1 * g4 X.1 X.1 = (iota ⁅X, Y⁆).1 := by
  obtain ⟨h1, h2, h3⟩ := su2_bracket X.2 Y.2
  show g4 X.1 X.1 * iotaM Y.1 - iotaM Y.1 * g4 X.1 X.1 = iotaM (X.1 * Y.1 - Y.1 * X.1)
  unfold iotaM
  rw [h1, h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

end CFT.OrthLie

