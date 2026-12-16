/-
  F2-2.2a(i)：Casimir C = Σ X_a² が各 X_a と可換

  F2-2.2a は Schur の補題によるスカラー性の二段：
    (i) C が各 X_a と可換（したがって SO(4) の作用と可換）——本モジュールで証明。
    (ii) H_k が SO(4) の既約表現——OPEN のまま（Lean 化が重い）。
  (i) は交換関係 [X_a, X_b] = 2ε_abc X_c だけからの代数計算で、
  `CFT.F3Spec.SU2Rel` の抽象的な枠組みで示す。具体的な枠 D1 D2 D3 には
  `CFT.F3Spec.concrete_su2` を介して適用される（`cas_comm_D1` ほか）。
  証明の核：[X1, X2²] = 2X3X2 + 2X2X3、[X1, X3²] = −2X2X3 − 2X3X2 で相殺。
  F2-2.2b（一点での値 −k(k+2)、p_k の計算）と組み合わせれば、(ii) が
  済んだときに H_k 上の Casimir が一般の k で決まる。
-/
import Mathlib
import CFT.Quantum.F3VectorSpectrum

namespace CFT.F2Casimir

open CFT.F3Spec

section Abstract

variable {M : Type*} [AddCommGroup M] {X1 X2 X3 : M →+ M}

/-- 【F2C-1】Casimir は X1 と可換：X1 ∘ C = C ∘ X1 -/
theorem cas_comm_X1 (h : SU2Rel X1 X2 X3) (g : M) :
    X1 (cas X1 X2 X3 g) = cas X1 X2 X3 (X1 g) := by
  have e12 : ∀ v, X1 (X2 v) = X2 (X1 v) + (2 : ℤ) • X3 v := fun v => by
    rw [← h.r12 v]; abel
  have e13 : ∀ v, X1 (X3 v) = X3 (X1 v) - (2 : ℤ) • X2 v := fun v => by
    rw [← h.r31 v]; abel
  simp only [cas, map_add, map_sub]
  rw [e12 (X2 g), e12 g, e13 (X3 g), e13 g]
  simp only [map_add, map_sub, map_zsmul, smul_add, smul_sub]
  abel

/-- 【F2C-2】Casimir は X2 と可換：X2 ∘ C = C ∘ X2 -/
theorem cas_comm_X2 (h : SU2Rel X1 X2 X3) (g : M) :
    X2 (cas X1 X2 X3 g) = cas X1 X2 X3 (X2 g) := by
  have e21 : ∀ v, X2 (X1 v) = X1 (X2 v) - (2 : ℤ) • X3 v := fun v => by
    rw [← h.r12 v]; abel
  have e23 : ∀ v, X2 (X3 v) = X3 (X2 v) + (2 : ℤ) • X1 v := fun v => by
    rw [← h.r23 v]; abel
  simp only [cas, map_add, map_sub]
  rw [e21 (X1 g), e21 g, e23 (X3 g), e23 g]
  simp only [map_add, map_sub, map_zsmul, smul_add, smul_sub]
  abel

/-- 【F2C-3】Casimir は X3 と可換：X3 ∘ C = C ∘ X3 -/
theorem cas_comm_X3 (h : SU2Rel X1 X2 X3) (g : M) :
    X3 (cas X1 X2 X3 g) = cas X1 X2 X3 (X3 g) := by
  have e31 : ∀ v, X3 (X1 v) = X1 (X3 v) + (2 : ℤ) • X2 v := fun v => by
    rw [← h.r31 v]; abel
  have e32 : ∀ v, X3 (X2 v) = X2 (X3 v) - (2 : ℤ) • X1 v := fun v => by
    rw [← h.r23 v]; abel
  simp only [cas, map_add, map_sub]
  rw [e31 (X1 g), e31 g, e32 (X2 g), e32 g]
  simp only [map_add, map_sub, map_zsmul, smul_add, smul_sub]
  abel

end Abstract

section Concrete

open CFT.F3Spec

/-- 【F2C-4】具体的な枠でも Casimir は D1 と可換 -/
theorem cas_comm_D1 (g : P4) :
    D1 (D1 (D1 g) + D2 (D2 g) + D3 (D3 g))
      = D1 (D1 (D1 g)) + D2 (D2 (D1 g)) + D3 (D3 (D1 g)) := by
  have h := cas_comm_X1 (M := P4)
    (X1 := (D1 : P4 →ₗ[ℚ] P4).toAddMonoidHom)
    (X2 := (D2 : P4 →ₗ[ℚ] P4).toAddMonoidHom)
    (X3 := (D3 : P4 →ₗ[ℚ] P4).toAddMonoidHom) concrete_su2 g
  simp only [cas, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe] at h
  exact h

/-- 【F2C-5】具体的な枠でも Casimir は D2 と可換 -/
theorem cas_comm_D2 (g : P4) :
    D2 (D1 (D1 g) + D2 (D2 g) + D3 (D3 g))
      = D1 (D1 (D2 g)) + D2 (D2 (D2 g)) + D3 (D3 (D2 g)) := by
  have h := cas_comm_X2 (M := P4)
    (X1 := (D1 : P4 →ₗ[ℚ] P4).toAddMonoidHom)
    (X2 := (D2 : P4 →ₗ[ℚ] P4).toAddMonoidHom)
    (X3 := (D3 : P4 →ₗ[ℚ] P4).toAddMonoidHom) concrete_su2 g
  simp only [cas, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe] at h
  exact h

/-- 【F2C-6】具体的な枠でも Casimir は D3 と可換 -/
theorem cas_comm_D3 (g : P4) :
    D3 (D1 (D1 g) + D2 (D2 g) + D3 (D3 g))
      = D1 (D1 (D3 g)) + D2 (D2 (D3 g)) + D3 (D3 (D3 g)) := by
  have h := cas_comm_X3 (M := P4)
    (X1 := (D1 : P4 →ₗ[ℚ] P4).toAddMonoidHom)
    (X2 := (D2 : P4 →ₗ[ℚ] P4).toAddMonoidHom)
    (X3 := (D3 : P4 →ₗ[ℚ] P4).toAddMonoidHom) concrete_su2 g
  simp only [cas, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe] at h
  exact h

end Concrete

end CFT.F2Casimir
