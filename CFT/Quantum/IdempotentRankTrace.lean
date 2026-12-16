/-
  F2-4.2 : rank of an idempotent = its trace.
  See the subdivided book F2-4.2 for the mathematical context.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace CFT.Quantum.IdempotentRankTrace

open LinearMap Matrix

variable {K : Type*} [Field K]

/-- F2-4.2, linear-map form: the trace of an idempotent endomorphism equals
    the dimension of its range. -/
theorem finrank_range_eq_trace_of_idempotent {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {f : V →ₗ[K] V} (hf : f ∘ₗ f = f) :
    (Module.finrank K (LinearMap.range f) : K) = LinearMap.trace K V f := by
  have hproj : LinearMap.IsProj (LinearMap.range f) f := by
    refine ⟨fun x => ⟨x, rfl⟩, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hx
    have h : f (f y) = f y := by
      have h2 := congrArg (fun g : V →ₗ[K] V => g y) hf
      simpa [LinearMap.comp_apply] using h2
    exact h
  exact (LinearMap.IsProj.trace hproj).symm

/-- F2-4.2, matrix form: the rank of an idempotent matrix (cast to K) equals its trace. -/
theorem rank_eq_trace_of_idempotent {n : ℕ} (P : Matrix (Fin n) (Fin n) K)
    (hP : P * P = P) : (P.rank : K) = Matrix.trace P := by
  have hf : P.toLin' ∘ₗ P.toLin' = P.toLin' := by
    rw [← Matrix.toLin'_mul, hP]
  have h := finrank_range_eq_trace_of_idempotent (K := K) hf
  have hrank : (P.rank : K) = (Module.finrank K (LinearMap.range P.toLin') : K) := by
    rw [Matrix.rank_eq_finrank_range_toLin P (Pi.basisFun K (Fin n))
      (Pi.basisFun K (Fin n)), Matrix.toLin_eq_toLin']
  rw [hrank, h, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)) P.toLin',
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end CFT.Quantum.IdempotentRankTrace
