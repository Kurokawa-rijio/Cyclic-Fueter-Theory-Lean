/-
  階数の下半連続性（小行列式による形）。

  行列の族が連続に依存するとき、ある点で小行列式が零でなければ、
  その近傍では小行列式は零でなく、対応する線形写像は単射のままである。
  したがって、一点で示した「斉次方程式の解は零だけ」という主張は、
  係数が連続に依存する範囲では近傍へ持ち上がる。

  ここで示すのはこの一般の段だけである。個々の係数行列について、
  どの行を選ぶか、その小行列式が零でないこと、係数の連続性（多項式であること）、
  および既約成分の上での稠密性は含まない。
-/
import Mathlib

open Filter Topology
open scoped Matrix

namespace CFT.RankLowerSemicontinuity

variable {X : Type*} [TopologicalSpace X] {n m : ℕ}

/-- 連続な行列の族の行列式は連続である（Leibniz の公式による） -/
theorem continuous_det_of_continuous (M : X → Matrix (Fin n) (Fin n) ℝ)
    (hM : Continuous M) : Continuous fun x => (M x).det := by
  have hdet : (fun x => (M x).det)
      = fun x => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M x (σ i) i :=
    funext fun x => Matrix.det_apply' (M x)
  rw [hdet]
  refine continuous_finset_sum _ fun σ _ => ?_
  refine Continuous.mul continuous_const ?_
  refine continuous_finset_prod _ fun i _ => ?_
  exact (continuous_apply i).comp ((continuous_apply (σ i)).comp hM)

/-- 一点で小行列式（正方行列の行列式）が零でなければ、近傍で線形写像は単射である -/
theorem injective_near_of_det_ne_zero (M : X → Matrix (Fin n) (Fin n) ℝ)
    (hM : Continuous M) (x₀ : X) (h₀ : (M x₀).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, Function.Injective (fun v => M x *ᵥ v) := by
  have hdet := (continuous_det_of_continuous M hM).continuousAt.eventually_ne h₀
  filter_upwards [hdet] with x hx v w hvw
  have hunit : IsUnit (M x).det := isUnit_iff_ne_zero.mpr hx
  have h := congrArg (fun y => (M x)⁻¹ *ᵥ y) hvw
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h
  exact h

/-- 一点で小行列式が零でなければ、近傍で斉次方程式 `M x *ᵥ v = 0` の解は `v = 0` だけである -/
theorem eq_zero_near_of_det_ne_zero (M : X → Matrix (Fin n) (Fin n) ℝ)
    (hM : Continuous M) (x₀ : X) (h₀ : (M x₀).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : Fin n → ℝ, M x *ᵥ v = 0 → v = 0 := by
  filter_upwards [injective_near_of_det_ne_zero M hM x₀ h₀] with x hx v hv
  apply hx
  show M x *ᵥ v = M x *ᵥ 0
  rw [hv, Matrix.mulVec_zero]

/-- 長方行列の族について、行の選択 `s` で切り取った小行列の行列式が一点で零でなければ、
    近傍で長方行列の定める線形写像は単射である（階数の下半連続性） -/
theorem injective_near_of_minor_ne_zero (M : X → Matrix (Fin m) (Fin n) ℝ)
    (s : Fin n → Fin m)
    (hminor : Continuous fun x => Matrix.of (fun i j => M x (s i) j))
    (x₀ : X) (h₀ : (Matrix.of (fun i j => M x₀ (s i) j)).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, Function.Injective (fun v => M x *ᵥ v) := by
  have hsq := injective_near_of_det_ne_zero
    (fun x => Matrix.of (fun i j => M x (s i) j)) hminor x₀ h₀
  filter_upwards [hsq] with x hx v w hvw
  apply hx
  funext i
  have h := congrFun hvw (s i)
  simpa [Matrix.mulVec, Matrix.dotProduct] using h

end CFT.RankLowerSemicontinuity
