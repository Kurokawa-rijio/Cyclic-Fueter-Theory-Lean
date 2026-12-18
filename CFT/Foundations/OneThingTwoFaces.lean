/-
  I.8 の組立て：量子半球（ユークリッドの面）と相対双曲面（Minkowski の面）は、
  一つの M₂(ℂ) の二つの実構造 τ₁, τ₂ の固定点集合として現れる「一つのものの二つの顔」。

  * τ₁ 固定 ⟹ 実パラメータの M(x)（四元数）で、det = Σxᵢ² ≥ 0（`CFT.G1.g1_tau1_fixed_det`）
  * τ₂ 固定 ⟹ 虚の切り口 M(x₀, −iy) で、det = x₀² − |y|²（`CFT.G1.g1_tau2_fixed_lorentz`）
  * 二つの実構造は同じ M₂(ℂ) の上にあり、κ = τ₁∘τ₂（`CFT.G1.g1_kappa_eq_tau1_tau2`）
  * 二つの切り口は回転 z_k ↦ c z_k で det = x₀² + c²|x|² と滑らかにつながる（`CFT.RootDuality.wick_path`）
  半球模型・共形性・赤道が双曲面の無限遠であることは `CFT.RootDuality` の hemisphere_* と equator_at_infinity。
-/
import CFT.Foundations.G1RealStructures

namespace CFT.TwoFaces

open CFT.G1

/-- I.8（組立て定理・中）：一つの 2×2 複素行列 A について、τ₁ で固定されればユークリッドの面
    （det = Σxᵢ² ≥ 0）、τ₂ で固定されれば Minkowski の面（A = M(x₀, −iy)、det = x₀² − |y|²）にあり、
    二つの実構造は κ = τ₁∘τ₂ で結ばれる。種類：組立て定理／強さ：任意の A／仮定：なし -/
theorem two_faces (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (tau1 A = A → ∃ x0 x1 x2 x3 : ℝ, A.det = ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ)
        ∧ 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
      ∧ (tau2 A = A → ∃ x0 y1 y2 y3 : ℝ, A = CFT.RootDuality.M x0 (-Complex.I * y1)
          (-Complex.I * y2) (-Complex.I * y3)
          ∧ A.det = ((x0 ^ 2 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2 : ℝ) : ℂ))
      ∧ kappa A = tau1 (tau2 A) :=
  ⟨g1_tau1_fixed_det A, g1_tau2_fixed_lorentz A, g1_kappa_eq_tau1_tau2 A⟩

end CFT.TwoFaces
