/-
  I.6 の小命題 (b)：ゲージ則 F′ = gFg⁻¹ を、行列値の滑らかな関数の環に当てはめる。

  環：m × m 行列で、成分が ℝⁿ 上の滑らかな関数（`CFT.SmoothBridge.Sm n`）のもの。
  偏微分：成分ごとの ∂ᵢ（`CFT.SmoothBridge.pd`）。これは加法的で、行列の積について Leibniz 則を満たし、
  二つの偏微分は可換（`pd_comm`、二階の対称性）。
  したがって `CFT.GaugeCov.curvature_gauge_covariant` がそのまま使える。
-/
import CFT.Foundations.SmoothFunctionDerivations
import CFT.Foundations.GaugeCurvatureCovariance

namespace CFT.GaugeCovSmooth

open CFT.SmoothBridge

variable (n m : ℕ)

/-- 行列値の滑らかな関数の成分ごとの偏微分 ∂ᵢ（定義、加法的な写像） -/
noncomputable def dMat (i : Fin n) :
    Matrix (Fin m) (Fin m) (Sm n) →+ Matrix (Fin m) (Fin m) (Sm n) :=
  AddMonoidHom.mk' (fun M => M.map (pd n i)) (by
    intro M N
    ext a b
    simp [Matrix.map_apply, map_add])

theorem dMat_apply (i : Fin n) (M : Matrix (Fin m) (Fin m) (Sm n)) (a b : Fin m) :
    dMat n m i M a b = pd n i (M a b) :=
  rfl

/-- I.6 (b1)（補題・中）：成分ごとの偏微分は行列の積について Leibniz 則を満たす。
    ∂ᵢ(MN) = (∂ᵢM)N + M(∂ᵢN)。仮定なし -/
theorem dMat_mul (i : Fin n) (M N : Matrix (Fin m) (Fin m) (Sm n)) :
    dMat n m i (M * N) = dMat n m i M * N + M * dMat n m i N := by
  refine Matrix.ext fun a b => ?_
  simp only [dMat_apply, Matrix.add_apply, Matrix.mul_apply, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- I.6 (b2)（補題・中）：二つの成分ごとの偏微分は可換。∂ᵢ∂ⱼM = ∂ⱼ∂ᵢM。仮定なし（`pd_comm`） -/
theorem dMat_comm (i j : Fin n) (M : Matrix (Fin m) (Fin m) (Sm n)) :
    dMat n m i (dMat n m j M) = dMat n m j (dMat n m i M) := by
  refine Matrix.ext fun a b => ?_
  simp only [dMat_apply]
  exact pd_comm n i j (M a b)

/-- I.6 (b)（組立て定理・中）：行列値の滑らかな関数の接続 A = (A_i, A_j) について、ゲージ変換
    A′ = gAg⁻¹ + g ∂(g⁻¹)（g e = e g = 1）のもとで曲率は F′ = gFg⁻¹ に変わる。
    種類：組立て定理／強さ：任意の次元 n、任意の行列の大きさ m、任意の二方向 i, j／仮定：g e = e g = 1 -/
theorem curvature_gauge_covariant_smooth (i j : Fin n) (g e A₁ A₂ : Matrix (Fin m) (Fin m) (Sm n))
    (hge : g * e = 1) (heg : e * g = 1) :
    dMat n m i (g * A₂ * e + g * dMat n m j e) - dMat n m j (g * A₁ * e + g * dMat n m i e)
        + ((g * A₁ * e + g * dMat n m i e) * (g * A₂ * e + g * dMat n m j e)
          - (g * A₂ * e + g * dMat n m j e) * (g * A₁ * e + g * dMat n m i e))
      = g * (dMat n m i A₂ - dMat n m j A₁ + (A₁ * A₂ - A₂ * A₁)) * e :=
  CFT.GaugeCov.curvature_gauge_covariant (dMat n m i) (dMat n m j) (dMat_mul n m i) (dMat_mul n m j)
    (dMat_comm n m i j) g e A₁ A₂ hge heg

end CFT.GaugeCovSmooth
