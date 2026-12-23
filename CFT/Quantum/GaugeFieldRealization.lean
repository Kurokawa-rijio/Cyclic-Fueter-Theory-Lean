/-
  鍵 K1（共通の土台）：磁気の ansatz のゲージ場の微分の表 `ymdA` が、実際の偏微分であること。

  A¹ = W(t, x) dθ、A² = W(t, x) sin θ dφ、A³ = cos θ dφ の成分 A^a_j（`ymA`）を、
  座標 (t, x, θ, φ) のそれぞれで微分すると、表 `ymdA` の値になる。
  場の強さ `ymF` は、この表から F = dA + A ∧ A として作っているので、
  これで `ymF`・応力 `ymT` も実際の微分から計算したものになる（独立の検証での指摘 2026-12-23 への対応）。
-/
import CFT.Quantum.SphericalJetRealization
import CFT.Quantum.YangMillsAnsatzStress

namespace CFT.ReducedAction

open Real CFT.DAlembert CFT.YMAnsatz

/-- 定理（中）：ゲージ場の成分の四つの偏微分は表 `ymdA` の値。仮定：W は (t, x) で微分可能 -/
theorem ymdA_realized {W : ℝ × ℝ → ℝ} {t x : ℝ} (hW : DifferentiableAt ℝ W (t, x)) (θ φ : ℝ) (a : Fin 3) (j : Fin 4) :
    HasDerivAt (fun s => ymA (W (s, x)) (sin θ) (cos θ) a j)
      (ymdA (W (t, x)) (pE W (t, x)) (pC W (t, x)) (sin θ) (cos θ) 0 a j) t ∧
    HasDerivAt (fun s => ymA (W (t, s)) (sin θ) (cos θ) a j)
      (ymdA (W (t, x)) (pE W (t, x)) (pC W (t, x)) (sin θ) (cos θ) 1 a j) x ∧
    HasDerivAt (fun s => ymA (W (t, x)) (sin s) (cos s) a j)
      (ymdA (W (t, x)) (pE W (t, x)) (pC W (t, x)) (sin θ) (cos θ) 2 a j) θ ∧
    HasDerivAt (fun _ : ℝ => ymA (W (t, x)) (sin θ) (cos θ) a j)
      (ymdA (W (t, x)) (pE W (t, x)) (pC W (t, x)) (sin θ) (cos θ) 3 a j) φ := by
  have d0 := line_pE hW
  have d1 := line_pC hW
  have z : ∀ c y : ℝ, HasDerivAt (fun _ : ℝ => c) 0 y := fun c y => hasDerivAt_const y c
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases j
    · exact z 0 t
    · exact z 0 t
    · exact d0
    · exact z 0 t
    · exact z 0 t
    · exact z 0 t
    · exact z 0 t
    · exact d0.mul_const (sin θ)
    · exact z 0 t
    · exact z 0 t
    · exact z 0 t
    · exact z (cos θ) t
  · fin_cases a <;> fin_cases j
    · exact z 0 x
    · exact z 0 x
    · exact d1
    · exact z 0 x
    · exact z 0 x
    · exact z 0 x
    · exact z 0 x
    · exact d1.mul_const (sin θ)
    · exact z 0 x
    · exact z 0 x
    · exact z 0 x
    · exact z (cos θ) x
  · fin_cases a <;> fin_cases j
    · exact z 0 θ
    · exact z 0 θ
    · exact z (W (t, x)) θ
    · exact z 0 θ
    · exact z 0 θ
    · exact z 0 θ
    · exact z 0 θ
    · exact (Real.hasDerivAt_sin θ).const_mul (W (t, x))
    · exact z 0 θ
    · exact z 0 θ
    · exact z 0 θ
    · exact Real.hasDerivAt_cos θ
  · have e : ymdA (W (t, x)) (pE W (t, x)) (pC W (t, x)) (sin θ) (cos θ) 3 a j = 0 := by
      fin_cases a <;> fin_cases j <;> rfl
    rw [e]
    exact z _ φ

end CFT.ReducedAction
