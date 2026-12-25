import CFT.Quantum.SphericalReductionAngleDensity
import CFT.Foundations.TrigFunctionField
import CFT.Foundations.HypothesisType

/-!
# 球対称の縮約（Φ = R² の形）を、微分をもつ体の上で述べる

`spherical_reduction_density_phi` は微分をもつ体を ℝ にとっているので、N, A, R が時空の関数を表さない。
ここでは標数 0 の体 S の上で、円周率の役の定数を p として述べる。帽子と首は `CFT.TrigField` の体の中で例になる。
-/

open CFT.S4

namespace CFT.SphericalReductionField

/-- 定理（中）：角度積分した Einstein–Yang–Mills の密度は Φ = R²、U = 2 − 2ℓ²/Φ のディラトン重力の密度から
    全微分を引いたもの。仮定：球対称な座標の仮定、p, G, g ≠ 0、ℓ² = 4pG/g² -/
theorem spherical_reduction_density_field {S : Type*} [Field S] [CharZero S] {d : Fin 4 → Derivation ℤ S S}
    (N A R s c p G g l : S) (H : SphD d N A R s c) (hp : p ≠ 0)
    (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * p * G / g ^ 2) :
    1 / (16 * p * G) * (4 * p) * (N * A * R ^ 2 * Rsc d (giD N A R s) (GD d N A R s c))
        - N * A * (1 / (4 * g ^ 2) * (4 * p) * (R ^ 2) * (2 / (R ^ 2) ^ 2))
      = N * A / (4 * G)
          * (R ^ 2 * CFT.JT.R2D d N A
            + (-(N⁻¹ * (2 * R * d 0 R)) ^ 2 + (A⁻¹ * (2 * R * d 1 R)) ^ 2) / (2 * R ^ 2)
            + (2 - 2 * l ^ 2 / R ^ 2))
        - CFT.JT.DivD d N A R / (2 * G)
      ∧ CFT.JT.DivD d N A R
          = d 0 (-(A * N⁻¹ * (2 * R * d 0 R))) + d 1 (N * A⁻¹ * (2 * R * d 1 R)) := by
  have hR : R ≠ 0 := H.hR
  have h := CFT.ReducedNeckAssembly.spherical_reduction_density d N A R s c p G g l H hp hG hg hl
  have hkin := CFT.IX10Reduction.kinetic_term_phi_form N A R (d 0 R) (d 1 R) hR
  have hcoeff : 1 / (16 * p * G) * (4 * p) = 4 * p / (16 * p * G) := by ring
  have hym : N * A * (1 / (4 * g ^ 2) * (4 * p) * (R ^ 2) * (2 / (R ^ 2) ^ 2))
      = 2 * p * N * A / (g ^ 2 * R ^ 2) := by
    field_simp
    ring
  refine ⟨?_, h.2⟩
  rw [hcoeff, hym, ← hkin]
  exact h.1

/-- 定理（中）：首（AdS₂ × S²、R = 1）が仮定をみたす -/
theorem reduction_nonempty : hyp% spherical_reduction_density_field :=
  ⟨FractionRing CFT.TrigField.P, inferInstance, CFT.TrigField.charZeroK _, CFT.TrigField.d _, 1, CFT.TrigField.co _ 0, 1,
    CFT.TrigField.si _ 2, CFT.TrigField.co _ 2, 1, 1, 2, 1, CFT.TrigField.neck_sphD _, one_ne_zero, one_ne_zero,
    (haveI := CFT.TrigField.charZeroK (FractionRing CFT.TrigField.P); two_ne_zero),
    (haveI := CFT.TrigField.charZeroK (FractionRing CFT.TrigField.P); by norm_num), trivial⟩

end CFT.SphericalReductionField
