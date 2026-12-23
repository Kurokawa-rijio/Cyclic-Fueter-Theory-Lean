/-
  Hamilton–Jacobi の位相と WKB 波動関数：σ の存在。

  Cb − 4c²(b² + ℓ²) > 0 の点では、σ(y) = √(Cy − 4c²(y² + ℓ²)) と
  置くことで、σ は b で微分可能で σ(b) ≠ 0、
  σ(b)² = Cb − 4c²(b² + ℓ²)、σ(b)σ′ = (C − 8c²b)/2 をみたす。
  したがって位相 S(a, b) = aσ(b) の偏微分は Hamilton–Jacobi 方程式を
  みたし、波動関数 Ψ(a, b) = e^{iaσ(b)} / σ(b) の実際の偏微分は
  Wheeler–DeWitt 作用素の式をみたす。作用素の順序付けの選択は
  仮定として型に明示される。
-/
import CFT.Spherical.HjWkbFunctionLevel
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CFT.HjWkbSigma

/-- σ の存在: Cb − 4c²(b² + ℓ²) > 0 なら、平方根で与えられる σ が
b で微分可能で、σ(b) ≠ 0、σ(b)² = Cb − 4c²(b² + ℓ²)、
σ(b)σ′ = (C − 8c²b)/2 をみたす。 -/
theorem exists_sigma (b c l C : ℝ)
    (hpos : 0 < C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2)) :
    ∃ σ : ℝ → ℝ, ∃ σ' : ℝ,
      HasDerivAt σ σ' b ∧ σ b ≠ 0
        ∧ σ b ^ 2 = C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2)
        ∧ σ b * σ' = (C - 8 * c ^ 2 * b) / 2 := by
  have hf : HasDerivAt (fun y : ℝ => C * y - 4 * c ^ 2 * (y ^ 2 + l ^ 2))
      (C - 8 * c ^ 2 * b) b := by
    have h1 := (hasDerivAt_id' b).const_mul C
    have h2 := (((hasDerivAt_id' b).pow 2).add_const (l ^ 2)).const_mul
      (4 * c ^ 2)
    exact (h1.sub h2).congr_deriv (by ring)
  have hs0 : Real.sqrt (C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨fun y : ℝ => Real.sqrt (C * y - 4 * c ^ 2 * (y ^ 2 + l ^ 2)),
    (C - 8 * c ^ 2 * b)
      / (2 * Real.sqrt (C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2))),
    hf.sqrt (ne_of_gt hpos), hs0, Real.sq_sqrt hpos.le, ?_⟩
  field_simp
  ring

/-- σ の存在込みの系: b ≠ 0、c ≠ 0、Cb − 4c²(b² + ℓ²) > 0 なら、
関係式をみたす σ とその微分の値 σ′ が存在し、位相 S(a, b) = aσ(b) の
偏微分が Hamilton–Jacobi 方程式をみたし、波動関数
Ψ(a, b) = e^{iaσ(b)} / σ(b) が Wheeler–DeWitt 作用素の式をみたす。 -/
theorem hj_wkb_wdw_with_sigma_exists (a b c l C : ℝ)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hpos : 0 < C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2)) :
    ∃ σ : ℝ → ℝ, ∃ σ' : ℝ,
      HasDerivAt σ σ' b ∧ σ b ≠ 0
        ∧ σ b ^ 2 = C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2)
        ∧ σ b * σ' = (C - 8 * c ^ 2 * b) / 2
        ∧ HasDerivAt (fun x : ℝ => CFT.HjWkbFunction.phase σ x b) (σ b) a
        ∧ HasDerivAt (fun y : ℝ => CFT.HjWkbFunction.phase σ a y) (a * σ') b
        ∧ CFT.AlphaCompleteA.Hfun a b (σ b) (a * σ') c l = 0
        ∧ -(1 / (4 * (c : ℂ)))
            * ((a : ℂ) * (-((σ b : ℂ) ^ 2) * CFT.HjWkbFunction.psi σ a b)
              - 2 * (b : ℂ)
                * (Complex.I * (σ' : ℂ) * CFT.HjWkbFunction.psi σ a b
                  + Complex.I * (σ b : ℂ)
                    * ((Complex.I * (a : ℂ) * (σ' : ℂ)
                        - (σ' : ℂ) / (σ b : ℂ))
                      * CFT.HjWkbFunction.psi σ a b)))
          - (c : ℂ) * (a : ℂ) * ((b : ℂ) ^ 2 - (l : ℂ) ^ 2)
            * CFT.HjWkbFunction.psi σ a b = 0 := by
  obtain ⟨σ, σ', hσ, hσ0, hs2, hss⟩ := exists_sigma b c l C hpos
  have hj := CFT.HjWkbFunction.hj_wkb_wdw_function σ a b c l C σ'
    hb hc hσ0 hσ hs2 hss
  exact ⟨σ, σ', hσ, hσ0, hs2, hss, hj.1, hj.2.1, hj.2.2.1,
    hj.2.2.2.2.2.2.2⟩

end CFT.HjWkbSigma
