/-
  Hamilton–Jacobi の厳密解と WKB 波動関数の Wheeler–DeWitt 方程式

  同じ実の量 σ とその微分の値 σ′ が
    σ² = Cb − 4c²(b² + ℓ²)、σσ′ = (C − 8c²b)/2
  をみたすとき、運動量 (p_a, p_b) = (σ, aσ′) での縮約 Hamiltonian は 0 であり、
  WKB 波動関数 Ψ = e^{iaσ}/σ は Wheeler–DeWitt 作用素の式をみたす。
  前者は位相 S = aσ(b) の偏微分 (∂_a S, ∂_b S) = (σ, aσ′) を代入した
  Hamilton–Jacobi 方程式、後者はその位相をもつ波動関数に対する量子の方程式である。
-/
import CFT.Spherical.CompletionNeckDynamics

namespace CFT.HjWkb

/-- 種類：組立て定理（点ごとの代数形）。
    強さ：σ、σ′ は数であり、関係式 σ² = Cb − 4c²(b² + ℓ²) と
    σσ′ = (C − 8c²b)/2 を仮定する。Ψ = e^{iaσ}/σ と置き、その偏微分の値は
    Ψ_a = iσΨ、Ψ_aa = −σ²Ψ、Ψ_b = (iaσ′ − σ′/σ)Ψ、Ψ_ab = iσ′Ψ + iσΨ_b
    という式で与える。σ を b の関数としたときの微分や、Ψ の偏微分が実際に
    これらの値であることは、この定理の主張には含めない。
    仮定：b ≠ 0、c ≠ 0、σ ≠ 0、上記の二つの関係式。
    結論：H(a, b, σ, aσ′) = 0 かつ Ψ に対する Wheeler–DeWitt 作用素の式が 0 -/
theorem hj_wkb_wdw_exact (a b c l C σ σ' : ℝ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hσ : σ ≠ 0)
    (hs2 : σ ^ 2 = C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2))
    (hss : σ * σ' = (C - 8 * c ^ 2 * b) / 2) :
    CFT.AlphaCompleteA.Hfun a b σ (a * σ') c l = 0 ∧
      let Ψ : ℂ := Complex.exp (Complex.I * (a : ℂ) * (σ : ℂ)) / (σ : ℂ);
      let Ψa := Complex.I * (σ : ℂ) * Ψ;
      let Ψaa := -((σ : ℂ) ^ 2) * Ψ;
      let Ψb := (Complex.I * a * (σ' : ℂ) - (σ' : ℂ) / (σ : ℂ)) * Ψ;
      let Ψab := Complex.I * (σ' : ℂ) * Ψ + Complex.I * (σ : ℂ) * Ψb;
      -(1 / (4 * (c : ℂ))) * ((a : ℂ) * Ψaa - 2 * (b : ℂ) * Ψab)
        - (c : ℂ) * (a : ℂ) * ((b : ℂ) ^ 2 - (l : ℂ) ^ 2) * Ψ = 0 := by
  refine ⟨CFT.AlphaCompleteA.hj_exact a b c l C σ σ' hb hc hs2 hss, ?_⟩
  have hs2c : (σ : ℂ) ^ 2 = (C : ℂ) * b - 4 * (c : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (l : ℂ) ^ 2) := by
    exact_mod_cast hs2
  have hssc : (σ : ℂ) * (σ' : ℂ) = ((C : ℂ) - 8 * (c : ℂ) ^ 2 * b) / 2 := by
    exact_mod_cast hss
  exact CFT.AlphaIV.wdw_exact a b c l C (σ : ℂ) (σ' : ℂ)
    (Complex.exp (Complex.I * (a : ℂ) * (σ : ℂ)) / (σ : ℂ)) hc
    (by exact_mod_cast hσ) hs2c hssc

end CFT.HjWkb
