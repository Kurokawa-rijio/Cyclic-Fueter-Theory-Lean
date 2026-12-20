/-
  Maxwell 応力テンソルの発散の恒等式と保存則を、可換環の上と
  ℝ⁴ 上の C^∞ 関数の上で述べる。

  体の上の抽象版（`CFT.Classical.stress_divergence`、
  `CFT.Reinforce.stress_conserved`）で体が要るのは係数 1/4 だけである。
  ここでは係数を可換環の元 k（4k = 1、∂_μk = 0）として置く。
  発散の恒等式は、まず 4 倍した形
  4∂^μT_{μν} = 4F_ν^α∂^μF_{μα} + (1 − 4k)∂_ν(F_{ρσ}F^{ρσ})
  が k についての多項式の恒等式として成り立ち、4k = 1 を入れて
  k 倍することで通常の形に戻る。
-/
import CFT.Unification.MaxwellFirstVariationSmooth

namespace CFT.MaxwellCommRing

variable {S : Type*} [CommRing S] (D : Fin 4 → Derivation ℤ S S) (A : Fin 4 → S)

/-- 応力テンソル T_{μν} = Σ_α η^αF_{μα}F_{να} − kη_{μν}F_{ρσ}F^{ρσ}
    （k = 1/4 で通常の形） -/
def TC (k : S) (μ ν : Fin 4) : S :=
  ∑ α, etaC α * FC D A μ α * FC D A ν α
    - k * (if μ = ν then etaC μ else 0)
      * ∑ ρ, ∑ σ, etaC ρ * etaC σ * FC D A ρ σ ^ 2

/-- 応力テンソルの発散（可換環版）：
    Σ_μ η^μ∂_μT_{μν} = Σ_α η^αF_{να}(Σ_μ η^μ∂_μF_{μα})。
    種類: 定理（恒等式）／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 偏微分の可換性、∂_μk = 0、4k = 1 -/
theorem stress_divergence_comm
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) (k : S)
    (hkD : ∀ μ, D μ k = 0) (hk4 : 4 * k = 1) (ν : Fin 4) :
    ∑ μ, etaC μ * D μ (TC D A k μ ν)
      = ∑ α, etaC α * FC D A ν α * ∑ μ, etaC μ * D μ (FC D A μ α) := by
  have hscaled :
      4 * ∑ μ, etaC μ * D μ (TC D A k μ ν)
        = 4 * ∑ α, etaC α * FC D A ν α * ∑ μ, etaC μ * D μ (FC D A μ α)
          + (1 - 4 * k)
            * D ν (∑ ρ, ∑ σ, etaC ρ * etaC σ * FC D A ρ σ ^ 2) := by
    rcases (show ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 by fin_cases ν <;> simp)
      with h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [TC, FC, etaC, Fin.sum_univ_four,
      map_add, map_sub, map_neg, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, Fin.isValue, if_true, if_false, Fin.zero_eta, Fin.mk_one,
      Derivation.map_one_eq_zero, etaC_const, hkD, map_zero, nsmul_eq_mul,
      Nat.cast_ofNat, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
    simp only [hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 1, hc 3 2] <;>
    ring
  rw [hk4] at hscaled
  simp only [sub_self, zero_mul, add_zero] at hscaled
  have hk4' : k * 4 = 1 := by rw [mul_comm]; exact hk4
  calc ∑ μ, etaC μ * D μ (TC D A k μ ν)
      = k * (4 * ∑ μ, etaC μ * D μ (TC D A k μ ν)) := by
        rw [← mul_assoc, hk4', one_mul]
    _ = k * (4 * ∑ α, etaC α * FC D A ν α * ∑ μ, etaC μ * D μ (FC D A μ α)) := by
        rw [hscaled]
    _ = ∑ α, etaC α * FC D A ν α * ∑ μ, etaC μ * D μ (FC D A μ α) := by
        rw [← mul_assoc, hk4', one_mul]

end CFT.MaxwellCommRing

namespace CFT.SmoothBridge

open CFT.MaxwellCommRing

/-- Maxwell 応力テンソルの発散の恒等式を ℝ⁴ 上の C^∞ 関数で：
    T_{μν} = Σ_α η^αF_{μα}F_{να} − ¼η_{μν}F_{ρσ}F^{ρσ} について
    Σ_μ η^μ∂_μT_{μν} = Σ_α η^αF_{να}(Σ_μ η^μ∂_μF_{μα})。
    種類: 定理（恒等式）／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: なし。A は C^∞ 関数 -/
theorem stress_divergence_smooth (A : Fin 4 → Sm 4) (ν : Fin 4) :
    ∑ μ, etaC μ * pd 4 μ (TC (pd 4) A (constSm 4 (1 / 4)) μ ν)
      = ∑ α, etaC α * FC (pd 4) A ν α
          * ∑ μ, etaC μ * pd 4 μ (FC (pd 4) A μ α) :=
  stress_divergence_comm (pd 4) A (fun μ ν x => pd_comm 4 μ ν x)
    (constSm 4 (1 / 4)) (fun μ => pd_constSm 4 μ (1 / 4))
    (four_mul_constSm_quarter 4) ν

/-- Maxwell 応力テンソルの保存則を ℝ⁴ 上の C^∞ 関数で：
    源のない Maxwell 方程式 Σ_μ η^μ∂_μF_{μα} = 0（すべての α）のもとで
    Σ_μ η^μ∂_μT_{μν} = 0。
    種類: 系（発散の恒等式から）／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: 源のない Maxwell 方程式。A は C^∞ 関数 -/
theorem stress_conserved_smooth (A : Fin 4 → Sm 4)
    (hM : ∀ α, ∑ μ, etaC μ * pd 4 μ (FC (pd 4) A μ α) = 0) (ν : Fin 4) :
    ∑ μ, etaC μ * pd 4 μ (TC (pd 4) A (constSm 4 (1 / 4)) μ ν) = 0 := by
  rw [stress_divergence_smooth A ν]
  simp [hM]

end CFT.SmoothBridge
