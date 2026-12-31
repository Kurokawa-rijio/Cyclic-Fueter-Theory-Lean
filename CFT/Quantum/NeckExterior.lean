/-
  XV.13 の部品：首（r = ℓ、M = ℓ/2）から外側での、質量の式の解と、引き算の定数を決める条件。

  質量の式 M′ + (2A/r)M = A + V（実の W、r を座標にとる切り口）について
  1. `mass_identity`：δ′ = (2A/r)δ、δ(R) = 1 なら M(R) = R/2 − δ(r₀)(r₀/2 − M(r₀)) − ∫_{r₀}^R δ(½ − V)dr
  2. `neck_identity`：首 r₀ = ℓ、M(ℓ) = ℓ/2 では境界の項が消え、M(R) = R/2 − ∫_ℓ^R δ(½ − V)dr
  3. `neck_double_zero`：W(ℓ) = 0（V(ℓ) = ½）なら F = 1 − 2M/r は r = ℓ で値も微分も 0（極限的な首）。A(ℓ) の値によらない
  4. `wick_quartic`・`neck_condition`：平均 0、分散 σ の Gauss 型の Wick の規則で ⟨(1 − W²)²⟩ = 1 − 2σ + 3σ²。首で ½ − ⟨V⟩ = 0 を保つのは σ = 0 か 2/3
  5. `pole_diverges`：c > 0 なら ∫_ε^1 c/r² dr = c(1/ε − 1) は ε → 0 で発散する（極 r = 0 で先端のゆらぎが 0 に近づかない場合の発散の形）

  断り：1〜3 は古典の式。先端のゆらぎが極で 0 にならないこと、くりこんだ演算子の存在は、ここでは証明していない。
  首で σ = 0 を選ぶのは、引き算の定数を決める条件（仮定）で、導いたのではない。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field

namespace CFT.NeckExterior

open Set Filter Topology intervalIntegral

/-- 質量の式の解（積分因子 δ） -/
theorem mass_identity {M A V δ : ℝ → ℝ} {r₀ R : ℝ} (h0 : 0 < r₀) (h01 : r₀ ≤ R)
    (hM : ∀ r ∈ Icc r₀ R, HasDerivAt M (A r + V r - 2 * A r / r * M r) r)
    (hδ : ∀ r ∈ Icc r₀ R, HasDerivAt δ (2 * A r / r * δ r) r) (hR : δ R = 1)
    (hV : ContinuousOn V (Icc r₀ R)) :
    M R = R / 2 - δ r₀ * (r₀ / 2 - M r₀) - ∫ r in r₀..R, δ r * (1 / 2 - V r) := by
  have hu : uIcc r₀ R = Icc r₀ R := uIcc_of_le h01
  have hd : ∀ r ∈ uIcc r₀ R, HasDerivAt (fun r => δ r * (r / 2 - M r)) (δ r * (1 / 2 - V r)) r := fun r hr => by
    rw [hu] at hr
    have hr0 : r ≠ 0 := (h0.trans_le hr.1).ne'
    have := (hδ r hr).mul (((hasDerivAt_id r).div_const 2).sub (hM r hr))
    convert this using 1
    simp only [id]
    field_simp
    ring
  have hc : ContinuousOn (fun r => δ r * (1 / 2 - V r)) (uIcc r₀ R) := by
    rw [hu]
    have hcδ : ContinuousOn δ (Icc r₀ R) := fun r hr => (hδ r hr).continuousAt.continuousWithinAt
    exact hcδ.mul (continuousOn_const.sub hV)
  have h := integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [h, hR]
  ring

/-- 首から外側では境界の項が消える -/
theorem neck_identity {M A V δ : ℝ → ℝ} {l R : ℝ} (h0 : 0 < l) (h01 : l ≤ R)
    (hM : ∀ r ∈ Icc l R, HasDerivAt M (A r + V r - 2 * A r / r * M r) r)
    (hδ : ∀ r ∈ Icc l R, HasDerivAt δ (2 * A r / r * δ r) r) (hR : δ R = 1)
    (hV : ContinuousOn V (Icc l R)) (hl : M l = l / 2) :
    M R = R / 2 - ∫ r in l..R, δ r * (1 / 2 - V r) := by
  rw [mass_identity h0 h01 hM hδ hR hV, hl]
  ring

/-- W(ℓ) = 0 なら、F は首で二重の零点をもつ -/
theorem neck_double_zero {M : ℝ → ℝ} {l a W : ℝ} (hl : 0 < l) (hW : W = 0) (h : M l = l / 2)
    (hM : HasDerivAt M (a + l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * l ^ 2) - 2 * a / l * M l) l) :
    1 - 2 * M l / l = 0 ∧ HasDerivAt (fun r => 1 - 2 * M r / r) 0 l := by
  have h0 : l ≠ 0 := hl.ne'
  subst hW
  refine ⟨by rw [h]; field_simp, ?_⟩
  have := ((hM.const_mul 2).div (hasDerivAt_id l) h0).const_sub 1
  convert this using 1
  simp only [id, h]
  field_simp
  ring

/-- Wick の規則 ⟨1⟩ = 1、⟨W²⟩ = σ、⟨W⁴⟩ = 3σ² をみたす線形な平均での値 -/
theorem wick_quartic {X : Type*} (E : (X → ℝ) →ₗ[ℝ] ℝ) (W : X → ℝ) {σ : ℝ} (h0 : E (fun _ => 1) = 1)
    (h2 : E (fun x => W x ^ 2) = σ) (h4 : E (fun x => W x ^ 4) = 3 * σ ^ 2) :
    E (fun x => (1 - W x ^ 2) ^ 2) = 1 - 2 * σ + 3 * σ ^ 2 := by
  have e : (fun x => (1 - W x ^ 2) ^ 2) = (fun _ => (1 : ℝ)) + ((-2 : ℝ) • (fun x => W x ^ 2)) + fun x => W x ^ 4 := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_add, map_add, map_smul, h0, h2, h4, smul_eq_mul]
  ring

/-- 首で ½ − ⟨V⟩ = 0 を保つ条件 -/
theorem neck_condition {l σ : ℝ} (hl : 0 < l) :
    1 / 2 - l ^ 2 * (1 - 2 * σ + 3 * σ ^ 2) / (2 * l ^ 2) = 0 ↔ σ = 0 ∨ σ = 2 / 3 := by
  have h0 : l ≠ 0 := hl.ne'
  have e : 1 / 2 - l ^ 2 * (1 - 2 * σ + 3 * σ ^ 2) / (2 * l ^ 2) = σ * (2 - 3 * σ) / 2 := by
    field_simp
    ring
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.mp (show σ * (2 - 3 * σ) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- 極での発散の形 -/
theorem pole_diverges {c : ℝ} (hc : 0 < c) :
    (∀ ε, 0 < ε → ∫ r in ε..1, c / r ^ 2 = c * (1 / ε - 1)) ∧
      Tendsto (fun ε : ℝ => c * (1 / ε - 1)) (𝓝[>] 0) atTop := by
  constructor
  · intro ε he
    have hd : ∀ r ∈ uIcc ε 1, HasDerivAt (fun r : ℝ => -(c * r⁻¹)) (c / r ^ 2) r := fun r hr => by
      have hr0 : r ≠ 0 := by
        have h1 : min ε 1 ≤ r := (Set.mem_Icc.mp hr).1
        have h2 : 0 < min ε 1 := lt_min he one_pos
        exact (h2.trans_le h1).ne'
      have := ((hasDerivAt_inv hr0).const_mul c).neg
      convert this using 1
      field_simp
    have hc' : ContinuousOn (fun r : ℝ => c / r ^ 2) (uIcc ε 1) := fun r hr => by
      have hr0 : r ≠ 0 := by
        have h1 : min ε 1 ≤ r := (Set.mem_Icc.mp hr).1
        have h2 : 0 < min ε 1 := lt_min he one_pos
        exact (h2.trans_le h1).ne'
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr0)).continuousWithinAt
    rw [integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable]
    simp only [inv_one, one_div]
    ring
  · have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    refine (h.const_mul_atTop hc).congr fun ε => ?_
    rw [one_div]
    ring

end CFT.NeckExterior
