/-
  鍵 K1（XI.4）：首を Higgs 場で支える。首が厳密な解のままであること、W と Higgs の揺らぎの方程式、
  m_W²ℓ² ≥ 3/4 ならどの長さの首でも揺らぎが全時刻で抑えられること。

  考え方（一般の min–max の定理を使わない）：
  1. 首 Ω = ℓ/sin χ、W = 0、H = v のまわりで W = εw、H = v + εh、Ω = ℓ/sin χ + εω とおき、縮約した方程式
     （`HiggsReduction` で 31 成分から導いたもの）を ε で微分すると
       w_ηη = w_χχ − (−1 + m_W²ℓ²)/sin²χ · w、  h_ηη = h_χχ − 2λv²ℓ²/sin²χ · h（m_W = gv）
     になる。ω は入らない。Einstein 方程式に w, h は ε の一次では入らない。
  2. ψ_ηη = ψ_χχ − μψ/sin²χ、ψ(η, a) = ψ(η, b) = 0 の解では
       E = ∫_a^b (ψ_η² + ψ_χ² + μψ²/sin²χ) dχ が一定（∂_η の密度 = ∂_χ(2ψ_ηψ_χ)）。
  3. Hardy の恒等式：ψ′² + μψ²/s² − ¼ψ² = (ψ′ − ½(c/s)ψ)² + (μ + ¼)ψ²/s² + (½(c/s)ψ²)′（s = sin χ、c = cos χ）。
     μ ≥ −1/4 なら積分して ∫(ψ_χ² + μψ²/s²) ≥ ¼∫ψ²。
  4. したがって ∫ψ(η, ·)² ≤ 4E（すべての η、すべての 0 < a ≤ b < π）。指数で成長する解はない。
  文献：Breitenlohner–Freedman 1982 の限界 m²ℓ² ≥ −1/4（AdS₂）。ここでは使わず、上の計算で直接示す。
-/
import CFT.Quantum.HiggsCapNeck
import CFT.Quantum.HiggsLinearized
import CFT.Quantum.NeckModeEnergy

namespace CFT.HiggsConf -- Higgs 場で支えた首の安定性

open Real Set Filter Topology MeasureTheory CFT.DAlembert CFT.ReducedAction CFT.NeckIsometry CFT.TraceKey
  CFT.ConformalEinstein CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.CapLinear

/-- XI.4 の見出し（組立て・重）。Einstein–Yang–Mills–Higgs（31 成分）で、ℓ² = 4πG/g²、m_W = gv とする。
    (1) 首 Ω = ℓ/sin χ、W = 0、H = v は 31 成分の厳密な解。
    (2) 首のまわりの一次の揺らぎ：E_W の微分は w_ηη − w_χχ + (−1 + m_W²ℓ²)w/sin²χ（W の質量 m²ℓ² = −1 + m_W²ℓ²）、
        E_H の微分は ℓ²(h_χχ − h_ηη − 2λv²ℓ² h/sin²χ)。計量の揺らぎ ω は入らず、w と h は Einstein 方程式に
        一次では入らない。
    (3) m_W²ℓ² ≥ 3/4 なら、どの長さの首 [a, b]（0 < a ≤ b < π）でも、端で 0 の W の揺らぎは
        ∫w² ≤ 4E、∫w_η² ≤ E をすべての時刻でみたし、指数で成長するモードはない。λ ≥ 0 なら Higgs の揺らぎも同じ。
    (4) G = 1/M_Pl² なら m_W²ℓ² ≥ 3/4 ⇔ |v| ≥ √(3/(16π)) M_Pl で、0.244 < √(3/(16π)) < 0.245。
    仮定：g, ℓ ≠ 0、ℓ² = 4πG/g² -/
theorem xi4_headline (G g lam v l : ℝ) (hg : g ≠ 0) (hl0 : l ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    (∀ η χ : ℝ, 0 < χ → χ < π → FullEYMH G g lam v (neckO l) (fun _ => 0) (fun _ => v) η χ) ∧
    (∀ o w h : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 o strip → ContDiffOn ℝ 2 w strip → ContDiffOn ℝ 2 h strip →
      ∀ η χ : ℝ, 0 < χ → χ < π →
        HasDerivAt (fun ε => eqW g (flO l o ε) (flW w ε) (flH v h ε) (η, χ))
          (pE (pE w) (η, χ) - pC (pC w) (η, χ) + (-1 + (g * v) ^ 2 * l ^ 2) * (sin χ)⁻¹ ^ 2 * w (η, χ)) 0 ∧
        HasDerivAt (fun ε => eqH lam v (flO l o ε) (flW w ε) (flH v h ε) (η, χ))
          (l ^ 2 * (pC (pC h) (η, χ) - pE (pE h) (η, χ) - 2 * lam * v ^ 2 * l ^ 2 * (sin χ)⁻¹ ^ 2 * h (η, χ))) 0 ∧
        ∀ k, HasDerivAt (fun ε => einRes G l lam v (neckO l) (flW w ε) (flH v h ε) η χ k) 0 0) ∧
    (∀ μ : ℝ, (μ = -1 + (g * v) ^ 2 * l ^ 2 ∧ 3 / 4 ≤ (g * v) ^ 2 * l ^ 2 ∨ μ = 2 * lam * v ^ 2 * l ^ 2 ∧ 0 ≤ lam) →
      ∀ a b : ℝ, a < b → 0 < a → b < π →
        (∀ w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 w strip →
          (∀ η : ℝ, ∀ χ ∈ Icc a b, pE (pE w) (η, χ) = pC (pC w) (η, χ) - μ * (sin χ)⁻¹ ^ 2 * w (η, χ)) →
          (∀ η : ℝ, w (η, a) = 0) → (∀ η : ℝ, w (η, b) = 0) → ∀ η : ℝ,
            ∫ χ in a..b, w (η, χ) * w (η, χ) ≤ 4 * ∫ χ in a..b, eDen μ w (0, χ) ∧
            ∫ χ in a..b, pE w (η, χ) * pE w (η, χ) ≤ ∫ χ in a..b, eDen μ w (0, χ)) ∧
        ∀ (σ : ℝ) (u u1 : ℝ → ℝ), (∀ χ ∈ Icc a b, HasDerivAt u (u1 χ) χ) →
          (∀ χ ∈ Icc a b, HasDerivAt u1 ((σ ^ 2 + μ * ((sin χ)⁻¹ * (sin χ)⁻¹)) * u χ) χ) → u a = 0 → u b = 0 →
          ∀ χ ∈ Icc a b, u χ = 0) ∧
    (∀ M : ℝ, 0 < M → G = 1 / M ^ 2 → (3 / 4 ≤ (g * v) ^ 2 * l ^ 2 ↔ √(3 / (16 * π)) * M ≤ |v|) ∧
      0.244 < √(3 / (16 * π)) ∧ √(3 / (16 * π)) < 0.245) := by
  refine ⟨fun η χ x0 x1 => neck_higgs_exact G g lam v l hg hl0 hl η χ x0 x1,
    fun o w h ho hw hh η χ x0 x1 => ⟨eqW_linearized g v l o h hw x0 x1, eqH_linearized lam v l w ho hh x0 x1,
      einRes_flat G l lam v hw hh x0 x1⟩, fun μ hm a b hab ha hb => ?_, fun M hM hG => planck_threshold hg hM hG hl⟩
  have hμ : -1 / 4 ≤ μ := by
    rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · linarith
    · have k : 0 ≤ 2 * lam * v ^ 2 * l ^ 2 := by positivity
      linarith
  exact ⟨fun w hw heq hwa hwb η => neck_mode_bounded hμ hw hab.le ha hb heq hwa hwb η,
    fun σ u u1 h1 h2 ua ub => no_exponential_mode hμ hab ha hb h1 h2 ua ub⟩

end CFT.HiggsConf
