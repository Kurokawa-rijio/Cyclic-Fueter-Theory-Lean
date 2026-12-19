/-
  II.3 の小命題 (d)（本人の決定 2026-12-19：C³ を仮定する）：極で平坦相と S³ 相は入れ替わらない。

  極 s₀（r(s₀) = 0、相の式から r′(s₀)² = 1 なので r′(s₀) ≠ 0）の左で S³ 相 r″ = −r/ℓ²、右で平坦相 r″ = 0
  とすると、左では r‴ = −r′/ℓ²、右では r‴ = 0。r‴ が s₀ で連続（C³）なら、左右の極限から
  r‴(s₀) = −r′(s₀)/ℓ² と r‴(s₀) = 0 が両方成り立ち、r′(s₀) = 0 となって矛盾する。
  （C² だけなら r = ℓ sin(s/ℓ)（s < 0）と r = s（s ≥ 0）のように貼り合わせられる。）
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

namespace CFT.PolePhase

open Set Filter Topology

/-- II.3 (d)（定理・中）：区間 (p, q) の中の極 s₀ の左で S³ 相（r″ = −r/ℓ²）、右で平坦相（r″ = 0）とすると、
    r‴ が s₀ で連続で r′ も s₀ で連続、r′(s₀) ≠ 0 なら矛盾。
    仮定：ℓ ≠ 0、p < s₀ < q、区間で r′ = r_d・(r_d)′ = r_dd・(r_dd)′ = r₃、r_d と r₃ の s₀ での連続性、極で r′ ≠ 0 -/
theorem no_phase_switch_at_pole (l p s0 q : ℝ) (hl : l ≠ 0) (hps : p < s0) (hsq : s0 < q)
    (r rd rdd r3 : ℝ → ℝ)
    (hr : ∀ s ∈ Ioo p q, HasDerivAt r (rd s) s)
    (hrdd : ∀ s ∈ Ioo p q, HasDerivAt rdd (r3 s) s)
    (hrd_cont : ContinuousAt rd s0) (hr3_cont : ContinuousAt r3 s0)
    (hS3 : ∀ s ∈ Ioo p s0, rdd s = -(r s / l ^ 2))
    (hflat : ∀ s ∈ Ioo s0 q, rdd s = 0)
    (hpole : rd s0 ≠ 0) : False := by
  -- 左：r₃ = −r′/ℓ²
  have hleft : ∀ s ∈ Ioo p s0, r3 s = -(rd s / l ^ 2) := by
    intro s hs
    have hsI : s ∈ Ioo p q := ⟨hs.1, lt_trans hs.2 hsq⟩
    have hg : HasDerivAt (fun x => -(r x / l ^ 2)) (-(rd s / l ^ 2)) s :=
      ((hr s hsI).div_const (l ^ 2)).neg
    have heq : rdd =ᶠ[𝓝 s] fun x => -(r x / l ^ 2) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) (fun x hx => hS3 x hx)
    exact (hrdd s hsI).unique (hg.congr_of_eventuallyEq heq)
  -- 右：r₃ = 0
  have hright : ∀ s ∈ Ioo s0 q, r3 s = 0 := by
    intro s hs
    have hsI : s ∈ Ioo p q := ⟨lt_trans hps hs.1, hs.2⟩
    have heq : rdd =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) (fun x hx => hflat x hx)
    exact (hrdd s hsI).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq)
  -- 左右の極限
  have hcont : Tendsto r3 (𝓝 s0) (𝓝 (r3 s0)) := hr3_cont.tendsto
  have hL : Tendsto r3 (𝓝[<] s0) (𝓝 (-(rd s0 / l ^ 2))) := by
    have h1 : Tendsto (fun s => -(rd s / l ^ 2)) (𝓝[<] s0) (𝓝 (-(rd s0 / l ^ 2))) :=
      ((hrd_cont.div_const (l ^ 2)).neg).tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsWithin_Iio' hps] with s hs
    exact (hleft s hs).symm
  have hR : Tendsto r3 (𝓝[>] s0) (𝓝 0) := by
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] s0) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsWithin_Ioi' hsq] with s hs
    exact (hright s hs).symm
  have e1 : -(rd s0 / l ^ 2) = r3 s0 := tendsto_nhds_unique hL (hcont.mono_left nhdsWithin_le_nhds)
  have e2 : (0 : ℝ) = r3 s0 := tendsto_nhds_unique hR (hcont.mono_left nhdsWithin_le_nhds)
  have h3 : rd s0 / l ^ 2 = 0 := by linarith
  rcases div_eq_zero_iff.mp h3 with h | h
  · exact hpole h
  · exact pow_ne_zero 2 hl h

end CFT.PolePhase
