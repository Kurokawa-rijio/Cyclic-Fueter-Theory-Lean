/-
  h_f = −ε²∂_f² + (1 − f²)² の固有関数の組（VI.8-B の道具）。

  正規直交で完全な実の固有関数の族があり、どれも微分も含めて Ce^{−|f|} 以下（`eig_exists`）。
  L² の関数 g の展開の部分和は、L² で g に収束する（`Eig.tail`）。
-/
import CFT.Quantum.FiniteWave
import CFT.Quantum.UniformModeStates
import CFT.Foundations.ConfiningDecay
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace CFT.ModEnergy

open MeasureTheory Set Filter Topology CFT.LinearOde

/-- 固有関数の組（定義）：実、正規直交、完全、指数の減衰 -/
structure Eig (ε : ℝ) (ι : Type) where
  E : ι → ℝ
  χ : ι → ℝ → ℝ
  χ1 : ι → ℝ → ℝ
  e : ι → L2R
  D : ι → ℝ
  d0 : ∀ i f, HasDerivAt (χ i) (χ1 i f) f
  d1 : ∀ i f, HasDerivAt (χ1 i) ((V f - E i) / ε ^ 2 * χ i f) f
  ae : ∀ i, (e i : ℝ → ℝ) =ᵐ[volume] χ i
  orth : Orthonormal ℝ e
  total : ∀ g : L2R, (∀ i, (inner (e i) g : ℝ) = 0) → g = 0
  D0 : ∀ i, 0 ≤ D i
  b0 : ∀ i f, |χ i f| ≤ D i * Real.exp (-|f|)
  b1 : ∀ i f, |χ1 i f| ≤ D i * Real.exp (-|f|)

/-- 定理（中）：固有関数の組がある -/
theorem eig_exists {ε : ℝ} (hε : 0 < ε) : ∃ ι : Type, Nonempty (Eig ε ι) := by
  obtain ⟨S, E, φ, φ', -, -, e, -, -, hφ, ho, tot, -, -, -, -⟩ := CFT.UniformStates.uniform_states hε
  have hV : Continuous fun f : ℝ => V f := by unfold V; fun_prop
  have dec : ∀ i : S, ∃ D : ℝ, 0 ≤ D ∧ ∀ f, |φ i f| ≤ D * Real.exp (-|f|) ∧ |φ' i f| ≤ D * Real.exp (-|f|) := fun i => by
    have hs : IsSol (fun f => (V f - E i) / ε ^ 2) (φ i) (φ' i) := (hφ i).1
    refine l2_decay ((hV.sub continuous_const).div_const _) (fun f => by simp only [V, neg_sq]) (a := 1 + √(|E i| + ε ^ 2)) (fun f hf => ?_) hs ?_
    · have h0 := Real.sqrt_nonneg (|E i| + ε ^ 2)
      have h1 : |E i| + ε ^ 2 ≤ (f - 1) ^ 2 := by
        rw [← Real.sq_sqrt (show 0 ≤ |E i| + ε ^ 2 by positivity)]
        exact pow_le_pow_left h0 (by linarith) 2
      have h2 : (f - 1) ^ 2 ≤ V f := by
        unfold V
        have : f - 1 ≤ f ^ 2 - 1 := by nlinarith
        calc (f - 1) ^ 2 ≤ (f ^ 2 - 1) ^ 2 := pow_le_pow_left (by linarith) this 2
          _ = _ := by ring
      rw [le_div_iff₀ (by positivity)]
      linarith [le_abs_self (E i)]
    · have h := ho i i
      rw [if_pos rfl] at h
      by_contra hn
      have : ∫ f, φ i f * φ i f = 0 := integral_undef (by simpa only [sq] using hn)
      rw [this] at h
      exact zero_ne_one h
  choose D D0 hD using dec
  have ip : ∀ i j, (inner (e i) (e j) : ℝ) = ∫ f, φ i f * φ j f := fun i j => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ i).2, (hφ j).2] with f h1 h2
    rw [rin, h1, h2]
  have orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ip, ho]
  exact ⟨S, ⟨{
    E := E
    χ := φ
    χ1 := φ'
    e := e
    D := D
    d0 := fun i f => ((hφ i).1 f).1
    d1 := fun i f => ((hφ i).1 f).2
    ae := fun i => (hφ i).2
    orth := orth
    total := tot
    D0 := D0
    b0 := fun i f => (hD i f).1
    b1 := fun i f => (hD i f).2 }⟩⟩

variable {ε : ℝ} {ι : Type}

theorem Eig.cont (B : Eig ε ι) (i : ι) : Continuous (B.χ i) := continuous_iff_continuousAt.2 fun f => (B.d0 i f).continuousAt

/-- 展開の係数 ∫χ_i g（定義） -/
noncomputable def Eig.co (B : Eig ε ι) (g : ℝ → ℝ) (i : ι) : ℝ := ∫ f, B.χ i f * g f

theorem Eig.co_eq (B : Eig ε ι) {g : ℝ → ℝ} (hg : Memℒp g 2 (volume : Measure ℝ)) (i : ι) : B.co g i = inner (B.e i) (hg.toLp g) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [B.ae i, hg.coeFn_toLp] with f h1 h2
  rw [rin, h1, h2]

/-- 補題（軽）：有限和の代表 -/
theorem Eig.sum_ae (B : Eig ε ι) (r : ι → ℝ) (s : Finset ι) :
    ((∑ i ∈ s, r i • B.e i : L2R) : ℝ → ℝ) =ᵐ[volume] fun f => ∑ i ∈ s, r i * B.χ i f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert hi ih =>
    rename_i i s
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (r i • B.e i) (∑ j ∈ s, r j • B.e j), Lp.coeFn_smul (r i) (B.e i), B.ae i, ih] with f h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

/-- 定理（中・主）：部分和は L² で収束する。∫(g − Σ_{i∈s}c_iχ_i)² → 0 -/
theorem Eig.tail (B : Eig ε ι) {g : ℝ → ℝ} (hg : Memℒp g 2 (volume : Measure ℝ)) :
    Tendsto (fun s : Finset ι => ∫ f, (g f - ∑ i ∈ s, B.co g i * B.χ i f) ^ 2) atTop (𝓝 0) := by
  have hb : (Submodule.span ℝ (Set.range B.e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact B.total v fun i => (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨i, rfl⟩)
  let H := HilbertBasis.mkOfOrthogonalEqBot B.orth hb
  have hH : ∀ i, H i = B.e i := fun i => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot B.orth hb) i
  have h1 := H.hasSum_repr (hg.toLp g)
  have h2 : Tendsto (fun s : Finset ι => ‖hg.toLp g - ∑ i ∈ s, H.repr (hg.toLp g) i • H i‖ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := hg.toLp g)).sub h1
    rw [sub_self] at this
    simpa using this.norm.pow 2
  refine h2.congr fun s => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  have hs : (fun f => (∑ i ∈ s, H.repr (hg.toLp g) i • H i : L2R) f) =ᵐ[volume] fun f => ∑ i ∈ s, B.co g i * B.χ i f := by
    have e : (∑ i ∈ s, H.repr (hg.toLp g) i • H i : L2R) = ∑ i ∈ s, B.co g i • B.e i :=
      Finset.sum_congr rfl fun i _ => by rw [hH, H.repr_apply_apply, hH, ← B.co_eq hg]
    rw [e]
    exact B.sum_ae _ s
  filter_upwards [Lp.coeFn_sub (hg.toLp g) (∑ i ∈ s, H.repr (hg.toLp g) i • H i), hg.coeFn_toLp, hs] with f h3 h4 h5
  rw [rin, h3, Pi.sub_apply, h4, h5, sq]

end CFT.ModEnergy
