/-
  VI.8-A（時間の出現）の前半：半古典極限の方程式。

  ε²G^{AB}∂_A∂_BΨ = UΨ（U は実数値）の解の族について、
    W_ε(b) = ∬ b(q, y) Ψ(q + εy/2) conj Ψ(q − εy/2) dq dy
  の、どの極限 m も、すべての試験関数 b について
    (i)  m(G^{AB}∂_{y_A}∂_{y_B}b − U b) = 0      （記号は −h b̂、h = G^{AB}P_AP_B + U）
    (ii) m(G^{AB}∂_{q_A}∂_{y_B}b − ½(y·∇U)b) = 0  （記号は −h/2 の Hamilton の流れに沿う b̂ の微分の i 倍）
  をみたす。時計の変数は選ばない。

  証明：ρ = Ψ(q + εy/2)conj Ψ(q − εy/2) は
    G∂_q∂_yρ = (1/2ε)(U₊ − U₋)ρ、 (ε²/2)G∂_q∂_qρ + 2G∂_y∂_yρ = (U₊ + U₋)ρ
  をみたす。b を掛けて部分積分し、U の Taylor の評価と、局所的な L² の有界性を使う。
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MeasureTheory Set Filter Topology Metric

namespace CFT.Semiclassical -- 再

/-! ### 1. 部分積分 -/

section Ibp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 補題（軽）：方向微分の台は、もとの関数の台に入る -/
theorem tsupport_dir (b : V → ℂ) (w : V) : tsupport (fun p => fderiv ℝ b p w) ⊆ tsupport b := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport b)
  by_contra hn
  refine hx ?_
  show fderiv ℝ b x w = 0
  rw [(not_mem_tsupport_iff_eventuallyEq.1 hn).fderiv_eq]
  have h : fderiv ℝ (0 : V → ℂ) x = 0 := fderiv_const_apply (0 : ℂ)
  rw [h, ContinuousLinearMap.zero_apply]

/-- 補題（中）：台が Ω の中にある関数 c と、Ω で連続な R の積は連続 -/
theorem mul_cont {Ω : Set V} (hΩ : IsOpen Ω) {c R : V → ℂ} (hc : Continuous c) (hs : tsupport c ⊆ Ω)
    (hR : ContinuousOn R Ω) : Continuous fun p => c p * R p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport c
  · exact hc.continuousAt.mul (hR.continuousAt (hΩ.mem_nhds (hs hp)))
  · have h0 : (fun p => c p * R p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.1 hp] with x hx
      rw [hx]
      exact zero_mul _
    exact (continuousAt_const).congr h0.symm

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ν : Measure V} [ν.IsAddHaarMeasure]

theorem mul_int {Ω : Set V} (hΩ : IsOpen Ω) {c R : V → ℂ} (hc : Continuous c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ Ω) (hR : ContinuousOn R Ω) : Integrable (fun p => c p * R p) ν :=
  (mul_cont hΩ hc hs hR).integrable_of_hasCompactSupport hk.mul_right

/-- 部分積分（定理・重）：∫ c ∂_wR = −∫ (∂_wc) R。c は C¹ 級で台がコンパクトで Ω に入り、R は Ω で C¹ 級 -/
theorem ibp {Ω : Set V} (hΩ : IsOpen Ω) {c R : V → ℂ} {R' : V → V →L[ℝ] ℂ} (hc : ContDiff ℝ 1 c)
    (hk : HasCompactSupport c) (hs : tsupport c ⊆ Ω) (hR : ∀ p ∈ Ω, HasFDerivAt R (R' p) p) (hR' : ContinuousOn R' Ω) (w : V) :
    ∫ p, c p * R' p w ∂ν = -∫ p, fderiv ℝ c p w * R p ∂ν := by
  have cR : ContinuousOn R Ω := fun p hp => (hR p hp).continuousAt.continuousWithinAt
  have cR' : ContinuousOn (fun p => R' p w) Ω := hR'.clm_apply continuousOn_const
  have c1 : Continuous fun p => fderiv ℝ c p w := (hc.continuous_fderiv le_rfl).clm_apply continuous_const
  have k1 : HasCompactSupport fun p => fderiv ℝ c p w := hk.fderiv_apply (𝕜 := ℝ) w
  have s1 : tsupport (fun p => fderiv ℝ c p w) ⊆ Ω := (tsupport_dir _ w).trans hs
  have i1 : Integrable (fun p => fderiv ℝ c p w * R p) ν := mul_int hΩ c1 k1 s1 cR
  have i2 : Integrable (fun p => c p * R' p w) ν := mul_int hΩ hc.continuous hk hs cR'
  have i3 : Integrable (fun p => c p * R p) ν := mul_int hΩ hc.continuous hk hs cR
  have hd : ∀ p, HasLineDerivAt ℝ (fun p => c p * R p) (fderiv ℝ c p w * R p + c p * R' p w) p w := by
    intro p
    by_cases hp : p ∈ tsupport c
    · have h1 := ((hc.differentiable le_rfl p).hasFDerivAt.mul (hR p (hs hp))).hasLineDerivAt w
      convert h1 using 1
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · have e0 := not_mem_tsupport_iff_eventuallyEq.1 hp
      have h0 : (fun p => c p * R p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [e0] with x hx
        rw [hx]
        exact zero_mul _
      have h2 : fderiv ℝ c p = 0 := by
        rw [e0.fderiv_eq]
        exact fderiv_const_apply _
      have h3 : c p = 0 := e0.self_of_nhds
      rw [h2, h3, ContinuousLinearMap.zero_apply, zero_mul, zero_mul, add_zero]
      have h4 : HasFDerivAt (fun p => c p * R p) (0 : V →L[ℝ] ℂ) p := (hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq h0
      exact h4.hasLineDerivAt w
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := ν) (f := fun _ : V => (1 : ℂ))
    (f' := fun _ => 0) (g := fun p => c p * R p) (g' := fun p => fderiv ℝ c p w * R p + c p * R' p w) (v := w)
    (B := ContinuousLinearMap.mul ℝ ℂ) (by simp) (by simpa using i1.add i2) (by simpa using i3)
    (fun p => (hasFDerivAt_const (1 : ℂ) p).hasLineDerivAt w) hd
  simp only [ContinuousLinearMap.mul_apply', one_mul, zero_mul, integral_zero, neg_zero] at key
  rw [integral_add i1 i2] at key
  exact eq_neg_of_add_eq_zero_right key

end Ibp

/-! ### 2. 試験関数 -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 試験関数（定義）：O × E の上の C_c^∞ 級関数 b(q, y) -/
structure Test (O : Set E) (b : E × E → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n b
  cpt : HasCompactSupport b
  sub : tsupport b ⊆ O ×ˢ univ

/-- 方向微分 ∂_wb（定義） -/
noncomputable def dd (w : E × E) (b : E × E → ℂ) : E × E → ℂ := fun p => fderiv ℝ b p w

theorem Test.dd {O : Set E} {b : E × E → ℂ} (h : Test O b) (w : E × E) : Test O (dd w b) where
  smooth n := by
    have h1 := h.smooth (n + 1)
    push_cast at h1
    exact ((contDiff_succ_iff_fderiv.1 h1).2.2).clm_apply contDiff_const
  cpt := h.cpt.fderiv_apply (𝕜 := ℝ) w
  sub := (tsupport_dir _ w).trans h.sub

theorem Test.add {O : Set E} {a b : E × E → ℂ} (ha : Test O a) (hb : Test O b) : Test O fun p => a p + b p where
  smooth n := (ha.smooth n).add (hb.smooth n)
  cpt := ha.cpt.add hb.cpt
  sub := (closure_mono (Function.support_add a b)).trans
    (by rw [closure_union]; exact union_subset ha.sub hb.sub)

theorem Test.smul {O : Set E} {b : E × E → ℂ} (h : Test O b) (c : ℂ) : Test O fun p => c * b p where
  smooth n := contDiff_const.mul (h.smooth n)
  cpt := h.cpt.mul_left
  sub := (closure_mono (Function.support_mul_subset_right (fun _ => c) b)).trans h.sub

theorem Test.zero (O : Set E) : Test O fun _ => 0 where
  smooth _ := contDiff_const
  cpt := HasCompactSupport.zero
  sub := by
    rw [show tsupport (fun _ : E × E => (0 : ℂ)) = ∅ from tsupport_eq_empty_iff.2 rfl]
    exact empty_subset _

theorem Test.sum {O : Set E} {ι : Type} (s : Finset ι) {b : ι → E × E → ℂ} (h : ∀ i, Test O (b i)) :
    Test O fun p => ∑ i ∈ s, b i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Test.zero O
  | insert hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

/-- O × E の上で滑らかな関数を掛けても試験関数 -/
theorem Test.mul {O : Set E} (hO : IsOpen O) {b V : E × E → ℂ} (h : Test O b) (hV : ∀ n : ℕ, ContDiffOn ℝ n V (O ×ˢ univ)) :
    Test O fun p => b p * V p where
  smooth n := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ tsupport b
    · exact (h.smooth n).contDiffAt.mul ((hV n).contDiffAt ((hO.prod isOpen_univ).mem_nhds (h.sub hp)))
    · have h0 : (fun p => b p * V p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.1 hp] with x hx
        rw [hx]
        exact zero_mul _
      exact contDiffAt_const.congr_of_eventuallyEq h0
  cpt := h.cpt.mul_right
  sub := (closure_mono (Function.support_mul_subset_left b V)).trans h.sub

/-! ### 3. 二点関数の恒等式 -/

/-- q + sy（定義） -/
def pt (s : ℝ) (p : E × E) : E := p.1 + s • p.2

/-- pt s の線形写像としての形（定義） -/
noncomputable def ptL (s : ℝ) : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + s • ContinuousLinearMap.snd ℝ E E

theorem ptL_apply (s : ℝ) (p : E × E) : ptL s p = pt s p := rfl

theorem pt_deriv (s : ℝ) (p : E × E) : HasFDerivAt (pt s) (ptL s : E × E →L[ℝ] E) p := (ptL s : E × E →L[ℝ] E).hasFDerivAt

theorem pt_cont (s : ℝ) : Continuous (pt s : E × E → E) := (ptL s : E × E →L[ℝ] E).continuous

/-- 二階の微分方程式の解（定義）：O で C² 級、ε²Σ G_AB ∂_A∂_BF = UF -/
structure Sol {ι : Type} [Fintype ι] (O : Set E) (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (ε : ℝ) (F : E → ℂ) : Prop where
  c2 : ContDiffOn ℝ 2 F O
  eq : ∀ q ∈ O, (ε : ℂ) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ F) q (e A) (e B) = U q * F q

/-- 複素共役も解（補題・中）：U と G が実数だから -/
theorem Sol.conj {ι : Type} [Fintype ι] {O : Set E} (hO : IsOpen O) {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ε : ℝ} {F : E → ℂ}
    (h : Sol O e G U ε F) : Sol O e G U ε fun q => (starRingEnd ℂ) (F q) := by
  let J : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hJ : ∀ z, J z = (starRingEnd ℂ) z := fun z => rfl
  have d1 : ∀ q ∈ O, fderiv ℝ (fun q => (starRingEnd ℂ) (F q)) q = J.comp (fderiv ℝ F q) := fun q hq =>
    (J.hasFDerivAt.comp q ((h.c2.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hq)).hasFDerivAt).fderiv
  have c1 : ContDiffOn ℝ 1 (fderiv ℝ F) O := h.c2.fderiv_of_isOpen hO (by norm_num)
  refine ⟨J.contDiff.comp_contDiffOn h.c2, fun q hq => ?_⟩
  have d2 : fderiv ℝ (fderiv ℝ fun q => (starRingEnd ℂ) (F q)) q
      = (ContinuousLinearMap.compL ℝ E ℂ ℂ J).comp (fderiv ℝ (fderiv ℝ F) q) := by
    have ev : (fderiv ℝ fun q => (starRingEnd ℂ) (F q)) =ᶠ[𝓝 q] fun q => ContinuousLinearMap.compL ℝ E ℂ ℂ J (fderiv ℝ F q) := by
      filter_upwards [hO.mem_nhds hq] with x hx
      exact d1 x hx
    rw [ev.fderiv_eq]
    exact ((ContinuousLinearMap.compL ℝ E ℂ ℂ J).hasFDerivAt.comp q
      ((c1.differentiableOn le_rfl).differentiableAt (hO.mem_nhds hq)).hasFDerivAt).fderiv
  have k := congrArg (starRingEnd ℂ) (h.eq q hq)
  rw [d2]
  simp only [_root_.map_mul, _root_.map_sum, _root_.map_pow, Complex.conj_ofReal] at k
  exact k

/-- 二点関数 F(q + sy)g(q − sy)（定義） -/
noncomputable def two (s : ℝ) (F g : E → ℂ) (p : E × E) : ℂ := F (pt s p) * g (pt (-s) p)

/-- 二点関数の微分（定義） -/
noncomputable def two1 (s : ℝ) (F g : E → ℂ) (z p : E × E) : ℂ :=
  fderiv ℝ F (pt s p) (pt s z) * g (pt (-s) p) + F (pt s p) * fderiv ℝ g (pt (-s) p) (pt (-s) z)

/-- 二点関数の 2 階の微分（定義） -/
noncomputable def two2 (s : ℝ) (F g : E → ℂ) (z w p : E × E) : ℂ :=
  fderiv ℝ (fderiv ℝ F) (pt s p) (pt s w) (pt s z) * g (pt (-s) p)
    + fderiv ℝ F (pt s p) (pt s z) * fderiv ℝ g (pt (-s) p) (pt (-s) w)
    + (fderiv ℝ F (pt s p) (pt s w) * fderiv ℝ g (pt (-s) p) (pt (-s) z)
    + F (pt s p) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (pt (-s) w) (pt (-s) z))

/-- 二点関数が定義される範囲（定義） -/
def dom (O : Set E) (s : ℝ) : Set (E × E) := {p | pt s p ∈ O ∧ pt (-s) p ∈ O}

theorem dom_open {O : Set E} (hO : IsOpen O) (s : ℝ) : IsOpen (dom O s) :=
  (hO.preimage (pt_cont s)).inter (hO.preimage (pt_cont (-s)))

/-- 2 回の部分積分（定理・重）：∫ b ∂_w∂_zρ = ∫ (∂_z∂_wb) ρ -/
theorem ibp2 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {O : Set E} (hO : IsOpen O) {s : ℝ} {F g : E → ℂ} (hF : ContDiffOn ℝ 2 F O) (hg : ContDiffOn ℝ 2 g O)
    {b : E × E → ℂ} (hb : Test O b) (hs : tsupport b ⊆ dom O s) (z w : E × E) :
    ∫ p, b p * two2 s F g z w p ∂(μ.prod μ) = ∫ p, dd z (dd w b) p * two s F g p ∂(μ.prod μ) := by
  have hΩ := dom_open hO s
  have cF : ContDiffOn ℝ 1 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
  have cg : ContDiffOn ℝ 1 (fderiv ℝ g) O := hg.fderiv_of_isOpen hO (by norm_num)
  have cF2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) O := cF.continuousOn_fderiv_of_isOpen hO le_rfl
  have cg2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) O := cg.continuousOn_fderiv_of_isOpen hO le_rfl
  have m1 : MapsTo (pt s) (dom O s) O := fun p hp => hp.1
  have m2 : MapsTo (pt (-s)) (dom O s) O := fun p hp => hp.2
  have dF : ∀ p ∈ dom O s, HasFDerivAt (fun p => F (pt s p)) ((fderiv ℝ F (pt s p)).comp (ptL s)) p := fun p hp =>
    ((hF.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp.1)).hasFDerivAt.comp p (pt_deriv s p)
  have dg : ∀ p ∈ dom O s, HasFDerivAt (fun p => g (pt (-s) p)) ((fderiv ℝ g (pt (-s) p)).comp (ptL (-s))) p := fun p hp =>
    ((hg.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp.2)).hasFDerivAt.comp p (pt_deriv (-s) p)
  have dF1 : ∀ p ∈ dom O s, ∀ v : E, HasFDerivAt (fun p => fderiv ℝ F (pt s p) v)
      (((fderiv ℝ (fderiv ℝ F) (pt s p)).comp (ptL s)).flip v) p := fun p hp v => by
    have h1 := ((cF.differentiableOn le_rfl).differentiableAt (hO.mem_nhds hp.1)).hasFDerivAt.comp p (pt_deriv s p)
    have h2 := h1.clm_apply (hasFDerivAt_const v p)
    simpa using h2
  have dg1 : ∀ p ∈ dom O s, ∀ v : E, HasFDerivAt (fun p => fderiv ℝ g (pt (-s) p) v)
      (((fderiv ℝ (fderiv ℝ g) (pt (-s) p)).comp (ptL (-s))).flip v) p := fun p hp v => by
    have h1 := ((cg.differentiableOn le_rfl).differentiableAt (hO.mem_nhds hp.2)).hasFDerivAt.comp p (pt_deriv (-s) p)
    have h2 := h1.clm_apply (hasFDerivAt_const v p)
    simpa using h2
  -- 連続性
  have kF := hF.continuousOn.comp (pt_cont s).continuousOn m1
  have kg := hg.continuousOn.comp (pt_cont (-s)).continuousOn m2
  have kF1 := cF.continuousOn.comp (pt_cont s).continuousOn m1
  have kg1 := cg.continuousOn.comp (pt_cont (-s)).continuousOn m2
  have kF2 := cF2.comp (pt_cont s).continuousOn m1
  have kg2 := cg2.comp (pt_cont (-s)).continuousOn m2
  -- 1 階
  let R1 : E × E → E × E →L[ℝ] ℂ := fun p =>
    F (pt s p) • (fderiv ℝ g (pt (-s) p)).comp (ptL (-s)) + g (pt (-s) p) • (fderiv ℝ F (pt s p)).comp (ptL s)
  have h1 : ∀ p ∈ dom O s, HasFDerivAt (two s F g) (R1 p) p := fun p hp => (dF p hp).mul (dg p hp)
  have hR1 : ContinuousOn R1 (dom O s) :=
    (kF.smul (kg1.clm_comp continuousOn_const)).add (kg.smul (kF1.clm_comp continuousOn_const))
  have e1 : ∀ p, R1 p z = two1 s F g z p := fun p => by
    show F (pt s p) * fderiv ℝ g (pt (-s) p) (pt (-s) z) + g (pt (-s) p) * fderiv ℝ F (pt s p) (pt s z) = _
    unfold two1
    ring
  -- 2 階
  let R2 : E × E → E × E →L[ℝ] ℂ := fun p =>
    (fderiv ℝ F (pt s p) (pt s z) • (fderiv ℝ g (pt (-s) p)).comp (ptL (-s))
      + g (pt (-s) p) • ((fderiv ℝ (fderiv ℝ F) (pt s p)).comp (ptL s)).flip (pt s z))
    + (F (pt s p) • ((fderiv ℝ (fderiv ℝ g) (pt (-s) p)).comp (ptL (-s))).flip (pt (-s) z)
      + fderiv ℝ g (pt (-s) p) (pt (-s) z) • (fderiv ℝ F (pt s p)).comp (ptL s))
  have h2 : ∀ p ∈ dom O s, HasFDerivAt (two1 s F g z) (R2 p) p := fun p hp =>
    ((dF1 p hp _).mul (dg p hp)).add ((dF p hp).mul (dg1 p hp _))
  have hfl : ∀ v : E, Continuous fun L : E × E →L[ℝ] E →L[ℝ] ℂ => L.flip v := fun v =>
    ((ContinuousLinearMap.flipₗᵢ ℝ (E × E) E ℂ).continuous).clm_apply continuous_const
  have hR2 : ContinuousOn R2 (dom O s) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (ContinuousOn.add ?_ ?_)
    · exact (kF1.clm_apply continuousOn_const).smul (kg1.clm_comp continuousOn_const)
    · exact kg.smul ((hfl _).comp_continuousOn (kF2.clm_comp continuousOn_const))
    · exact kF.smul ((hfl _).comp_continuousOn (kg2.clm_comp continuousOn_const))
    · exact (kg1.clm_apply continuousOn_const).smul (kF1.clm_comp continuousOn_const)
  have e2 : ∀ p, R2 p w = two2 s F g z w p := fun p => by
    show (fderiv ℝ F (pt s p) (pt s z) * fderiv ℝ g (pt (-s) p) (pt (-s) w)
        + g (pt (-s) p) * fderiv ℝ (fderiv ℝ F) (pt s p) (pt s w) (pt s z))
      + (F (pt s p) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (pt (-s) w) (pt (-s) z)
        + fderiv ℝ g (pt (-s) p) (pt (-s) z) * fderiv ℝ F (pt s p) (pt s w)) = _
    unfold two2
    ring
  have hb1 : ContDiff ℝ 1 b := by exact_mod_cast hb.smooth 1
  have hb2 : ContDiff ℝ 1 (dd w b) := by exact_mod_cast (hb.dd w).smooth 1
  have i1 := ibp (ν := μ.prod μ) hΩ hb1 hb.cpt hs h2 hR2 w
  have i2 := ibp (ν := μ.prod μ) hΩ hb2 (hb.dd w).cpt ((tsupport_dir _ w).trans hs) h1 hR1 z
  simp only [e2] at i1
  simp only [e1] at i2
  rw [i1]
  show -∫ p, dd w b p * two1 s F g z p ∂(μ.prod μ) = _
  rw [i2, neg_neg]
  rfl

/-- 恒等式 (ii)（計算・重）：G∂_q∂_yρ = s(1/ε²)(U₊ − U₋)ρ、s = ε/2。仮定：G は対称 -/
theorem two2_qy {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} (hG : ∀ A B, G A B = G B A) {U : E → ℝ}
    {ε s : ℝ} {F g : E → ℂ} (hF : Sol O e G U ε F) (hg : Sol O e G U ε g) {p : E × E} (hp : p ∈ dom O s) :
    (ε : ℂ) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (0, e B) (e A, 0) p
      = s * (U (pt s p) - U (pt (-s) p)) * two s F g p := by
  have a : ∀ (r : ℝ) (v : E), pt r ((v, 0) : E × E) = v := fun r v => by simp [pt]
  have c : ∀ (r : ℝ) (v : E), pt r ((0, v) : E × E) = r • v := fun r v => by simp [pt]
  have t : ∀ A B, two2 s F g (0, e B) (e A, 0) p
      = s * (fderiv ℝ (fderiv ℝ F) (pt s p) (e A) (e B) * g (pt (-s) p))
        + (s * (fderiv ℝ F (pt s p) (e B) * fderiv ℝ g (pt (-s) p) (e A))
          - s * (fderiv ℝ F (pt s p) (e A) * fderiv ℝ g (pt (-s) p) (e B)))
        - s * (F (pt s p) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (e A) (e B)) := fun A B => by
    unfold two2
    rw [a, a, c, c]
    simp only [_root_.map_smul, Complex.real_smul]
    push_cast
    ring
  have sw : ∑ A, ∑ B, (G A B : ℂ) * (fderiv ℝ F (pt s p) (e B) * fderiv ℝ g (pt (-s) p) (e A))
      = ∑ A, ∑ B, (G A B : ℂ) * (fderiv ℝ F (pt s p) (e A) * fderiv ℝ g (pt (-s) p) (e B)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by rw [hG]
  have f1 := hF.eq _ hp.1
  have g1 := hg.eq _ hp.2
  have ex : ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (0, e B) (e A, 0) p
      = s * (∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ F) (pt s p) (e A) (e B)) * g (pt (-s) p)
        + s * (∑ A, ∑ B, (G A B : ℂ) * (fderiv ℝ F (pt s p) (e B) * fderiv ℝ g (pt (-s) p) (e A)))
        - s * (∑ A, ∑ B, (G A B : ℂ) * (fderiv ℝ F (pt s p) (e A) * fderiv ℝ g (pt (-s) p) (e B)))
        - s * F (pt s p) * ∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (e A) (e B) := by
    simp only [t, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  rw [ex, sw]
  unfold two
  linear_combination (s * g (pt (-s) p) : ℂ) * f1 - (s * F (pt s p) : ℂ) * g1

/-- 恒等式 (i)（計算・重）：G∂_y∂_yρ + s²G∂_q∂_qρ = 2s²(1/ε²)(U₊ + U₋)ρ -/
theorem two2_yy {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ}
    {ε s : ℝ} {F g : E → ℂ} (hF : Sol O e G U ε F) (hg : Sol O e G U ε g) {p : E × E} (hp : p ∈ dom O s) :
    (ε : ℂ) ^ 2 * (∑ A, ∑ B, (G A B : ℂ) * two2 s F g (0, e B) (0, e A) p
        + (s : ℂ) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (e B, 0) (e A, 0) p)
      = 2 * (s : ℂ) ^ 2 * (U (pt s p) + U (pt (-s) p)) * two s F g p := by
  have a : ∀ (r : ℝ) (v : E), pt r ((v, 0) : E × E) = v := fun r v => by simp [pt]
  have c : ∀ (r : ℝ) (v : E), pt r ((0, v) : E × E) = r • v := fun r v => by simp [pt]
  have t : ∀ A B, two2 s F g (0, e B) (0, e A) p + (s : ℂ) ^ 2 * two2 s F g (e B, 0) (e A, 0) p
      = 2 * (s : ℂ) ^ 2 * (fderiv ℝ (fderiv ℝ F) (pt s p) (e A) (e B) * g (pt (-s) p)
        + F (pt s p) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (e A) (e B)) := fun A B => by
    unfold two2
    rw [a, a, a, a, c, c, c, c]
    simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, Complex.real_smul]
    push_cast
    ring
  have f1 := hF.eq _ hp.1
  have g1 := hg.eq _ hp.2
  have ex : ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (0, e B) (0, e A) p
        + (s : ℂ) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (e B, 0) (e A, 0) p
      = 2 * (s : ℂ) ^ 2 * ((∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ F) (pt s p) (e A) (e B)) * g (pt (-s) p)
        + F (pt s p) * ∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (e A) (e B)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    linear_combination (G A B : ℂ) * t A B
  rw [ex]
  unfold two
  linear_combination (2 * (s : ℂ) ^ 2 * g (pt (-s) p)) * f1 + (2 * (s : ℂ) ^ 2 * F (pt s p)) * g1

end CFT.Semiclassical
