/-
  鍵 K4（XV.12）：球対称な EYM の拘束の代数が閉じること（汎関数としての主張）と、見出しの組立て。

  場 z = (Λ, r, W, P_Λ, P_r, P_W) は x の C³ 級の実関数で、区間 [x₀, x₁] の上で Λ, r ≠ 0。
  * 拘束を重みをつけて積分した汎関数 `Con`：∫((N + κΛ)H + ζH_x)dx。
  * 汎関数の微分 `IsGrad`：台が内部にあるすべての変分 δ で d/de F(z + eδ) = ∫Σ_k g_k δ_k dx となる連続な g。
    `con_grad` で存在を、`grad_unique` で区間の内部での一意性を示す。
  * Poisson 括弧 `pb`：∫Σ(δF/δq·δG/δp − δF/δp·δG/δq)dx。
  * 端で重みが 0 のとき、代数は閉じる：
      {H[N], H[M]} = ∫(NM′ − MN′)H_x/Λ²、{H_x[ζ], H[N]} = H[ζN′]、{H_x[ζ], H_x[ξ]} = H_x[ζξ′ − ξζ′]。
  * T_± = (ΛH ± H_x)/2 は互いに可換な二組に分かれる：{T_±[N], T_±[M]} = ±T_±[NM′ − MN′]、{T₊[N], T₋[M]} = 0。
  範囲：実の W だけの磁気的な部分。区間の端は動かさず、極 r = 0 は含めない（境界項の寄与は扱わない）。
  重みに 1/Λ² が入るので Lie 代数ではない（構造関数）。量子化したときの余分な項は扱わない。
-/
import CFT.Quantum.ConstraintJets
import CFT.Quantum.CanonicalAction
import CFT.Unification.XV12XV13XV15FunctionBridges
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.FundThmCalculus

set_option maxHeartbeats 3000000

namespace CFT.Canon

open Set Filter Topology MeasureTheory CFT.XV12CanonicalMass
open scoped ContDiff

/-! ### 汎関数の微分と Poisson 括弧の定義 -/

/-- 場の組 (Λ, r, W, P_Λ, P_r, P_W)（定義） -/
abbrev Fld := Fin 6 → ℝ → ℝ

/-- C³ 級（定義） -/
abbrev C3 (f : ℝ → ℝ) : Prop := ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) f

/-- 拘束 H = H_g + H_m の密度（定義） -/
noncomputable def Hd (l : ℝ) (z : Fld) (x : ℝ) : ℝ :=
  gravHamiltonianJet (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 0 x) (deriv (z 0) x) (z 3 x) (z 4 x)
    + matterHamiltonianJet (z 1 x) (z 0 x) (z 5 x) (z 2 x) (deriv (z 2) x) l

/-- 拘束 H_x の密度（定義） -/
noncomputable def Kd (z : Fld) (x : ℝ) : ℝ :=
  momentumConstraintJet (deriv (z 1) x) (z 0 x) (deriv (z 3) x) (z 4 x) (z 5 x) (deriv (z 2) x)

/-- 重みをつけて積分した拘束 ∫((N + κΛ)H + ζH_x)dx（定義） -/
noncomputable def Con (l x0 x1 : ℝ) (N κ ζ : ℝ → ℝ) (z : Fld) : ℝ :=
  ∫ x in x0..x1, ((N x + κ x * z 0 x) * Hd l z x + ζ x * Kd z x)

/-- 場の条件（定義）：C³ 級で、区間の上で Λ, r ≠ 0 -/
structure Good (x0 x1 : ℝ) (z : Fld) : Prop where
  smooth : ∀ k, C3 (z k)
  L0 : ∀ x ∈ Icc x0 x1, z 0 x ≠ 0
  r0 : ∀ x ∈ Icc x0 x1, z 1 x ≠ 0

/-- 変分（定義）：滑らかで、台の閉包が区間の内部に入る -/
structure IsTest (x0 x1 : ℝ) (δ : Fld) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (δ k)
  supp : ∀ k, tsupport (δ k) ⊆ Ioo x0 x1

/-- g は、汎関数 F の z での微分（定義）：g は連続で、すべての変分で dF = ∫Σ g_k δ_k -/
structure IsGrad (x0 x1 : ℝ) (F : Fld → ℝ) (z g : Fld) : Prop where
  cont : ∀ k, ContinuousOn (g k) (Icc x0 x1)
  var : ∀ δ : Fld, IsTest x0 x1 δ →
    HasDerivAt (fun e : ℝ => F (fun k x => z k x + e * δ k x)) (∫ x in x0..x1, ∑ k, g k x * δ k x) 0

/-- Poisson 括弧 ∫Σ(δF/δq·δG/δp − δF/δp·δG/δq)dx。g, h は F, G の微分（定義） -/
noncomputable def pb (x0 x1 : ℝ) (g h : Fld) : ℝ :=
  ∫ x in x0..x1, ((g 0 x * h 3 x - g 3 x * h 0 x) + (g 1 x * h 4 x - g 4 x * h 1 x)
    + (g 2 x * h 5 x - g 5 x * h 2 x))

/-! ### 微分の道具 -/

theorem cd_deriv {n : ℕ} {f : ℝ → ℝ} (h : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (deriv f) := by
  have h1 := h
  push_cast at h1
  exact (contDiff_succ_iff_deriv.1 h1).2.2

theorem cd_one {n : ℕ} {f : ℝ → ℝ} (h : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) : ContDiff ℝ 1 f :=
  h.of_le (by
    have : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 1 n
    simpa using this)

/-- 補題（中）：C³ 級の関数の微分のまとめ -/
theorem jets {f : ℝ → ℝ} (h : C3 f) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧ (∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
    Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) ∧
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 (deriv f) ∧ ContDiff ℝ 1 (deriv (deriv f)) := by
  have a0 : ContDiff ℝ 1 f := cd_one (n := 2) h
  have h1 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (deriv f) := cd_deriv (n := 2) h
  have a1 : ContDiff ℝ 1 (deriv f) := cd_one (n := 1) h1
  have h2 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (deriv (deriv f)) := cd_deriv (n := 1) h1
  have a2 : ContDiff ℝ 1 (deriv (deriv f)) := cd_one (n := 0) h2
  exact ⟨fun x => (a0.differentiable le_rfl x).hasDerivAt, fun x => (a1.differentiable le_rfl x).hasDerivAt,
    a0.continuous, a1.continuous, a2.continuous, a0, a1, a2⟩

/-- 重み n = N + κΛ（定義） -/
def nF (N κ : ℝ → ℝ) (z : Fld) : ℝ → ℝ := fun x => N x + κ x * z 0 x

theorem nF_C3 {N κ : ℝ → ℝ} {z : Fld} (hN : C3 N) (hκ : C3 κ) (hz : C3 (z 0)) : C3 (nF N κ z) :=
  hN.add (hκ.mul hz)

/-- 補題（重）：ε の微分を積分の中に入れる（1 次元の区間） -/
theorem param_deriv1 {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hF : ContDiffOn ℝ 1 F V) {x0 x1 : ℝ}
    (h01 : x0 ≤ x1) (h0 : ∀ x ∈ Icc x0 x1, ((0, x) : ℝ × ℝ) ∈ V) {D : ℝ → ℝ}
    (hD : ∀ x ∈ Icc x0 x1, HasDerivAt (fun e => F (e, x)) (D x) 0) :
    HasDerivAt (fun e : ℝ => ∫ x in x0..x1, F (e, x)) (∫ x in x0..x1, D x) 0 := by
  have hK : IsCompact (Icc x0 x1) := isCompact_Icc
  have hSK : Ioc x0 x1 ⊆ Icc x0 x1 := Ioc_subset_Icc_self
  have hS : MeasurableSet (Ioc x0 x1) := measurableSet_Ioc
  have hsub : ({0} : Set ℝ) ×ˢ Icc x0 x1 ⊆ V := by
    rintro ⟨e, p⟩ ⟨he, hp⟩
    have he' : e = 0 := he
    subst he'
    exact h0 p hp
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hV hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  have hin : ∀ e ∈ Metric.closedBall (0 : ℝ) (η / 2), ∀ p ∈ Icc x0 x1, ((e, p) : ℝ × ℝ) ∈ V := by
    intro e he p hp
    refine huv ⟨hball ?_, hKv hp⟩
    have h1 : dist e 0 ≤ η / 2 := he
    show dist e 0 < η
    linarith
  have hmeas : volume (Ioc x0 x1) ≠ ⊤ := (lt_of_le_of_lt (measure_mono hSK) hK.measure_lt_top).ne
  have hG : ContinuousOn (fun z => fderiv ℝ F z (1, 0)) V :=
    (hF.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) (η / 2) ×ˢ Icc x0 x1) :=
    (isCompact_closedBall 0 (η / 2)).prod hK
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hG.mono fun z hz => hin z.1 hz.1 z.2 hz.2)
  have hcurve : ∀ e : ℝ, ContinuousOn (fun p : ℝ => ((e, p) : ℝ × ℝ)) (Icc x0 x1) := fun e =>
    (continuous_const.prod_mk continuous_id).continuousOn
  have hcF : ∀ e ∈ Metric.closedBall (0 : ℝ) (η / 2), ContinuousOn (fun p => F (e, p)) (Icc x0 x1) := fun e he =>
    hF.continuousOn.comp (hcurve e) fun p hp => hin e he p hp
  have hcG : ContinuousOn (fun p => fderiv ℝ F (0, p) (1, 0)) (Icc x0 x1) :=
    hG.comp (hcurve 0) fun p hp => h0 p hp
  have h00 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (η / 2) := Metric.mem_closedBall_self (by linarith)
  have hline : ∀ e p, ((e, p) : ℝ × ℝ) ∈ V → HasDerivAt (fun s : ℝ => F (s, p)) (fderiv ℝ F (e, p) (1, 0)) e := by
    intro e p hep
    have hd : DifferentiableAt ℝ F (e, p) := (hF.contDiffAt (hV.mem_nhds hep)).differentiableAt le_rfl
    exact HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s : ℝ => ((s, p) : ℝ × ℝ)) e hd.hasFDerivAt
      ((hasDerivAt_id' e).prod (hasDerivAt_const e p))
  have key : HasDerivAt (fun e : ℝ => ∫ p in Ioc x0 x1, F (e, p)) (∫ p in Ioc x0 x1, fderiv ℝ F (0, p) (1, 0)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc x0 x1))
      (F := fun e p => F (e, p)) (F' := fun e p => fderiv ℝ F (e, p) (1, 0)) (bound := fun _ => C)
      (half_pos hη) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hη)] with e he
      exact ((hcF e he).mono hSK).aestronglyMeasurable hS
    · exact ((hcF 0 h00).integrableOn_compact hK).mono_set hSK
    · exact (hcG.mono hSK).aestronglyMeasurable hS
    · filter_upwards [ae_restrict_mem hS] with p hp e he
      exact hC (e, p) ⟨Metric.ball_subset_closedBall he, hSK hp⟩
    · exact integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr hmeas))
    · filter_upwards [ae_restrict_mem hS] with p hp e he
      exact hline e p (hin e (Metric.ball_subset_closedBall he) p (hSK hp))
  have e1 : (fun e : ℝ => ∫ x in x0..x1, F (e, x)) = fun e => ∫ p in Ioc x0 x1, F (e, p) :=
    funext fun e => intervalIntegral.integral_of_le h01
  have e2 : ∫ x in x0..x1, D x = ∫ p in Ioc x0 x1, fderiv ℝ F (0, p) (1, 0) := by
    rw [intervalIntegral.integral_of_le h01]
    exact setIntegral_congr_fun hS fun p hp => (hD p (hSK hp)).unique (hline 0 p (h0 p (hSK hp)))
  rw [e1, e2]
  exact key

theorem test_end {x0 x1 : ℝ} {f : ℝ → ℝ} (h : tsupport f ⊆ Ioo x0 x1) {x : ℝ} (hx : x ∉ Ioo x0 x1) :
    f x = 0 ∧ deriv f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := not_mem_tsupport_iff_eventuallyEq.mp fun h2 => hx (h h2)
  refine ⟨h1.eq_of_nhds, ?_⟩
  rw [h1.deriv_eq]
  simp

/-- 補題（重）：変分法の基本補題（1 次元、内部で連続な関数） -/
theorem fundamental1 {x0 x1 : ℝ} (h01 : x0 ≤ x1) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo x0 x1))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo x0 x1 → ∫ x in x0..x1, f x * φ x = 0) :
    ∀ x ∈ Ioo x0 x1, f x = 0 := by
  have hO : IsOpen (Ioo x0 x1) := isOpen_Ioo
  have hae : ∀ᵐ p ∂(volume : Measure ℝ), p ∈ Ioo x0 x1 → f p = 0 := by
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hO.measurableSet) ?_
    intro φ hφ _ hsupp
    have hz : ∀ p, p ∉ Ioc x0 x1 → φ p • f p = 0 := by
      intro p hp
      have h1 : p ∉ tsupport φ := fun h2 => hp (Ioo_subset_Ioc_self (hsupp h2))
      rw [image_eq_zero_of_nmem_tsupport h1, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← intervalIntegral.integral_of_le h01, ← h φ hφ hsupp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show φ x * f x = f x * φ x
    ring
  have he : f =ᵐ[volume.restrict (Ioo x0 x1)] fun _ => 0 := (ae_restrict_iff' hO.measurableSet).mpr hae
  exact fun p hp => Measure.eqOn_open_of_ae_eq he hO hf continuousOn_const hp

/-- 種類：定理。汎関数の微分は、区間の内部でただ一つ -/
theorem grad_unique {x0 x1 : ℝ} (h01 : x0 ≤ x1) {F : Fld → ℝ} {z g g' : Fld} (hg : IsGrad x0 x1 F z g)
    (hg' : IsGrad x0 x1 F z g') (k : Fin 6) : ∀ x ∈ Ioo x0 x1, g k x = g' k x := by
  have key : ∀ x ∈ Ioo x0 x1, g k x - g' k x = 0 := by
    refine fundamental1 h01 (((hg.cont k).sub (hg'.cont k)).mono Ioo_subset_Icc_self) fun φ hφ hs => ?_
    have ht : IsTest x0 x1 (fun i x => if i = k then φ x else 0) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hi : i = k
        · simpa only [if_pos hi] using hφ
        · simpa only [if_neg hi] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
      · by_cases hi : i = k
        · simpa only [if_pos hi] using hs
        · simp only [if_neg hi]
          have h0 : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := by
            rw [tsupport_eq_empty_iff]; rfl
          rw [h0]
          exact empty_subset _
    have hu := (hg.var _ ht).unique (hg'.var _ ht)
    have hsum : ∀ (q : Fld) (x : ℝ), ∑ i, q i x * (if i = k then φ x else 0) = q k x * φ x := fun q x => by
      rw [Finset.sum_eq_single k (fun i _ hi => by rw [if_neg hi, mul_zero])
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
    simp only [hsum] at hu
    have hi : ∀ q : Fld, ContinuousOn (q k) (Icc x0 x1) →
        IntervalIntegrable (fun x => q k x * φ x) volume x0 x1 := fun q hq => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h01]
      exact hq.mul hφ.continuous.continuousOn
    have e : ∫ x in x0..x1, (g k x - g' k x) * φ x
        = (∫ x in x0..x1, g k x * φ x) - ∫ x in x0..x1, g' k x * φ x := by
      rw [← intervalIntegral.integral_sub (hi g (hg.cont k)) (hi g' (hg'.cont k))]
      refine intervalIntegral.integral_congr fun x _ => ?_
      show (g k x - g' k x) * φ x = g k x * φ x - g' k x * φ x
      ring
    rw [e, hu, sub_self]
  exact fun x hx => sub_eq_zero.1 (key x hx)

/-- 種類：定理。括弧の値は、微分の選び方によらない -/
theorem pb_congr {x0 x1 : ℝ} (h01 : x0 ≤ x1) {F G : Fld → ℝ} {z g g' h h' : Fld} (hg : IsGrad x0 x1 F z g)
    (hg' : IsGrad x0 x1 F z g') (hh : IsGrad x0 x1 G z h) (hh' : IsGrad x0 x1 G z h') :
    pb x0 x1 g h = pb x0 x1 g' h' := by
  unfold pb
  rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have a := fun k => grad_unique h01 hg hg' k x hx
  have b := fun k => grad_unique h01 hh hh' k x hx
  simp only [a, b]

/-! ### 拘束の微分 -/

/-- 拘束 ∫((N + κΛ)H + ζH_x)dx の微分の式（定義） -/
noncomputable def cG (l : ℝ) (N κ ζ : ℝ → ℝ) (z : Fld) : Fld := fun k x =>
  ![gL l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) + κ x * Hd l z x,
    gR l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x),
    gW l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x),
    gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x),
    gB l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x),
    gC l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)] k

theorem Hd_dP (l : ℝ) (z : Fld) (x : ℝ) : Hd l z x = (dP l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (z 3 x) (deriv (z 3) x) (z 4 x) (z 5 x) 1 0) := by
  have h := dP_eq l (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x)
    (z 3 x) (deriv (z 3) x) (z 4 x) (z 5 x) 1 0
  rw [one_mul, zero_mul, add_zero] at h
  exact h

theorem Kd_dP (l : ℝ) (z : Fld) (x : ℝ) :
    Kd z x = (dP l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (z 3 x) (deriv (z 3) x) (z 4 x) (z 5 x) 0 1) := by
  have h := dP_eq l (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x)
    (z 3 x) (deriv (z 3) x) (z 4 x) (z 5 x) 0 1
  rw [one_mul, zero_mul, zero_add] at h
  exact h

theorem Hd_cont (l : ℝ) {x0 x1 : ℝ} {z : Fld} (G : Good x0 x1 z) : ContinuousOn (Hd l z) (Icc x0 x1) := by
  have jz := fun k => jets (G.smooth k)
  have k0 : ∀ k, ContinuousOn (z k) (Icc x0 x1) := fun k => (jz k).2.2.1.continuousOn
  have k1 : ∀ k, ContinuousOn (deriv (z k)) (Icc x0 x1) := fun k => (jz k).2.2.2.1.continuousOn
  have k2 : ∀ k, ContinuousOn (deriv (deriv (z k))) (Icc x0 x1) := fun k => (jz k).2.2.2.2.1.continuousOn
  have ci := (k0 0).inv₀ G.L0
  have cj := (k0 1).inv₀ G.r0
  have e : Hd l z = fun x => (dP l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (z 3 x) (deriv (z 3) x) (z 4 x) (z 5 x) 1 0) := funext fun x => Hd_dP l z x
  rw [e]
  exact dP_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k0 3) (k1 3) (k0 4) (k0 5) continuousOn_const continuousOn_const

theorem cG_cont (l : ℝ) {x0 x1 : ℝ} {z : Fld} (G : Good x0 x1 z) {N κ ζ : ℝ → ℝ} (hN : C3 N) (hκ : C3 κ) (hζ : C3 ζ) :
    ∀ k, ContinuousOn (cG l N κ ζ z k) (Icc x0 x1) := by
  have jz := fun k => jets (G.smooth k)
  have jn := jets (nF_C3 hN hκ (G.smooth 0))
  have jζ := jets hζ
  have k0 : ∀ k, ContinuousOn (z k) (Icc x0 x1) := fun k => (jz k).2.2.1.continuousOn
  have k1 : ∀ k, ContinuousOn (deriv (z k)) (Icc x0 x1) := fun k => (jz k).2.2.2.1.continuousOn
  have k2 : ∀ k, ContinuousOn (deriv (deriv (z k))) (Icc x0 x1) := fun k => (jz k).2.2.2.2.1.continuousOn
  have ci := (k0 0).inv₀ G.L0
  have cj := (k0 1).inv₀ G.r0
  have n0 : ContinuousOn (nF N κ z) (Icc x0 x1) := jn.2.2.1.continuousOn
  have n1 : ContinuousOn (deriv (nF N κ z)) (Icc x0 x1) := jn.2.2.2.1.continuousOn
  have n2 : ContinuousOn (deriv (deriv (nF N κ z))) (Icc x0 x1) := jn.2.2.2.2.1.continuousOn
  have z0 : ContinuousOn ζ (Icc x0 x1) := jζ.2.2.1.continuousOn
  have z1 : ContinuousOn (deriv ζ) (Icc x0 x1) := jζ.2.2.2.1.continuousOn
  have hκc : ContinuousOn κ (Icc x0 x1) := (jets hκ).2.2.1.continuousOn
  intro k
  fin_cases k
  · exact (gL_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1).add (hκc.mul (Hd_cont l G))
  · exact gR_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1
  · exact gW_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1
  · exact gA_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1
  · exact gB_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1
  · exact gC_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1

set_option maxHeartbeats 6000000 in
/-- 種類：定理（重）。拘束の汎関数は微分でき、微分は `cG`。
    仮定：x₀ ≤ x₁、場は `Good`、重みは C³ 級（端での値の条件はいらない） -/
theorem con_grad (l : ℝ) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z) {N κ ζ : ℝ → ℝ} (hN : C3 N)
    (hκ : C3 κ) (hζ : C3 ζ) : IsGrad x0 x1 (Con l x0 x1 N κ ζ) z (cG l N κ ζ z) := by
  refine ⟨cG_cont l G hN hκ hζ, fun δ hδ => ?_⟩
  have jz := fun k => jets (G.smooth k)
  have jd := fun k => jets (contDiff_infty.1 (hδ.smooth k) 3)
  have jn := jets (nF_C3 hN hκ (G.smooth 0))
  have jκ := jets hκ
  have jζ := jets hζ
  have huI : uIcc x0 x1 = Icc x0 x1 := uIcc_of_le h01
  -- 動かした密度
  let V : Set (ℝ × ℝ) := {p | z 0 p.2 + p.1 * δ 0 p.2 ≠ 0 ∧ z 1 p.2 + p.1 * δ 1 p.2 ≠ 0}
  let F : ℝ × ℝ → ℝ := fun p => dP l (1 / (4 * l ^ 2)) (z 0 p.2 + p.1 * δ 0 p.2)⁻¹ (z 1 p.2 + p.1 * δ 1 p.2)⁻¹ (z 0 p.2 + p.1 * δ 0 p.2) (deriv (z 0) p.2 + p.1 * deriv (δ 0) p.2) (z 1 p.2 + p.1 * δ 1 p.2) (deriv (z 1) p.2 + p.1 * deriv (δ 1) p.2) (deriv (deriv (z 1)) p.2 + p.1 * deriv (deriv (δ 1)) p.2) (z 2 p.2 + p.1 * δ 2 p.2) (deriv (z 2) p.2 + p.1 * deriv (δ 2) p.2) (z 3 p.2 + p.1 * δ 3 p.2) (deriv (z 3) p.2 + p.1 * deriv (δ 3) p.2) (z 4 p.2 + p.1 * δ 4 p.2) (z 5 p.2 + p.1 * δ 5 p.2) (nF N κ z p.2 + p.1 * (κ p.2 * δ 0 p.2)) (ζ p.2)
  have cl : ∀ k, Continuous fun p : ℝ × ℝ => z k p.2 + p.1 * δ k p.2 := fun k =>
    ((jz k).2.2.1.comp continuous_snd).add (continuous_fst.mul ((jd k).2.2.1.comp continuous_snd))
  have hV : IsOpen V := (isOpen_ne_fun (cl 0) continuous_const).inter (isOpen_ne_fun (cl 1) continuous_const)
  have pw : ∀ {f g : ℝ → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.2 + p.1 * g p.2) V := fun hf hg =>
    ((hf.comp contDiff_snd).add (contDiff_fst.mul (hg.comp contDiff_snd))).contDiffOn
  have hF : ContDiffOn ℝ 1 F V := dP_C1 l (1 / (4 * l ^ 2))
    ((pw (jz 0).2.2.2.2.2.1 (jd 0).2.2.2.2.2.1).inv fun p hp => hp.1)
    ((pw (jz 1).2.2.2.2.2.1 (jd 1).2.2.2.2.2.1).inv fun p hp => hp.2)
    (pw (jz 0).2.2.2.2.2.1 (jd 0).2.2.2.2.2.1)
    (pw (jz 0).2.2.2.2.2.2.1 (jd 0).2.2.2.2.2.2.1)
    (pw (jz 1).2.2.2.2.2.1 (jd 1).2.2.2.2.2.1)
    (pw (jz 1).2.2.2.2.2.2.1 (jd 1).2.2.2.2.2.2.1)
    (pw (jz 1).2.2.2.2.2.2.2 (jd 1).2.2.2.2.2.2.2)
    (pw (jz 2).2.2.2.2.2.1 (jd 2).2.2.2.2.2.1)
    (pw (jz 2).2.2.2.2.2.2.1 (jd 2).2.2.2.2.2.2.1)
    (pw (jz 3).2.2.2.2.2.1 (jd 3).2.2.2.2.2.1)
    (pw (jz 3).2.2.2.2.2.2.1 (jd 3).2.2.2.2.2.2.1)
    (pw (jz 4).2.2.2.2.2.1 (jd 4).2.2.2.2.2.1)
    (pw (jz 5).2.2.2.2.2.1 (jd 5).2.2.2.2.2.1)
    (pw jn.2.2.2.2.2.1 (jκ.2.2.2.2.2.1.mul (jd 0).2.2.2.2.2.1))
    (jζ.2.2.2.2.2.1.comp contDiff_snd).contDiffOn
  have h0 : ∀ x ∈ Icc x0 x1, ((0, x) : ℝ × ℝ) ∈ V := fun x hx => by
    refine ⟨?_, ?_⟩
    · show z 0 x + 0 * δ 0 x ≠ 0
      rw [zero_mul, add_zero]; exact G.L0 x hx
    · show z 1 x + 0 * δ 1 x ≠ 0
      rw [zero_mul, add_zero]; exact G.r0 x hx
  let P1 : ℝ → ℝ := fun x => phi1P l (z 0 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) (δ 0 x) (deriv (δ 0) x) (δ 1 x) (deriv (δ 1) x) (deriv (deriv (δ 1)) x) (δ 3 x) (deriv (δ 3) x) (δ 2 x) (deriv (δ 2) x)
  let P0 : ℝ → ℝ := fun x => phiP l (z 0 x)⁻¹ (z 0 x) (z 1 x) (deriv (z 1) x) (deriv (z 2) x) (z 4 x) (z 5 x) ((nF N κ z) x) (deriv (nF N κ z) x) (ζ x) (δ 0 x) (δ 1 x) (deriv (δ 1) x) (δ 3 x) (δ 2 x)
  have hD : ∀ x ∈ Icc x0 x1, HasDerivAt (fun e => F (e, x)) (∑ k, cG l N κ ζ z k x * δ k x + P1 x) 0 := by
    intro x hx
    have h := dP_line l (1 / (4 * l ^ 2)) (κ x * δ 0 x) (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) (δ 0 x) (deriv (δ 0) x) (δ 1 x) (deriv (δ 1) x) (deriv (deriv (δ 1)) x) (δ 3 x) (deriv (δ 3) x) (δ 2 x) (deriv (δ 2) x) (δ 4 x) (δ 5 x) (G.L0 x hx) (G.r0 x hx)
    refine h.congr_deriv ?_
    rw [Fin.sum_univ_six]
    show _ = ((gL l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) + κ x * Hd l z x) * δ 0 x
      + gR l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) * δ 1 x
      + gW l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) * δ 2 x
      + gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) * δ 3 x
      + gB l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) * δ 4 x
      + gC l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) * δ 5 x
      ) + phi1P l (z 0 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) (δ 0 x) (deriv (δ 0) x) (δ 1 x) (deriv (δ 1) x) (deriv (deriv (δ 1)) x) (δ 3 x) (deriv (δ 3) x) (δ 2 x) (deriv (δ 2) x)
    rw [Hd_dP]
    ring
  have key := param_deriv1 hV hF h01 h0 hD
  -- 全微分の積分は 0
  have hP0 : ∀ x ∈ uIcc x0 x1, HasDerivAt P0 (P1 x) x := by
    intro x hx
    rw [huI] at hx
    have hi : HasDerivAt (fun x => (z 0 x)⁻¹) (-((z 0 x)⁻¹ * (z 0 x)⁻¹ * deriv (z 0) x)) x :=
      (((jz 0).1 x).inv (G.L0 x hx)).congr_deriv (by ring)
    exact phi_deriv l (1 / (4 * l ^ 2)) x (L := (fun x => (z 0 x))) (L1 := (fun x => (deriv (z 0) x))) (PW := (fun x => (z 5 x))) (PW1 := (fun x => (deriv (z 5) x))) (Pr := (fun x => (z 4 x))) (Pr1 := (fun x => (deriv (z 4) x))) (W1 := (fun x => (deriv (z 2) x))) (W2 := (fun x => (deriv (deriv (z 2)) x))) (i := (fun x => (z 0 x)⁻¹)) (n := (fun x => ((nF N κ z) x))) (n1 := (fun x => (deriv (nF N κ z) x))) (n2 := (fun x => (deriv (deriv (nF N κ z)) x))) (r := (fun x => (z 1 x))) (r1 := (fun x => (deriv (z 1) x))) (r2 := (fun x => (deriv (deriv (z 1)) x))) (va := (fun x => (δ 0 x))) (va1 := (fun x => (deriv (δ 0) x))) (vb := (fun x => (δ 1 x))) (vb1 := (fun x => (deriv (δ 1) x))) (vb2 := (fun x => (deriv (deriv (δ 1)) x))) (vp := (fun x => (δ 3 x))) (vp1 := (fun x => (deriv (δ 3) x))) (vw := (fun x => (δ 2 x))) (vw1 := (fun x => (deriv (δ 2) x))) (z := (fun x => (ζ x))) (z1 := (fun x => (deriv ζ x)))
      hi ((jz 0).1 x) ((jz 1).1 x) ((jz 1).2.1 x) ((jz 2).2.1 x) ((jz 4).1 x) ((jz 5).1 x) (jn.1 x) (jn.2.1 x) (jζ.1 x) ((jd 0).1 x) ((jd 1).1 x) ((jd 1).2.1 x) ((jd 3).1 x) ((jd 2).1 x)
  have k0 : ∀ k, ContinuousOn (z k) (Icc x0 x1) := fun k => (jz k).2.2.1.continuousOn
  have k1 : ∀ k, ContinuousOn (deriv (z k)) (Icc x0 x1) := fun k => (jz k).2.2.2.1.continuousOn
  have k2 : ∀ k, ContinuousOn (deriv (deriv (z k))) (Icc x0 x1) := fun k => (jz k).2.2.2.2.1.continuousOn
  have d0 : ∀ k, ContinuousOn (δ k) (Icc x0 x1) := fun k => (jd k).2.2.1.continuousOn
  have d1 : ∀ k, ContinuousOn (deriv (δ k)) (Icc x0 x1) := fun k => (jd k).2.2.2.1.continuousOn
  have d2 : ∀ k, ContinuousOn (deriv (deriv (δ k))) (Icc x0 x1) := fun k => (jd k).2.2.2.2.1.continuousOn
  have ci := (k0 0).inv₀ G.L0
  have n0 : ContinuousOn (nF N κ z) (Icc x0 x1) := jn.2.2.1.continuousOn
  have n1 : ContinuousOn (deriv (nF N κ z)) (Icc x0 x1) := jn.2.2.2.1.continuousOn
  have n2 : ContinuousOn (deriv (deriv (nF N κ z))) (Icc x0 x1) := jn.2.2.2.2.1.continuousOn
  have z0 : ContinuousOn ζ (Icc x0 x1) := jζ.2.2.1.continuousOn
  have z1 : ContinuousOn (deriv ζ) (Icc x0 x1) := jζ.2.2.2.1.continuousOn
  have cP1 : ContinuousOn P1 (Icc x0 x1) := phi1_cont l (1 / (4 * l ^ 2)) ci (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k1 2) (k2 2) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 z0 z1 (d0 0) (d1 0) (d0 1) (d1 1) (d2 1) (d0 3) (d1 3) (d0 2) (d1 2)
  have iP1 : IntervalIntegrable P1 volume x0 x1 := ContinuousOn.intervalIntegrable (by rw [huI]; exact cP1)
  have iS : IntervalIntegrable (fun x => ∑ k, cG l N κ ζ z k x * δ k x) volume x0 x1 :=
    ContinuousOn.intervalIntegrable (by
      rw [huI]
      exact continuousOn_finset_sum _ fun k _ => (cG_cont l G hN hκ hζ k).mul (d0 k))
  have hzero : ∫ x in x0..x1, P1 x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP0 iP1]
    have a := fun k => test_end (hδ.supp k) (x := x1) (fun h => lt_irrefl _ h.2)
    have b := fun k => test_end (hδ.supp k) (x := x0) (fun h => lt_irrefl _ h.1)
    show phiP l (z 0 x1)⁻¹ (z 0 x1) (z 1 x1) (deriv (z 1) x1) (deriv (z 2) x1) (z 4 x1) (z 5 x1) ((nF N κ z) x1) (deriv (nF N κ z) x1) (ζ x1) (δ 0 x1) (δ 1 x1) (deriv (δ 1) x1) (δ 3 x1) (δ 2 x1)
      - phiP l (z 0 x0)⁻¹ (z 0 x0) (z 1 x0) (deriv (z 1) x0) (deriv (z 2) x0) (z 4 x0) (z 5 x0) ((nF N κ z) x0) (deriv (nF N κ z) x0) (ζ x0) (δ 0 x0) (δ 1 x0) (deriv (δ 1) x0) (δ 3 x0) (δ 2 x0) = 0
    rw [(a 0).1, (a 1).1, (a 1).2, (a 2).1, (a 3).1, (b 0).1, (b 1).1, (b 1).2, (b 2).1, (b 3).1]
    unfold phiP
    ring
  rw [intervalIntegral.integral_add iS iP1, hzero, add_zero] at key
  -- 汎関数の値は動かした密度の積分
  have e1 : (fun e : ℝ => Con l x0 x1 N κ ζ (fun k x => z k x + e * δ k x)) = fun e => ∫ x in x0..x1, F (e, x) := by
    funext e
    have q1 : ∀ k, deriv (fun x => z k x + e * δ k x) = fun x => deriv (z k) x + e * deriv (δ k) x := fun k =>
      funext fun x => (((jz k).1 x).add (((jd k).1 x).const_mul e)).deriv
    have q2 : ∀ k, deriv (fun x => deriv (z k) x + e * deriv (δ k) x)
        = fun x => deriv (deriv (z k)) x + e * deriv (deriv (δ k)) x := fun k =>
      funext fun x => (((jz k).2.1 x).add (((jd k).2.1 x).const_mul e)).deriv
    unfold Con
    refine intervalIntegral.integral_congr fun x _ => ?_
    have en : N x + κ x * (z 0 x + e * δ 0 x) = nF N κ z x + e * (κ x * δ 0 x) := by unfold nF; ring
    show (N x + κ x * (z 0 x + e * δ 0 x)) * Hd l (fun k x => z k x + e * δ k x) x
      + ζ x * Kd (fun k x => z k x + e * δ k x) x = F (e, x)
    unfold Hd Kd
    simp only [q1, q2]
    rw [en, dP_eq]
  rw [e1]
  exact key

/-! ### 拘束の代数 -/

set_option maxHeartbeats 6000000 in
/-- 計算（重）：二つの拘束の括弧。仮定：ℓ ≠ 0、重みは C³ 級で、端で 0 -/
theorem pb_cG {l : ℝ} (hl : l ≠ 0) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z) {N κ ζ M μ ξ : ℝ → ℝ}
    (hN : C3 N) (hκ : C3 κ) (hζ : C3 ζ) (hM : C3 M) (hμ : C3 μ) (hξ : C3 ξ)
    (eN : N x0 = 0 ∧ N x1 = 0) (eκ : κ x0 = 0 ∧ κ x1 = 0) (eζ : ζ x0 = 0 ∧ ζ x1 = 0)
    (eM : M x0 = 0 ∧ M x1 = 0) (eμ : μ x0 = 0 ∧ μ x1 = 0) (eξ : ξ x0 = 0 ∧ ξ x1 = 0) {T : ℝ → ℝ}
    (hT : ∀ x ∈ Icc x0 x1, T x
      = (ζ x * deriv (nF M μ z) x - ξ x * deriv (nF N κ z) x) * Hd l z x
        + (ζ x * deriv ξ x - ξ x * deriv ζ x
          + (nF N κ z x * deriv (nF M μ z) x - nF M μ z x * deriv (nF N κ z) x) * ((z 0 x)⁻¹ * (z 0 x)⁻¹)) * Kd z x
        + (κ x * Hd l z x * cG l M μ ξ z 3 x - μ x * Hd l z x * cG l N κ ζ z 3 x)) :
    pb x0 x1 (cG l N κ ζ z) (cG l M μ ξ z) = ∫ x in x0..x1, T x := by
  have jz := fun k => jets (G.smooth k)
  have jn := jets (nF_C3 hN hκ (G.smooth 0))
  have jm := jets (nF_C3 hM hμ (G.smooth 0))
  have jζ := jets hζ
  have jξ := jets hξ
  have huI : uIcc x0 x1 = Icc x0 x1 := uIcc_of_le h01
  let B1 : ℝ → ℝ := fun x => fl1P l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ζ x) (deriv ζ x) (ξ x) (deriv ξ x)
  let B0 : ℝ → ℝ := fun x => flP l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (z 1 x) (deriv (z 1) x) (z 2 x) (deriv (z 2) x) (z 3 x) (z 4 x) (z 5 x) ((nF N κ z) x) (deriv (nF N κ z) x) ((nF M μ z) x) (deriv (nF M μ z) x) (ζ x) (ξ x)
  have hB : ∀ x ∈ uIcc x0 x1, HasDerivAt B0 (B1 x) x := by
    intro x hx
    rw [huI] at hx
    have hi : HasDerivAt (fun x => (z 0 x)⁻¹) (-((z 0 x)⁻¹ * (z 0 x)⁻¹ * deriv (z 0) x)) x :=
      (((jz 0).1 x).inv (G.L0 x hx)).congr_deriv (by ring)
    have hj : HasDerivAt (fun x => (z 1 x)⁻¹) (-((z 1 x)⁻¹ * (z 1 x)⁻¹ * deriv (z 1) x)) x :=
      (((jz 1).1 x).inv (G.r0 x hx)).congr_deriv (by ring)
    exact flux_deriv l (1 / (4 * l ^ 2)) x (L := (fun x => (z 0 x))) (L1 := (fun x => (deriv (z 0) x))) (PL := (fun x => (z 3 x))) (PL1 := (fun x => (deriv (z 3) x))) (PW := (fun x => (z 5 x))) (PW1 := (fun x => (deriv (z 5) x))) (Pr := (fun x => (z 4 x))) (Pr1 := (fun x => (deriv (z 4) x))) (W := (fun x => (z 2 x))) (W1 := (fun x => (deriv (z 2) x))) (W2 := (fun x => (deriv (deriv (z 2)) x))) (i := (fun x => (z 0 x)⁻¹)) (j := (fun x => (z 1 x)⁻¹)) (m := (fun x => ((nF M μ z) x))) (m1 := (fun x => (deriv (nF M μ z) x))) (m2 := (fun x => (deriv (deriv (nF M μ z)) x))) (n := (fun x => ((nF N κ z) x))) (n1 := (fun x => (deriv (nF N κ z) x))) (n2 := (fun x => (deriv (deriv (nF N κ z)) x))) (r := (fun x => (z 1 x))) (r1 := (fun x => (deriv (z 1) x))) (r2 := (fun x => (deriv (deriv (z 1)) x))) (y := (fun x => (ξ x))) (y1 := (fun x => (deriv ξ x))) (z := (fun x => (ζ x))) (z1 := (fun x => (deriv ζ x)))
      hi hj ((jz 0).1 x) ((jz 1).1 x) ((jz 1).2.1 x) ((jz 2).1 x) ((jz 2).2.1 x) ((jz 3).1 x) ((jz 4).1 x) ((jz 5).1 x) (jn.1 x) (jn.2.1 x) (jm.1 x) (jm.2.1 x) (jζ.1 x) (jξ.1 x)
  have k0 : ∀ k, ContinuousOn (z k) (Icc x0 x1) := fun k => (jz k).2.2.1.continuousOn
  have k1 : ∀ k, ContinuousOn (deriv (z k)) (Icc x0 x1) := fun k => (jz k).2.2.2.1.continuousOn
  have k2 : ∀ k, ContinuousOn (deriv (deriv (z k))) (Icc x0 x1) := fun k => (jz k).2.2.2.2.1.continuousOn
  have ci := (k0 0).inv₀ G.L0
  have cj := (k0 1).inv₀ G.r0
  have n0 : ContinuousOn (nF N κ z) (Icc x0 x1) := jn.2.2.1.continuousOn
  have n1 : ContinuousOn (deriv (nF N κ z)) (Icc x0 x1) := jn.2.2.2.1.continuousOn
  have n2 : ContinuousOn (deriv (deriv (nF N κ z))) (Icc x0 x1) := jn.2.2.2.2.1.continuousOn
  have m0 : ContinuousOn (nF M μ z) (Icc x0 x1) := jm.2.2.1.continuousOn
  have m1 : ContinuousOn (deriv (nF M μ z)) (Icc x0 x1) := jm.2.2.2.1.continuousOn
  have m2 : ContinuousOn (deriv (deriv (nF M μ z))) (Icc x0 x1) := jm.2.2.2.2.1.continuousOn
  have z0 : ContinuousOn ζ (Icc x0 x1) := jζ.2.2.1.continuousOn
  have z1 : ContinuousOn (deriv ζ) (Icc x0 x1) := jζ.2.2.2.1.continuousOn
  have y0 : ContinuousOn ξ (Icc x0 x1) := jξ.2.2.1.continuousOn
  have y1 : ContinuousOn (deriv ξ) (Icc x0 x1) := jξ.2.2.2.1.continuousOn
  have cB : ContinuousOn B1 (Icc x0 x1) := flux1_cont l (1 / (4 * l ^ 2)) ci cj (k0 0) (k1 0) (k0 1) (k1 1) (k2 1) (k0 2) (k1 2) (k2 2) (k0 3) (k1 3) (k0 4) (k1 4) (k0 5) (k1 5) n0 n1 n2 m0 m1 m2 z0 z1 y0 y1
  have iB : IntervalIntegrable B1 volume x0 x1 := ContinuousOn.intervalIntegrable (by rw [huI]; exact cB)
  have hpt : ∀ x ∈ Icc x0 x1,
      ((cG l N κ ζ z 0 x * cG l M μ ξ z 3 x - cG l N κ ζ z 3 x * cG l M μ ξ z 0 x)
        + (cG l N κ ζ z 1 x * cG l M μ ξ z 4 x - cG l N κ ζ z 4 x * cG l M μ ξ z 1 x)
        + (cG l N κ ζ z 2 x * cG l M μ ξ z 5 x - cG l N κ ζ z 5 x * cG l M μ ξ z 2 x)) = T x + B1 x := by
    intro x hx
    have hL0 := G.L0 x hx
    have hr0 := G.r0 x hx
    have h := bracket_alg l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ζ x) (deriv ζ x) (ξ x) (deriv ξ x)
      (mul_inv_cancel₀ hL0) (mul_inv_cancel₀ hr0) (by field_simp)
    rw [← Hd_dP, ← Kd_dP] at h
    rw [hT x hx]
    show ((gL l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) + κ x * Hd l z x) * (gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x))
        - (gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)) * (gL l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x) + μ x * Hd l z x))
      + ((gR l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)) * (gB l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x)) - (gB l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)) * (gR l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x)))
      + ((gW l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)) * (gC l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x)) - (gC l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)) * (gW l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x)))
      = _ + (κ x * Hd l z x * (gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ξ x) (deriv ξ x)) - μ x * Hd l z x * (gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x)))
        + fl1P l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) ((nF M μ z) x) (deriv (nF M μ z) x) (deriv (deriv (nF M μ z)) x) (ζ x) (deriv ζ x) (ξ x) (deriv ξ x)
    linear_combination h
  have hzero : ∫ x in x0..x1, B1 x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB iB]
    have a1 : nF N κ z x1 = 0 := by unfold nF; rw [eN.2, eκ.2]; ring
    have a0 : nF N κ z x0 = 0 := by unfold nF; rw [eN.1, eκ.1]; ring
    have b1 : nF M μ z x1 = 0 := by unfold nF; rw [eM.2, eμ.2]; ring
    have b0 : nF M μ z x0 = 0 := by unfold nF; rw [eM.1, eμ.1]; ring
    show flP l (1 / (4 * l ^ 2)) (z 0 x1)⁻¹ (z 1 x1)⁻¹ (z 0 x1) (z 1 x1) (deriv (z 1) x1) (z 2 x1) (deriv (z 2) x1) (z 3 x1) (z 4 x1) (z 5 x1) ((nF N κ z) x1) (deriv (nF N κ z) x1) ((nF M μ z) x1) (deriv (nF M μ z) x1) (ζ x1) (ξ x1)
      - flP l (1 / (4 * l ^ 2)) (z 0 x0)⁻¹ (z 1 x0)⁻¹ (z 0 x0) (z 1 x0) (deriv (z 1) x0) (z 2 x0) (deriv (z 2) x0) (z 3 x0) (z 4 x0) (z 5 x0) ((nF N κ z) x0) (deriv (nF N κ z) x0) ((nF M μ z) x0) (deriv (nF M μ z) x0) (ζ x0) (ξ x0) = 0
    rw [a1, a0, b1, b0, eζ.1, eζ.2, eξ.1, eξ.2]
    unfold flP
    ring
  have cS : ContinuousOn (fun x => ((cG l N κ ζ z 0 x * cG l M μ ξ z 3 x - cG l N κ ζ z 3 x * cG l M μ ξ z 0 x)
        + (cG l N κ ζ z 1 x * cG l M μ ξ z 4 x - cG l N κ ζ z 4 x * cG l M μ ξ z 1 x)
        + (cG l N κ ζ z 2 x * cG l M μ ξ z 5 x - cG l N κ ζ z 5 x * cG l M μ ξ z 2 x))) (Icc x0 x1) := by
    have a := cG_cont l G hN hκ hζ
    have b := cG_cont l G hM hμ hξ
    exact ((((a 0).mul (b 3)).sub ((a 3).mul (b 0))).add (((a 1).mul (b 4)).sub ((a 4).mul (b 1)))).add
      (((a 2).mul (b 5)).sub ((a 5).mul (b 2)))
  have iT : IntervalIntegrable T volume x0 x1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huI]
    refine (cS.sub cB).congr fun x hx => ?_
    have := hpt x hx
    show T x = _ - B1 x
    linarith
  unfold pb
  rw [intervalIntegral.integral_congr (g := fun x => T x + B1 x) fun x hx => hpt x (by rwa [huI] at hx),
    intervalIntegral.integral_add iT iB, hzero, add_zero]

theorem nF_zero (N : ℝ → ℝ) (z : Fld) : nF N (fun _ => 0) z = N := by
  funext x; unfold nF; ring

theorem C3_zero : C3 (fun _ => (0 : ℝ)) := contDiff_const

/-- 種類：定理（重）。拘束の代数は閉じる（Dirac の代数の球対称版）。
    g, h が汎関数 ∫(NH + ζH_x)、∫(MH + ξH_x) の微分なら、
    {·,·} = ∫((ζM′ − ξN′)H + (ζξ′ − ξζ′ + (NM′ − MN′)/Λ²)H_x)dx。
    仮定：ℓ ≠ 0、場は `Good`、重みは C³ 級で区間の端で 0 -/
theorem dirac_algebra {l : ℝ} (hl : l ≠ 0) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z)
    {N ζ M ξ : ℝ → ℝ} (hN : C3 N) (hζ : C3 ζ) (hM : C3 M) (hξ : C3 ξ) (eN : N x0 = 0 ∧ N x1 = 0)
    (eζ : ζ x0 = 0 ∧ ζ x1 = 0) (eM : M x0 = 0 ∧ M x1 = 0) (eξ : ξ x0 = 0 ∧ ξ x1 = 0) {g h : Fld}
    (hg : IsGrad x0 x1 (Con l x0 x1 N (fun _ => 0) ζ) z g) (hh : IsGrad x0 x1 (Con l x0 x1 M (fun _ => 0) ξ) z h) :
    pb x0 x1 g h = ∫ x in x0..x1, ((ζ x * deriv M x - ξ x * deriv N x) * Hd l z x
      + (ζ x * deriv ξ x - ξ x * deriv ζ x + (N x * deriv M x - M x * deriv N x) / z 0 x ^ 2) * Kd z x) := by
  rw [pb_congr h01 hg (con_grad l h01 G hN C3_zero hζ) hh (con_grad l h01 G hM C3_zero hξ)]
  refine pb_cG hl h01 G hN C3_zero hζ hM C3_zero hξ eN ⟨rfl, rfl⟩ eζ eM ⟨rfl, rfl⟩ eξ fun x _ => ?_
  rw [nF_zero, nF_zero]
  beta_reduce
  ring

/-- 密度を重みにした拘束 T_s[N] = ∫N(ΛH + sH_x)/2 dx（s = ±1、定義） -/
noncomputable def Tch (l x0 x1 s : ℝ) (N : ℝ → ℝ) : Fld → ℝ :=
  Con l x0 x1 (fun _ => 0) (fun x => N x / 2) (fun x => s * N x / 2)

theorem Tch_eq (l x0 x1 s : ℝ) (N : ℝ → ℝ) (z : Fld) :
    Tch l x0 x1 s N z = ∫ x in x0..x1, N x * ((z 0 x * Hd l z x + s * Kd z x) / 2) := by
  unfold Tch Con
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce
  ring

theorem cG3 (l : ℝ) (N κ ζ : ℝ → ℝ) (z : Fld) (x : ℝ) : cG l N κ ζ z 3 x
    = nF N κ z x * (z 0 x * z 3 x * ((z 1 x)⁻¹ * (z 1 x)⁻¹) - z 4 x * (z 1 x)⁻¹)
      + deriv ζ x * z 0 x + ζ x * deriv (z 0) x := by
  show gA l (1 / (4 * l ^ 2)) (z 0 x)⁻¹ (z 1 x)⁻¹ (z 0 x) (deriv (z 0) x) (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 2 x) (deriv (z 2) x) (deriv (deriv (z 2)) x) (z 3 x) (deriv (z 3) x) (z 4 x) (deriv (z 4) x) (z 5 x) (deriv (z 5) x) ((nF N κ z) x) (deriv (nF N κ z) x) (deriv (deriv (nF N κ z)) x) (ζ x) (deriv ζ x) = _
  unfold gA
  ring

/-- 計算（重）：T_s と T_s′ の括弧 -/
theorem chiral_general {l : ℝ} (hl : l ≠ 0) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z) (s s' : ℝ)
    {N M : ℝ → ℝ} (hN : C3 N) (hM : C3 M) (eN : N x0 = 0 ∧ N x1 = 0) (eM : M x0 = 0 ∧ M x1 = 0) {g h : Fld}
    (hg : IsGrad x0 x1 (Tch l x0 x1 s N) z g) (hh : IsGrad x0 x1 (Tch l x0 x1 s' M) z h) :
    pb x0 x1 g h = ∫ x in x0..x1, (N x * deriv M x - M x * deriv N x)
      * (((s + s') * (z 0 x * Hd l z x) + (1 + s * s') * Kd z x) / 4) := by
  have k2 : ∀ {f : ℝ → ℝ}, C3 f → C3 (fun x => f x / 2) := fun hf => hf.div_const 2
  have ks : ∀ (a : ℝ) {f : ℝ → ℝ}, C3 f → C3 (fun x => a * f x / 2) := fun a f hf =>
    (contDiff_const.mul hf).div_const 2
  have e2 : ∀ {f : ℝ → ℝ}, (f x0 = 0 ∧ f x1 = 0) → ((fun x => f x / 2) x0 = 0 ∧ (fun x => f x / 2) x1 = 0) :=
    fun hf => ⟨by beta_reduce; rw [hf.1, zero_div], by beta_reduce; rw [hf.2, zero_div]⟩
  have es : ∀ (a : ℝ) {f : ℝ → ℝ}, (f x0 = 0 ∧ f x1 = 0) →
      ((fun x => a * f x / 2) x0 = 0 ∧ (fun x => a * f x / 2) x1 = 0) := fun a f hf =>
    ⟨by beta_reduce; rw [hf.1, mul_zero, zero_div], by beta_reduce; rw [hf.2, mul_zero, zero_div]⟩
  unfold Tch at hg hh
  rw [pb_congr h01 hg (con_grad l h01 G C3_zero (k2 hN) (ks s hN)) hh
    (con_grad l h01 G C3_zero (k2 hM) (ks s' hM))]
  refine pb_cG hl h01 G C3_zero (k2 hN) (ks s hN) C3_zero (k2 hM) (ks s' hM) ⟨rfl, rfl⟩ (e2 eN) (es s eN)
    ⟨rfl, rfl⟩ (e2 eM) (es s' eM) fun x hx => ?_
  have hi : z 0 x * (z 0 x)⁻¹ = 1 := mul_inv_cancel₀ (G.L0 x hx)
  have dz := (jets (G.smooth 0)).1 x
  have dn : ∀ {f : ℝ → ℝ}, C3 f → deriv (nF (fun _ => 0) (fun x => f x / 2) z) x
      = deriv f x / 2 * z 0 x + f x / 2 * deriv (z 0) x := fun {f} hf => by
    have h := (hasDerivAt_const x (0 : ℝ)).add ((((jets hf).1 x).div_const 2).mul dz)
    have h' : HasDerivAt (nF (fun _ => 0) (fun x => f x / 2) z)
      (0 + (deriv f x / 2 * z 0 x + f x / 2 * deriv (z 0) x)) x := h
    rw [h'.deriv, zero_add]
  have ds : ∀ (a : ℝ) {f : ℝ → ℝ}, C3 f → deriv (fun x => a * f x / 2) x = a * deriv f x / 2 := fun a f hf =>
    ((((jets hf).1 x).const_mul a).div_const 2).deriv
  have nv : ∀ f : ℝ → ℝ, nF (fun _ => 0) (fun x => f x / 2) z x = f x / 2 * z 0 x := fun f => by
    unfold nF; ring
  rw [cG3, cG3, dn hN, dn hM, ds s hN, ds s' hM, nv N, nv M]
  beta_reduce
  generalize (z 0 x)⁻¹ = i at hi ⊢
  linear_combination (-((N x * deriv M x - M x * deriv N x) / 4 * Kd z x * (z 0 x * i + 1))) * hi

/-- 種類：定理（重）。T_± は互いに可換な二組に分かれる：{T_s[N], T_s[M]} = s·T_s[NM′ − MN′]、
    {T_s[N], T_{−s}[M]} = 0（s = ±1）。仮定：ℓ ≠ 0、場は `Good`、重みは C³ 級で区間の端で 0 -/
theorem chiral_algebra {l : ℝ} (hl : l ≠ 0) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z) {s : ℝ}
    (hs : s ^ 2 = 1) {N M : ℝ → ℝ} (hN : C3 N) (hM : C3 M) (eN : N x0 = 0 ∧ N x1 = 0)
    (eM : M x0 = 0 ∧ M x1 = 0) {g h h' : Fld} (hg : IsGrad x0 x1 (Tch l x0 x1 s N) z g)
    (hh : IsGrad x0 x1 (Tch l x0 x1 s M) z h) (hh' : IsGrad x0 x1 (Tch l x0 x1 (-s) M) z h') :
    pb x0 x1 g h = s * Tch l x0 x1 s (fun x => N x * deriv M x - M x * deriv N x) z ∧ pb x0 x1 g h' = 0 := by
  constructor
  · rw [chiral_general hl h01 G s s hN hM eN eM hg hh, Tch_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    linear_combination (-((N x * deriv M x - M x * deriv N x) * Kd z x / 4)) * hs
  · rw [chiral_general hl h01 G s (-s) hN hM eN eM hg hh']
    have e : ∀ x, (N x * deriv M x - M x * deriv N x)
        * (((s + -s) * (z 0 x * Hd l z x) + (1 + s * -s) * Kd z x) / 4) = 0 := fun x => by
      linear_combination (-((N x * deriv M x - M x * deriv N x) * Kd z x / 4)) * hs
    simp only [e]
    exact intervalIntegral.integral_zero

/-- 種類：定理。T_s の汎関数は微分できる（括弧の仮定は空でない） -/
theorem Tch_grad (l : ℝ) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z) (s : ℝ) {N : ℝ → ℝ} (hN : C3 N) :
    ∃ g, IsGrad x0 x1 (Tch l x0 x1 s N) z g :=
  ⟨_, con_grad l h01 G C3_zero (hN.div_const 2) ((contDiff_const.mul hN).div_const 2)⟩

/-! ### 質量の形と、光の方向の広がり -/

/-- 質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²)（定義） -/
noncomputable def mF (z : Fld) : ℝ → ℝ := CFT.XV12XV13XV15Bridges.massFunction (z 1) (deriv (z 1)) (z 0) (z 3)

/-- 質量の形の式 M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_WW′（定義） -/
def MassEq (l : ℝ) (z : Fld) (x : ℝ) : Prop :=
  deriv (mF z) x = deriv (z 1) x / z 0 x * matterHamiltonianJet (z 1 x) (z 0 x) (z 5 x) (z 2 x) (deriv (z 2) x) l
    + z 3 x / (z 1 x * z 0 x) * (z 5 x * deriv (z 2) x)

/-- 種類：定理。質量の形の式 ⇔ (r′/Λ)H + (P_Λ/(rΛ))H_x = 0。r′ ≠ 0 なら {H = 0, H_x = 0} ⇔ {質量の式, H_x = 0}、
    P_Λ ≠ 0 なら {H = 0, H_x = 0} ⇔ {質量の式, H = 0}。微分は実際の微分 -/
theorem mass_form (l : ℝ) {x0 x1 : ℝ} {z : Fld} (G : Good x0 x1 z) {x : ℝ} (hx : x ∈ Icc x0 x1) :
    (MassEq l z x ↔ deriv (z 1) x / z 0 x * Hd l z x + z 3 x / (z 1 x * z 0 x) * Kd z x = 0) ∧
    (deriv (z 1) x ≠ 0 → ((Hd l z x = 0 ∧ Kd z x = 0) ↔ (MassEq l z x ∧ Kd z x = 0))) ∧
    (z 3 x ≠ 0 → ((Hd l z x = 0 ∧ Kd z x = 0) ↔ (MassEq l z x ∧ Hd l z x = 0))) := by
  have hL := G.L0 x hx
  have hr := G.r0 x hx
  have jz := fun k => jets (G.smooth k)
  have hM : deriv (mF z) x = massDerivJet (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 0 x) (deriv (z 0) x)
      (z 3 x) (deriv (z 3) x) :=
    (CFT.XV12XV13XV15Bridges.xv12_hasDerivAt_massFunction (z 1) (deriv (z 1)) (deriv (deriv (z 1))) (z 0)
      (deriv (z 0)) (z 3) (deriv (z 3)) x hr hL ((jz 1).1 x) ((jz 1).2.1 x) ((jz 0).1 x) ((jz 3).1 x)).deriv
  have k1 := xv12_explicit_matter_mass_eq_iff_combination (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 0 x)
    (deriv (z 0) x) (z 3 x) (deriv (z 3) x) (z 4 x) (z 5 x) (z 2 x) (deriv (z 2) x) l hr hL
  have key : MassEq l z x ↔
      deriv (z 1) x / z 0 x * Hd l z x + z 3 x / (z 1 x * z 0 x) * Kd z x = 0 := by
    unfold MassEq
    rw [hM]
    exact k1
  refine ⟨key, fun h1 => ?_, fun h3 => ?_⟩
  · rw [key]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by rw [a, b]; ring, b⟩
    · rintro ⟨a, b⟩
      rw [b, mul_zero, add_zero] at a
      exact ⟨(mul_eq_zero.1 a).resolve_left (div_ne_zero h1 hL), b⟩
  · rw [key]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by rw [a, b]; ring, a⟩
    · rintro ⟨a, b⟩
      rw [b, mul_zero, zero_add] at a
      exact ⟨b, (mul_eq_zero.1 a).resolve_left (div_ne_zero h3 (mul_ne_zero hr hL))⟩

/-- 光の方向の広がり p_s = P_Λ/r + s r′/Λ（s = ±1、定義） -/
noncomputable def pn (s : ℝ) (z : Fld) (x : ℝ) : ℝ := z 3 x / z 1 x + s * (deriv (z 1) x / z 0 x)

/-- 種類：定理。質量は積 M = (r/2)(1 + p₊p₋)。拘束の結合 H ± H_x/Λ は、片方の p だけを含む Riccati の形の恒等式：
    H + sH_x/Λ = −s r p_{−s}′ − P_r p_{−s} + (Λ/2)(p_{−s}² − 1 + ℓ²(1 − W²)²/r²) + (P_W + 2sℓ²W′)²/(4ℓ²Λ)（s = ±1） -/
theorem riccati_form {l : ℝ} (hl : l ≠ 0) {x0 x1 : ℝ} {z : Fld} (G : Good x0 x1 z) {x : ℝ} (hx : x ∈ Icc x0 x1)
    {s : ℝ} (hs : s ^ 2 = 1) :
    mF z x = z 1 x / 2 * (1 + pn 1 z x * pn (-1) z x) ∧
    Hd l z x + s * Kd z x / z 0 x = -s * z 1 x * deriv (pn (-s) z) x - z 4 x * pn (-s) z x
      + z 0 x / 2 * (pn (-s) z x ^ 2 - 1 + l ^ 2 * (1 - z 2 x ^ 2) ^ 2 / z 1 x ^ 2)
      + (z 5 x + 2 * s * l ^ 2 * deriv (z 2) x) ^ 2 / (4 * l ^ 2 * z 0 x) := by
  have hL := G.L0 x hx
  have hr := G.r0 x hx
  have jz := fun k => jets (G.smooth k)
  constructor
  · unfold mF CFT.XV12XV13XV15Bridges.massFunction pn
    field_simp
    ring
  · have hd : HasDerivAt (pn (-s) z)
        ((deriv (z 3) x * z 1 x - z 3 x * deriv (z 1) x) / z 1 x ^ 2
          + -s * ((deriv (deriv (z 1)) x * z 0 x - deriv (z 1) x * deriv (z 0) x) / z 0 x ^ 2)) x :=
      (((jz 3).1 x).div ((jz 1).1 x) hr).add ((((jz 1).2.1 x).div ((jz 0).1 x) hL).const_mul (-s))
    rw [hd.deriv]
    unfold pn Hd Kd gravHamiltonianJet matterHamiltonianJet momentumConstraintJet
    generalize deriv (deriv (z 1)) x = r2
    generalize deriv (z 1) x = r1
    generalize deriv (z 0) x = L1
    generalize deriv (z 3) x = q1
    generalize deriv (z 2) x = w1
    generalize z 0 x = L at *
    generalize z 1 x = r at *
    have hs' : s * s = 1 := by rw [← pow_two]; exact hs
    have e : (-s * (r1 / L)) ^ 2 = (r1 / L) ^ 2 := by linear_combination (r1 / L) ^ 2 * hs
    have e2 : (z 5 x + 2 * s * l ^ 2 * w1) ^ 2 = z 5 x ^ 2 + 4 * s * l ^ 2 * w1 * z 5 x + 4 * l ^ 4 * w1 ^ 2 := by
      linear_combination (4 * l ^ 4 * w1 ^ 2) * hs
    have e3 : -s * r * ((q1 * r - z 3 x * r1) / r ^ 2 + -s * ((r2 * L - r1 * L1) / L ^ 2))
        = -s * r * ((q1 * r - z 3 x * r1) / r ^ 2) + r * ((r2 * L - r1 * L1) / L ^ 2) := by
      linear_combination (r * ((r2 * L - r1 * L1) / L ^ 2)) * hs
    have e4 : (z 3 x / r + -s * (r1 / L)) ^ 2 = z 3 x ^ 2 / r ^ 2 - 2 * s * (z 3 x / r) * (r1 / L) + (r1 / L) ^ 2 := by
      linear_combination (r1 / L) ^ 2 * hs
    rw [e2, e3, e4]
    field_simp
    ring

/-! ### 例：首と帽子 -/

/-- 首 Λ = 1、r = ℓ、W = 0、運動量 0（定義） -/
def neckZ (l : ℝ) : Fld := fun k _ => ![1, l, 0, 0, 0, 0] k

/-- 帽子の一番大きいとき（η = 0）：Λ = ℓ、r = ℓ sin x、W = cos x、運動量 0（定義） -/
noncomputable def capZ (l : ℝ) : Fld := fun k x => ![l, l * Real.sin x, Real.cos x, 0, 0, 0] k

/-- 種類：例。首は条件をみたし、拘束 H = H_x = 0 の解 -/
theorem neck_example {l : ℝ} (hl : 0 < l) (x0 x1 : ℝ) :
    Good x0 x1 (neckZ l) ∧ ∀ x, Hd l (neckZ l) x = 0 ∧ Kd (neckZ l) x = 0 := by
  have hl' := hl.ne'
  have d : ∀ k, deriv (neckZ l k) = fun _ => 0 := fun k => funext fun x => deriv_const x _
  refine ⟨⟨fun k => contDiff_const, fun x _ => ?_, fun x _ => hl'⟩, fun x => ⟨?_, ?_⟩⟩
  · show (1 : ℝ) ≠ 0
    exact one_ne_zero
  · unfold Hd
    simp only [d, deriv_const]
    show gravHamiltonianJet l 0 0 1 0 0 0 + matterHamiltonianJet l 1 0 0 0 l = 0
    unfold gravHamiltonianJet matterHamiltonianJet
    field_simp
    ring
  · unfold Kd
    simp only [d]
    show momentumConstraintJet 0 1 0 0 0 0 = 0
    unfold momentumConstraintJet
    ring

/-- 種類：例。帽子（極を除いた区間、0 < x₀、x₁ < π）は条件をみたし、拘束 H = H_x = 0 の解 -/
theorem cap_example {l : ℝ} (hl : 0 < l) {x0 x1 : ℝ} (h0 : 0 < x0) (h1 : x1 < Real.pi) :
    Good x0 x1 (capZ l) ∧ ∀ x ∈ Icc x0 x1, Hd l (capZ l) x = 0 ∧ Kd (capZ l) x = 0 := by
  have hl' := hl.ne'
  have hsin : ∀ x ∈ Icc x0 x1, Real.sin x ≠ 0 := fun x hx =>
    (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le h0 hx.1) (lt_of_le_of_lt hx.2 h1)).ne'
  have a0 : deriv (capZ l 0) = fun _ => 0 := funext fun x => deriv_const x _
  have a3 : deriv (capZ l 3) = fun _ => 0 := funext fun x => deriv_const x _
  have a1 : deriv (capZ l 1) = fun x => l * Real.cos x := funext fun x => ((Real.hasDerivAt_sin x).const_mul l).deriv
  have a11 : deriv (fun x => l * Real.cos x) = fun x => l * -Real.sin x :=
    funext fun x => ((Real.hasDerivAt_cos x).const_mul l).deriv
  have a2 : deriv (capZ l 2) = fun x => -Real.sin x := funext fun x => (Real.hasDerivAt_cos x).deriv
  refine ⟨⟨fun k => ?_, fun x _ => hl', fun x hx => mul_ne_zero hl' (hsin x hx)⟩, fun x hx => ⟨?_, ?_⟩⟩
  · fin_cases k
    · exact contDiff_const
    · exact contDiff_const.mul Real.contDiff_sin
    · exact Real.contDiff_cos
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  · unfold Hd
    simp only [a0, a1, a11, a2]
    show gravHamiltonianJet (l * Real.sin x) (l * Real.cos x) (l * -Real.sin x) l 0 0 0
      + matterHamiltonianJet (l * Real.sin x) l 0 (Real.cos x) (-Real.sin x) l = 0
    have hs := hsin x hx
    have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linear_combination Real.sin_sq_add_cos_sq x
    unfold gravHamiltonianJet matterHamiltonianJet
    rw [show (1 - Real.cos x ^ 2) = Real.sin x ^ 2 by rw [hc]; ring, show (l * Real.cos x) ^ 2 = l ^ 2 * (1 - Real.sin x ^ 2) by
      rw [mul_pow, hc]]
    field_simp
    ring
  · unfold Kd
    simp only [a1, a2, a3]
    show momentumConstraintJet (l * Real.cos x) l 0 0 0 (-Real.sin x) = 0
    unfold momentumConstraintJet
    ring

/-! ### 作用の側の拘束とのつながり、重みの変分、質量の式だけでは足りないこと -/

/-- 時刻 t の切り口の場の組 (A, R, W, P_A, P_R, P_W)。運動量は作用から出した式（定義） -/
noncomputable def slc (l : ℝ) (N A b R W : ℝ × ℝ → ℝ) (t : ℝ) : Fld := fun k x =>
  ![A (t, x), R (t, x), W (t, x), fA N b R (t, x), fR N A b R (t, x), fW l N A b W (t, x)] k

/-- 種類：定理。作用から出した拘束 cH, cX は、切り口の場についての拘束 H, H_x と同じ。
    仮定：N, A, b, R は開集合 U の上で C² 級、W は C¹ 級、点 (t, x) ∈ U で N ≠ 0 -/
theorem slice_constraints {U : Set (ℝ × ℝ)} (hU : IsOpen U) (l : ℝ) {N A b R W : ℝ × ℝ → ℝ}
    (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U) (hb : ContDiffOn ℝ 2 b U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 1 W U) {t x : ℝ} (hp : ((t, x) : ℝ × ℝ) ∈ U) (hN0 : N (t, x) ≠ 0) :
    Hd l (slc l N A b R W t) x = cH l N A b R W (t, x) ∧ Kd (slc l N A b R W t) x = cX l N A b R W (t, x) := by
  have e1 : ∀ {f : ℝ × ℝ → ℝ} {y : ℝ}, DifferentiableAt ℝ f (t, y) →
      deriv (fun s => f (t, s)) y = CFT.DAlembert.pC f (t, y) := fun hf => (CFT.ReducedAction.line_pC hf).deriv
  have dN := CFT.ReducedAction.diff_of_C2 hU hN hp
  have dA := CFT.ReducedAction.diff_of_C2 hU hA hp
  have db := CFT.ReducedAction.diff_of_C2 hU hb hp
  have dR := CFT.ReducedAction.diff_of_C2 hU hR hp
  have dW := CFT.ReducedAction.diff_of_C1 hU hW hp
  have dRt := CFT.ReducedAction.diff_of_C1 hU (CFT.ReducedAction.pE_C1 hU hR) hp
  have dRx := CFT.ReducedAction.diff_of_C1 hU (CFT.ReducedAction.pC_C1 hU hR) hp
  have dP : DifferentiableAt ℝ (fA N b R) (t, x) := by
    have h : DifferentiableAt ℝ
        (fun q => -(R q * (CFT.DAlembert.pE R q - b q * CFT.DAlembert.pC R q)) * (N q)⁻¹) (t, x) :=
      ((dR.mul (dRt.sub (db.mul dRx))).neg).mul (dN.inv hN0)
    exact h
  have a2 : deriv (deriv fun s => R (t, s)) x = CFT.DAlembert.pC (CFT.DAlembert.pC R) (t, x) := by
    have hc : Continuous fun s : ℝ => ((t, s) : ℝ × ℝ) := continuous_const.prod_mk continuous_id
    have ev : deriv (fun s => R (t, s)) =ᶠ[𝓝 x] fun s => CFT.DAlembert.pC R (t, s) := by
      filter_upwards [(hU.preimage hc).mem_nhds hp] with s hs
      exact e1 (CFT.ReducedAction.diff_of_C2 hU hR hs)
    rw [ev.deriv_eq]
    exact e1 dRx
  constructor
  · show gravHamiltonianJet (R (t, x)) (deriv (fun s => R (t, s)) x) (deriv (deriv fun s => R (t, s)) x) (A (t, x))
        (deriv (fun s => A (t, s)) x) (fA N b R (t, x)) (fR N A b R (t, x))
      + matterHamiltonianJet (R (t, x)) (A (t, x)) (fW l N A b W (t, x)) (W (t, x)) (deriv (fun s => W (t, s)) x) l
      = cH l N A b R W (t, x)
    rw [a2, e1 dR, e1 dA, e1 dW]
    rfl
  · show momentumConstraintJet (deriv (fun s => R (t, s)) x) (A (t, x)) (deriv (fun s => fA N b R (t, s)) x)
        (fR N A b R (t, x)) (fW l N A b W (t, x)) (deriv (fun s => W (t, s)) x) = cX l N A b R W (t, x)
    rw [e1 dR, e1 dP, e1 dW]
    rfl

theorem Kd_cont {x0 x1 : ℝ} {z : Fld} (G : Good x0 x1 z) : ContinuousOn (Kd z) (Icc x0 x1) := by
  have jz := fun k => jets (G.smooth k)
  have k0 : ∀ k, ContinuousOn (z k) (Icc x0 x1) := fun k => (jz k).2.2.1.continuousOn
  have k1 : ∀ k, ContinuousOn (deriv (z k)) (Icc x0 x1) := fun k => (jz k).2.2.2.1.continuousOn
  have h : ContinuousOn (fun x => z 4 x * deriv (z 1) x - z 0 x * deriv (z 3) x + z 5 x * deriv (z 2) x)
      (Icc x0 x1) := (((k0 4).mul (k1 1)).sub ((k0 0).mul (k1 3))).add ((k0 5).mul (k1 2))
  exact h

/-- 種類：定理。場と運動量を固定して、C^∞ 級で台が区間の内部にあるすべての重み（ラプス N とシフト ζ）で
    ∫(NH + ζH_x)dx = 0 ⇔ 内部で H = 0 かつ H_x = 0 -/
theorem weights_iff (l : ℝ) {x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (G : Good x0 x1 z) :
    (∀ N ζ : ℝ → ℝ, ContDiff ℝ ∞ N → ContDiff ℝ ∞ ζ → tsupport N ⊆ Ioo x0 x1 → tsupport ζ ⊆ Ioo x0 x1 →
      Con l x0 x1 N (fun _ => 0) ζ z = 0) ↔ ∀ x ∈ Ioo x0 x1, Hd l z x = 0 ∧ Kd z x = 0 := by
  have ts : tsupport (fun _ : ℝ => (0 : ℝ)) ⊆ Ioo x0 x1 := by
    have h0 : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := by
      rw [tsupport_eq_empty_iff]; rfl
    rw [h0]
    exact empty_subset _
  constructor
  · intro h x hx
    constructor
    · refine fundamental1 h01 ((Hd_cont l G).mono Ioo_subset_Icc_self) (fun φ hφ hs => ?_) x hx
      rw [← h φ (fun _ => 0) hφ contDiff_const hs ts]
      unfold Con
      refine intervalIntegral.integral_congr fun y _ => ?_
      beta_reduce
      ring
    · refine fundamental1 h01 ((Kd_cont G).mono Ioo_subset_Icc_self) (fun φ hφ hs => ?_) x hx
      rw [← h (fun _ => 0) φ contDiff_const hφ ts hs]
      unfold Con
      refine intervalIntegral.integral_congr fun y _ => ?_
      beta_reduce
      ring
  · intro h N ζ _ _ _ _
    unfold Con
    rw [intervalIntegral.integral_of_le h01, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [(h x hx).1, (h x hx).2, mul_zero, mul_zero, add_zero]

/-- 円柱 Λ = 1、r = a、W = 0、運動量 0（定義） -/
def cylZ (a : ℝ) : Fld := fun k _ => ![1, a, 0, 0, 0, 0] k

/-- 種類：反例。円柱 r = a では、質量の式も H_x = 0 も成り立つが、H = (ℓ² − a²)/(2a²)。
    だから a² ≠ ℓ² なら H ≠ 0 で、質量の式（と H_x = 0）だけでは拘束の組にならない -/
theorem mass_not_enough (l : ℝ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    MassEq l (cylZ a) x ∧ Kd (cylZ a) x = 0 ∧ Hd l (cylZ a) x = (l ^ 2 - a ^ 2) / (2 * a ^ 2) := by
  have d : ∀ k, deriv (cylZ a k) = fun _ => 0 := fun k => funext fun x => deriv_const x _
  have G : Good x x (cylZ a) := ⟨fun k => contDiff_const, fun x _ => one_ne_zero, fun x _ => ha⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [(mass_form l G (x := x) ⟨le_rfl, le_rfl⟩).1, d 1]
    have h3 : cylZ a 3 x = 0 := rfl
    rw [h3]
    simp
  · unfold Kd
    simp only [d]
    show momentumConstraintJet 0 1 0 0 0 0 = 0
    unfold momentumConstraintJet
    ring
  · unfold Hd
    simp only [d, deriv_const]
    show gravHamiltonianJet a 0 0 1 0 0 0 + matterHamiltonianJet a 1 0 0 0 l = _
    unfold gravHamiltonianJet matterHamiltonianJet
    field_simp
    ring

/-! ### 見出し -/

/-- 種類：組立て定理（α-XV.12 の見出し）。球対称な EYM のうち、実の W 一つの磁気的な部分の全体、G = 1。
    (1) 4 次元の作用の密度は (sin θ/4π)(P·q̇ − N·H − N^x·H_x + 全微分)。運動量は 𝓛 の速度についての微分で、
        速度と 1 対 1。
    (2) 拘束の代数は閉じる：∫(NH + ζH_x) と ∫(MH + ξH_x) の Poisson 括弧は、また拘束の積分。
        汎関数の微分は存在して区間の内部で一つに決まり、括弧はその微分から計算する。
    (3) 質量の形：M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_WW′ ⇔ (r′/Λ)H + (P_Λ/(rΛ))H_x = 0。r′ ≠ 0 のところでは
        拘束の組 ⇔ 質量の式と H_x = 0、P_Λ ≠ 0 のところでは拘束の組 ⇔ 質量の式と H = 0。
    (4) x によらない場合は首の側の拘束の 2 倍に一致し、H_x は 0。
    (5) 作用から出した拘束は、切り口の場についての (2) の拘束と同じ式。場と運動量を固定して、
        C^∞ 級で台が区間の内部にあるすべての重み N, N^x で ∫(NH + N^xH_x) = 0 ⇔ 区間の内部で H = H_x = 0。
    (6) 質量の式と H_x = 0 だけでは H = 0 は出ない（円柱 r = a、a² ≠ ℓ² が反例。r′ = P_Λ = 0 のところ）。
    仮定：(1) は N, A, N^x, R が C² 級で N, A, R > 0（(5) の切り口の一致では W は C¹ 級、N ≠ 0。重みの同値は C³ 級の場。微分できない点の W では
    偏微分の既定値 0 が入るので、作用としての意味はない）、(2)(3) は C³ 級で Λ, r ≠ 0、(2) の重みは区間の端で 0。ℓ ≠ 0 -/
theorem xv12_headline {l : ℝ} (hl : l ≠ 0) :
    (∀ {U : Set (ℝ × ℝ)}, IsOpen U → ∀ {g : ℝ}, g ≠ 0 → l ^ 2 = 4 * Real.pi / g ^ 2 →
      ∀ {N A b R W : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 N U → ContDiffOn ℝ 2 A U → ContDiffOn ℝ 2 b U →
      ContDiffOn ℝ 2 R U → ∀ {p : ℝ × ℝ}, p ∈ U → 0 < N p → 0 < A p → 0 < R p → ∀ θ, 0 ≤ θ → θ ≤ Real.pi →
      CFT.ReducedAction.dens4s 1 g N A b R W p θ = Real.sin θ / (4 * Real.pi) *
        ((fA N b R p * CFT.DAlembert.pE A p + fR N A b R p * CFT.DAlembert.pE R p
            + fW l N A b W p * CFT.DAlembert.pE W p - N p * cH l N A b R W p - b p * cX l N A b R W p)
          + (CFT.DAlembert.pE (CFT.ReducedAction.flT N A b R) p / 4
            + (CFT.DAlembert.pC (CFT.ReducedAction.flX N A b R) p / 4
              - CFT.DAlembert.pC (fun q => b q * A q * fA N b R q
                  - N q * R q * CFT.DAlembert.pC R q / A q) p)))) ∧
    (∀ N A b R W Nx At Ax bx Rt Rx Wt Wx : ℝ,
      HasDerivAt (fun v => CFT.ReducedAction.LagR l N A b R W Nx v Ax bx Rt Rx Wt Wx / 4) (pA N b R Rt Rx) At ∧
      HasDerivAt (fun v => CFT.ReducedAction.LagR l N A b R W Nx At Ax bx v Rx Wt Wx / 4)
        (pR N A b R At Ax bx Rt Rx) Rt ∧
      HasDerivAt (fun v => CFT.ReducedAction.LagR l N A b R W Nx At Ax bx Rt Rx v Wx / 4) (pW l N A b Wt Wx) Wt) ∧
    (∀ {N A R : ℝ} (b Ax bx Rx Wx : ℝ), N ≠ 0 → A ≠ 0 → R ≠ 0 → ∀ P Q S : ℝ,
      ∃! v : ℝ × ℝ × ℝ, pA N b R v.2.1 Rx = P ∧ pR N A b R v.1 Ax bx v.2.1 Rx = Q ∧ pW l N A b v.2.2 Wx = S) ∧
    (∀ {x0 x1 : ℝ}, x0 ≤ x1 → ∀ {z : Fld}, Good x0 x1 z →
      (∀ {N ζ : ℝ → ℝ}, C3 N → C3 ζ → ∃ g, IsGrad x0 x1 (Con l x0 x1 N (fun _ => 0) ζ) z g) ∧
      (∀ {F : Fld → ℝ} {g g' : Fld}, IsGrad x0 x1 F z g → IsGrad x0 x1 F z g' → ∀ k, ∀ x ∈ Ioo x0 x1, g k x = g' k x) ∧
      (∀ {N ζ M ξ : ℝ → ℝ}, C3 N → C3 ζ → C3 M → C3 ξ → (N x0 = 0 ∧ N x1 = 0) → (ζ x0 = 0 ∧ ζ x1 = 0) →
        (M x0 = 0 ∧ M x1 = 0) → (ξ x0 = 0 ∧ ξ x1 = 0) → ∀ {g h : Fld},
        IsGrad x0 x1 (Con l x0 x1 N (fun _ => 0) ζ) z g → IsGrad x0 x1 (Con l x0 x1 M (fun _ => 0) ξ) z h →
        pb x0 x1 g h = ∫ x in x0..x1, ((ζ x * deriv M x - ξ x * deriv N x) * Hd l z x
          + (ζ x * deriv ξ x - ξ x * deriv ζ x + (N x * deriv M x - M x * deriv N x) / z 0 x ^ 2) * Kd z x)) ∧
      (∀ x ∈ Icc x0 x1,
        (MassEq l z x ↔ deriv (z 1) x / z 0 x * Hd l z x + z 3 x / (z 1 x * z 0 x) * Kd z x = 0) ∧
        (deriv (z 1) x ≠ 0 → ((Hd l z x = 0 ∧ Kd z x = 0) ↔ (MassEq l z x ∧ Kd z x = 0))) ∧
        (z 3 x ≠ 0 → ((Hd l z x = 0 ∧ Kd z x = 0) ↔ (MassEq l z x ∧ Hd l z x = 0))))) ∧
    (∀ r L PL Pr PW W : ℝ, r ≠ 0 → L ≠ 0 →
      (gravHamiltonianJet r 0 0 L 0 PL Pr + matterHamiltonianJet r L PW W 0 l
        = 2 * neckConstraintJet r L PL Pr PW W l) ∧ momentumConstraintJet 0 L 0 Pr PW 0 = 0) ∧
    (∀ {U : Set (ℝ × ℝ)}, IsOpen U → ∀ {N A b R W : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 N U → ContDiffOn ℝ 2 A U →
      ContDiffOn ℝ 2 b U → ContDiffOn ℝ 2 R U → ContDiffOn ℝ 1 W U → ∀ {t x : ℝ}, ((t, x) : ℝ × ℝ) ∈ U →
      N (t, x) ≠ 0 → Hd l (slc l N A b R W t) x = cH l N A b R W (t, x) ∧
        Kd (slc l N A b R W t) x = cX l N A b R W (t, x)) ∧
    (∀ {x0 x1 : ℝ}, x0 ≤ x1 → ∀ {z : Fld}, Good x0 x1 z →
      ((∀ N ζ : ℝ → ℝ, ContDiff ℝ ∞ N → ContDiff ℝ ∞ ζ → tsupport N ⊆ Ioo x0 x1 → tsupport ζ ⊆ Ioo x0 x1 →
        Con l x0 x1 N (fun _ => 0) ζ z = 0) ↔ ∀ x ∈ Ioo x0 x1, Hd l z x = 0 ∧ Kd z x = 0)) ∧
    (∀ {a : ℝ}, a ≠ 0 → ∀ x, MassEq l (cylZ a) x ∧ Kd (cylZ a) x = 0 ∧
      Hd l (cylZ a) x = (l ^ 2 - a ^ 2) / (2 * a ^ 2)) :=
  ⟨fun hU _ hg hlg _ _ _ _ W hN hA hb hR _ hp hN0 hA0 hR0 θ h0 h1 =>
      four_dim_canonical hU hg hl hlg W hN hA hb hR hp hN0 hA0 hR0 θ h0 h1,
    fun N A b R W Nx At Ax bx Rt Rx Wt Wx => momenta l N A b R W Nx At Ax bx Rt Rx Wt Wx,
    fun b Ax bx Rx Wx hN hA hR P Q S => legendre_invertible b Ax bx Rx Wx hl hN hA hR P Q S,
    fun h01 _ G => ⟨fun hN hζ => ⟨_, con_grad l h01 G hN C3_zero hζ⟩,
      fun hg hg' k => grad_unique h01 hg hg' k,
      fun hN hζ hM hξ eN eζ eM eξ _ _ hg hh => dirac_algebra hl h01 G hN hζ hM hξ eN eζ eM eξ hg hh,
      fun x hx => mass_form l G hx⟩,
    fun r L PL Pr PW W hr hL => xv12_x_independent_neck_match r L PL Pr PW W l hr hL hl,
    fun hU _ _ _ _ _ hN hA hb hR hW _ _ hp hN0 => slice_constraints hU l hN hA hb hR hW hp hN0,
    fun h01 _ G => weights_iff l h01 G, fun ha x => mass_not_enough l ha x⟩

end CFT.Canon
