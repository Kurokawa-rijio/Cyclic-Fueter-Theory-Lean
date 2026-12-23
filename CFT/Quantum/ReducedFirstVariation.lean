/-
  鍵 K1（IX.0）：実際の 4 次元の作用の第一変分 ⇔ α の五つの方程式。

  同期ゲージの計量 −dt² + A²dx² + R²dΩ₂² とゲージ場 W のまわりで、球対称な変分
    N = 1 + εn、A + εa、β = εb（シフト g_tx）、R + εr、W + εw
  を考える。n, a, b, r, w は長方形の内部に台をもつ滑らかな関数。
  1. 作用 S₄ = ∫√(−det g)(R₄/(16πG) − F²/(4g²)) dθdφdxdt を、変分した計量から計算した実際の 4 重積分とする。
     `dens4s_eq` と発散定理で S₄(ε) = (1/4G)(∫∫𝓛_ε dxdt + 境界の積分) となる（`shift_action`）。
  2. 変分は境界の近くで 0 なので、境界の積分は ε によらない（`bdS_const`）。
  3. 𝓛_ε は (ε, t, x) の C¹ 級の関数なので、ε の微分を積分の中に入れられる（`param_deriv`）。
  4. dS₄/dε|₀ = (1/4G)∫∫(n E_N + a E_A + b E_β + r E_R + w E_W) dxdt（`first_variation_action`）。
     残りの ∂_tΘ_t + ∂_xΘ_x は台が内部にあるので積分すると 0。
  5. E_N = AR²H、E_β = −2A²R²M、E_W = −8ℓ²e_P、E_A = −4R²e_KT − R²H、E_R = −4AR(e_Kx + e_KT) − 2AR H
     なので、変分法の基本補題から、すべての変分で dS₄/dε = 0 ⇔ α の五つの式 H = M = e_P = e_Kx = e_KT = 0
     （`first_variation_iff_alpha`）。
  α の五つの式は `CFT.S2.Hα` などと同じ式を、実際の偏微分で書いたもの。
  仮定：A, R, W は長方形を含む開集合の上で C² 級、A, R > 0、G, g, ℓ ≠ 0、ℓ² = 4πG/g²。
-/
import CFT.Quantum.ReducedActionShift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

namespace CFT.ReducedAction -- 球対称の縮約（第一変分）

open Real Set Filter Topology MeasureTheory CFT.DAlembert CFT.NeckIsometry
open scoped ContDiff

variable {U : Set (ℝ × ℝ)}

/-! ### ε の微分を積分の中に入れる -/

/-- 補題（重）：F(ε, p) が {0} × K の近くで C¹ 級なら、S ⊆ K の上の積分は ε で微分でき、
    微分は中に入る。仮定：K はコンパクト、S は可測 -/
theorem param_deriv {F : ℝ × (ℝ × ℝ) → ℝ} {V : Set (ℝ × (ℝ × ℝ))} (hV : IsOpen V) (hF : ContDiffOn ℝ 1 F V)
    {K S : Set (ℝ × ℝ)} (hK : IsCompact K) (hSK : S ⊆ K) (hS : MeasurableSet S)
    (h0 : ∀ p ∈ K, ((0, p) : ℝ × (ℝ × ℝ)) ∈ V) :
    HasDerivAt (fun ε : ℝ => ∫ p in S, F (ε, p)) (∫ p in S, fderiv ℝ F (0, p) (1, 0)) 0 := by
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ V := by
    rintro ⟨e, p⟩ ⟨he, hp⟩
    have he' : e = 0 := he
    subst he'
    exact h0 p hp
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hV hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  have hin : ∀ e ∈ Metric.closedBall (0 : ℝ) (δ / 2), ∀ p ∈ K, ((e, p) : ℝ × (ℝ × ℝ)) ∈ V := by
    intro e he p hp
    refine huv ⟨hball ?_, hKv hp⟩
    have h1 : dist e 0 ≤ δ / 2 := he
    show dist e 0 < δ
    linarith
  have hmeas : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hSK) hK.measure_lt_top).ne
  have hG : ContinuousOn (fun z => fderiv ℝ F z (1, 0)) V :=
    (hF.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := (isCompact_closedBall 0 (δ / 2)).prod hK
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hG.mono fun z hz => hin z.1 hz.1 z.2 hz.2)
  have hcurve : ∀ e : ℝ, ContinuousOn (fun p : ℝ × ℝ => ((e, p) : ℝ × (ℝ × ℝ))) K := fun e =>
    (continuous_const.prod_mk continuous_id).continuousOn
  have hcF : ∀ e ∈ Metric.closedBall (0 : ℝ) (δ / 2), ContinuousOn (fun p => F (e, p)) K := fun e he =>
    hF.continuousOn.comp (hcurve e) fun p hp => hin e he p hp
  have hcG : ContinuousOn (fun p => fderiv ℝ F (0, p) (1, 0)) K :=
    hG.comp (hcurve 0) fun p hp => h0 p hp
  have h00 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (δ / 2) := Metric.mem_closedBall_self (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := fun e p => F (e, p)) (F' := fun e p => fderiv ℝ F (e, p) (1, 0)) (bound := fun _ => C)
    (half_pos hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ)] with e he
    exact ((hcF e he).mono hSK).aestronglyMeasurable hS
  · exact ((hcF 0 h00).integrableOn_compact hK).mono_set hSK
  · exact (hcG.mono hSK).aestronglyMeasurable hS
  · filter_upwards [ae_restrict_mem hS] with p hp e he
    exact hC (e, p) ⟨Metric.ball_subset_closedBall he, hSK hp⟩
  · exact integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr hmeas))
  · filter_upwards [ae_restrict_mem hS] with p hp e he
    have hd : DifferentiableAt ℝ F (e, p) :=
      (hF.contDiffAt (hV.mem_nhds (hin e (Metric.ball_subset_closedBall he) p (hSK hp)))).differentiableAt le_rfl
    exact HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s : ℝ => ((s, p) : ℝ × (ℝ × ℝ))) e hd.hasFDerivAt
      ((hasDerivAt_id' e).prod (hasDerivAt_const e p))

/-! ### 変分法の基本補題（2 次元） -/

/-- 変分に使う関数（定義）：滑らかで、台の閉包が長方形の内部に入る -/
structure IsVar (t0 t1 x0 x1 : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : tsupport f ⊆ Ioo t0 t1 ×ˢ Ioo x0 x1

/-- 補題（軽）：0 は変分に使える -/
theorem isVar_zero (t0 t1 x0 x1 : ℝ) : IsVar t0 t1 x0 x1 (fun _ => 0) := by
  refine ⟨contDiff_const, ?_⟩
  have h : tsupport (fun _ : ℝ × ℝ => (0 : ℝ)) = ∅ := by
    rw [tsupport_eq_empty_iff]
    rfl
  rw [h]
  exact empty_subset _

/-- 補題（軽）：内部の外では、変分は近くで 0 -/
theorem IsVar.eventually_zero {t0 t1 x0 x1 : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsVar t0 t1 x0 x1 f) {p : ℝ × ℝ}
    (hp : p ∉ Ioo t0 t1 ×ˢ Ioo x0 x1) : f =ᶠ[𝓝 p] fun _ => 0 :=
  not_mem_tsupport_iff_eventuallyEq.mp fun h => hp (hf.supp h)

/-- 定理（重）：内部で連続な f が、すべての変分 φ で ∫ φf = 0 なら、f は内部で 0 -/
theorem fundamental_lemma {t0 t1 x0 x1 : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Ioo t0 t1 ×ˢ Ioo x0 x1))
    (h : ∀ φ, IsVar t0 t1 x0 x1 φ → ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, φ p * f p = 0) :
    ∀ p ∈ Ioo t0 t1 ×ˢ Ioo x0 x1, f p = 0 := by
  have hO : IsOpen (Ioo t0 t1 ×ˢ Ioo x0 x1) := isOpen_Ioo.prod isOpen_Ioo
  have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ Ioo t0 t1 ×ˢ Ioo x0 x1 → f p = 0 := by
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hO.measurableSet) ?_
    intro φ hφ _ hsupp
    have hz : ∀ p, p ∉ Ioc t0 t1 ×ˢ Ioc x0 x1 → φ p • f p = 0 := by
      intro p hp
      have h1 : p ∉ tsupport φ := fun h2 =>
        hp ⟨Ioo_subset_Ioc_self (hsupp h2).1, Ioo_subset_Ioc_self (hsupp h2).2⟩
      rw [image_eq_zero_of_nmem_tsupport h1, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact h φ ⟨hφ, hsupp⟩
  have he : f =ᵐ[volume.restrict (Ioo t0 t1 ×ˢ Ioo x0 x1)] fun _ => 0 :=
    (ae_restrict_iff' hO.measurableSet).mpr hae
  exact fun p hp => Measure.eqOn_open_of_ae_eq he hO hf continuousOn_const hp

/-! ### 作用と境界の積分 -/

/-- 4 次元の作用（定義、シフトつき）：√(−det g)(R₄/(16πG) − F²/(4g²)) の 4 重積分 -/
noncomputable def S4s (G g : ℝ) (N A b R W : ℝ × ℝ → ℝ) (t0 t1 x0 x1 : ℝ) : ℝ :=
  ∫ t in t0..t1, ∫ x in x0..x1, ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, dens4s G g N A b R W (t, x) θ

/-- 境界の積分（定義） -/
noncomputable def bdS (N A b R : ℝ × ℝ → ℝ) (t0 t1 x0 x1 : ℝ) : ℝ :=
  (((∫ t in t0..t1, flX N A b R (t, x1)) - ∫ t in t0..t1, flX N A b R (t, x0))
    + ∫ x in x0..x1, flT N A b R (t1, x)) - ∫ x in x0..x1, flT N A b R (t0, x)

section LagRegular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E}

/-- 補題（中）：𝓛 は、引数の関数が C¹ 級で N, A, R ≠ 0 なら C¹ 級 -/
theorem lagR_C1 (l : ℝ) {N A b R W Nx At Ax bx Rt Rx Wt Wx : E → ℝ} (hN : ContDiffOn ℝ 1 N V) (hA : ContDiffOn ℝ 1 A V) (hb : ContDiffOn ℝ 1 b V) (hR : ContDiffOn ℝ 1 R V) (hW : ContDiffOn ℝ 1 W V) (hNx : ContDiffOn ℝ 1 Nx V) (hAt : ContDiffOn ℝ 1 At V) (hAx : ContDiffOn ℝ 1 Ax V) (hbx : ContDiffOn ℝ 1 bx V) (hRt : ContDiffOn ℝ 1 Rt V) (hRx : ContDiffOn ℝ 1 Rx V) (hWt : ContDiffOn ℝ 1 Wt V) (hWx : ContDiffOn ℝ 1 Wx V)
    (N0 : ∀ z ∈ V, N z ≠ 0) (A0 : ∀ z ∈ V, A z ≠ 0) (R0 : ∀ z ∈ V, R z ≠ 0) :
    ContDiffOn ℝ 1 (fun z => LagR l (N z) (A z) (b z) (R z) (W z) (Nx z) (At z) (Ax z) (bx z) (Rt z) (Rx z) (Wt z) (Wx z)) V := by
  have iN : ContDiffOn ℝ 1 (fun z => (N z)⁻¹) V := hN.inv N0
  have iA : ContDiffOn ℝ 1 (fun z => (A z)⁻¹) V := hA.inv A0
  have iR : ContDiffOn ℝ 1 (fun z => (R z)⁻¹) V := hR.inv R0
  have cc : ∀ c : ℝ, ContDiffOn ℝ 1 (fun _ : E => c) V := fun c => contDiffOn_const
  unfold LagR
  exact ((((((cc (2)).mul (hA)).mul (hN)).add (((((cc (2)).mul (hN)).mul ((hRx).pow 2)).add ((((cc (4)).mul (hR)).mul (hNx)).mul (hRx))).mul (iA))).sub ((((cc (2)).mul (hA)).mul (((hRt).sub ((hb).mul (hRx))).pow 2)).mul (iN))).sub (((((cc (4)).mul (hR)).mul ((hRt).sub ((hb).mul (hRx)))).mul (((hAt).sub ((hAx).mul (hb))).sub ((hA).mul (hbx)))).mul (iN))).sub ((cc (4 * l ^ 2)).mul (((((hN).mul ((hWx).pow 2)).mul (iA)).sub (((hA).mul (((hWt).sub ((hb).mul (hWx))).pow 2)).mul (iN))).add (((((hN).mul (hA)).mul (((cc (1)).sub ((hW).pow 2)).pow 2)).mul ((iR).pow 2)).div_const 2)))

end LagRegular

/-- 補題（重）：流れ P_t, P_x は、N, A ≠ 0 の点で C¹ 級。仮定：C² 級 -/
theorem fl_C1At (hU : IsOpen U) {N A b R : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) (hR : ContDiffOn ℝ 2 R U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : N p ≠ 0) (hA0 : A p ≠ 0) :
    ContDiffAt ℝ 1 (flT N A b R) p ∧ ContDiffAt ℝ 1 (flX N A b R) p := by
  have m := hU.mem_nhds hp
  have cN : ContDiffAt ℝ 1 N p := (hN.contDiffAt m).of_le (by norm_num)
  have cA : ContDiffAt ℝ 1 A p := (hA.contDiffAt m).of_le (by norm_num)
  have cb : ContDiffAt ℝ 1 b p := (hb.contDiffAt m).of_le (by norm_num)
  have cR : ContDiffAt ℝ 1 R p := (hR.contDiffAt m).of_le (by norm_num)
  have cRt := (pE_C1 hU hR).contDiffAt m
  have cRx := (pC_C1 hU hR).contDiffAt m
  have cAt := (pE_C1 hU hA).contDiffAt m
  have cAx := (pC_C1 hU hA).contDiffAt m
  have cbx := (pC_C1 hU hb).contDiffAt m
  have cNx := (pC_C1 hU hN).contDiffAt m
  have two : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (2 : ℝ)) p := contDiffAt_const
  have hT : ContDiffAt ℝ 1 (flT N A b R) p :=
    (two.mul (((cR.mul cR).mul ((cAt.sub (cAx.mul cb)).sub (cA.mul cbx))).add
      ((two.mul (cA.mul cR)).mul (cRt.sub (cb.mul cRx))))).mul (cN.inv hN0)
  have hX0 : ContDiffAt ℝ 1 (flX0 N A R) p :=
    ((two.mul ((cNx.mul (cR.mul cR)).add ((two.mul (cN.mul cR)).mul cRx))).mul (cA.inv hA0)).neg
  exact ⟨hT, hX0.sub (cb.mul hT)⟩

/-- 補題（軽）：C¹ 級の点では、偏微分は連続 -/
theorem partial_contAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f p) (v : ℝ × ℝ) :
    ContinuousAt (fun q => fderiv ℝ f q v) p := by
  have h : ContDiffAt ℝ 0 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp h.continuousAt

/-- 定理（重）：S₄ = (1/4G)(∫∫𝓛 dxdt + 境界の積分)。
    仮定：場は開集合 U で C² 級、長方形 K ⊆ U の上で N, A, R > 0、G, g ≠ 0、ℓ² = 4πG/g² -/
theorem shift_action (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    {N A b R W : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U) (hb : ContDiffOn ℝ 2 b U)
    (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U) {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U) (hN0 : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, 0 < N p)
    (hA0 : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, 0 < A p) (hR0 : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, 0 < R p) :
    S4s G g N A b R W t0 t1 x0 x1
      = 1 / (4 * G) * ((∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, lagS l N A b R W p) + bdS N A b R t0 t1 x0 x1) := by
  have hpi := Real.pi_pos
  have ang : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1,
      (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, dens4s G g N A b R W p θ)
      = 1 / (4 * G) * (lagS l N A b R W p + (pE (flT N A b R) p + pC (flX N A b R) p)) := by
    intro p hp
    have h1 : (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, dens4s G g N A b R W p θ)
        = ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, sin θ * (1 / (4 * π) * (1 / (4 * G)
          * (lagS l N A b R W p + (pE (flT N A b R) p + pC (flX N A b R) p)))) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le hpi.le] at hθ
      exact dens4s_eq hU G g l hG hg hl W hN hA hb hR (hK hp) (hN0 p hp) (hA0 p hp) (hR0 p hp) θ hθ.1 hθ.2
    rw [h1, CFT.SphericalReductionDerivation.angle_integral_sin_mul_const, ← mul_assoc,
      mul_one_div_cancel (mul_ne_zero four_ne_zero hpi.ne'), one_mul]
  have h2 : S4s G g N A b R W t0 t1 x0 x1 = ∫ t in t0..t1, ∫ x in x0..x1,
      1 / (4 * G) * (lagS l N A b R W (t, x) + (pE (flT N A b R) (t, x) + pC (flX N A b R) (t, x))) := by
    refine intervalIntegral.integral_congr fun t htt => ?_
    refine intervalIntegral.integral_congr fun x hxx => ?_
    rw [uIcc_of_le ht] at htt
    rw [uIcc_of_le hx] at hxx
    exact ang (t, x) ⟨htt, hxx⟩
  have cfl : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1,
      ContDiffAt ℝ 1 (flT N A b R) p ∧ ContDiffAt ℝ 1 (flX N A b R) p := fun p hp =>
    fl_C1At hU hN hA hb hR (hK hp) (hN0 p hp).ne' (hA0 p hp).ne'
  have m1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 f (Icc t0 t1 ×ˢ Icc x0 x1) := fun hf =>
    (hf.of_le (by norm_num)).mono hK
  have mE : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 (pE f) (Icc t0 t1 ×ˢ Icc x0 x1) := fun hf =>
    (pE_C1 hU hf).mono hK
  have mC : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 (pC f) (Icc t0 t1 ×ˢ Icc x0 x1) := fun hf =>
    (pC_C1 hU hf).mono hK
  have kL : ContinuousOn (lagS l N A b R W) (Icc t0 t1 ×ˢ Icc x0 x1) :=
    (lagR_C1 l (m1 hN) (m1 hA) (m1 hb) (m1 hR) (m1 hW) (mC hN) (mE hA) (mC hA) (mC hb) (mE hR) (mC hR) (mE hW)
      (mC hW) (fun p hp => (hN0 p hp).ne') (fun p hp => (hA0 p hp).ne') (fun p hp => (hR0 p hp).ne')).continuousOn
  have kD : ContinuousOn (fun p => pE (flT N A b R) p + pC (flX N A b R) p) (Icc t0 t1 ×ˢ Icc x0 x1) :=
    fun p hp => ((partial_contAt (cfl p hp).1 (1, 0)).add (partial_contAt (cfl p hp).2 (0, 1))).continuousWithinAt
  have hdiv : (∫ t in t0..t1, ∫ x in x0..x1, (pE (flT N A b R) (t, x) + pC (flX N A b R) (t, x)))
      = bdS N A b R t0 t1 x0 x1 := by
    have hint : IntegrableOn (fun p => pE (flT N A b R) p + pC (flX N A b R) p) (uIcc t0 t1 ×ˢ uIcc x0 x1) := by
      rw [uIcc_of_le ht, uIcc_of_le hx]
      exact kD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hin : ∀ p ∈ Ioo (min t0 t1) (max t0 t1) ×ˢ Ioo (min x0 x1) (max x0 x1) \ (∅ : Set (ℝ × ℝ)),
        p ∈ Icc t0 t1 ×ˢ Icc x0 x1 := by
      intro p hp
      have h := hp.1
      rw [min_eq_left ht, max_eq_right ht, min_eq_left hx, max_eq_right hx] at h
      exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    exact integral2_divergence_prod_of_hasFDerivWithinAt_off_countable (flT N A b R) (flX N A b R)
      (fderiv ℝ (flT N A b R)) (fderiv ℝ (flX N A b R)) t0 x0 t1 x1 ∅ countable_empty
      (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact fun p hp => (cfl p hp).1.continuousAt.continuousWithinAt)
      (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact fun p hp => (cfl p hp).2.continuousAt.continuousWithinAt)
      (fun p hp => ((cfl p (hin p hp)).1.differentiableAt le_rfl).hasFDerivAt)
      (fun p hp => ((cfl p (hin p hp)).2.differentiableAt le_rfl).hasFDerivAt) hint
  obtain ⟨i1, e1⟩ := box_integral ht hx kL
  obtain ⟨i2, e2'⟩ := box_integral ht hx kD
  have e2 : (∫ t in t0..t1, ∫ x in x0..x1, (pE (flT N A b R) (t, x) + pC (flX N A b R) (t, x)))
      = ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, (pE (flT N A b R) p + pC (flX N A b R) p) := e2'
  have e3 := (box_integral ht hx (kL.add kD)).2
  have e4 : (∫ t in t0..t1, ∫ x in x0..x1,
      (lagS l N A b R W (t, x) + (pE (flT N A b R) (t, x) + pC (flX N A b R) (t, x))))
      = (∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, lagS l N A b R W p) + bdS N A b R t0 t1 x0 x1 := by
    rw [← hdiv, e2, ← integral_add i1 i2]
    exact e3
  rw [h2]
  simp only [intervalIntegral.integral_const_mul]
  rw [e4]

/-! ### 変分した場 -/

/-- f + εφ（定義） -/
def vr (f φ : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ := fun q => f q + ε * φ q

/-- (ε, p) の関数としての f(p) + εφ(p)（定義） -/
def lf (f φ : ℝ × ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ := f z.2 + z.1 * φ z.2

/-- 補題（中）：f + εφ の偏微分 -/
theorem vr_partial {f φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hφ : DifferentiableAt ℝ φ p) (ε : ℝ) :
    pE (vr f φ ε) p = pE f p + ε * pE φ p ∧ pC (vr f φ ε) p = pC f p + ε * pC φ p := by
  have hd : DifferentiableAt ℝ (vr f φ ε) p := hf.add (hφ.const_mul ε)
  obtain ⟨t, x⟩ := p
  exact ⟨(line_pE hd).unique ((line_pE hf).add ((line_pE hφ).const_mul ε)),
    (line_pC hd).unique ((line_pC hf).add ((line_pC hφ).const_mul ε))⟩

/-- 補題（中）：f, φ が C¹ 級なら (ε, p) ↦ f(p) + εφ(p) も C¹ 級 -/
theorem lf_C1 {f φ : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) (hφ : ContDiffOn ℝ 1 φ U) :
    ContDiffOn ℝ 1 (lf f φ) {z | z.2 ∈ U} :=
  (hf.comp contDiffOn_snd fun _ hz => hz).add (contDiffOn_fst.mul (hφ.comp contDiffOn_snd fun _ hz => hz))

/-- 補題（中）：変分した場の C² 級 -/
theorem vr_C2 {f φ : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) (hφ : ContDiffOn ℝ 2 φ U) (ε : ℝ) :
    ContDiffOn ℝ 2 (vr f φ ε) U := hf.add (contDiffOn_const.mul hφ)

/-- 変分したラグランジアン 𝓛_ε(p)（定義）。(ε, p) の関数 -/
noncomputable def lagE (l : ℝ) (A R W n a be r w : ℝ × ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  LagR l (lf (fun _ => 1) (n) z) (lf (A) (a) z) (lf (fun _ => 0) (be) z) (lf (R) (r) z) (lf (W) (w) z) (lf (fun _ => 0) (pC n) z) (lf (pE A) (pE a) z) (lf (pC A) (pC a) z) (lf (fun _ => 0) (pC be) z) (lf (pE R) (pE r) z) (lf (pC R) (pC r) z) (lf (pE W) (pE w) z) (lf (pC W) (pC w) z)

/-- 補題（重）：実際に変分した場のラグランジアンは `lagE`。仮定：C² 級 -/
theorem lagS_vr (hU : IsOpen U) (l : ℝ) {A R W n a be r w : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U) (hn : ContDiffOn ℝ 2 n U) (ha : ContDiffOn ℝ 2 a U)
    (hbe : ContDiffOn ℝ 2 be U) (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U) (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ U) :
    lagS l (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (vr W w ε) p
      = lagE l A R W n a be r w (ε, p) := by
  have d := fun {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) => diff_of_C2 hU hf hp
  have c1 : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) p := differentiableAt_const _
  have c0 : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p := differentiableAt_const _
  unfold lagS
  rw [(vr_partial c1 (d hn) ε).2, (vr_partial (d hA) (d ha) ε).1, (vr_partial (d hA) (d ha) ε).2,
    (vr_partial c0 (d hbe) ε).2, (vr_partial (d hR) (d hr) ε).1, (vr_partial (d hR) (d hr) ε).2,
    (vr_partial (d hW) (d hw) ε).1, (vr_partial (d hW) (d hw) ε).2, pC_const, pC_const]
  rfl

/-! ### α の五つの式（実際の偏微分） -/

/-- D_x f = A⁻¹∂_x f（定義） -/
noncomputable def Dg (A f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (A p)⁻¹ * pC f p

/-- K_x = −Ȧ/A（定義） -/
noncomputable def Kxf (A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -(pE A p * (A p)⁻¹)

/-- K_T = −Ṙ/R（定義） -/
noncomputable def KTf (R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -(pE R p * (R p)⁻¹)

/-- ハミルトン拘束 H（定義）。`CFT.S2.Hα` と同じ式、P = AẆ、κ = 2ℓ² -/
noncomputable def aH (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * Dg A (Dg A R) p * (R p)⁻¹ + 2 * (1 - Dg A R p ^ 2 - R p * Dg A (Dg A R) p) * (R p)⁻¹ ^ 2
    + 4 * Kxf A p * KTf R p + 2 * KTf R p ^ 2
    - 2 * (2 * l ^ 2) * (((A p * pE W p * (A p)⁻¹) ^ 2 + Dg A W p ^ 2) * (R p)⁻¹ ^ 2 + (1 - W p ^ 2) ^ 2 * (R p)⁻¹ ^ 4 * 2⁻¹)

/-- 運動量拘束 M（定義）。`CFT.S2.Mα` と同じ式 -/
noncomputable def aM (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (Dg A R p * (R p)⁻¹) * (Kxf A p - KTf R p) - 2 * Dg A (KTf R) p
    - 2 * l ^ 2 * (-2 * (A p * pE W p * (A p)⁻¹) * Dg A W p * (R p)⁻¹ ^ 2)

/-- Yang–Mills の方程式 e_P = ∂_t(AẆ) − ∂_x(W′/A) − AW(1 − W²)/R²（定義）。`CFT.S2.ePα` と同じ式 -/
noncomputable def aP (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pE (fun q => A q * pE W q) p - (pC (fun q => pC W q * (A q)⁻¹) p + A p * W p * (1 - W p ^ 2) * (R p)⁻¹ ^ 2)

/-- K_x の発展方程式（定義）。`CFT.S2.eKxα` と同じ式 -/
noncomputable def aX (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pE (Kxf A) p - (-2 * Dg A (Dg A R) p * (R p)⁻¹ + (Kxf A p + 2 * KTf R p) * Kxf A p
    - 2 * l ^ 2 * (((A p * pE W p * (A p)⁻¹) ^ 2 + Dg A W p ^ 2) * (R p)⁻¹ ^ 2 - (1 - W p ^ 2) ^ 2 * (R p)⁻¹ ^ 4 * 2⁻¹))

/-- K_T の発展方程式（定義）。`CFT.S2.eKTα` と同じ式 -/
noncomputable def aT (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pE (KTf R) p - ((1 - Dg A R p ^ 2 - R p * Dg A (Dg A R) p) * (R p)⁻¹ ^ 2 + (Kxf A p + 2 * KTf R p) * KTf R p
    - 2 * l ^ 2 * ((1 - W p ^ 2) ^ 2 * (R p)⁻¹ ^ 4 * 2⁻¹))

/-- 補題（重）：五つの式の値（偏微分を展開した形）。仮定：C² 級、A, R ≠ 0 -/
theorem alpha_values (hU : IsOpen U) (l : ℝ) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 2 W U) {p : ℝ × ℝ} (hp : p ∈ U) (hA0 : A p ≠ 0) (hR0 : R p ≠ 0) :
    aH l A R W p = -4*A p^2*pE W p^2*(A p)⁻¹^2*(R p)⁻¹^2*l^2 + 4*pE A p*pE R p*(A p)⁻¹*(R p)⁻¹ + 2*pC A p*R p*pC R p*(A p)⁻¹^3*(R
      p)⁻¹^2 + 2*pC A p*pC R p*(A p)⁻¹^3*(R p)⁻¹ - 2*R p*pC (pC R) p*(A p)⁻¹^2*(R p)⁻¹^2 + 2*pE R p^2*(R p)⁻¹^2 -
      2*pC R p^2*(A p)⁻¹^2*(R p)⁻¹^2 - 2*pC (pC R) p*(A p)⁻¹^2*(R p)⁻¹ - 2*W p^4*(R p)⁻¹^4*l^2 + 4*W p^2*(R
      p)⁻¹^4*l^2 - 4*pC W p^2*(A p)⁻¹^2*(R p)⁻¹^2*l^2 - 2*(R p)⁻¹^4*l^2 + 2*(R p)⁻¹^2 ∧
    aM l A R W p = 4*A p*pE W p*pC W p*(A p)⁻¹^2*(R p)⁻¹^2*l^2 - 2*pE A p*pC R p*(A p)⁻¹^2*(R p)⁻¹ + 2*pE (pC R) p*(A p)⁻¹*(R
      p)⁻¹ ∧
    aP A R W p = A p*W p^3*(R p)⁻¹^2 - A p*W p*(R p)⁻¹^2 + A p*pE (pE W) p + pE A p*pE W p + pC A p*pC W p*(A p)⁻¹^2 - pC (pC
      W) p*(A p)⁻¹ ∧
    aX l A R W p = 2*A p^2*pE W p^2*(A p)⁻¹^2*(R p)⁻¹^2*l^2 - 2*pE A p*pE R p*(A p)⁻¹*(R p)⁻¹ - pE (pE A) p*(A p)⁻¹ - 2*pC A p*pC
      R p*(A p)⁻¹^3*(R p)⁻¹ + 2*pC (pC R) p*(A p)⁻¹^2*(R p)⁻¹ - W p^4*(R p)⁻¹^4*l^2 + 2*W p^2*(R p)⁻¹^4*l^2 + 2*pC W
      p^2*(A p)⁻¹^2*(R p)⁻¹^2*l^2 - (R p)⁻¹^4*l^2 ∧
    aT l A R W p = -pE A p*pE R p*(A p)⁻¹*(R p)⁻¹ - pC A p*R p*pC R p*(A p)⁻¹^3*(R p)⁻¹^2 + R p*pC (pC R) p*(A p)⁻¹^2*(R p)⁻¹^2 -
      pE R p^2*(R p)⁻¹^2 - pE (pE R) p*(R p)⁻¹ + pC R p^2*(A p)⁻¹^2*(R p)⁻¹^2 + W p^4*(R p)⁻¹^4*l^2 - 2*W p^2*(R
      p)⁻¹^4*l^2 + (R p)⁻¹^4*l^2 - (R p)⁻¹^2 := by
  have hAi : A p * (A p)⁻¹ = 1 := mul_inv_cancel₀ hA0
  have d0A := diff_of_C2 hU hA hp
  have d0R := diff_of_C2 hU hR hp
  have dRx := diff_of_C1 hU (pC_C1 hU hR) hp
  have dRt := diff_of_C1 hU (pE_C1 hU hR) hp
  have dAt := diff_of_C1 hU (pE_C1 hU hA) hp
  have dWt := diff_of_C1 hU (pE_C1 hU hW) hp
  have dWx := diff_of_C1 hU (pC_C1 hU hW) hp
  have di : DifferentiableAt ℝ (fun q => (A q)⁻¹) p := d0A.inv hA0
  have dj : DifferentiableAt ℝ (fun q => (R q)⁻¹) p := d0R.inv hR0
  have iA := part_inv d0A hA0
  have iR := part_inv d0R hR0
  have mR := mixed_symm_open hU hR hp
  have pm : ∀ {f h : ℝ × ℝ → ℝ}, DifferentiableAt ℝ f p → DifferentiableAt ℝ h p →
      pE (fun q => f q * h q) p = pE f p * h p + f p * pE h p ∧
      pC (fun q => f q * h q) p = pC f p * h p + f p * pC h p := by
    intro f h hf hh
    have hd : DifferentiableAt ℝ (fun q => f q * h q) p := hf.mul hh
    obtain ⟨t, x⟩ := p
    exact ⟨(line_pE hd).unique ((line_pE hf).mul (line_pE hh)), (line_pC hd).unique ((line_pC hf).mul (line_pC hh))⟩
  have v1 : Dg A (Dg A R) p = (A p)⁻¹ * (-((A p)⁻¹ ^ 2 * pC A p) * pC R p + (A p)⁻¹ * pC (pC R) p) := by
    have h : pC (Dg A R) p = _ := (pm di dRx).2
    show (A p)⁻¹ * pC (Dg A R) p = _
    rw [h, iA.2]
  have v2 : pE (Kxf A) p = -(pE (pE A) p * (A p)⁻¹ + pE A p * -((A p)⁻¹ ^ 2 * pE A p)) := by
    have h : pE (Kxf A) p = -(pE (fun q => pE A q * (A q)⁻¹) p) := pE_neg _ p
    rw [h, (pm dAt di).1, iA.1]
  have v3 : pE (KTf R) p = -(pE (pE R) p * (R p)⁻¹ + pE R p * -((R p)⁻¹ ^ 2 * pE R p)) := by
    have h : pE (KTf R) p = -(pE (fun q => pE R q * (R q)⁻¹) p) := pE_neg _ p
    rw [h, (pm dRt dj).1, iR.1]
  have v4 : Dg A (KTf R) p = (A p)⁻¹ * -(pE (pC R) p * (R p)⁻¹ + pE R p * -((R p)⁻¹ ^ 2 * pC R p)) := by
    have h : pC (KTf R) p = -(pC (fun q => pE R q * (R q)⁻¹) p) := pC_neg _ p
    show (A p)⁻¹ * pC (KTf R) p = _
    rw [h, (pm dRt dj).2, iR.2, mR]
  have v5 := (pm d0A dWt).1
  have v6 := (pm dWx di).2
  rw [iA.2] at v6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold aH
    rw [v1]
    unfold Dg Kxf KTf
    ring1
  · unfold aM
    rw [v4]
    unfold Dg Kxf KTf
    ring1
  · unfold aP
    rw [v5, v6]
    ring1
  · unfold aX
    rw [v1, v2]
    unfold Dg Kxf KTf
    ring1
  · unfold aT
    rw [v1, v3]
    unfold Dg Kxf KTf
    ring1

/-! ### 第一変分の恒等式 -/

/-- Θ_t = −4AṘr + 8ℓ²AẆw − 4ȦRr − 4RṘa（定義） -/
noncomputable def ThT (l : ℝ) (A R W a r w : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q =>
  -(4 * (A q * pE R q) * r q) + 8 * l ^ 2 * (A q * pE W q) * w q - 4 * (pE A q * R q) * r q
    - 4 * (R q * pE R q) * a q

/-- Θ_x = 4ARṘb + 4R′r/A − 8ℓ²W′w/A + 4RR′n/A（定義） -/
noncomputable def ThX (l : ℝ) (A R W n be r w : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q =>
  4 * (A q * R q * pE R q) * be q + 4 * (pC R q * (A q)⁻¹) * r q - 8 * l ^ 2 * (pC W q * (A q)⁻¹) * w q
    + 4 * (R q * pC R q * (A q)⁻¹) * n q

set_option maxHeartbeats 1600000 in
/-- 計算（重）：𝓛 の第一変分 = Σ(変分 × 方程式) + ∂_tΘ_t + ∂_xΘ_x。五つの方程式は展開した値。仮定：A, R ≠ 0 -/
theorem alg_variation (l A At Ax Att R Rt Rx Rtt Rtx Rxx W Wt Wx Wtt Wxx n n_t n_x a a_t a_x be be_t be_x r r_t r_x w w_t w_x : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    4*A*R*Rt*be_x + 2*A*Rt^2*n + 4*A*Rt*Rx*be - 4*A*Rt*r_t + 4*A*W^4*R⁻¹^3*l^2*r - 2*A*W^4*R⁻¹^2*l^2*n -
      8*A*W^3*R⁻¹^2*l^2*w - 8*A*W^2*R⁻¹^3*l^2*r + 4*A*W^2*R⁻¹^2*l^2*n + 8*A*W*R⁻¹^2*l^2*w - 4*A*Wt^2*l^2*n -
      8*A*Wt*Wx*be*l^2 + 8*A*Wt*l^2*w_t + 4*A*R⁻¹^3*l^2*r - 2*A*R⁻¹^2*l^2*n + 2*A*n + 4*At*R*Rt*n + 4*At*R*Rx*be -
      4*At*R*r_t - 4*At*Rt*r + 4*Ax*R*Rt*be - 4*R*Rt*a_t + 4*R*Rx*A⁻¹*n_x - 2*Rt^2*a - 2*Rx^2*a*A⁻¹^2 + 2*Rx^2*A⁻¹*n
      + 4*Rx*A⁻¹*r_x - 2*W^4*a*R⁻¹^2*l^2 + 4*W^2*a*R⁻¹^2*l^2 + 4*Wt^2*a*l^2 + 4*Wx^2*a*A⁻¹^2*l^2 - 4*Wx^2*A⁻¹*l^2*n
      - 8*Wx*A⁻¹*l^2*w_x - 2*a*R⁻¹^2*l^2 + 2*a
      = n * (A * R ^ 2 * (-4*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 + 4*At*Rt*A⁻¹*R⁻¹ + 2*Ax*R*Rx*A⁻¹^3*R⁻¹^2 + 2*Ax*Rx*A⁻¹^3*R⁻¹ - 2*R*Rxx*A⁻¹^2*R⁻¹^2 + 2*Rt^2*R⁻¹^2 - 2*Rx^2*A⁻¹^2*R⁻¹^2 - 2*Rxx*A⁻¹^2*R⁻¹ - 2*W^4*R⁻¹^4*l^2 + 4*W^2*R⁻¹^4*l^2 - 4*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - 2*R⁻¹^4*l^2 + 2*R⁻¹^2))
        + a * (-4 * R ^ 2 * (-At*Rt*A⁻¹*R⁻¹ - Ax*R*Rx*A⁻¹^3*R⁻¹^2 + R*Rxx*A⁻¹^2*R⁻¹^2 - Rt^2*R⁻¹^2 - Rtt*R⁻¹ + Rx^2*A⁻¹^2*R⁻¹^2 + W^4*R⁻¹^4*l^2 - 2*W^2*R⁻¹^4*l^2 + R⁻¹^4*l^2 - R⁻¹^2) - R ^ 2 * (-4*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 + 4*At*Rt*A⁻¹*R⁻¹ + 2*Ax*R*Rx*A⁻¹^3*R⁻¹^2 + 2*Ax*Rx*A⁻¹^3*R⁻¹ - 2*R*Rxx*A⁻¹^2*R⁻¹^2 + 2*Rt^2*R⁻¹^2 - 2*Rx^2*A⁻¹^2*R⁻¹^2 - 2*Rxx*A⁻¹^2*R⁻¹ - 2*W^4*R⁻¹^4*l^2 + 4*W^2*R⁻¹^4*l^2 - 4*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - 2*R⁻¹^4*l^2 + 2*R⁻¹^2))
        + be * (-2 * A ^ 2 * R ^ 2 * (4*A*Wt*Wx*A⁻¹^2*R⁻¹^2*l^2 - 2*At*Rx*A⁻¹^2*R⁻¹ + 2*Rtx*A⁻¹*R⁻¹))
        + r * (-4 * A * R * ((2*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 - 2*At*Rt*A⁻¹*R⁻¹ - Att*A⁻¹ - 2*Ax*Rx*A⁻¹^3*R⁻¹ + 2*Rxx*A⁻¹^2*R⁻¹ - W^4*R⁻¹^4*l^2 + 2*W^2*R⁻¹^4*l^2 + 2*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - R⁻¹^4*l^2) + (-At*Rt*A⁻¹*R⁻¹ - Ax*R*Rx*A⁻¹^3*R⁻¹^2 + R*Rxx*A⁻¹^2*R⁻¹^2 - Rt^2*R⁻¹^2 - Rtt*R⁻¹ + Rx^2*A⁻¹^2*R⁻¹^2 + W^4*R⁻¹^4*l^2 - 2*W^2*R⁻¹^4*l^2 + R⁻¹^4*l^2 - R⁻¹^2)) - 2 * A * R * (-4*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 + 4*At*Rt*A⁻¹*R⁻¹ + 2*Ax*R*Rx*A⁻¹^3*R⁻¹^2 + 2*Ax*Rx*A⁻¹^3*R⁻¹ - 2*R*Rxx*A⁻¹^2*R⁻¹^2 + 2*Rt^2*R⁻¹^2 - 2*Rx^2*A⁻¹^2*R⁻¹^2 - 2*Rxx*A⁻¹^2*R⁻¹ - 2*W^4*R⁻¹^4*l^2 + 4*W^2*R⁻¹^4*l^2 - 4*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - 2*R⁻¹^4*l^2 + 2*R⁻¹^2))
        + w * (-8 * l ^ 2 * (A*W^3*R⁻¹^2 - A*W*R⁻¹^2 + A*Wtt + At*Wt + Ax*Wx*A⁻¹^2 - Wxx*A⁻¹))
        + (-4*A*Rt*r_t - 4*A*Rtt*r + 8*A*Wt*l^2*w_t + 8*A*Wtt*l^2*w - 4*At*R*r_t - 8*At*Rt*r + 8*At*Wt*l^2*w - 4*Att*R*r - 4*R*Rt*a_t - 4*R*Rtt*a - 4*Rt^2*a) + (4*A*R*Rt*be_x + 4*A*R*Rtx*be + 4*A*Rt*Rx*be + 4*Ax*R*Rt*be - 4*Ax*R*Rx*A⁻¹^2*n - 4*Ax*Rx*A⁻¹^2*r + 8*Ax*Wx*A⁻¹^2*l^2*w + 4*R*Rx*A⁻¹*n_x + 4*R*Rxx*A⁻¹*n + 4*Rx^2*A⁻¹*n + 4*Rx*A⁻¹*r_x + 4*Rxx*A⁻¹*r - 8*Wx*A⁻¹*l^2*w_x - 8*Wxx*A⁻¹*l^2*w) := by
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (A^2*R^2*A⁻¹*R⁻¹^2*(4*Wt^2*l^2*n + 8*Wt*Wx*be*l^2) - 4*A*At*R^2*Rx*be*A⁻¹*R⁻¹ + 4*A*R^2*Rtx*be*R⁻¹ -
      4*A*R^2*Wt^2*a*A⁻¹*R⁻¹^2*l^2 + A*R^2*R⁻¹^2*(4*Wt^2*l^2*n + 8*Wt*Wx*be*l^2) - 4*At*R*Rt*R⁻¹*r - 4*Att*R*r -
      2*Ax*R^3*Rx*A⁻¹^2*R⁻¹^2*n - 2*Ax*R^2*Rx*A⁻¹^2*R⁻¹*n - 4*Ax*R*Rx*A⁻¹^2*R⁻¹*r + 2*R^3*Rxx*A⁻¹*R⁻¹^2*n +
      2*R^2*Rxx*A⁻¹*R⁻¹*n - 4*R^2*Wt^2*a*R⁻¹^2*l^2 + R^2*A⁻¹*R⁻¹^2*(2*Rx^2*n + 4*Wx^2*l^2*n) + R^2*R⁻¹*(-4*At*Rt*n -
      4*At*Rx*be) + 4*R*Rxx*A⁻¹*R⁻¹*r) * hA + (4*A*R*Rtx*be + A*R*R⁻¹^3*(2*W^4*l^2*n - 4*W^2*l^2*n + 2*l^2*n) + A*R*R⁻¹*(-2*Rt^2*n + 4*Wt^2*l^2*n +
      8*Wt*Wx*be*l^2 - 2*n) + A*R⁻¹^3*(-4*W^4*l^2*r + 8*W^2*l^2*r - 4*l^2*r) + A*R⁻¹^2*(2*W^4*l^2*n - 4*W^2*l^2*n +
      2*l^2*n) + A*(-2*Rt^2*n - 4*Rtt*r + 4*Wt^2*l^2*n + 8*Wt*Wx*be*l^2 - 2*n) - 4*At*Rt*r - 2*Ax*R^2*Rx*a*A⁻¹^3*R⁻¹
      - 4*Ax*R*Rx*A⁻¹^2*n + 2*R^2*Rxx*A⁻¹*R⁻¹*n + R^2*A⁻¹^2*R⁻¹*(-2*Ax*Rx*n + 2*Rxx*a) + 4*R*Rxx*A⁻¹*n +
      R*A⁻¹^2*R⁻¹*(2*Rx^2*a - 4*Wx^2*a*l^2) + R*A⁻¹*R⁻¹*(2*Rx^2*n + 4*Wx^2*l^2*n) + R*R⁻¹^3*(2*W^4*a*l^2 -
      4*W^2*a*l^2 + 2*a*l^2) + R*R⁻¹*(-2*Rt^2*a - 4*Wt^2*a*l^2 - 2*a) + R*(-4*At*Rt*n - 4*At*Rx*be - 4*Rtt*a) -
      2*Rt^2*a - 4*Wt^2*a*l^2 - 2*a + A⁻¹^2*(-4*Ax*Rx*r + 2*Rx^2*a - 4*Wx^2*a*l^2) + A⁻¹*(2*Rx^2*n + 4*Rxx*r +
      4*Wx^2*l^2*n) + R⁻¹^2*(2*W^4*a*l^2 - 4*W^2*a*l^2 + 2*a*l^2)) * hR

/-- 補題（重）：Θ の発散の値。仮定：C² 級、A ≠ 0 -/
theorem Th_partials (hU : IsOpen U) (l : ℝ) {A R W n a be r w : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U) (hn : ContDiffOn ℝ 2 n U) (ha : ContDiffOn ℝ 2 a U)
    (hbe : ContDiffOn ℝ 2 be U) (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U) {p : ℝ × ℝ} (hp : p ∈ U)
    (hA0 : A p ≠ 0) :
    pE (ThT l A R W a r w) p = -4*A p*pE R p*pE r p - 4*A p*pE (pE R) p*r p + 8*A p*pE W p*l^2*pE w p + 8*A p*pE (pE W) p*l^2*w p - 4*pE A
      p*R p*pE r p - 8*pE A p*pE R p*r p + 8*pE A p*pE W p*l^2*w p - 4*pE (pE A) p*R p*r p - 4*R p*pE R p*pE a p -
      4*R p*pE (pE R) p*a p - 4*pE R p^2*a p ∧
    pC (ThX l A R W n be r w) p = 4*A p*R p*pE R p*pC be p + 4*A p*R p*pE (pC R) p*be p + 4*A p*pE R p*pC R p*be p + 4*pC A p*R p*pE R p*be p -
      4*pC A p*R p*pC R p*(A p)⁻¹^2*n p - 4*pC A p*pC R p*(A p)⁻¹^2*r p + 8*pC A p*pC W p*(A p)⁻¹^2*l^2*w p + 4*R
      p*pC R p*(A p)⁻¹*pC n p + 4*R p*pC (pC R) p*(A p)⁻¹*n p + 4*pC R p^2*(A p)⁻¹*n p + 4*pC R p*(A p)⁻¹*pC r p +
      4*pC (pC R) p*(A p)⁻¹*r p - 8*pC W p*(A p)⁻¹*l^2*pC w p - 8*pC (pC W) p*(A p)⁻¹*l^2*w p ∧
    ContDiffAt ℝ 1 (ThT l A R W a r w) p ∧ ContDiffAt ℝ 1 (ThX l A R W n be r w) p := by
  have m := hU.mem_nhds hp
  have k1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffAt ℝ 1 f p := fun hf =>
    (hf.contDiffAt m).of_le (by norm_num)
  have kE : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffAt ℝ 1 (pE f) p := fun hf => (pE_C1 hU hf).contDiffAt m
  have kC : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffAt ℝ 1 (pC f) p := fun hf => (pC_C1 hU hf).contDiffAt m
  have cc : ∀ c : ℝ, ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => c) p := fun c => contDiffAt_const
  have ki : ContDiffAt ℝ 1 (fun q => (A q)⁻¹) p := (k1 hA).inv hA0
  have cT : ContDiffAt ℝ 1 (ThT l A R W a r w) p :=
    (((((cc 4).mul ((k1 hA).mul (kE hR))).mul (k1 hr)).neg.add
      (((cc (8 * l ^ 2)).mul ((k1 hA).mul (kE hW))).mul (k1 hw))).sub
      (((cc 4).mul ((kE hA).mul (k1 hR))).mul (k1 hr))).sub (((cc 4).mul ((k1 hR).mul (kE hR))).mul (k1 ha))
  have cX : ContDiffAt ℝ 1 (ThX l A R W n be r w) p :=
    ((((cc 4).mul (((k1 hA).mul (k1 hR)).mul (kE hR))).mul (k1 hbe)).add
      (((cc 4).mul ((kC hR).mul ki)).mul (k1 hr))).sub (((cc (8 * l ^ 2)).mul ((kC hW).mul ki)).mul (k1 hw)) |>.add
      (((cc 4).mul (((k1 hR).mul (kC hR)).mul ki)).mul (k1 hn))
  have mR := mixed_symm_open hU hR hp
  have iA := part_inv ((k1 hA).differentiableAt le_rfl) hA0
  have dd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 f p → DifferentiableAt ℝ f p := fun h => h.differentiableAt le_rfl
  have dT := dd cT
  have dX := dd cX
  have a0 := dd (k1 hA)
  have a1 := dd (kE hA)
  have b0 := dd (k1 hR)
  have b1 := dd (kE hR)
  have b2 := dd (kC hR)
  have w1' := dd (kE hW)
  have w2' := dd (kC hW)
  have j0 := dd ki
  have va := dd (k1 ha)
  have vn := dd (k1 hn)
  have vb := dd (k1 hbe)
  have vr' := dd (k1 hr)
  have vw := dd (k1 hw)
  obtain ⟨t, x⟩ := p
  refine ⟨?_, ?_, cT, cX⟩
  · refine (line_pE dT).unique (HasDerivAt.congr_deriv
      (((((((line_pE a0).mul (line_pE b1)).const_mul 4).mul (line_pE vr')).neg.add
        ((((line_pE a0).mul (line_pE w1')).const_mul (8 * l ^ 2)).mul (line_pE vw))).sub
        ((((line_pE a1).mul (line_pE b0)).const_mul 4).mul (line_pE vr'))).sub
        ((((line_pE b0).mul (line_pE b1)).const_mul 4).mul (line_pE va))) ?_)
    ring1
  · refine (line_pC dX).unique (HasDerivAt.congr_deriv
      ((((((((line_pC a0).mul (line_pC b0)).mul (line_pC b1)).const_mul 4).mul (line_pC vb)).add
        ((((line_pC b2).mul (line_pC j0)).const_mul 4).mul (line_pC vr'))).sub
        ((((line_pC w2').mul (line_pC j0)).const_mul (8 * l ^ 2)).mul (line_pC vw))).add
        (((((line_pC b0).mul (line_pC b2)).mul (line_pC j0)).const_mul 4).mul (line_pC vn))) ?_)
    rw [iA.2, ← mR]
    ring1

/-- 補題（中）：ε = 0 での 𝓛_ε の ε 微分の値 -/
theorem lagE_deriv (l : ℝ) (A R W n a be r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hA0 : A p ≠ 0) (hR0 : R p ≠ 0) :
    HasDerivAt (fun ε : ℝ => lagE l A R W n a be r w (ε, p))
      (4*A p*R p*pE R p*pC be p + 2*A p*pE R p^2*n p + 4*A p*pE R p*pC R p*be p - 4*A p*pE R p*pE r p + 4*A p*W
      p^4*(R p)⁻¹^3*l^2*r p - 2*A p*W p^4*(R p)⁻¹^2*l^2*n p - 8*A p*W p^3*(R p)⁻¹^2*l^2*w p - 8*A p*W p^2*(R
      p)⁻¹^3*l^2*r p + 4*A p*W p^2*(R p)⁻¹^2*l^2*n p + 8*A p*W p*(R p)⁻¹^2*l^2*w p - 4*A p*pE W p^2*l^2*n p - 8*A
      p*pE W p*pC W p*be p*l^2 + 8*A p*pE W p*l^2*pE w p + 4*A p*(R p)⁻¹^3*l^2*r p - 2*A p*(R p)⁻¹^2*l^2*n p + 2*A
      p*n p + 4*pE A p*R p*pE R p*n p + 4*pE A p*R p*pC R p*be p - 4*pE A p*R p*pE r p - 4*pE A p*pE R p*r p + 4*pC
      A p*R p*pE R p*be p - 4*R p*pE R p*pE a p + 4*R p*pC R p*(A p)⁻¹*pC n p - 2*pE R p^2*a p - 2*pC R p^2*a p*(A
      p)⁻¹^2 + 2*pC R p^2*(A p)⁻¹*n p + 4*pC R p*(A p)⁻¹*pC r p - 2*W p^4*a p*(R p)⁻¹^2*l^2 + 4*W p^2*a p*(R
      p)⁻¹^2*l^2 + 4*pE W p^2*a p*l^2 + 4*pC W p^2*a p*(A p)⁻¹^2*l^2 - 4*pC W p^2*(A p)⁻¹*l^2*n p - 8*pC W p*(A
      p)⁻¹*l^2*pC w p - 2*a p*(R p)⁻¹^2*l^2 + 2*a p) 0 := by
  have leaf : ∀ c v : ℝ, HasDerivAt (fun ε : ℝ => c + ε * v) v 0 := fun c v =>
    (((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add c).congr_deriv (one_mul v)
  have kk : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 0 := fun c => hasDerivAt_const (0 : ℝ) c
  have hsq : ∀ {u : ℝ → ℝ} {u' : ℝ}, HasDerivAt u u' 0 → HasDerivAt (fun s => u s ^ 2) (2 * u 0 * u') 0 := by
    intro u u' hu
    have e : (fun s => u s ^ 2) = fun s => u s * u s := funext fun s => sq (u s)
    rw [e]
    exact (hu.mul hu).congr_deriv (by ring1)
  have hN := leaf (1) (n p)
  have hA := leaf (A p) (a p)
  have hb := leaf (0) (be p)
  have hR := leaf (R p) (r p)
  have hW := leaf (W p) (w p)
  have hNx := leaf (0) (pC n p)
  have hAt := leaf (pE A p) (pE a p)
  have hAx := leaf (pC A p) (pC a p)
  have hbx := leaf (0) (pC be p)
  have hRt := leaf (pE R p) (pE r p)
  have hRx := leaf (pC R p) (pC r p)
  have hWt := leaf (pE W p) (pE w p)
  have hWx := leaf (pC W p) (pC w p)
  have N1 : (1 : ℝ) + 0 * n p = 1 := by ring1
  have A1 : A p + 0 * a p = A p := by ring1
  have R1 : R p + 0 * r p = R p := by ring1
  have iN : HasDerivAt (fun ε : ℝ => (1 + ε * n p)⁻¹) (-(n p)) 0 :=
    (hN.inv (by show (1 : ℝ) + 0 * n p ≠ 0; rw [N1]; exact one_ne_zero)).congr_deriv
      (by first | (rw [N1]; ring1) | ring1)
  have iA : HasDerivAt (fun ε : ℝ => (A p + ε * a p)⁻¹) (-(a p) * (A p)⁻¹ ^ 2) 0 :=
    (hA.inv (by show A p + 0 * a p ≠ 0; rw [A1]; exact hA0)).congr_deriv
      (by first | (rw [A1]; ring1) | ring1)
  have iR : HasDerivAt (fun ε : ℝ => (R p + ε * r p)⁻¹) (-(r p) * (R p)⁻¹ ^ 2) 0 :=
    (hR.inv (by show R p + 0 * r p ≠ 0; rw [R1]; exact hR0)).congr_deriv
      (by first | (rw [R1]; ring1) | ring1)
  have h : HasDerivAt (fun ε : ℝ => lagE l A R W n a be r w (ε, p)) _ 0 :=
    ((((((kk (2)).mul (hA)).mul (hN)).add (((((kk (2)).mul (hN)).mul (hsq (hRx))).add ((((kk (4)).mul (hR)).mul (hNx)).mul (hRx))).mul (iA))).sub ((((kk (2)).mul (hA)).mul (hsq ((hRt).sub ((hb).mul (hRx))))).mul (iN))).sub (((((kk (4)).mul (hR)).mul ((hRt).sub ((hb).mul (hRx)))).mul (((hAt).sub ((hAx).mul (hb))).sub ((hA).mul (hbx)))).mul (iN))).sub ((kk (4 * l ^ 2)).mul (((((hN).mul (hsq (hWx))).mul (iA)).sub (((hA).mul (hsq ((hWt).sub ((hb).mul (hWx))))).mul (iN))).add (((((hN).mul (hA)).mul (hsq ((kk (1)).sub (hsq (hW))))).mul (hsq (iR))).div_const 2)))
  refine h.congr_deriv ?_
  first | (simp only [N1, A1, R1]; ring1) | ring1

/-! ### 第一変分 -/

/-- 変分の被積分関数 Σ(変分 × 方程式)（定義） -/
noncomputable def varI (l : ℝ) (A R W n a be r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  n p * (A p * R p ^ 2 * aH l A R W p) + a p * (-4 * R p ^ 2 * aT l A R W p - R p ^ 2 * aH l A R W p)
    + be p * (-2 * A p ^ 2 * R p ^ 2 * aM l A R W p)
    + r p * (-4 * A p * R p * (aX l A R W p + aT l A R W p) - 2 * A p * R p * aH l A R W p)
    + w p * (-8 * l ^ 2 * aP A R W p)

/-- 定理（重）：dS₄/dε|₀ = (1/4G)∫∫ Σ(変分 × 方程式) dxdt。
    仮定：A, R, W は開集合 U で C² 級、長方形 K ⊆ U で A, R > 0、変分の台は内部、G, g ≠ 0、ℓ² = 4πG/g² -/
theorem first_variation_action (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 2 W U) {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p)
    {n a be r w : ℝ × ℝ → ℝ} (vn : IsVar t0 t1 x0 x1 n) (va : IsVar t0 t1 x0 x1 a) (vb : IsVar t0 t1 x0 x1 be)
    (vr' : IsVar t0 t1 x0 x1 r) (vw : IsVar t0 t1 x0 x1 w) :
    HasDerivAt (fun ε : ℝ => S4s G g (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (vr W w ε)
        t0 t1 x0 x1)
      (1 / (4 * G) * ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, varI l A R W n a be r w p) 0 := by
  have c2 : ∀ {f : ℝ × ℝ → ℝ}, IsVar t0 t1 x0 x1 f → ContDiffOn ℝ 2 f U := fun hf =>
    (show ContDiff ℝ 2 _ by exact_mod_cast contDiff_infty.mp hf.smooth 2).contDiffOn
  have hn := c2 vn
  have ha := c2 va
  have hbe := c2 vb
  have hr := c2 vr'
  have hw := c2 vw
  have o1 : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (1 : ℝ)) U := contDiffOn_const
  have o0 : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) U := contDiffOn_const
  have down : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 f U := fun hf => hf.of_le (by norm_num)
  -- 正の範囲 V
  have hU2 : IsOpen {z : ℝ × (ℝ × ℝ) | z.2 ∈ U} := hU.preimage continuous_snd
  have lN := lf_C1 (down o1) (down hn)
  have lA := lf_C1 (down hA) (down ha)
  have lR := lf_C1 (down hR) (down hr)
  have hV : IsOpen ((({z : ℝ × (ℝ × ℝ) | z.2 ∈ U} ∩ lf (fun _ => 1) n ⁻¹' Ioi 0)
      ∩ ({z : ℝ × (ℝ × ℝ) | z.2 ∈ U} ∩ lf A a ⁻¹' Ioi 0)) ∩ ({z : ℝ × (ℝ × ℝ) | z.2 ∈ U} ∩ lf R r ⁻¹' Ioi 0)) :=
    ((lN.continuousOn.isOpen_inter_preimage hU2 isOpen_Ioi).inter
      (lA.continuousOn.isOpen_inter_preimage hU2 isOpen_Ioi)).inter
      (lR.continuousOn.isOpen_inter_preimage hU2 isOpen_Ioi)
  obtain ⟨V, hVdef⟩ : ∃ V, V = ((({z : ℝ × (ℝ × ℝ) | z.2 ∈ U} ∩ lf (fun _ => 1) n ⁻¹' Ioi 0)
      ∩ ({z : ℝ × (ℝ × ℝ) | z.2 ∈ U} ∩ lf A a ⁻¹' Ioi 0)) ∩ ({z : ℝ × (ℝ × ℝ) | z.2 ∈ U} ∩ lf R r ⁻¹' Ioi 0)) :=
    ⟨_, rfl⟩
  rw [← hVdef] at hV
  have hVU : V ⊆ {z : ℝ × (ℝ × ℝ) | z.2 ∈ U} := by
    rw [hVdef]
    exact fun z hz => hz.2.1
  have VN : ∀ z ∈ V, 0 < lf (fun _ => 1) n z := by
    rw [hVdef]
    exact fun z hz => hz.1.1.2
  have VA : ∀ z ∈ V, 0 < lf A a z := by
    rw [hVdef]
    exact fun z hz => hz.1.2.2
  have VR : ∀ z ∈ V, 0 < lf R r z := by
    rw [hVdef]
    exact fun z hz => hz.2.2
  have V0 : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, ((0, p) : ℝ × (ℝ × ℝ)) ∈ V := by
    intro p hp
    rw [hVdef]
    have q1 : 0 < lf (fun _ => 1) n (0, p) := by
      show (0 : ℝ) < 1 + 0 * n p
      rw [zero_mul, add_zero]
      exact one_pos
    have q2 : 0 < lf A a (0, p) := by
      show 0 < A p + 0 * a p
      rw [zero_mul, add_zero]
      exact hA0 p (hK hp)
    have q3 : 0 < lf R r (0, p) := by
      show 0 < R p + 0 * r p
      rw [zero_mul, add_zero]
      exact hR0 p (hK hp)
    exact ⟨⟨⟨hK hp, q1⟩, ⟨hK hp, q2⟩⟩, ⟨hK hp, q3⟩⟩
  have hF : ContDiffOn ℝ 1 (lagE l A R W n a be r w) V := by
    have k : ∀ {f φ : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f U → ContDiffOn ℝ 1 φ U → ContDiffOn ℝ 1 (lf f φ) V :=
      fun hf hφ => (lf_C1 hf hφ).mono hVU
    have z1 : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (0 : ℝ)) U := contDiffOn_const
    exact lagR_C1 l (k (down o1) (down hn)) (k (down hA) (down ha)) (k (down o0) (down hbe)) (k (down hR) (down hr))
      (k (down hW) (down hw)) (k z1 (pC_C1 hU hn)) (k (pE_C1 hU hA) (pE_C1 hU ha)) (k (pC_C1 hU hA) (pC_C1 hU ha))
      (k z1 (pC_C1 hU hbe)) (k (pE_C1 hU hR) (pE_C1 hU hr)) (k (pC_C1 hU hR) (pC_C1 hU hr))
      (k (pE_C1 hU hW) (pE_C1 hU hw)) (k (pC_C1 hU hW) (pC_C1 hU hw)) (fun z hz => (VN z hz).ne')
      (fun z hz => (VA z hz).ne') (fun z hz => (VR z hz).ne')
  have hSm : MeasurableSet (Ioc t0 t1 ×ˢ Ioc x0 x1) := measurableSet_Ioc.prod measurableSet_Ioc
  have hSK : Ioc t0 t1 ×ˢ Ioc x0 x1 ⊆ Icc t0 t1 ×ˢ Icc x0 x1 :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hKc : IsCompact (Icc t0 t1 ×ˢ Icc x0 x1) := isCompact_Icc.prod isCompact_Icc
  have hder := param_deriv hV hF hKc hSK hSm V0
  -- 被積分関数の値
  have hval : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, fderiv ℝ (lagE l A R W n a be r w) (0, p) (1, 0)
      = varI l A R W n a be r w p + (pE (ThT l A R W a r w) p + pC (ThX l A R W n be r w) p) := by
    intro p hp
    have hd : DifferentiableAt ℝ (lagE l A R W n a be r w) (0, p) :=
      (hF.contDiffAt (hV.mem_nhds (V0 p hp))).differentiableAt le_rfl
    have h1 := HasFDerivAt.comp_hasDerivAt (l := lagE l A R W n a be r w)
      (f := fun s : ℝ => ((s, p) : ℝ × (ℝ × ℝ))) 0 hd.hasFDerivAt ((hasDerivAt_id' (0 : ℝ)).prod (hasDerivAt_const 0 p))
    have hAp := (hA0 p (hK hp)).ne'
    have hRp := (hR0 p (hK hp)).ne'
    have h2 := HasDerivAt.unique h1 (lagE_deriv l A R W n a be r w p hAp hRp)
    obtain ⟨u1, u2, u3, u4, u5⟩ := alpha_values hU l hA hR hW (hK hp) hAp hRp
    obtain ⟨y1, y2, -, -⟩ := Th_partials hU l hA hR hW hn ha hbe hr hw (hK hp) hAp
    refine h2.trans ?_
    unfold varI
    rw [u1, u2, u3, u4, u5, y1, y2]
    have k := alg_variation l (A p) (pE A p) (pC A p) (pE (pE A) p) (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p) (W p) (pE W p) (pC W p) (pE (pE W) p) (pC (pC W) p)
      (n p) (pE n p) (pC n p) (a p) (pE a p) (pC a p) (be p) (pE be p) (pC be p) (r p) (pE r p) (pC r p) (w p) (pE w p) (pC w p) hAp hRp
    linear_combination k
  -- Θ の発散の積分は 0
  have hTh : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1,
      ContDiffAt ℝ 1 (ThT l A R W a r w) p ∧ ContDiffAt ℝ 1 (ThX l A R W n be r w) p := fun p hp =>
    (Th_partials hU l hA hR hW hn ha hbe hr hw (hK hp) (hA0 p (hK hp)).ne').2.2
  have kTh : ContinuousOn (fun p => pE (ThT l A R W a r w) p + pC (ThX l A R W n be r w) p)
      (Icc t0 t1 ×ˢ Icc x0 x1) := fun p hp =>
    ((partial_contAt (hTh p hp).1 (1, 0)).add (partial_contAt (hTh p hp).2 (0, 1))).continuousWithinAt
  have zero_at : ∀ {f : ℝ × ℝ → ℝ}, IsVar t0 t1 x0 x1 f → ∀ p, p ∉ Ioo t0 t1 ×ˢ Ioo x0 x1 → f p = 0 :=
    fun hf p hp => (hf.eventually_zero hp).self_of_nhds
  have Tz : ∀ p, p ∉ Ioo t0 t1 ×ˢ Ioo x0 x1 → ThT l A R W a r w p = 0 ∧ ThX l A R W n be r w p = 0 := by
    intro p hp
    unfold ThT ThX
    rw [zero_at vn p hp, zero_at va p hp, zero_at vb p hp, zero_at vr' p hp, zero_at vw p hp]
    constructor <;> ring1
  have hdiv0 : ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, (pE (ThT l A R W a r w) p + pC (ThX l A R W n be r w) p) = 0 := by
    have hint : IntegrableOn (fun p => pE (ThT l A R W a r w) p + pC (ThX l A R W n be r w) p)
        (uIcc t0 t1 ×ˢ uIcc x0 x1) := by
      rw [uIcc_of_le ht, uIcc_of_le hx]
      exact kTh.integrableOn_compact hKc
    have hin : ∀ p ∈ Ioo (min t0 t1) (max t0 t1) ×ˢ Ioo (min x0 x1) (max x0 x1) \ (∅ : Set (ℝ × ℝ)),
        p ∈ Icc t0 t1 ×ˢ Icc x0 x1 := by
      intro p hp
      have h := hp.1
      rw [min_eq_left ht, max_eq_right ht, min_eq_left hx, max_eq_right hx] at h
      exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    have h := integral2_divergence_prod_of_hasFDerivWithinAt_off_countable (ThT l A R W a r w)
      (ThX l A R W n be r w) (fderiv ℝ (ThT l A R W a r w)) (fderiv ℝ (ThX l A R W n be r w)) t0 x0 t1 x1 ∅
      countable_empty
      (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact fun p hp => (hTh p hp).1.continuousAt.continuousWithinAt)
      (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact fun p hp => (hTh p hp).2.continuousAt.continuousWithinAt)
      (fun p hp => ((hTh p (hin p hp)).1.differentiableAt le_rfl).hasFDerivAt)
      (fun p hp => ((hTh p (hin p hp)).2.differentiableAt le_rfl).hasFDerivAt) hint
    rw [← (box_integral ht hx kTh).2]
    refine h.trans ?_
    have s1 : ∀ t : ℝ, ThX l A R W n be r w (t, x1) = 0 := fun t => (Tz (t, x1) fun q => lt_irrefl _ q.2.2).2
    have s2 : ∀ t : ℝ, ThX l A R W n be r w (t, x0) = 0 := fun t => (Tz (t, x0) fun q => lt_irrefl _ q.2.1).2
    have s3 : ∀ x : ℝ, ThT l A R W a r w (t1, x) = 0 := fun x => (Tz (t1, x) fun q => lt_irrefl _ q.1.2).1
    have s4 : ∀ x : ℝ, ThT l A R W a r w (t0, x) = 0 := fun x => (Tz (t0, x) fun q => lt_irrefl _ q.1.1).1
    simp only [s1, s2, s3, s4, intervalIntegral.integral_zero, sub_zero, add_zero]
  have hint2 : (∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, fderiv ℝ (lagE l A R W n a be r w) (0, p) (1, 0))
      = ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, varI l A R W n a be r w p := by
    have hG : ContinuousOn (fun p => fderiv ℝ (lagE l A R W n a be r w) (0, p) (1, 0)) (Icc t0 t1 ×ˢ Icc x0 x1) :=
      ((hF.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const).comp
        (continuous_const.prod_mk continuous_id).continuousOn fun p hp => V0 p hp
    have i1 : IntegrableOn (fun p => fderiv ℝ (lagE l A R W n a be r w) (0, p) (1, 0)) (Ioc t0 t1 ×ˢ Ioc x0 x1) :=
      (hG.integrableOn_compact hKc).mono_set hSK
    have i2 : IntegrableOn (fun p => pE (ThT l A R W a r w) p + pC (ThX l A R W n be r w) p)
        (Ioc t0 t1 ×ˢ Ioc x0 x1) := (kTh.integrableOn_compact hKc).mono_set hSK
    have e : (∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, varI l A R W n a be r w p)
        = ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, (fderiv ℝ (lagE l A R W n a be r w) (0, p) (1, 0)
          - (pE (ThT l A R W a r w) p + pC (ThX l A R W n be r w) p)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hSm] with p hp
      rw [hval p (hSK hp)]
      ring1
    rw [e, integral_sub i1 i2, hdiv0, sub_zero]
  rw [hint2] at hder
  -- 境界の積分は ε によらない
  have hbd : ∀ ε : ℝ, bdS (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) t0 t1 x0 x1
      = bdS (fun _ => 1) A (fun _ => 0) R t0 t1 x0 x1 := by
    intro ε
    have key : ∀ p, p ∉ Ioo t0 t1 ×ˢ Ioo x0 x1 →
        flT (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) p = flT (fun _ => 1) A (fun _ => 0) R p ∧
        flX (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) p
          = flX (fun _ => 1) A (fun _ => 0) R p := by
      intro p hp
      have ev : ∀ {f φ : ℝ × ℝ → ℝ}, IsVar t0 t1 x0 x1 φ → vr f φ ε =ᶠ[𝓝 p] f := by
        intro f φ hφ
        filter_upwards [hφ.eventually_zero hp] with q hq
        show f q + ε * φ q = f q
        rw [hq, mul_zero, add_zero]
      have e1 := ev (f := fun _ => 1) vn
      have e2 := ev (f := A) va
      have e3 := ev (f := fun _ => 0) vb
      have e4 := ev (f := R) vr'
      have hT : flT (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) p
          = flT (fun _ => 1) A (fun _ => 0) R p := by
        unfold flT
        dsimp only
        rw [pE_congr e4, pC_congr e4, pE_congr e2, pC_congr e2, pC_congr e3, e1.self_of_nhds, e2.self_of_nhds,
          e3.self_of_nhds, e4.self_of_nhds]
      refine ⟨hT, ?_⟩
      unfold flX
      dsimp only
      rw [hT]
      unfold flX0
      dsimp only
      rw [pC_congr e4, pC_congr e1, e1.self_of_nhds, e2.self_of_nhds, e3.self_of_nhds, e4.self_of_nhds]
    unfold bdS
    have s1 : ∀ t : ℝ, flX (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (t, x1)
        = flX (fun _ => 1) A (fun _ => 0) R (t, x1) := fun t => (key (t, x1) fun q => lt_irrefl _ q.2.2).2
    have s2 : ∀ t : ℝ, flX (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (t, x0)
        = flX (fun _ => 1) A (fun _ => 0) R (t, x0) := fun t => (key (t, x0) fun q => lt_irrefl _ q.2.1).2
    have s3 : ∀ x : ℝ, flT (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (t1, x)
        = flT (fun _ => 1) A (fun _ => 0) R (t1, x) := fun x => (key (t1, x) fun q => lt_irrefl _ q.1.2).1
    have s4 : ∀ x : ℝ, flT (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (t0, x)
        = flT (fun _ => 1) A (fun _ => 0) R (t0, x) := fun x => (key (t0, x) fun q => lt_irrefl _ q.1.1).1
    simp only [s1, s2, s3, s4]
  -- ε が小さいときの作用の式
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), S4s G g (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (vr W w ε)
      t0 t1 x0 x1 = 1 / (4 * G) * ((∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, lagE l A R W n a be r w (ε, p))
        + bdS (fun _ => 1) A (fun _ => 0) R t0 t1 x0 x1) := by
    have hsub : ({0} : Set ℝ) ×ˢ (Icc t0 t1 ×ˢ Icc x0 x1) ⊆ V := by
      rintro ⟨e, p⟩ ⟨he, hp⟩
      have he' : e = 0 := he
      subst he'
      exact V0 p hp
    obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hKc hV hsub
    filter_upwards [hu.mem_nhds (h0u rfl)] with ε hε
    have inV : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, ((ε, p) : ℝ × (ℝ × ℝ)) ∈ V := fun p hp => huv ⟨hε, hKv hp⟩
    rw [shift_action hU G g l hG hg hl (vr_C2 o1 hn ε) (vr_C2 hA ha ε) (vr_C2 o0 hbe ε) (vr_C2 hR hr ε)
      (vr_C2 hW hw ε) ht hx hK (fun p hp => VN _ (inV p hp)) (fun p hp => VA _ (inV p hp))
      (fun p hp => VR _ (inV p hp)), hbd ε]
    have e : (∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, lagS l (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε)
        (vr R r ε) (vr W w ε) p) = ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, lagE l A R W n a be r w (ε, p) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hSm] with p hp
      exact lagS_vr hU l hA hR hW hn ha hbe hr hw ε (hK (hSK hp))
    rw [e]
  exact ((hder.add_const (bdS (fun _ => 1) A (fun _ => 0) R t0 t1 x0 x1)).const_mul (1 / (4 * G))).congr_of_eventuallyEq
    hev

/-- 補題（重）：五つの式は U の上で連続。仮定：C² 級、A, R > 0 -/
theorem alpha_cont (hU : IsOpen U) (l : ℝ) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 2 W U) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p) :
    ContinuousOn (aH l A R W) U ∧ ContinuousOn (aM l A R W) U ∧ ContinuousOn (aP A R W) U ∧
    ContinuousOn (aX l A R W) U ∧ ContinuousOn (aT l A R W) U := by
  have gen : ∀ {cA cAt cAx cAtt cR cRt cRx cRtt cRtx cRxx cW cWt cWx cWtt cWxx ciA ciR : ℝ × ℝ → ℝ}, ContinuousOn cA U → ContinuousOn cAt U → ContinuousOn cAx U → ContinuousOn cAtt U → ContinuousOn cR U → ContinuousOn cRt U → ContinuousOn cRx U → ContinuousOn cRtt U → ContinuousOn cRtx U → ContinuousOn cRxx U → ContinuousOn cW U → ContinuousOn cWt U → ContinuousOn cWx U → ContinuousOn cWtt U → ContinuousOn cWxx U → ContinuousOn ciA U → ContinuousOn ciR U →
      ContinuousOn (fun q => -4*cA q^2*cWt q^2*ciA q^2*ciR q^2*l^2 + 4*cAt q*cRt q*ciA q*ciR q + 2*cAx q*cR q*cRx q*ciA q^3*ciR q^2 + 2*cAx q*cRx q*ciA q^3*ciR q - 2*cR q*cRxx q*ciA q^2*ciR q^2 + 2*cRt q^2*ciR q^2 - 2*cRx q^2*ciA q^2*ciR q^2 - 2*cRxx q*ciA q^2*ciR q - 2*cW q^4*ciR q^4*l^2 + 4*cW q^2*ciR q^4*l^2 - 4*cWx q^2*ciA q^2*ciR q^2*l^2 - 2*ciR q^4*l^2 + 2*ciR q^2) U ∧
      ContinuousOn (fun q => 4*cA q*cWt q*cWx q*ciA q^2*ciR q^2*l^2 - 2*cAt q*cRx q*ciA q^2*ciR q + 2*cRtx q*ciA q*ciR q) U ∧
      ContinuousOn (fun q => cA q*cW q^3*ciR q^2 - cA q*cW q*ciR q^2 + cA q*cWtt q + cAt q*cWt q + cAx q*cWx q*ciA q^2 - cWxx q*ciA q) U ∧
      ContinuousOn (fun q => 2*cA q^2*cWt q^2*ciA q^2*ciR q^2*l^2 - 2*cAt q*cRt q*ciA q*ciR q - cAtt q*ciA q - 2*cAx q*cRx q*ciA q^3*ciR q + 2*cRxx q*ciA q^2*ciR q - cW q^4*ciR q^4*l^2 + 2*cW q^2*ciR q^4*l^2 + 2*cWx q^2*ciA q^2*ciR q^2*l^2 - ciR q^4*l^2) U ∧
      ContinuousOn (fun q => -cAt q*cRt q*ciA q*ciR q - cAx q*cR q*cRx q*ciA q^3*ciR q^2 + cR q*cRxx q*ciA q^2*ciR q^2 - cRt q^2*ciR q^2 - cRtt q*ciR q + cRx q^2*ciA q^2*ciR q^2 + cW q^4*ciR q^4*l^2 - 2*cW q^2*ciR q^4*l^2 + ciR q^4*l^2 - ciR q^2) U := by
    intro cA cAt cAx cAtt cR cRt cRx cRtt cRtx cRxx cW cWt cWx cWtt cWxx ciA ciR hcA hcAt hcAx hcAtt hcR hcRt hcRx hcRtt hcRtx hcRxx hcW hcWt hcWx hcWtt hcWxx hciA hciR
    have kc : ∀ c : ℝ, ContinuousOn (fun _ : ℝ × ℝ => c) U := fun c => continuousOn_const
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ((((((((((((((((((kc (-4)).mul (hcA.pow 2)).mul (hcWt.pow 2)).mul (hciA.pow 2)).mul (hciR.pow 2)).mul ((kc l).pow 2)).add (((((kc 4).mul hcAt).mul hcRt).mul hciA).mul hciR)).add ((((((kc 2).mul hcAx).mul hcR).mul hcRx).mul (hciA.pow 3)).mul (hciR.pow 2))).add (((((kc 2).mul hcAx).mul hcRx).mul (hciA.pow 3)).mul hciR)).sub (((((kc 2).mul hcR).mul hcRxx).mul (hciA.pow 2)).mul (hciR.pow 2))).add (((kc 2).mul (hcRt.pow 2)).mul (hciR.pow 2))).sub ((((kc 2).mul (hcRx.pow 2)).mul (hciA.pow 2)).mul (hciR.pow 2))).sub ((((kc 2).mul hcRxx).mul (hciA.pow 2)).mul hciR)).sub ((((kc 2).mul (hcW.pow 4)).mul (hciR.pow 4)).mul ((kc l).pow 2))).add ((((kc 4).mul (hcW.pow 2)).mul (hciR.pow 4)).mul ((kc l).pow 2))).sub (((((kc 4).mul (hcWx.pow 2)).mul (hciA.pow 2)).mul (hciR.pow 2)).mul ((kc l).pow 2))).sub (((kc 2).mul (hciR.pow 4)).mul ((kc l).pow 2))).add ((kc 2).mul (hciR.pow 2)))
    · exact (((((((((kc 4).mul hcA).mul hcWt).mul hcWx).mul (hciA.pow 2)).mul (hciR.pow 2)).mul ((kc l).pow 2)).sub (((((kc 2).mul hcAt).mul hcRx).mul (hciA.pow 2)).mul hciR)).add ((((kc 2).mul hcRtx).mul hciA).mul hciR))
    · exact (((((((hcA.mul (hcW.pow 3)).mul (hciR.pow 2)).sub ((hcA.mul hcW).mul (hciR.pow 2))).add (hcA.mul hcWtt)).add (hcAt.mul hcWt)).add ((hcAx.mul hcWx).mul (hciA.pow 2))).sub (hcWxx.mul hciA))
    · exact ((((((((((((((kc 2).mul (hcA.pow 2)).mul (hcWt.pow 2)).mul (hciA.pow 2)).mul (hciR.pow 2)).mul ((kc l).pow 2)).sub (((((kc 2).mul hcAt).mul hcRt).mul hciA).mul hciR)).sub (hcAtt.mul hciA)).sub (((((kc 2).mul hcAx).mul hcRx).mul (hciA.pow 3)).mul hciR)).add ((((kc 2).mul hcRxx).mul (hciA.pow 2)).mul hciR)).sub (((hcW.pow 4).mul (hciR.pow 4)).mul ((kc l).pow 2))).add ((((kc 2).mul (hcW.pow 2)).mul (hciR.pow 4)).mul ((kc l).pow 2))).add (((((kc 2).mul (hcWx.pow 2)).mul (hciA.pow 2)).mul (hciR.pow 2)).mul ((kc l).pow 2))).sub ((hciR.pow 4).mul ((kc l).pow 2)))
    · exact ((((((((((((hcAt.neg.mul hcRt).mul hciA).mul hciR).sub ((((hcAx.mul hcR).mul hcRx).mul (hciA.pow 3)).mul (hciR.pow 2))).add (((hcR.mul hcRxx).mul (hciA.pow 2)).mul (hciR.pow 2))).sub ((hcRt.pow 2).mul (hciR.pow 2))).sub (hcRtt.mul hciR)).add (((hcRx.pow 2).mul (hciA.pow 2)).mul (hciR.pow 2))).add (((hcW.pow 4).mul (hciR.pow 4)).mul ((kc l).pow 2))).sub ((((kc 2).mul (hcW.pow 2)).mul (hciR.pow 4)).mul ((kc l).pow 2))).add ((hciR.pow 4).mul ((kc l).pow 2))).sub (hciR.pow 2))
  have iA : ContinuousOn (fun p => (A p)⁻¹) U := hA.continuousOn.inv₀ fun p hp => (hA0 p hp).ne'
  have iR : ContinuousOn (fun p => (R p)⁻¹) U := hR.continuousOn.inv₀ fun p hp => (hR0 p hp).ne'
  obtain ⟨g1, g2, g3, g4, g5⟩ := gen hA.continuousOn (pE_C1 hU hA).continuousOn (pC_C1 hU hA).continuousOn
    (pE_cont hU (pE_C1 hU hA)) hR.continuousOn (pE_C1 hU hR).continuousOn (pC_C1 hU hR).continuousOn
    (pE_cont hU (pE_C1 hU hR)) (pE_cont hU (pC_C1 hU hR)) (pC_cont hU (pC_C1 hU hR)) hW.continuousOn
    (pE_C1 hU hW).continuousOn (pC_C1 hU hW).continuousOn (pE_cont hU (pE_C1 hU hW)) (pC_cont hU (pC_C1 hU hW)) iA iR
  have v := fun p (hp : p ∈ U) => alpha_values hU l hA hR hW hp (hA0 p hp).ne' (hR0 p hp).ne'
  exact ⟨g1.congr fun p hp => (v p hp).1, g2.congr fun p hp => (v p hp).2.1, g3.congr fun p hp => (v p hp).2.2.1,
    g4.congr fun p hp => (v p hp).2.2.2.1, g5.congr fun p hp => (v p hp).2.2.2.2⟩

/-- α の五つの方程式が、長方形の内部で成り立つこと（定義） -/
def AlphaEqs (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  aH l A R W p = 0 ∧ aM l A R W p = 0 ∧ aP A R W p = 0 ∧ aX l A R W p = 0 ∧ aT l A R W p = 0

/-- IX.0（定理・重）：実際の 4 次元の作用 S₄ が、球対称なすべての変分に対して停留する
    ⇔ α の五つの方程式が長方形の内部で成り立つ。
    仮定：A, R, W は開集合 U で C² 級、A, R > 0、長方形 ⊆ U、G, g, ℓ ≠ 0、ℓ² = 4πG/g² -/
theorem first_variation_iff_alpha (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl0 : l ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 2 W U) {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p) :
    (∀ n a be r w : ℝ × ℝ → ℝ, IsVar t0 t1 x0 x1 n → IsVar t0 t1 x0 x1 a → IsVar t0 t1 x0 x1 be →
      IsVar t0 t1 x0 x1 r → IsVar t0 t1 x0 x1 w →
      HasDerivAt (fun ε : ℝ => S4s G g (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (vr W w ε)
        t0 t1 x0 x1) 0 0) ↔
    ∀ p ∈ Ioo t0 t1 ×ˢ Ioo x0 x1, AlphaEqs l A R W p := by
  have hOK : Ioo t0 t1 ×ˢ Ioo x0 x1 ⊆ U :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hK
  have hc : 1 / (4 * G) ≠ 0 := one_div_ne_zero (mul_ne_zero four_ne_zero hG)
  constructor
  · intro h
    have key : ∀ n a be r w : ℝ × ℝ → ℝ, IsVar t0 t1 x0 x1 n → IsVar t0 t1 x0 x1 a → IsVar t0 t1 x0 x1 be →
        IsVar t0 t1 x0 x1 r → IsVar t0 t1 x0 x1 w →
        ∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, varI l A R W n a be r w p = 0 := by
      intro n a be r w vn va vb vr' vw
      have e := (first_variation_action hU G g l hG hg hl hA hR hW ht hx hK hA0 hR0 vn va vb vr' vw).unique
        (h n a be r w vn va vb vr' vw)
      exact (mul_eq_zero.mp e).resolve_left hc
    obtain ⟨cH, cM, cP, cX, cT⟩ := alpha_cont hU l hA hR hW hA0 hR0
    have cA := hA.continuousOn
    have cR := hR.continuousOn
    have z := isVar_zero t0 t1 x0 x1
    have r1 := fundamental_lemma (f := fun p => A p * R p ^ 2 * aH l A R W p)
      (((cA.mul (cR.pow 2)).mul cH).mono hOK) fun φ hφ => by
        refine Eq.trans ?_ (key φ _ _ _ _ hφ z z z z)
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        show φ p * (A p * R p ^ 2 * aH l A R W p) = varI l A R W φ _ _ _ _ p
        unfold varI
        ring1
    have r2 := fundamental_lemma (f := fun p => -4 * R p ^ 2 * aT l A R W p - R p ^ 2 * aH l A R W p)
      ((((continuousOn_const.mul (cR.pow 2)).mul cT).sub ((cR.pow 2).mul cH)).mono hOK) fun φ hφ => by
        refine Eq.trans ?_ (key _ φ _ _ _ z hφ z z z)
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        show φ p * (-4 * R p ^ 2 * aT l A R W p - R p ^ 2 * aH l A R W p) = varI l A R W _ φ _ _ _ p
        unfold varI
        ring1
    have r3 := fundamental_lemma (f := fun p => -2 * A p ^ 2 * R p ^ 2 * aM l A R W p)
      ((((continuousOn_const.mul (cA.pow 2)).mul (cR.pow 2)).mul cM).mono hOK) fun φ hφ => by
        refine Eq.trans ?_ (key _ _ φ _ _ z z hφ z z)
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        show φ p * (-2 * A p ^ 2 * R p ^ 2 * aM l A R W p) = varI l A R W _ _ φ _ _ p
        unfold varI
        ring1
    have r4 := fundamental_lemma
      (f := fun p => -4 * A p * R p * (aX l A R W p + aT l A R W p) - 2 * A p * R p * aH l A R W p)
      (((((continuousOn_const.mul cA).mul cR).mul (cX.add cT)).sub (((continuousOn_const.mul cA).mul cR).mul cH)).mono
        hOK) fun φ hφ => by
        refine Eq.trans ?_ (key _ _ _ φ _ z z z hφ z)
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        show φ p * (-4 * A p * R p * (aX l A R W p + aT l A R W p) - 2 * A p * R p * aH l A R W p)
          = varI l A R W _ _ _ φ _ p
        unfold varI
        ring1
    have r5 := fundamental_lemma (f := fun p => -8 * l ^ 2 * aP A R W p)
      ((continuousOn_const.mul cP).mono hOK) fun φ hφ => by
        refine Eq.trans ?_ (key _ _ _ _ φ z z z z hφ)
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        show φ p * (-8 * l ^ 2 * aP A R W p) = varI l A R W _ _ _ _ φ p
        unfold varI
        ring1
    intro p hp
    have hAp := (hA0 p (hOK hp)).ne'
    have hRp := (hR0 p (hOK hp)).ne'
    have hR2 : R p ^ 2 ≠ 0 := pow_ne_zero 2 hRp
    have q1 : aH l A R W p = 0 := (mul_eq_zero.mp (r1 p hp)).resolve_left (mul_ne_zero hAp hR2)
    have q3 : aM l A R W p = 0 := (mul_eq_zero.mp (r3 p hp)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hAp)) hR2)
    have q5 : aP A R W p = 0 := (mul_eq_zero.mp (r5 p hp)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0))
    have e2 : -4 * R p ^ 2 * aT l A R W p - R p ^ 2 * aH l A R W p = 0 := r2 p hp
    have e4 : -4 * A p * R p * (aX l A R W p + aT l A R W p) - 2 * A p * R p * aH l A R W p = 0 := r4 p hp
    have q2 : aT l A R W p = 0 := by
      rw [q1] at e2
      have h1 : R p ^ 2 * aT l A R W p = 0 := by linear_combination (-1 / 4 : ℝ) * e2
      exact (mul_eq_zero.mp h1).resolve_left hR2
    have q4 : aX l A R W p = 0 := by
      rw [q1, q2] at e4
      have h1 : A p * R p * aX l A R W p = 0 := by linear_combination (-1 / 4 : ℝ) * e4
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hAp hRp)
    exact ⟨q1, q3, q5, q4, q2⟩
  · intro h n a be r w vn va vb vr' vw
    have e := first_variation_action hU G g l hG hg hl hA hR hW ht hx hK hA0 hR0 vn va vb vr' vw
    have z : (∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, varI l A R W n a be r w p) = 0 := by
      have hz : ∀ p, varI l A R W n a be r w p = 0 := by
        intro p
        unfold varI
        by_cases hp : p ∈ Ioo t0 t1 ×ˢ Ioo x0 x1
        · obtain ⟨q1, q2, q3, q4, q5⟩ := h p hp
          rw [q1, q2, q3, q4, q5]
          ring1
        · have zv : ∀ {f : ℝ × ℝ → ℝ}, IsVar t0 t1 x0 x1 f → f p = 0 := fun hf =>
            (hf.eventually_zero hp).self_of_nhds
          rw [zv vn, zv va, zv vb, zv vr', zv vw]
          ring1
      simp only [hz, integral_zero]
    rw [z, mul_zero] at e
    exact e

end CFT.ReducedAction
