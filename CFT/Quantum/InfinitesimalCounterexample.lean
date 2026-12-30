/-
  VI.6：稠密な定義域の上の無限小の交換関係だけでは、積分した形は出ない（反例）。

  L²(ℝ, du) で、V(w)f(u) = f(u + w)、k̂ = κ(u) の掛け算、κ(u) = e^u（u < 0）、2e^u（u ≥ 0）とおく。D̂ = iħ d/du と k̂ は自己共役で k̂ > 0。
  𝒟 = C_c^∞(ℝ ∖ {0}) は稠密で、k̂ でも D̂ でも不変で、その上で [D̂, k̂] = iħk̂。それでも V(u)T(t) = T(e^u t)V(u) は成り立たない
  （u = 0 をまたぐ平行移動で κ が 2 倍とぶ）。だから、この k̂、D̂ を与える表現（`Rep`）はない（`infinitesimal_not_enough`）。
  𝒟 は D̂ の芯ではない（芯の上の無限小の形で十分かは扱わない）。この k̂、D̂ の組が既約かどうかも述べない。
  レゾルベントの交換関係 [D̂, R] = −iħR(1 − R)（`commutator_iff`）は、この例を正しく除く。
-/
import CFT.Quantum.StoneHeadline
import CFT.Quantum.AffineDilation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-! ### 可測関数の掛け算 -/

/-- 掛ける関数：可測で大きさ 1 以下（定義） -/
abbrev MSym : Type := {m : ℝ → ℂ // Measurable m ∧ ∀ u, ‖m u‖ ≤ 1}

theorem mulM_mem (m : MSym) (f : L2R) : Memℒp (fun u => m.1 u * f u) 2 volume :=
  (Lp.memℒp f).of_le (m.2.1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun u => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (m.2.2 u))

/-- 掛け算の作用素（定義） -/
noncomputable def mulM (m : MSym) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => (mulM_mem m f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(mulM_mem m (f + g)).coeFn_toLp, (mulM_mem m f).coeFn_toLp, (mulM_mem m g).coeFn_toLp,
          Lp.coeFn_add ((mulM_mem m f).toLp _) ((mulM_mem m g).toLp _), Lp.coeFn_add f g] with u h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(mulM_mem m (c • f)).coeFn_toLp, (mulM_mem m f).coeFn_toLp,
          Lp.coeFn_smul c ((mulM_mem m f).toLp _), Lp.coeFn_smul c f] with u h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(mulM_mem m f).coeFn_toLp] with u h
      show ‖((mulM_mem m f).toLp _ : L2R) u‖ ≤ ‖f u‖
      rw [h, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (m.2.2 u)

theorem mulM_coe (m : MSym) (f : L2R) : mulM m f =ᵐ[volume] fun u => m.1 u * f u := (mulM_mem m f).coeFn_toLp

theorem mulM_le (m : MSym) (f : L2R) : ‖mulM m f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [mulM_coe m f] with u h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.2.2 u)

theorem mulM_mul {m n l : MSym} (h : ∀ u, l.1 u = m.1 u * n.1 u) (f : L2R) : mulM l f = mulM m (mulM n f) := by
  refine Lp.ext ?_
  filter_upwards [mulM_coe l f, mulM_coe m (mulM n f), mulM_coe n f] with u h1 h2 h3
  rw [h1, h2, h3, h, mul_assoc]

theorem mulM_one {m : MSym} (h : ∀ u, m.1 u = 1) (f : L2R) : mulM m f = f := by
  refine Lp.ext ?_
  filter_upwards [mulM_coe m f] with u h1
  rw [h1, h, one_mul]

/-- 各点で収束する掛け算は強収束する -/
theorem mulM_lim {l : Filter ℝ} [l.IsCountablyGenerated] {m : ℝ → MSym} {n : ℝ → ℂ} {f g : L2R}
    (nb : ∀ u, ‖n u‖ ≤ 1) (hg : g =ᵐ[volume] fun u => n u * f u)
    (h : ∀ u, Tendsto (fun t => (m t).1 u) l (𝓝 (n u))) : Tendsto (fun t => mulM (m t) f) l (𝓝 g) := by
  have e : ∀ t, ‖mulM (m t) f - g‖ ^ 2 = ∫ u, (‖(m t).1 u - n u‖ * ‖f u‖) ^ 2 := fun t => by
    rw [norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulM (m t) f) g, mulM_coe (m t) f, hg] with u h1 h2 h3
    show ‖(mulM (m t) f - g : L2R) u‖ ^ 2 = _
    rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul]
  have fi : Integrable (fun u => ‖f u‖ ^ 2) := (memℒp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memℒp f)
  have lim : Tendsto (fun t => ∫ u, (‖(m t).1 u - n u‖ * ‖f u‖) ^ 2) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => 4 * ‖f u‖ ^ 2) ?_ ?_ (fi.const_mul 4) ?_
    · refine Eventually.of_forall fun t => ?_
      have a : AEStronglyMeasurable (fun u => (mulM (m t) f - g : L2R) u) volume := Lp.aestronglyMeasurable _
      refine (a.norm.pow 2).congr ?_
      filter_upwards [Lp.coeFn_sub (mulM (m t) f) g, mulM_coe (m t) f, hg] with u h1 h2 h3
      show ‖(mulM (m t) f - g : L2R) u‖ ^ 2 = _
      rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul]
    · refine Eventually.of_forall fun t => Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have b : ‖(m t).1 u - n u‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [(m t).2.2 u, nb u])
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg ((m t).1 u - n u)]) (sq_nonneg _)
    · refine Eventually.of_forall fun u => ?_
      have k := ((tendsto_iff_norm_sub_tendsto_zero.mp (h u)).mul_const ‖f u‖).pow 2
      simpa using k
  rw [integral_zero] at lim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have s := (Real.continuous_sqrt.tendsto 0).comp lim
  rw [Real.sqrt_zero] at s
  refine s.congr fun t => ?_
  show Real.sqrt (∫ u, (‖(m t).1 u - n u‖ * ‖f u‖) ^ 2) = _
  rw [← e t, Real.sqrt_sq (norm_nonneg _)]
/-! ### κ と 𝒟 -/

/-- κ(u) = e^u（u < 0）、2e^u（u ≥ 0）（定義） -/
noncomputable def kap (u : ℝ) : ℝ := if u < 0 then rexp u else 2 * rexp u

theorem kap_pos (u : ℝ) : 0 < kap u := by
  unfold kap
  split_ifs <;> positivity

theorem kap_meas : Measurable kap := Measurable.ite measurableSet_Iio Real.measurable_exp (Real.measurable_exp.const_mul 2)

/-- e^{−|t|κ}（定義） -/
noncomputable def ek (t : ℝ) : MSym := ⟨fun u => ((rexp (-(|t| * kap u)) : ℝ) : ℂ),
  Complex.measurable_ofReal.comp (Real.measurable_exp.comp (kap_meas.const_mul _).neg), fun u => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (kap_pos u).le))⟩

theorem ek_apply {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : (ek t).1 u = ((rexp (-(t * kap u)) : ℝ) : ℂ) := by
  show ((rexp (-(|t| * kap u)) : ℝ) : ℂ) = _
  rw [abs_of_nonneg ht]

/-- T(t) = e^{−tκ}（定義） -/
noncomputable def TK (t : ℝ) : L2R →L[ℂ] L2R := mulM (ek t)

theorem TK_cs : Cs TK where
  zero := fun x => mulM_one (fun u => by rw [ek_apply le_rfl, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one]) x
  add := fun s t hs ht x => (mulM_mul (fun u => by
    rw [ek_apply (add_nonneg hs ht), ek_apply hs, ek_apply ht, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring) x).symm
  le := fun t _ x => mulM_le _ x
  cont := fun f => Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t => by
    refine mulM_lim (n := (ek t).1) (ek t).2.2 (mulM_coe _ f) fun u => ?_
    have c : Continuous fun t : ℝ => ((rexp (-(|t| * kap u)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_abs.mul continuous_const).neg)
    exact c.tendsto t)

theorem TK_symm (t : ℝ) (f g : L2R) : (inner (TK t f) g : ℂ) = inner f (TK t g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulM_coe (ek t) f, mulM_coe (ek t) g] with u h1 h2
  show (inner (mulM (ek t) f u) (g u) : ℂ) = inner (f u) (mulM (ek t) g u)
  rw [h1, h2]
  show (inner (((rexp (-(|t| * kap u)) : ℝ) : ℂ) * f u) (g u) : ℂ) = inner (f u) (((rexp (-(|t| * kap u)) : ℝ) : ℂ) * g u)
  rw [inner_mulL, inner_mulR, Complex.conj_ofReal]

theorem TK_lim (f : L2R) : Tendsto (fun t => TK t f) atTop (𝓝 0) := by
  refine mulM_lim (n := fun _ => 0) (fun u => by rw [norm_zero]; exact zero_le_one) ?_ fun u => ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h
    rw [h, Pi.zero_apply, zero_mul]
  · have a : Tendsto (fun t : ℝ => |t| * kap u) atTop atTop := tendsto_abs_atTop_atTop.atTop_mul_const (kap_pos u)
    have b := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp a)
    rw [Complex.ofReal_zero] at b
    exact b

theorem tr_ug : Ug tr where
  zero := S.V_zero
  add := S.V_add
  norm := S.V_norm
  cont := S.V_cont

/-- 滑らかで台がコンパクト、0 の近くで 0（定義） -/
structure Cl (g : ℝ → ℂ) : Prop where
  sm : ∀ n : ℕ, ContDiff ℝ n g
  cs : HasCompactSupport g
  z : g =ᶠ[𝓝 0] fun _ => 0

theorem Cl.cont {g : ℝ → ℂ} (h : Cl g) : Continuous g := (h.sm 0).continuous
theorem Cl.mem {g : ℝ → ℂ} (h : Cl g) : Memℒp g 2 volume := h.cont.memℒp_of_hasCompactSupport h.cs
theorem Cl.dif {g : ℝ → ℂ} (h : Cl g) : Differentiable ℝ g := (h.sm 1).differentiable (by norm_num)

theorem Cl.d {g : ℝ → ℂ} (h : Cl g) : Cl (deriv g) where
  sm := fun n => ContDiff.iterate_deriv' n 1 (h.sm (n + 1))
  cs := h.cs.deriv
  z := by
    have k := h.z.deriv
    rwa [show deriv (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext fun x => deriv_const x _] at k

theorem Cl.add {g h : ℝ → ℂ} (a : Cl g) (b : Cl h) : Cl fun u => g u + h u where
  sm := fun n => (a.sm n).add (b.sm n)
  cs := HasCompactSupport.add a.cs b.cs
  z := by
    filter_upwards [a.z, b.z] with u h1 h2
    rw [h1, h2, add_zero]

theorem Cl.mulc {g : ℝ → ℂ} (a : Cl g) (c : ℂ) : Cl fun u => c * g u where
  sm := fun n => contDiff_const.mul (a.sm n)
  cs := HasCompactSupport.mul_left a.cs
  z := by
    filter_upwards [a.z] with u h1
    rw [h1, mul_zero]

/-- κ は 0 の外で滑らか -/
theorem kap_loc {x : ℝ} (hx : x ≠ 0) : ∃ c : ℂ, (fun u => (kap u : ℂ)) =ᶠ[𝓝 x] fun u => c * Complex.exp u := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [gt_mem_nhds h] with u hu
    show ((kap u : ℝ) : ℂ) = _
    unfold kap
    rw [if_pos hu, one_mul, Complex.ofReal_exp]
  · refine ⟨2, ?_⟩
    filter_upwards [lt_mem_nhds h] with u hu
    show ((kap u : ℝ) : ℂ) = _
    unfold kap
    rw [if_neg (not_lt.2 hu.le)]
    push_cast
    rfl

theorem cexp_deriv (c : ℂ) (x : ℝ) : HasDerivAt (fun u : ℝ => c * Complex.exp u) (c * Complex.exp x) x :=
  ((Complex.hasDerivAt_exp x).comp_ofReal).const_mul c

theorem Cl.k {g : ℝ → ℂ} (a : Cl g) : Cl fun u => (kap u : ℂ) * g u where
  sm := fun n => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x = 0
    · rw [hx]
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [a.z] with u h
      rw [h, mul_zero]
    · obtain ⟨c, hc⟩ := kap_loc hx
      have s : ContDiff ℝ n fun u : ℝ => c * Complex.exp u := contDiff_const.mul (Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff)
      refine (s.contDiffAt.mul (a.sm n).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hc] with u h
      rw [h]
  cs := HasCompactSupport.mul_left a.cs
  z := by
    filter_upwards [a.z] with u h1
    rw [h1, mul_zero]

/-- (κg)′ = κg + κg′ -/
theorem kap_leib {g : ℝ → ℂ} (a : Cl g) (x : ℝ) : deriv (fun u => (kap u : ℂ) * g u) x = kap x * g x + kap x * deriv g x := by
  by_cases hx : x = 0
  · rw [hx, a.k.d.z.self_of_nhds, a.z.self_of_nhds, a.d.z.self_of_nhds]
    simp
  · obtain ⟨c, hc⟩ := kap_loc hx
    have e : (fun u => (kap u : ℂ) * g u) =ᶠ[𝓝 x] fun u => c * Complex.exp u * g u := by
      filter_upwards [hc] with u h
      rw [h]
    have hc' : (kap x : ℂ) = c * Complex.exp x := hc.self_of_nhds
    rw [e.deriv_eq, ((cexp_deriv c x).mul (a.dif x).hasDerivAt).deriv, hc']

/-- 𝒟 = C_c^∞(ℝ ∖ {0})（定義） -/
noncomputable def D0 : Submodule ℂ L2R where
  carrier := {f | ∃ g, Cl g ∧ f =ᵐ[volume] g}
  zero_mem' := ⟨fun _ => 0, ⟨fun _ => contDiff_const, HasCompactSupport.zero, EventuallyEq.rfl⟩, Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := by
    rintro f f' ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
    refine ⟨_, hg.add hg', ?_⟩
    filter_upwards [h1, h2, Lp.coeFn_add f f'] with u k1 k2 k3
    rw [k3, Pi.add_apply, k1, k2]
  smul_mem' := by
    rintro c f ⟨g, hg, h1⟩
    refine ⟨_, hg.mulc c, ?_⟩
    filter_upwards [h1, Lp.coeFn_smul c f] with u k1 k3
    rw [k3, Pi.smul_apply, k1, smul_eq_mul]

/-- 補題（中）：k̂ は κ の掛け算 -/
theorem genT_cl {g : ℝ → ℂ} (a : Cl g) {f F : L2R} (h1 : f =ᵐ[volume] g) (h2 : F =ᵐ[volume] fun u => (kap u : ℂ) * g u) : Gen TK f F := by
  set Q : L2R := a.k.k.mem.toLp _
  have hQ : Q =ᵐ[volume] fun u => (kap u : ℂ) * ((kap u : ℂ) * g u) := a.k.k.mem.coeFn_toLp
  have b : ∀ t : ℝ, 0 < t → ‖((t⁻¹ : ℝ) : ℂ) • (f - TK t f) - F‖ ≤ t * ‖Q‖ := fun t ht => by
    have e : t * ‖Q‖ = ‖((t : ℝ) : ℂ) • Q‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [e]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h1, h2, hQ, Lp.coeFn_smul ((t : ℝ) : ℂ) Q, Lp.coeFn_sub (((t⁻¹ : ℝ) : ℂ) • (f - TK t f)) F,
      Lp.coeFn_smul ((t⁻¹ : ℝ) : ℂ) (f - TK t f), Lp.coeFn_sub f (TK t f), mulM_coe (ek t) f] with u k1 k2 k3 k4 k5 k6 k7 k8
    have k8' : TK t f u = (ek t).1 u * f u := k8
    rw [k4, k5, Pi.sub_apply, k6, Pi.smul_apply, Pi.smul_apply, k7, Pi.sub_apply, k8', k1, k2, k3, ek_apply ht.le, smul_eq_mul, smul_eq_mul]
    set s := t * kap u
    have s0 : 0 ≤ s := mul_nonneg ht.le (kap_pos u).le
    have e1 : ((t⁻¹ : ℝ) : ℂ) * (g u - ((rexp (-s) : ℝ) : ℂ) * g u) - (kap u : ℂ) * g u = ((t⁻¹ * (1 - rexp (-s) - s) : ℝ) : ℂ) * g u := by
      have q : (kap u : ℂ) = ((t⁻¹ * s : ℝ) : ℂ) := by
        congr 1
        show kap u = t⁻¹ * (t * kap u)
        rw [inv_mul_cancel_left₀ ht.ne']
      rw [q]
      push_cast
      ring
    have e2 : (t : ℂ) * ((kap u : ℂ) * ((kap u : ℂ) * g u)) = ((t⁻¹ * s ^ 2 : ℝ) : ℂ) * g u := by
      have q : t⁻¹ * s ^ 2 = t * (kap u * kap u) := by
        show t⁻¹ * (t * kap u) ^ 2 = _
        field_simp
        ring
      rw [q]
      push_cast
      ring
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (sq_nonneg s), Real.norm_eq_abs, abs_le]
    have l1 : 1 - s ≤ rexp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have l2 : rexp (-s) ≤ 1 - s + s ^ 2 := by
      have m : 1 + s ≤ rexp s := by linarith [Real.add_one_le_exp s]
      have m2 : rexp (-s) * rexp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have m3 : rexp (-s) * (1 + s) ≤ 1 := (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le).trans_eq m2
      have m4 : 1 ≤ (1 - s + s ^ 2) * (1 + s) := by nlinarith [pow_nonneg s0 3]
      exact le_of_mul_le_mul_right (m3.trans m4) (by linarith)
    constructor <;> linarith
  have l : Tendsto (fun t : ℝ => t * ‖Q‖) (𝓝[>] 0) (𝓝 0) := by
    have k : Tendsto (fun t : ℝ => t * ‖Q‖) (𝓝 0) (𝓝 (0 * ‖Q‖)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at k
    exact k.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ l)
  filter_upwards [self_mem_nhdsWithin] with t ht using b t ht

theorem genV_cl {g : ℝ → ℂ} (a : Cl g) {f F : L2R} (h1 : f =ᵐ[volume] g) (h2 : F =ᵐ[volume] fun u => (-1 : ℂ) * deriv g u) : Gen tr f F := by
  have k : Gen S.V f (-(-F)) := S_gen_V (G := -F) (a.sm 1) a.cs h1 (by
    filter_upwards [h2, Lp.coeFn_neg F] with u k1 k2
    rw [k2, Pi.neg_apply, k1]
    ring)
  rwa [neg_neg] at k

/-- 補題（重）：𝒟 は稠密 -/
theorem D0_dense : Dense (D0 : Set L2R) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have li : LocallyIntegrable (fun u => (starRingEnd ℂ) (w u)) (volume : Measure ℝ) :=
    ((Lp.memℒp w).of_le (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
      (Eventually.of_forall fun u => (RCLike.norm_conj (w u)).le) : Memℒp (fun u => (starRingEnd ℂ) (w u)) 2 _).locallyIntegrable one_le_two
  have op : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have z := op.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (li.locallyIntegrableOn _) fun g g1 g2 g3 => ?_
  · refine Lp.ext ?_
    have n0 : ∀ᵐ u : ℝ, u ≠ 0 := by
      refine (ae_iff).2 ?_
      simp
    filter_upwards [z, n0, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u a b c
    rw [c]
    exact (map_eq_zero (starRingEnd ℂ)).1 (a b)
  · have cl : Cl fun u => ((g u : ℝ) : ℂ) := by
      refine ⟨fun n => Complex.ofRealCLM.contDiff.comp (g1.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))),
        g2.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero, ?_⟩
      have nm : (0 : ℝ) ∉ tsupport g := fun h => g3 h rfl
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds nm] with u hu
      rw [image_eq_zero_of_nmem_tsupport hu, Complex.ofReal_zero]
    have o := (Submodule.mem_orthogonal' _ _).1 hw (cl.mem.toLp _) ⟨_, cl, cl.mem.coeFn_toLp⟩
    rw [L2.inner_def] at o
    rw [← o]
    refine integral_congr_ae ?_
    filter_upwards [cl.mem.coeFn_toLp] with u a
    rw [a, RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- 補題（重）：積分した形は成り立たない -/
theorem not_intComm : ¬IntComm TK tr := by
  intro h
  set f : L2R := indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ)
  have hf : f =ᵐ[volume] (Icc (0 : ℝ) 1).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  have k : tr 1 (TK 1 f) = TK (rexp 1 * 1) (tr 1 f) := congrArg (fun A : L2R →L[ℂ] L2R => A f) (h 1 1 zero_le_one)
  have a : ∀ᵐ u : ℝ, u ∈ Ioo (-1 : ℝ) 0 → False := by
    filter_upwards [tr_coe 1 (TK 1 f), ae_shift (mulM_coe (ek 1) f) 1, mulM_coe (ek (rexp 1 * 1)) (tr 1 f), tr_coe 1 f, ae_shift hf 1] with u h1 h2 h3 h4 h5 hu
    have e1 : tr 1 (TK 1 f) u = ((rexp (-(1 * kap (u + 1))) : ℝ) : ℂ) := by
      have h2' : TK 1 f (u + 1) = (ek 1).1 (u + 1) * f (u + 1) := h2
      rw [h1, h2', h5, indicator_of_mem (show u + 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith [hu.2]⟩), ek_apply zero_le_one, mul_one]
    have e2 : TK (rexp 1 * 1) (tr 1 f) u = ((rexp (-(rexp 1 * 1 * kap u)) : ℝ) : ℂ) := by
      have h3' : TK (rexp 1 * 1) (tr 1 f) u = (ek (rexp 1 * 1)).1 u * tr 1 f u := h3
      rw [h3', h4, h5, indicator_of_mem (show u + 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        ek_apply (by positivity), mul_one]
    rw [k, e2] at e1
    have e3 := Real.exp_injective (Complex.ofReal_injective e1)
    have k1 : kap (u + 1) = 2 * (rexp 1 * rexp u) := by
      unfold kap
      rw [if_neg (not_lt.2 (by linarith [hu.1])), Real.exp_add, mul_comm (rexp u)]
    have k2 : kap u = rexp u := by
      unfold kap
      rw [if_pos hu.2]
    rw [k1, k2] at e3
    have p : 0 < rexp 1 * rexp u := by positivity
    linarith
  have v : volume (Ioo (-1 : ℝ) 0) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 a)
    exact fun q => q hu
  rw [Real.volume_Ioo] at v
  norm_num at v

/-- 定理（重・主、反例）：自己共役な k̂ > 0 と D̂ が、稠密で両方で不変な 𝒟 の上で [D̂, k̂] = iħk̂ をみたしても、それを与える表現はないことがある -/
theorem infinitesimal_not_enough {hb : ℝ} (h0 : hb ≠ 0) : ∃ k D : L2R →ₗ.[ℂ] L2R, IsSelfAdjoint k ∧ IsSelfAdjoint D ∧
    (∀ x : k.domain, 0 ≤ (inner (x : L2R) (k x) : ℂ).re) ∧ (∀ x : k.domain, k x = 0 → x = 0) ∧
    (∃ E : Submodule ℂ L2R, Dense (E : Set L2R) ∧ ∀ x ∈ E, ∃ (m : x ∈ k.domain) (n : x ∈ D.domain) (m' : D ⟨x, n⟩ ∈ k.domain) (n' : k ⟨x, m⟩ ∈ D.domain),
      k ⟨x, m⟩ ∈ E ∧ D ⟨x, n⟩ ∈ E ∧ D ⟨k ⟨x, m⟩, n'⟩ - k ⟨D ⟨x, n⟩, m'⟩ = (Complex.I * hb) • k ⟨x, m⟩) ∧
    ¬∃ R : Rep L2R, khat R = k ∧ dhat R hb = D := by
  have T0 : ∀ y, Gen TK y 0 → y = 0 := gen_ker_zero TK_cs TK_lim
  refine ⟨genP TK 1, genP tr (-(Complex.I * hb)), genT_sa TK_cs fun t _ => TK_symm t, genV_sa tr_ug h0, fun x => ?_, fun x hx => ?_,
    ⟨D0, D0_dense, ?_⟩, ?_⟩
  · obtain ⟨y, g, e⟩ := genP_spec x
    rw [e, one_smul]
    exact gen_accretive TK_cs g
  · obtain ⟨y, g, e⟩ := genP_spec x
    rw [e, one_smul] at hx
    rw [hx] at g
    exact Subtype.ext (T0 _ g)
  · rintro f ⟨g, hg, h1⟩
    set y : L2R := hg.k.mem.toLp _
    have hy : y =ᵐ[volume] fun u => (kap u : ℂ) * g u := hg.k.mem.coeFn_toLp
    have cd : Cl fun u => (-1 : ℂ) * deriv g u := hg.d.mulc (-1)
    set z : L2R := cd.mem.toLp _
    have hz : z =ᵐ[volume] fun u => (-1 : ℂ) * deriv g u := cd.mem.coeFn_toLp
    set v : L2R := cd.k.mem.toLp _
    have hv : v =ᵐ[volume] fun u => (kap u : ℂ) * ((-1 : ℂ) * deriv g u) := cd.k.mem.coeFn_toLp
    have G1 : Gen TK f y := genT_cl hg h1 hy
    have G2 : Gen tr f z := genV_cl hg h1 hz
    have G3 : Gen TK z v := genT_cl cd hz hv
    have G4 : Gen tr y (v - y) := genV_cl hg.k hy (by
      filter_upwards [Lp.coeFn_sub v y, hv, hy] with u a1 a2 a3
      rw [a1, Pi.sub_apply, a2, a3, kap_leib hg]
      ring)
    have p1 : genP TK 1 ⟨f, genP_mem G1⟩ = y := (genP_eq' G1 _).trans (one_smul _ _)
    have p2 : genP tr (-(Complex.I * hb)) ⟨f, genP_mem G2⟩ = -(Complex.I * hb) • z := genP_eq' G2 _
    have mz : -(Complex.I * hb) • z ∈ (genP TK 1).domain := (genP TK 1).domain.smul_mem _ (genP_mem G3)
    have my : y ∈ (genP tr (-(Complex.I * hb))).domain := genP_mem G4
    have mz' : genP tr (-(Complex.I * hb)) ⟨f, genP_mem G2⟩ ∈ (genP TK 1).domain := by
      rw [p2]
      exact mz
    have my' : genP TK 1 ⟨f, genP_mem G1⟩ ∈ (genP tr (-(Complex.I * hb))).domain := by
      rw [p1]
      exact my
    refine ⟨genP_mem G1, genP_mem G2, mz', my', ?_, ?_, ?_⟩
    · rw [p1]
      exact ⟨_, hg.k, hy⟩
    · rw [p2]
      exact D0.smul_mem _ ⟨_, cd, hz⟩
    · have q1 : ∀ w (hw : w = y) (m : w ∈ (genP tr (-(Complex.I * hb))).domain), genP tr (-(Complex.I * hb)) ⟨w, m⟩ = -(Complex.I * hb) • (v - y) := by
        rintro w rfl m
        exact genP_eq' G4 _
      have q2 : ∀ w (hw : w = -(Complex.I * hb) • z) (m : w ∈ (genP TK 1).domain), genP TK 1 ⟨w, m⟩ = -(Complex.I * hb) • v := by
        rintro w rfl m
        exact (genP_eq' (G3.smul _) _).trans (one_smul _ _)
      rw [q1 _ p1, q2 _ p2, p1, smul_sub, sub_sub_cancel_left, neg_smul, neg_neg]
  · rintro ⟨R, h1, h2⟩
    refine not_intComm ?_
    obtain ⟨eT, eV⟩ := rep_unique_of h0 TK_cs tr_ug h1 h2
    intro u t ht
    rw [← eV, ← eT t ht, ← eT _ (mul_nonneg (Real.exp_pos u).le ht)]
    exact R.comm u t ht

theorem infinitesimal_not_enough_nonempty : hyp% infinitesimal_not_enough := ⟨1, one_ne_zero, trivial⟩

end CFT.PhysInner

