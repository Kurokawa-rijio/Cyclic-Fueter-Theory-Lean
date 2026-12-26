/-
  VI.6 の段 6a：標準の表現 S を L² の上に作る。

  k = K − K₀ > 0、k = e^u、f(u) = e^{u/2}ψ(e^u) とおくと、L²((0, ∞), dk) は L²(ℝ, du) になり、
  T(t) = e^{−tk} は e^{−te^u} の掛け算、V(w)ψ(k) = e^{w/2}ψ(e^w k) は平行移動 f(u + w) になる。
  * `mulL`：大きさ 1 以下の連続関数の掛け算、`mulL_lim`：各点収束なら強収束（優収束定理）。
  * `S`：標準の表現（(P1)(P2) をみたす）。
  * `twist_equiv`：e^{iνu} の掛け算で、位相をつけた S は S とユニタリ同値。
-/
import CFT.Quantum.AffineEquivalence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-- L²(ℝ, du)、u = log(K − K₀)（定義） -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

theorem inner_mulR (a b c : ℂ) : (inner b (a * c) : ℂ) = a * inner b c := inner_smul_right b c a

theorem inner_mulL (a b c : ℂ) : (inner (a * b) c : ℂ) = (starRingEnd ℂ) a * inner b c := inner_smul_left b c a

theorem norm_sq_eq (f : L2R) : ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 := by
  have h : (inner f f : ℂ) = (‖f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K f
  rw [L2.inner_def] at h
  have e : ∫ u, (inner (f u) (f u) : ℂ) = ((∫ u, ‖f u‖ ^ 2 : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun u => ‖f u‖ ^ 2) (μ := (volume : Measure ℝ)))
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show (inner (f u) (f u) : ℂ) = ((‖f u‖ ^ 2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [e] at h
  exact_mod_cast h.symm

/-- 掛ける関数：連続で大きさ 1 以下（定義） -/
abbrev Sym : Type := {m : ℝ → ℂ // Continuous m ∧ ∀ u, ‖m u‖ ≤ 1}

theorem mul_mem (m : Sym) (f : L2R) : Memℒp (fun u => m.1 u * f u) 2 volume :=
  (Lp.memℒp f).of_le (m.2.1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun u => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (m.2.2 u))

/-- 掛け算の作用素（定義） -/
noncomputable def mulL (m : Sym) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => (mul_mem m f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(mul_mem m (f + g)).coeFn_toLp, (mul_mem m f).coeFn_toLp, (mul_mem m g).coeFn_toLp,
          Lp.coeFn_add ((mul_mem m f).toLp _) ((mul_mem m g).toLp _), Lp.coeFn_add f g] with u h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(mul_mem m (c • f)).coeFn_toLp, (mul_mem m f).coeFn_toLp,
          Lp.coeFn_smul c ((mul_mem m f).toLp _), Lp.coeFn_smul c f] with u h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(mul_mem m f).coeFn_toLp] with u h
      show ‖((mul_mem m f).toLp _ : L2R) u‖ ≤ ‖f u‖
      rw [h, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (m.2.2 u)

theorem mulL_coe (m : Sym) (f : L2R) : mulL m f =ᵐ[volume] fun u => m.1 u * f u := (mul_mem m f).coeFn_toLp

theorem mulL_le (m : Sym) (f : L2R) : ‖mulL m f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [mulL_coe m f] with u h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.2.2 u)

theorem mulL_mul {m n l : Sym} (h : ∀ u, l.1 u = m.1 u * n.1 u) (f : L2R) : mulL l f = mulL m (mulL n f) := by
  refine Lp.ext ?_
  filter_upwards [mulL_coe l f, mulL_coe m (mulL n f), mulL_coe n f] with u h1 h2 h3
  rw [h1, h2, h3, h, mul_assoc]

theorem mulL_one {m : Sym} (h : ∀ u, m.1 u = 1) (f : L2R) : mulL m f = f := by
  refine Lp.ext ?_
  filter_upwards [mulL_coe m f] with u h1
  rw [h1, h, one_mul]

/-- 各点で収束する掛け算は強収束する -/
theorem mulL_lim {l : Filter ℝ} [l.IsCountablyGenerated] {m : ℝ → Sym} {n : ℝ → ℂ} {f g : L2R}
    (nb : ∀ u, ‖n u‖ ≤ 1) (hg : g =ᵐ[volume] fun u => n u * f u)
    (h : ∀ u, Tendsto (fun t => (m t).1 u) l (𝓝 (n u))) : Tendsto (fun t => mulL (m t) f) l (𝓝 g) := by
  have e : ∀ t, ‖mulL (m t) f - g‖ ^ 2 = ∫ u, (‖(m t).1 u - n u‖ * ‖f u‖) ^ 2 := fun t => by
    rw [norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulL (m t) f) g, mulL_coe (m t) f, hg] with u h1 h2 h3
    show ‖(mulL (m t) f - g : L2R) u‖ ^ 2 = _
    rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul]
  have fi : Integrable (fun u => ‖f u‖ ^ 2) := (memℒp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memℒp f)
  have lim : Tendsto (fun t => ∫ u, (‖(m t).1 u - n u‖ * ‖f u‖) ^ 2) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => 4 * ‖f u‖ ^ 2) ?_ ?_ (fi.const_mul 4) ?_
    · refine Eventually.of_forall fun t => ?_
      have a : AEStronglyMeasurable (fun u => (mulL (m t) f - g : L2R) u) volume := Lp.aestronglyMeasurable _
      refine (a.norm.pow 2).congr ?_
      filter_upwards [Lp.coeFn_sub (mulL (m t) f) g, mulL_coe (m t) f, hg] with u h1 h2 h3
      show ‖(mulL (m t) f - g : L2R) u‖ ^ 2 = _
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

/-! ### T(t) と V(w) -/

/-- e^{−tk}、k = e^u（定義。t < 0 では |t| を使う。要請に現れるのは t ≥ 0 だけ） -/
noncomputable def em (t : ℝ) : Sym :=
  ⟨fun u => ((rexp (-(|t| * rexp u)) : ℝ) : ℂ), by
    refine ⟨Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul Real.continuous_exp).neg), fun u => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))⟩

theorem em_apply {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : (em t).1 u = ((rexp (-(t * rexp u)) : ℝ) : ℂ) := by
  show ((rexp (-(|t| * rexp u)) : ℝ) : ℂ) = _
  rw [abs_of_nonneg ht]

/-- 平行移動（定義） -/
noncomputable def tr (w : ℝ) : L2R →L[ℂ] L2R :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun u : ℝ => u + w) (measurePreserving_add_right volume w)).toContinuousLinearMap

theorem tr_coe (w : ℝ) (f : L2R) : tr w f =ᵐ[volume] fun u => f (u + w) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume w)

theorem ae_shift {p : ℝ → Prop} (h : ∀ᵐ u, p u) (w : ℝ) : ∀ᵐ u, p (u + w) :=
  (measurePreserving_add_right volume w).quasiMeasurePreserving.ae h

theorem tr_mul (w : ℝ) {m n : Sym} (h : ∀ u, m.1 (u + w) = n.1 u) (f : L2R) : tr w (mulL m f) = mulL n (tr w f) := by
  refine Lp.ext ?_
  filter_upwards [tr_coe w (mulL m f), ae_shift (mulL_coe m f) w, mulL_coe n (tr w f), tr_coe w f] with u h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

/-- 標準の表現（定義） -/
noncomputable def S : Rep L2R where
  T := fun t => mulL (em t)
  V := tr
  T_zero := ContinuousLinearMap.ext fun f => mulL_one (fun u => by
    rw [em_apply le_rfl, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one]) f
  T_add := fun s t hs ht => ContinuousLinearMap.ext fun f => mulL_mul (fun u => by
    rw [em_apply (add_nonneg hs ht), em_apply hs, em_apply ht, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring) f
  T_symm := fun t _ f g => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL_coe (em t) f, mulL_coe (em t) g] with u h1 h2
    rw [h1, h2]
    show (inner (((rexp (-(|t| * rexp u)) : ℝ) : ℂ) * f u) (g u) : ℂ) = inner (f u) (((rexp (-(|t| * rexp u)) : ℝ) : ℂ) * g u)
    rw [inner_mulL, inner_mulR, Complex.conj_ofReal]
  T_le := fun t _ f => mulL_le _ f
  T_cont := fun f => Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t => by
    refine mulL_lim (n := (em t).1) (em t).2.2 (mulL_coe _ f) fun u => ?_
    have c : Continuous fun t : ℝ => ((rexp (-(|t| * rexp u)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_abs.mul continuous_const).neg)
    exact c.tendsto t)
  T_lim := fun f => by
    refine mulL_lim (n := fun _ => 0) (fun u => by rw [norm_zero]; exact zero_le_one) ?_ fun u => ?_
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h
      rw [h, Pi.zero_apply, zero_mul]
    · have a : Tendsto (fun t : ℝ => |t| * rexp u) atTop atTop := tendsto_abs_atTop_atTop.atTop_mul_const (Real.exp_pos u)
      have b := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp a)
      rw [Complex.ofReal_zero] at b
      exact b
  V_zero := ContinuousLinearMap.ext fun f => by
    refine Lp.ext ?_
    filter_upwards [tr_coe 0 f] with u h
    rw [h, add_zero]
    rfl
  V_add := fun v w => ContinuousLinearMap.ext fun f => by
    refine Lp.ext ?_
    show tr (v + w) f =ᵐ[volume] tr v (tr w f)
    filter_upwards [tr_coe (v + w) f, tr_coe v (tr w f), ae_shift (tr_coe w f) v] with u h1 h2 h3
    rw [h1, h2, h3, add_assoc]
  V_norm := fun w f => Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume w)
  V_cont := fun f => by
    have g : Continuous fun w : ℝ => (⟨fun u => u + w, continuous_id.add continuous_const⟩ : C(ℝ, ℝ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add continuous_fst)
    exact Continuous.compMeasurePreservingLp (f := fun _ : ℝ => f) continuous_const g
      (fun w => measurePreserving_add_right volume w) ENNReal.two_ne_top
  comm := fun w t ht => ContinuousLinearMap.ext fun f => tr_mul w (fun u => by
    rw [em_apply ht, em_apply (mul_nonneg (Real.exp_pos w).le ht), Real.exp_add]
    congr 3
    ring) f

theorem S_T (t : ℝ) (ht : 0 ≤ t) (f : L2R) : S.T t f =ᵐ[volume] fun u => ((rexp (-(t * rexp u)) : ℝ) : ℂ) * f u := by
  filter_upwards [mulL_coe (em t) f] with u h
  rw [← em_apply ht]
  exact h

theorem S_V (w : ℝ) (f : L2R) : S.V w f =ᵐ[volume] fun u => f (u + w) := tr_coe w f

/-! ### 位相は S では消える -/

/-- e^{iνu}（定義） -/
noncomputable def phS (ν : ℝ) : Sym := ⟨ph ν, ph_cont ν, fun u => (ph_norm ν u).le⟩

theorem ph_neg_mul (ν u : ℝ) : ph (-ν) u * ph ν u = 1 := by
  unfold ph
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- 種類：定理。位相をつけた標準の表現は、標準の表現とユニタリ同値 -/
theorem twist_equiv (ν : ℝ) : Equivalent (twist S ν) S := by
  have i1 : ∀ f, mulL (phS (-ν)) (mulL (phS ν) f) = f := fun f => by
    refine Lp.ext ?_
    filter_upwards [mulL_coe (phS (-ν)) (mulL (phS ν) f), mulL_coe (phS ν) f] with u h1 h2
    rw [h1, h2, ← mul_assoc]
    show ph (-ν) u * ph ν u * f u = f u
    rw [ph_neg_mul, one_mul]
  have i2 : ∀ f, mulL (phS ν) (mulL (phS (-ν)) f) = f := fun f => by
    refine Lp.ext ?_
    filter_upwards [mulL_coe (phS ν) (mulL (phS (-ν)) f), mulL_coe (phS (-ν)) f] with u h1 h2
    rw [h1, h2, ← mul_assoc]
    show ph ν u * ph (-ν) u * f u = f u
    rw [mul_comm (ph ν u), ph_neg_mul, one_mul]
  let e : L2R ≃ₗ[ℂ] L2R := LinearEquiv.ofLinear (mulL (phS ν) : L2R →ₗ[ℂ] L2R) (mulL (phS (-ν)) : L2R →ₗ[ℂ] L2R)
    (LinearMap.ext i2) (LinearMap.ext i1)
  have n : ∀ f, ‖e f‖ = ‖f‖ := fun f => by
    refine le_antisymm (mulL_le (phS ν) f) ?_
    have k := mulL_le (phS (-ν)) (mulL (phS ν) f)
    rw [i1] at k
    exact k
  refine ⟨⟨e, n⟩, fun t _ f => ?_, fun w f => ?_⟩
  · show mulL (phS ν) (mulL (em t) f) = mulL (em t) (mulL (phS ν) f)
    refine Lp.ext ?_
    filter_upwards [mulL_coe (phS ν) (mulL (em t) f), mulL_coe (em t) f, mulL_coe (em t) (mulL (phS ν) f),
      mulL_coe (phS ν) f] with u h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    ring
  · show mulL (phS ν) (ph ν w • tr w f) = tr w (mulL (phS ν) f)
    refine Lp.ext ?_
    filter_upwards [mulL_coe (phS ν) (ph ν w • tr w f), Lp.coeFn_smul (ph ν w) (tr w f), tr_coe w f,
      tr_coe w (mulL (phS ν) f), ae_shift (mulL_coe (phS ν) f) w] with u h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply, h3, h4, h5]
    show ph ν u * (ph ν w • f (u + w)) = ph ν (u + w) * f (u + w)
    rw [ph_add, smul_eq_mul, mul_assoc]

end CFT.PhysInner
