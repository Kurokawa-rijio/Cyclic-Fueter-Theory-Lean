/-
  VI.6：L²((K₀, ∞), dK) の上の D̂ の式。

  (P1)〜(P3) をみたす 0 でない表現を L²((K₀, ∞), dK) に移すユニタリ U（`phys_model`）のもとで、コンパクトな台をもつ (K₀, ∞) の上の C¹ 級の ψ に対し
      D̂ψ = iħ((K − K₀)ψ′ + ½ψ)
  （`phys_model_dhat`）。D̂ は V(u) = e^{−iuD̂/ħ} の生成子として定めた作用素 `dhat`（ħ ≠ 0 で自己共役、`dhat_sa`）。
  D̂ の定義域の全体と、この ψ の全体が芯であることは `DilationCore`（`vi6_dhat_core`）。
  証明：K = K₀ + e^u、f(u) = e^{u/2}ψ(K₀ + e^u) で L²(ℝ, du) に移すと V は平行移動で、f′ = e^{u/2}((K − K₀)ψ′ + ½ψ)。
-/
import CFT.Quantum.AffineHeadline
import CFT.Unification.NonemptyVI6

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-- (K − K₀)ψ′ + ½ψ（定義） -/
noncomputable def dil (K0 : ℝ) (ψ : ℝ → ℂ) (K : ℝ) : ℂ := ((K - K0 : ℝ) : ℂ) * deriv ψ K + 1 / 2 * ψ K

/-- 補題（中）：f(u) = e^{u/2}ψ(K₀ + e^u) は C¹ 級でコンパクトな台をもち、f′ = e^{u/2}((K − K₀)ψ′ + ½ψ) -/
theorem lK_smooth {K0 : ℝ} {ψ : ℝ → ℂ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) (h3 : tsupport ψ ⊆ Ioi K0) :
    ContDiff ℝ 1 (lK K0 ψ) ∧ HasCompactSupport (lK K0 ψ) ∧ deriv (lK K0 ψ) = lK K0 (dil K0 ψ) := by
  refine ⟨?_, ?_, funext fun u => ?_⟩
  · have a : ContDiff ℝ 1 fun u : ℝ => ((rexp (u / 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2))
    have b : ContDiff ℝ 1 (ee K0) := contDiff_const.add Real.contDiff_exp
    exact a.mul (h1.comp b)
  · have c : ContinuousOn (fun K => Real.log (K - K0)) (tsupport ψ) :=
      ContinuousOn.log (continuous_id.sub continuous_const).continuousOn fun K hK => (sub_pos.mpr (h3 hK)).ne'
    refine HasCompactSupport.intro ((IsCompact.image_of_continuousOn h2 c)) fun u hu => ?_
    have z : ψ (ee K0 u) = 0 := by
      refine image_eq_zero_of_nmem_tsupport fun m => hu ⟨ee K0 u, m, ee_log K0 u⟩
    show ((rexp (u / 2) : ℝ) : ℂ) * ψ (ee K0 u) = 0
    rw [z, mul_zero]
  · rw [(lc_deriv (h1.differentiable le_rfl (ee K0 u)).hasDerivAt).deriv]
    show _ = ((rexp (u / 2) : ℝ) : ℂ) * (((ee K0 u - K0 : ℝ) : ℂ) * deriv ψ (ee K0 u) + 1 / 2 * ψ (ee K0 u))
    rw [show ee K0 u - K0 = rexp u from add_sub_cancel_left _ _]

section general

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : Rep H} {K0 : ℝ}

/-- 補題（重）：V(w) が L²((K₀, ∞), dK) の拡大なら、L²(ℝ, du) では平行移動 S.V -/
theorem to_shift (U : H ≃ₗᵢ[ℂ] HK K0)
    (hV : ∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0))) (w : ℝ) (x : H) :
    physU K0 (U (R.V w x)) = S.V w (physU K0 (U x)) := by
  refine Lp.ext ?_
  filter_upwards [physU_coe (U (R.V w x)), ae_down (hV w x), S_V w (physU K0 (U x)), ae_shift (physU_coe (U x)) w] with u h1 h2 h3 h4
  rw [h1, h2, h3, h4, show ee K0 u - K0 = rexp u from add_sub_cancel_left _ _,
    show K0 + rexp w * rexp u = ee K0 (u + w) by unfold ee; rw [Real.exp_add, mul_comm], ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_div]

/-- 定理（重）：台がコンパクトで (K₀, ∞) に入る C¹ 級の ψ について D̂ψ = iħ((K − K₀)ψ′ + ½ψ) -/
theorem dhat_formula (U : H ≃ₗᵢ[ℂ] HK K0)
    (hV : ∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0))) (hb : ℝ)
    {ψ : ℝ → ℂ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) (h3 : tsupport ψ ⊆ Ioi K0) {x : H} (hx : U x =ᵐ[volume.restrict (Ioi K0)] ψ) :
    ∃ m : x ∈ (dhat R hb).domain, U (dhat R hb ⟨x, m⟩) =ᵐ[volume.restrict (Ioi K0)] fun K => Complex.I * hb * dil K0 ψ K := by
  obtain ⟨c1, c2, c3⟩ := lK_smooth h1 h2 h3
  have cd : Continuous (deriv (lK K0 ψ)) := c1.continuous_deriv le_rfl
  have mG : Memℒp (deriv (lK K0 ψ)) 2 volume := cd.memℒp_of_hasCompactSupport c2.deriv
  set A : H ≃ₗᵢ[ℂ] L2R := U.trans (physU K0)
  have hF : A x =ᵐ[volume] lK K0 ψ := by
    filter_upwards [physU_coe (U x), ae_down hx] with u a b
    show physU K0 (U x) u = ((rexp (u / 2) : ℝ) : ℂ) * ψ (ee K0 u)
    rw [a, b]
  have g : Gen S.V (A x) (-mG.toLp _) := S_gen_V c1 c2 hF mG.coeFn_toLp
  set y : H := A.symm (-mG.toLp _)
  have g' : Gen R.V x y := by
    refine ((A.symm.continuous.tendsto _).comp g).congr fun t => ?_
    show A.symm (((t⁻¹ : ℝ) : ℂ) • (A x - S.V t (A x))) = ((t⁻¹ : ℝ) : ℂ) • (x - R.V t x)
    have e : S.V t (A x) = A (R.V t x) := (to_shift U hV t x).symm
    rw [e, ← map_sub, ← LinearIsometryEquiv.map_smul, A.symm_apply_apply]
  refine ⟨genP_mem g', ?_⟩
  rw [dhat_eq R g', LinearIsometryEquiv.map_smul]
  have hy : physU K0 (U y) = -mG.toLp _ := A.apply_symm_apply _
  have e1 : U y =ᵐ[volume.restrict (Ioi K0)] fun K => -dil K0 ψ K := by
    refine ae_up ?_
    have a := physU_coe (U y)
    rw [hy] at a
    filter_upwards [a, Lp.coeFn_neg (mG.toLp (deriv (lK K0 ψ))), mG.coeFn_toLp] with u b1 b2 b3
    have e0 : ((rexp (u / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    refine mul_left_cancel₀ e0 ?_
    rw [← b1, b2, Pi.neg_apply, b3, c3]
    show -(((rexp (u / 2) : ℝ) : ℂ) * dil K0 ψ (ee K0 u)) = _
    ring
  filter_upwards [e1, Lp.coeFn_smul (-(Complex.I * hb)) (U y)] with K a b
  rw [b, Pi.smul_apply, a, smul_eq_mul]
  ring

end general

/-- VI.6（定理・重）：(P1)〜(P3) をみたす 0 でない表現の、L²((K₀, ∞), dK) の上の具体的な形。一つのユニタリ U のもとで
    T(t) は e^{−t(K − K₀)} の掛け算、V(w)ψ(K) = e^{w/2}ψ(K₀ + e^w(K − K₀))、k̂ = K̂ − K₀ は K − K₀ の掛け算（定義域も込めて）、内積は ∫ conj f·g dK、
    コンパクトな台をもつ (K₀, ∞) の上の C¹ 級の ψ は D̂ の定義域に入り D̂ψ = iħ((K − K₀)ψ′ + ½ψ) -/
theorem phys_model_dhat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {R : Rep H}
    (ir : Irred R) (K0 : ℝ) : ∃ U : H ≃ₗᵢ[ℂ] HK K0,
      (∀ t, 0 ≤ t → ∀ x, U (R.T t x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (-(t * (K - K0))) : ℝ) : ℂ) * U x K)
      ∧ (∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0)))
      ∧ (∀ x y, Gen R.T x y ↔ U y =ᵐ[volume.restrict (Ioi K0)] fun K => ((K - K0 : ℝ) : ℂ) * U x K)
      ∧ (∀ x y, (inner x y : ℂ) = ∫ K in Ioi K0, (starRingEnd ℂ) (U x K) * U y K)
      ∧ ∀ (hb : ℝ) (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi K0 →
          ∃ (x : H) (m : x ∈ (dhat R hb).domain), U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧
            U (dhat R hb ⟨x, m⟩) =ᵐ[volume.restrict (Ioi K0)] fun K => Complex.I * hb * (((K - K0 : ℝ) : ℂ) * deriv ψ K + 1 / 2 * ψ K) := by
  obtain ⟨U, a1, a2, a3, a4⟩ := phys_model ir K0
  refine ⟨U, a1, a2, a3, a4, fun hb ψ h1 h2 h3 => ?_⟩
  have mψ : Memℒp ψ 2 (volume.restrict (Ioi K0)) := (h1.continuous.memℒp_of_hasCompactSupport h2).restrict _
  have hx : U (U.symm (mψ.toLp ψ)) =ᵐ[volume.restrict (Ioi K0)] ψ := by
    rw [U.apply_symm_apply]
    exact mψ.coeFn_toLp
  obtain ⟨m, e⟩ := dhat_formula U a2 hb h1 h2 h3 hx
  exact ⟨_, m, hx, e⟩

/-- 仮定をみたす例 -/
theorem phys_model_dhat_nonempty : hyp% phys_model_dhat :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, 0, trivial⟩

theorem dhat_formula_nonempty : hyp% dhat_formula := by
  obtain ⟨U, -, a2, -, -⟩ := phys_model S_irred 0
  exact ⟨L2R, inferInstance, inferInstance, inferInstance, S, 0, U, a2, 1, fun _ => 0, contDiff_const, HasCompactSupport.zero,
    (closure_minimal (fun x hx => absurd rfl hx) isClosed_empty).trans (empty_subset _), 0, by rw [map_zero]; exact Lp.coeFn_zero _ _ _, trivial⟩

end CFT.PhysInner
