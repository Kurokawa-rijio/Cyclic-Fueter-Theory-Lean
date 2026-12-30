/-
  VI.6：D̂ の定義域を、微分の形で書く。

  φ ∈ L²((K₀, ∞), dK) のとき（`intForm_iff`）
      √(K₂ − K₀)ψ(K₂) − √(K₁ − K₀)ψ(K₁) = ∫_{K₁}^{K₂} φ/√(K − K₀) dK（すべての K₁, K₂ > K₀）
        ⇔ ψ は (K₀, ∞) で局所絶対連続で、ほとんどいたるところ (K − K₀)ψ′ + ½ψ = φ。
  だから D̂ の定義域は、ψ ∈ L²、局所絶対連続、(K − K₀)ψ′ + ½ψ ∈ L² をみたす ψ の全体で、D̂ψ = iħ((K − K₀)ψ′ + ½ψ)（`vi6_dhat_domain`）。
  局所絶対連続な関数はほとんどいたるところ微分できるので（`CFT.AbsCont.ac_diff`）、微分できることは仮定しない。
  D̂ が V(u) = e^{−iuD̂/ħ} の生成子の意味をもつのは ħ ≠ 0 のとき。ħ = 0 では、同じ定義域の上の 0。
-/
import CFT.Quantum.DilationCore
import CFT.Foundations.AbsContFtc

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

open CFT.AbsCont

set_option maxHeartbeats 1000000

/-- (K₀, ∞) の上の局所絶対連続（定義）：どの [a, b] ⊂ (K₀, ∞) でも絶対連続 -/
def LocAC (K0 : ℝ) (ψ : ℝ → ℂ) : Prop := ∀ a ∈ Ioi K0, ∀ b, a ≤ b → ACOn ψ a b

/-- 補題（中）：どの (a, b)、a > K₀ でもほとんどいたるところ成り立てば、(K₀, ∞) でほとんどいたるところ成り立つ -/
theorem ae_Ioi_of_local {K0 : ℝ} {p : ℝ → Prop} (h : ∀ a ∈ Ioi K0, ∀ b, a < b → ∀ᵐ x : ℝ, x ∈ Ioo a b → p x) :
    ∀ᵐ x ∂(volume.restrict (Ioi K0)), p x := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have q : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ Ioo (K0 + 1 / ((n : ℝ) + 1)) (K0 + n + 2) → p x := fun n => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have i0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have i1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    exact h _ (by show K0 < K0 + 1 / ((n : ℝ) + 1); linarith) _ (by linarith)
  filter_upwards [ae_all_iff.2 q] with x hx hK
  have x0 : 0 < x - K0 := sub_pos.2 (mem_Ioi.1 hK)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / (x - K0)) (x - K0))
  have n1 := (le_max_left _ _).trans_lt hn
  have n2 := (le_max_right _ _).trans_lt hn
  refine hx n ⟨?_, by linarith⟩
  have : 1 / ((n : ℝ) + 1) < x - K0 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ x0] at n1
    nlinarith
  linarith

/-- 補題（中）：√(K − K₀)ψ の微分は ((K − K₀)ψ′ + ½ψ)/√(K − K₀) -/
theorem wpsi_deriv {K0 K : ℝ} (k : K ∈ Ioi K0) {ψ : ℝ → ℂ} (h : DifferentiableAt ℝ ψ K) :
    HasDerivAt (fun K => ((wK K0 K : ℝ) : ℂ) * ψ K) (dil K0 ψ K / ((wK K0 K : ℝ) : ℂ)) K := by
  have k0 : K - K0 ≠ 0 := (sub_pos.2 (mem_Ioi.1 k)).ne'
  have a : HasDerivAt (wK K0) (1 / (2 * √(K - K0))) K := by
    have := ((hasDerivAt_id' K).sub_const K0).sqrt k0
    exact this
  refine (a.ofReal_comp.mul h.hasDerivAt).congr_deriv ?_
  have w0 := wK_ne k
  rw [eq_div_iff w0]
  unfold dil
  rw [← wK_sq k]
  have e : ((1 / (2 * √(K - K0)) : ℝ) : ℂ) * ((wK K0 K : ℝ) : ℂ) = 1 / 2 := by
    show ((1 / (2 * wK K0 K) : ℝ) : ℂ) * ((wK K0 K : ℝ) : ℂ) = 1 / 2
    push_cast
    field_simp
    ring
  linear_combination ψ K * e

/-- 補題（中）：√(K − K₀) の増分 -/
theorem wK_incr {K0 a u v : ℝ} (ha : a ∈ Ioi K0) (h1 : a ≤ u) (h2 : u ≤ v) :
    ‖((wK K0 v : ℝ) : ℂ) - ((wK K0 u : ℝ) : ℂ)‖ ≤ (wK K0 a)⁻¹ * ‖(v : ℂ) - (u : ℂ)‖ := by
  have ha' : K0 < a := ha
  have pa := wK_pos ha
  have m1 : wK K0 a ≤ wK K0 u := Real.sqrt_le_sqrt (by linarith)
  have m2 : wK K0 u ≤ wK K0 v := Real.sqrt_le_sqrt (by linarith)
  have s1 : wK K0 u * wK K0 u = u - K0 := Real.mul_self_sqrt (by linarith)
  have s2 : wK K0 v * wK K0 v = v - K0 := Real.mul_self_sqrt (by linarith)
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 m2),
    Real.norm_of_nonneg (sub_nonneg.2 h2), inv_mul_eq_div, le_div_iff₀ pa]
  nlinarith [mul_nonneg (sub_nonneg.2 m2) (by linarith : 0 ≤ wK K0 v + wK K0 u - wK K0 a)]

theorem wK_ac {K0 a : ℝ} (ha : a ∈ Ioi K0) (b : ℝ) : ACOn (fun K => ((wK K0 K : ℝ) : ℂ)) a b :=
  ac_comb (C := (wK K0 a)⁻¹) (inv_pos.2 (wK_pos ha)).le (ac_id a b) (ac_id a b) fun u v h1 h2 _ => by
    have := wK_incr ha h1 h2
    have p : 0 ≤ (wK K0 a)⁻¹ * ‖(v : ℂ) - (u : ℂ)‖ := mul_nonneg (inv_pos.2 (wK_pos ha)).le (norm_nonneg _)
    linarith

/-- 補題（中）：√(K − K₀)ψ が絶対連続なら ψ も絶対連続 -/
theorem ac_of_w {K0 a b : ℝ} (ha : a ∈ Ioi K0) {ψ : ℝ → ℂ} (h : ACOn (fun K => ((wK K0 K : ℝ) : ℂ) * ψ K) a b) : ACOn ψ a b := by
  have ha' : K0 < a := ha
  have pa := wK_pos ha
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ac_cont h)
  refine ac_comb (C := (wK K0 a)⁻¹ * (1 + |M| * (wK K0 a)⁻¹)) (by positivity) h (wK_ac ha b) fun u v h1 h2 h3 => ?_
  have uI : u ∈ Ioi K0 := lt_of_lt_of_le ha' h1
  have vI : v ∈ Ioi K0 := lt_of_lt_of_le ha' (h1.trans h2)
  have wu := wK_ne uI
  have wv := wK_ne vI
  have m1 : wK K0 a ≤ wK K0 u := Real.sqrt_le_sqrt (by linarith)
  have m2 : wK K0 a ≤ wK K0 v := Real.sqrt_le_sqrt (by linarith)
  have b1 : ‖((wK K0 u : ℝ) : ℂ) * ψ u‖ ≤ |M| := (hM u ⟨h1, h2.trans h3⟩).trans (le_abs_self _)
  have nu : ‖(((wK K0 u : ℝ) : ℂ))⁻¹‖ ≤ (wK K0 a)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (wK_pos uI).le]
    exact inv_anti₀ pa m1
  have nv : ‖(((wK K0 v : ℝ) : ℂ))⁻¹‖ ≤ (wK K0 a)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (wK_pos vI).le]
    exact inv_anti₀ pa m2
  have e : ψ v - ψ u = ((wK K0 v : ℝ) : ℂ)⁻¹ * ((((wK K0 v : ℝ) : ℂ) * ψ v - ((wK K0 u : ℝ) : ℂ) * ψ u)
      - (((wK K0 u : ℝ) : ℂ) * ψ u) * ((wK K0 u : ℝ) : ℂ)⁻¹ * (((wK K0 v : ℝ) : ℂ) - ((wK K0 u : ℝ) : ℂ))) := by
    field_simp
    ring
  rw [e, norm_mul]
  beta_reduce
  set F := ((wK K0 v : ℝ) : ℂ) * ψ v - ((wK K0 u : ℝ) : ℂ) * ψ u
  set G := ((wK K0 v : ℝ) : ℂ) - ((wK K0 u : ℝ) : ℂ)
  have ia : 0 ≤ (wK K0 a)⁻¹ := (inv_pos.2 pa).le
  have b2 : ‖((wK K0 u : ℝ) : ℂ) * ψ u * ((wK K0 u : ℝ) : ℂ)⁻¹ * G‖ ≤ |M| * (wK K0 a)⁻¹ * ‖G‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul b1 nu (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  have b3 := (norm_sub_le F (((wK K0 u : ℝ) : ℂ) * ψ u * ((wK K0 u : ℝ) : ℂ)⁻¹ * G)).trans (add_le_add_left b2 _)
  have b4 : ‖F‖ + |M| * (wK K0 a)⁻¹ * ‖G‖ ≤ (1 + |M| * (wK K0 a)⁻¹) * (‖F‖ + ‖G‖) := by
    have := mul_nonneg (mul_nonneg (abs_nonneg M) ia) (norm_nonneg F)
    nlinarith [norm_nonneg G]
  exact (mul_le_mul nv (b3.trans b4) (norm_nonneg _) ia).trans_eq (mul_assoc _ _ _).symm

/-- 補題（中）：φ ∈ L² なら φ/√(K − K₀) は [a, b] ⊂ (K₀, ∞) で可積分 -/
theorem phi_int {K0 a : ℝ} (ha : a ∈ Ioi K0) (b : ℝ) {φ : ℝ → ℂ} (hφ : Memℒp φ 2 (volume.restrict (Ioi K0))) :
    IntegrableOn (fun K => φ K / ((wK K0 K : ℝ) : ℂ)) (Icc a b) := by
  have ha' : K0 < a := ha
  obtain ⟨_, he⟩ := int_functional ha b
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine ((he (hφ.toLp φ)).1).congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hφ.coeFn_toLp] with K h hK
  rw [h (lt_trans ha' hK.1)]

/-- 定理（重）：積分した形 ⇔ 局所絶対連続で、ほとんどいたるところ (K − K₀)ψ′ + ½ψ = φ -/
theorem intForm_iff {K0 : ℝ} {ψ φ : ℝ → ℂ} (hφ : Memℒp φ 2 (volume.restrict (Ioi K0))) :
    IntForm K0 ψ φ ↔ LocAC K0 ψ ∧ ∀ᵐ K ∂(volume.restrict (Ioi K0)), dil K0 ψ K = φ K := by
  constructor
  · intro h
    refine ⟨fun a ha b hab => ac_of_w ha (ac_int (phi_int ha b hφ) fun u v h1 h2 _ =>
      h u (lt_of_lt_of_le (mem_Ioi.1 ha) h1) v (lt_of_lt_of_le (mem_Ioi.1 ha) (h1.trans h2))), ae_Ioi_of_local fun a ha b hab => ?_⟩
    have ha' : K0 < a := ha
    filter_upwards [prim_deriv (phi_int ha b hφ)] with x hx hI
    have xK : x ∈ Ioi K0 := lt_trans ha' hI.1
    have F : HasDerivAt (fun K => ((wK K0 K : ℝ) : ℂ) * ψ K) (φ x / ((wK K0 x : ℝ) : ℂ)) x := by
      refine ((hx hI).const_add (((wK K0 a : ℝ) : ℂ) * ψ a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (mem_Ioi.1 xK)] with t ht
      rw [← h a ha t ht]
      ring
    have dw : DifferentiableAt ℝ (fun K => ((wK K0 K : ℝ) : ℂ)) x :=
      (((hasDerivAt_id' x).sub_const K0).sqrt (sub_pos.2 (mem_Ioi.1 xK)).ne').ofReal_comp.differentiableAt
    have dψ : DifferentiableAt ℝ ψ x := by
      refine (F.differentiableAt.div dw (wK_ne xK)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (mem_Ioi.1 xK)] with t ht
      exact (mul_div_cancel_left₀ _ (wK_ne ht)).symm
    have u := (wpsi_deriv xK dψ).unique F
    exact (div_left_inj' (wK_ne xK)).1 u
  · rintro ⟨h1, h2⟩
    have le : ∀ K1 ∈ Ioi K0, ∀ K2, K1 ≤ K2 →
        ((wK K0 K2 : ℝ) : ℂ) * ψ K2 - ((wK K0 K1 : ℝ) : ℂ) * ψ K1 = ∫ K in K1..K2, φ K / ((wK K0 K : ℝ) : ℂ) := fun K1 k1 K2 h12 => by
      have k1' : K0 < K1 := k1
      have A := h1 K1 k1 K2 h12
      refine ac_ftc h12 (ac_mul (wK_ac k1 K2) A) (phi_int k1 K2 hφ) ?_
      filter_upwards [ac_diff A, (ae_restrict_iff' measurableSet_Ioi).1 h2] with x d e hx
      have xK : x ∈ Ioi K0 := lt_trans k1' hx.1
      rw [← e xK]
      exact wpsi_deriv xK (d hx)
    intro K1 k1 K2 k2
    rcases le_total K1 K2 with h | h
    · exact le K1 k1 K2 h
    · rw [intervalIntegral.integral_symm, ← le K2 k2 K1 h]
      ring

/-- 見出し VI.6 の D̂ の定義域（組立て定理・重）：(P1)〜(P3) をみたす 0 でない表現を L²((K₀, ∞), dK) に移すユニタリ U のもとで
    （V(w)ψ(K) = e^{w/2}ψ(K₀ + e^w(K − K₀))、D̂ は V(u) = e^{−iuD̂/ħ} の生成子）
    (1) D̂ の定義域 = 局所絶対連続な代表 ψ をもち、(K − K₀)ψ′ + ½ψ ∈ L² となる L² の元の全体
    (2) そのような代表 ψ について D̂ψ = iħ((K − K₀)ψ′ + ½ψ)
    (3) コンパクトな台をもつ C¹ 級の ψ の全体は D̂ の芯（グラフのノルムで稠密） -/
theorem vi6_dhat_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {R : Rep H}
    (ir : Irred R) (K0 : ℝ) : ∃ U : H ≃ₗᵢ[ℂ] HK K0,
      ((∀ t, 0 ≤ t → ∀ x, U (R.T t x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (-(t * (K - K0))) : ℝ) : ℂ) * U x K)
        ∧ ∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0)))
      ∧ (∀ (hb : ℝ) (x : H), x ∈ (dhat R hb).domain ↔ ∃ ψ : ℝ → ℂ, U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧ LocAC K0 ψ ∧
          Memℒp (fun K => ((K - K0 : ℝ) : ℂ) * deriv ψ K + 1 / 2 * ψ K) 2 (volume.restrict (Ioi K0)))
      ∧ (∀ (hb : ℝ) (x : (dhat R hb).domain) (ψ : ℝ → ℂ), U x =ᵐ[volume.restrict (Ioi K0)] ψ → LocAC K0 ψ →
          U (dhat R hb x) =ᵐ[volume.restrict (Ioi K0)] fun K => Complex.I * hb * (((K - K0 : ℝ) : ℂ) * deriv ψ K + 1 / 2 * ψ K))
      ∧ ∀ (hb : ℝ) (x : (dhat R hb).domain) (ε : ℝ), 0 < ε → ∃ (x' : (dhat R hb).domain) (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ Ioi K0 ∧ U x' =ᵐ[volume.restrict (Ioi K0)] ψ ∧ ‖(x' : H) - x‖ < ε ∧ ‖dhat R hb x' - dhat R hb x‖ < ε := by
  obtain ⟨U, a, -, c, d⟩ := vi6_dhat_core ir K0
  -- 定義域の元の、局所絶対連続な代表
  have rep : ∀ (hb : ℝ) (x : H), x ∈ (dhat R hb).domain → ∃ ψ φ : ℝ → ℂ, U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧ LocAC K0 ψ ∧
      Memℒp φ 2 (volume.restrict (Ioi K0)) ∧ IntForm K0 ψ φ ∧ ∀ᵐ K ∂(volume.restrict (Ioi K0)), dil K0 ψ K = φ K := fun hb x hx => by
    obtain ⟨ψ, φ, h1, h2, h3⟩ := (d hb x).1.1 hx
    obtain ⟨h4, h5⟩ := (intForm_iff h2).1 h3
    exact ⟨ψ, φ, h1, h4, h2, h3, h5⟩
  refine ⟨U, a, fun hb x => ⟨fun hx => ?_, fun ⟨ψ, h1, h2, h3⟩ => ?_⟩, fun hb x ψ h1 h2 => ?_, c⟩
  · obtain ⟨ψ, φ, h1, h2, h3, -, h5⟩ := rep hb x hx
    exact ⟨ψ, h1, h2, (memℒp_congr_ae h5).2 h3⟩
  · exact (d hb x).1.2 ⟨ψ, dil K0 ψ, h1, h3, (intForm_iff h3).2 ⟨h2, Eventually.of_forall fun _ => rfl⟩⟩
  · -- 局所絶対連続な代表は (K₀, ∞) の上でただ一つ
    obtain ⟨χ, φ, g1, g2, g3, g4, g5⟩ := rep hb x x.2
    have val := (d hb x).2 x.2 χ φ g1 g3 g4
    have ct : ∀ {f : ℝ → ℂ}, LocAC K0 f → ContinuousOn f (Ioi K0) := fun {f} hf K hK => by
      have hK' : K0 < K := hK
      have q : (K0 + K) / 2 ∈ Ioi K0 := by show K0 < (K0 + K) / 2; linarith
      exact ((ac_cont (hf _ q (K + 1) (by linarith))).continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    have eq : EqOn ψ χ (Ioi K0) :=
      Measure.eqOn_open_of_ae_eq (h1.symm.trans g1) isOpen_Ioi (ct h2) (ct g2)
    filter_upwards [val, g5, ae_restrict_mem measurableSet_Ioi] with K v1 v2 v3
    have dv : dil K0 ψ K = dil K0 χ K := by
      unfold dil
      have ev : ψ =ᶠ[𝓝 K] χ := by
        filter_upwards [Ioi_mem_nhds (mem_Ioi.1 v3)] with t ht using eq ht
      rw [ev.deriv_eq, eq v3]
    show U (dhat R hb x) K = Complex.I * hb * dil K0 ψ K
    rw [dv, v2]
    exact v1

/-- 仮定をみたす例 -/
theorem vi6_dhat_domain_nonempty : hyp% vi6_dhat_domain :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, 0, trivial⟩

end CFT.PhysInner

