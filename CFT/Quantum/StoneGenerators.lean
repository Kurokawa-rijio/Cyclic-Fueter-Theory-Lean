/-
  VI.6：自己共役な作用素から半群・ユニタリ群を作る（Stone の定理の向き）。Hille–Yosida の定理（`HilleYosida`）から。

  * `sa_macc`：A が自己共役で a ≠ 0、Re(a⟨x, Ax⟩) ≥ 0 なら aA は極大に増大的
  * `stone_T`：自己共役で k̂ ≥ 0、核が 0 なら、T(t) = e^{−tk̂} が縮小・対称・強連続で、T(t) → 0（t → ∞）
  * `stone_V`：D̂ が自己共役で ħ ≠ 0 なら、V(u) = e^{−iuD̂/ħ} が強連続な 1 径数ユニタリ群
  どちらも生成子はちょうど k̂、D̂（定義域も込めて）。
-/
import CFT.Quantum.HilleYosida
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}

theorem sa_sym (hA : IsSelfAdjoint A) (x y : A.domain) : (inner (A x) (y : H) : ℂ) = inner (x : H) (A y) := by
  have k := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.1 hA] at k
  exact k x y

theorem sa_mem (hA : IsSelfAdjoint A) {y w : H} (h : ∀ x : A.domain, (inner w (x : H) : ℂ) = inner y (A x)) : ∃ m : y ∈ A.domain, A ⟨y, m⟩ = w := by
  have k : ∃ m : y ∈ A.adjoint.domain, A.adjoint ⟨y, m⟩ = w :=
    ⟨LinearPMap.mem_adjoint_domain_of_exists y ⟨w, h⟩, LinearPMap.adjoint_apply_eq hA.dense_domain _ h⟩
  rwa [LinearPMap.isSelfAdjoint_def.1 hA] at k

omit [CompleteSpace H] in
theorem bound_acc {x v : H} (h : 0 ≤ (inner x v : ℂ).re) : ‖x‖ ≤ ‖x + v‖ := by
  have n : (inner x x : ℂ).re = ‖x‖ * ‖x‖ := inner_self_eq_norm_mul_norm (𝕜 := ℂ) x
  have m : (inner x (x + v) : ℂ).re ≤ ‖x‖ * ‖x + v‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  rw [inner_add_right, Complex.add_re, n] at m
  by_contra q
  push_neg at q
  have g0 : 0 < ‖x‖ := (norm_nonneg _).trans_lt q
  nlinarith

/-- 補題（重）：1 + μA の値域は H の全体 -/
theorem sa_range (hA : IsSelfAdjoint A) {μ : ℂ} (hμ : μ ≠ 0) (acc : ∀ x : A.domain, 0 ≤ (μ * inner (x : H) (A x)).re) (z : H) :
    ∃ x : A.domain, (x : H) + μ • A x = z := by
  have real : ∀ x : A.domain, (starRingEnd ℂ) (inner (x : H) (A x) : ℂ) = inner (x : H) (A x) := fun x => by
    rw [inner_conj_symm, sa_sym hA]
  have b1 : ∀ x : A.domain, ‖(x : H)‖ ≤ ‖(x : H) + μ • A x‖ := fun x => bound_acc (by rw [inner_smul_right]; exact acc x)
  have b2 : ∀ x : A.domain, ‖(x : H)‖ ≤ ‖(x : H) + (starRingEnd ℂ) μ • A x‖ := fun x => bound_acc (by
    rw [inner_smul_right, ← real x, ← map_mul, Complex.conj_re]
    exact acc x)
  have gc : IsClosed (A.graph : Set (H × H)) := by
    have e : (A.graph : Set (H × H)) = ⋂ x : A.domain, {p : H × H | (inner p.2 (x : H) : ℂ) = inner p.1 (A x)} := by
      ext p
      rw [mem_iInter]
      constructor
      · intro hp x
        obtain ⟨y, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hp
        show (inner p.2 (x : H) : ℂ) = inner p.1 (A x)
        rw [← h1, ← h2, sa_sym hA]
      · intro hp
        obtain ⟨m, hm⟩ := sa_mem hA (y := p.1) (w := p.2) hp
        exact (LinearPMap.mem_graph_iff _).2 ⟨⟨p.1, m⟩, rfl, hm⟩
    rw [e]
    exact isClosed_iInter fun x => isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  haveI : CompleteSpace A.graph := gc.completeSpace_coe
  let φ : A.graph →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H + μ • ContinuousLinearMap.snd ℂ H H).comp A.graph.subtypeL
  have φe : ∀ x : A.domain, φ ⟨((x : H), A x), A.mem_graph x⟩ = (x : H) + μ • A x := fun _ => rfl
  have gr : ∀ p : A.graph, ∃ x : A.domain, p = ⟨((x : H), A x), A.mem_graph x⟩ := fun p => by
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 p.2
    exact ⟨x, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
  have n0 : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have al : AntilipschitzWith (Real.toNNReal (1 + 2 / ‖μ‖)) φ := by
    refine φ.antilipschitz_of_bound fun p => ?_
    obtain ⟨x, rfl⟩ := gr p
    rw [φe, Real.coe_toNNReal _ (by positivity)]
    set n := ‖(x : H) + μ • A x‖
    have c1 : ‖(x : H)‖ ≤ n := b1 x
    have c2 : ‖μ‖ * ‖A x‖ ≤ 2 * n := by
      rw [← norm_smul]
      have e : μ • A x = ((x : H) + μ • A x) - x := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have c3 : ‖A x‖ ≤ 2 / ‖μ‖ * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ n0]
      linarith
    have nn : 0 ≤ n := norm_nonneg _
    have nd : 0 ≤ 2 / ‖μ‖ * n := by positivity
    show ‖((x : H), A x)‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have rc : IsClosed (LinearMap.range (φ : A.graph →ₗ[ℂ] H) : Set H) := by
    have k := al.isClosed_range φ.uniformContinuous
    rwa [LinearMap.range_coe]
  have top : LinearMap.range (φ : A.graph →ₗ[ℂ] H) = ⊤ := by
    rw [← IsClosed.submodule_topologicalClosure_eq rc, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have o : ∀ x : A.domain, (inner y ((x : H) + μ • A x) : ℂ) = 0 := fun x =>
      (Submodule.mem_orthogonal' _ _).1 hy _ ⟨⟨((x : H), A x), A.mem_graph x⟩, φe x⟩
    obtain ⟨m, hm⟩ := sa_mem hA (y := y) (w := -((starRingEnd ℂ) μ⁻¹ • y)) fun x => by
      have k := o x
      rw [inner_add_right, inner_smul_right] at k
      rw [inner_neg_left, inner_smul_left, Complex.conj_conj]
      have k2 : (inner y (A x) : ℂ) = μ⁻¹ * (μ * inner y (A x)) := by rw [inv_mul_cancel_left₀ hμ]
      rw [k2, eq_neg_of_add_eq_zero_right k, mul_neg]
    have k := b2 ⟨y, m⟩
    rw [hm] at k
    have e : y + (starRingEnd ℂ) μ • -((starRingEnd ℂ) μ⁻¹ • y) = 0 := by
      rw [smul_neg, smul_smul, ← map_mul, mul_inv_cancel₀ hμ, map_one, one_smul, add_neg_cancel]
    have k' : ‖y‖ ≤ ‖y + (starRingEnd ℂ) μ • -((starRingEnd ℂ) μ⁻¹ • y)‖ := k
    rw [e, norm_zero] at k'
    exact norm_eq_zero.1 (le_antisymm k' (norm_nonneg _))
  have hz : z ∈ LinearMap.range (φ : A.graph →ₗ[ℂ] H) := by
    rw [top]
    trivial
  obtain ⟨p, hp⟩ := hz
  obtain ⟨x, rfl⟩ := gr p
  exact ⟨x, hp⟩

/-- 補題（重）：自己共役な A の、増大的な定数倍は極大に増大的 -/
theorem sa_macc (hA : IsSelfAdjoint A) {a : ℂ} (ha : a ≠ 0) (acc : ∀ x : A.domain, 0 ≤ (a * inner (x : H) (A x)).re) : MAcc (a • A) where
  dense := hA.dense_domain
  acc := fun x => by
    have e : (inner (x : H) ((a • A) x) : ℂ) = a * inner (x : H) (A x) := inner_smul_right _ _ _
    rw [e]
    exact acc x
  range := fun s hs z => by
    obtain ⟨x, hx⟩ := sa_range hA (μ := (s : ℂ) * a) (mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') ha) (fun x => by
      rw [mul_assoc, Complex.re_ofReal_mul]
      exact mul_nonneg hs.le (acc x)) z
    refine ⟨x, Eq.trans ?_ hx⟩
    show (x : H) + (s : ℂ) • a • A x = _
    rw [smul_smul]

/-- e^{−taA} -/
theorem sa_semi (hA : IsSelfAdjoint A) {a : ℂ} (ha : a ≠ 0) (acc : ∀ x : A.domain, 0 ≤ (a * inner (x : H) (A x)).re) :
    ∃ W : ℝ → H →L[ℂ] H, Cs W ∧ ∀ x y : H, Gen W x y ↔ ∃ m : x ∈ A.domain, a • A ⟨x, m⟩ = y := hille_yosida (sa_macc hA ha acc)

/-! ### T(t) = e^{−tk̂} -/

/-- 補題（中）：対称な縮小半群で、生成子の核が 0 なら T(t)x → 0 -/
theorem symm_lim {T : ℝ → H →L[ℂ] H} (hT : Cs T) (sy : ∀ t, 0 ≤ t → ∀ x y, (inner (T t x) y : ℂ) = inner x (T t y))
    (k0 : ∀ y, Gen T y 0 → y = 0) (x : H) : Tendsto (fun t => T t x) atTop (𝓝 0) := by
  set h : ℝ → ℝ := fun t => ‖T (max t 0) x‖ ^ 2
  have anti : Antitone h := fun s t st => by
    have m0 : 0 ≤ max s 0 := le_max_right _ _
    have d0 : 0 ≤ max t 0 - max s 0 := sub_nonneg.2 (max_le_max st le_rfl)
    have e : T (max t 0) x = T (max t 0 - max s 0) (T (max s 0) x) := by rw [hT.add _ _ d0 m0, sub_add_cancel]
    show ‖T (max t 0) x‖ ^ 2 ≤ ‖T (max s 0) x‖ ^ 2
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (hT.le _ d0 _) 2
  have bd : BddBelow (range h) := ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact sq_nonneg _⟩
  have l := tendsto_atTop_ciInf anti bd
  set L := ⨅ t, h t
  have hL : ∀ t, L ≤ h t := fun t => ciInf_le bd t
  have hh : ∀ t, 0 ≤ t → h t = ‖T t x‖ ^ 2 := fun t ht => by
    show ‖T (max t 0) x‖ ^ 2 = _
    rw [max_eq_left ht]
  have ip : ∀ s t, 0 ≤ s → 0 ≤ t → (inner (T s x) (T t x) : ℂ).re = h ((s + t) / 2) := fun s t hs ht => by
    have m : 0 ≤ (s + t) / 2 := by linarith
    rw [hh _ m, ← inner_self_eq_norm_sq (𝕜 := ℂ), sy s hs, sy _ m, hT.add s t hs ht, hT.add _ _ m m, add_halves]
    rfl
  have ca : CauchySeq fun t => T t x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (l.eventually (gt_mem_nhds (show L < L + ε ^ 2 / 4 by have := sq_pos_of_pos hε; linarith))).exists_forall_of_atTop
    refine ⟨max N 0, fun s hs t ht => ?_⟩
    have s0 : 0 ≤ s := (le_max_right _ _).trans hs
    have t0 : 0 ≤ t := (le_max_right _ _).trans ht
    have e : ‖T s x - T t x‖ ^ 2 = h s + h t - 2 * h ((s + t) / 2) := by
      rw [@norm_sub_sq ℂ, hh s s0, hh t t0, ← ip s t s0 t0]
      show _ - 2 * (inner (T s x) (T t x) : ℂ).re + _ = _
      ring
    have k : ‖T s x - T t x‖ ^ 2 < ε ^ 2 := by
      rw [e]
      have a1 := hN s ((le_max_left _ _).trans hs)
      have a2 := hN t ((le_max_left _ _).trans ht)
      have a3 := hL ((s + t) / 2)
      have := sq_pos_of_pos hε
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le k
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ca
  have fx : ∀ r, 0 ≤ r → T r y = y := fun r hr => by
    refine tendsto_nhds_unique (((T r).continuous.tendsto y).comp hy) ?_
    refine (hy.comp (tendsto_atTop_add_const_left atTop r tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hT.add r t hr ht x).symm
  have y0 : y = 0 := k0 y (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [fx t (le_of_lt ht), sub_self, smul_zero])
  rwa [y0] at hy

/-- 定理（重）：自己共役で k̂ ≥ 0、核が 0 の k̂ から T(t) = e^{−tk̂} -/
theorem stone_T (hA : IsSelfAdjoint A) (pos : ∀ x : A.domain, 0 ≤ (inner (x : H) (A x) : ℂ).re) (k0 : ∀ x : A.domain, A x = 0 → x = 0) :
    ∃ T : ℝ → H →L[ℂ] H, Cs T ∧ (∀ x y : H, Gen T x y ↔ ∃ m : x ∈ A.domain, A ⟨x, m⟩ = y) ∧
      (∀ t, 0 ≤ t → ∀ x y, (inner (T t x) y : ℂ) = inner x (T t y)) ∧ ∀ x, Tendsto (fun t => T t x) atTop (𝓝 0) := by
  obtain ⟨T, hT, g⟩ := sa_semi hA one_ne_zero fun x => by
    rw [one_mul]
    exact pos x
  simp only [one_smul] at g
  have sy : ∀ t, 0 ≤ t → ∀ x y, (inner (T t x) y : ℂ) = inner x (T t y) := fun t ht x y =>
    adj_of_gen hT hT (fun x y a b ha hb => by
      obtain ⟨m, rfl⟩ := (g x a).1 ha
      obtain ⟨n, rfl⟩ := (g y b).1 hb
      exact sa_sym hA ⟨x, m⟩ ⟨y, n⟩) ht x y
  refine ⟨T, hT, g, sy, symm_lim hT sy fun y hy => ?_⟩
  obtain ⟨m, hm⟩ := (g y 0).1 hy
  exact congrArg Subtype.val (k0 _ hm)

/-! ### V(u) = e^{−iuD̂/ħ} -/

/-- 補題（中）：Re⟨x, Ax⟩ = 0 なら半群は等長 -/
theorem iso_of_gen {W : ℝ → H →L[ℂ] H} (hW : Cs W) (h : ∀ x y, Gen W x y → (inner x y : ℂ).re = 0) {t : ℝ} (ht : 0 ≤ t) (x : H) : ‖W t x‖ = ‖x‖ := by
  rcases ht.eq_or_lt with rfl | t0
  · rw [hW.zero]
  refine congrFun (Continuous.ext_on (f := fun x => ‖W t x‖) (g := fun x => ‖x‖) (gen_dense hW 1) (W t).continuous.norm continuous_norm fun x hx => ?_) x
  obtain ⟨y, g⟩ := hx
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => ‖W s x‖ ^ 2) (f' := fun _ => 0) t0.le
    (((hW.cont x).mono Icc_subset_Ici_self).norm.pow 2) (fun s hs => (nsq_deriv (cs_deriv hW g hs.1)).congr_deriv (by
      rw [inner_neg_right, Complex.neg_re, h _ _ (gen_inv hW g hs.1.le), neg_zero, mul_zero])) (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at k
  beta_reduce at k
  rw [hW.zero] at k
  have e : ‖W t x‖ ^ 2 = ‖x‖ ^ 2 := (sub_eq_zero.1 k.symm)
  have f := congrArg Real.sqrt e
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at f

/-- 補題（重）：互いに随伴な二つの等長な半群から、1 径数ユニタリ群 -/
theorem group_of_two {P M : ℝ → H →L[ℂ] H} (hP : Cs P) (hM : Cs M) (iP : ∀ t, 0 ≤ t → ∀ x, ‖P t x‖ = ‖x‖) (iM : ∀ t, 0 ≤ t → ∀ x, ‖M t x‖ = ‖x‖)
    (ad : ∀ t, 0 ≤ t → ∀ x y, (inner (P t x) y : ℂ) = inner x (M t y)) :
    ∃ V : ℝ → H →L[ℂ] H, Ug V ∧ (∀ t, 0 ≤ t → V t = P t) ∧ ∀ t, 0 ≤ t → V (-t) = M t := by
  have MP : ∀ t, 0 ≤ t → ∀ x, M t (P t x) = x := fun t ht x => ext_inner_left ℂ fun y => by
    rw [← ad t ht]
    exact (LinearIsometry.mk (P t : H →ₗ[ℂ] H) (iP t ht)).inner_map_map y x
  have PM : ∀ t, 0 ≤ t → ∀ x, P t (M t x) = x := fun t ht x => ext_inner_right ℂ fun y => by
    rw [ad t ht]
    exact (LinearIsometry.mk (M t : H →ₗ[ℂ] H) (iM t ht)).inner_map_map x y
  have K : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → ∀ x, P (a + c) (M (b + c) x) = P a (M b x) := fun a b c ha hb hc x => by
    rw [← hP.add a c ha hc, add_comm b c, ← hM.add c b hc hb, PM c hc]
  have eq : ∀ a b a' b', 0 ≤ a → 0 ≤ b → 0 ≤ a' → 0 ≤ b' → a - b = a' - b' → ∀ x, P a (M b x) = P a' (M b' x) := fun a b a' b' ha hb ha' hb' e x => by
    rw [← K a b b' ha hb hb', ← K a' b' b ha' hb' hb, add_comm b' b, show a + b' = a' + b by linarith]
  have sw : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ x, M b (P a x) = P a (M b x) := fun a b ha hb x => by
    rcases le_total b a with h | h
    · have d : 0 ≤ a - b := sub_nonneg.2 h
      have e1 : P a x = P b (P (a - b) x) := by rw [hP.add b _ hb d, add_sub_cancel]
      rw [e1, MP b hb, eq a b (a - b) 0 ha hb d le_rfl (by ring), hM.zero]
    · have d : 0 ≤ b - a := sub_nonneg.2 h
      have e1 : M b (P a x) = M (b - a) (M a (P a x)) := by rw [hM.add _ a d ha, sub_add_cancel]
      rw [e1, MP a ha, eq a b 0 (b - a) ha hb le_rfl d (by ring), hP.zero]
  let V : ℝ → H →L[ℂ] H := fun u => (P (max u 0)).comp (M (max (-u) 0))
  have Ve : ∀ u x, V u x = P (max u 0) (M (max (-u) 0) x) := fun _ _ => rfl
  have m0 : ∀ u : ℝ, 0 ≤ max u 0 := fun u => le_max_right _ _
  have md : ∀ u : ℝ, max u 0 - max (-u) 0 = u := fun u => by
    rcases le_total 0 u with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have Vp : ∀ t, 0 ≤ t → V t = P t := fun t ht => ContinuousLinearMap.ext fun x => by
    rw [Ve, max_eq_left ht, max_eq_right (neg_nonpos.2 ht), hM.zero]
  have Vm : ∀ t, 0 ≤ t → V (-t) = M t := fun t ht => ContinuousLinearMap.ext fun x => by
    rw [Ve, neg_neg, max_eq_left ht, max_eq_right (neg_nonpos.2 ht), hP.zero]
  have Va : ∀ u v x, V (u + v) x = V u (V v x) := fun u v x => by
    rw [Ve, Ve, Ve, sw _ _ (m0 v) (m0 (-u)), hP.add _ _ (m0 u) (m0 v), hM.add _ _ (m0 (-u)) (m0 (-v))]
    exact eq _ _ _ _ (m0 _) (m0 _) (add_nonneg (m0 _) (m0 _)) (add_nonneg (m0 _) (m0 _)) (by linarith [md u, md v, md (u + v)]) x
  refine ⟨V, ⟨?_, fun u v => ContinuousLinearMap.ext fun x => Va u v x, fun u x => ?_, fun x => ?_⟩, Vp, Vm⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [Vp 0 le_rfl, hP.zero]
    rfl
  · rw [Ve, iP _ (m0 _), iM _ (m0 _)]
  · refine continuous_iff_continuousAt.2 fun u0 => ?_
    set N := |u0| + 1
    have N0 : 0 < u0 + N := by
      have := neg_abs_le u0
      show 0 < u0 + (|u0| + 1)
      linarith
    have c : ContinuousAt (fun u => V (-N) (P (u + N) x)) u0 := by
      refine (V (-N)).continuous.continuousAt.comp (f := fun u => P (u + N) x) ?_
      have k : ContinuousAt (fun r => P r x) (u0 + N) := (hP.cont x).continuousAt (Ici_mem_nhds N0)
      exact ContinuousAt.comp (f := fun u : ℝ => u + N) k (continuous_id.add continuous_const).continuousAt
    refine c.congr ?_
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually (lt_mem_nhds N0)] with u hu
    have hu' : (0 : ℝ) < u + N := hu
    rw [← Vp _ hu'.le, ← Va]
    congr 2
    ring

/-- 定理（重）：自己共役な D̂ から V(u) = e^{−iuD̂/ħ}。生成子の向きは `dhat` と同じ（D̂x = iħ·(d/du)V(u)x|₀） -/
theorem stone_V (hA : IsSelfAdjoint A) {hb : ℝ} (h0 : hb ≠ 0) :
    ∃ V : ℝ → H →L[ℂ] H, Ug V ∧ ∀ x y : H, Gen V x y ↔ ∃ m : x ∈ A.domain, A ⟨x, m⟩ = -(Complex.I * hb) • y := by
  have hc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  have real : ∀ x : A.domain, (inner (x : H) (A x) : ℂ).im = 0 := fun x => by
    refine Complex.conj_eq_iff_im.1 ?_
    rw [inner_conj_symm, sa_sym hA]
  set a : ℂ := Complex.I / hb with ha
  have a0 : a ≠ 0 := div_ne_zero Complex.I_ne_zero hc
  have ar : ∀ r : ℂ, r.im = 0 → (a * r).re = 0 := fun r hr => by
    have e : a * r = ((hb⁻¹ : ℝ) : ℂ) * (Complex.I * r) := by
      rw [ha]
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, hr, neg_zero, mul_zero]
  have ar' : ∀ r : ℂ, r.im = 0 → (-a * r).re = 0 := fun r hr => by rw [neg_mul, Complex.neg_re, ar r hr, neg_zero]
  obtain ⟨P, hP, gP⟩ := sa_semi hA a0 fun x => (ar _ (real x)).ge
  obtain ⟨M, hM, gM⟩ := sa_semi hA (neg_ne_zero.2 a0) fun x => (ar' _ (real x)).ge
  obtain ⟨V, hV, Vp, -⟩ := group_of_two hP hM
    (fun t ht x => iso_of_gen hP (fun x y g => by
      obtain ⟨m, rfl⟩ := (gP x y).1 g
      rw [inner_smul_right]
      exact ar _ (real ⟨x, m⟩)) ht x)
    (fun t ht x => iso_of_gen hM (fun x y g => by
      obtain ⟨m, rfl⟩ := (gM x y).1 g
      rw [inner_smul_right]
      exact ar' _ (real ⟨x, m⟩)) ht x)
    (fun t ht x y => adj_of_gen hP hM (fun x y b d hb' hd => by
      obtain ⟨m, rfl⟩ := (gP x b).1 hb'
      obtain ⟨n, rfl⟩ := (gM y d).1 hd
      have ca : (starRingEnd ℂ) a = -a := by
        rw [ha, map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]
      rw [inner_smul_left, inner_smul_right, ca, sa_sym hA ⟨x, m⟩ ⟨y, n⟩]) ht x y)
  refine ⟨V, hV, fun x y => ?_⟩
  have e : Gen V x y ↔ Gen P x y := by
    refine tendsto_congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Vp t (le_of_lt ht)]
  have ia : -(Complex.I * (hb : ℂ)) * a = 1 := by
    rw [ha, neg_mul, mul_assoc, mul_div_cancel₀ _ hc, Complex.I_mul_I, neg_neg]
  rw [e, gP]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by rw [smul_smul, ia, one_smul]⟩
  · rintro ⟨m, h⟩
    exact ⟨m, by rw [h, smul_smul, mul_comm, ia, one_smul]⟩

end CFT.PhysInner
