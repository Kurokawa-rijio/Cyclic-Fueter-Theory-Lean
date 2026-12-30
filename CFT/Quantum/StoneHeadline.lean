/-
  VI.6：要請 (P1)〜(P3) を、自己共役な作用素 k̂ = K̂ − K₀ と D̂ の言葉だけで書く。

  k̂、D̂ が自己共役で、k̂ ≥ 0、k̂ の核が 0、ħ ≠ 0 とする。R = (k̂ + 1)⁻¹ はただ一つ定まる有界な作用素（`IsRes`）。
  * `vi6_stone`：k̂、D̂ を生成子にもつ表現 T(t) = e^{−tk̂}、V(u) = e^{−iuD̂/ħ}、V(u)T(t) = T(e^u t)V(u) がある
      ⇔ R が D̂ の定義域を保ち、そこで [D̂, R] = −iħR(1 − R)（`OpComm`）。表現は（t ≥ 0 で）ただ一つ
  * `irred_iff`：表現が既約 ⇔ k̂ とも D̂ とも交換する有界な作用素はスカラーだけ（`OpIrred`）
  * `vi6_operator`：さらに `OpComm` と `OpIrred` をみたせば、k̂、D̂ を生成子にもつ表現は既約で、標準の表現 S（L²(ℝ, du)、k = e^u）とユニタリ同値。
    L²((K₀, ∞), dK) の上の具体的な形は `phys_model`
  稠密な定義域の上の [D̂, k̂] = iħk̂ だけでは足りない（`InfinitesimalCounterexample`）。
-/
import CFT.Quantum.StoneGenerators
import CFT.Quantum.ResolventCommutator
import CFT.Foundations.HypothesisType
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `genP_eq` の、元と所属を分けて書いた形 -/
theorem genP_eq' {W : ℝ → H →L[ℂ] H} {c : ℂ} {x y : H} (h : Gen W x y) (m : x ∈ (genP W c).domain) : genP W c ⟨x, m⟩ = c • y :=
  genP_eq (c := c) ⟨x, m⟩ h

/-! ### 生成子の自己共役性（交換関係を使わない） -/

/-- 補題（中）：T(t) → 0 なら生成子の核は 0 -/
theorem gen_ker_zero [CompleteSpace H] {T : ℝ → H →L[ℂ] H} (hT : Cs T) (hl : ∀ x, Tendsto (fun t => T t x) atTop (𝓝 0)) (y : H) (h : Gen T y 0) : y = 0 := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hl y)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [cs_int hT h ht]
  simp

theorem genT_sa [CompleteSpace H] {T : ℝ → H →L[ℂ] H} (hT : Cs T) (sy : ∀ t, 0 ≤ t → ∀ x y, (inner (T t x) y : ℂ) = inner x (T t y)) :
    IsSelfAdjoint (genP T 1) := by
  have r : ∀ z, ∃ x : (genP T 1).domain, genP T 1 x + (1 : ℂ) • (x : H) = z := fun z => by
    obtain ⟨x, y, h, e⟩ := gen_range hT z
    refine ⟨⟨x, genP_mem h⟩, ?_⟩
    rw [genP_eq' h, one_smul, one_smul]
    exact e
  refine sa_of_range (gen_dense hT 1) (fun x y => ?_) 1 r (by rw [map_one]; exact r)
  obtain ⟨a, ha, ea⟩ := genP_spec x
  obtain ⟨b, hb, eb⟩ := genP_spec y
  rw [ea, eb, one_smul, one_smul]
  exact gen_adj (fun t ht => sy t ht.le) ha hb

theorem genV_sa [CompleteSpace H] {V : ℝ → H →L[ℂ] H} (hV : Ug V) {hb : ℝ} (h0 : hb ≠ 0) : IsSelfAdjoint (genP V (-(Complex.I * hb))) := by
  have c0 : Complex.I * (hb : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0)
  refine sa_of_range (gen_dense (ug_cs hV) _) (fun x y => ?_) (-(Complex.I * hb)) (fun z => ?_) fun z => ?_
  · obtain ⟨a, ha, ea⟩ := genP_spec x
    obtain ⟨b, hb', eb⟩ := genP_spec y
    rw [ea, eb, inner_smul_left, inner_smul_right, ug_skew hV ha hb', map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · obtain ⟨x, y, h, e⟩ := gen_range (ug_cs hV) ((-(Complex.I * hb))⁻¹ • z)
    refine ⟨⟨x, genP_mem h⟩, ?_⟩
    rw [genP_eq' h]
    show -(Complex.I * hb) • y + -(Complex.I * hb) • x = z
    rw [← smul_add, e, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr c0), one_smul]
  · obtain ⟨x, y, h, e⟩ := gen_range (ug_cs (ug_neg hV)) ((Complex.I * hb)⁻¹ • z)
    have h' : Gen V x (-y) := by
      have k := ug_gen_neg (ug_neg hV) h
      simpa only [neg_neg] using k
    refine ⟨⟨x, genP_mem h'⟩, ?_⟩
    rw [genP_eq' h', map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    show -(Complex.I * hb) • (-y) + (Complex.I * hb) • x = z
    rw [neg_smul_neg, ← smul_add, e, smul_smul, mul_inv_cancel₀ c0, one_smul]

theorem rep_ug (R : Rep H) : Ug R.V := ⟨R.V_zero, R.V_add, R.V_norm, R.V_cont⟩

/-! ### 作用素の言葉での条件 -/

/-- R = (k̂ + 1)⁻¹（定義） -/
def IsRes (k : H →ₗ.[ℂ] H) (R : H →L[ℂ] H) : Prop := ∀ z, ∃ m : R z ∈ k.domain, k ⟨R z, m⟩ + R z = z

/-- [D̂, R] = −iħR(1 − R)、R = (k̂ + 1)⁻¹ は D̂ の定義域を保つ（定義） -/
def OpComm (hb : ℝ) (k D : H →ₗ.[ℂ] H) : Prop := ∀ R : H →L[ℂ] H, IsRes k R →
  ∀ x : D.domain, ∃ m : R x ∈ D.domain, D ⟨R x, m⟩ - R (D x) = -(Complex.I * hb) • (R x - R (R x))

/-- B は A と交換する（BA ⊂ AB）（定義） -/
def CommOp (B : H →L[ℂ] H) (A : H →ₗ.[ℂ] H) : Prop := ∀ x : A.domain, ∃ m : B x ∈ A.domain, A ⟨B x, m⟩ = B (A x)

/-- k̂ とも D̂ とも交換する有界な作用素はスカラーだけ（定義） -/
def OpIrred (k D : H →ₗ.[ℂ] H) : Prop := ∀ B : H →L[ℂ] H, CommOp B k → CommOp B D → ∃ r : ℂ, B = r • 1

theorem genP_iff {W : ℝ → H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) {x y : H} : Gen W x y ↔ ∃ m : x ∈ (genP W c).domain, genP W c ⟨x, m⟩ = c • y := by
  constructor
  · intro h
    exact ⟨genP_mem h, genP_eq' h _⟩
  · rintro ⟨m, h⟩
    obtain ⟨y', g, e⟩ := genP_spec ⟨x, m⟩
    have q : y' = y := by
      have k := e.symm.trans h
      have k2 := congrArg (fun v => c⁻¹ • v) k
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using k2
    rwa [q] at g

/-- 生成子が A と一致すれば、作用素としても等しい -/
theorem genP_eq_of {W : ℝ → H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) {A : H →ₗ.[ℂ] H} (h : ∀ x y, Gen W x y ↔ ∃ m : x ∈ A.domain, A ⟨x, m⟩ = c • y) : genP W c = A := by
  have dm : ∀ x, x ∈ (genP W c).domain ↔ x ∈ A.domain := fun x => by
    constructor
    · rintro ⟨y, g⟩
      exact ((h x y).1 g).choose
    · intro m
      exact genP_mem ((h x (c⁻¹ • A ⟨x, m⟩)).2 ⟨m, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩)
  refine LinearPMap.ext (Submodule.ext dm) fun x y hxy => ?_
  obtain ⟨z, g, e⟩ := genP_spec x
  obtain ⟨m, q⟩ := (h x z).1 g
  rw [e, ← q]
  exact congrArg A (Subtype.ext hxy)

variable [CompleteSpace H]

theorem rep_unique_of {hb : ℝ} (h0 : hb ≠ 0) {T V : ℝ → H →L[ℂ] H} (hT : Cs T) (hV : Ug V) {R : Rep H} (h1 : khat R = genP T 1)
    (h2 : dhat R hb = genP V (-(Complex.I * hb))) : (∀ t, 0 ≤ t → R.T t = T t) ∧ ∀ u, R.V u = V u := by
  have c0 : -(Complex.I * (hb : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0))
  have gT : ∀ x y, Gen R.T x y → Gen T x y := fun x y g => by
    have k := (genP_iff (c := 1) one_ne_zero).1 g
    have e : genP R.T 1 = genP T 1 := h1
    rw [e] at k
    exact (genP_iff one_ne_zero).2 k
  have gV : ∀ x y, Gen R.V x y → Gen V x y := fun x y g => by
    have k := (genP_iff c0).1 g
    have e : genP R.V (-(Complex.I * hb)) = genP V (-(Complex.I * hb)) := h2
    rw [e] at k
    exact (genP_iff c0).2 k
  have p : ∀ t, 0 ≤ t → R.V t = V t := fun t ht => semigroup_unique (cs_V R) (ug_cs hV) gV ht
  refine ⟨fun t ht => semigroup_unique (cs_T R) hT gT ht, fun u => ?_⟩
  rcases le_total 0 u with h | h
  · exact p u h
  · refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    have a1 := ug_adj (rep_ug R) (-u) y x
    have a2 := ug_adj hV (-u) y x
    rw [neg_neg] at a1 a2
    rw [← a1, ← a2, p _ (neg_nonneg.2 h)]

omit [CompleteSpace H] in
theorem res_unique {T : ℝ → H →L[ℂ] H} (hT : Cs T) {R R' : H →L[ℂ] H} (h : IsRes (genP T 1) R) (h' : IsRes (genP T 1) R') : R = R' := by
  have g : ∀ {R : H →L[ℂ] H}, IsRes (genP T 1) R → ∀ z, Gen T (R z) (z - R z) := fun {R} h z => by
    obtain ⟨m, e⟩ := h z
    refine (genP_iff (c := 1) one_ne_zero).2 ⟨m, ?_⟩
    rw [one_smul]
    exact eq_sub_of_add_eq e
  exact ContinuousLinearMap.ext fun z => gen_inj1 hT (g h z) (g h' z)

theorem resL_isRes {T : ℝ → H →L[ℂ] H} (hT : Cs T) : IsRes (genP T 1) (resL hT) := fun z => by
  obtain ⟨m, e⟩ := (genP_iff (c := 1) one_ne_zero).1 (resL_gen hT z)
  refine ⟨m, ?_⟩
  rw [e, one_smul, sub_add_cancel]

/-- 補題（中）：作用素の言葉の交換関係と `InfComm` -/
theorem opComm_iff {hb : ℝ} (h0 : hb ≠ 0) {T V : ℝ → H →L[ℂ] H} (hT : Cs T) :
    OpComm hb (genP T 1) (genP V (-(Complex.I * hb))) ↔ InfComm (resL hT) V := by
  have c0 : -(Complex.I * (hb : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0))
  constructor
  · intro h x y g
    obtain ⟨m, e⟩ := h _ (resL_isRes hT) ⟨x, genP_mem g⟩
    refine (genP_iff c0).2 ⟨m, ?_⟩
    rw [genP_eq' g, ContinuousLinearMap.map_smul, sub_eq_iff_eq_add] at e
    rw [e, smul_add, add_comm]
  · intro h R hR x
    have eR := res_unique hT hR (resL_isRes hT)
    obtain ⟨y, g, e⟩ := genP_spec x
    obtain ⟨m, q⟩ := (genP_iff c0).1 (h _ _ g)
    rw [eR]
    refine ⟨m, ?_⟩
    rw [q, e, ContinuousLinearMap.map_smul, smul_add, add_sub_cancel_left]

/-- 定理（重・主）：k̂、D̂ を生成子にもつ表現がある ⇔ レゾルベントの交換関係。表現はただ一つ -/
theorem vi6_stone {k D : H →ₗ.[ℂ] H} (hk : IsSelfAdjoint k) (hD : IsSelfAdjoint D) (pos : ∀ x : k.domain, 0 ≤ (inner (x : H) (k x) : ℂ).re)
    (k0 : ∀ x : k.domain, k x = 0 → x = 0) {hb : ℝ} (h0 : hb ≠ 0) :
    (∃ T V : ℝ → H →L[ℂ] H, Cs T ∧ (∀ t, 0 ≤ t → ∀ x y, (inner (T t x) y : ℂ) = inner x (T t y)) ∧ (∀ x, Tendsto (fun t => T t x) atTop (𝓝 0)) ∧ Ug V ∧
      genP T 1 = k ∧ genP V (-(Complex.I * hb)) = D) ∧
    (∃! R : H →L[ℂ] H, IsRes k R) ∧
    ((∃ Re : Rep H, khat Re = k ∧ dhat Re hb = D) ↔ OpComm hb k D) ∧
    ∀ Re Re' : Rep H, khat Re = k → dhat Re hb = D → khat Re' = k → dhat Re' hb = D → (∀ t, 0 ≤ t → Re.T t = Re'.T t) ∧ ∀ u, Re.V u = Re'.V u := by
  have c0 : -(Complex.I * (hb : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0))
  obtain ⟨T, hT, gT, sy, lm⟩ := stone_T hk pos k0
  obtain ⟨V, hV, gV⟩ := stone_V hD h0
  have eT : genP T 1 = k := genP_eq_of one_ne_zero fun x y => by
    rw [one_smul]
    exact gT x y
  have eV : genP V (-(Complex.I * hb)) = D := genP_eq_of c0 gV
  refine ⟨⟨T, V, hT, sy, lm, hV, eT, eV⟩, ?_, ?_, ?_⟩
  · rw [← eT]
    exact ⟨resL hT, resL_isRes hT, fun R hR => res_unique hT hR (resL_isRes hT)⟩
  · constructor
    · rintro ⟨Re, h1, h2⟩
      rw [← h1, ← h2]
      exact (opComm_iff h0 (cs_T Re)).2 (infComm_of_intComm (cs_T Re) (rep_ug Re) Re.comm)
    · intro h
      rw [← eT, ← eV] at h
      have cm := intComm_of_infComm hT hV ((opComm_iff h0 hT).1 h)
      refine ⟨⟨T, V, ContinuousLinearMap.ext fun x => hT.zero x, fun s t hs ht => ContinuousLinearMap.ext fun x => (hT.add s t hs ht x).symm, sy,
        hT.le, hT.cont, lm, hV.zero, hV.add, hV.norm, hV.cont, cm⟩, eT, eV⟩
  · intro Re Re' a1 a2 b1 b2
    obtain ⟨p1, p2⟩ := rep_unique_of h0 hT hV (R := Re) (a1.trans eT.symm) (a2.trans eV.symm)
    obtain ⟨q1, q2⟩ := rep_unique_of h0 hT hV (R := Re') (b1.trans eT.symm) (b2.trans eV.symm)
    exact ⟨fun t ht => (p1 t ht).trans (q1 t ht).symm, fun u => (p2 u).trans (q2 u).symm⟩

/-! ### 既約性 -/

omit [CompleteSpace H] in
theorem commOp_gen {W : ℝ → H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) {B : H →L[ℂ] H} : CommOp B (genP W c) ↔ ∀ x y, Gen W x y → Gen W (B x) (B y) := by
  constructor
  · intro h x y g
    obtain ⟨m, e⟩ := h ⟨x, genP_mem g⟩
    refine (genP_iff hc).2 ⟨m, ?_⟩
    rw [e, genP_eq' g, ContinuousLinearMap.map_smul]
  · intro h x
    obtain ⟨y, g, e⟩ := genP_spec x
    obtain ⟨m, q⟩ := (genP_iff hc).1 (h _ _ g)
    exact ⟨m, by rw [q, e, ContinuousLinearMap.map_smul]⟩

omit [CompleteSpace H] in
theorem gen_of_comm {W : ℝ → H →L[ℂ] H} {B : H →L[ℂ] H} (h : ∀ t, 0 ≤ t → ∀ x, B (W t x) = W t (B x)) (x y : H) (g : Gen W x y) : Gen W (B x) (B y) := by
  refine ((B.continuous.tendsto y).comp g).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  show B (((t⁻¹ : ℝ) : ℂ) • (x - W t x)) = _
  rw [ContinuousLinearMap.map_smul, map_sub, h t (le_of_lt ht)]

/-- 定理（重）：表現が既約 ⇔ k̂、D̂ と交換する有界な作用素はスカラーだけ -/
theorem irred_iff (R : Rep H) {hb : ℝ} (h0 : hb ≠ 0) : Irred R ↔ OpIrred (khat R) (dhat R hb) := by
  have c0 : -(Complex.I * (hb : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0))
  constructor
  · intro ir B h1 h2
    have g1 := (commOp_gen one_ne_zero).1 h1
    have g2 := (commOp_gen c0).1 h2
    have bT : ∀ t, 0 ≤ t → ∀ x, B (R.T t x) = R.T t (B x) := fun t ht x => intertwine_of_gen (cs_T R) (cs_T R) B g1 ht x
    have bV0 : ∀ u, 0 ≤ u → ∀ x, B (R.V u x) = R.V u (B x) := fun t ht x => intertwine_of_gen (cs_V R) (cs_V R) B g2 ht x
    have hV := rep_ug R
    have bV : ∀ u x, B (R.V u x) = R.V u (B x) := fun u x => by
      rcases le_total 0 u with h | h
      · exact bV0 u h x
      · have k := bV0 (-u) (neg_nonneg.2 h) (R.V u x)
        rw [ug_mul hV, neg_add_cancel, ug_zero hV] at k
        rw [k, ug_mul hV, add_neg_cancel, ug_zero hV]
    rcases subsingleton_or_nontrivial H with s | s
    · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
    obtain ⟨r, hr⟩ : (spectrum ℂ B).Nonempty := spectrum.nonempty B
    refine ⟨r, ?_⟩
    by_contra ne
    set C : H →L[ℂ] H := r • 1 - B
    have C0 : C ≠ 0 := fun h => ne (sub_eq_zero.1 h).symm
    have cT : ∀ t, 0 ≤ t → ∀ x, C (R.T t x) = R.T t (C x) := fun t ht x => by
      show r • R.T t x - B (R.T t x) = R.T t (r • x - B x)
      rw [map_sub, ContinuousLinearMap.map_smul, bT t ht]
    have cV : ∀ u x, C (R.V u x) = R.V u (C x) := fun u x => by
      show r • R.V u x - B (R.V u x) = R.V u (r • x - B x)
      rw [map_sub, ContinuousLinearMap.map_smul, bV]
    let C' : H →L[ℂ] H := ContinuousLinearMap.adjoint C
    have ad : ∀ x y, (inner (C' x) y : ℂ) = inner x (C y) := fun x y => ContinuousLinearMap.adjoint_inner_left C y x
    have ad' : ∀ x y, (inner (C x) y : ℂ) = inner x (C' y) := fun x y => (ContinuousLinearMap.adjoint_inner_right C x y).symm
    have cT' : ∀ t, 0 ≤ t → ∀ x, C' (R.T t x) = R.T t (C' x) := fun t ht x => ext_inner_right ℂ fun y => by
      rw [ad, R.T_symm t ht, R.T_symm t ht, ad, cT t ht]
    have cV' : ∀ u x, C' (R.V u x) = R.V u (C' x) := fun u x => ext_inner_right ℂ fun y => by
      rw [ad, ug_adj hV, ug_adj hV, ad, cV]
    have C0' : C' ≠ 0 := fun h => C0 (ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
      rw [ad', h, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_left, inner_zero_right])
    obtain ⟨a, a0, ha⟩ := inner_unique ir C0 cT cV
    obtain ⟨b, b0, hb'⟩ := inner_unique ir C0' cT' cV'
    have ac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a0.ne'
    have bc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 b0.ne'
    have e1 : ∀ x, C' (C x) = (a : ℂ) • x := fun x => ext_inner_left ℂ fun y => by
      rw [← ad', ha, inner_smul_right]
    have e2 : ∀ x, C (C' x) = (b : ℂ) • x := fun x => ext_inner_left ℂ fun y => by
      rw [← ad, hb', inner_smul_right]
    have ab : (a : ℂ) = b := by
      obtain ⟨x, hx⟩ : ∃ x, C x ≠ 0 := by
        by_contra q
        push_neg at q
        exact C0 (ContinuousLinearMap.ext q)
      have k := e2 (C x)
      rw [e1, ContinuousLinearMap.map_smul] at k
      exact smul_left_injective ℂ hx k
    refine (spectrum.mem_iff.1 hr) ⟨⟨C, (a : ℂ)⁻¹ • C', ContinuousLinearMap.ext fun x => ?_, ContinuousLinearMap.ext fun x => ?_⟩, ?_⟩
    · show C ((a : ℂ)⁻¹ • C' x) = x
      rw [ContinuousLinearMap.map_smul, e2, smul_smul, ab, inv_mul_cancel₀ bc, one_smul]
    · show (a : ℂ)⁻¹ • C' (C x) = x
      rw [e1, smul_smul, inv_mul_cancel₀ ac, one_smul]
    · show C = algebraMap ℂ (H →L[ℂ] H) r - B
      rw [Algebra.algebraMap_eq_smul_one]
  · intro h K hc kT kV
    haveI : CompleteSpace K := hc.completeSpace_coe
    let P : H →L[ℂ] H := K.subtypeL.comp (orthogonalProjection K)
    have Pm : ∀ x, P x ∈ K := fun x => (orthogonalProjection K x).2
    have P1 : ∀ x ∈ K, P x = x := fun x hx => orthogonalProjection_eq_self_iff.2 hx
    have P0 : ∀ x ∈ Kᗮ, P x = 0 := fun x hx => congrArg Subtype.val (orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hx)
    have So : ∀ x, x - P x ∈ Kᗮ := fun x => sub_orthogonalProjection_mem_orthogonal x
    have cm : ∀ B : H →L[ℂ] H, (∀ x ∈ K, B x ∈ K) → (∀ x ∈ Kᗮ, B x ∈ Kᗮ) → ∀ x, P (B x) = B (P x) := fun B b1 b2 x => by
      have e : B x = B (P x) + B (x - P x) := by rw [← map_add, add_sub_cancel]
      rw [e, map_add, P1 _ (b1 _ (Pm x)), P0 _ (b2 _ (So x)), add_zero]
    have hV := rep_ug R
    have pT : ∀ t, 0 ≤ t → ∀ x, P (R.T t x) = R.T t (P x) := fun t ht => cm _ (kT t ht) fun x hx =>
      (Submodule.mem_orthogonal' _ _).2 fun y hy => by
        rw [R.T_symm t ht]
        exact (Submodule.mem_orthogonal' _ _).1 hx _ (kT t ht y hy)
    have pV : ∀ u x, P (R.V u x) = R.V u (P x) := fun u => cm _ (kV u) fun x hx =>
      (Submodule.mem_orthogonal' _ _).2 fun y hy => by
        rw [ug_adj hV]
        exact (Submodule.mem_orthogonal' _ _).1 hx _ (kV _ y hy)
    obtain ⟨r, hr⟩ := h P ((commOp_gen one_ne_zero).2 (gen_of_comm pT)) ((commOp_gen c0).2 (gen_of_comm fun u _ => pV u))
    by_cases kb : K = ⊥
    · exact Or.inl kb
    · right
      obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kb
      have k := P1 x hx
      rw [hr] at k
      have k' : r • x = (1 : ℂ) • x := by
        rw [one_smul]
        exact k
      have r1 : r = 1 := smul_left_injective ℂ x0 k'
      refine eq_top_iff.2 fun y _ => ?_
      have q := Pm y
      rw [hr, r1, one_smul] at q
      exact q

/-- 定理（重・主）：(P1)〜(P3) を作用素の言葉で書いた形。自己共役な k̂ ≥ 0（核は 0）と D̂ が、レゾルベントの交換関係と既約性をみたせば、
    k̂、D̂ を生成子にもつ表現があって、既約で、標準の表現とユニタリ同値（表現がただ一つであることは `vi6_stone`） -/
theorem vi6_operator [Nontrivial H] {k D : H →ₗ.[ℂ] H} (hk : IsSelfAdjoint k) (hD : IsSelfAdjoint D)
    (pos : ∀ x : k.domain, 0 ≤ (inner (x : H) (k x) : ℂ).re) (k0 : ∀ x : k.domain, k x = 0 → x = 0) {hb : ℝ} (h0 : hb ≠ 0)
    (hc : OpComm hb k D) (hi : OpIrred k D) : ∃ R : Rep H, khat R = k ∧ dhat R hb = D ∧ Irred R ∧ Equivalent R S := by
  obtain ⟨R, h1, h2⟩ := (vi6_stone hk hD pos k0 h0).2.2.1.2 hc
  have ir : Irred R := (irred_iff R h0).2 (by rw [h1, h2]; exact hi)
  exact ⟨R, h1, h2, ir, classification ir⟩

/-! ### 仮定をみたす例：標準の表現 -/

theorem S_pos (x : (khat S).domain) : 0 ≤ (inner (x : L2R) (khat S x) : ℂ).re := khat_nonneg S x
theorem S_ker (x : (khat S).domain) (h : khat S x = 0) : x = 0 := Subtype.ext (khat_inj S x h)

theorem vi6_stone_nonempty : hyp% vi6_stone :=
  ⟨⟨L2R, inferInstance, inferInstance, inferInstance, khat S, dhat S 1, khat_sa S, dhat_sa S one_ne_zero, S_pos, S_ker, 1, one_ne_zero, trivial⟩,
    ⟨L2R, inferInstance, inferInstance, inferInstance, khat S, dhat S 1, khat_sa S, dhat_sa S one_ne_zero, S_pos, S_ker, 1, one_ne_zero, S, S, rfl, rfl, rfl, rfl, 0, le_rfl, trivial⟩,
    ⟨L2R, inferInstance, inferInstance, inferInstance, khat S, dhat S 1, khat_sa S, dhat_sa S one_ne_zero, S_pos, S_ker, 1, one_ne_zero, S, S, rfl, rfl, rfl, rfl, 0, trivial⟩⟩

theorem commutator_iff_nonempty : hyp% commutator_iff := ⟨L2R, inferInstance, inferInstance, inferInstance, S.T, S.V, cs_T S, rep_ug S, trivial⟩

theorem irred_iff_nonempty : hyp% irred_iff := ⟨L2R, inferInstance, inferInstance, inferInstance, S, 1, one_ne_zero, trivial⟩

theorem vi6_operator_nonempty : hyp% vi6_operator :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, khat S, dhat S 1, khat_sa S, dhat_sa S one_ne_zero, S_pos, S_ker, 1, one_ne_zero,
    (vi6_stone (khat_sa S) (dhat_sa S one_ne_zero) S_pos S_ker one_ne_zero).2.2.1.1 ⟨S, rfl, rfl⟩, (irred_iff S one_ne_zero).1 S_irred, trivial⟩

end CFT.PhysInner
