/-
  極限の測度の流れによる不変：軌道が O にとどまるだけでよい（VI.8）。

  `flow_invariant` は、可測集合 A のすべての点に共通の一つのコンパクト集合 K ⊂ O を仮定していた。ここでは、A の各点から出る解が
  [0, T] の間 O × E* にとどまることだけを仮定して ν(A_T) = ν(A) を示す（`flow_inv_open`）。
  証明：O を内側から埋めるコンパクト集合の列 F_n で、A_n = {z ∈ A : [0, T] の間 q ∈ F_n} と分ける。A_n は、U を F_n の近くで変えずに切り取った
  大域の流れ S^n を使うと A ∩ {z : [0, T] の間 S^n_t z ∈ F_n × E*} と等しいので可測。A_n は増えて A になる。
-/
import CFT.Quantum.MeasureUnique
import CFT.Quantum.NonemptyVI8

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O K0 : Set E} {e : ι → E} {G : ι → ι → ℝ} {U U' : E → ℝ} {ν : Measure (E × (E →L[ℝ] ℝ))}

/-- 補題（中）：O を埋めるコンパクト集合の増える列。O のコンパクト集合は、どれもそのどれかに入る -/
theorem compact_exhaust (hO : IsOpen O) : ∃ F : ℕ → Set E, (∀ n, IsCompact (F n)) ∧ (∀ n, F n ⊆ O) ∧ Monotone F ∧
    ∀ K, IsCompact K → K ⊆ O → ∃ n, K ⊆ F n := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace O := hO.locallyCompactSpace
  haveI : SecondCountableTopology E := secondCountable_of_proper
  let C : CompactExhaustion O := default
  refine ⟨fun n => Subtype.val '' C n, fun n => (C.isCompact n).image continuous_subtype_val, fun n => ?_, fun a b h => image_subset _ (C.subset h), fun K hK hKO => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · have e1 : (Subtype.val '' (Subtype.val ⁻¹' K : Set O)) = K := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 hKO
    have h1 : IsCompact (Subtype.val ⁻¹' K : Set O) := Subtype.isCompact_iff.2 (by rw [e1]; exact hK)
    obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact h1
    refine ⟨n, ?_⟩
    rw [← e1]
    exact image_subset _ hn

/-- [0, T] の間 −h/2 の流れの方程式をみたす曲線（定義） -/
def FlSol (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (T : ℝ) (y : ℝ → E × (E →L[ℝ] ℝ)) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt y (vel e G (y t).2, (1 / 2 : ℝ) • fderiv ℝ U (y t).1) (Icc 0 T) t

/-- 補題（中）：開集合 O′ の上で U = U′ なら、O′ にとどまる曲線については、U の流れの解と U′ の流れの解は同じ -/
theorem FlSol.congr {O' : Set E} (hO' : IsOpen O') (hq : ∀ q ∈ O', U' q = U q) {T : ℝ} {y : ℝ → E × (E →L[ℝ] ℝ)}
    (hy : ∀ t ∈ Icc 0 T, (y t).1 ∈ O') (h : FlSol e G U T y) : FlSol e G U' T y := fun t ht => by
  have f : fderiv ℝ U' (y t).1 = fderiv ℝ U (y t).1 := Filter.EventuallyEq.fderiv_eq (by filter_upwards [hO'.mem_nhds (hy t ht)] with q h using hq q h)
  rw [f]
  exact h t ht

/-- 補題（中）：大域 Lipschitz な場では、解は大域の流れに等しい -/
theorem FlSol.eq_flow {Kl : ℝ≥0} (hV : LipschitzWith Kl (Xh e G U)) {S : ℝ → E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)} (hS : Fl (Xh e G U) S) {T : ℝ}
    {y : ℝ → E × (E →L[ℝ] ℝ)} (h : FlSol e G U T y) : ∀ t ∈ Icc 0 T, y t = S t (y 0) := by
  have q : EqOn y (fun t => S t (y 0)) (Icc 0 T) := by
    refine ODE_solution_unique (v := fun _ => Xh e G U) (K := Kl) (fun _ => hV) (fun t ht => (h t ht).continuousWithinAt) (fun t ht => ?_)
      (fun t _ => (hS.der (y 0) t).continuousAt.continuousWithinAt) (fun t _ => (hS.der (y 0) t).hasDerivWithinAt) (by show y 0 = S 0 (y 0); rw [hS.zero])
    show HasDerivWithinAt y (Xh e G U (y t)) (Ici t) t
    exact (h t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact q

/-- 流れによる不変（定義）：A の各点から出る解が [0, T] の間 O × E* にとどまれば、測度は変わらない -/
def FlowInvO (O : Set E) (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (ν : Measure (E × (E →L[ℝ] ℝ))) : Prop :=
  ∀ (T : ℝ) (A : Set (E × (E →L[ℝ] ℝ))) (γ : E × (E →L[ℝ] ℝ) → ℝ → E × (E →L[ℝ] ℝ)), 0 ≤ T → MeasurableSet A →
    (∀ z ∈ A, γ z 0 = z) → (∀ z ∈ A, ∀ t ∈ Icc 0 T, HasDerivWithinAt (γ z) (vel e G (γ z t).2, (1 / 2 : ℝ) • fderiv ℝ U (γ z t).1) (Icc 0 T) t) →
    (∀ z ∈ A, ∀ t ∈ Icc 0 T, (γ z t).1 ∈ O) → ν ((fun z => γ z T) '' A) = ν A

/-- 定理（重・主）：共通のコンパクト集合を仮定しない不変性 -/
theorem flow_inv_open (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (hν : FlowInv O e G U ν) : FlowInvO O e G U ν := by
  intro T A γ hT hA g0 gd gO
  obtain ⟨F, hc, hs, hm, hall⟩ := compact_exhaust hO
  -- 解の q の部分は、どれかの F_n に入る
  have ent : ∀ y : ℝ → E × (E →L[ℝ] ℝ), FlSol e G U T y → (∀ t ∈ Icc 0 T, (y t).1 ∈ O) → ∃ n, ∀ t ∈ Icc 0 T, (y t).1 ∈ F n := fun y hy hyO => by
    have c : ContinuousOn (fun t => (y t).1) (Icc 0 T) := continuous_fst.comp_continuousOn fun t ht => (hy t ht).continuousWithinAt
    obtain ⟨n, hn⟩ := hall _ (isCompact_Icc.image_of_continuousOn c) (by rintro _ ⟨t, ht, rfl⟩; exact hyO t ht)
    exact ⟨n, fun t ht => hn ⟨t, ht, rfl⟩⟩
  -- 切り取った場と、その大域の流れ
  choose U' O' s1 s2 o1 o2 o3 o4 using fun n => cutU hO hU (hc n) (hs n)
  choose Kl k0 hV using fun n => Xh_lip (e := e) (G := G) (s1 n) (s2 n)
  choose S hS using fun n => fl (hV n)
  -- F_n にとどまる U の解は S^n
  have eq1 : ∀ n (y : ℝ → E × (E →L[ℝ] ℝ)), FlSol e G U T y → (∀ t ∈ Icc 0 T, (y t).1 ∈ F n) → ∀ t ∈ Icc 0 T, y t = S n t (y 0) := fun n y hy hyF =>
    (FlSol.congr (o1 n) (o4 n) (fun t ht => o2 n (hyF t ht)) hy).eq_flow (hV n) (hS n)
  -- S^n が F_n にとどまれば、U の解
  have sol : ∀ n z, (∀ t ∈ Icc 0 T, (S n t z).1 ∈ F n) → FlSol e G U T fun t => S n t z := fun n z hz => by
    have h1 : FlSol e G (U' n) T fun t => S n t z := fun t _ => ((hS n).der z t).hasDerivWithinAt
    exact FlSol.congr (o1 n) (fun q hq => (o4 n q hq).symm) (fun t ht => o2 n (hz t ht)) h1
  -- A_n の二つの書き方
  let B : ℕ → Set (E × (E →L[ℝ] ℝ)) := fun n => {z | z ∈ A ∧ ∀ t ∈ Icc 0 T, (γ z t).1 ∈ F n}
  have eB : ∀ n, B n = A ∩ ⋂ t ∈ Icc 0 T, {z | (S n t z).1 ∈ F n} := fun n => by
    ext z
    simp only [B, mem_setOf_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hz => ⟨fun h t ht => ?_, fun h t ht => ?_⟩
    · have a1 := eq1 n (γ z) (gd z hz) h t ht
      rw [g0 z hz] at a1
      rw [← a1]
      exact h t ht
    · obtain ⟨m, hm1⟩ := ent (γ z) (gd z hz) (gO z hz)
      have a1 := eq1 (max n m) (γ z) (gd z hz) (fun t ht => hm (le_max_right n m) (hm1 t ht)) t ht
      have a2 := eq1 (max n m) (fun t => S n t z) (sol n z h) (fun t ht => hm (le_max_left n m) (h t ht)) t ht
      beta_reduce at a2
      rw [(hS n).zero] at a2
      rw [g0 z hz] at a1
      rw [a1, ← a2]
      exact h t ht
  have mB : ∀ n, MeasurableSet (B n) := fun n => by
    rw [eB n]
    refine hA.inter (IsClosed.measurableSet (isClosed_biInter fun t ht => ?_))
    exact (hc n).isClosed.preimage (continuous_fst.comp (Fl.cont (hS n) (hV n) (k0 n) ht.1).1)
  have mono : Monotone B := fun a b hab z hz => ⟨hz.1, fun t ht => hm hab (hz.2 t ht)⟩
  have uB : ⋃ n, B n = A := by
    refine Subset.antisymm (iUnion_subset fun n z hz => hz.1) fun z hz => ?_
    obtain ⟨n, hn⟩ := ent (γ z) (gd z hz) (gO z hz)
    exact mem_iUnion.2 ⟨n, hz, hn⟩
  have st : ∀ n, ν ((fun z => γ z T) '' B n) = ν (B n) := fun n =>
    hν T (B n) (F n) γ hT (mB n) (hc n) (hs n) (fun z hz => g0 z hz.1) (fun z hz => gd z hz.1) fun z hz => hz.2
  have l1 := tendsto_measure_iUnion_atTop (μ := ν) mono
  have l2 := tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => (fun z => γ z T) '' B n) fun a b hab => image_subset _ (mono hab)
  rw [uB] at l1
  rw [← image_iUnion, uB] at l2
  exact tendsto_nhds_unique (l2.congr st) l1

/-- VI.8 A（定理・重）：半古典極限 m を m(b) = ∫b̂ dν と書く測度 ν ≥ 0（K × E* の上で有限、O × E* の上に載るもの）は、m ごとにただ一つ。
    ν は h = 0 の上に載り、可測集合 A の点から出る −h/2 の流れの解が [0, T] の間 O × E* にとどまるなら ν(A_T) = ν(A) -/
theorem limit_measure_open (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ} (h : Family μ O e G U ε Ψ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : (E × E → ℂ) → ℂ} (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (E × (E →L[ℝ] ℝ)), ((∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) ∧
      (∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν ∧ m b = ∫ p, hat μ b p.1 p.2 ∂ν) ∧
      (∀ᵐ p ∂ν, p.1 ∈ O ∧ sym e G U p.1 p.2 = 0) ∧ FlowInvO O e G U ν) ∧
      ∀ ν' : Measure (E × (E →L[ℝ] ℝ)), (∀ K, IsCompact K → K ⊆ O → ν' (K ×ˢ univ) < ⊤) → (∀ᵐ p ∂ν', p.1 ∈ O) →
        (∀ b, Test O b → m b = ∫ p, hat μ b p.1 p.2 ∂ν') → ν' = ν := by
  obtain ⟨ν, ⟨h1, h2, h3, h4⟩, h5⟩ := limit_measure_unique hO hG hU h hφ hm
  exact ⟨ν, ⟨h1, h2, h3, flow_inv_open hO hU h4⟩, h5⟩

open CFT.NonemptyVI8

/-- 仮定をみたす例 -/
theorem nv_limit_measure_unique : hyp% limit_measure_unique := by
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, O1, Fin 2, inferInstance, e2, G2, U2, ε, Ψ, O1_open, G2_symm, fun n => U2_smooth n _, h, φ, hφ, m, hm, trivial⟩

theorem nv_limit_measure_open : hyp% limit_measure_open := by
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, Fin 2, inferInstance, O1, e2, G2, U2, O1_open, G2_symm, fun n => U2_smooth n _, ε, Ψ, h, φ, hφ, m, hm, trivial⟩

theorem nv_flow_inv_open : hyp% flow_inv_open := by
  haveI := haar2
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  obtain ⟨ν, -, -, -, h4⟩ := limit_measure_full O1_open G2_symm (fun n => U2_smooth n _) h hφ hm
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Fin 2, inferInstance, O1, e2, G2, U2, ν, O1_open, fun n => U2_smooth n _, h4, trivial⟩

end CFT.Semiclassical
