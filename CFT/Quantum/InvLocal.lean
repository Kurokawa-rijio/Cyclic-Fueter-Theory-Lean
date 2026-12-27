/-
  測度は流れで不変（VI.8）：一般の U の場合。

  U は O の上で滑らかであればよい。可測集合 A の点から出る −h/2 の流れの解が [0, T] の間 K₀ × E*（K₀ ⊂ O はコンパクト）にとどまるなら、
  時刻 T の像 A_T の測度は A の測度に等しい（`flow_invariant`）。U を K₀ の近くで変えずに切り取り、大域 Lipschitz な場に帰着させる。
-/
import CFT.Quantum.InvMeasure
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow
open scoped NNReal ENNReal Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O K0 : Set E} {e : ι → E} {G : ι → ι → ℝ} {U U' : E → ℝ} {ν : Measure (E × (E →L[ℝ] ℝ))}

/-- 補題（重）：切り取り。K₀ の近くで U と等しい、コンパクト台の滑らかな関数 -/
theorem cutU (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (hK : IsCompact K0) (hKO : K0 ⊆ O) :
    ∃ (U' : E → ℝ) (O' : Set E), (∀ n : ℕ, ContDiff ℝ n U') ∧ HasCompactSupport U' ∧ IsOpen O' ∧ K0 ⊆ O' ∧ O' ⊆ O ∧ ∀ q ∈ O', U' q = U q := by
  obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK hO hKO
  obtain ⟨f, f1, f0, -⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ, E) hK.isClosed h1
  have cf : ∀ n : ℕ, ContDiff ℝ n f := fun n => (f.contMDiff.contDiff).of_le (by exact_mod_cast le_top)
  have ts : tsupport (f : E → ℝ) ⊆ L := closure_minimal (fun x hx => by_contra fun hn => hx (f0 x hn)) hL.isClosed
  obtain ⟨W, hW, w1, w2⟩ := mem_nhdsSet_iff_exists.1 f1
  refine ⟨fun q => f q * U q, W ∩ O, fun n => contDiff_iff_contDiffAt.2 fun q => ?_, HasCompactSupport.intro hL fun q hq => ?_, hW.inter hO, subset_inter w1 hKO, inter_subset_right, fun q hq => ?_⟩
  · by_cases hq : q ∈ O
    · exact (cf n).contDiffAt.mul ((hU n).contDiffAt (hO.mem_nhds hq))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.1 fun h => hq (h2 (ts h))] with x hx
      rw [hx]; exact zero_mul _
  · show f q * U q = 0
    rw [f0 q hq, zero_mul]
  · show f q * U q = U q
    have : f q = 1 := w2 hq.1
    rw [this, one_mul]

/-- 補題（中）：切り取った場は大域 Lipschitz -/
theorem Xh_lip (hU : ∀ n : ℕ, ContDiff ℝ n U') (hs : HasCompactSupport U') : ∃ Kl : ℝ≥0, 0 < Kl ∧ LipschitzWith Kl (Xh e G U') := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ U') := (hU 2).fderiv_right (by norm_cast)
  obtain ⟨C1, h1⟩ := c1.lipschitzWith_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ)) le_rfl
  let l : (E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := vel e G
      map_add' := fun P P' => by
        unfold vel
        rw [← neg_add]
        refine congrArg Neg.neg ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [ContinuousLinearMap.add_apply, mul_add, add_smul]
      map_smul' := fun c P => by
        unfold vel
        rw [smul_neg]
        refine congrArg Neg.neg ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [ContinuousLinearMap.smul_apply, smul_eq_mul, smul_smul, RingHom.id_apply]
        congr 1
        ring }
  have h2 : LipschitzWith ‖LinearMap.toContinuousLinearMap l‖₊ (vel e G) := (LinearMap.toContinuousLinearMap l).lipschitz
  have h3 : LipschitzWith (‖(1 / 2 : ℝ)‖₊ * C1) fun q => (1 / 2 : ℝ) • fderiv ℝ U' q := (lipschitzWith_smul (1 / 2 : ℝ)).comp h1
  have h4 := (h2.comp LipschitzWith.prod_snd).prod (h3.comp LipschitzWith.prod_fst)
  exact ⟨_ + 1, add_pos_of_nonneg_of_pos (zero_le _) one_pos, h4.weaken (le_add_of_nonneg_right zero_le_one)⟩

/-- 補題（中）：試験関数の台の上で U = U′ なら flowOp は同じ -/
theorem flowOp_congr {O' : Set E} (hO' : IsOpen O') (hq : ∀ q ∈ O', U' q = U q) {b : E × E → ℂ} (hb : Test O' b) : flowOp e G U' b = flowOp e G U b := by
  funext p
  unfold flowOp
  by_cases hp : p.1 ∈ O'
  · have : fderiv ℝ U' p.1 = fderiv ℝ U p.1 := Filter.EventuallyEq.fderiv_eq (by filter_upwards [hO'.mem_nhds hp] with q h using hq q h)
    rw [this]
  · have : b p = 0 := image_eq_zero_of_nmem_tsupport fun h => hp (hb.sub h).1
    rw [this, zero_mul, zero_mul]

theorem Test.up {O' : Set E} (h : O' ⊆ O) {b : E × E → ℂ} (hb : Test O' b) : Test O b := ⟨hb.smooth, hb.cpt, hb.sub.trans (prod_mono h Subset.rfl)⟩

/-- 定理（重・主）：流れが O にとどまる間、ν は不変 -/
theorem flow_invariant (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O)
    (hf : ∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤)
    (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν)
    (hz : ∀ b, Test O b → ∫ p, hat μ (flowOp e G U b) p.1 p.2 ∂ν = 0)
    {T : ℝ} (hT : 0 ≤ T) {A : Set (E × (E →L[ℝ] ℝ))} (hA : MeasurableSet A) (hK0 : IsCompact K0) (hKO : K0 ⊆ O)
    {γ : E × (E →L[ℝ] ℝ) → ℝ → E × (E →L[ℝ] ℝ)} (g0 : ∀ z ∈ A, γ z 0 = z)
    (gd : ∀ z ∈ A, ∀ t ∈ Icc 0 T, HasDerivWithinAt (γ z) (vel e G (γ z t).2, (1 / 2 : ℝ) • fderiv ℝ U (γ z t).1) (Icc 0 T) t)
    (gK : ∀ z ∈ A, ∀ t ∈ Icc 0 T, (γ z t).1 ∈ K0) : ν ((fun z => γ z T) '' A) = ν A := by
  obtain ⟨U', O', s1, s2, o1, o2, o3, o4⟩ := cutU hO hU hK0 hKO
  obtain ⟨Kl, k0, hV⟩ := Xh_lip (e := e) (G := G) s1 s2
  obtain ⟨S, hS⟩ := fl hV
  have H : InvH μ O' e G U' S Kl ν :=
    { hO := o1
      hU := fun n => (s1 n).contDiffOn
      hV := hV
      hKl := k0
      h := hS
      hf := fun K hK hKO' => hf K hK (hKO'.trans o3)
      hz := fun b hb => by rw [flowOp_congr o1 o4 hb]; exact hz b (hb.up o3)
      hi := fun b hb => hi b (hb.up o3) }
  have eq : ∀ z ∈ A, EqOn (γ z) (fun t => S t z) (Icc 0 T) := fun z hz' => by
    refine ODE_solution_unique (v := fun _ => Xh e G U') (K := Kl) (fun _ => hV) (fun t ht => (gd z hz' t ht).continuousWithinAt) (fun t ht => ?_)
      (fun t _ => (hS.der z t).continuousAt.continuousWithinAt) (fun t _ => (hS.der z t).hasDerivWithinAt) (by show γ z 0 = S 0 z; rw [g0 z hz', hS.zero])
    have m : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have d := gd z hz' t m
    have f : fderiv ℝ U' (γ z t).1 = fderiv ℝ U (γ z t).1 := Filter.EventuallyEq.fderiv_eq (by filter_upwards [o1.mem_nhds (o2 (gK z hz' t m))] with q h using o4 q h)
    have e1 : Xh e G U' (γ z t) = (vel e G (γ z t).2, (1 / 2 : ℝ) • fderiv ℝ U (γ z t).1) := by unfold Xh; rw [f]
    show HasDerivWithinAt (γ z) (Xh e G U' (γ z t)) (Ici t) t
    rw [e1]
    exact d.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have im : (fun z => γ z T) '' A = S T '' A := image_congr fun z hz' => eq z hz' ⟨hT, le_rfl⟩
  rw [im]
  refine H.borel hT hA hK0 o2 fun z hz' t ht => ?_
  have := eq z hz' ht
  simp only at this
  rw [← this]
  exact gK z hz' t ht

end CFT.Semiclassical

