/-
  IX.34 の 4 段目:π₂(S²) ≅ ℤ(Mathlib のホモトピー群で)

  S² = {y ∈ ℍ : y² = −1}(部分空間の位相)、基点 i。Mathlib の `π_ 2` は、[0,1]² → S² で縁を基点に移すものの、
  縁を止めたホモトピー類の群である。
    * degLoop:縁つきの正方形の次数。ホモトピーで変わらない
    * piTwo:次数は群の同型 π₂(S², i) ≅ ℤ を与える
    * piTwo_gen:genLoop(gen を正方形に制限したもの)の類の行き先は 1。したがって genLoop の類は生成元
    * homotopic_iff:二つの縁つき写像がホモトピックなのは、次数が等しいとき、かつそのときに限る

  断り:
    * 次数は `Deg`(持ち上げの偏角の巻き数)の意味。積分 (1/4π)∫ との一致(C² 級のとき)は
      HopfDegreeIntegral.lean と、HopfHedgehog.lean の degLoop_integral
    * 群は ℤ を掛け算の記号で書いた `Multiplicative ℤ`。行き先の「1」は単位元ではなく、整数の 1(`ofAdd 1`)
    * 基点は i だけ。ほかの基点への移行は述べていない
    * Mathlib の積は ⟦p⟧ * ⟦q⟧ = ⟦q、p の順につないだもの⟧(ℤ は可換なので和には影響しない)
-/
import CFT.Quantum.HopfDegreeAlgebra
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Group.TypeTags.Hom

namespace CFT.HopfDeg

open Quaternion Set
open scoped unitInterval Topology Topology.Homotopy

/-- S² を位相空間と見たもの -/
abbrev S2 : Type := {y : ℍ[ℝ] // IsS2 y}

/-- 基点 i -/
def bp : S2 := ⟨qi, qi_sphere⟩

/-- 正方形の座標 -/
noncomputable def sqPt (x y : ℝ) : Fin 2 → I := ![pj x, pj y]

theorem continuous_sqPt : Continuous fun z : ℝ × ℝ => sqPt z.1 z.2 := by
  have h := continuous_pj
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact h.comp continuous_fst
  · exact h.comp continuous_snd

theorem sqPt_out {x y : ℝ} (h : Out x y) : sqPt x y ∈ Cube.boundary (Fin 2) := by
  rcases h with h | h | h | h
  · exact ⟨0, Or.inl (Subtype.ext (pj_le h))⟩
  · exact ⟨0, Or.inr (Subtype.ext (pj_ge h))⟩
  · exact ⟨1, Or.inl (Subtype.ext (pj_le h))⟩
  · exact ⟨1, Or.inr (Subtype.ext (pj_ge h))⟩

theorem sqPt_coe (t : Fin 2 → I) : sqPt (t 0) (t 1) = t := by
  funext i
  fin_cases i
  · exact projIcc_val zero_le_one _
  · exact projIcc_val zero_le_one _

theorem out_of_boundary {t : Fin 2 → I} (h : t ∈ Cube.boundary (Fin 2)) :
    Out (t 0 : ℝ) (t 1 : ℝ) := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · rcases hi with hi | hi
    · left; exact (congrArg Subtype.val hi).le
    · right; left; exact (congrArg Subtype.val hi).ge
  · rcases hi with hi | hi
    · right; right; left; exact (congrArg Subtype.val hi).le
    · right; right; right; exact (congrArg Subtype.val hi).ge

/-- 縁つきの写像を ℝ² 全体に延ばしたもの -/
noncomputable def toSq (p : Ω^ (Fin 2) S2 bp) (x y : ℝ) : ℍ[ℝ] := (p (sqPt x y)).1

theorem toSq_isSq (p : Ω^ (Fin 2) S2 bp) : IsSq (toSq p) where
  cont := continuous_subtype_val.comp (p.1.continuous.comp continuous_sqPt)
  sph x y := (p (sqPt x y)).2
  out x y h := congrArg Subtype.val (p.2 _ (sqPt_out h))

/-- 次数 -/
noncomputable def degLoop (p : Ω^ (Fin 2) S2 bp) : ℤ := (exists_deg (toSq_isSq p)).choose

theorem degLoop_spec (p : Ω^ (Fin 2) S2 bp) : Deg (toSq p) (degLoop p) :=
  (exists_deg (toSq_isSq p)).choose_spec

theorem degLoop_eq {p : Ω^ (Fin 2) S2 bp} {k : ℤ} (h : Deg (toSq p) k) : degLoop p = k :=
  deg_unique (toSq_isSq p) (degLoop_spec p) h

/-- 次数はホモトピーで変わらない -/
theorem degLoop_homotopic {p q : Ω^ (Fin 2) S2 bp} (h : GenLoop.Homotopic p q) :
    degLoop p = degLoop q := by
  obtain ⟨H⟩ := h
  have hp := continuous_pj
  refine deg_homotopy (G := fun s x y => (H (pj s, sqPt x y)).1) ?_ (fun s x y => (H _).2) ?_ ?_ ?_
  · refine continuous_subtype_val.comp (H.continuous.comp ?_)
    exact (hp.comp continuous_fst).prod_mk (continuous_sqPt.comp continuous_snd)
  · intro s x y ho
    have h1 := H.eq_fst (pj s) (sqPt_out ho)
    show (H (pj s, sqPt x y)).1 = qi
    rw [h1]
    exact congrArg Subtype.val (p.2 _ (sqPt_out ho))
  · have e : (fun x y => (H (pj 0, sqPt x y)).1) = toSq p := by
      funext x y
      rw [show pj 0 = 0 from Subtype.ext (pj_le le_rfl), H.apply_zero]; rfl
    show Deg (fun x y => (H (pj 0, sqPt x y)).1) _
    rw [e]; exact degLoop_spec p
  · have e : (fun x y => (H (pj 1, sqPt x y)).1) = toSq q := by
      funext x y
      rw [show pj 1 = 1 from Subtype.ext (pj_ge le_rfl), H.apply_one]; rfl
    show Deg (fun x y => (H (pj 1, sqPt x y)).1) _
    rw [e]; exact degLoop_spec q

/-- つないだものは cat -/
theorem toSq_trans (p q : Ω^ (Fin 2) S2 bp) :
    toSq (GenLoop.transAt 1 p q) = cat (toSq p) (toSq q) := by
  funext x y
  have hu : ∀ z : ℝ, Function.update (sqPt x y) 1 (pj z) = sqPt x z := by
    intro z; funext i; fin_cases i <;> simp [sqPt]
  have h2 : ∀ {y : ℝ}, pj (2 * (pj y : ℝ)) = pj (2 * y) := by
    intro y
    by_cases h : y ∈ Icc (0 : ℝ) 1
    · rw [pj_of_mem h]
    · rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · apply Subtype.ext; rw [pj_le h.le, mul_zero, pj_le le_rfl, pj_le (by linarith)]
      · apply Subtype.ext; rw [pj_ge h.le, pj_ge (by norm_num), pj_ge (by linarith)]
  have h3 : ∀ {y : ℝ}, pj (2 * (pj y : ℝ) - 1) = pj (2 * y - 1) := by
    intro y
    by_cases h : y ∈ Icc (0 : ℝ) 1
    · rw [pj_of_mem h]
    · rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · apply Subtype.ext; rw [pj_le h.le, pj_le (by norm_num), pj_le (by linarith)]
      · apply Subtype.ext; rw [pj_ge h.le, pj_ge (by norm_num), pj_ge (by linarith)]
  have h4 : (pj y : ℝ) ≤ 1 / 2 ↔ y ≤ 1 / 2 := by
    by_cases h : y ∈ Icc (0 : ℝ) 1
    · rw [pj_of_mem h]
    · rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · rw [pj_le h.le]; constructor <;> intro <;> linarith
      · rw [pj_ge h.le]; constructor <;> intro <;> linarith
  have h5 : GenLoop.transAt 1 p q (sqPt x y) = if (pj y : ℝ) ≤ 1 / 2
      then p (Function.update (sqPt x y) 1 (pj (2 * pj y)))
      else q (Function.update (sqPt x y) 1 (pj (2 * pj y - 1))) := rfl
  show (GenLoop.transAt 1 p q (sqPt x y)).1 = cat (toSq p) (toSq q) x y
  rw [h5, h2, h3, hu, hu]
  unfold cat
  by_cases h : y ≤ 1 / 2
  · rw [if_pos (h4.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (h4.mp h')), if_neg h]; rfl

/-- 次数 0 の縁つき写像は定数とホモトピック -/
theorem null_of_degLoop {p : Ω^ (Fin 2) S2 bp} (h : degLoop p = 0) :
    GenLoop.Homotopic p (GenLoop.const : Ω^ (Fin 2) S2 bp) := by
  have h0 := degLoop_spec p
  rw [h] at h0
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := deg_zero_null (toSq_isSq p) h0
  refine ⟨⟨⟨⟨fun w => ⟨K w.1 (w.2 0) (w.2 1), k2 _ _ _⟩, ?_⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · have h6 : Continuous fun w : I × (Fin 2 → I) => K w.1 (w.2 0) (w.2 1) :=
      k1.comp (by fun_prop : Continuous fun w : I × (Fin 2 → I) =>
        ((w.1 : ℝ), (w.2 0 : ℝ), (w.2 1 : ℝ)))
    exact h6.subtype_mk _
  · apply Subtype.ext
    show K ((0 : I) : ℝ) (t 0) (t 1) = (p t).1
    rw [show ((0 : I) : ℝ) = 0 from rfl, k4]
    show (p (sqPt (t 0) (t 1))).1 = (p t).1
    rw [sqPt_coe]
  · apply Subtype.ext
    show K ((1 : I) : ℝ) (t 0) (t 1) = qi
    rw [show ((1 : I) : ℝ) = 1 from rfl, k5]
  · intro s t ht
    apply Subtype.ext
    show K s (t 0) (t 1) = (p t).1
    rw [k3 _ _ _ (out_of_boundary ht), show p t = bp from p.2 t ht]; rfl

/-- 縁つき写像のホモトピー類 -/
def cls (p : Ω^ (Fin 2) S2 bp) : π_ 2 S2 bp := Quotient.mk _ p

/-- 次数(ホモトピー類の上) -/
noncomputable def degCls : π_ 2 S2 bp → Multiplicative ℤ :=
  Quotient.lift (fun p => Multiplicative.ofAdd (degLoop p)) fun _ _ h =>
    congrArg Multiplicative.ofAdd (degLoop_homotopic h)

theorem degCls_cls (p : Ω^ (Fin 2) S2 bp) : degCls (cls p) = Multiplicative.ofAdd (degLoop p) := rfl

theorem cls_mul (p q : Ω^ (Fin 2) S2 bp) : cls p * cls q = cls (GenLoop.transAt 1 q p) :=
  HomotopyGroup.mul_spec (i := (1 : Fin 2)) (p := p) (q := q)

theorem exists_cls (a : π_ 2 S2 bp) : ∃ p, cls p = a := Quotient.exists_rep a

/-- 次数を群の準同型と見たもの -/
noncomputable def degHom : π_ 2 S2 bp →* Multiplicative ℤ :=
  MonoidHom.mk' degCls (by
    intro a b
    obtain ⟨p, rfl⟩ := exists_cls a
    obtain ⟨q, rfl⟩ := exists_cls b
    have h : degLoop (GenLoop.transAt 1 q p) = degLoop q + degLoop p :=
      degLoop_eq (by rw [toSq_trans]; exact deg_cat (degLoop_spec q) (degLoop_spec p))
    rw [cls_mul, degCls_cls, degCls_cls, degCls_cls, h, add_comm, ofAdd_add])

theorem degHom_cls (p : Ω^ (Fin 2) S2 bp) : degHom (cls p) = Multiplicative.ofAdd (degLoop p) := rfl

/-- 次数 1 の例を縁つき写像と見たもの -/
noncomputable def genLoop : Ω^ (Fin 2) S2 bp :=
  ⟨⟨fun t => ⟨gen (t 0) (t 1), gen_isSq.sph _ _⟩,
    Continuous.subtype_mk (gen_isSq.cont.comp (by fun_prop : Continuous fun t : Fin 2 → I =>
      ((t 0 : ℝ), (t 1 : ℝ)))) _⟩,
    fun t ht => Subtype.ext (gen_isSq.out _ _ (out_of_boundary ht))⟩

theorem degLoop_gen : degLoop genLoop = 1 := by
  refine degLoop_eq ?_
  have e : toSq genLoop = gen := by
    funext x y
    exact sq_pj gen_isSq.out x y
  rw [e]; exact gen_deg

theorem degHom_injective : Function.Injective degHom := by
  rw [injective_iff_map_eq_one]
  intro a h
  obtain ⟨p, rfl⟩ := exists_cls a
  have h1 : degLoop p = 0 := Multiplicative.ofAdd.injective h
  exact Quotient.sound (null_of_degLoop h1)

theorem degHom_surjective : Function.Surjective degHom := by
  intro n
  refine ⟨cls genLoop ^ (Multiplicative.toAdd n), ?_⟩
  rw [map_zpow, degHom_cls, degLoop_gen, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- **π₂(S², i) ≅ ℤ**(次数による同型) -/
noncomputable def piTwo : π_ 2 S2 bp ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective degHom ⟨degHom_injective, degHom_surjective⟩

theorem piTwo_apply (p : Ω^ (Fin 2) S2 bp) :
    piTwo (cls p) = Multiplicative.ofAdd (degLoop p) := rfl

theorem piTwo_gen : piTwo (cls genLoop) = Multiplicative.ofAdd 1 := by
  rw [piTwo_apply, degLoop_gen]

/-- 二つの縁つき写像がホモトピックなのは、次数が等しいとき、かつそのときに限る -/
theorem homotopic_iff (p q : Ω^ (Fin 2) S2 bp) :
    GenLoop.Homotopic p q ↔ degLoop p = degLoop q := by
  refine ⟨degLoop_homotopic, fun h => ?_⟩
  have h1 : cls p = cls q := degHom_injective (by rw [degHom_cls, degHom_cls, h])
  exact Quotient.exact h1

end CFT.HopfDeg -- IX.34
