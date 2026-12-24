/-
  VII.8 の仕上げ：電荷 Q = T₃L + T₃R + (B − L)/2 は選んで入れた式ではなく、条件から決まる。

  楕円体を保つ Lie 環 stab ≅ su(4) ⊕ su(2)_L ⊕ su(2)_R の元 X について、
    X の su(4) の部分が色の su(3) と可換で、X が ν_L と ν^c の状態を消す ⇔ X は Q の実数倍。
  さらに e_L の電荷を −1 とすると X = Q。
-/
import CFT.Unification.PatiSalamGeneration

namespace CFT.PatiSalamGeneration -- 電荷の一意性

set_option maxHeartbeats 3000000

open Matrix CFT CFT.PatiSalamLie CFT.SpinLie CFT.Spinor16 CFT.SpinorPatiSalam
open CFT.EllipsoidSymmetry (patiSalam stab)

/-- 状態 c の基底ベクトル（定義） -/
def st (c0 : C) : C → ℂ := fun c => if c = c0 then 1 else 0

/-- ν_L、e_L、ν^c の添字（定義） -/
abbrev cNu : C := Sum.inl (3, 0)
abbrev cE : C := Sum.inl (3, 1)
abbrev cNuc : C := Sum.inr (3, 1)

theorem t3Mat_00 : t3Mat 0 0 = Complex.I / 2 := by
  show (⟨0, 1 / 2⟩ : ℂ) = _
  apply Complex.ext <;> simp
theorem t3Mat_01 : t3Mat 0 1 = 0 := rfl
theorem t3Mat_10 : t3Mat 1 0 = 0 := rfl
theorem t3Mat_11 : t3Mat 1 1 = -(Complex.I / 2) := by
  show (⟨0, -(1 / 2)⟩ : ℂ) = _
  apply Complex.ext <;> simp
theorem blMat_33' : blMat 3 3 = -Complex.I := by
  rw [blMat_33]
  apply Complex.ext <;> simp

/-- 補題（中）：su(2) の元で (0, 0) 成分が i·s、(1, 0) 成分が 0 なら 2s·T₃ -/
theorem su2_diag {L : Matrix (Fin 2) (Fin 2) ℂ} (hL : L ∈ su 2) {s : ℝ} (h0 : L 0 0 = s * Complex.I)
    (h1 : L 1 0 = 0) : L = (2 * s) • t3Mat := by
  have ht := hL.2
  rw [Matrix.trace_fin_two] at ht
  have h2 := congrFun (congrFun hL.1 0) 1
  rw [Matrix.conjTranspose_apply, h1, star_zero, Matrix.neg_apply] at h2
  have h01 : L 0 1 = 0 := by linear_combination h2
  have h11 : L 1 1 = -(s * Complex.I) := by linear_combination ht - h0
  ext a b
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [h0, Matrix.smul_apply, t3Mat_00, Complex.real_smul]
    push_cast
    ring
  · rw [h01, Matrix.smul_apply, t3Mat_01, smul_zero]
  · rw [h1, Matrix.smul_apply, t3Mat_10, smul_zero]
  · rw [h11, Matrix.smul_apply, t3Mat_11, Complex.real_smul]
    push_cast
    ring

/-- 定理（重）：su(4) ⊕ su(2)_L ⊕ su(2)_R の元 p が、色と可換で ν_L と ν^c を消す
    ⇔ p = s·((B − L)/2, T₃, T₃) となる実数 s がある -/
theorem charge_core {p : Matrix (Fin 4) (Fin 4) ℂ × (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hp : p ∈ patiSalam) :
    ((∀ B ∈ su 3, p.1 * cEmb B = cEmb B * p.1) ∧ rep p (st cNu) = 0 ∧ rep p (st cNuc) = 0) ↔
      ∃ s : ℝ, p = s • ((1 / 2 : ℝ) • blMat, (t3Mat, t3Mat)) := by
  obtain ⟨h4, hL, hR⟩ := hp
  constructor
  · rintro ⟨hc, h1, h2⟩
    obtain ⟨t, ht⟩ := (color_centralizer h4).1 hc
    have hA : p.1 3 3 = -(t * Complex.I) := by
      rw [ht, Matrix.smul_apply, blMat_33', Complex.real_smul]
      ring
    have a1 := congrFun h1 (Sum.inl (3, 0))
    have a2 := congrFun h1 (Sum.inl (3, 1))
    have b1 := congrFun h2 (Sum.inr (3, 1))
    have b2 := congrFun h2 (Sum.inr (3, 0))
    rw [rep_l] at a1 a2
    rw [rep_r] at b1 b2
    simp [st, Fin.sum_univ_four, Fin.sum_univ_two] at a1 a2 b1 b2
    have l0 : p.2.1 0 0 = (t : ℝ) * Complex.I := by linear_combination a1 - hA
    have hAs : (starRingEnd ℂ) (p.1 3 3) = t * Complex.I := by
      rw [hA, _root_.map_neg, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hAs] at b1
    have hRt := hR.2
    rw [Matrix.trace_fin_two] at hRt
    have r0 : p.2.2 0 0 = (t : ℝ) * Complex.I := by linear_combination hRt - b1
    have r1 : p.2.2 1 0 = 0 := by
      have h3 := congrFun (congrFun hR.1 1) 0
      rw [Matrix.conjTranspose_apply, b2, star_zero, Matrix.neg_apply] at h3
      linear_combination h3
    refine ⟨2 * t, Prod.ext ?_ (Prod.ext (su2_diag hL l0 a2) (su2_diag hR r0 r1))⟩
    show p.1 = (2 * t) • ((1 / 2 : ℝ) • blMat)
    rw [ht, smul_smul]
    congr 1
    ring
  · rintro ⟨s, rfl⟩
    refine ⟨(color_centralizer h4).2 ⟨s * (1 / 2), smul_smul s (1 / 2 : ℝ) blMat⟩, ?_, ?_⟩
    · funext c
      rcases c with ⟨a, b⟩ | ⟨a, b⟩
      · rw [rep_l]
        revert a b
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
          simp [st, Fin.sum_univ_four, Fin.sum_univ_two, t3Mat_00, t3Mat_01, t3Mat_10, t3Mat_11, blMat_33',
            show blMat 0 3 = 0 from rfl, show blMat 1 3 = 0 from rfl, show blMat 2 3 = 0 from rfl] <;> ring
      · rw [rep_r]
        simp [st]
    · funext c
      rcases c with ⟨a, b⟩ | ⟨a, b⟩
      · rw [rep_l]
        simp [st]
      · rw [rep_r]
        revert a b
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
          simp [st, Fin.sum_univ_four, Fin.sum_univ_two, t3Mat_00, t3Mat_01, t3Mat_10, t3Mat_11, blMat_33',
            show blMat 0 3 = 0 from rfl, show blMat 1 3 = 0 from rfl, show blMat 2 3 = 0 from rfl] <;> ring

/-- 計算（中）：p = s·((B − L)/2, T₃, T₃) の e_L への作用は −i·s 倍（電荷 −s） -/
theorem charge_e (s : ℝ) :
    rep (s • ((1 / 2 : ℝ) • blMat, (t3Mat, t3Mat))) (st cE) cE = -(s * Complex.I) := by
  rw [rep_l]
  simp [st, Fin.sum_univ_four, Fin.sum_univ_two, t3Mat_11, blMat_33']
  ring

/-- VII.8 の電荷の一意性（定理・重）。`vii8_headline` (6)(7) の Φ、U のもとで、stab の元 X について
    (1) X の su(4) の部分が色の su(3) と可換で、σ(X) が ν_L と ν^c の状態を消す ⇔ X = t·Q（t は実数）。
    (2) さらに σ(X) の e_L の値が −i（電荷 −1）なら X = Q、逆も成り立つ。
    (3) 色の su(3) は su(4) の部分 Lie 環。
    状態は U で移した基底 st c。仮定：ρ > 0、ρ ≠ 1 -/
theorem charge_generator_unique {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    (∃ (Φ : stab ρ ≃ₗ⁅ℝ⁆ patiSalam) (U : sixteen ≃ₗ[ℂ] (C → ℂ)),
      (∀ (X : stab ρ) (ψ : sixteen),
        U ⟨spinLin G X.1 ψ.1, sixteen_invariant X.1 ψ.2⟩ = rep (Φ X).1 (U ψ)) ∧
      (∀ X : stab ρ, ((∀ B ∈ su 3, (Φ X).1.1 * cEmb B = cEmb B * (Φ X).1.1) ∧
          spinLin G X.1 (U.symm (st cNu)).1 = 0 ∧ spinLin G X.1 (U.symm (st cNuc)).1 = 0) ↔
        ∃ t : ℝ, X.1 = t • Qgen) ∧
      (∀ X : stab ρ, ((∀ B ∈ su 3, (Φ X).1.1 * cEmb B = cEmb B * (Φ X).1.1) ∧
          spinLin G X.1 (U.symm (st cNu)).1 = 0 ∧ spinLin G X.1 (U.symm (st cNuc)).1 = 0 ∧
          U ⟨spinLin G X.1 (U.symm (st cE)).1, sixteen_invariant X.1 (U.symm (st cE)).2⟩ cE = -Complex.I) ↔
        X.1 = Qgen)) ∧
    (particle cNu = .nuL ∧ particle cE = .eL ∧ particle cNuc = .nuc) ∧
    (∀ B ∈ su 3, cEmb B ∈ su 4) ∧ ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, cEmb ⁅A, B⁆ = ⁅cEmb A, cEmb B⁆ := by
  obtain ⟨_, _, _, _, _, ⟨Φ, U, hU, hB, hL, hR, _⟩, _, _⟩ := vii8_headline hρ hρ1
  have ha : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y => Φ.toLinearEquiv.map_add x y
  have hs : ∀ (t : ℝ) x, Φ (t • x) = t • Φ x := fun t x => Φ.toLinearEquiv.map_smul t x
  have hQ : (Φ ⟨Qgen, Qgen_mem ρ⟩).1 = ((1 / 2 : ℝ) • blMat, (t3Mat, t3Mat)) := by
    have e : (⟨Qgen, Qgen_mem ρ⟩ : stab ρ) = ⟨T3Lgen, T3Lgen_mem ρ⟩ + ⟨T3Rgen, T3Rgen_mem ρ⟩
        + (1 / 2 : ℝ) • ⟨BLgen, BLgen_mem ρ⟩ := rfl
    have e2 := congrArg Subtype.val (congrArg Φ e)
    rw [ha, ha, hs] at e2
    refine e2.trans ?_
    show (Φ ⟨T3Lgen, T3Lgen_mem ρ⟩).1 + (Φ ⟨T3Rgen, T3Rgen_mem ρ⟩).1
      + (1 / 2 : ℝ) • (Φ ⟨BLgen, BLgen_mem ρ⟩).1 = _
    rw [hL, hR, hB]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (0 : Matrix (Fin 4) (Fin 4) ℂ) + 0 + (1 / 2 : ℝ) • blMat = _
      rw [zero_add, zero_add]
    · show t3Mat + 0 + (1 / 2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [smul_zero, add_zero, add_zero]
    · show 0 + t3Mat + (1 / 2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [smul_zero, zero_add, add_zero]
  have hmul : ∀ (X : stab ρ) (t : ℝ), X.1 = t • Qgen ↔ (Φ X).1 = t • ((1 / 2 : ℝ) • blMat, (t3Mat, t3Mat)) := by
    intro X t
    have e : (Φ (t • ⟨Qgen, Qgen_mem ρ⟩)).1 = t • ((1 / 2 : ℝ) • blMat, (t3Mat, t3Mat)) := by
      rw [hs, ← hQ]
      rfl
    constructor
    · intro h
      have h1 : X = t • ⟨Qgen, Qgen_mem ρ⟩ := Subtype.ext h
      rw [h1, e]
    · intro h
      have h1 : Φ X = Φ (t • ⟨Qgen, Qgen_mem ρ⟩) := Subtype.ext (h.trans e.symm)
      exact congrArg Subtype.val (Φ.injective h1)
  have hz : ∀ (X : stab ρ) (v : C → ℂ), spinLin G X.1 (U.symm v).1 = 0 ↔ rep (Φ X).1 v = 0 := by
    intro X v
    have h := hU X (U.symm v)
    rw [U.apply_symm_apply] at h
    rw [← h]
    constructor
    · intro h1
      have h2 : (⟨spinLin G X.1 (U.symm v).1, sixteen_invariant X.1 (U.symm v).2⟩ : sixteen) = 0 :=
        Subtype.ext h1
      rw [h2, map_zero]
    · intro h1
      exact congrArg Subtype.val (U.map_eq_zero_iff.1 h1)
  have h1 : ∀ X : stab ρ, ((∀ B ∈ su 3, (Φ X).1.1 * cEmb B = cEmb B * (Φ X).1.1) ∧
      spinLin G X.1 (U.symm (st cNu)).1 = 0 ∧ spinLin G X.1 (U.symm (st cNuc)).1 = 0) ↔
      ∃ t : ℝ, X.1 = t • Qgen := by
    intro X
    rw [hz, hz, charge_core (Φ X).2]
    exact exists_congr fun t => (hmul X t).symm
  have h2 : ∀ (X : stab ρ) (t : ℝ), X.1 = t • Qgen →
      U ⟨spinLin G X.1 (U.symm (st cE)).1, sixteen_invariant X.1 (U.symm (st cE)).2⟩ cE = -(t * Complex.I) := by
    intro X t h
    rw [hU X (U.symm (st cE)), U.apply_symm_apply, (hmul X t).1 h, charge_e]
  refine ⟨⟨Φ, U, hU, h1, fun X => ⟨?_, fun h => ?_⟩⟩, ⟨rfl, rfl, rfl⟩, fun B hB => cEmb_mem hB, cEmb_lie⟩
  · rintro ⟨a, b, c, d⟩
    obtain ⟨t, ht⟩ := (h1 X).1 ⟨a, b, c⟩
    have h3 := (h2 X t ht).symm.trans d
    have h4 := congrArg Complex.im h3
    have h5 : t = 1 := by simpa using h4
    rw [ht, h5, one_smul]
  · have h' : X.1 = (1 : ℝ) • Qgen := by rw [h, one_smul]
    obtain ⟨a, b, c⟩ := (h1 X).2 ⟨1, h'⟩
    refine ⟨a, b, c, ?_⟩
    rw [h2 X 1 h', Complex.ofReal_one, one_mul]

end CFT.PatiSalamGeneration
