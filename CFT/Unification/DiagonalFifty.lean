/-
  X.10（3）：対角の su(2) の作用での (3, 3) = 1 + 3 + 5。

  4×4 の対称トレースレス行列は、`comb s Y T`（s ∈ ℝ、Y ∈ su(2)、T は 3×3 の対称トレースレス行列）とただ一通りに書ける（`comb_unique`）。
  対角の su(2) の元 g4(X, X) は成分ごとに働く：s は動かず、Y ↦ [X, Y]（随伴 3）、T ↦ [r3(X), T]（`comb_action`）。T の空間は既約（`five_irreducible`）。
  さらに、部分環の埋め込み `g4`、`g6` が括弧を保って単射であること（`g6_lie`、`g4_inj`、`g6_inj`）。
-/
import CFT.Unification.PatiSalamFiftyFour

namespace CFT.OrthLie

open Matrix CFT.Ellipsoid54 CFT.RepresentationIrreducibility CFT.PatiSalamLie

set_option maxHeartbeats 1000000

/-- 三つの成分から 4×4 の行列を作る（定義）：s·diag(1, 1, 1, −3) + ι(A) + diag(T, 0) -/
def comb (s : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s + T 0 0, T 0 1, T 0 2, (A 0 1).im; T 1 0, s + T 1 1, T 1 2, (A 0 1).re; T 2 0, T 2 1, s + T 2 2, (A 0 0).im;
    (A 0 1).im, (A 0 1).re, (A 0 0).im, -3 * s]

/-- su(2) → so(3)（定義） -/
def r3 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2 * (A 0 0).im, -(2 * (A 0 1).re); -(2 * (A 0 0).im), 0, 2 * (A 0 1).im; 2 * (A 0 1).re, -(2 * (A 0 1).im), 0]

theorem forall_fin3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ a, p a := by
  intro a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- 補題（軽）：ι(Y) は comb の真ん中の成分 -/
theorem comb_iota (Y : su 2) : comb 0 Y.1 0 = (iota Y).1 := by
  show comb 0 Y.1 0 = iotaM Y.1
  unfold comb iotaM
  simp

theorem r3_surj {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = -M) : ∃ X : su 2, r3 X.1 = M := by
  have d : ∀ i, M i i = 0 := skew_diag hM
  have hs : ∀ i j, M j i = -M i j := fun i j => congrFun (congrFun hM i) j
  refine ⟨suCoord.symm ![M 0 1 / 2, -M 0 2 / 2, M 1 2 / 2], ?_⟩
  have h := suCoord.apply_symm_apply ![M 0 1 / 2, -M 0 2 / 2, M 1 2 / 2]
  generalize suCoord.symm ![M 0 1 / 2, -M 0 2 / 2, M 1 2 / 2] = X at h ⊢
  have y0 : (X.1 0 0).im = M 0 1 / 2 := congrFun h 0
  have y1 : (X.1 0 1).re = -M 0 2 / 2 := congrFun h 1
  have y2 : (X.1 0 1).im = M 1 2 / 2 := congrFun h 2
  unfold r3
  rw [y0, y1, y2]
  refine Matrix.ext (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
  · exact (d 0).symm
  · show 2 * (M 0 1 / 2) = M 0 1
    ring
  · show -(2 * (-M 0 2 / 2)) = M 0 2
    ring
  · show -(2 * (M 0 1 / 2)) = M 1 0
    rw [hs 0 1]
    ring
  · exact (d 1).symm
  · show 2 * (M 1 2 / 2) = M 1 2
    ring
  · show 2 * (-M 0 2 / 2) = M 2 0
    rw [hs 0 2]
    ring
  · show -(2 * (M 1 2 / 2)) = M 2 1
    rw [hs 1 2]
    ring
  · exact (d 2).symm

/-- 定理（重）：対角の su(2) の作用は成分ごと。s は不変、Y は随伴、T は so(3) の作用 -/
theorem comb_action (X Y : su 2) (s : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    g4 X.1 X.1 * comb s Y.1 T - comb s Y.1 T * g4 X.1 X.1 = comb 0 (⁅X, Y⁆ : su 2).1 (r3 X.1 * T - T * r3 X.1) := by
  obtain ⟨h1, h2, h3⟩ := su2_bracket X.2 Y.2
  show _ = comb 0 (X.1 * Y.1 - Y.1 * X.1) _
  have r : ∀ i j, (r3 X.1 * T - T * r3 X.1) i j
      = (r3 X.1 i 0 * T 0 j + r3 X.1 i 1 * T 1 j + r3 X.1 i 2 * T 2 j) - (T i 0 * r3 X.1 0 j + T i 1 * r3 X.1 1 j + T i 2 * r3 X.1 2 j) :=
    fun i j => by rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  unfold comb
  simp only [r]
  rw [h1, h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g4, r3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- 定理（重）：4×4 の対称トレースレス行列は、1 + 3 + 5 の成分でただ一通りに書ける -/
theorem comb_unique {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S ∈ symmTracelessSubmodule (Fin 4)) :
    ∃! p : ℝ × su 2 × symmTracelessSubmodule (Fin 3), S = comb p.1 p.2.1.1 p.2.2.1 := by
  have hs : ∀ i j, S j i = S i j := fun i j => congrFun (congrFun hS.1 i) j
  have ht : S 0 0 + S 1 1 + S 2 2 + S 3 3 = 0 := by
    have := hS.2
    rwa [Matrix.trace, Fin.sum_univ_four] at this
  let T : Matrix (Fin 3) (Fin 3) ℝ := !![S 0 0 + S 3 3 / 3, S 0 1, S 0 2; S 0 1, S 1 1 + S 3 3 / 3, S 1 2; S 0 2, S 1 2, S 2 2 + S 3 3 / 3]
  have hT : T ∈ symmTracelessSubmodule (Fin 3) := by
    constructor
    · exact Matrix.ext (forall_fin3 (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl))
    · rw [Matrix.trace, Fin.sum_univ_three]
      show S 0 0 + S 3 3 / 3 + (S 1 1 + S 3 3 / 3) + (S 2 2 + S 3 3 / 3) = 0
      linarith
  have h := suCoord.apply_symm_apply ![S 2 3, S 1 3, S 0 3]
  generalize suCoord.symm ![S 2 3, S 1 3, S 0 3] = Y at h
  have y0 : (Y.1 0 0).im = S 2 3 := congrFun h 0
  have y1 : (Y.1 0 1).re = S 1 3 := congrFun h 1
  have y2 : (Y.1 0 1).im = S 0 3 := congrFun h 2
  refine ⟨(-(S 3 3) / 3, Y, ⟨T, hT⟩), ?_, ?_⟩
  · show S = comb (-(S 3 3) / 3) Y.1 T
    unfold comb
    rw [y0, y1, y2]
    refine Matrix.ext (forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_))
    · show S 0 0 = -(S 3 3) / 3 + (S 0 0 + S 3 3 / 3)
      ring
    · rfl
    · rfl
    · rfl
    · exact hs 0 1
    · show S 1 1 = -(S 3 3) / 3 + (S 1 1 + S 3 3 / 3)
      ring
    · rfl
    · rfl
    · exact hs 0 2
    · exact hs 1 2
    · show S 2 2 = -(S 3 3) / 3 + (S 2 2 + S 3 3 / 3)
      ring
    · rfl
    · exact hs 0 3
    · exact hs 1 3
    · exact hs 2 3
    · show S 3 3 = -3 * (-(S 3 3) / 3)
      ring
  · rintro ⟨s, A, U⟩ hp
    have e : ∀ i j, S i j = comb s A.1 U.1 i j := fun i j => congrFun (congrFun hp i) j
    have e33 : S 3 3 = -3 * s := e 3 3
    have e00 : S 0 0 = s + U.1 0 0 := e 0 0
    have e11 : S 1 1 = s + U.1 1 1 := e 1 1
    have e22 : S 2 2 = s + U.1 2 2 := e 2 2
    have e01 : S 0 1 = U.1 0 1 := e 0 1
    have e02 : S 0 2 = U.1 0 2 := e 0 2
    have e12 : S 1 2 = U.1 1 2 := e 1 2
    have e10 : S 1 0 = U.1 1 0 := e 1 0
    have e20 : S 2 0 = U.1 2 0 := e 2 0
    have e21 : S 2 1 = U.1 2 1 := e 2 1
    have a0 : S 0 3 = (A.1 0 1).im := e 0 3
    have a1 : S 1 3 = (A.1 0 1).re := e 1 3
    have a2 : S 2 3 = (A.1 0 0).im := e 2 3
    have hs' : s = -(S 3 3) / 3 := by rw [e33]; ring
    have hA : A = Y := suCoord.injective (by
      rw [h, a0, a1, a2]
      rfl)
    have hU : U = ⟨T, hT⟩ := by
      refine Subtype.ext (Matrix.ext (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)))
      · show U.1 0 0 = S 0 0 + S 3 3 / 3
        linarith
      · exact e01.symm
      · exact e02.symm
      · exact e10.symm.trans (hs 0 1)
      · show U.1 1 1 = S 1 1 + S 3 3 / 3
        linarith
      · exact e12.symm
      · exact e20.symm.trans (hs 0 2)
      · exact e21.symm.trans (hs 1 2)
      · show U.1 2 2 = S 2 2 + S 3 3 / 3
        linarith
    rw [hs', hA, hU]

/-- 定理（重）：T の空間（3×3 の対称トレースレス行列、5 次元）は、対角の su(2) の作用で既約 -/
theorem five_irreducible (W : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) (hW : W ≤ symmTracelessSubmodule (Fin 3))
    (h : ∀ X : su 2, ∀ T ∈ W, r3 X.1 * T - T * r3 X.1 ∈ W) : W = ⊥ ∨ W = symmTracelessSubmodule (Fin 3) :=
  symmTraceless_lie_irreducible (by simp) W hW fun a b S hS => by
    obtain ⟨X, hX⟩ := r3_surj (skew_trans a b)
    have k := h X S hS
    rw [hX] at k
    exact k

/-- 補題（中）：g6 は括弧を保つ -/
theorem g6_lie {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ su 4) (hB : B ∈ su 4) : g6 A * g6 B - g6 B * g6 A = g6 (A * B - B * A) :=
  (congrArg Subtype.val (so6EquivSu4.symm.map_lie ⟨A, hA⟩ ⟨B, hB⟩)).symm

theorem g6_inj {A B : su 4} (h : g6 A.1 = g6 B.1) : A = B :=
  Subtype.ext (by rw [← f6_g6 A.2, ← f6_g6 B.2, h])

theorem g4_inj {A B C D : su 2} (h : g4 A.1 B.1 = g4 C.1 D.1) : A = C ∧ B = D :=
  ⟨Subtype.ext (by rw [← fL_g4 A.2 B.2, ← fL_g4 C.2 D.2, h]), Subtype.ext (by rw [← fR_g4 A.2 B.2, ← fR_g4 C.2 D.2, h])⟩

end CFT.OrthLie

