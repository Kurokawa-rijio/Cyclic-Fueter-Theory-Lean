/-
  X.10：見出しの組立て。S⁹ の楕円体の変形（10×10 の対称トレースレス行列、54 次元）の、Pati–Salam の部分環のもとでの分解と、随伴 Higgs の候補。

  作用はすべて Lie 環の段：P = diag(g4(X, Y), g6(C))（X, Y ∈ su(2)、C ∈ su(4)）が S ↦ [P, S] で働く。
  54 = (1, 1) + (3, 3) + (1, 20′) + (4, 6)。各成分は既約で、対角の su(2) のもとでは (3, 3) = 1 + 3 + 5、その 3 が随伴。
  「随伴 Higgs の候補」は表現の同定であり、4 次元の場としての運動項やポテンシャルは含まない。
-/
import CFT.Unification.DiagonalFifty
import CFT.Unification.SphereHarmonics

namespace CFT.OrthLie

open Matrix CFT.Ellipsoid54 CFT.RepresentationIrreducibility CFT.PatiSalamLie TensorProduct

set_option maxHeartbeats 1000000

/-- Pati–Salam の部分環の元（定義） -/
def psE (X Y : su 2) (C : su 4) : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ := fromBlocks (g4 X.1 Y.1) 0 0 (g6 C.1)

/-- 54 の元を四つの成分から作る（定義、`blockDecompEquiv` の逆写像と同じ式） -/
noncomputable def mk54 (S₁ : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 4) (Fin 6) ℝ) (S₂ : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ) :
    Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ := fromBlocks (S₁ + (t / 4) • 1) R Rᵀ (S₂ - (t / 6) • 1)

/-- 定理（中）：成分ごとの作用 -/
theorem psE_action (X Y : su 2) (C : su 4) (S₁ : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 4) (Fin 6) ℝ) (S₂ : Matrix (Fin 6) (Fin 6) ℝ)
    (t : ℝ) : psE X Y C * mk54 S₁ R S₂ t - mk54 S₁ R S₂ t * psE X Y C
      = mk54 (g4 X.1 Y.1 * S₁ - S₁ * g4 X.1 Y.1) (g4 X.1 Y.1 * R - R * g6 C.1) (g6 C.1 * S₂ - S₂ * g6 C.1) 0 := by
  have h1 : (g4 X.1 Y.1)ᵀ = -g4 X.1 Y.1 := g4_skew _ _
  have h2 : (g6 C.1)ᵀ = -g6 C.1 := g6_skew _
  unfold psE mk54
  rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_div, zero_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    abel
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_sub, Matrix.transpose_mul, h1, h2, Matrix.mul_neg,
      Matrix.neg_mul]
    abel
  · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, zero_div, zero_smul, sub_zero, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    abel

/-- 定理（中）：`psE` は括弧を保つ -/
theorem psE_lie (X Y X' Y' : su 2) (C C' : su 4) :
    psE X Y C * psE X' Y' C' - psE X' Y' C' * psE X Y C = psE ⁅X, X'⁆ ⁅Y, Y'⁆ ⁅C, C'⁆ := by
  unfold psE
  rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.zero_mul, add_zero, ← sub_eq_add_neg]
    exact g4_lie X.2 Y.2 X'.2 Y'.2
  · simp
  · simp
  · simp only [Matrix.zero_mul, zero_add, ← sub_eq_add_neg]
    exact g6_lie C.2 C'.2

theorem g6_add {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ su 4) (hB : B ∈ su 4) : g6 (A + B) = g6 A + g6 B :=
  congrArg Subtype.val (so6EquivSu4.symm.map_add ⟨A, hA⟩ ⟨B, hB⟩)

theorem g6_smul (r : ℝ) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ su 4) : g6 (r • A) = r • g6 A :=
  congrArg Subtype.val (so6EquivSu4.symm.map_smul r ⟨A, hA⟩)

/-- 定理（中）：`psE` は線形 -/
theorem psE_linear (r : ℝ) (X Y X' Y' : su 2) (C C' : su 4) :
    psE (X + X') (Y + Y') (C + C') = psE X Y C + psE X' Y' C' ∧ psE (r • X) (r • Y) (r • C) = r • psE X Y C := by
  constructor
  · show fromBlocks (g4 (X.1 + X'.1) (Y.1 + Y'.1)) 0 0 (g6 (C.1 + C'.1)) = _
    unfold psE
    rw [g4_add, g6_add C.2 C'.2, fromBlocks_add, add_zero, add_zero]
  · show fromBlocks (g4 (r • X.1) (r • Y.1)) 0 0 (g6 (r • C.1)) = _
    unfold psE
    rw [g4_smul, g6_smul r C.2, fromBlocks_smul, smul_zero, smul_zero]

/-- 定理（中）：S⁹ の楕円体の変形（一次では 2 次の球面調和関数 f(ω) = ⟨ω, Sω⟩、X.10-B）は、対称トレースレス行列 S の全体と対応する -/
theorem ellipsoid_harm (f : CFT.SphereVar.V 10 → ℝ) : CFT.SphereVar.Harm 2 f ↔
    ∃ S ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6), f = CFT.SphereVar.quad (S.submatrix (finSumFinEquiv (m := 4) (n := 6)).symm finSumFinEquiv.symm) := by
  have tr : ∀ S : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ,
      (S.submatrix (finSumFinEquiv (m := 4) (n := 6)).symm finSumFinEquiv.symm).trace = S.trace := fun S =>
    Equiv.sum_comp (finSumFinEquiv (m := 4) (n := 6)).symm fun i => S i i
  rw [CFT.SphereVar.harm2_iff (N := 10)]
  constructor
  · rintro ⟨A, h1, h2, rfl⟩
    have e : (A.submatrix (finSumFinEquiv (m := 4) (n := 6)) finSumFinEquiv).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = A := by
      ext i j
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    refine ⟨A.submatrix (finSumFinEquiv (m := 4) (n := 6)) finSumFinEquiv, ⟨?_, ?_⟩, by rw [e]⟩
    · rw [Matrix.transpose_submatrix, h1]
    · rw [← tr, e, h2]
  · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [Matrix.transpose_submatrix, h1]
    · rw [tr, h2]

/-- 見出し X.10（組立て定理・重）。
    (0) 54（10×10 の対称トレースレス行列）は so(10) で既約。S⁹ の楕円体の変形（一次では 2 次の
        調和関数）の全体と対応する。`psE` は su(2) ⊕ su(2) ⊕ su(4) からの、線形で括弧を保つ単射（Lie 環の準同型）
    (1) 部分環 so(4) ⊕ so(6) の元は、X, Y ∈ su(2)、C ∈ su(4) の `psE X Y C` の全体と一致する
    (2) 54 の元は四つの成分 (S₁, R, S₂, t) でただ一通りに書け（次元 9、24、20、1）、作用は成分ごと。t は動かない：(1, 1)
    (3) S₁ は su(2)_L ⊕ su(2)_R で既約、S₂ は su(4) で既約（20′）、R は全体で既約（(4, 6)）
    (4) S₁ の空間は su(2)_L ⊗ su(2)_R、つまり (3, 3)
    (5) 対角の su(2)（X = Y）の随伴 3 は、ι によって 54 の中に単射で入り、su(4) では動かない
    (6) 対角の su(2) のもとで (3, 3) = 1 + 3 + 5：S₁ は `comb s Y T` とただ一通りに書け、作用は成分ごと（s は不変、Y は随伴、T は既約な 5） -/
theorem x10_headline :
    ((type_of% ellipsoid_harm) ∧ (type_of% psE_linear)) ∧
    ((∀ W : Submodule ℝ (Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ), W ≤ symmTracelessSubmodule (Fin 4 ⊕ Fin 6) →
        (∀ M, Mᵀ = -M → ∀ S ∈ W, M * S - S * M ∈ W) → W = ⊥ ∨ W = symmTracelessSubmodule (Fin 4 ⊕ Fin 6)) ∧
      (∀ (X Y X' Y' : su 2) (C C' : su 4), psE X Y C * psE X' Y' C' - psE X' Y' C' * psE X Y C = psE ⁅X, X'⁆ ⁅Y, Y'⁆ ⁅C, C'⁆) ∧
      ∀ (X Y X' Y' : su 2) (C C' : su 4), psE X Y C = psE X' Y' C' → X = X' ∧ Y = Y' ∧ C = C') ∧
    ({P | ∃ (X Y : su 2) (C : su 4), P = psE X Y C}
      = {P : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ | ∃ M N, Mᵀ = -M ∧ Nᵀ = -N ∧ P = fromBlocks M 0 0 N}) ∧
    ((∀ S ∈ symmTracelessSubmodule (Fin 4 ⊕ Fin 6), ∃! p : symmTracelessSubmodule (Fin 4) × Matrix (Fin 4) (Fin 6) ℝ ×
        symmTracelessSubmodule (Fin 6) × ℝ, S = mk54 p.1.1 p.2.1 p.2.2.1.1 p.2.2.2) ∧
      (type_of% ellipsoid54_decomposition) ∧
      ∀ (X Y : su 2) (C : su 4) S₁ R S₂ t, psE X Y C * mk54 S₁ R S₂ t - mk54 S₁ R S₂ t * psE X Y C
        = mk54 (g4 X.1 Y.1 * S₁ - S₁ * g4 X.1 Y.1) (g4 X.1 Y.1 * R - R * g6 C.1) (g6 C.1 * S₂ - S₂ * g6 C.1) 0) ∧
    ((∀ W : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ), W ≤ symmTracelessSubmodule (Fin 4) →
        (∀ X Y : su 2, ∀ S ∈ W, g4 X.1 Y.1 * S - S * g4 X.1 Y.1 ∈ W) → W = ⊥ ∨ W = symmTracelessSubmodule (Fin 4)) ∧
      (∀ W : Submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ), W ≤ symmTracelessSubmodule (Fin 6) →
        (∀ C : su 4, ∀ S ∈ W, g6 C.1 * S - S * g6 C.1 ∈ W) → W = ⊥ ∨ W = symmTracelessSubmodule (Fin 6)) ∧
      ∀ W : Submodule ℝ (Matrix (Fin 4) (Fin 6) ℝ),
        (∀ (X Y : su 2) (C : su 4), ∀ R ∈ W, g4 X.1 Y.1 * R - R * g6 C.1 ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (Function.Bijective theta ∧ ∀ X Y A B : su 2,
      g4 X.1 Y.1 * (theta (A ⊗ₜ[ℝ] B)).1 - (theta (A ⊗ₜ[ℝ] B)).1 * g4 X.1 Y.1
        = (theta (⁅X, A⁆ ⊗ₜ[ℝ] B)).1 + (theta (A ⊗ₜ[ℝ] ⁅Y, B⁆)).1) ∧
    (Function.Injective iota ∧ ∀ (X Y : su 2) (C : su 4),
      psE X X C * mk54 (iota Y).1 0 0 0 - mk54 (iota Y).1 0 0 0 * psE X X C = mk54 (iota ⁅X, Y⁆).1 0 0 0) ∧
    ((∀ S ∈ symmTracelessSubmodule (Fin 4), ∃! p : ℝ × su 2 × symmTracelessSubmodule (Fin 3), S = comb p.1 p.2.1.1 p.2.2.1) ∧
      (∀ (X Y : su 2) (s : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ),
        g4 X.1 X.1 * comb s Y.1 T - comb s Y.1 T * g4 X.1 X.1 = comb 0 (⁅X, Y⁆ : su 2).1 (r3 X.1 * T - T * r3 X.1)) ∧
      ∀ W : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ), W ≤ symmTracelessSubmodule (Fin 3) →
        (∀ X : su 2, ∀ T ∈ W, r3 X.1 * T - T * r3 X.1 ∈ W) → W = ⊥ ∨ W = symmTracelessSubmodule (Fin 3)) := by
  refine ⟨⟨ellipsoid_harm, psE_linear⟩, ⟨fun W hW h => symmTraceless_lie_irreducible (by simp) W hW fun a b S hS => h _ (skew_trans a b) S hS, psE_lie,
      fun X Y X' Y' C C' h => ?_⟩, ?_, ⟨fun S hS => ?_, ellipsoid54_decomposition, psE_action⟩, ⟨sym4_irreducible, sym6_irreducible, rect46_irreducible⟩,
    ⟨theta_bijective, theta_equiv⟩, ⟨iota_injective, fun X Y C => ?_⟩,
    fun S hS => comb_unique hS, comb_action, five_irreducible⟩
  · obtain ⟨h1, -, -, h2⟩ := Matrix.fromBlocks_inj.1 h
    obtain ⟨a, b⟩ := g4_inj h1
    exact ⟨a, b, g6_inj h2⟩
  · ext P
    constructor
    · rintro ⟨X, Y, C, rfl⟩
      exact ⟨_, _, g4_skew _ _, g6_skew _, rfl⟩
    · rintro ⟨M, N, hM, hN, rfl⟩
      refine ⟨⟨_, fL_mem M⟩, ⟨_, fR_mem M⟩, ⟨_, f6_mem N⟩, ?_⟩
      show _ = fromBlocks (g4 (fL M) (fR M)) 0 0 (g6 (f6 N))
      rw [g4_fLR hM, g6_f6 hN]
  · let E := blockDecompEquiv 4 6 (by norm_num) (by norm_num)
    have hE : ∀ p, (E.symm p).1 = mk54 p.1.1 p.2.1 p.2.2.1.1 p.2.2.2 := fun p => by
      show fromBlocks (p.1.1 + (p.2.2.2 / ((4 : ℕ) : ℝ)) • 1) p.2.1 p.2.1ᵀ (p.2.2.1.1 - (p.2.2.2 / ((6 : ℕ) : ℝ)) • 1) = _
      norm_num [mk54]
    refine ⟨E ⟨S, hS⟩, ?_, fun p hp => ?_⟩
    · show S = mk54 _ _ _ _
      rw [← hE, E.symm_apply_apply]
    · have : E.symm p = ⟨S, hS⟩ := Subtype.ext (by rw [hE]; exact hp.symm)
      rw [← this, E.apply_symm_apply]
  · rw [psE_action, iota_equiv]
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]

end CFT.OrthLie
