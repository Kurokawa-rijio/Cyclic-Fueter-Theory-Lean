/-
  X.10：見出しの組立て。S⁹ の楕円体の変形（10×10 の対称トレースレス行列、54 次元）の、Pati–Salam の部分環のもとでの分解と、随伴 Higgs の候補。

  作用はすべて Lie 環の段：P = diag(g4(X, Y), g6(C))（X, Y ∈ su(2)、C ∈ su(4)）が S ↦ [P, S] で働く。
  54 = (1, 1) + (3, 3) + (1, 20′) + (4, 6)。各成分は既約で、(3, 3) は対角の su(2) の随伴 3 を含む。
  「随伴 Higgs の候補」は表現の同定であり、4 次元の場としての運動項やポテンシャルは含まない。
-/
import CFT.Unification.PatiSalamFiftyFour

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

/-- 見出し X.10（組立て定理・重）。
    (1) 部分環 so(4) ⊕ so(6) の元は、X, Y ∈ su(2)、C ∈ su(4) の `psE X Y C` の全体と一致する
    (2) 54 の元は四つの成分 (S₁, R, S₂, t) でただ一通りに書け（次元 9、24、20、1）、作用は成分ごと。t は動かない：(1, 1)
    (3) S₁ は su(2)_L ⊕ su(2)_R で既約、S₂ は su(4) で既約（20′）、R は全体で既約（(4, 6)）
    (4) S₁ の空間は su(2)_L ⊗ su(2)_R、つまり (3, 3)
    (5) 対角の su(2)（X = Y）の随伴 3 は、ι によって 54 の中に単射で入り、su(4) では動かない -/
theorem x10_headline :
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
      psE X X C * mk54 (iota Y).1 0 0 0 - mk54 (iota Y).1 0 0 0 * psE X X C = mk54 (iota ⁅X, Y⁆).1 0 0 0) := by
  refine ⟨?_, ⟨fun S hS => ?_, ellipsoid54_decomposition, psE_action⟩, ⟨sym4_irreducible, sym6_irreducible, rect46_irreducible⟩,
    ⟨theta_bijective, theta_equiv⟩, iota_injective, fun X Y C => ?_⟩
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
