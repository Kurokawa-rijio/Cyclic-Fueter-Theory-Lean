/-
  重み基底と昇降作用素の型載せ。

  a = 2j（自然数）に対し、重み空間を
      V_a = (Fin (a+1) → ℝ)
  とし、基底 e_k（k = 0, …, a、重み j − k）の上で
      J_z e_k = (j − k) e_k,
      J₊ e_{k+1} = √((k+1)(a−k)) e_k,   J₊ e_0 = 0,
      J₋ e_k = √((k+1)(a−k)) e_{k+1},   J₋ e_a = 0
  と定める。J_z, J₊, J₋ は線形写像として定義し、交換関係
      [J₊, J₋] = 2J_z,  [J_z, J₊] = J₊,  [J_z, J₋] = −J₋
  と Casimir 作用素
      J_z² + (J₊J₋ + J₋J₊)/2 = j(j+1)·1
  を証明する。係数は一般 CG 理論から引用せず、対角成分の計算
  J₊J₋|_k = (k+1)(a−k)、J₋J₊|_k = k(a+1−k) から直接従う。

  さらにテンソル積の型 V_a ⊗ V_b を対の上の関数として実現し、
  全 J₊, 全 J_z を線形写像として定義する。s ≤ a, s ≤ b に対し
  閉形式係数 c_t（GeneralCGClosedForm）で
      v_s(i, j) = c_j  （i + j = s のとき）,  0  （それ以外）
  と置いたベクトルが、重み (a+b)/2 − s の最高重みベクトル
  （全 J₊ で消滅し、ノルム 1、零でない）であることを証明する。
  これにより最高重み係数の係数列レベルの結果が、重み基底と
  昇降作用素の型の上での主張になる。
-/
import Mathlib
import CFT.Foundations.GeneralCGClosedForm

namespace CFT.WeightBasis

open Real Finset

/-- 重み空間 V_a（a = 2j）。基底の添字 k は最高重みからの下げ回数。 -/
abbrev WeightSpace (a : ℕ) := Fin (a + 1) → ℝ

/-- 重み基底ベクトル e_k。 -/
def basisVec (a : ℕ) (k : Fin (a + 1)) : WeightSpace a := Pi.single k 1

/-- e_k の重み j − k（a = 2j）。 -/
noncomputable def weight (a : ℕ) (k : Fin (a + 1)) : ℝ := (a : ℝ) / 2 - k

/-- 上げ係数 √((k+1)(a−k))（e_{k+1} から e_k へ）。 -/
noncomputable def raiseCoeff (a k : ℕ) : ℝ :=
  sqrt (((k : ℝ) + 1) * ((a : ℝ) - k))

/-- 下げ係数 √(k(a+1−k))（e_{k−1} から e_k へ）。 -/
noncomputable def lowerCoeff (a k : ℕ) : ℝ :=
  sqrt ((k : ℝ) * ((a : ℝ) + 1 - k))

theorem lowerCoeff_succ (a k : ℕ) : lowerCoeff a (k + 1) = raiseCoeff a k := by
  unfold lowerCoeff raiseCoeff
  congr 1
  push_cast
  ring

/-- J_z：重みによる対角作用。 -/
noncomputable def Jz (a : ℕ) : WeightSpace a →ₗ[ℝ] WeightSpace a where
  toFun v i := weight a i * v i
  map_add' v w := by funext i; simp [Pi.add_apply]; ring
  map_smul' c v := by funext i; simp [Pi.smul_apply]; ring

/-- J₊：重みを 1 上げる作用素。 -/
noncomputable def Jplus (a : ℕ) : WeightSpace a →ₗ[ℝ] WeightSpace a where
  toFun v i := if h : i.val < a then raiseCoeff a i.val * v ⟨i.val + 1, by omega⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i.val < a <;> simp [h, Pi.add_apply] <;> ring
  map_smul' c v := by
    funext i
    by_cases h : i.val < a <;> simp [h, Pi.smul_apply] <;> ring

/-- J₋：重みを 1 下げる作用素。 -/
noncomputable def Jminus (a : ℕ) : WeightSpace a →ₗ[ℝ] WeightSpace a where
  toFun v i := if h : 0 < i.val then lowerCoeff a i.val * v ⟨i.val - 1, by omega⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : 0 < i.val <;> simp [h, Pi.add_apply] <;> ring
  map_smul' c v := by
    funext i
    by_cases h : 0 < i.val <;> simp [h, Pi.smul_apply] <;> ring

theorem finrank_weightSpace (a : ℕ) :
    Module.finrank ℝ (WeightSpace a) = a + 1 := by
  simp [Module.finrank_fintype_fun_eq_card]

/-- 重み基底は正規直交系である（標準内積の成分表示）。 -/
theorem basisVec_inner (a : ℕ) (k l : Fin (a + 1)) :
    ∑ i, basisVec a k i * basisVec a l i = if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst h
    simp [basisVec, Pi.single_apply]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = k
    · subst hi
      simp [basisVec, Pi.single_apply, h]
    · simp [basisVec, Pi.single_apply, hi]

theorem Jz_basisVec (a : ℕ) (k : Fin (a + 1)) :
    Jz a (basisVec a k) = weight a k • basisVec a k := by
  funext i
  by_cases h : i = k
  · subst h; simp [Jz, basisVec, Pi.smul_apply]
  · simp [Jz, basisVec, Pi.single_apply, Pi.smul_apply, h, Ne.symm h]

theorem Jplus_basisVec_zero (a : ℕ) :
    Jplus a (basisVec a ⟨0, by omega⟩) = 0 := by
  funext i
  by_cases h : i.val < a
  · have hne : (⟨i.val + 1, by omega⟩ : Fin (a + 1)) ≠ 0 := by
      intro hh
      have := congrArg Fin.val hh
      simp at this
    simp [Jplus, h, basisVec, Pi.single_apply, hne]
  · simp [Jplus, h]

theorem Jplus_basisVec_succ {a k : ℕ} (hk : k < a) :
    Jplus a (basisVec a ⟨k + 1, by omega⟩)
      = raiseCoeff a k • basisVec a ⟨k, by omega⟩ := by
  funext i
  by_cases hi : i.val < a
  · by_cases hik : i.val = k
    · have : i = ⟨k, by omega⟩ := Fin.ext hik
      rw [this]
      simp [Jplus, basisVec, Pi.single_apply, Pi.smul_apply, hk]
    · have h1 : i ≠ ⟨k, by omega⟩ := fun hh => hik (by rw [hh])
      have h2 : (⟨i.val + 1, by omega⟩ : Fin (a + 1)) ≠ ⟨k + 1, by omega⟩ := by
        intro hh
        apply hik
        have := congrArg Fin.val hh
        simp at this
        omega
      simp [Jplus, hi, basisVec, Pi.single_apply, Pi.smul_apply, h1, h2]
  · have hik : i.val ≠ k := by omega
    have h1 : i ≠ ⟨k, by omega⟩ := fun hh => hik (by rw [hh])
    simp [Jplus, hi, basisVec, Pi.single_apply, Pi.smul_apply, h1]

theorem Jminus_basisVec {a k : ℕ} (hk : k < a) :
    Jminus a (basisVec a ⟨k, by omega⟩)
      = raiseCoeff a k • basisVec a ⟨k + 1, by omega⟩ := by
  funext i
  by_cases hi : 0 < i.val
  · by_cases hik : i.val = k + 1
    · have : i = ⟨k + 1, by omega⟩ := Fin.ext hik
      rw [this]
      simp [Jminus, basisVec, Pi.single_apply, Pi.smul_apply, lowerCoeff_succ]
    · have h1 : i ≠ ⟨k + 1, by omega⟩ := fun hh => hik (by rw [hh])
      have h2 : (⟨i.val - 1, by omega⟩ : Fin (a + 1)) ≠ ⟨k, by omega⟩ := by
        intro hh
        apply hik
        have := congrArg Fin.val hh
        simp at this
        omega
      simp [Jminus, hi, basisVec, Pi.single_apply, Pi.smul_apply, h1, h2]
  · have hik : i.val ≠ k + 1 := by omega
    have h1 : i ≠ ⟨k + 1, by omega⟩ := fun hh => hik (by rw [hh])
    simp [Jminus, hi, basisVec, Pi.single_apply, Pi.smul_apply, h1]

theorem Jminus_basisVec_top (a : ℕ) :
    Jminus a (basisVec a ⟨a, by omega⟩) = 0 := by
  funext i
  by_cases hi : 0 < i.val
  · have h2 : (⟨i.val - 1, by omega⟩ : Fin (a + 1)) ≠ ⟨a, by omega⟩ := by
      intro hh
      have := congrArg Fin.val hh
      simp at this
      have := i.isLt
      omega
    simp [Jminus, hi, basisVec, Pi.single_apply, h2]
  · simp [Jminus, hi]

/-- J₊J₋ の対角成分：(k+1)(a−k)。 -/
theorem Jplus_Jminus_apply (a : ℕ) (v : WeightSpace a) (i : Fin (a + 1)) :
    Jplus a (Jminus a v) i = ((i.val : ℝ) + 1) * ((a : ℝ) - i.val) * v i := by
  by_cases hi : i.val < a
  · have h1 : (0 : ℕ) < i.val + 1 := by omega
    simp only [Jplus, Jminus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_pos hi, dif_pos h1]
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1)) = i := Fin.ext (by simp)
    rw [hidx, lowerCoeff_succ]
    have hnonneg : (0 : ℝ) ≤ ((i.val : ℝ) + 1) * ((a : ℝ) - i.val) := by
      apply mul_nonneg (by positivity)
      have : (i.val : ℝ) ≤ a := by exact_mod_cast le_of_lt hi
      linarith
    unfold raiseCoeff
    rw [← mul_assoc, ← sq, sq_sqrt hnonneg]
  · have hia : i.val = a := by have := i.isLt; omega
    simp only [Jplus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_neg hi, hia]
    simp

/-- J₋J₊ の対角成分：k(a+1−k)。 -/
theorem Jminus_Jplus_apply (a : ℕ) (v : WeightSpace a) (i : Fin (a + 1)) :
    Jminus a (Jplus a v) i = (i.val : ℝ) * ((a : ℝ) + 1 - i.val) * v i := by
  by_cases hi : 0 < i.val
  · have h1 : i.val - 1 < a := by have := i.isLt; omega
    simp only [Jminus, Jplus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_pos hi, dif_pos h1]
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (a + 1)) = i :=
      Fin.ext (by simp; omega)
    rw [hidx]
    have hcoeff : lowerCoeff a i.val = raiseCoeff a (i.val - 1) := by
      conv_lhs => rw [show i.val = (i.val - 1) + 1 by omega]
      rw [lowerCoeff_succ]
    rw [hcoeff]
    have hnonneg : (0 : ℝ) ≤ (((i.val - 1 : ℕ) : ℝ) + 1) * ((a : ℝ) - ((i.val - 1 : ℕ) : ℝ)) := by
      apply mul_nonneg (by positivity)
      have h2 : ((i.val - 1 : ℕ) : ℝ) ≤ a := by
        exact_mod_cast (by omega : i.val - 1 ≤ a)
      linarith
    unfold raiseCoeff
    rw [← mul_assoc, ← sq, sq_sqrt hnonneg]
    have hcast : (((i.val - 1 : ℕ) : ℝ) + 1) = i.val := by
      rw [Nat.cast_sub hi]; simp
    have hcast2 : ((a : ℝ) - ((i.val - 1 : ℕ) : ℝ)) = (a : ℝ) + 1 - i.val := by
      rw [Nat.cast_sub hi]; simp; ring
    rw [hcast, hcast2]
  · have hi0 : i.val = 0 := by omega
    simp only [Jminus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_neg hi, hi0]
    simp

/-- 交換関係 [J₊, J₋] = 2J_z。 -/
theorem commutator_plus_minus (a : ℕ) :
    Jplus a ∘ₗ Jminus a - Jminus a ∘ₗ Jplus a = (2 : ℝ) • Jz a := by
  ext v i
  simp [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    Jplus_Jminus_apply, Jminus_Jplus_apply, Jz, weight]
  ring

/-- 交換関係 [J_z, J₊] = J₊。 -/
theorem commutator_z_plus (a : ℕ) :
    Jz a ∘ₗ Jplus a - Jplus a ∘ₗ Jz a = Jplus a := by
  ext v i
  by_cases hi : i.val < a
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
    simp [Jz, Jplus, hi, weight]
    ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
    simp [Jz, Jplus, hi]

/-- 交換関係 [J_z, J₋] = −J₋。 -/
theorem commutator_z_minus (a : ℕ) :
    Jz a ∘ₗ Jminus a - Jminus a ∘ₗ Jz a = -Jminus a := by
  ext v i
  by_cases hi : 0 < i.val
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply,
      LinearMap.neg_apply, Pi.neg_apply]
    have hcast : ((⟨i.val - 1, by omega⟩ : Fin (a + 1)).val : ℝ) = (i.val : ℝ) - 1 := by
      simp [Nat.cast_sub hi]
    simp [Jz, Jminus, hi, weight, hcast]
    ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply,
      LinearMap.neg_apply, Pi.neg_apply]
    simp [Jz, Jminus, hi]

/-- Casimir 作用素 J_z² + (J₊J₋ + J₋J₊)/2。 -/
noncomputable def casimir (a : ℕ) : WeightSpace a →ₗ[ℝ] WeightSpace a :=
  Jz a ∘ₗ Jz a + (1 / 2 : ℝ) • (Jplus a ∘ₗ Jminus a + Jminus a ∘ₗ Jplus a)

/-- Casimir 作用素はスカラー j(j+1)（a = 2j）である。 -/
theorem casimir_eq_smul (a : ℕ) (v : WeightSpace a) :
    casimir a v = (((a : ℝ) / 2) * ((a : ℝ) / 2 + 1)) • v := by
  funext i
  simp [casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Pi.add_apply, Pi.smul_apply, Jplus_Jminus_apply, Jminus_Jplus_apply, Jz, weight]
  ring

/-- テンソル積 V_a ⊗ V_b の型（対の上の関数としての実現）。 -/
abbrev TensorSpace (a b : ℕ) := Fin (a + 1) × Fin (b + 1) → ℝ

/-- 全 J_z：二つの因子の重みの和による対角作用。 -/
noncomputable def JzTot (a b : ℕ) : TensorSpace a b →ₗ[ℝ] TensorSpace a b where
  toFun v p := (weight a p.1 + weight b p.2) * v p
  map_add' v w := by funext p; simp [Pi.add_apply]; ring
  map_smul' c v := by funext p; simp [Pi.smul_apply]; ring

/-- 全 J₊：各因子の上げ作用素の和。 -/
noncomputable def JplusTot (a b : ℕ) : TensorSpace a b →ₗ[ℝ] TensorSpace a b where
  toFun v p :=
    (if h : p.1.val < a then raiseCoeff a p.1.val * v (⟨p.1.val + 1, by omega⟩, p.2) else 0)
    + (if h : p.2.val < b then raiseCoeff b p.2.val * v (p.1, ⟨p.2.val + 1, by omega⟩) else 0)
  map_add' v w := by
    funext p
    by_cases h1 : p.1.val < a <;> by_cases h2 : p.2.val < b <;>
      simp [h1, h2, Pi.add_apply] <;> ring
  map_smul' c v := by
    funext p
    by_cases h1 : p.1.val < a <;> by_cases h2 : p.2.val < b <;>
      simp [h1, h2, Pi.smul_apply] <;> ring

/-- 閉形式係数による最高重みベクトル v_s（i + j = s の成分が c_j）。 -/
noncomputable def highestVec (a b s : ℕ) : TensorSpace a b :=
  fun p => if p.1.val + p.2.val = s then CFT.GeneralCGClosed.coeff a b s p.2.val else 0

theorem highestVec_ne_zero {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    highestVec a b s ≠ 0 := by
  intro h
  have h0 := congrFun h (⟨s, by omega⟩, ⟨0, by omega⟩)
  simp [highestVec] at h0
  have hsign := CFT.GeneralCGClosed.coeff_sign ha hb (Nat.zero_le s)
  simp at hsign
  linarith

/-- 最高重みベクトルは重み (a+b)/2 − s の固有ベクトルである。 -/
theorem JzTot_highestVec (a b s : ℕ) :
    JzTot a b (highestVec a b s) = ((a : ℝ) / 2 + (b : ℝ) / 2 - (s : ℝ)) • highestVec a b s := by
  funext p
  by_cases h : p.1.val + p.2.val = s
  · have hsum : (p.1.val : ℝ) + p.2.val = s := by exact_mod_cast h
    simp only [JzTot, LinearMap.coe_mk, AddHom.coe_mk, highestVec, if_pos h,
      Pi.smul_apply, smul_eq_mul, weight]
    congr 1
    linarith [hsum]
  · simp [JzTot, highestVec, h, Pi.smul_apply]

/-- 最高重みベクトルは全 J₊ で消滅する。 -/
theorem JplusTot_highestVec {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    JplusTot a b (highestVec a b s) = 0 := by
  funext p
  obtain ⟨i, j⟩ := p
  by_cases hsum : i.val + j.val + 1 = s
  · have hi : i.val < a := by omega
    have hj : j.val < b := by omega
    have h1 : (i.val + 1) + j.val = s := by omega
    have h2 : i.val + (j.val + 1) = s := by omega
    have hann := CFT.GeneralCGClosed.coeff_annihilated ha hb
      (t := j.val) (by omega : j.val < s)
    have hsqrt1 : raiseCoeff a i.val
        = sqrt (((s : ℝ) - j.val) * ((a : ℝ) - s + j.val + 1)) := by
      unfold raiseCoeff
      congr 1
      have hs : (s : ℝ) = i.val + j.val + 1 := by
        have : s = i.val + j.val + 1 := by omega
        exact_mod_cast this
      rw [hs]
      ring
    have hsqrt2 : raiseCoeff b j.val
        = sqrt (((j.val : ℝ) + 1) * ((b : ℝ) - j.val)) := rfl
    simp only [JplusTot, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [dif_pos hi, dif_pos hj]
    simp [highestVec, h1, h2, hsqrt1, hsqrt2]
    linarith [hann]
  · have h1 : ¬ ((i.val + 1) + j.val = s) := by omega
    have h2 : ¬ (i.val + (j.val + 1) = s) := by omega
    simp only [JplusTot, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hi : i.val < a <;> by_cases hj : j.val < b <;>
      simp [hi, hj, highestVec, h1, h2]

/-- 最高重みベクトルのノルムは 1 である（成分の二乗和）。 -/
theorem highestVec_norm_sq {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    ∑ p, (highestVec a b s p) ^ 2 = 1 := by
  rw [← CFT.GeneralCGClosed.coeff_normalized ha hb]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ)
    (p := fun p : Fin (a + 1) × Fin (b + 1) => p.1.val + p.2.val = s)
    (f := fun p => (highestVec a b s p) ^ 2) (by
      intro p _ hp
      by_contra h
      apply hp
      show (if p.1.val + p.2.val = s then CFT.GeneralCGClosed.coeff a b s p.2.val else 0) ^ 2 = 0
      rw [if_neg h]; simp)]
  apply Finset.sum_bij (fun p _ => p.2.val)
  · intro p hp
    have hp2 : p.1.val + p.2.val = s := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply Prod.ext
    · apply Fin.ext; omega
    · apply Fin.ext; exact h
  · intro t ht
    have hts : t ≤ s := by
      have := Finset.mem_range.mp ht; omega
    refine ⟨(⟨s - t, by omega⟩, ⟨t, by omega⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.sub_add_cancel hts
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [highestVec, hp]

end CFT.WeightBasis
