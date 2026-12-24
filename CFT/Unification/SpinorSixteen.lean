/-
  SO(10) のスピノル表現の具体的な構成（32 次元）と、カイラリティ +1 の 16 次元の重み

  R¹⁰ = R⁴ ⊕ R⁶（添字 Fin 4 ⊕ Fin 6）の 10 個の Clifford の生成子を、5 個の Pauli 行列の
  テンソル積（Jordan–Wigner の形）として、関数空間 (Bool⁵ → ℂ) の上に作る。
  状態 s = (a, b, c, d, e) の各ビットは σ₃ の符号（false = +1、true = −1）で、
  a, b, c は R⁶ の三つの平面 (0,1), (2,3), (4,5)、d, e は R⁴ の二つの平面 (0,1), (2,3) に対応する。
    * `isClifford_G`：G_i G_j + G_j G_i = 2δ_ij
    * `chir_apply`：Γ₁₁ = (−i)⁵ G⋯G（10 個の積）は対角で、値は Π sgn
    * `mem_sixteen`：Γ₁₁ = +1 の固有空間は、マイナスが奇数個の状態で 0 になる関数の全体
    * `sixteen_invariant`：so(10) の作用で保たれる
    * `cartan_apply`：H_k = −i σ(J_{2k−1,2k}) は対角で、値は ±½
    * `weight_spaces`：同時固有ベクトルは一つの状態の定数倍で、固有値は (±½)⁵（各重みの重複度は 1）
-/
import CFT.Unification.SpinLieRepresentation
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace CFT.Spinor16 -- VII.8（SO(10) → Pati–Salam、一世代の電荷）

open Matrix Finset CFT.SpinLie

/-- スピノルの状態（5 個の符号） -/
abbrev S : Type := Bool × Bool × Bool × Bool × Bool

/-- R¹⁰ = R⁴ ⊕ R⁶ の添字 -/
abbrev V : Type := Fin 4 ⊕ Fin 6

/-- 位相 i^k -/
noncomputable def ph (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)

theorem ph_add (x y : Fin 4) : ph (x + y) = ph x * ph y := by
  unfold ph
  rw [Fin.val_add, ← pow_eq_pow_mod _ Complex.I_pow_four, pow_add]

theorem ph_0 : ph 0 = 1 := pow_zero _
theorem ph_1 : ph 1 = Complex.I := pow_one _
theorem ph_2 : ph 2 = -1 := Complex.I_sq
theorem ph_3 : ph 3 = -Complex.I := by
  show Complex.I ^ 3 = -Complex.I
  linear_combination Complex.I * Complex.I_sq

/-- 「位相 × 状態の置き換え」の形の作用素 -/
noncomputable def mo (m : (S → Fin 4) × (S → S)) : Module.End ℂ (S → ℂ) where
  toFun ψ := fun s => ph (m.1 s) * ψ (m.2 s)
  map_add' ψ χ := by funext s; simp only [Pi.add_apply, mul_add]
  map_smul' c ψ := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem mo_apply (m : (S → Fin 4) × (S → S)) (ψ : S → ℂ) (s : S) :
    mo m ψ s = ph (m.1 s) * ψ (m.2 s) := rfl

/-- 積の位相と置き換え -/
def cp (m n : (S → Fin 4) × (S → S)) : (S → Fin 4) × (S → S) :=
  (fun s => m.1 s + n.1 (m.2 s), fun s => n.2 (m.2 s))

theorem mo_mul (m n : (S → Fin 4) × (S → S)) : mo m * mo n = mo (cp m n) := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  show ph (m.1 s) * (ph (n.1 (m.2 s)) * ψ (n.2 (m.2 s)))
    = ph (m.1 s + n.1 (m.2 s)) * ψ (n.2 (m.2 s))
  rw [ph_add, mul_assoc]

/-- 符号 sgn の位相 -/
def sb (b : Bool) : Fin 4 := cond b 2 0
/-- σ₂ の位相（−i sgn） -/
def yb (b : Bool) : Fin 4 := cond b 1 3

/-- R⁶ の側の生成子の位相 -/
def gp6 : Fin 6 → S → Fin 4
  | 0, _ => 0
  | 1, (a, _, _, _, _) => yb a
  | 2, (a, _, _, _, _) => sb a
  | 3, (a, b, _, _, _) => sb a + yb b
  | 4, (a, b, _, _, _) => sb a + sb b
  | 5, (a, b, c, _, _) => sb a + sb b + yb c

/-- R⁶ の側の生成子が反転するビット -/
def gf6 : Fin 6 → S → S
  | 0, (a, b, c, d, e) => (!a, b, c, d, e)
  | 1, (a, b, c, d, e) => (!a, b, c, d, e)
  | 2, (a, b, c, d, e) => (a, !b, c, d, e)
  | 3, (a, b, c, d, e) => (a, !b, c, d, e)
  | 4, (a, b, c, d, e) => (a, b, !c, d, e)
  | 5, (a, b, c, d, e) => (a, b, !c, d, e)

/-- R⁴ の側の生成子の位相 -/
def gp4 : Fin 4 → S → Fin 4
  | 0, (a, b, c, _, _) => sb a + sb b + sb c
  | 1, (a, b, c, d, _) => sb a + sb b + sb c + yb d
  | 2, (a, b, c, d, _) => sb a + sb b + sb c + sb d
  | 3, (a, b, c, d, e) => sb a + sb b + sb c + sb d + yb e

/-- R⁴ の側の生成子が反転するビット -/
def gf4 : Fin 4 → S → S
  | 0, (a, b, c, d, e) => (a, b, c, !d, e)
  | 1, (a, b, c, d, e) => (a, b, c, !d, e)
  | 2, (a, b, c, d, e) => (a, b, c, d, !e)
  | 3, (a, b, c, d, e) => (a, b, c, d, !e)

def gd : V → (S → Fin 4) × (S → S)
  | Sum.inl i => (gp4 i, gf4 i)
  | Sum.inr i => (gp6 i, gf6 i)

/-- 10 個の Clifford の生成子（32 次元） -/
noncomputable def G (i : V) : Module.End ℂ (S → ℂ) := mo (gd i)

theorem GG_apply (i j : V) (ψ : S → ℂ) (s : S) :
    (G i * G j) ψ s = ph ((gd i).1 s + (gd j).1 ((gd i).2 s)) * ψ ((gd j).2 ((gd i).2 s)) := by
  rw [G, G, mo_mul]
  rfl

theorem sq_data : ∀ (i : V) (a b c d e : Bool),
    (gd i).2 ((gd i).2 (a, b, c, d, e)) = (a, b, c, d, e) ∧
      (gd i).1 (a, b, c, d, e) + (gd i).1 ((gd i).2 (a, b, c, d, e)) = 0 := by
  decide +kernel

theorem anti_data : ∀ (i j : V) (a b c d e : Bool), i ≠ j →
    (gd j).2 ((gd i).2 (a, b, c, d, e)) = (gd i).2 ((gd j).2 (a, b, c, d, e)) ∧
      (gd i).1 (a, b, c, d, e) + (gd j).1 ((gd i).2 (a, b, c, d, e))
        = (gd j).1 (a, b, c, d, e) + (gd i).1 ((gd j).2 (a, b, c, d, e)) + 2 := by
  decide +kernel

/-- Clifford の関係式 G_i G_j + G_j G_i = 2δ_ij。 -/
theorem isClifford_G : IsClifford G := by
  intro i j
  refine LinearMap.ext fun ψ => funext fun s => ?_
  obtain ⟨a, b, c, d, e⟩ := s
  rw [LinearMap.add_apply, Pi.add_apply, GG_apply, GG_apply]
  by_cases h : i = j
  · subst h
    obtain ⟨h1, h2⟩ := sq_data i a b c d e
    rw [if_pos rfl, h1, h2, ph_0, one_mul, ← one_add_one_eq_two]
    rfl
  · obtain ⟨h1, h2⟩ := anti_data i j a b c d e h
    rw [if_neg h, h1, h2, ph_add, ph_2]
    show _ = (0 : ℂ)
    ring

/-! ### カイラリティ -/

/-- マイナスの個数が奇数か -/
def odd : S → Bool
  | (a, b, c, d, e) => xor a (xor b (xor c (xor d e)))

/-- カイラリティ Γ₁₁ = (−i)⁵ × 10 個の生成子の積 -/
noncomputable def chir : Module.End ℂ (S → ℂ) :=
  (-Complex.I) ^ 5 • (G (Sum.inr 0) * (G (Sum.inr 1) * (G (Sum.inr 2) * (G (Sum.inr 3) *
    (G (Sum.inr 4) * (G (Sum.inr 5) * (G (Sum.inl 0) * (G (Sum.inl 1) *
      (G (Sum.inl 2) * G (Sum.inl 3))))))))))

def chirData : (S → Fin 4) × (S → S) :=
  cp (gd (Sum.inr 0)) (cp (gd (Sum.inr 1)) (cp (gd (Sum.inr 2)) (cp (gd (Sum.inr 3))
    (cp (gd (Sum.inr 4)) (cp (gd (Sum.inr 5)) (cp (gd (Sum.inl 0)) (cp (gd (Sum.inl 1))
      (cp (gd (Sum.inl 2)) (gd (Sum.inl 3))))))))))

theorem chir_data : ∀ a b c d e : Bool,
    chirData.2 (a, b, c, d, e) = (a, b, c, d, e) ∧
      chirData.1 (a, b, c, d, e) = 1 + sb (odd (a, b, c, d, e)) := by
  decide +kernel

theorem chir_apply (ψ : S → ℂ) (s : S) : chir ψ s = (if odd s = true then -1 else 1) * ψ s := by
  obtain ⟨a, b, c, d, e⟩ := s
  have e0 : chir = (-Complex.I) ^ 5 • mo chirData := by
    simp only [chir, G, mo_mul, chirData]
  obtain ⟨h1, h2⟩ := chir_data a b c d e
  rw [e0, LinearMap.smul_apply, Pi.smul_apply, mo_apply, h1, h2, ph_add, ph_1, smul_eq_mul]
  have h5 : (-Complex.I) ^ 5 * Complex.I = 1 := by
    have h4 := Complex.I_pow_four
    linear_combination (-(Complex.I ^ 2)) * h4 - Complex.I_sq
  cases odd (a, b, c, d, e)
  · show (-Complex.I) ^ 5 * (Complex.I * ph 0 * _) = _
    rw [ph_0, if_neg (by decide)]
    linear_combination ψ (a, b, c, d, e) * h5
  · show (-Complex.I) ^ 5 * (Complex.I * ph 2 * _) = _
    rw [ph_2, if_pos rfl]
    linear_combination (-ψ (a, b, c, d, e)) * h5

/-- カイラリティ +1 の部分空間（16 次元のスピノル表現） -/
noncomputable def sixteen : Submodule ℂ (S → ℂ) := Module.End.eigenspace chir 1

theorem mem_sixteen (ψ : S → ℂ) : ψ ∈ sixteen ↔ ∀ s, odd s = true → ψ s = 0 := by
  rw [sixteen, Module.End.mem_eigenspace_iff, one_smul]
  constructor
  · intro h s hs
    have h1 := congrFun h s
    rw [chir_apply, if_pos hs] at h1
    linear_combination (-1 / 2 : ℂ) * h1
  · intro h
    funext s
    rw [chir_apply]
    by_cases hs : odd s = true
    · rw [h s hs, mul_zero]
    · rw [if_neg hs, one_mul]

theorem odd_data : ∀ (i j : V) (a b c d e : Bool),
    odd ((gd j).2 ((gd i).2 (a, b, c, d, e))) = odd (a, b, c, d, e) := by
  decide +kernel

theorem spin_apply (X : Matrix V V ℝ) (ψ : S → ℂ) (s : S) :
    spinLin G X ψ s = (1 / 4 : ℂ) * ∑ i, ∑ j, (X i j : ℂ) * (G i * G j) ψ s := by
  rw [spinLin_apply]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    Complex.real_smul]
  first
    | (push_cast; done)
    | (push_cast; rfl)
    | (push_cast; ring)

/-- 16 は so(10) の作用で保たれる（任意の X で成り立つ）。 -/
theorem sixteen_invariant (X : Matrix V V ℝ) {ψ : S → ℂ} (hψ : ψ ∈ sixteen) :
    spinLin G X ψ ∈ sixteen := by
  rw [mem_sixteen] at hψ ⊢
  intro s hs
  obtain ⟨a, b, c, d, e⟩ := s
  rw [spin_apply]
  have h : ∀ i j, (G i * G j) ψ (a, b, c, d, e) = 0 := fun i j => by
    rw [GG_apply, hψ _ ((odd_data i j a b c d e).trans hs), mul_zero]
  simp only [h, mul_zero, Finset.sum_const_zero]

/-! ### Cartan 部分と重み -/

/-- k 番目のビット（0, 1, 2 が R⁶ の側、3, 4 が R⁴ の側） -/
def bit : Fin 5 → S → Bool
  | 0, (a, _, _, _, _) => a
  | 1, (_, b, _, _, _) => b
  | 2, (_, _, c, _, _) => c
  | 3, (_, _, _, d, _) => d
  | 4, (_, _, _, _, e) => e

/-- 2 倍した重み（±1） -/
def ew (k : Fin 5) (s : S) : ℤ := cond (bit k s) (-1) 1

/-- 五つの平面の一本目の添字 -/
def px : Fin 5 → V
  | 0 => Sum.inr 0
  | 1 => Sum.inr 2
  | 2 => Sum.inr 4
  | 3 => Sum.inl 0
  | 4 => Sum.inl 2

/-- 五つの平面の二本目の添字 -/
def py : Fin 5 → V
  | 0 => Sum.inr 1
  | 1 => Sum.inr 3
  | 2 => Sum.inr 5
  | 3 => Sum.inl 1
  | 4 => Sum.inl 3

/-- so(10) の Cartan 部分の生成元 J_{2k−1,2k} -/
def Jp (k : Fin 5) : Matrix V V ℝ := J (px k) (py k)

/-- so(10) の元 X に対応する作用素 −i σ(X)（X が反対称なら Hermite） -/
noncomputable def op (X : Matrix V V ℝ) : Module.End ℂ (S → ℂ) := (-Complex.I) • spinLin G X

theorem op_add (X Y : Matrix V V ℝ) : op (X + Y) = op X + op Y := by
  rw [op, map_add, smul_add]; rfl

theorem op_sub (X Y : Matrix V V ℝ) : op (X - Y) = op X - op Y := by
  rw [op, map_sub, smul_sub]; rfl

theorem op_smul_apply (c : ℝ) (X : Matrix V V ℝ) (ψ : S → ℂ) (s : S) :
    op (c • X) ψ s = (c : ℂ) * op X ψ s := by
  rw [op, op, _root_.map_smul]
  simp only [LinearMap.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

theorem cartan_data : ∀ (k : Fin 5) (a b c d e : Bool),
    (gd (py k)).2 ((gd (px k)).2 (a, b, c, d, e)) = (a, b, c, d, e) ∧
    (gd (px k)).2 ((gd (py k)).2 (a, b, c, d, e)) = (a, b, c, d, e) ∧
    (gd (px k)).1 (a, b, c, d, e) + (gd (py k)).1 ((gd (px k)).2 (a, b, c, d, e))
      = cond (bit k (a, b, c, d, e)) 3 1 ∧
    (gd (py k)).1 (a, b, c, d, e) + (gd (px k)).1 ((gd (py k)).2 (a, b, c, d, e))
      = cond (bit k (a, b, c, d, e)) 1 3 := by
  decide +kernel

/-- H_k = −i σ(J_{2k−1,2k}) は対角で、固有値は ±½。 -/
theorem cartan_apply (k : Fin 5) (ψ : S → ℂ) (s : S) :
    op (Jp k) ψ s = ((ew k s : ℤ) : ℂ) / 2 * ψ s := by
  obtain ⟨a, b, c, d, e⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := cartan_data k a b c d e
  have e1 : op (Jp k) ψ (a, b, c, d, e) = -Complex.I * ((1 / 4 : ℂ) *
      ((G (px k) * G (py k)) ψ (a, b, c, d, e) - (G (py k) * G (px k)) ψ (a, b, c, d, e))) := by
    rw [op, Jp, spin_J]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply,
      Complex.real_smul, smul_eq_mul]
    first
      | (push_cast; done)
      | (push_cast; rfl)
      | (push_cast; ring)
  rw [e1, GG_apply, GG_apply, h1, h2, h3, h4, ew]
  cases bit k (a, b, c, d, e)
  · show -Complex.I * ((1 / 4 : ℂ) * (ph 1 * _ - ph 3 * _)) = ((1 : ℤ) : ℂ) / 2 * _
    rw [ph_1, ph_3]
    push_cast
    linear_combination (-(1 / 2 : ℂ) * ψ (a, b, c, d, e)) * Complex.I_sq
  · show -Complex.I * ((1 / 4 : ℂ) * (ph 3 * _ - ph 1 * _)) = ((-1 : ℤ) : ℂ) / 2 * _
    rw [ph_1, ph_3]
    push_cast
    linear_combination ((1 / 2 : ℂ) * ψ (a, b, c, d, e)) * Complex.I_sq

theorem bit_ext {s t : S} (h : ∀ k, bit k s = bit k t) : s = t :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (Prod.ext (h 3) (h 4))))

theorem ew_inj {k : Fin 5} {s t : S} (h : ew k s = ew k t) : bit k s = bit k t := by
  unfold ew at h
  revert h
  cases bit k s <;> cases bit k t <;> decide

/-- 同時固有ベクトルの分類：固有値は (±½)⁵、固有ベクトルは一つの状態の定数倍。
16 の中ではマイナスの個数が偶数。 -/
theorem weight_spaces {ψ : S → ℂ} (hψ : ψ ≠ 0) (w : Fin 5 → ℂ)
    (h : ∀ k, op (Jp k) ψ = w k • ψ) :
    ∃ s, (∀ k, w k = ((ew k s : ℤ) : ℂ) / 2) ∧ (∀ t, t ≠ s → ψ t = 0) ∧
      (ψ ∈ sixteen → odd s = false) := by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hψ
  have hs' : ψ s ≠ 0 := hs
  have hw : ∀ k t, ((ew k t : ℤ) : ℂ) / 2 * ψ t = w k * ψ t := fun k t => by
    rw [← cartan_apply, h k]
    rfl
  have hws : ∀ k, w k = ((ew k s : ℤ) : ℂ) / 2 := fun k => (mul_right_cancel₀ hs' (hw k s)).symm
  refine ⟨s, hws, ?_, ?_⟩
  · intro t ht
    by_contra h0
    apply ht
    refine bit_ext fun k => ew_inj ?_
    have h1 := mul_right_cancel₀ h0 (hw k t)
    rw [hws k] at h1
    have h2 : ((ew k t : ℤ) : ℂ) = ((ew k s : ℤ) : ℂ) := by linear_combination 2 * h1
    exact_mod_cast h2
  · intro h16
    by_contra hodd
    exact hs' ((mem_sixteen ψ).1 h16 s (by simpa using hodd))

end CFT.Spinor16
