/-
  II.5（10 の二つめ）：C2 枠を仮定しない連鎖律。

  R は可換 ℚ 代数、D は R の任意の導分、λ₀, λ₁, λ₂, α, β, γ, η, f は R の任意の元。λ の差の逆数があることだけを仮定する（B = 0 は仮定しない）。
      D(B) = Σ_v ∂B/∂v·Dv（`chain_B`）、D(∂B/∂v) = `dGB`（`chain_GB`）、D(X_m v) = `DX`（`chain_X`）、
      D(e_m B の式) = Σ_v [D(∂B/∂v)·X_m v + ∂B/∂v·D(X_m v)]（`chain_Lw`）
  だから Dv = X_k v（1 段目の解）なら D(B) = `Lw` k、D(`Lw` m) = `Rw` k m（`chain_first_stage`）。
  旧い `e_BB_Lw`・`e_Lw` は C2 枠の仮定つきで、両辺とも 0 だった。ここでは B ≠ 0 でもよい（`chain_example` は B ≠ 0、D(B) ≠ 0 の例）。
-/
import CFT.Cartan.SecondStageJet
import CFT.Foundations.HypothesisType
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.Derivation

namespace CFT.Cartan.Jet

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- 点のデータ（定義）：c = (λ₀, λ₁, λ₂, α, β, γ, η)、逆数 i₀₁, i₀₂, i₁₂、f -/
noncomputable def pg (c : Fin 7 → R) (i01 i02 i12 : R) (f : Fin 4 → R) : Pt R :=
  ⟨half, c 0 - c 1, c 0 - c 2, c 1 - c 2, i01, i02, i12, c 2, c 3, c 4, c 5, c 6, f 0, f 1, f 2, f 3⟩

section

variable (D : Derivation ℚ R R)

theorem d_mul (a b : R) : D (a * b) = a * D b + b * D a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem d_ofNat (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : R) = 0 := by
  have h := D.map_natCast n
  exact h

theorem d_half : D (half : R) = 0 := by
  have h := congrArg D (two_mul_half (R := R))
  rw [d_mul, d_ofNat, Derivation.map_one_eq_zero, mul_zero, add_zero] at h
  exact (two_isUnit.mul_right_eq_zero).mp h

theorem d_p2 (a : R) : D (a ^ 2) = 2 * a ^ 1 * D a := by
  rw [pow_two, d_mul]
  ring

theorem d_p3 (a : R) : D (a ^ 3) = 3 * a ^ 2 * D a := by
  rw [pow_succ, d_mul, d_p2]
  ring

theorem d_p4 (a : R) : D (a ^ 4) = 4 * a ^ 3 * D a := by
  rw [pow_succ, d_mul, d_p3]
  ring

theorem d_inv {a b : R} (h : a * b = 1) : D b = -(b ^ 2 * D a) := by
  have e := congrArg D h
  rw [d_mul, Derivation.map_one_eq_zero] at e
  linear_combination b * e - D b * h

variable (c : Fin 7 → R) {i01 i02 i12 : R} (f : Fin 4 → R)

/-- 種類：定理（重）。D(B) = Σ_v ∂B/∂v·Dv -/
theorem chain_B : D (BB (pg c i01 i02 i12 f)) = ∑ v, GB (pg c i01 i02 i12 f) v * D (c v) := by
  simp only [BB, GB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, Fin.sum_univ_seven]
  ring

theorem cGB_0 : D (GB (pg c i01 i02 i12 f) 0) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 0 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

theorem cGB_1 : D (GB (pg c i01 i02 i12 f) 1) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 1 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

theorem cGB_2 : D (GB (pg c i01 i02 i12 f) 2) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 2 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

theorem cGB_3 : D (GB (pg c i01 i02 i12 f) 3) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 3 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

theorem cGB_4 : D (GB (pg c i01 i02 i12 f) 4) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 4 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

theorem cGB_5 : D (GB (pg c i01 i02 i12 f) 5) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 5 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

theorem cGB_6 : D (GB (pg c i01 i02 i12 f) 6) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) 6 := by
  simp only [GB, dGB, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D]
  ring

/-- 種類：定理（重）。D(∂B/∂v) -/
theorem chain_GB (v : Fin 7) : D (GB (pg c i01 i02 i12 f) v) = dGB (pg c i01 i02 i12 f) (fun v => D (c v)) v := by
  fin_cases v
  · exact cGB_0 D c f
  · exact cGB_1 D c f
  · exact cGB_2 D c f
  · exact cGB_3 D c f
  · exact cGB_4 D c f
  · exact cGB_5 D c f
  · exact cGB_6 D c f

variable (h01 : (c 0 - c 1) * i01 = 1) (h02 : (c 0 - c 2) * i02 = 1) (h12 : (c 1 - c 2) * i12 = 1)
include h01 h02 h12

theorem cX_00 : D (X (pg c i01 i02 i12 f) 0 0) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 0 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_01 : D (X (pg c i01 i02 i12 f) 0 1) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 1 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_02 : D (X (pg c i01 i02 i12 f) 0 2) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 2 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_03 : D (X (pg c i01 i02 i12 f) 0 3) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 3 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_04 : D (X (pg c i01 i02 i12 f) 0 4) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 4 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_05 : D (X (pg c i01 i02 i12 f) 0 5) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 5 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_06 : D (X (pg c i01 i02 i12 f) 0 6) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 0 6 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_10 : D (X (pg c i01 i02 i12 f) 1 0) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 0 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_11 : D (X (pg c i01 i02 i12 f) 1 1) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 1 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_12 : D (X (pg c i01 i02 i12 f) 1 2) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 2 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_13 : D (X (pg c i01 i02 i12 f) 1 3) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 3 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_14 : D (X (pg c i01 i02 i12 f) 1 4) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 4 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_15 : D (X (pg c i01 i02 i12 f) 1 5) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 5 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_16 : D (X (pg c i01 i02 i12 f) 1 6) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 1 6 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_20 : D (X (pg c i01 i02 i12 f) 2 0) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 0 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_21 : D (X (pg c i01 i02 i12 f) 2 1) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 1 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_22 : D (X (pg c i01 i02 i12 f) 2 2) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 2 := by
  have a := d_inv D h01
  have b := d_inv D h02
  have e := d_inv D h12
  rw [map_sub] at a b e
  simp only [X, DX, pg, map_add D, map_sub D, map_neg D, d_mul D, d_p2 D, d_p3 D, d_p4 D, d_ofNat D, d_half D, a, b, e]
  ring

theorem cX_23 : D (X (pg c i01 i02 i12 f) 2 3) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 3 := by
  rfl

theorem cX_24 : D (X (pg c i01 i02 i12 f) 2 4) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 4 := by
  rfl

theorem cX_25 : D (X (pg c i01 i02 i12 f) 2 5) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 5 := by
  rfl

theorem cX_26 : D (X (pg c i01 i02 i12 f) 2 6) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) 2 6 := by
  rfl

/-- 種類：定理（重）。D(X_m v) -/
theorem chain_X (m : Fin 3) (v : Fin 7) :
    D (X (pg c i01 i02 i12 f) m v) = DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) m v := by
  fin_cases m <;> fin_cases v
  · exact cX_00 D c f h01 h02 h12
  · exact cX_01 D c f h01 h02 h12
  · exact cX_02 D c f h01 h02 h12
  · exact cX_03 D c f h01 h02 h12
  · exact cX_04 D c f h01 h02 h12
  · exact cX_05 D c f h01 h02 h12
  · exact cX_06 D c f h01 h02 h12
  · exact cX_10 D c f h01 h02 h12
  · exact cX_11 D c f h01 h02 h12
  · exact cX_12 D c f h01 h02 h12
  · exact cX_13 D c f h01 h02 h12
  · exact cX_14 D c f h01 h02 h12
  · exact cX_15 D c f h01 h02 h12
  · exact cX_16 D c f h01 h02 h12
  · exact cX_20 D c f h01 h02 h12
  · exact cX_21 D c f h01 h02 h12
  · exact cX_22 D c f h01 h02 h12
  · exact cX_23 D c f h01 h02 h12
  · exact cX_24 D c f h01 h02 h12
  · exact cX_25 D c f h01 h02 h12
  · exact cX_26 D c f h01 h02 h12

/-- 種類：定理（重）。D(e_m B の式) = Σ_v [D(∂B/∂v)·X_m v + ∂B/∂v·D(X_m v)] -/
theorem chain_Lw (m : Fin 3) : D (Lw (pg c i01 i02 i12 f) m)
    = ∑ v, (dGB (pg c i01 i02 i12 f) (fun v => D (c v)) v * X (pg c i01 i02 i12 f) m v
        + GB (pg c i01 i02 i12 f) v * DX (pg c i01 i02 i12 f) (fun v => D (c v)) (fun j => D (f j)) m v) := by
  unfold Lw
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d_mul, chain_X D c f h01 h02 h12, chain_GB]
  ring

/-- 種類：定理（重・主、II.5）。C2 枠も B = 0 も仮定しない連鎖律。D が 1 段目の解の向き k（Dv = X_k v）なら、D(B) = `Lw` k、D(`Lw` m) = `Rw` k m（E k j = D f_j） -/
theorem chain_first_stage {k : Fin 3} (hk : ∀ v, D (c v) = X (pg c i01 i02 i12 f) k v) (E : Fin 3 → Fin 4 → R) (hE : ∀ j, D (f j) = E k j) :
    D (BB (pg c i01 i02 i12 f)) = Lw (pg c i01 i02 i12 f) k ∧ ∀ m, D (Lw (pg c i01 i02 i12 f) m) = Rw (pg c i01 i02 i12 f) E k m := by
  have hk' : (fun v => D (c v)) = X (pg c i01 i02 i12 f) k := funext hk
  have hE' : (fun j => D (f j)) = E k := funext hE
  refine ⟨?_, fun m => ?_⟩
  · rw [chain_B]
    unfold Lw
    exact Finset.sum_congr rfl fun v _ => by rw [hk]
  · rw [chain_Lw D c f h01 h02 h12, hk', hE']
    rfl

end

/-! ### 例：R = ℚ[t]、D = d/dt、λ = (2, 1, 0)、α = t、β = γ = η = 0（B ≠ 0、D(B) ≠ 0） -/

open Polynomial in
/-- 例の点（定義） -/
noncomputable def cE : Fin 7 → ℚ[X] := ![2, 1, 0, Polynomial.X, 0, 0, 0]

theorem cE_B : BB (pg cE 1 half 1 0) = 64 * Polynomial.X ^ 2 + 3 := by
  show 2*(2-1)^2*(2-0)^2*(2*(2-1)^2-(2-1)*(2-0)+2*(2-0)^2)*Polynomial.X^2 + 2*(2-1)^2*(1-0)^2*(2*(2-1)^2+(2-1)*(1-0)+2*(1-0)^2)*0^2
    + 2*(2-0)^2*(1-0)^2*(2*(2-0)^2-(2-0)*(1-0)+2*(1-0)^2)*0^2 + 6*(2-1)^2*(2-0)^2*(1-0)^2*0^2
    + (0*((2-0)^2-(2-0)*(1-0)+(1-0)^2) + ((2-0)+(1-0))*((2-0)-(1-0))^2) = (64 * Polynomial.X ^ 2 + 3 : Polynomial ℚ)
  ring

/-- 種類：定理（例）。連鎖律の両辺が 0 でない例 -/
theorem chain_example : BB (pg cE 1 half 1 0) ≠ 0 ∧ (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) (BB (pg cE 1 half 1 0)) ≠ 0 := by
  rw [cE_B]
  constructor
  · intro h
    have k := congrArg (Polynomial.eval 0) h
    simp at k
  · intro h
    have h' : Polynomial.derivative (64 * Polynomial.X ^ 2 + 3 : Polynomial ℚ) = 0 := h
    have k := congrArg (Polynomial.eval 1) h'
    norm_num [Polynomial.derivative_mul, Polynomial.derivative_ofNat] at k

theorem chain_X_nonempty : hyp% chain_X :=
  ⟨Polynomial ℚ, inferInstance, inferInstance, Polynomial.derivative', cE, 1, half, 1, 0, by show ((2 : Polynomial ℚ) - 1) * 1 = 1; ring,
    by show ((2 : Polynomial ℚ) - 0) * half = 1; rw [sub_zero]; exact two_mul_half, by show ((1 : Polynomial ℚ) - 0) * 1 = 1; ring, 0, 0, trivial⟩

/-- 例の D は、f = (1, 0, 0, 0) として、1 段目の解の向き k = 2 -/
theorem cE_hk (v : Fin 7) : (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) (cE v) = X (pg cE 1 half 1 ![1, 0, 0, 0]) 2 v := by
  fin_cases v
  · show Polynomial.derivative (2 : Polynomial ℚ) = 0 * (2 - 0) * (1 - 0) ^ 2
    rw [Polynomial.derivative_ofNat]
    ring
  · show Polynomial.derivative (1 : Polynomial ℚ) = -(0 * (2 - 0) ^ 2 * (1 - 0))
    rw [Polynomial.derivative_one]
    ring
  · show Polynomial.derivative (0 : Polynomial ℚ) = 0 * (2 - 1) * (2 - 0) * (1 - 0)
    rw [Polynomial.derivative_zero]
    ring
  · exact Polynomial.derivative_X
  · exact Polynomial.derivative_zero
  · exact Polynomial.derivative_zero
  · exact Polynomial.derivative_zero

/-- 仮定をみたす例（この B と D(B) が 0 でないことは `chain_example`） -/
theorem chain_first_stage_nonempty : hyp% chain_first_stage := by
  have h1 : (cE 0 - cE 1) * 1 = 1 := by
    show ((2 : Polynomial ℚ) - 1) * 1 = 1
    ring
  have h2 : (cE 0 - cE 2) * half = 1 := by
    show ((2 : Polynomial ℚ) - 0) * half = 1
    rw [sub_zero]
    exact two_mul_half
  have h3 : (cE 1 - cE 2) * 1 = 1 := by
    show ((1 : Polynomial ℚ) - 0) * 1 = 1
    ring
  exact ⟨⟨Polynomial ℚ, inferInstance, inferInstance, Polynomial.derivative', cE, 1, half, 1, ![1, 0, 0, 0], h1, h2, h3, 2, cE_hk,
      fun _ j => Polynomial.derivative' ((![1, 0, 0, 0] : Fin 4 → Polynomial ℚ) j), fun _ => rfl, trivial⟩,
    ⟨Polynomial ℚ, inferInstance, inferInstance, Polynomial.derivative', cE, 1, half, 1, ![1, 0, 0, 0], h1, h2, h3, 2, cE_hk,
      fun _ j => Polynomial.derivative' ((![1, 0, 0, 0] : Fin 4 → Polynomial ℚ) j), fun _ => rfl, 0, trivial⟩⟩

end CFT.Cartan.Jet
