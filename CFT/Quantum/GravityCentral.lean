/-
  XV.13 の部品（B）：重力の組 (X, ρ) と W の、無限個のモードをもつ拘束の中心電荷。

  光錐の組 j, k（[j_m, k_n] = m δ_{m+n,0}、[j,j] = [k,k] = 0）と、独立な振動子 w について
    T_n = Σ:jk: + ½Σ:ww: + n(p j_n + q k_n) + s δ_{n,0}
  は Virasoro 代数をみたし、中心電荷は c = 3 − 24pq である（`gravity_central`）。
  ΛH に αρ″ を足した拘束の係数 p = iπλ/ħ、q = −iπαμ/ħ、λμ = ħ/π を入れると c = 3 − 24πα/ħ（`central_alpha`）。
  仮定をみたす具体的な作用素が、無限変数の多項式の上にある（`model`）。

  範囲と約束：
  - 場からモードへ：P_ρ ∓ X′ = λ Σ j_n e^{∓inx}、P_X ∓ ρ′ = −μ Σ k_n e^{∓inx}（二つめに負号がつく）、円の長さ 2π。
    この約束での p, q, λμ の値は、Fourier 係数の交換関係から `CanonicalModes` で導いた。
    `central_alpha` は λμ = ħ/π を仮定した算術だけである。
  - Lean で扱うのは片方の向き（カイラリティ）だけ。反対の向きと、両者が交換することは示していない。
  - s = −pq は L_0 の定数の選び方で、m に比例する項だけに効き、c には効かない。
  - 「3」は、三つの場すべてに同じ順序（番号の大きいほうを右）を使ったときの値である。
  - 相互作用 U、ゴースト、内積、物理的状態は扱わない。
-/
import CFT.Quantum.Virasoro
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CFT.GravC

open Function CFT.Vir

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 中心項が (c/12)m³ + d m の Virasoro の関係（定義） -/
def IsVir (T : ℤ → Module.End ℂ V) (c d : ℂ) : Prop :=
  ∀ m n, T m * T n = T n * T m + ((m : ℂ) - n) • T (m + n)
    + (if m + n = 0 then c / 12 * (m : ℂ) ^ 3 + d * m else 0) • (1 : Module.End ℂ V)

theorem isVir_L {a : ℤ → Module.End ℂ V} (h : Osc a) : IsVir (L h) 1 (-1 / 12) := by
  intro m n
  rw [virasoro h m n]
  congr 2
  split_ifs <;> ring

/-- 一次の項 q n a_n を足すと、c は 12q² だけ減る -/
theorem isVir_improve {a : ℤ → Module.End ℂ V} (h : Osc a) (q : ℂ) :
    IsVir (fun n => L h n + (q * n) • a n) (1 - 12 * q ^ 2) (-1 / 12) := by
  intro m n
  have e1 := virasoro h m n
  have e2 := L_a h m n
  have e3 := L_a h n m
  have e4 := h.comm m n
  rw [add_comm n m] at e3
  have e3' : a m * L h n = L h n * a m + (m : ℂ) • a (m + n) := by rw [e3]; abel
  have hd : (q * m) * (q * n) * (if m + n = 0 then (m : ℂ) else 0) + (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0)
      = if m + n = 0 then (1 - 12 * q ^ 2) / 12 * (m : ℂ) ^ 3 + -1 / 12 * m else 0 := by
    by_cases h0 : m + n = 0
    · rw [if_pos h0, if_pos h0, if_pos h0]
      have : (n : ℂ) = -m := by
        have : n = -m := by omega
        rw [this]; push_cast; rfl
      rw [this]; ring
    · rw [if_neg h0, if_neg h0, if_neg h0]; ring
  show (L h m + (q * m) • a m) * (L h n + (q * n) • a n) = (L h n + (q * n) • a n) * (L h m + (q * m) • a m)
    + ((m : ℂ) - n) • (L h (m + n) + (q * ((m + n : ℤ) : ℂ)) • a (m + n)) + _
  rw [← hd]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [e1, e2, e3', e4]
  push_cast
  module

theorem isVir_add {T S : ℤ → Module.End ℂ V} {c d c' d' : ℂ} (hT : IsVir T c d) (hS : IsVir S c' d')
    (hc : ∀ m n, T m * S n = S n * T m) : IsVir (fun n => T n + S n) (c + c') (d + d') := by
  intro m n
  have hd : (if m + n = 0 then c / 12 * (m : ℂ) ^ 3 + d * m else 0) + (if m + n = 0 then c' / 12 * (m : ℂ) ^ 3 + d' * m else 0)
      = if m + n = 0 then (c + c') / 12 * (m : ℂ) ^ 3 + (d + d') * m else 0 := by
    split_ifs <;> ring
  show (T m + S m) * (T n + S n) = (T n + S n) * (T m + S m) + ((m : ℂ) - n) • (T (m + n) + S (m + n)) + _
  rw [← hd]
  simp only [add_mul, mul_add]
  rw [hT m n, hS m n, hc m n, ← hc n m]
  module

/-- L_0 をずらすと、m に比例する項だけが変わる -/
theorem isVir_shift {T : ℤ → Module.End ℂ V} {c d : ℂ} (hT : IsVir T c d) (s : ℂ) :
    IsVir (fun n => T n + (if n = 0 then s else 0) • (1 : Module.End ℂ V)) c (d - 2 * s) := by
  intro m n
  have hd : (if m + n = 0 then c / 12 * (m : ℂ) ^ 3 + d * m else 0)
      = ((m : ℂ) - n) * (if m + n = 0 then s else 0) + (if m + n = 0 then c / 12 * (m : ℂ) ^ 3 + (d - 2 * s) * m else 0) := by
    by_cases h0 : m + n = 0
    · rw [if_pos h0, if_pos h0, if_pos h0]
      have : (n : ℂ) = -m := by
        have : n = -m := by omega
        rw [this]; push_cast; rfl
      rw [this]; ring
    · rw [if_neg h0, if_neg h0, if_neg h0]; ring
  show (T m + _ • 1) * (T n + _ • 1) = (T n + _ • 1) * (T m + _ • 1) + ((m : ℂ) - n) • (T (m + n) + _ • 1) + _
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hT m n, hd]
  module

/-- すべての a_k と交換する作用素は、L_n とも交換する -/
theorem L_commute {a : ℤ → Module.End ℂ V} (h : Osc a) (B : Module.End ℂ V) (hB : ∀ k, B * a k = a k * B) (n : ℤ) :
    B * L h n = L h n * B := by
  have hN : ∀ i j, B * No a i j = No a i j * B := fun i j => by
    unfold No
    split_ifs
    · rw [← mul_assoc, hB, mul_assoc, hB, mul_assoc]
    · rw [← mul_assoc, hB, mul_assoc, hB, mul_assoc]
  ext v
  rw [LinearMap.mul_apply, LinearMap.mul_apply, L_apply, L_apply, map_smul, lin_finsum B (No_supp h n v)]
  congr 1
  exact finsum_congr fun k => LinearMap.congr_fun (hN (n - k) k) v

theorem improve_commute {a b : ℤ → Module.End ℂ V} (h : Osc a) (h' : Osc b) (hab : ∀ m n, a m * b n = b n * a m)
    (q q' : ℂ) (m n : ℤ) :
    (L h m + (q * m) • a m) * (L h' n + (q' * n) • b n) = (L h' n + (q' * n) • b n) * (L h m + (q * m) • a m) := by
  have e1 : ∀ k, L h m * b k = b k * L h m := fun k => (L_commute h (b k) (fun l => (hab l k).symm) m).symm
  have e2 : a m * L h' n = L h' n * a m := L_commute h' (a m) (fun l => hab m l) n
  have e3 : L h m * L h' n = L h' n * L h m := L_commute h' (L h m) e1 n
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [e1, e2, e3, hab]
  module

/-! ### 光錐の組 -/

/-- 光錐の組 j, k と、独立な w（定義） -/
structure Grav (j k w : ℤ → Module.End ℂ V) : Prop where
  jj : ∀ m n, j m * j n = j n * j m
  kk : ∀ m n, k m * k n = k n * k m
  jk : ∀ m n, j m * k n = k n * j m + (if m + n = 0 then (m : ℂ) else 0) • (1 : Module.End ℂ V)
  jw : ∀ m n, j m * w n = w n * j m
  kw : ∀ m n, k m * w n = w n * k m
  finj : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → j l v = 0
  fink : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → k l v = 0
  ww : Osc w

/-- 1/√2（定義） -/
noncomputable def h2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2

theorem h2_sq : h2 * h2 = 1 / 2 := by
  have : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold h2
  linear_combination (1 / 4 : ℂ) * this

/-- 和と差の振動子（定義） -/
noncomputable def bp (j k : ℤ → Module.End ℂ V) (n : ℤ) : Module.End ℂ V := h2 • (j n + k n)
noncomputable def bm (j k : ℤ → Module.End ℂ V) (n : ℤ) : Module.End ℂ V := (Complex.I * h2) • (j n - k n)

variable {j k w : ℤ → Module.End ℂ V}

theorem Grav.kj (h : Grav j k w) (m n : ℤ) :
    k m * j n = j n * k m + (if m + n = 0 then (m : ℂ) else 0) • (1 : Module.End ℂ V) := by
  rw [h.jk n m]
  have : (if m + n = 0 then (m : ℂ) else 0) = -(if n + m = 0 then (n : ℂ) else 0) := by
    by_cases h0 : m + n = 0
    · rw [if_pos h0, if_pos (by omega)]
      have : m = -n := by omega
      rw [this]; push_cast; rfl
    · rw [if_neg h0, if_neg (by omega), neg_zero]
  rw [this]
  module

theorem Grav.fin2 (h : Grav j k w) (v : V) : ∃ N : ℤ, ∀ l, N ≤ l → j l v = 0 ∧ k l v = 0 := by
  obtain ⟨N, hN⟩ := h.finj v
  obtain ⟨M, hM⟩ := h.fink v
  exact ⟨max N M, fun l hl => ⟨hN l (le_trans (le_max_left _ _) hl), hM l (le_trans (le_max_right _ _) hl)⟩⟩

theorem smul_sq_mul (c : ℂ) (A B : Module.End ℂ V) : (c • A) * (c • B) = (c * c) • (A * B) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem osc_bp (h : Grav j k w) : Osc (bp j k) := by
  constructor
  · intro m n
    unfold bp
    rw [smul_sq_mul, smul_sq_mul, h2_sq]
    simp only [add_mul, mul_add]
    rw [h.jj m n, h.kk m n, h.jk m n, h.kj m n]
    module
  · intro v
    obtain ⟨N, hN⟩ := h.fin2 v
    exact ⟨N, fun l hl => by simp [bp, (hN l hl).1, (hN l hl).2]⟩

theorem ih_sq : Complex.I * h2 * (Complex.I * h2) = -1 / 2 := by
  linear_combination (h2 * h2) * Complex.I_mul_I - h2_sq

theorem osc_bm (h : Grav j k w) : Osc (bm j k) := by
  constructor
  · intro m n
    unfold bm
    rw [smul_sq_mul, smul_sq_mul, ih_sq]
    simp only [sub_mul, mul_sub]
    rw [h.jj m n, h.kk m n, h.jk m n, h.kj m n]
    module
  · intro v
    obtain ⟨N, hN⟩ := h.fin2 v
    exact ⟨N, fun l hl => by simp [bm, (hN l hl).1, (hN l hl).2]⟩

theorem bp_bm (h : Grav j k w) (m n : ℤ) : bp j k m * bm j k n = bm j k n * bp j k m := by
  unfold bp bm
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
  rw [h.jj m n, h.kk m n, h.jk m n, h.kj m n]
  module

theorem bp_w (h : Grav j k w) (m n : ℤ) : bp j k m * w n = w n * bp j k m := by
  unfold bp
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  rw [h.jw, h.kw]

theorem bm_w (h : Grav j k w) (m n : ℤ) : bm j k m * w n = w n * bm j k m := by
  unfold bm
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
  rw [h.jw, h.kw]

/-- 番号の大きいほうを右に置いた ½(j k + k j)（定義） -/
noncomputable def NoJK (j k : ℤ → Module.End ℂ V) (r l : ℤ) : Module.End ℂ V :=
  if r ≤ l then (1 / 2 : ℂ) • (j r * k l + k r * j l) else (1 / 2 : ℂ) • (j l * k r + k l * j r)

/-- 二つの L の和は、もとの Σ:jk: に等しい -/
theorem L_lightcone (h : Grav j k w) (n : ℤ) (v : V) :
    (L (osc_bp h) n + L (osc_bm h) n) v = ∑ᶠ l, NoJK j k (n - l) l v := by
  have key : ∀ r l : ℤ, bp j k r * bp j k l + bm j k r * bm j k l = j r * k l + k r * j l := fun r l => by
    unfold bp bm
    rw [smul_sq_mul, smul_sq_mul, h2_sq, ih_sq]
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    module
  have pt : ∀ l, (1 / 2 : ℂ) • (No (bp j k) (n - l) l v + No (bm j k) (n - l) l v) = NoJK j k (n - l) l v := fun l => by
    unfold No NoJK
    split_ifs
    · rw [← key]; rfl
    · rw [← key]; rfl
  have hs : (support fun l => No (bp j k) (n - l) l v + No (bm j k) (n - l) l v).Finite :=
    ((No_supp (osc_bp h) n v).union (No_supp (osc_bm h) n v)).subset (support_add _ _)
  rw [LinearMap.add_apply, L_apply, L_apply, ← smul_add,
    ← finsum_add_distrib (No_supp (osc_bp h) n v) (No_supp (osc_bm h) n v), smul_finsum' _ hs]
  exact finsum_congr pt

/-- 拘束のモード（定義）：T_n = Σ:jk: + ½Σ:ww: + n(p j_n + q k_n) + s δ_{n,0} -/
noncomputable def T (h : Grav j k w) (p q s : ℂ) (n : ℤ) : Module.End ℂ V :=
  L (osc_bp h) n + L (osc_bm h) n + L h.ww n + (n : ℂ) • (p • j n + q • k n)
    + (if n = 0 then s else 0) • (1 : Module.End ℂ V)

/-- XV.13 の部品：無限個のモードをもつ拘束の中心電荷は c = 3 − 24pq -/
theorem gravity_central (h : Grav j k w) (p q : ℂ) (m n : ℤ) :
    T h p q (-(p * q)) m * T h p q (-(p * q)) n = T h p q (-(p * q)) n * T h p q (-(p * q)) m
      + ((m : ℂ) - n) • T h p q (-(p * q)) (m + n)
      + (if m + n = 0 then (3 - 24 * (p * q)) / 12 * ((m : ℂ) ^ 3 - m) else 0) • (1 : Module.End ℂ V) := by
  have hp := isVir_improve (osc_bp h) (h2 * (p + q))
  have hm := isVir_improve (osc_bm h) (Complex.I * h2 * (q - p))
  have hw := isVir_improve h.ww 0
  have h1 := isVir_add hp hm (improve_commute (osc_bp h) (osc_bm h) (bp_bm h) _ _)
  have h2' := isVir_add h1 hw (fun m n => by
    have c1 := improve_commute (osc_bp h) h.ww (bp_w h) (h2 * (p + q)) 0 m n
    have c2 := improve_commute (osc_bm h) h.ww (bm_w h) (Complex.I * h2 * (q - p)) 0 m n
    exact (Commute.add_left (show Commute _ _ from c1) (show Commute _ _ from c2)).eq)
  have h3 := isVir_shift h2' (-(p * q))
  have eT : (fun n : ℤ => L (osc_bp h) n + (h2 * (p + q) * n) • bp j k n
      + (L (osc_bm h) n + (Complex.I * h2 * (q - p) * n) • bm j k n) + (L h.ww n + ((0 : ℂ) * n) • w n)
      + (if n = 0 then -(p * q) else 0) • (1 : Module.End ℂ V)) = T h p q (-(p * q)) := by
    funext n
    have e1 : (h2 * (p + q) * n) • bp j k n = ((1 / 2 : ℂ) * (p + q) * n) • (j n + k n) := by
      unfold bp
      rw [smul_smul, ← h2_sq]
      congr 1
      ring
    have e2 : (Complex.I * h2 * (q - p) * n) • bm j k n = ((-1 / 2 : ℂ) * (q - p) * n) • (j n - k n) := by
      unfold bm
      rw [smul_smul, ← ih_sq]
      congr 1
      ring
    unfold T
    rw [e1, e2]
    module
  rw [eT] at h3
  rw [h3 m n]
  congr 2
  by_cases h0 : m + n = 0
  · rw [if_pos h0, if_pos h0]
    linear_combination (-(p + q) ^ 2 * (m : ℂ) ^ 3) * h2_sq - (q - p) ^ 2 * (m : ℂ) ^ 3 * ih_sq
  · rw [if_neg h0, if_neg h0]

/-- αρ″ を足した拘束の係数を入れると c = 3 − 24πα/ħ。α = −23ħ/(24π) なら c = 26 -/
theorem central_alpha {hb lam mu al : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) :
    3 - 24 * ((Complex.I * Real.pi * lam / hb) * (-(Complex.I * Real.pi * al * mu / hb))) = 3 - 24 * Real.pi * al / hb
      ∧ (al = -(23 * hb / (24 * Real.pi)) → 3 - 24 * Real.pi * al / hb = 26) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · have e : (Complex.I * Real.pi * lam / hb) * (-(Complex.I * Real.pi * al * mu / hb))
        = -(Complex.I * Complex.I) * Real.pi ^ 2 * al * (lam * mu) / hb ^ 2 := by ring
    rw [e, hl, Complex.I_mul_I]
    field_simp
    ring
  · rintro rfl
    field_simp
    ring

/-! ### 具体的な模型 -/

/-- 多項式の上の作用素（定義）：負の番号は x_A をかけ、正の番号は x_B で微分する -/
noncomputable def op (A B : Fin 3) (m : ℤ) : Module.End ℂ (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  if 0 < m then (m : ℂ) • (MvPolynomial.pderiv (B, m.toNat)).toLinearMap
  else if m < 0 then LinearMap.mulLeft ℂ (MvPolynomial.X (A, (-m).toNat)) else 0

theorem op_comm (A B C D : Fin 3) (m n : ℤ) : op A B m * op C D n = op C D n * op A B m
    + (if m + n = 0 ∧ ((0 < m ∧ B = C) ∨ (m < 0 ∧ A = D)) then (m : ℂ) else 0) • 1 := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply]
  rcases lt_trichotomy m 0 with hm | hm | hm <;> rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [if_neg (by omega), zero_smul, add_zero]
    simp only [op, if_neg (not_lt.mpr hm.le), if_neg (not_lt.mpr hn.le), if_pos hm, if_pos hn, LinearMap.mulLeft_apply]
    ring
  · subst hn; rw [if_neg (by omega)]; simp [op]
  · simp only [op, if_neg (not_lt.mpr hm.le), if_pos hm, if_pos hn, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
    by_cases hc : m + n = 0 ∧ A = D
    · have : (-m).toNat = n.toNat := by omega
      have hmn : (m : ℂ) = -n := by
        have : m = -n := by omega
        rw [this]; push_cast; rfl
      rw [if_pos ⟨hc.1, Or.inr ⟨hm, hc.2⟩⟩, this, hc.2, Pi.single_eq_same, hmn]
      simp only [mul_one, smul_add, mul_smul_comm]
      module
    · have hne : ((A, (-m).toNat) : Fin 3 × ℕ) ≠ (D, n.toNat) := fun e => hc ⟨by
        have := (Prod.ext_iff.mp e).2
        simp only at this
        omega, (Prod.ext_iff.mp e).1⟩
      rw [if_neg (fun h => h.2.elim (fun h' => by omega) (fun h' => hc ⟨h.1, h'.2⟩)), Pi.single_eq_of_ne hne]
      simp only [mul_zero, add_zero, zero_smul, mul_smul_comm]
  · subst hm; rw [if_neg (by omega)]; simp [op]
  · subst hm; rw [if_neg (by omega)]; simp [op]
  · subst hm; rw [if_neg (by omega)]; simp [op]
  · simp only [op, if_neg (not_lt.mpr hn.le), if_pos hm, if_pos hn, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
    by_cases hc : m + n = 0 ∧ B = C
    · have : (-n).toNat = m.toNat := by omega
      rw [if_pos ⟨hc.1, Or.inl ⟨hm, hc.2⟩⟩, this, hc.2, Pi.single_eq_same]
      simp only [mul_one, smul_add, mul_smul_comm]
    · have hne : ((C, (-n).toNat) : Fin 3 × ℕ) ≠ (B, m.toNat) := fun e => hc ⟨by
        have := (Prod.ext_iff.mp e).2
        simp only at this
        omega, (Prod.ext_iff.mp e).1.symm⟩
      rw [if_neg (fun h => h.2.elim (fun h' => hc ⟨h.1, h'.2⟩) (fun h' => by omega)), Pi.single_eq_of_ne hne]
      simp only [mul_zero, add_zero, zero_smul, mul_smul_comm]
  · subst hn; rw [if_neg (by omega)]; simp [op]
  · rw [if_neg (by omega), zero_smul, add_zero]
    simp only [op, if_pos hm, if_pos hn, LinearMap.smul_apply, Derivation.coeFn_coe,
      Derivation.map_smul]
    rw [smul_comm]
    congr 2
    have : ⁅MvPolynomial.pderiv (R := ℂ) (B, m.toNat), MvPolynomial.pderiv (R := ℂ) (D, n.toNat)⁆ = 0 := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    have := congrArg (fun d => d f) this
    simp only [Derivation.commutator_apply, Derivation.coe_zero, Pi.zero_apply] at this
    exact sub_eq_zero.mp this

theorem op_fin (A B : Fin 3) (f : MvPolynomial (Fin 3 × ℕ) ℂ) : ∃ N : ℤ, ∀ l, N ≤ l → op A B l f = 0 := by
  refine ⟨(f.vars.sup fun i => i.2) + 1, fun l hl => ?_⟩
  have hl0 : 0 < l := by omega
  have : (B, l.toNat) ∉ f.vars := fun hm => by
    have : l.toNat ≤ f.vars.sup fun i => i.2 := Finset.le_sup (f := fun i : Fin 3 × ℕ => i.2) hm
    omega
  simp only [op, if_pos hl0, LinearMap.smul_apply, Derivation.coeFn_coe]
  rw [MvPolynomial.pderiv_eq_zero_of_not_mem_vars this, smul_zero]

/-- 仮定 `Grav` をみたす具体的な作用素（空でないこと）。番号 0 の作用素はすべて 0 にとってある -/
theorem model : Grav (op 0 1) (op 1 0) (op 2 2) := by
  have z : ∀ m n : ℤ, (if m + n = 0 ∧ ((0 < m ∧ True) ∨ (m < 0 ∧ True)) then (m : ℂ) else 0)
      = if m + n = 0 then (m : ℂ) else 0 := fun m n => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact if_congr ⟨fun h => h.1, fun h => ⟨h, (lt_or_gt_of_ne hm).elim (fun h => Or.inr ⟨h, trivial⟩)
        (fun h => Or.inl ⟨h, trivial⟩)⟩⟩ rfl rfl
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, op_fin 0 1, op_fin 1 0,
    ⟨fun m n => ?_, op_fin 2 2⟩⟩
  · rw [op_comm]; simp
  · rw [op_comm]; simp
  · rw [op_comm, ← z]; simp
  · rw [op_comm]; simp
  · rw [op_comm]; simp
  · rw [op_comm, ← z]; simp

end CFT.GravC
