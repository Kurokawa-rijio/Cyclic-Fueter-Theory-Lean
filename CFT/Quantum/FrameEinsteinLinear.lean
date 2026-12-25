/-
  鍵 K3（XV.9 の線形化）：帽子の上のテンソルの摂動についての Einstein テンソルの 1 次の項（代数の部分）。

  枠 E₀ = ∂_η、E_a = X_a（[E_a, E_b] = −2ε_abc E_c、`st`）についての Levi-Civita 接続（Koszul の公式、`low`・`up`）、
  その微分（`dup`、E_n g^{ρλ} = −g^{ρα}(E_n g_{αβ})g^{βλ} を使った形）、Ricci テンソル（`ric`）、Einstein テンソル（`ein`）を、
  可換環 R の上の多項式の式として定義する。e² = 0 をみたす元 e について
      g = U(diag(−1, 1, 1, 1) + e h q)、 U = a²
  を入れ、e の 1 次の項まで計算する（`ein_lin`）。環 R に ε² = 0 の数（双対数）をとると、ε での微分になる（次のモジュール）。
  種類：定理（代数）。
-/
import CFT.Quantum.TTTensorMultiplicity

set_option maxHeartbeats 4000000

namespace CFT.FrameEin

variable {R : Type*} [CommRing R]

theorem fin4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

/-- 枠の構造定数 C^l_ij：[E_i, E_j] = Σ_l C^l_ij E_l（定義）。0 でないのは C^{c+1}_{a+1,b+1} = −2ε_abc だけ -/
def st (l i j : Fin 4) : ℤ :=
  (![0, ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -2], ![0, 0, 2, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 0, 0], ![0, -2, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, -2, 0], ![0, 2, 0, 0], ![0, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) l i j

/-- 一点での計量のデータ（定義）：逆計量、計量、E_k g_ij、E_k E_l g_ij -/
structure Jet (R : Type*) where
  gi : Fin 4 → Fin 4 → R
  g : Fin 4 → Fin 4 → R
  dg : Fin 4 → Fin 4 → Fin 4 → R
  ddg : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R

/-- Koszul の公式：g(∇_{E_i}E_j, E_l)（定義、hf = ½） -/
def low (hf : R) (J : Jet R) (l i j : Fin 4) : R :=
  hf * (J.dg i j l + J.dg j l i - J.dg l i j
    + ∑ k, ((st k i j : R) * J.g k l - (st k j l : R) * J.g k i + (st k l i : R) * J.g k j))

/-- E_n (g(∇_{E_i}E_j, E_l))（定義） -/
def dlow (hf : R) (J : Jet R) (n l i j : Fin 4) : R :=
  hf * (J.ddg n i j l + J.ddg n j l i - J.ddg n l i j
    + ∑ k, ((st k i j : R) * J.dg n k l - (st k j l : R) * J.dg n k i + (st k l i : R) * J.dg n k j))

/-- 接続の係数 Γ^r_ij：∇_{E_i}E_j = Σ_r Γ^r_ij E_r（定義） -/
def up (hf : R) (J : Jet R) (r i j : Fin 4) : R := ∑ l, J.gi r l * low hf J l i j

/-- E_n Γ^r_ij（定義、逆計量の微分 E g⁻¹ = −g⁻¹(E g)g⁻¹ を使った形） -/
def dup (hf : R) (J : Jet R) (n r i j : Fin 4) : R :=
  ∑ l, J.gi r l * (dlow hf J n l i j - ∑ s, J.dg n l s * up hf J s i j)

/-- Ricci テンソル（定義）：R(E_r, E_s)E_v = ∇_r∇_sE_v − ∇_s∇_rE_v − ∇_{[E_r,E_s]}E_v の E_r 成分の和 -/
def ric (hf : R) (J : Jet R) (v s : Fin 4) : R :=
  ∑ r, (dup hf J r r s v - dup hf J s r r v)
    + ∑ r, ∑ l, (up hf J r r l * up hf J l s v - up hf J r s l * up hf J l r v - (st l r s : R) * up hf J r l v)

/-- スカラー曲率（定義） -/
def scal (hf : R) (J : Jet R) : R := ∑ i, ∑ j, J.gi i j * ric hf J i j

/-- Einstein テンソル（定義） -/
def ein (hf : R) (J : Jet R) (i j : Fin 4) : R := ric hf J i j - hf * J.g i j * scal hf J

/-- 接続は計量と両立し、ねじれがない（逆計量が本当の逆のとき）：定義の確認 -/
theorem koszul_ok {hf : R} (hh : 2 * hf = 1) (J : Jet R) (sg : ∀ i j, J.g i j = J.g j i) (sd : ∀ k i j, J.dg k i j = J.dg k j i)
    (hg : ∀ i j, ∑ k, J.g i k * J.gi k j = if i = j then 1 else 0) (i j k : Fin 4) :
    J.dg k i j = ∑ r, up hf J r k i * J.g r j + ∑ r, up hf J r k j * J.g r i ∧
      ∑ r, (up hf J r i j - up hf J r j i) * J.g r k = ∑ r, (st r i j : R) * J.g r k := by
  have lo : ∀ i j l, ∑ r, up hf J r i j * J.g r l = low hf J l i j := by
    intro i j l
    unfold up
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have e1 : ∀ m, ∑ r, J.gi r m * low hf J m i j * J.g r l = (∑ r, J.g l r * J.gi r m) * low hf J m i j := fun m => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sg l r]
      ring
    simp only [e1, hg, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    exact if_pos (Finset.mem_univ l)
  have an : ∀ l i j, (st l i j : R) = -(st l j i : R) := by
    intro l i j
    have : st l i j = -st l j i := by
      revert l i j
      decide
    rw [this, Int.cast_neg]
  constructor
  · rw [lo, lo]
    unfold low
    simp only [Fin.sum_univ_four]
    rw [sd k j i, sd i k j, sd j i k]
    simp only [an _ j k, an _ j i, an _ i k]
    linear_combination (-J.dg k i j) * hh
  · have e : ∀ r, (up hf J r i j - up hf J r j i) * J.g r k = up hf J r i j * J.g r k - up hf J r j i * J.g r k := fun r => by ring
    simp only [e, Finset.sum_sub_distrib]
    rw [lo, lo]
    unfold low
    simp only [Fin.sum_univ_four]
    rw [sd j i k, sd i k j, sd k j i]
    simp only [an _ j i, an _ k i, an _ k j]
    linear_combination (st 0 i j * J.g 0 k + st 1 i j * J.g 1 k + st 2 i j * J.g 2 k + st 3 i j * J.g 3 k) * hh

/-! ### 具体的なデータ -/

/-- diag(−1, 1, 1, 1)（定義） -/
def mm (i j : Fin 4) : ℤ := if i = j then (if i = 0 then -1 else 1) else 0

/-- δ_{k0}（定義） -/
def tz (k : Fin 4) : ℤ := if k = 0 then 1 else 0

/-- g = U(m + e h Q)、E_k の値を X（1 階）、Y（2 階）で書いたデータ（定義）。U1, U2, h1, h2 は η での微分 -/
def pj (U Ui U1 U2 h h1 h2 e : R) (Q : Fin 4 → Fin 4 → R) (X : Fin 4 → Fin 4 → Fin 4 → R)
    (Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R) : Jet R where
  gi i j := Ui * ((mm i j : R) - e * (h * Q i j))
  g i j := U * ((mm i j : R) + e * (h * Q i j))
  dg k i j := (tz k : R) * U1 * (mm i j : R) + e * ((tz k : R) * (U1 * h + U * h1) * Q i j + U * h * X k i j)
  ddg k l i j := (tz k : R) * (tz l : R) * U2 * (mm i j : R)
    + e * ((tz k : R) * (tz l : R) * (U2 * h + 2 * U1 * h1 + U * h2) * Q i j + (tz k : R) * (U1 * h + U * h1) * X l i j
      + (tz l : R) * (U1 * h + U * h1) * X k i j + U * h * Y k l i j)

/-- 摂動の成分の条件（定義）：時間の成分は 0、対称 -/
structure Spatial (Q : Fin 4 → Fin 4 → R) (X : Fin 4 → Fin 4 → Fin 4 → R) (Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R) : Prop where
  q0 : ∀ j, Q 0 j = 0
  x0 : ∀ k j, X k 0 j = 0
  y0 : ∀ k l j, Y k l 0 j = 0
  xt : ∀ i j, X 0 i j = 0
  yt : ∀ l i j, Y 0 l i j = 0
  yt' : ∀ k i j, Y k 0 i j = 0
  qs : ∀ i j, Q i j = Q j i
  xs : ∀ k i j, X k i j = X k j i
  ys : ∀ k l i j, Y k l i j = Y k l j i

/-- 構造定数の表 -/
theorem st_all (R : Type*) [CommRing R] :
    (((st 0 0 0 : ℤ) : R) = 0) ∧ (((st 0 0 1 : ℤ) : R) = 0) ∧ (((st 0 0 2 : ℤ) : R) = 0) ∧ (((st 0 0 3 : ℤ) : R) = 0) ∧ (((st 0 1 0 : ℤ) : R) = 0) ∧ (((st 0 1 1 : ℤ) : R) = 0) ∧ (((st 0 1 2 : ℤ) : R) = 0) ∧ (((st 0 1 3 : ℤ) : R) = 0) ∧ (((st 0 2 0 : ℤ) : R) = 0) ∧ (((st 0 2 1 : ℤ) : R) = 0) ∧ (((st 0 2 2 : ℤ) : R) = 0) ∧ (((st 0 2 3 : ℤ) : R) = 0) ∧ (((st 0 3 0 : ℤ) : R) = 0) ∧ (((st 0 3 1 : ℤ) : R) = 0) ∧ (((st 0 3 2 : ℤ) : R) = 0) ∧ (((st 0 3 3 : ℤ) : R) = 0) ∧ (((st 1 0 0 : ℤ) : R) = 0) ∧ (((st 1 0 1 : ℤ) : R) = 0) ∧ (((st 1 0 2 : ℤ) : R) = 0) ∧ (((st 1 0 3 : ℤ) : R) = 0) ∧ (((st 1 1 0 : ℤ) : R) = 0) ∧ (((st 1 1 1 : ℤ) : R) = 0) ∧ (((st 1 1 2 : ℤ) : R) = 0) ∧ (((st 1 1 3 : ℤ) : R) = 0) ∧ (((st 1 2 0 : ℤ) : R) = 0) ∧ (((st 1 2 1 : ℤ) : R) = 0) ∧ (((st 1 2 2 : ℤ) : R) = 0) ∧ (((st 1 2 3 : ℤ) : R) = -2) ∧ (((st 1 3 0 : ℤ) : R) = 0) ∧ (((st 1 3 1 : ℤ) : R) = 0) ∧ (((st 1 3 2 : ℤ) : R) = 2) ∧ (((st 1 3 3 : ℤ) : R) = 0) ∧ (((st 2 0 0 : ℤ) : R) = 0) ∧ (((st 2 0 1 : ℤ) : R) = 0) ∧ (((st 2 0 2 : ℤ) : R) = 0) ∧ (((st 2 0 3 : ℤ) : R) = 0) ∧ (((st 2 1 0 : ℤ) : R) = 0) ∧ (((st 2 1 1 : ℤ) : R) = 0) ∧ (((st 2 1 2 : ℤ) : R) = 0) ∧ (((st 2 1 3 : ℤ) : R) = 2) ∧ (((st 2 2 0 : ℤ) : R) = 0) ∧ (((st 2 2 1 : ℤ) : R) = 0) ∧ (((st 2 2 2 : ℤ) : R) = 0) ∧ (((st 2 2 3 : ℤ) : R) = 0) ∧ (((st 2 3 0 : ℤ) : R) = 0) ∧ (((st 2 3 1 : ℤ) : R) = -2) ∧ (((st 2 3 2 : ℤ) : R) = 0) ∧ (((st 2 3 3 : ℤ) : R) = 0) ∧ (((st 3 0 0 : ℤ) : R) = 0) ∧ (((st 3 0 1 : ℤ) : R) = 0) ∧ (((st 3 0 2 : ℤ) : R) = 0) ∧ (((st 3 0 3 : ℤ) : R) = 0) ∧ (((st 3 1 0 : ℤ) : R) = 0) ∧ (((st 3 1 1 : ℤ) : R) = 0) ∧ (((st 3 1 2 : ℤ) : R) = -2) ∧ (((st 3 1 3 : ℤ) : R) = 0) ∧ (((st 3 2 0 : ℤ) : R) = 0) ∧ (((st 3 2 1 : ℤ) : R) = 2) ∧ (((st 3 2 2 : ℤ) : R) = 0) ∧ (((st 3 2 3 : ℤ) : R) = 0) ∧ (((st 3 3 0 : ℤ) : R) = 0) ∧ (((st 3 3 1 : ℤ) : R) = 0) ∧ (((st 3 3 2 : ℤ) : R) = 0) ∧ (((st 3 3 3 : ℤ) : R) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact Int.cast_zero
    | exact Int.cast_one
    | (rw [show ((-1 : ℤ) : R) = -1 from by norm_num])
    | norm_num [st, mm, tz]

/-- m の表 -/
theorem mm_all (R : Type*) [CommRing R] :
    (((mm 0 0 : ℤ) : R) = -1) ∧ (((mm 0 1 : ℤ) : R) = 0) ∧ (((mm 0 2 : ℤ) : R) = 0) ∧ (((mm 0 3 : ℤ) : R) = 0) ∧ (((mm 1 0 : ℤ) : R) = 0) ∧ (((mm 1 1 : ℤ) : R) = 1) ∧ (((mm 1 2 : ℤ) : R) = 0) ∧ (((mm 1 3 : ℤ) : R) = 0) ∧ (((mm 2 0 : ℤ) : R) = 0) ∧ (((mm 2 1 : ℤ) : R) = 0) ∧ (((mm 2 2 : ℤ) : R) = 1) ∧ (((mm 2 3 : ℤ) : R) = 0) ∧ (((mm 3 0 : ℤ) : R) = 0) ∧ (((mm 3 1 : ℤ) : R) = 0) ∧ (((mm 3 2 : ℤ) : R) = 0) ∧ (((mm 3 3 : ℤ) : R) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact Int.cast_zero
    | exact Int.cast_one
    | (rw [show ((-1 : ℤ) : R) = -1 from by norm_num])
    | norm_num [st, mm, tz]

/-- δ_{k0} の表 -/
theorem tz_all (R : Type*) [CommRing R] :
    (((tz 0 : ℤ) : R) = 1) ∧ (((tz 1 : ℤ) : R) = 0) ∧ (((tz 2 : ℤ) : R) = 0) ∧ (((tz 3 : ℤ) : R) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact Int.cast_zero
    | exact Int.cast_one
    | (rw [show ((-1 : ℤ) : R) = -1 from by norm_num])
    | norm_num [st, mm, tz]

/-- 摂動の成分の条件の一覧 -/
theorem Spatial.all {Q : Fin 4 → Fin 4 → R} {X : Fin 4 → Fin 4 → Fin 4 → R} {Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R}
    (s : Spatial Q X Y) : (∀ j, Q 0 j = 0) ∧ (∀ j, Q j 0 = 0) ∧ (∀ k j, X k 0 j = 0) ∧ (∀ k j, X k j 0 = 0) ∧
      (∀ k l j, Y k l 0 j = 0) ∧ (∀ k l j, Y k l j 0 = 0) ∧ (∀ i j, X 0 i j = 0) ∧ (∀ l i j, Y 0 l i j = 0) ∧
      (∀ k i j, Y k 0 i j = 0) ∧ (Q 2 1 = Q 1 2 ∧ Q 3 1 = Q 1 3 ∧ Q 3 2 = Q 2 3) ∧
      ((∀ k, X k 2 1 = X k 1 2) ∧ (∀ k, X k 3 1 = X k 1 3) ∧ ∀ k, X k 3 2 = X k 2 3) ∧
      (∀ k l, Y k l 2 1 = Y k l 1 2) ∧ (∀ k l, Y k l 3 1 = Y k l 1 3) ∧ ∀ k l, Y k l 3 2 = Y k l 2 3 :=
  ⟨s.q0, fun j => by rw [s.qs, s.q0], s.x0, fun k j => by rw [s.xs, s.x0], s.y0, fun k l j => by rw [s.ys, s.y0], s.xt, s.yt, s.yt',
    ⟨s.qs 2 1, s.qs 3 1, s.qs 3 2⟩, ⟨fun k => s.xs k 2 1, fun k => s.xs k 3 1, fun k => s.xs k 3 2⟩,
    fun k l => s.ys k l 2 1, fun k l => s.ys k l 3 1, fun k l => s.ys k l 3 2⟩


section calc

variable {U Ui U1 U2 h h1 h2 e hf : R} {Q : Fin 4 → Fin 4 → R} {X : Fin 4 → Fin 4 → Fin 4 → R}
  {Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R}

local notation "PJ" => pj U Ui U1 U2 h h1 h2 e Q X Y

/-! 計算：Koszul の値 -/

/-- 表の値を代入する（計算用） -/
local macro "frame_calc0" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [low, pj, Fin.sum_univ_four, st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, 
    zero_add, sub_zero, zero_sub])

theorem low_v00 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 0 0 0 = -hf * U1 ∧
    low hf PJ 0 0 1 = 0 ∧
    low hf PJ 0 0 2 = 0 ∧
    low hf PJ 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      ring

theorem low_v01 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 0 1 0 = 0 ∧
    low hf PJ 0 1 1 = -hf * e * U * h1 * Q 1 1 - hf * e * U1 * h * Q 1 1 - hf * U1 ∧
    low hf PJ 0 1 2 = -hf * e * U * h1 * Q 1 2 - hf * e * U1 * h * Q 1 2 ∧
    low hf PJ 0 1 3 = -hf * e * U * h1 * Q 1 3 - hf * e * U1 * h * Q 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 1 1 - hf * e * U1 * h * Q 1 1 - hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 1 2 - hf * e * U1 * h * Q 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 1 3 - hf * e * U1 * h * Q 1 3) * hh

theorem low_v02 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 0 2 0 = 0 ∧
    low hf PJ 0 2 1 = -hf * e * U * h1 * Q 1 2 - hf * e * U1 * h * Q 1 2 ∧
    low hf PJ 0 2 2 = -hf * e * U * h1 * Q 2 2 - hf * e * U1 * h * Q 2 2 - hf * U1 ∧
    low hf PJ 0 2 3 = -hf * e * U * h1 * Q 2 3 - hf * e * U1 * h * Q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 1 2 - hf * e * U1 * h * Q 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 2 2 - hf * e * U1 * h * Q 2 2 - hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 2 3 - hf * e * U1 * h * Q 2 3) * hh

theorem low_v03 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 0 3 0 = 0 ∧
    low hf PJ 0 3 1 = -hf * e * U * h1 * Q 1 3 - hf * e * U1 * h * Q 1 3 ∧
    low hf PJ 0 3 2 = -hf * e * U * h1 * Q 2 3 - hf * e * U1 * h * Q 2 3 ∧
    low hf PJ 0 3 3 = -hf * e * U * h1 * Q 3 3 - hf * e * U1 * h * Q 3 3 - hf * U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 1 3 - hf * e * U1 * h * Q 1 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 2 3 - hf * e * U1 * h * Q 2 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * Q 3 3 - hf * e * U1 * h * Q 3 3 - hf * U1) * hh

theorem low_v10 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 1 0 0 = 0 ∧
    low hf PJ 1 0 1 = hf * e * U * h1 * Q 1 1 + hf * e * U1 * h * Q 1 1 + hf * U1 ∧
    low hf PJ 1 0 2 = hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2 ∧
    low hf PJ 1 0 3 = hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 1 + hf * e * U1 * h * Q 1 1 + hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3) * hh

theorem low_v11 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 1 1 0 = hf * e * U * h1 * Q 1 1 + hf * e * U1 * h * Q 1 1 + hf * U1 ∧
    low hf PJ 1 1 1 = hf * e * U * h * X 1 1 1 ∧
    low hf PJ 1 1 2 = -2 * e * U * h * Q 1 3 + hf * e * U * h * X 2 1 1 ∧
    low hf PJ 1 1 3 = 2 * e * U * h * Q 1 2 + hf * e * U * h * X 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 1 + hf * e * U1 * h * Q 1 1 + hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 1 1 1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-2 * e * U * h * Q 1 3 + hf * e * U * h * X 2 1 1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (2 * e * U * h * Q 1 2 + hf * e * U * h * X 3 1 1) * hh

theorem low_v12 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 1 2 0 = hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2 ∧
    low hf PJ 1 2 1 = hf * e * U * h * X 2 1 1 ∧
    low hf PJ 1 2 2 = -2 * e * U * h * Q 2 3 - hf * e * U * h * X 1 2 2 + e * U * h * X 2 1 2 ∧
    low hf PJ 1 2 3 = -e * U * h * Q 1 1 + e * U * h * Q 2 2 - e * U * h * Q 3 3 - hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 - U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 2 1 1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-2 * e * U * h * Q 2 3 - hf * e * U * h * X 1 2 2 + e * U * h * X 2 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-e * U * h * Q 1 1 + e * U * h * Q 2 2 - e * U * h * Q 3 3 - hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 - U) * hh

theorem low_v13 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 1 3 0 = hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3 ∧
    low hf PJ 1 3 1 = hf * e * U * h * X 3 1 1 ∧
    low hf PJ 1 3 2 = e * U * h * Q 1 1 + e * U * h * Q 2 2 - e * U * h * Q 3 3 - hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 + U ∧
    low hf PJ 1 3 3 = 2 * e * U * h * Q 2 3 - hf * e * U * h * X 1 3 3 + e * U * h * X 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 3 1 1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (e * U * h * Q 1 1 + e * U * h * Q 2 2 - e * U * h * Q 3 3 - hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 + U) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (2 * e * U * h * Q 2 3 - hf * e * U * h * X 1 3 3 + e * U * h * X 3 1 3) * hh

theorem low_v20 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 2 0 0 = 0 ∧
    low hf PJ 2 0 1 = hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2 ∧
    low hf PJ 2 0 2 = hf * e * U * h1 * Q 2 2 + hf * e * U1 * h * Q 2 2 + hf * U1 ∧
    low hf PJ 2 0 3 = hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 2 2 + hf * e * U1 * h * Q 2 2 + hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3) * hh

theorem low_v21 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 2 1 0 = hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2 ∧
    low hf PJ 2 1 1 = 2 * e * U * h * Q 1 3 + e * U * h * X 1 1 2 - hf * e * U * h * X 2 1 1 ∧
    low hf PJ 2 1 2 = hf * e * U * h * X 1 2 2 ∧
    low hf PJ 2 1 3 = -e * U * h * Q 1 1 + e * U * h * Q 2 2 + e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 - hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 + U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 2 + hf * e * U1 * h * Q 1 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (2 * e * U * h * Q 1 3 + e * U * h * X 1 1 2 - hf * e * U * h * X 2 1 1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 1 2 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-e * U * h * Q 1 1 + e * U * h * Q 2 2 + e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 - hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 + U) * hh

theorem low_v22 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 2 2 0 = hf * e * U * h1 * Q 2 2 + hf * e * U1 * h * Q 2 2 + hf * U1 ∧
    low hf PJ 2 2 1 = 2 * e * U * h * Q 2 3 + hf * e * U * h * X 1 2 2 ∧
    low hf PJ 2 2 2 = hf * e * U * h * X 2 2 2 ∧
    low hf PJ 2 2 3 = -2 * e * U * h * Q 1 2 + hf * e * U * h * X 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 2 2 + hf * e * U1 * h * Q 2 2 + hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (2 * e * U * h * Q 2 3 + hf * e * U * h * X 1 2 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 2 2 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-2 * e * U * h * Q 1 2 + hf * e * U * h * X 3 2 2) * hh

theorem low_v23 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 2 3 0 = hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3 ∧
    low hf PJ 2 3 1 = -e * U * h * Q 1 1 - e * U * h * Q 2 2 + e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 - hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 - U ∧
    low hf PJ 2 3 2 = hf * e * U * h * X 3 2 2 ∧
    low hf PJ 2 3 3 = -2 * e * U * h * Q 1 3 - hf * e * U * h * X 2 3 3 + e * U * h * X 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-e * U * h * Q 1 1 - e * U * h * Q 2 2 + e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 - hf * e * U * h * X 2 1 3 + hf * e * U * h * X 3 1 2 - U) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 3 2 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-2 * e * U * h * Q 1 3 - hf * e * U * h * X 2 3 3 + e * U * h * X 3 2 3) * hh

theorem low_v30 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 3 0 0 = 0 ∧
    low hf PJ 3 0 1 = hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3 ∧
    low hf PJ 3 0 2 = hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3 ∧
    low hf PJ 3 0 3 = hf * e * U * h1 * Q 3 3 + hf * e * U1 * h * Q 3 3 + hf * U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      ring
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 3 3 + hf * e * U1 * h * Q 3 3 + hf * U1) * hh

theorem low_v31 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 3 1 0 = hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3 ∧
    low hf PJ 3 1 1 = -2 * e * U * h * Q 1 2 + e * U * h * X 1 1 3 - hf * e * U * h * X 3 1 1 ∧
    low hf PJ 3 1 2 = e * U * h * Q 1 1 - e * U * h * Q 2 2 - e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 - hf * e * U * h * X 3 1 2 - U ∧
    low hf PJ 3 1 3 = hf * e * U * h * X 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 1 3 + hf * e * U1 * h * Q 1 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-2 * e * U * h * Q 1 2 + e * U * h * X 1 1 3 - hf * e * U * h * X 3 1 1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (e * U * h * Q 1 1 - e * U * h * Q 2 2 - e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 - hf * e * U * h * X 3 1 2 - U) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 1 3 3) * hh

theorem low_v32 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 3 2 0 = hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3 ∧
    low hf PJ 3 2 1 = e * U * h * Q 1 1 - e * U * h * Q 2 2 + e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 - hf * e * U * h * X 3 1 2 + U ∧
    low hf PJ 3 2 2 = 2 * e * U * h * Q 1 2 + e * U * h * X 2 2 3 - hf * e * U * h * X 3 2 2 ∧
    low hf PJ 3 2 3 = hf * e * U * h * X 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 2 3 + hf * e * U1 * h * Q 2 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (e * U * h * Q 1 1 - e * U * h * Q 2 2 + e * U * h * Q 3 3 + hf * e * U * h * X 1 2 3 + hf * e * U * h * X 2 1 3 - hf * e * U * h * X 3 1 2 + U) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (2 * e * U * h * Q 1 2 + e * U * h * X 2 2 3 - hf * e * U * h * X 3 2 2) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 2 3 3) * hh

theorem low_v33 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    low hf PJ 3 3 0 = hf * e * U * h1 * Q 3 3 + hf * e * U1 * h * Q 3 3 + hf * U1 ∧
    low hf PJ 3 3 1 = -2 * e * U * h * Q 2 3 + hf * e * U * h * X 1 3 3 ∧
    low hf PJ 3 3 2 = 2 * e * U * h * Q 1 3 + hf * e * U * h * X 2 3 3 ∧
    low hf PJ 3 3 3 = hf * e * U * h * X 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h1 * Q 3 3 + hf * e * U1 * h * Q 3 3 + hf * U1) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (-2 * e * U * h * Q 2 3 + hf * e * U * h * X 1 3 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (2 * e * U * h * Q 1 3 + hf * e * U * h * X 2 3 3) * hh
  · frame_calc0 s hU he hh <;>
      linear_combination (hf * e * U * h * X 3 3 3) * hh

/-! 計算：接続の係数の値 -/

/-- 表の値を代入する（計算用） -/
local macro "frame_calc1" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [up, pj, Fin.sum_univ_four, (low_v00 $s $hU $he $hh), (low_v01 $s $hU $he $hh), (low_v02 $s $hU $he $hh), 
    (low_v03 $s $hU $he $hh), (low_v10 $s $hU $he $hh), (low_v11 $s $hU $he $hh), (low_v12 $s $hU $he $hh), 
    (low_v13 $s $hU $he $hh), (low_v20 $s $hU $he $hh), (low_v21 $s $hU $he $hh), (low_v22 $s $hU $he $hh), 
    (low_v23 $s $hU $he $hh), (low_v30 $s $hU $he $hh), (low_v31 $s $hU $he $hh), (low_v32 $s $hU $he $hh), 
    (low_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, 
    zero_add, sub_zero, zero_sub])

theorem up_v00 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 0 0 0 = hf * Ui * U1 ∧
    up hf PJ 0 0 1 = 0 ∧
    up hf PJ 0 0 2 = 0 ∧
    up hf PJ 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      ring

theorem up_v01 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 0 1 0 = 0 ∧
    up hf PJ 0 1 1 = hf * e * Ui * U1 * h * Q 1 1 + hf * e * h1 * Q 1 1 + hf * Ui * U1 ∧
    up hf PJ 0 1 2 = hf * e * Ui * U1 * h * Q 1 2 + hf * e * h1 * Q 1 2 ∧
    up hf PJ 0 1 3 = hf * e * Ui * U1 * h * Q 1 3 + hf * e * h1 * Q 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 1) * hU
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 2) * hU
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 3) * hU

theorem up_v02 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 0 2 0 = 0 ∧
    up hf PJ 0 2 1 = hf * e * Ui * U1 * h * Q 1 2 + hf * e * h1 * Q 1 2 ∧
    up hf PJ 0 2 2 = hf * e * Ui * U1 * h * Q 2 2 + hf * e * h1 * Q 2 2 + hf * Ui * U1 ∧
    up hf PJ 0 2 3 = hf * e * Ui * U1 * h * Q 2 3 + hf * e * h1 * Q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 2) * hU
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 2) * hU
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 3) * hU

theorem up_v03 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 0 3 0 = 0 ∧
    up hf PJ 0 3 1 = hf * e * Ui * U1 * h * Q 1 3 + hf * e * h1 * Q 1 3 ∧
    up hf PJ 0 3 2 = hf * e * Ui * U1 * h * Q 2 3 + hf * e * h1 * Q 2 3 ∧
    up hf PJ 0 3 3 = hf * e * Ui * U1 * h * Q 3 3 + hf * e * h1 * Q 3 3 + hf * Ui * U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 3) * hU
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 3) * hU
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 3 3) * hU

theorem up_v10 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 1 0 0 = 0 ∧
    up hf PJ 1 0 1 = hf * e * h1 * Q 1 1 + hf * Ui * U1 ∧
    up hf PJ 1 0 2 = hf * e * h1 * Q 1 2 ∧
    up hf PJ 1 0 3 = hf * e * h1 * Q 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 1) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 1 - hf * U * Ui * h * h1 * Q 1 2 * Q 1 2 - hf * U * Ui * h * h1 * Q 1 3 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 1 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 2 - hf * Ui * U1 * h * h * Q 1 3 * Q 1 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 2) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 2 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 2 - hf * U * Ui * h * h1 * Q 1 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 2 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 2 - hf * Ui * U1 * h * h * Q 1 3 * Q 2 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 3) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 3 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 1 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 3 * Q 3 3) * he

theorem up_v11 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 1 1 0 = hf * e * h1 * Q 1 1 + hf * Ui * U1 ∧
    up hf PJ 1 1 1 = hf * e * h * X 1 1 1 ∧
    up hf PJ 1 1 2 = -e * h * Q 1 3 + hf * e * h * X 2 1 1 ∧
    up hf PJ 1 1 3 = e * h * Q 1 2 + hf * e * h * X 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 1) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 1 - hf * U * Ui * h * h1 * Q 1 2 * Q 1 2 - hf * U * Ui * h * h1 * Q 1 3 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 1 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 2 - hf * Ui * U1 * h * h * Q 1 3 * Q 1 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h * X 1 1 1) * hU + (-hf * U * Ui * h * h * Q 1 1 * X 1 1 1 - U * Ui * h * h * Q 1 2 * X 1 1 2 + hf * U * Ui * h * h * Q 1 2 * X 2 1 1 - U * Ui * h * h * Q 1 3 * X 1 1 3 + hf * U * Ui * h * h * Q 1 3 * X 3 1 1) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 1 3 + hf * e * h * X 2 1 1) * hU + (U * Ui * h * h * Q 1 1 * Q 1 3 - hf * U * Ui * h * h * Q 1 1 * X 2 1 1 - hf * U * Ui * h * h * Q 1 2 * X 1 2 2 + U * Ui * h * h * Q 1 3 * Q 2 2 + U * Ui * h * h * Q 1 3 * Q 3 3 - hf * U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 1 3 * X 2 1 3 + hf * U * Ui * h * h * Q 1 3 * X 3 1 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 1 2 + hf * e * h * X 3 1 1) * hU + (-U * Ui * h * h * Q 1 1 * Q 1 2 - hf * U * Ui * h * h * Q 1 1 * X 3 1 1 - U * Ui * h * h * Q 1 2 * Q 2 2 - U * Ui * h * h * Q 1 2 * Q 3 3 - hf * U * Ui * h * h * Q 1 2 * X 1 2 3 + hf * U * Ui * h * h * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h * Q 1 2 * X 3 1 2 - hf * U * Ui * h * h * Q 1 3 * X 1 3 3) * he

theorem up_v12 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 1 2 0 = hf * e * h1 * Q 1 2 ∧
    up hf PJ 1 2 1 = -e * h * Q 1 3 + hf * e * h * X 2 1 1 ∧
    up hf PJ 1 2 2 = -2 * e * h * Q 2 3 - hf * e * h * X 1 2 2 + e * h * X 2 1 2 ∧
    up hf PJ 1 2 3 = e * h * Q 2 2 - e * h * Q 3 3 - hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 2) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 2 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 2 - hf * U * Ui * h * h1 * Q 1 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 2 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 2 - hf * Ui * U1 * h * h * Q 1 3 * Q 2 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 1 3 + hf * e * h * X 2 1 1) * hU + (-U * Ui * h * h * Q 1 1 * Q 1 3 - hf * U * Ui * h * h * Q 1 1 * X 2 1 1 - 2 * U * Ui * h * h * Q 1 2 * Q 2 3 - hf * U * Ui * h * h * Q 1 2 * X 1 2 2 + U * Ui * h * h * Q 1 3 * Q 2 2 - U * Ui * h * h * Q 1 3 * Q 3 3 - hf * U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 1 3 * X 2 1 3 + hf * U * Ui * h * h * Q 1 3 * X 3 1 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-2 * e * h * Q 2 3 - hf * e * h * X 1 2 2 + e * h * X 2 1 2) * hU + (2 * U * Ui * h * h * Q 1 1 * Q 2 3 + hf * U * Ui * h * h * Q 1 1 * X 1 2 2 - U * Ui * h * h * Q 1 1 * X 2 1 2 - 2 * U * Ui * h * h * Q 1 2 * Q 1 3 - hf * U * Ui * h * h * Q 1 2 * X 2 2 2 - U * Ui * h * h * Q 1 3 * X 2 2 3 + hf * U * Ui * h * h * Q 1 3 * X 3 2 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 2 2 - e * h * Q 3 3 - hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 - 1) * hU + (U * Ui * h * h * Q 1 1 * Q 1 1 - U * Ui * h * h * Q 1 1 * Q 2 2 + U * Ui * h * h * Q 1 1 * Q 3 3 + hf * U * Ui * h * h * Q 1 1 * X 1 2 3 - hf * U * Ui * h * h * Q 1 1 * X 2 1 3 - hf * U * Ui * h * h * Q 1 1 * X 3 1 2 + 2 * U * Ui * h * h * Q 1 2 * Q 1 2 - hf * U * Ui * h * h * Q 1 2 * X 3 2 2 - hf * U * Ui * h * h * Q 1 3 * X 2 3 3) * he

theorem up_v13 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 1 3 0 = hf * e * h1 * Q 1 3 ∧
    up hf PJ 1 3 1 = e * h * Q 1 2 + hf * e * h * X 3 1 1 ∧
    up hf PJ 1 3 2 = e * h * Q 2 2 - e * h * Q 3 3 - hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 + 1 ∧
    up hf PJ 1 3 3 = 2 * e * h * Q 2 3 - hf * e * h * X 1 3 3 + e * h * X 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 3) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 3 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 1 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 1 2 + hf * e * h * X 3 1 1) * hU + (U * Ui * h * h * Q 1 1 * Q 1 2 - hf * U * Ui * h * h * Q 1 1 * X 3 1 1 + U * Ui * h * h * Q 1 2 * Q 2 2 - U * Ui * h * h * Q 1 2 * Q 3 3 - hf * U * Ui * h * h * Q 1 2 * X 1 2 3 + hf * U * Ui * h * h * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h * Q 1 2 * X 3 1 2 + 2 * U * Ui * h * h * Q 1 3 * Q 2 3 - hf * U * Ui * h * h * Q 1 3 * X 1 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 2 2 - e * h * Q 3 3 - hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 + 1) * hU + (-U * Ui * h * h * Q 1 1 * Q 1 1 - U * Ui * h * h * Q 1 1 * Q 2 2 + U * Ui * h * h * Q 1 1 * Q 3 3 + hf * U * Ui * h * h * Q 1 1 * X 1 2 3 - hf * U * Ui * h * h * Q 1 1 * X 2 1 3 - hf * U * Ui * h * h * Q 1 1 * X 3 1 2 - hf * U * Ui * h * h * Q 1 2 * X 3 2 2 - 2 * U * Ui * h * h * Q 1 3 * Q 1 3 - hf * U * Ui * h * h * Q 1 3 * X 2 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (2 * e * h * Q 2 3 - hf * e * h * X 1 3 3 + e * h * X 3 1 3) * hU + (-2 * U * Ui * h * h * Q 1 1 * Q 2 3 + hf * U * Ui * h * h * Q 1 1 * X 1 3 3 - U * Ui * h * h * Q 1 1 * X 3 1 3 + 2 * U * Ui * h * h * Q 1 2 * Q 1 3 + hf * U * Ui * h * h * Q 1 2 * X 2 3 3 - U * Ui * h * h * Q 1 2 * X 3 2 3 - hf * U * Ui * h * h * Q 1 3 * X 3 3 3) * he

theorem up_v20 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 2 0 0 = 0 ∧
    up hf PJ 2 0 1 = hf * e * h1 * Q 1 2 ∧
    up hf PJ 2 0 2 = hf * e * h1 * Q 2 2 + hf * Ui * U1 ∧
    up hf PJ 2 0 3 = hf * e * h1 * Q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 2) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 2 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 2 - hf * U * Ui * h * h1 * Q 1 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 2 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 2 - hf * Ui * U1 * h * h * Q 1 3 * Q 2 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 2) * hU + (-hf * U * Ui * h * h1 * Q 1 2 * Q 1 2 - hf * U * Ui * h * h1 * Q 2 2 * Q 2 2 - hf * U * Ui * h * h1 * Q 2 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 2 - hf * Ui * U1 * h * h * Q 2 2 * Q 2 2 - hf * Ui * U1 * h * h * Q 2 3 * Q 2 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 3) * hU + (-hf * U * Ui * h * h1 * Q 1 2 * Q 1 3 - hf * U * Ui * h * h1 * Q 2 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 2 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 3 - hf * Ui * U1 * h * h * Q 2 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 2 3 * Q 3 3) * he

theorem up_v21 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 2 1 0 = hf * e * h1 * Q 1 2 ∧
    up hf PJ 2 1 1 = 2 * e * h * Q 1 3 + e * h * X 1 1 2 - hf * e * h * X 2 1 1 ∧
    up hf PJ 2 1 2 = e * h * Q 2 3 + hf * e * h * X 1 2 2 ∧
    up hf PJ 2 1 3 = -e * h * Q 1 1 + e * h * Q 3 3 + hf * e * h * X 1 2 3 - hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 2) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 2 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 2 - hf * U * Ui * h * h1 * Q 1 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 2 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 2 - hf * Ui * U1 * h * h * Q 1 3 * Q 2 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (2 * e * h * Q 1 3 + e * h * X 1 1 2 - hf * e * h * X 2 1 1) * hU + (2 * U * Ui * h * h * Q 1 2 * Q 2 3 - hf * U * Ui * h * h * Q 1 2 * X 1 1 1 - 2 * U * Ui * h * h * Q 1 3 * Q 2 2 - U * Ui * h * h * Q 2 2 * X 1 1 2 + hf * U * Ui * h * h * Q 2 2 * X 2 1 1 - U * Ui * h * h * Q 2 3 * X 1 1 3 + hf * U * Ui * h * h * Q 2 3 * X 3 1 1) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 2 3 + hf * e * h * X 1 2 2) * hU + (-U * Ui * h * h * Q 1 1 * Q 2 3 + 2 * U * Ui * h * h * Q 1 2 * Q 1 3 - hf * U * Ui * h * h * Q 1 2 * X 2 1 1 + U * Ui * h * h * Q 2 2 * Q 2 3 - hf * U * Ui * h * h * Q 2 2 * X 1 2 2 + U * Ui * h * h * Q 2 3 * Q 3 3 - hf * U * Ui * h * h * Q 2 3 * X 1 2 3 - hf * U * Ui * h * h * Q 2 3 * X 2 1 3 + hf * U * Ui * h * h * Q 2 3 * X 3 1 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 1 1 + e * h * Q 3 3 + hf * e * h * X 1 2 3 - hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 + 1) * hU + (U * Ui * h * h * Q 1 1 * Q 2 2 - 2 * U * Ui * h * h * Q 1 2 * Q 1 2 - hf * U * Ui * h * h * Q 1 2 * X 3 1 1 - U * Ui * h * h * Q 2 2 * Q 2 2 - U * Ui * h * h * Q 2 2 * Q 3 3 - hf * U * Ui * h * h * Q 2 2 * X 1 2 3 + hf * U * Ui * h * h * Q 2 2 * X 2 1 3 - hf * U * Ui * h * h * Q 2 2 * X 3 1 2 - hf * U * Ui * h * h * Q 2 3 * X 1 3 3) * he

theorem up_v22 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 2 2 0 = hf * e * h1 * Q 2 2 + hf * Ui * U1 ∧
    up hf PJ 2 2 1 = e * h * Q 2 3 + hf * e * h * X 1 2 2 ∧
    up hf PJ 2 2 2 = hf * e * h * X 2 2 2 ∧
    up hf PJ 2 2 3 = -e * h * Q 1 2 + hf * e * h * X 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 2) * hU + (-hf * U * Ui * h * h1 * Q 1 2 * Q 1 2 - hf * U * Ui * h * h1 * Q 2 2 * Q 2 2 - hf * U * Ui * h * h1 * Q 2 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 2 - hf * Ui * U1 * h * h * Q 2 2 * Q 2 2 - hf * Ui * U1 * h * h * Q 2 3 * Q 2 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 2 3 + hf * e * h * X 1 2 2) * hU + (-U * Ui * h * h * Q 1 1 * Q 2 3 - hf * U * Ui * h * h * Q 1 2 * X 2 1 1 - U * Ui * h * h * Q 2 2 * Q 2 3 - hf * U * Ui * h * h * Q 2 2 * X 1 2 2 - U * Ui * h * h * Q 2 3 * Q 3 3 - hf * U * Ui * h * h * Q 2 3 * X 1 2 3 - hf * U * Ui * h * h * Q 2 3 * X 2 1 3 + hf * U * Ui * h * h * Q 2 3 * X 3 1 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h * X 2 2 2) * hU + (hf * U * Ui * h * h * Q 1 2 * X 1 2 2 - U * Ui * h * h * Q 1 2 * X 2 1 2 - hf * U * Ui * h * h * Q 2 2 * X 2 2 2 - U * Ui * h * h * Q 2 3 * X 2 2 3 + hf * U * Ui * h * h * Q 2 3 * X 3 2 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 1 2 + hf * e * h * X 3 2 2) * hU + (U * Ui * h * h * Q 1 1 * Q 1 2 + U * Ui * h * h * Q 1 2 * Q 2 2 + U * Ui * h * h * Q 1 2 * Q 3 3 + hf * U * Ui * h * h * Q 1 2 * X 1 2 3 - hf * U * Ui * h * h * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h * Q 1 2 * X 3 1 2 - hf * U * Ui * h * h * Q 2 2 * X 3 2 2 - hf * U * Ui * h * h * Q 2 3 * X 2 3 3) * he

theorem up_v23 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 2 3 0 = hf * e * h1 * Q 2 3 ∧
    up hf PJ 2 3 1 = -e * h * Q 1 1 + e * h * Q 3 3 + hf * e * h * X 1 2 3 - hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 - 1 ∧
    up hf PJ 2 3 2 = -e * h * Q 1 2 + hf * e * h * X 3 2 2 ∧
    up hf PJ 2 3 3 = -2 * e * h * Q 1 3 - hf * e * h * X 2 3 3 + e * h * X 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 3) * hU + (-hf * U * Ui * h * h1 * Q 1 2 * Q 1 3 - hf * U * Ui * h * h1 * Q 2 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 2 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 3 - hf * Ui * U1 * h * h * Q 2 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 2 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 1 1 + e * h * Q 3 3 + hf * e * h * X 1 2 3 - hf * e * h * X 2 1 3 + hf * e * h * X 3 1 2 - 1) * hU + (U * Ui * h * h * Q 1 1 * Q 2 2 - hf * U * Ui * h * h * Q 1 2 * X 3 1 1 + U * Ui * h * h * Q 2 2 * Q 2 2 - U * Ui * h * h * Q 2 2 * Q 3 3 - hf * U * Ui * h * h * Q 2 2 * X 1 2 3 + hf * U * Ui * h * h * Q 2 2 * X 2 1 3 - hf * U * Ui * h * h * Q 2 2 * X 3 1 2 + 2 * U * Ui * h * h * Q 2 3 * Q 2 3 - hf * U * Ui * h * h * Q 2 3 * X 1 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 1 2 + hf * e * h * X 3 2 2) * hU + (-U * Ui * h * h * Q 1 1 * Q 1 2 - U * Ui * h * h * Q 1 2 * Q 2 2 + U * Ui * h * h * Q 1 2 * Q 3 3 + hf * U * Ui * h * h * Q 1 2 * X 1 2 3 - hf * U * Ui * h * h * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h * Q 1 2 * X 3 1 2 - 2 * U * Ui * h * h * Q 1 3 * Q 2 3 - hf * U * Ui * h * h * Q 2 2 * X 3 2 2 - hf * U * Ui * h * h * Q 2 3 * X 2 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-2 * e * h * Q 1 3 - hf * e * h * X 2 3 3 + e * h * X 3 2 3) * hU + (-2 * U * Ui * h * h * Q 1 2 * Q 2 3 + hf * U * Ui * h * h * Q 1 2 * X 1 3 3 - U * Ui * h * h * Q 1 2 * X 3 1 3 + 2 * U * Ui * h * h * Q 1 3 * Q 2 2 + hf * U * Ui * h * h * Q 2 2 * X 2 3 3 - U * Ui * h * h * Q 2 2 * X 3 2 3 - hf * U * Ui * h * h * Q 2 3 * X 3 3 3) * he

theorem up_v30 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 3 0 0 = 0 ∧
    up hf PJ 3 0 1 = hf * e * h1 * Q 1 3 ∧
    up hf PJ 3 0 2 = hf * e * h1 * Q 2 3 ∧
    up hf PJ 3 0 3 = hf * e * h1 * Q 3 3 + hf * Ui * U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      ring
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 3) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 3 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 1 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 3) * hU + (-hf * U * Ui * h * h1 * Q 1 2 * Q 1 3 - hf * U * Ui * h * h1 * Q 2 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 2 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 3 - hf * Ui * U1 * h * h * Q 2 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 2 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 3 3) * hU + (-hf * U * Ui * h * h1 * Q 1 3 * Q 1 3 - hf * U * Ui * h * h1 * Q 2 3 * Q 2 3 - hf * U * Ui * h * h1 * Q 3 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 3 * Q 1 3 - hf * Ui * U1 * h * h * Q 2 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 3 3 * Q 3 3) * he

theorem up_v31 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 3 1 0 = hf * e * h1 * Q 1 3 ∧
    up hf PJ 3 1 1 = -2 * e * h * Q 1 2 + e * h * X 1 1 3 - hf * e * h * X 3 1 1 ∧
    up hf PJ 3 1 2 = e * h * Q 1 1 - e * h * Q 2 2 + hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 - hf * e * h * X 3 1 2 - 1 ∧
    up hf PJ 3 1 3 = -e * h * Q 2 3 + hf * e * h * X 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 1 3) * hU + (-hf * U * Ui * h * h1 * Q 1 1 * Q 1 3 - hf * U * Ui * h * h1 * Q 1 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 1 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 1 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-2 * e * h * Q 1 2 + e * h * X 1 1 3 - hf * e * h * X 3 1 1) * hU + (2 * U * Ui * h * h * Q 1 2 * Q 3 3 - 2 * U * Ui * h * h * Q 1 3 * Q 2 3 - hf * U * Ui * h * h * Q 1 3 * X 1 1 1 - U * Ui * h * h * Q 2 3 * X 1 1 2 + hf * U * Ui * h * h * Q 2 3 * X 2 1 1 - U * Ui * h * h * Q 3 3 * X 1 1 3 + hf * U * Ui * h * h * Q 3 3 * X 3 1 1) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 1 1 - e * h * Q 2 2 + hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 - hf * e * h * X 3 1 2 - 1) * hU + (-U * Ui * h * h * Q 1 1 * Q 3 3 + 2 * U * Ui * h * h * Q 1 3 * Q 1 3 - hf * U * Ui * h * h * Q 1 3 * X 2 1 1 + U * Ui * h * h * Q 2 2 * Q 3 3 - hf * U * Ui * h * h * Q 2 3 * X 1 2 2 + U * Ui * h * h * Q 3 3 * Q 3 3 - hf * U * Ui * h * h * Q 3 3 * X 1 2 3 - hf * U * Ui * h * h * Q 3 3 * X 2 1 3 + hf * U * Ui * h * h * Q 3 3 * X 3 1 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 2 3 + hf * e * h * X 1 3 3) * hU + (U * Ui * h * h * Q 1 1 * Q 2 3 - 2 * U * Ui * h * h * Q 1 2 * Q 1 3 - hf * U * Ui * h * h * Q 1 3 * X 3 1 1 - U * Ui * h * h * Q 2 2 * Q 2 3 - U * Ui * h * h * Q 2 3 * Q 3 3 - hf * U * Ui * h * h * Q 2 3 * X 1 2 3 + hf * U * Ui * h * h * Q 2 3 * X 2 1 3 - hf * U * Ui * h * h * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h * Q 3 3 * X 1 3 3) * he

theorem up_v32 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 3 2 0 = hf * e * h1 * Q 2 3 ∧
    up hf PJ 3 2 1 = e * h * Q 1 1 - e * h * Q 2 2 + hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 - hf * e * h * X 3 1 2 + 1 ∧
    up hf PJ 3 2 2 = 2 * e * h * Q 1 2 + e * h * X 2 2 3 - hf * e * h * X 3 2 2 ∧
    up hf PJ 3 2 3 = e * h * Q 1 3 + hf * e * h * X 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 2 3) * hU + (-hf * U * Ui * h * h1 * Q 1 2 * Q 1 3 - hf * U * Ui * h * h1 * Q 2 2 * Q 2 3 - hf * U * Ui * h * h1 * Q 2 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 2 * Q 1 3 - hf * Ui * U1 * h * h * Q 2 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 2 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 1 1 - e * h * Q 2 2 + hf * e * h * X 1 2 3 + hf * e * h * X 2 1 3 - hf * e * h * X 3 1 2 + 1) * hU + (-U * Ui * h * h * Q 1 1 * Q 3 3 - hf * U * Ui * h * h * Q 1 3 * X 2 1 1 + U * Ui * h * h * Q 2 2 * Q 3 3 - 2 * U * Ui * h * h * Q 2 3 * Q 2 3 - hf * U * Ui * h * h * Q 2 3 * X 1 2 2 - U * Ui * h * h * Q 3 3 * Q 3 3 - hf * U * Ui * h * h * Q 3 3 * X 1 2 3 - hf * U * Ui * h * h * Q 3 3 * X 2 1 3 + hf * U * Ui * h * h * Q 3 3 * X 3 1 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (2 * e * h * Q 1 2 + e * h * X 2 2 3 - hf * e * h * X 3 2 2) * hU + (-2 * U * Ui * h * h * Q 1 2 * Q 3 3 + 2 * U * Ui * h * h * Q 1 3 * Q 2 3 + hf * U * Ui * h * h * Q 1 3 * X 1 2 2 - U * Ui * h * h * Q 1 3 * X 2 1 2 - hf * U * Ui * h * h * Q 2 3 * X 2 2 2 - U * Ui * h * h * Q 3 3 * X 2 2 3 + hf * U * Ui * h * h * Q 3 3 * X 3 2 2) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 1 3 + hf * e * h * X 2 3 3) * hU + (U * Ui * h * h * Q 1 1 * Q 1 3 + 2 * U * Ui * h * h * Q 1 2 * Q 2 3 - U * Ui * h * h * Q 1 3 * Q 2 2 + U * Ui * h * h * Q 1 3 * Q 3 3 + hf * U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 1 3 * X 2 1 3 - hf * U * Ui * h * h * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h * Q 2 3 * X 3 2 2 - hf * U * Ui * h * h * Q 3 3 * X 2 3 3) * he

theorem up_v33 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    up hf PJ 3 3 0 = hf * e * h1 * Q 3 3 + hf * Ui * U1 ∧
    up hf PJ 3 3 1 = -e * h * Q 2 3 + hf * e * h * X 1 3 3 ∧
    up hf PJ 3 3 2 = e * h * Q 1 3 + hf * e * h * X 2 3 3 ∧
    up hf PJ 3 3 3 = hf * e * h * X 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h1 * Q 3 3) * hU + (-hf * U * Ui * h * h1 * Q 1 3 * Q 1 3 - hf * U * Ui * h * h1 * Q 2 3 * Q 2 3 - hf * U * Ui * h * h1 * Q 3 3 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 3 * Q 1 3 - hf * Ui * U1 * h * h * Q 2 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 3 3 * Q 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (-e * h * Q 2 3 + hf * e * h * X 1 3 3) * hU + (U * Ui * h * h * Q 1 1 * Q 2 3 - hf * U * Ui * h * h * Q 1 3 * X 3 1 1 + U * Ui * h * h * Q 2 2 * Q 2 3 + U * Ui * h * h * Q 2 3 * Q 3 3 - hf * U * Ui * h * h * Q 2 3 * X 1 2 3 + hf * U * Ui * h * h * Q 2 3 * X 2 1 3 - hf * U * Ui * h * h * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h * Q 3 3 * X 1 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (e * h * Q 1 3 + hf * e * h * X 2 3 3) * hU + (-U * Ui * h * h * Q 1 1 * Q 1 3 - U * Ui * h * h * Q 1 3 * Q 2 2 - U * Ui * h * h * Q 1 3 * Q 3 3 + hf * U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 1 3 * X 2 1 3 - hf * U * Ui * h * h * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h * Q 2 3 * X 3 2 2 - hf * U * Ui * h * h * Q 3 3 * X 2 3 3) * he
  · frame_calc1 s hU he hh <;>
      linear_combination (hf * e * h * X 3 3 3) * hU + (hf * U * Ui * h * h * Q 1 3 * X 1 3 3 - U * Ui * h * h * Q 1 3 * X 3 1 3 + hf * U * Ui * h * h * Q 2 3 * X 2 3 3 - U * Ui * h * h * Q 2 3 * X 3 2 3 - hf * U * Ui * h * h * Q 3 3 * X 3 3 3) * he

/-! 計算：Koszul の値の微分 -/

/-- 表の値を代入する（計算用） -/
local macro "frame_calc2" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [dlow, pj, Fin.sum_univ_four, st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, 
    zero_add, sub_zero, zero_sub])

theorem dlow_v000 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 0 0 0 = -hf * U2 ∧
    dlow hf PJ 0 0 0 1 = 0 ∧
    dlow hf PJ 0 0 0 2 = 0 ∧
    dlow hf PJ 0 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring

theorem dlow_v001 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 0 1 0 = 0 ∧
    dlow hf PJ 0 0 1 1 = -hf * e * U * h2 * Q 1 1 - e * U1 * h1 * Q 1 1 - hf * e * U2 * h * Q 1 1 - hf * U2 ∧
    dlow hf PJ 0 0 1 2 = -hf * e * U * h2 * Q 1 2 - e * U1 * h1 * Q 1 2 - hf * e * U2 * h * Q 1 2 ∧
    dlow hf PJ 0 0 1 3 = -hf * e * U * h2 * Q 1 3 - e * U1 * h1 * Q 1 3 - hf * e * U2 * h * Q 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 1 1 - e * U1 * h1 * Q 1 1 - hf * e * U2 * h * Q 1 1 - hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 1 2 - e * U1 * h1 * Q 1 2 - hf * e * U2 * h * Q 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 1 3 - e * U1 * h1 * Q 1 3 - hf * e * U2 * h * Q 1 3) * hh

theorem dlow_v002 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 0 2 0 = 0 ∧
    dlow hf PJ 0 0 2 1 = -hf * e * U * h2 * Q 1 2 - e * U1 * h1 * Q 1 2 - hf * e * U2 * h * Q 1 2 ∧
    dlow hf PJ 0 0 2 2 = -hf * e * U * h2 * Q 2 2 - e * U1 * h1 * Q 2 2 - hf * e * U2 * h * Q 2 2 - hf * U2 ∧
    dlow hf PJ 0 0 2 3 = -hf * e * U * h2 * Q 2 3 - e * U1 * h1 * Q 2 3 - hf * e * U2 * h * Q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 1 2 - e * U1 * h1 * Q 1 2 - hf * e * U2 * h * Q 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 2 2 - e * U1 * h1 * Q 2 2 - hf * e * U2 * h * Q 2 2 - hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 2 3 - e * U1 * h1 * Q 2 3 - hf * e * U2 * h * Q 2 3) * hh

theorem dlow_v003 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 0 3 0 = 0 ∧
    dlow hf PJ 0 0 3 1 = -hf * e * U * h2 * Q 1 3 - e * U1 * h1 * Q 1 3 - hf * e * U2 * h * Q 1 3 ∧
    dlow hf PJ 0 0 3 2 = -hf * e * U * h2 * Q 2 3 - e * U1 * h1 * Q 2 3 - hf * e * U2 * h * Q 2 3 ∧
    dlow hf PJ 0 0 3 3 = -hf * e * U * h2 * Q 3 3 - e * U1 * h1 * Q 3 3 - hf * e * U2 * h * Q 3 3 - hf * U2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 1 3 - e * U1 * h1 * Q 1 3 - hf * e * U2 * h * Q 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 2 3 - e * U1 * h1 * Q 2 3 - hf * e * U2 * h * Q 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h2 * Q 3 3 - e * U1 * h1 * Q 3 3 - hf * e * U2 * h * Q 3 3 - hf * U2) * hh

theorem dlow_v010 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 1 0 0 = 0 ∧
    dlow hf PJ 0 1 0 1 = hf * e * U * h2 * Q 1 1 + e * U1 * h1 * Q 1 1 + hf * e * U2 * h * Q 1 1 + hf * U2 ∧
    dlow hf PJ 0 1 0 2 = hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2 ∧
    dlow hf PJ 0 1 0 3 = hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 1 + e * U1 * h1 * Q 1 1 + hf * e * U2 * h * Q 1 1 + hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3) * hh

theorem dlow_v011 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 1 1 0 = hf * e * U * h2 * Q 1 1 + e * U1 * h1 * Q 1 1 + hf * e * U2 * h * Q 1 1 + hf * U2 ∧
    dlow hf PJ 0 1 1 1 = hf * e * U * h1 * X 1 1 1 + hf * e * U1 * h * X 1 1 1 ∧
    dlow hf PJ 0 1 1 2 = -2 * e * U * h1 * Q 1 3 + hf * e * U * h1 * X 2 1 1 - 2 * e * U1 * h * Q 1 3 + hf * e * U1 * h * X 2 1 1 ∧
    dlow hf PJ 0 1 1 3 = 2 * e * U * h1 * Q 1 2 + hf * e * U * h1 * X 3 1 1 + 2 * e * U1 * h * Q 1 2 + hf * e * U1 * h * X 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 1 + e * U1 * h1 * Q 1 1 + hf * e * U2 * h * Q 1 1 + hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 1 + hf * e * U1 * h * X 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h1 * Q 1 3 + hf * e * U * h1 * X 2 1 1 - 2 * e * U1 * h * Q 1 3 + hf * e * U1 * h * X 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h1 * Q 1 2 + hf * e * U * h1 * X 3 1 1 + 2 * e * U1 * h * Q 1 2 + hf * e * U1 * h * X 3 1 1) * hh

theorem dlow_v012 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 1 2 0 = hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2 ∧
    dlow hf PJ 0 1 2 1 = hf * e * U * h1 * X 2 1 1 + hf * e * U1 * h * X 2 1 1 ∧
    dlow hf PJ 0 1 2 2 = -2 * e * U * h1 * Q 2 3 - hf * e * U * h1 * X 1 2 2 + e * U * h1 * X 2 1 2 - 2 * e * U1 * h * Q 2 3 - hf * e * U1 * h * X 1 2 2 + e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 0 1 2 3 = -e * U * h1 * Q 1 1 + e * U * h1 * Q 2 2 - e * U * h1 * Q 3 3 - hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 - e * U1 * h * Q 1 1 + e * U1 * h * Q 2 2 - e * U1 * h * Q 3 3 - hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 - U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 1 + hf * e * U1 * h * X 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h1 * Q 2 3 - hf * e * U * h1 * X 1 2 2 + e * U * h1 * X 2 1 2 - 2 * e * U1 * h * Q 2 3 - hf * e * U1 * h * X 1 2 2 + e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h1 * Q 1 1 + e * U * h1 * Q 2 2 - e * U * h1 * Q 3 3 - hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 - e * U1 * h * Q 1 1 + e * U1 * h * Q 2 2 - e * U1 * h * Q 3 3 - hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 - U1) * hh

theorem dlow_v013 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 1 3 0 = hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3 ∧
    dlow hf PJ 0 1 3 1 = hf * e * U * h1 * X 3 1 1 + hf * e * U1 * h * X 3 1 1 ∧
    dlow hf PJ 0 1 3 2 = e * U * h1 * Q 1 1 + e * U * h1 * Q 2 2 - e * U * h1 * Q 3 3 - hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 + e * U1 * h * Q 1 1 + e * U1 * h * Q 2 2 - e * U1 * h * Q 3 3 - hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 + U1 ∧
    dlow hf PJ 0 1 3 3 = 2 * e * U * h1 * Q 2 3 - hf * e * U * h1 * X 1 3 3 + e * U * h1 * X 3 1 3 + 2 * e * U1 * h * Q 2 3 - hf * e * U1 * h * X 1 3 3 + e * U1 * h * X 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 1 + hf * e * U1 * h * X 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h1 * Q 1 1 + e * U * h1 * Q 2 2 - e * U * h1 * Q 3 3 - hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 + e * U1 * h * Q 1 1 + e * U1 * h * Q 2 2 - e * U1 * h * Q 3 3 - hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 + U1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h1 * Q 2 3 - hf * e * U * h1 * X 1 3 3 + e * U * h1 * X 3 1 3 + 2 * e * U1 * h * Q 2 3 - hf * e * U1 * h * X 1 3 3 + e * U1 * h * X 3 1 3) * hh

theorem dlow_v020 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 2 0 0 = 0 ∧
    dlow hf PJ 0 2 0 1 = hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2 ∧
    dlow hf PJ 0 2 0 2 = hf * e * U * h2 * Q 2 2 + e * U1 * h1 * Q 2 2 + hf * e * U2 * h * Q 2 2 + hf * U2 ∧
    dlow hf PJ 0 2 0 3 = hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 2 2 + e * U1 * h1 * Q 2 2 + hf * e * U2 * h * Q 2 2 + hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3) * hh

theorem dlow_v021 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 2 1 0 = hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2 ∧
    dlow hf PJ 0 2 1 1 = 2 * e * U * h1 * Q 1 3 + e * U * h1 * X 1 1 2 - hf * e * U * h1 * X 2 1 1 + 2 * e * U1 * h * Q 1 3 + e * U1 * h * X 1 1 2 - hf * e * U1 * h * X 2 1 1 ∧
    dlow hf PJ 0 2 1 2 = hf * e * U * h1 * X 1 2 2 + hf * e * U1 * h * X 1 2 2 ∧
    dlow hf PJ 0 2 1 3 = -e * U * h1 * Q 1 1 + e * U * h1 * Q 2 2 + e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 - hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 - e * U1 * h * Q 1 1 + e * U1 * h * Q 2 2 + e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 - hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 + U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 2 + e * U1 * h1 * Q 1 2 + hf * e * U2 * h * Q 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h1 * Q 1 3 + e * U * h1 * X 1 1 2 - hf * e * U * h1 * X 2 1 1 + 2 * e * U1 * h * Q 1 3 + e * U1 * h * X 1 1 2 - hf * e * U1 * h * X 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 2 + hf * e * U1 * h * X 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h1 * Q 1 1 + e * U * h1 * Q 2 2 + e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 - hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 - e * U1 * h * Q 1 1 + e * U1 * h * Q 2 2 + e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 - hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 + U1) * hh

theorem dlow_v022 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 2 2 0 = hf * e * U * h2 * Q 2 2 + e * U1 * h1 * Q 2 2 + hf * e * U2 * h * Q 2 2 + hf * U2 ∧
    dlow hf PJ 0 2 2 1 = 2 * e * U * h1 * Q 2 3 + hf * e * U * h1 * X 1 2 2 + 2 * e * U1 * h * Q 2 3 + hf * e * U1 * h * X 1 2 2 ∧
    dlow hf PJ 0 2 2 2 = hf * e * U * h1 * X 2 2 2 + hf * e * U1 * h * X 2 2 2 ∧
    dlow hf PJ 0 2 2 3 = -2 * e * U * h1 * Q 1 2 + hf * e * U * h1 * X 3 2 2 - 2 * e * U1 * h * Q 1 2 + hf * e * U1 * h * X 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 2 2 + e * U1 * h1 * Q 2 2 + hf * e * U2 * h * Q 2 2 + hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h1 * Q 2 3 + hf * e * U * h1 * X 1 2 2 + 2 * e * U1 * h * Q 2 3 + hf * e * U1 * h * X 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 2 + hf * e * U1 * h * X 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h1 * Q 1 2 + hf * e * U * h1 * X 3 2 2 - 2 * e * U1 * h * Q 1 2 + hf * e * U1 * h * X 3 2 2) * hh

theorem dlow_v023 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 2 3 0 = hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3 ∧
    dlow hf PJ 0 2 3 1 = -e * U * h1 * Q 1 1 - e * U * h1 * Q 2 2 + e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 - hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 - e * U1 * h * Q 1 1 - e * U1 * h * Q 2 2 + e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 - hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 - U1 ∧
    dlow hf PJ 0 2 3 2 = hf * e * U * h1 * X 3 2 2 + hf * e * U1 * h * X 3 2 2 ∧
    dlow hf PJ 0 2 3 3 = -2 * e * U * h1 * Q 1 3 - hf * e * U * h1 * X 2 3 3 + e * U * h1 * X 3 2 3 - 2 * e * U1 * h * Q 1 3 - hf * e * U1 * h * X 2 3 3 + e * U1 * h * X 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h1 * Q 1 1 - e * U * h1 * Q 2 2 + e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 - hf * e * U * h1 * X 2 1 3 + hf * e * U * h1 * X 3 1 2 - e * U1 * h * Q 1 1 - e * U1 * h * Q 2 2 + e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 - hf * e * U1 * h * X 2 1 3 + hf * e * U1 * h * X 3 1 2 - U1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 2 + hf * e * U1 * h * X 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h1 * Q 1 3 - hf * e * U * h1 * X 2 3 3 + e * U * h1 * X 3 2 3 - 2 * e * U1 * h * Q 1 3 - hf * e * U1 * h * X 2 3 3 + e * U1 * h * X 3 2 3) * hh

theorem dlow_v030 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 3 0 0 = 0 ∧
    dlow hf PJ 0 3 0 1 = hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3 ∧
    dlow hf PJ 0 3 0 2 = hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3 ∧
    dlow hf PJ 0 3 0 3 = hf * e * U * h2 * Q 3 3 + e * U1 * h1 * Q 3 3 + hf * e * U2 * h * Q 3 3 + hf * U2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 3 3 + e * U1 * h1 * Q 3 3 + hf * e * U2 * h * Q 3 3 + hf * U2) * hh

theorem dlow_v031 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 3 1 0 = hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3 ∧
    dlow hf PJ 0 3 1 1 = -2 * e * U * h1 * Q 1 2 + e * U * h1 * X 1 1 3 - hf * e * U * h1 * X 3 1 1 - 2 * e * U1 * h * Q 1 2 + e * U1 * h * X 1 1 3 - hf * e * U1 * h * X 3 1 1 ∧
    dlow hf PJ 0 3 1 2 = e * U * h1 * Q 1 1 - e * U * h1 * Q 2 2 - e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 - hf * e * U * h1 * X 3 1 2 + e * U1 * h * Q 1 1 - e * U1 * h * Q 2 2 - e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 - hf * e * U1 * h * X 3 1 2 - U1 ∧
    dlow hf PJ 0 3 1 3 = hf * e * U * h1 * X 1 3 3 + hf * e * U1 * h * X 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 1 3 + e * U1 * h1 * Q 1 3 + hf * e * U2 * h * Q 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h1 * Q 1 2 + e * U * h1 * X 1 1 3 - hf * e * U * h1 * X 3 1 1 - 2 * e * U1 * h * Q 1 2 + e * U1 * h * X 1 1 3 - hf * e * U1 * h * X 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h1 * Q 1 1 - e * U * h1 * Q 2 2 - e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 - hf * e * U * h1 * X 3 1 2 + e * U1 * h * Q 1 1 - e * U1 * h * Q 2 2 - e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 - hf * e * U1 * h * X 3 1 2 - U1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 3 3 + hf * e * U1 * h * X 1 3 3) * hh

theorem dlow_v032 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 3 2 0 = hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3 ∧
    dlow hf PJ 0 3 2 1 = e * U * h1 * Q 1 1 - e * U * h1 * Q 2 2 + e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 - hf * e * U * h1 * X 3 1 2 + e * U1 * h * Q 1 1 - e * U1 * h * Q 2 2 + e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 - hf * e * U1 * h * X 3 1 2 + U1 ∧
    dlow hf PJ 0 3 2 2 = 2 * e * U * h1 * Q 1 2 + e * U * h1 * X 2 2 3 - hf * e * U * h1 * X 3 2 2 + 2 * e * U1 * h * Q 1 2 + e * U1 * h * X 2 2 3 - hf * e * U1 * h * X 3 2 2 ∧
    dlow hf PJ 0 3 2 3 = hf * e * U * h1 * X 2 3 3 + hf * e * U1 * h * X 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 2 3 + e * U1 * h1 * Q 2 3 + hf * e * U2 * h * Q 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h1 * Q 1 1 - e * U * h1 * Q 2 2 + e * U * h1 * Q 3 3 + hf * e * U * h1 * X 1 2 3 + hf * e * U * h1 * X 2 1 3 - hf * e * U * h1 * X 3 1 2 + e * U1 * h * Q 1 1 - e * U1 * h * Q 2 2 + e * U1 * h * Q 3 3 + hf * e * U1 * h * X 1 2 3 + hf * e * U1 * h * X 2 1 3 - hf * e * U1 * h * X 3 1 2 + U1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h1 * Q 1 2 + e * U * h1 * X 2 2 3 - hf * e * U * h1 * X 3 2 2 + 2 * e * U1 * h * Q 1 2 + e * U1 * h * X 2 2 3 - hf * e * U1 * h * X 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 3 3 + hf * e * U1 * h * X 2 3 3) * hh

theorem dlow_v033 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 0 3 3 0 = hf * e * U * h2 * Q 3 3 + e * U1 * h1 * Q 3 3 + hf * e * U2 * h * Q 3 3 + hf * U2 ∧
    dlow hf PJ 0 3 3 1 = -2 * e * U * h1 * Q 2 3 + hf * e * U * h1 * X 1 3 3 - 2 * e * U1 * h * Q 2 3 + hf * e * U1 * h * X 1 3 3 ∧
    dlow hf PJ 0 3 3 2 = 2 * e * U * h1 * Q 1 3 + hf * e * U * h1 * X 2 3 3 + 2 * e * U1 * h * Q 1 3 + hf * e * U1 * h * X 2 3 3 ∧
    dlow hf PJ 0 3 3 3 = hf * e * U * h1 * X 3 3 3 + hf * e * U1 * h * X 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h2 * Q 3 3 + e * U1 * h1 * Q 3 3 + hf * e * U2 * h * Q 3 3 + hf * U2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h1 * Q 2 3 + hf * e * U * h1 * X 1 3 3 - 2 * e * U1 * h * Q 2 3 + hf * e * U1 * h * X 1 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h1 * Q 1 3 + hf * e * U * h1 * X 2 3 3 + 2 * e * U1 * h * Q 1 3 + hf * e * U1 * h * X 2 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 3 3 + hf * e * U1 * h * X 3 3 3) * hh

theorem dlow_v100 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 0 0 0 = 0 ∧
    dlow hf PJ 1 0 0 1 = 0 ∧
    dlow hf PJ 1 0 0 2 = 0 ∧
    dlow hf PJ 1 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring

theorem dlow_v101 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 0 1 0 = 0 ∧
    dlow hf PJ 1 0 1 1 = -hf * e * U * h1 * X 1 1 1 - hf * e * U1 * h * X 1 1 1 ∧
    dlow hf PJ 1 0 1 2 = -hf * e * U * h1 * X 1 1 2 - hf * e * U1 * h * X 1 1 2 ∧
    dlow hf PJ 1 0 1 3 = -hf * e * U * h1 * X 1 1 3 - hf * e * U1 * h * X 1 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 1 1 - hf * e * U1 * h * X 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 1 2 - hf * e * U1 * h * X 1 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 1 3 - hf * e * U1 * h * X 1 1 3) * hh

theorem dlow_v102 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 0 2 0 = 0 ∧
    dlow hf PJ 1 0 2 1 = -hf * e * U * h1 * X 1 1 2 - hf * e * U1 * h * X 1 1 2 ∧
    dlow hf PJ 1 0 2 2 = -hf * e * U * h1 * X 1 2 2 - hf * e * U1 * h * X 1 2 2 ∧
    dlow hf PJ 1 0 2 3 = -hf * e * U * h1 * X 1 2 3 - hf * e * U1 * h * X 1 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 1 2 - hf * e * U1 * h * X 1 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 2 2 - hf * e * U1 * h * X 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 2 3 - hf * e * U1 * h * X 1 2 3) * hh

theorem dlow_v103 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 0 3 0 = 0 ∧
    dlow hf PJ 1 0 3 1 = -hf * e * U * h1 * X 1 1 3 - hf * e * U1 * h * X 1 1 3 ∧
    dlow hf PJ 1 0 3 2 = -hf * e * U * h1 * X 1 2 3 - hf * e * U1 * h * X 1 2 3 ∧
    dlow hf PJ 1 0 3 3 = -hf * e * U * h1 * X 1 3 3 - hf * e * U1 * h * X 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 1 3 - hf * e * U1 * h * X 1 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 2 3 - hf * e * U1 * h * X 1 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 1 3 3 - hf * e * U1 * h * X 1 3 3) * hh

theorem dlow_v110 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 1 0 0 = 0 ∧
    dlow hf PJ 1 1 0 1 = hf * e * U * h1 * X 1 1 1 + hf * e * U1 * h * X 1 1 1 ∧
    dlow hf PJ 1 1 0 2 = hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2 ∧
    dlow hf PJ 1 1 0 3 = hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 1 + hf * e * U1 * h * X 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3) * hh

theorem dlow_v111 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 1 1 0 = hf * e * U * h1 * X 1 1 1 + hf * e * U1 * h * X 1 1 1 ∧
    dlow hf PJ 1 1 1 1 = hf * e * U * h * Y 1 1 1 1 ∧
    dlow hf PJ 1 1 1 2 = -2 * e * U * h * X 1 1 3 + hf * e * U * h * Y 1 2 1 1 ∧
    dlow hf PJ 1 1 1 3 = 2 * e * U * h * X 1 1 2 + hf * e * U * h * Y 1 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 1 + hf * e * U1 * h * X 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 1 1 3 + hf * e * U * h * Y 1 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 1 1 2 + hf * e * U * h * Y 1 3 1 1) * hh

theorem dlow_v112 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 1 2 0 = hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2 ∧
    dlow hf PJ 1 1 2 1 = hf * e * U * h * Y 1 2 1 1 ∧
    dlow hf PJ 1 1 2 2 = -2 * e * U * h * X 1 2 3 - hf * e * U * h * Y 1 1 2 2 + e * U * h * Y 1 2 1 2 ∧
    dlow hf PJ 1 1 2 3 = -e * U * h * X 1 1 1 + e * U * h * X 1 2 2 - e * U * h * X 1 3 3 - hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 1 2 3 - hf * e * U * h * Y 1 1 2 2 + e * U * h * Y 1 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 1 1 1 + e * U * h * X 1 2 2 - e * U * h * X 1 3 3 - hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2) * hh

theorem dlow_v113 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 1 3 0 = hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3 ∧
    dlow hf PJ 1 1 3 1 = hf * e * U * h * Y 1 3 1 1 ∧
    dlow hf PJ 1 1 3 2 = e * U * h * X 1 1 1 + e * U * h * X 1 2 2 - e * U * h * X 1 3 3 - hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2 ∧
    dlow hf PJ 1 1 3 3 = 2 * e * U * h * X 1 2 3 - hf * e * U * h * Y 1 1 3 3 + e * U * h * Y 1 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 1 1 1 + e * U * h * X 1 2 2 - e * U * h * X 1 3 3 - hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 1 2 3 - hf * e * U * h * Y 1 1 3 3 + e * U * h * Y 1 3 1 3) * hh

theorem dlow_v120 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 2 0 0 = 0 ∧
    dlow hf PJ 1 2 0 1 = hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2 ∧
    dlow hf PJ 1 2 0 2 = hf * e * U * h1 * X 1 2 2 + hf * e * U1 * h * X 1 2 2 ∧
    dlow hf PJ 1 2 0 3 = hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 2 + hf * e * U1 * h * X 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3) * hh

theorem dlow_v121 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 2 1 0 = hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2 ∧
    dlow hf PJ 1 2 1 1 = 2 * e * U * h * X 1 1 3 + e * U * h * Y 1 1 1 2 - hf * e * U * h * Y 1 2 1 1 ∧
    dlow hf PJ 1 2 1 2 = hf * e * U * h * Y 1 1 2 2 ∧
    dlow hf PJ 1 2 1 3 = -e * U * h * X 1 1 1 + e * U * h * X 1 2 2 + e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 - hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 2 + hf * e * U1 * h * X 1 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 1 1 3 + e * U * h * Y 1 1 1 2 - hf * e * U * h * Y 1 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 1 1 1 + e * U * h * X 1 2 2 + e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 - hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2) * hh

theorem dlow_v122 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 2 2 0 = hf * e * U * h1 * X 1 2 2 + hf * e * U1 * h * X 1 2 2 ∧
    dlow hf PJ 1 2 2 1 = 2 * e * U * h * X 1 2 3 + hf * e * U * h * Y 1 1 2 2 ∧
    dlow hf PJ 1 2 2 2 = hf * e * U * h * Y 1 2 2 2 ∧
    dlow hf PJ 1 2 2 3 = -2 * e * U * h * X 1 1 2 + hf * e * U * h * Y 1 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 2 + hf * e * U1 * h * X 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 1 2 3 + hf * e * U * h * Y 1 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 1 1 2 + hf * e * U * h * Y 1 3 2 2) * hh

theorem dlow_v123 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 2 3 0 = hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3 ∧
    dlow hf PJ 1 2 3 1 = -e * U * h * X 1 1 1 - e * U * h * X 1 2 2 + e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 - hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2 ∧
    dlow hf PJ 1 2 3 2 = hf * e * U * h * Y 1 3 2 2 ∧
    dlow hf PJ 1 2 3 3 = -2 * e * U * h * X 1 1 3 - hf * e * U * h * Y 1 2 3 3 + e * U * h * Y 1 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 1 1 1 - e * U * h * X 1 2 2 + e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 - hf * e * U * h * Y 1 2 1 3 + hf * e * U * h * Y 1 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 1 1 3 - hf * e * U * h * Y 1 2 3 3 + e * U * h * Y 1 3 2 3) * hh

theorem dlow_v130 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 3 0 0 = 0 ∧
    dlow hf PJ 1 3 0 1 = hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3 ∧
    dlow hf PJ 1 3 0 2 = hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3 ∧
    dlow hf PJ 1 3 0 3 = hf * e * U * h1 * X 1 3 3 + hf * e * U1 * h * X 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 3 3 + hf * e * U1 * h * X 1 3 3) * hh

theorem dlow_v131 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 3 1 0 = hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3 ∧
    dlow hf PJ 1 3 1 1 = -2 * e * U * h * X 1 1 2 + e * U * h * Y 1 1 1 3 - hf * e * U * h * Y 1 3 1 1 ∧
    dlow hf PJ 1 3 1 2 = e * U * h * X 1 1 1 - e * U * h * X 1 2 2 - e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 - hf * e * U * h * Y 1 3 1 2 ∧
    dlow hf PJ 1 3 1 3 = hf * e * U * h * Y 1 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 1 3 + hf * e * U1 * h * X 1 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 1 1 2 + e * U * h * Y 1 1 1 3 - hf * e * U * h * Y 1 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 1 1 1 - e * U * h * X 1 2 2 - e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 - hf * e * U * h * Y 1 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 1 3 3) * hh

theorem dlow_v132 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 3 2 0 = hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3 ∧
    dlow hf PJ 1 3 2 1 = e * U * h * X 1 1 1 - e * U * h * X 1 2 2 + e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 - hf * e * U * h * Y 1 3 1 2 ∧
    dlow hf PJ 1 3 2 2 = 2 * e * U * h * X 1 1 2 + e * U * h * Y 1 2 2 3 - hf * e * U * h * Y 1 3 2 2 ∧
    dlow hf PJ 1 3 2 3 = hf * e * U * h * Y 1 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 2 3 + hf * e * U1 * h * X 1 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 1 1 1 - e * U * h * X 1 2 2 + e * U * h * X 1 3 3 + hf * e * U * h * Y 1 1 2 3 + hf * e * U * h * Y 1 2 1 3 - hf * e * U * h * Y 1 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 1 1 2 + e * U * h * Y 1 2 2 3 - hf * e * U * h * Y 1 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 2 3 3) * hh

theorem dlow_v133 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 1 3 3 0 = hf * e * U * h1 * X 1 3 3 + hf * e * U1 * h * X 1 3 3 ∧
    dlow hf PJ 1 3 3 1 = -2 * e * U * h * X 1 2 3 + hf * e * U * h * Y 1 1 3 3 ∧
    dlow hf PJ 1 3 3 2 = 2 * e * U * h * X 1 1 3 + hf * e * U * h * Y 1 2 3 3 ∧
    dlow hf PJ 1 3 3 3 = hf * e * U * h * Y 1 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 1 3 3 + hf * e * U1 * h * X 1 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 1 2 3 + hf * e * U * h * Y 1 1 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 1 1 3 + hf * e * U * h * Y 1 2 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 1 3 3 3) * hh

theorem dlow_v200 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 0 0 0 = 0 ∧
    dlow hf PJ 2 0 0 1 = 0 ∧
    dlow hf PJ 2 0 0 2 = 0 ∧
    dlow hf PJ 2 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring

theorem dlow_v201 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 0 1 0 = 0 ∧
    dlow hf PJ 2 0 1 1 = -hf * e * U * h1 * X 2 1 1 - hf * e * U1 * h * X 2 1 1 ∧
    dlow hf PJ 2 0 1 2 = -hf * e * U * h1 * X 2 1 2 - hf * e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 2 0 1 3 = -hf * e * U * h1 * X 2 1 3 - hf * e * U1 * h * X 2 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 1 1 - hf * e * U1 * h * X 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 1 2 - hf * e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 1 3 - hf * e * U1 * h * X 2 1 3) * hh

theorem dlow_v202 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 0 2 0 = 0 ∧
    dlow hf PJ 2 0 2 1 = -hf * e * U * h1 * X 2 1 2 - hf * e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 2 0 2 2 = -hf * e * U * h1 * X 2 2 2 - hf * e * U1 * h * X 2 2 2 ∧
    dlow hf PJ 2 0 2 3 = -hf * e * U * h1 * X 2 2 3 - hf * e * U1 * h * X 2 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 1 2 - hf * e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 2 2 - hf * e * U1 * h * X 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 2 3 - hf * e * U1 * h * X 2 2 3) * hh

theorem dlow_v203 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 0 3 0 = 0 ∧
    dlow hf PJ 2 0 3 1 = -hf * e * U * h1 * X 2 1 3 - hf * e * U1 * h * X 2 1 3 ∧
    dlow hf PJ 2 0 3 2 = -hf * e * U * h1 * X 2 2 3 - hf * e * U1 * h * X 2 2 3 ∧
    dlow hf PJ 2 0 3 3 = -hf * e * U * h1 * X 2 3 3 - hf * e * U1 * h * X 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 1 3 - hf * e * U1 * h * X 2 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 2 3 - hf * e * U1 * h * X 2 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 2 3 3 - hf * e * U1 * h * X 2 3 3) * hh

theorem dlow_v210 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 1 0 0 = 0 ∧
    dlow hf PJ 2 1 0 1 = hf * e * U * h1 * X 2 1 1 + hf * e * U1 * h * X 2 1 1 ∧
    dlow hf PJ 2 1 0 2 = hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 2 1 0 3 = hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 1 + hf * e * U1 * h * X 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3) * hh

theorem dlow_v211 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 1 1 0 = hf * e * U * h1 * X 2 1 1 + hf * e * U1 * h * X 2 1 1 ∧
    dlow hf PJ 2 1 1 1 = hf * e * U * h * Y 2 1 1 1 ∧
    dlow hf PJ 2 1 1 2 = -2 * e * U * h * X 2 1 3 + hf * e * U * h * Y 2 2 1 1 ∧
    dlow hf PJ 2 1 1 3 = 2 * e * U * h * X 2 1 2 + hf * e * U * h * Y 2 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 1 + hf * e * U1 * h * X 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 2 1 3 + hf * e * U * h * Y 2 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 2 1 2 + hf * e * U * h * Y 2 3 1 1) * hh

theorem dlow_v212 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 1 2 0 = hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 2 1 2 1 = hf * e * U * h * Y 2 2 1 1 ∧
    dlow hf PJ 2 1 2 2 = -2 * e * U * h * X 2 2 3 - hf * e * U * h * Y 2 1 2 2 + e * U * h * Y 2 2 1 2 ∧
    dlow hf PJ 2 1 2 3 = -e * U * h * X 2 1 1 + e * U * h * X 2 2 2 - e * U * h * X 2 3 3 - hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 2 2 3 - hf * e * U * h * Y 2 1 2 2 + e * U * h * Y 2 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 2 1 1 + e * U * h * X 2 2 2 - e * U * h * X 2 3 3 - hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2) * hh

theorem dlow_v213 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 1 3 0 = hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3 ∧
    dlow hf PJ 2 1 3 1 = hf * e * U * h * Y 2 3 1 1 ∧
    dlow hf PJ 2 1 3 2 = e * U * h * X 2 1 1 + e * U * h * X 2 2 2 - e * U * h * X 2 3 3 - hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2 ∧
    dlow hf PJ 2 1 3 3 = 2 * e * U * h * X 2 2 3 - hf * e * U * h * Y 2 1 3 3 + e * U * h * Y 2 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 2 1 1 + e * U * h * X 2 2 2 - e * U * h * X 2 3 3 - hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 2 2 3 - hf * e * U * h * Y 2 1 3 3 + e * U * h * Y 2 3 1 3) * hh

theorem dlow_v220 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 2 0 0 = 0 ∧
    dlow hf PJ 2 2 0 1 = hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 2 2 0 2 = hf * e * U * h1 * X 2 2 2 + hf * e * U1 * h * X 2 2 2 ∧
    dlow hf PJ 2 2 0 3 = hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 2 + hf * e * U1 * h * X 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3) * hh

theorem dlow_v221 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 2 1 0 = hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2 ∧
    dlow hf PJ 2 2 1 1 = 2 * e * U * h * X 2 1 3 + e * U * h * Y 2 1 1 2 - hf * e * U * h * Y 2 2 1 1 ∧
    dlow hf PJ 2 2 1 2 = hf * e * U * h * Y 2 1 2 2 ∧
    dlow hf PJ 2 2 1 3 = -e * U * h * X 2 1 1 + e * U * h * X 2 2 2 + e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 - hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 2 + hf * e * U1 * h * X 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 2 1 3 + e * U * h * Y 2 1 1 2 - hf * e * U * h * Y 2 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 2 1 1 + e * U * h * X 2 2 2 + e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 - hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2) * hh

theorem dlow_v222 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 2 2 0 = hf * e * U * h1 * X 2 2 2 + hf * e * U1 * h * X 2 2 2 ∧
    dlow hf PJ 2 2 2 1 = 2 * e * U * h * X 2 2 3 + hf * e * U * h * Y 2 1 2 2 ∧
    dlow hf PJ 2 2 2 2 = hf * e * U * h * Y 2 2 2 2 ∧
    dlow hf PJ 2 2 2 3 = -2 * e * U * h * X 2 1 2 + hf * e * U * h * Y 2 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 2 + hf * e * U1 * h * X 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 2 2 3 + hf * e * U * h * Y 2 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 2 1 2 + hf * e * U * h * Y 2 3 2 2) * hh

theorem dlow_v223 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 2 3 0 = hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3 ∧
    dlow hf PJ 2 2 3 1 = -e * U * h * X 2 1 1 - e * U * h * X 2 2 2 + e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 - hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2 ∧
    dlow hf PJ 2 2 3 2 = hf * e * U * h * Y 2 3 2 2 ∧
    dlow hf PJ 2 2 3 3 = -2 * e * U * h * X 2 1 3 - hf * e * U * h * Y 2 2 3 3 + e * U * h * Y 2 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 2 1 1 - e * U * h * X 2 2 2 + e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 - hf * e * U * h * Y 2 2 1 3 + hf * e * U * h * Y 2 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 2 1 3 - hf * e * U * h * Y 2 2 3 3 + e * U * h * Y 2 3 2 3) * hh

theorem dlow_v230 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 3 0 0 = 0 ∧
    dlow hf PJ 2 3 0 1 = hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3 ∧
    dlow hf PJ 2 3 0 2 = hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3 ∧
    dlow hf PJ 2 3 0 3 = hf * e * U * h1 * X 2 3 3 + hf * e * U1 * h * X 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 3 3 + hf * e * U1 * h * X 2 3 3) * hh

theorem dlow_v231 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 3 1 0 = hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3 ∧
    dlow hf PJ 2 3 1 1 = -2 * e * U * h * X 2 1 2 + e * U * h * Y 2 1 1 3 - hf * e * U * h * Y 2 3 1 1 ∧
    dlow hf PJ 2 3 1 2 = e * U * h * X 2 1 1 - e * U * h * X 2 2 2 - e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 - hf * e * U * h * Y 2 3 1 2 ∧
    dlow hf PJ 2 3 1 3 = hf * e * U * h * Y 2 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 1 3 + hf * e * U1 * h * X 2 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 2 1 2 + e * U * h * Y 2 1 1 3 - hf * e * U * h * Y 2 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 2 1 1 - e * U * h * X 2 2 2 - e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 - hf * e * U * h * Y 2 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 1 3 3) * hh

theorem dlow_v232 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 3 2 0 = hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3 ∧
    dlow hf PJ 2 3 2 1 = e * U * h * X 2 1 1 - e * U * h * X 2 2 2 + e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 - hf * e * U * h * Y 2 3 1 2 ∧
    dlow hf PJ 2 3 2 2 = 2 * e * U * h * X 2 1 2 + e * U * h * Y 2 2 2 3 - hf * e * U * h * Y 2 3 2 2 ∧
    dlow hf PJ 2 3 2 3 = hf * e * U * h * Y 2 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 2 3 + hf * e * U1 * h * X 2 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 2 1 1 - e * U * h * X 2 2 2 + e * U * h * X 2 3 3 + hf * e * U * h * Y 2 1 2 3 + hf * e * U * h * Y 2 2 1 3 - hf * e * U * h * Y 2 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 2 1 2 + e * U * h * Y 2 2 2 3 - hf * e * U * h * Y 2 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 2 3 3) * hh

theorem dlow_v233 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 2 3 3 0 = hf * e * U * h1 * X 2 3 3 + hf * e * U1 * h * X 2 3 3 ∧
    dlow hf PJ 2 3 3 1 = -2 * e * U * h * X 2 2 3 + hf * e * U * h * Y 2 1 3 3 ∧
    dlow hf PJ 2 3 3 2 = 2 * e * U * h * X 2 1 3 + hf * e * U * h * Y 2 2 3 3 ∧
    dlow hf PJ 2 3 3 3 = hf * e * U * h * Y 2 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 2 3 3 + hf * e * U1 * h * X 2 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 2 2 3 + hf * e * U * h * Y 2 1 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 2 1 3 + hf * e * U * h * Y 2 2 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 2 3 3 3) * hh

theorem dlow_v300 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 0 0 0 = 0 ∧
    dlow hf PJ 3 0 0 1 = 0 ∧
    dlow hf PJ 3 0 0 2 = 0 ∧
    dlow hf PJ 3 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      ring

theorem dlow_v301 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 0 1 0 = 0 ∧
    dlow hf PJ 3 0 1 1 = -hf * e * U * h1 * X 3 1 1 - hf * e * U1 * h * X 3 1 1 ∧
    dlow hf PJ 3 0 1 2 = -hf * e * U * h1 * X 3 1 2 - hf * e * U1 * h * X 3 1 2 ∧
    dlow hf PJ 3 0 1 3 = -hf * e * U * h1 * X 3 1 3 - hf * e * U1 * h * X 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 1 1 - hf * e * U1 * h * X 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 1 2 - hf * e * U1 * h * X 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 1 3 - hf * e * U1 * h * X 3 1 3) * hh

theorem dlow_v302 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 0 2 0 = 0 ∧
    dlow hf PJ 3 0 2 1 = -hf * e * U * h1 * X 3 1 2 - hf * e * U1 * h * X 3 1 2 ∧
    dlow hf PJ 3 0 2 2 = -hf * e * U * h1 * X 3 2 2 - hf * e * U1 * h * X 3 2 2 ∧
    dlow hf PJ 3 0 2 3 = -hf * e * U * h1 * X 3 2 3 - hf * e * U1 * h * X 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 1 2 - hf * e * U1 * h * X 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 2 2 - hf * e * U1 * h * X 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 2 3 - hf * e * U1 * h * X 3 2 3) * hh

theorem dlow_v303 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 0 3 0 = 0 ∧
    dlow hf PJ 3 0 3 1 = -hf * e * U * h1 * X 3 1 3 - hf * e * U1 * h * X 3 1 3 ∧
    dlow hf PJ 3 0 3 2 = -hf * e * U * h1 * X 3 2 3 - hf * e * U1 * h * X 3 2 3 ∧
    dlow hf PJ 3 0 3 3 = -hf * e * U * h1 * X 3 3 3 - hf * e * U1 * h * X 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 1 3 - hf * e * U1 * h * X 3 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 2 3 - hf * e * U1 * h * X 3 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-hf * e * U * h1 * X 3 3 3 - hf * e * U1 * h * X 3 3 3) * hh

theorem dlow_v310 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 1 0 0 = 0 ∧
    dlow hf PJ 3 1 0 1 = hf * e * U * h1 * X 3 1 1 + hf * e * U1 * h * X 3 1 1 ∧
    dlow hf PJ 3 1 0 2 = hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2 ∧
    dlow hf PJ 3 1 0 3 = hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 1 + hf * e * U1 * h * X 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3) * hh

theorem dlow_v311 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 1 1 0 = hf * e * U * h1 * X 3 1 1 + hf * e * U1 * h * X 3 1 1 ∧
    dlow hf PJ 3 1 1 1 = hf * e * U * h * Y 3 1 1 1 ∧
    dlow hf PJ 3 1 1 2 = -2 * e * U * h * X 3 1 3 + hf * e * U * h * Y 3 2 1 1 ∧
    dlow hf PJ 3 1 1 3 = 2 * e * U * h * X 3 1 2 + hf * e * U * h * Y 3 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 1 + hf * e * U1 * h * X 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 1 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 3 1 3 + hf * e * U * h * Y 3 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 3 1 2 + hf * e * U * h * Y 3 3 1 1) * hh

theorem dlow_v312 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 1 2 0 = hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2 ∧
    dlow hf PJ 3 1 2 1 = hf * e * U * h * Y 3 2 1 1 ∧
    dlow hf PJ 3 1 2 2 = -2 * e * U * h * X 3 2 3 - hf * e * U * h * Y 3 1 2 2 + e * U * h * Y 3 2 1 2 ∧
    dlow hf PJ 3 1 2 3 = -e * U * h * X 3 1 1 + e * U * h * X 3 2 2 - e * U * h * X 3 3 3 - hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 3 2 3 - hf * e * U * h * Y 3 1 2 2 + e * U * h * Y 3 2 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 3 1 1 + e * U * h * X 3 2 2 - e * U * h * X 3 3 3 - hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2) * hh

theorem dlow_v313 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 1 3 0 = hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3 ∧
    dlow hf PJ 3 1 3 1 = hf * e * U * h * Y 3 3 1 1 ∧
    dlow hf PJ 3 1 3 2 = e * U * h * X 3 1 1 + e * U * h * X 3 2 2 - e * U * h * X 3 3 3 - hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2 ∧
    dlow hf PJ 3 1 3 3 = 2 * e * U * h * X 3 2 3 - hf * e * U * h * Y 3 1 3 3 + e * U * h * Y 3 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 3 1 1 + e * U * h * X 3 2 2 - e * U * h * X 3 3 3 - hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 3 2 3 - hf * e * U * h * Y 3 1 3 3 + e * U * h * Y 3 3 1 3) * hh

theorem dlow_v320 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 2 0 0 = 0 ∧
    dlow hf PJ 3 2 0 1 = hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2 ∧
    dlow hf PJ 3 2 0 2 = hf * e * U * h1 * X 3 2 2 + hf * e * U1 * h * X 3 2 2 ∧
    dlow hf PJ 3 2 0 3 = hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 2 + hf * e * U1 * h * X 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3) * hh

theorem dlow_v321 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 2 1 0 = hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2 ∧
    dlow hf PJ 3 2 1 1 = 2 * e * U * h * X 3 1 3 + e * U * h * Y 3 1 1 2 - hf * e * U * h * Y 3 2 1 1 ∧
    dlow hf PJ 3 2 1 2 = hf * e * U * h * Y 3 1 2 2 ∧
    dlow hf PJ 3 2 1 3 = -e * U * h * X 3 1 1 + e * U * h * X 3 2 2 + e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 - hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 2 + hf * e * U1 * h * X 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 3 1 3 + e * U * h * Y 3 1 1 2 - hf * e * U * h * Y 3 2 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 3 1 1 + e * U * h * X 3 2 2 + e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 - hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2) * hh

theorem dlow_v322 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 2 2 0 = hf * e * U * h1 * X 3 2 2 + hf * e * U1 * h * X 3 2 2 ∧
    dlow hf PJ 3 2 2 1 = 2 * e * U * h * X 3 2 3 + hf * e * U * h * Y 3 1 2 2 ∧
    dlow hf PJ 3 2 2 2 = hf * e * U * h * Y 3 2 2 2 ∧
    dlow hf PJ 3 2 2 3 = -2 * e * U * h * X 3 1 2 + hf * e * U * h * Y 3 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 2 + hf * e * U1 * h * X 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 3 2 3 + hf * e * U * h * Y 3 1 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 2 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 3 1 2 + hf * e * U * h * Y 3 3 2 2) * hh

theorem dlow_v323 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 2 3 0 = hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3 ∧
    dlow hf PJ 3 2 3 1 = -e * U * h * X 3 1 1 - e * U * h * X 3 2 2 + e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 - hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2 ∧
    dlow hf PJ 3 2 3 2 = hf * e * U * h * Y 3 3 2 2 ∧
    dlow hf PJ 3 2 3 3 = -2 * e * U * h * X 3 1 3 - hf * e * U * h * Y 3 2 3 3 + e * U * h * Y 3 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-e * U * h * X 3 1 1 - e * U * h * X 3 2 2 + e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 - hf * e * U * h * Y 3 2 1 3 + hf * e * U * h * Y 3 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 3 1 3 - hf * e * U * h * Y 3 2 3 3 + e * U * h * Y 3 3 2 3) * hh

theorem dlow_v330 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 3 0 0 = 0 ∧
    dlow hf PJ 3 3 0 1 = hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3 ∧
    dlow hf PJ 3 3 0 2 = hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3 ∧
    dlow hf PJ 3 3 0 3 = hf * e * U * h1 * X 3 3 3 + hf * e * U1 * h * X 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      ring
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 3 3 + hf * e * U1 * h * X 3 3 3) * hh

theorem dlow_v331 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 3 1 0 = hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3 ∧
    dlow hf PJ 3 3 1 1 = -2 * e * U * h * X 3 1 2 + e * U * h * Y 3 1 1 3 - hf * e * U * h * Y 3 3 1 1 ∧
    dlow hf PJ 3 3 1 2 = e * U * h * X 3 1 1 - e * U * h * X 3 2 2 - e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 - hf * e * U * h * Y 3 3 1 2 ∧
    dlow hf PJ 3 3 1 3 = hf * e * U * h * Y 3 1 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 1 3 + hf * e * U1 * h * X 3 1 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 3 1 2 + e * U * h * Y 3 1 1 3 - hf * e * U * h * Y 3 3 1 1) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 3 1 1 - e * U * h * X 3 2 2 - e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 - hf * e * U * h * Y 3 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 1 3 3) * hh

theorem dlow_v332 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 3 2 0 = hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3 ∧
    dlow hf PJ 3 3 2 1 = e * U * h * X 3 1 1 - e * U * h * X 3 2 2 + e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 - hf * e * U * h * Y 3 3 1 2 ∧
    dlow hf PJ 3 3 2 2 = 2 * e * U * h * X 3 1 2 + e * U * h * Y 3 2 2 3 - hf * e * U * h * Y 3 3 2 2 ∧
    dlow hf PJ 3 3 2 3 = hf * e * U * h * Y 3 2 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 2 3 + hf * e * U1 * h * X 3 2 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (e * U * h * X 3 1 1 - e * U * h * X 3 2 2 + e * U * h * X 3 3 3 + hf * e * U * h * Y 3 1 2 3 + hf * e * U * h * Y 3 2 1 3 - hf * e * U * h * Y 3 3 1 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 3 1 2 + e * U * h * Y 3 2 2 3 - hf * e * U * h * Y 3 3 2 2) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 2 3 3) * hh

theorem dlow_v333 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dlow hf PJ 3 3 3 0 = hf * e * U * h1 * X 3 3 3 + hf * e * U1 * h * X 3 3 3 ∧
    dlow hf PJ 3 3 3 1 = -2 * e * U * h * X 3 2 3 + hf * e * U * h * Y 3 1 3 3 ∧
    dlow hf PJ 3 3 3 2 = 2 * e * U * h * X 3 1 3 + hf * e * U * h * Y 3 2 3 3 ∧
    dlow hf PJ 3 3 3 3 = hf * e * U * h * Y 3 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h1 * X 3 3 3 + hf * e * U1 * h * X 3 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (-2 * e * U * h * X 3 2 3 + hf * e * U * h * Y 3 1 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (2 * e * U * h * X 3 1 3 + hf * e * U * h * Y 3 2 3 3) * hh
  · frame_calc2 s hU he hh <;>
      linear_combination (hf * e * U * h * Y 3 3 3 3) * hh

/-! 計算：接続の係数の微分の値 -/

/-- 表の値を代入する（計算用） -/
local macro "frame_calc3" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [dup, pj, Fin.sum_univ_four, (dlow_v000 $s $hU $he $hh), (dlow_v001 $s $hU $he $hh), 
    (dlow_v002 $s $hU $he $hh), (dlow_v003 $s $hU $he $hh), (dlow_v010 $s $hU $he $hh), 
    (dlow_v011 $s $hU $he $hh), (dlow_v012 $s $hU $he $hh), (dlow_v013 $s $hU $he $hh), 
    (dlow_v020 $s $hU $he $hh), (dlow_v021 $s $hU $he $hh), (dlow_v022 $s $hU $he $hh), 
    (dlow_v023 $s $hU $he $hh), (dlow_v030 $s $hU $he $hh), (dlow_v031 $s $hU $he $hh), 
    (dlow_v032 $s $hU $he $hh), (dlow_v033 $s $hU $he $hh), (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), 
    (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), 
    (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), 
    (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), 
    (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), 
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub])

theorem dup_v00 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 0 0 0 0 = -hf * Ui * Ui * U1 * U1 + hf * Ui * U2 ∧
    dup hf PJ 0 0 0 1 = 0 ∧
    dup hf PJ 0 0 0 2 = 0 ∧
    dup hf PJ 0 0 0 3 = 0 ∧
    dup hf PJ 0 0 1 0 = 0 ∧
    dup hf PJ 0 0 1 1 = -hf * e * Ui * Ui * U1 * U1 * h * Q 1 1 + hf * e * Ui * U1 * h1 * Q 1 1 + hf * e * Ui * U2 * h * Q 1 1 + hf * e * h2 * Q 1 1 - hf * Ui * Ui * U1 * U1 + hf * Ui * U2 ∧
    dup hf PJ 0 0 1 2 = -hf * e * Ui * Ui * U1 * U1 * h * Q 1 2 + hf * e * Ui * U1 * h1 * Q 1 2 + hf * e * Ui * U2 * h * Q 1 2 + hf * e * h2 * Q 1 2 ∧
    dup hf PJ 0 0 1 3 = -hf * e * Ui * Ui * U1 * U1 * h * Q 1 3 + hf * e * Ui * U1 * h1 * Q 1 3 + hf * e * Ui * U2 * h * Q 1 3 + hf * e * h2 * Q 1 3 ∧
    dup hf PJ 0 0 2 0 = 0 ∧
    dup hf PJ 0 0 2 1 = -hf * e * Ui * Ui * U1 * U1 * h * Q 1 2 + hf * e * Ui * U1 * h1 * Q 1 2 + hf * e * Ui * U2 * h * Q 1 2 + hf * e * h2 * Q 1 2 ∧
    dup hf PJ 0 0 2 2 = -hf * e * Ui * Ui * U1 * U1 * h * Q 2 2 + hf * e * Ui * U1 * h1 * Q 2 2 + hf * e * Ui * U2 * h * Q 2 2 + hf * e * h2 * Q 2 2 - hf * Ui * Ui * U1 * U1 + hf * Ui * U2 ∧
    dup hf PJ 0 0 2 3 = -hf * e * Ui * Ui * U1 * U1 * h * Q 2 3 + hf * e * Ui * U1 * h1 * Q 2 3 + hf * e * Ui * U2 * h * Q 2 3 + hf * e * h2 * Q 2 3 ∧
    dup hf PJ 0 0 3 0 = 0 ∧
    dup hf PJ 0 0 3 1 = -hf * e * Ui * Ui * U1 * U1 * h * Q 1 3 + hf * e * Ui * U1 * h1 * Q 1 3 + hf * e * Ui * U2 * h * Q 1 3 + hf * e * h2 * Q 1 3 ∧
    dup hf PJ 0 0 3 2 = -hf * e * Ui * Ui * U1 * U1 * h * Q 2 3 + hf * e * Ui * U1 * h1 * Q 2 3 + hf * e * Ui * U2 * h * Q 2 3 + hf * e * h2 * Q 2 3 ∧
    dup hf PJ 0 0 3 3 = -hf * e * Ui * Ui * U1 * U1 * h * Q 3 3 + hf * e * Ui * U1 * h1 * Q 3 3 + hf * e * Ui * U2 * h * Q 3 3 + hf * e * h2 * Q 3 3 - hf * Ui * Ui * U1 * U1 + hf * Ui * U2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 1 1) * hU
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 1 2) * hU
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 1 3) * hU
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 1 2) * hU
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 2 2) * hU
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 2 3) * hU
  · frame_calc3 s hU he hh <;>
      ring
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 1 3) * hU
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 2 3) * hU
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h2 * Q 3 3) * hU

theorem dup_v01 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 0 1 1 0 = hf * e * h2 * Q 1 1 - hf * Ui * Ui * U1 * U1 + hf * Ui * U2 ∧
    dup hf PJ 0 1 1 1 = hf * e * h1 * X 1 1 1 ∧
    dup hf PJ 0 1 1 2 = -e * h1 * Q 1 3 + hf * e * h1 * X 2 1 1 ∧
    dup hf PJ 0 1 1 3 = e * h1 * Q 1 2 + hf * e * h1 * X 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc3 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h1 * Q 1 1 + hf * e * h2 * Q 1 1) * hU + (hf * e * U * Ui * h * h1 * h1 * Q 1 1 * Q 1 1 * Q 1 1 + e * U * Ui * h * h1 * h1 * Q 1 1 * Q 1 2 * Q 1 2 + e * U * Ui * h * h1 * h1 * Q 1 1 * Q 1 3 * Q 1 3 + hf * e * U * Ui * h * h1 * h1 * Q 1 2 * Q 1 2 * Q 2 2 + e * U * Ui * h * h1 * h1 * Q 1 2 * Q 1 3 * Q 2 3 + hf * e * U * Ui * h * h1 * h1 * Q 1 3 * Q 1 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h1 * Q 1 1 * Q 1 1 * Q 1 1 + e * Ui * U1 * h * h * h1 * Q 1 1 * Q 1 2 * Q 1 2 + e * Ui * U1 * h * h * h1 * Q 1 1 * Q 1 3 * Q 1 3 + hf * e * Ui * U1 * h * h * h1 * Q 1 2 * Q 1 2 * Q 2 2 + e * Ui * U1 * h * h * h1 * Q 1 2 * Q 1 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h1 * Q 1 3 * Q 1 3 * Q 3 3 + hf * U * Ui * Ui * U1 * h * h1 * Q 1 1 * Q 1 1 + hf * U * Ui * Ui * U1 * h * h1 * Q 1 2 * Q 1 2 + hf * U * Ui * Ui * U1 * h * h1 * Q 1 3 * Q 1 3 - hf * U * Ui * h * h2 * Q 1 1 * Q 1 1 - hf * U * Ui * h * h2 * Q 1 2 * Q 1 2 - hf * U * Ui * h * h2 * Q 1 3 * Q 1 3 - hf * U * Ui * h1 * h1 * Q 1 1 * Q 1 1 - hf * U * Ui * h1 * h1 * Q 1 2 * Q 1 2 - hf * U * Ui * h1 * h1 * Q 1 3 * Q 1 3 + hf * Ui * Ui * U1 * U1 * h * h * Q 1 1 * Q 1 1 + hf * Ui * Ui * U1 * U1 * h * h * Q 1 2 * Q 1 2 + hf * Ui * Ui * U1 * U1 * h * h * Q 1 3 * Q 1 3 - Ui * U1 * h * h1 * Q 1 1 * Q 1 1 - Ui * U1 * h * h1 * Q 1 2 * Q 1 2 - Ui * U1 * h * h1 * Q 1 3 * Q 1 3 - hf * Ui * U2 * h * h * Q 1 1 * Q 1 1 - hf * Ui * U2 * h * h * Q 1 2 * Q 1 2 - hf * Ui * U2 * h * h * Q 1 3 * Q 1 3) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h1 * X 1 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 1 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 1 2 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 1 - 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 1 1 + 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 2 2 - 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 3 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 1 2 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 1 + 2 * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 1 1 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 1 2 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 1 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 1 * X 1 1 1 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 1 1 2 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 2 1 1 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 1 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 3 1 1 - 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * X 1 1 1 + 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 2 2 - 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 3 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 1 1 2 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 2 1 1 + e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 1 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 3 1 1 + 2 * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * X 1 1 1 + e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 1 1 2 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 2 1 1 + e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 1 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 3 1 1 - U * Ui * h * h1 * Q 1 1 * X 1 1 1 - 2 * U * Ui * h * h1 * Q 1 2 * X 1 1 2 + U * Ui * h * h1 * Q 1 2 * X 2 1 1 - 2 * U * Ui * h * h1 * Q 1 3 * X 1 1 3 + U * Ui * h * h1 * Q 1 3 * X 3 1 1 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 1 - Ui * U1 * h * h * Q 1 2 * X 1 1 2 + hf * Ui * U1 * h * h * Q 1 2 * X 2 1 1 - Ui * U1 * h * h * Q 1 3 * X 1 1 3 + hf * Ui * U1 * h * h * Q 1 3 * X 3 1 1) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (-e * h1 * Q 1 3 + hf * e * h1 * X 2 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 2 1 1 + 2 * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 2 2 - e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * Q 2 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * Q 3 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * Q 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 2 1 1 - e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * Q 3 3 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 1 * X 2 1 1 + 2 * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 1 2 2 - e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * Q 2 2 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 2 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * X 2 1 1 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 1 2 2 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 2 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * Q 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * X 2 1 1 - e * Ui * U1 * h * h * h * Q 1 3 * Q 2 2 * Q 3 3 + e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 1 2 2 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 2 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 3 1 2 - U * Ui * h * h1 * Q 1 1 * X 2 1 1 - 2 * U * Ui * h * h1 * Q 1 2 * Q 2 3 - U * Ui * h * h1 * Q 1 2 * X 1 2 2 + 2 * U * Ui * h * h1 * Q 1 3 * Q 2 2 - U * Ui * h * h1 * Q 1 3 * X 1 2 3 - U * Ui * h * h1 * Q 1 3 * X 2 1 3 + U * Ui * h * h1 * Q 1 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 1 1 * X 2 1 1 - Ui * U1 * h * h * Q 1 2 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 1 2 2 + Ui * U1 * h * h * Q 1 3 * Q 2 2 - hf * Ui * U1 * h * h * Q 1 3 * X 1 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 2 1 3 + hf * Ui * U1 * h * h * Q 1 3 * X 3 1 2) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (e * h1 * Q 1 2 + hf * e * h1 * X 3 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 3 1 1 - e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * Q 2 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * Q 3 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 3 1 2 - 2 * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 3 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 3 1 1 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 1 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * Q 3 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 3 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 1 * X 3 1 1 - e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * Q 2 2 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * Q 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 1 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 3 1 2 - 2 * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 1 3 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * X 3 1 1 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 1 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * Q 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 1 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 1 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * X 3 1 1 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 1 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 1 3 3 - U * Ui * h * h1 * Q 1 1 * X 3 1 1 - 2 * U * Ui * h * h1 * Q 1 2 * Q 3 3 - U * Ui * h * h1 * Q 1 2 * X 1 2 3 + U * Ui * h * h1 * Q 1 2 * X 2 1 3 - U * Ui * h * h1 * Q 1 2 * X 3 1 2 + 2 * U * Ui * h * h1 * Q 1 3 * Q 2 3 - U * Ui * h * h1 * Q 1 3 * X 1 3 3 - hf * Ui * U1 * h * h * Q 1 1 * X 3 1 1 - Ui * U1 * h * h * Q 1 2 * Q 3 3 - hf * Ui * U1 * h * h * Q 1 2 * X 1 2 3 + hf * Ui * U1 * h * h * Q 1 2 * X 2 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 3 1 2 + Ui * U1 * h * h * Q 1 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 1 3 3) * he

theorem dup_v02 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 0 2 2 0 = hf * e * h2 * Q 2 2 - hf * Ui * Ui * U1 * U1 + hf * Ui * U2 ∧
    dup hf PJ 0 2 2 1 = e * h1 * Q 2 3 + hf * e * h1 * X 1 2 2 ∧
    dup hf PJ 0 2 2 2 = hf * e * h1 * X 2 2 2 ∧
    dup hf PJ 0 2 2 3 = -e * h1 * Q 1 2 + hf * e * h1 * X 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc3 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h1 * Q 2 2 + hf * e * h2 * Q 2 2) * hU + (hf * e * U * Ui * h * h1 * h1 * Q 1 1 * Q 1 2 * Q 1 2 + e * U * Ui * h * h1 * h1 * Q 1 2 * Q 1 2 * Q 2 2 + e * U * Ui * h * h1 * h1 * Q 1 2 * Q 1 3 * Q 2 3 + hf * e * U * Ui * h * h1 * h1 * Q 2 2 * Q 2 2 * Q 2 2 + e * U * Ui * h * h1 * h1 * Q 2 2 * Q 2 3 * Q 2 3 + hf * e * U * Ui * h * h1 * h1 * Q 2 3 * Q 2 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h1 * Q 1 1 * Q 1 2 * Q 1 2 + e * Ui * U1 * h * h * h1 * Q 1 2 * Q 1 2 * Q 2 2 + e * Ui * U1 * h * h * h1 * Q 1 2 * Q 1 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h1 * Q 2 2 * Q 2 2 * Q 2 2 + e * Ui * U1 * h * h * h1 * Q 2 2 * Q 2 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h1 * Q 2 3 * Q 2 3 * Q 3 3 + hf * U * Ui * Ui * U1 * h * h1 * Q 1 2 * Q 1 2 + hf * U * Ui * Ui * U1 * h * h1 * Q 2 2 * Q 2 2 + hf * U * Ui * Ui * U1 * h * h1 * Q 2 3 * Q 2 3 - hf * U * Ui * h * h2 * Q 1 2 * Q 1 2 - hf * U * Ui * h * h2 * Q 2 2 * Q 2 2 - hf * U * Ui * h * h2 * Q 2 3 * Q 2 3 - hf * U * Ui * h1 * h1 * Q 1 2 * Q 1 2 - hf * U * Ui * h1 * h1 * Q 2 2 * Q 2 2 - hf * U * Ui * h1 * h1 * Q 2 3 * Q 2 3 + hf * Ui * Ui * U1 * U1 * h * h * Q 1 2 * Q 1 2 + hf * Ui * Ui * U1 * U1 * h * h * Q 2 2 * Q 2 2 + hf * Ui * Ui * U1 * U1 * h * h * Q 2 3 * Q 2 3 - Ui * U1 * h * h1 * Q 1 2 * Q 1 2 - Ui * U1 * h * h1 * Q 2 2 * Q 2 2 - Ui * U1 * h * h1 * Q 2 3 * Q 2 3 - hf * Ui * U2 * h * h * Q 1 2 * Q 1 2 - hf * Ui * U2 * h * h * Q 2 2 * Q 2 2 - hf * Ui * U2 * h * h * Q 2 3 * Q 2 3) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (e * h1 * Q 2 3 + hf * e * h1 * X 1 2 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 2 2 * Q 2 3 + e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * Q 3 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 2 2 - 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 1 - e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 1 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 1 2 2 - e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * Q 3 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 2 1 1 + e * Ui * U1 * h * h * h * Q 1 1 * Q 2 2 * Q 2 3 + e * Ui * U1 * h * h * h * Q 1 1 * Q 2 3 * Q 3 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * X 1 2 2 - 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 2 2 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 2 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 2 1 1 - e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 2 1 1 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 2 * X 1 2 2 - e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 2 1 3 - hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 3 1 2 + e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * X 1 2 2 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 2 1 3 - hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 3 1 2 - 2 * U * Ui * h * h1 * Q 1 1 * Q 2 3 + 2 * U * Ui * h * h1 * Q 1 2 * Q 1 3 - U * Ui * h * h1 * Q 1 2 * X 2 1 1 - U * Ui * h * h1 * Q 2 2 * X 1 2 2 - U * Ui * h * h1 * Q 2 3 * X 1 2 3 - U * Ui * h * h1 * Q 2 3 * X 2 1 3 + U * Ui * h * h1 * Q 2 3 * X 3 1 2 - Ui * U1 * h * h * Q 1 1 * Q 2 3 + Ui * U1 * h * h * Q 1 2 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 1 - hf * Ui * U1 * h * h * Q 2 2 * X 1 2 2 - hf * Ui * U1 * h * h * Q 2 3 * X 1 2 3 - hf * Ui * U1 * h * h * Q 2 3 * X 2 1 3 + hf * Ui * U1 * h * h * Q 2 3 * X 3 1 2) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h1 * X 2 2 2) * hU + (-2 * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 2 + 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 2 2 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 2 + 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * Q 3 3 - 2 * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 2 3 - hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 2 3 - hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 2 2 - 2 * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 1 2 2 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 2 1 2 + 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * X 2 2 2 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 2 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 3 2 2 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 1 2 2 + e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 2 1 2 + 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * Q 3 3 - 2 * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 1 2 2 + e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 2 1 2 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 2 * X 2 2 2 + e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 2 2 3 - hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 3 2 2 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * X 2 2 2 + e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 2 2 3 - hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 3 2 2 + U * Ui * h * h1 * Q 1 2 * X 1 2 2 - 2 * U * Ui * h * h1 * Q 1 2 * X 2 1 2 - U * Ui * h * h1 * Q 2 2 * X 2 2 2 - 2 * U * Ui * h * h1 * Q 2 3 * X 2 2 3 + U * Ui * h * h1 * Q 2 3 * X 3 2 2 + hf * Ui * U1 * h * h * Q 1 2 * X 1 2 2 - Ui * U1 * h * h * Q 1 2 * X 2 1 2 - hf * Ui * U1 * h * h * Q 2 2 * X 2 2 2 - Ui * U1 * h * h * Q 2 3 * X 2 2 3 + hf * Ui * U1 * h * h * Q 2 3 * X 3 2 2) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (-e * h1 * Q 1 2 + hf * e * h1 * X 3 2 2) * hU + (e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * Q 2 2 - e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * Q 3 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 3 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 3 3 - e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * Q 3 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * Q 2 3 + 2 * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 3 3 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * Q 2 2 - e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * Q 3 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 2 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * X 3 2 2 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 2 3 3 - e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * Q 3 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 2 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * Q 2 3 + 2 * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 2 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 2 * X 3 2 2 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 2 3 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * X 3 2 2 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 2 3 3 + 2 * U * Ui * h * h1 * Q 1 2 * Q 3 3 + U * Ui * h * h1 * Q 1 2 * X 1 2 3 - U * Ui * h * h1 * Q 1 2 * X 2 1 3 - U * Ui * h * h1 * Q 1 2 * X 3 1 2 - 2 * U * Ui * h * h1 * Q 1 3 * Q 2 3 - U * Ui * h * h1 * Q 2 2 * X 3 2 2 - U * Ui * h * h1 * Q 2 3 * X 2 3 3 + Ui * U1 * h * h * Q 1 2 * Q 3 3 + hf * Ui * U1 * h * h * Q 1 2 * X 1 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 3 1 2 - Ui * U1 * h * h * Q 1 3 * Q 2 3 - hf * Ui * U1 * h * h * Q 2 2 * X 3 2 2 - hf * Ui * U1 * h * h * Q 2 3 * X 2 3 3) * he

theorem dup_v03 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 0 3 3 0 = hf * e * h2 * Q 3 3 - hf * Ui * Ui * U1 * U1 + hf * Ui * U2 ∧
    dup hf PJ 0 3 3 1 = -e * h1 * Q 2 3 + hf * e * h1 * X 1 3 3 ∧
    dup hf PJ 0 3 3 2 = e * h1 * Q 1 3 + hf * e * h1 * X 2 3 3 ∧
    dup hf PJ 0 3 3 3 = hf * e * h1 * X 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc3 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h1 * Q 3 3 + hf * e * h2 * Q 3 3) * hU + (hf * e * U * Ui * h * h1 * h1 * Q 1 1 * Q 1 3 * Q 1 3 + e * U * Ui * h * h1 * h1 * Q 1 2 * Q 1 3 * Q 2 3 + e * U * Ui * h * h1 * h1 * Q 1 3 * Q 1 3 * Q 3 3 + hf * e * U * Ui * h * h1 * h1 * Q 2 2 * Q 2 3 * Q 2 3 + e * U * Ui * h * h1 * h1 * Q 2 3 * Q 2 3 * Q 3 3 + hf * e * U * Ui * h * h1 * h1 * Q 3 3 * Q 3 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h1 * Q 1 1 * Q 1 3 * Q 1 3 + e * Ui * U1 * h * h * h1 * Q 1 2 * Q 1 3 * Q 2 3 + e * Ui * U1 * h * h * h1 * Q 1 3 * Q 1 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h1 * Q 2 2 * Q 2 3 * Q 2 3 + e * Ui * U1 * h * h * h1 * Q 2 3 * Q 2 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h1 * Q 3 3 * Q 3 3 * Q 3 3 + hf * U * Ui * Ui * U1 * h * h1 * Q 1 3 * Q 1 3 + hf * U * Ui * Ui * U1 * h * h1 * Q 2 3 * Q 2 3 + hf * U * Ui * Ui * U1 * h * h1 * Q 3 3 * Q 3 3 - hf * U * Ui * h * h2 * Q 1 3 * Q 1 3 - hf * U * Ui * h * h2 * Q 2 3 * Q 2 3 - hf * U * Ui * h * h2 * Q 3 3 * Q 3 3 - hf * U * Ui * h1 * h1 * Q 1 3 * Q 1 3 - hf * U * Ui * h1 * h1 * Q 2 3 * Q 2 3 - hf * U * Ui * h1 * h1 * Q 3 3 * Q 3 3 + hf * Ui * Ui * U1 * U1 * h * h * Q 1 3 * Q 1 3 + hf * Ui * Ui * U1 * U1 * h * h * Q 2 3 * Q 2 3 + hf * Ui * Ui * U1 * U1 * h * h * Q 3 3 * Q 3 3 - Ui * U1 * h * h1 * Q 1 3 * Q 1 3 - Ui * U1 * h * h1 * Q 2 3 * Q 2 3 - Ui * U1 * h * h1 * Q 3 3 * Q 3 3 - hf * Ui * U2 * h * h * Q 1 3 * Q 1 3 - hf * Ui * U2 * h * h * Q 2 3 * Q 2 3 - hf * Ui * U2 * h * h * Q 3 3 * Q 3 3) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (-e * h1 * Q 2 3 + hf * e * h1 * X 1 3 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 1 - e * U * Ui * h * h * h1 * Q 1 1 * Q 2 2 * Q 2 3 - e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * Q 3 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 2 3 + 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 3 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 1 - e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 3 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 1 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * Q 3 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 1 2 3 - hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * Q 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 1 3 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 1 2 3 - hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 1 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 3 1 1 - e * Ui * U1 * h * h * h * Q 1 1 * Q 2 2 * Q 2 3 - e * Ui * U1 * h * h * h * Q 1 1 * Q 2 3 * Q 3 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 2 3 + 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 1 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 3 1 1 - e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * X 1 3 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 3 1 1 + e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * Q 3 3 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 1 2 3 - hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * Q 2 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * X 1 3 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 1 2 3 - hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 3 3 * Q 3 3 * X 1 3 3 + 2 * U * Ui * h * h1 * Q 1 1 * Q 2 3 - 2 * U * Ui * h * h1 * Q 1 2 * Q 1 3 - U * Ui * h * h1 * Q 1 3 * X 3 1 1 - U * Ui * h * h1 * Q 2 3 * X 1 2 3 + U * Ui * h * h1 * Q 2 3 * X 2 1 3 - U * Ui * h * h1 * Q 2 3 * X 3 1 2 - U * Ui * h * h1 * Q 3 3 * X 1 3 3 + Ui * U1 * h * h * Q 1 1 * Q 2 3 - Ui * U1 * h * h * Q 1 2 * Q 1 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 1 - hf * Ui * U1 * h * h * Q 2 3 * X 1 2 3 + hf * Ui * U1 * h * h * Q 2 3 * X 2 1 3 - hf * Ui * U1 * h * h * Q 2 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 3 3 * X 1 3 3) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (e * h1 * Q 1 3 + hf * e * h1 * X 2 3 3) * hU + (e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * Q 2 2 - e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * Q 3 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * Q 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * Q 3 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * Q 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 2 3 3 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * Q 3 3 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 2 3 3 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * Q 2 2 - e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * Q 3 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 3 1 2 - e * Ui * U1 * h * h * h * Q 1 2 * Q 1 2 * Q 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 3 2 2 - 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * Q 3 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 3 1 2 + e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * Q 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * X 2 3 3 + e * Ui * U1 * h * h * h * Q 1 3 * Q 2 2 * Q 3 3 + e * Ui * U1 * h * h * h * Q 1 3 * Q 2 3 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 1 2 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 2 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 3 1 2 + hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 3 2 2 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * X 2 3 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 3 2 2 + hf * e * Ui * U1 * h * h * h * Q 3 3 * Q 3 3 * X 2 3 3 + 2 * U * Ui * h * h1 * Q 1 2 * Q 2 3 - 2 * U * Ui * h * h1 * Q 1 3 * Q 2 2 + U * Ui * h * h1 * Q 1 3 * X 1 2 3 - U * Ui * h * h1 * Q 1 3 * X 2 1 3 - U * Ui * h * h1 * Q 1 3 * X 3 1 2 - U * Ui * h * h1 * Q 2 3 * X 3 2 2 - U * Ui * h * h1 * Q 3 3 * X 2 3 3 + Ui * U1 * h * h * Q 1 2 * Q 2 3 - Ui * U1 * h * h * Q 1 3 * Q 2 2 + hf * Ui * U1 * h * h * Q 1 3 * X 1 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 2 1 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 2 3 * X 3 2 2 - hf * Ui * U1 * h * h * Q 3 3 * X 2 3 3) * he
  · frame_calc3 s hU he hh <;>
      linear_combination (hf * e * h1 * X 3 3 3) * hU + (2 * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 3 3 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 3 - 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * Q 1 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 3 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 2 3 + 2 * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 3 3 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 3 3 - 2 * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * Q 2 3 - hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 3 3 + e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 3 3 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 3 3 + e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 3 3 3 + 2 * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 1 3 3 + e * Ui * U1 * h * h * h * Q 1 1 * Q 1 3 * X 3 1 3 - 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * Q 1 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 2 3 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 1 3 * X 3 2 3 + 2 * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 1 3 3 + e * Ui * U1 * h * h * h * Q 1 2 * Q 2 3 * X 3 1 3 + hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 1 3 * X 3 3 3 - 2 * e * Ui * U1 * h * h * h * Q 1 3 * Q 2 2 * Q 2 3 - hf * e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 1 3 3 + e * Ui * U1 * h * h * h * Q 1 3 * Q 3 3 * X 3 1 3 - hf * e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 2 3 3 + e * Ui * U1 * h * h * h * Q 2 2 * Q 2 3 * X 3 2 3 + hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 2 3 * X 3 3 3 - hf * e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 2 3 3 + e * Ui * U1 * h * h * h * Q 2 3 * Q 3 3 * X 3 2 3 + hf * e * Ui * U1 * h * h * h * Q 3 3 * Q 3 3 * X 3 3 3 + U * Ui * h * h1 * Q 1 3 * X 1 3 3 - 2 * U * Ui * h * h1 * Q 1 3 * X 3 1 3 + U * Ui * h * h1 * Q 2 3 * X 2 3 3 - 2 * U * Ui * h * h1 * Q 2 3 * X 3 2 3 - U * Ui * h * h1 * Q 3 3 * X 3 3 3 + hf * Ui * U1 * h * h * Q 1 3 * X 1 3 3 - Ui * U1 * h * h * Q 1 3 * X 3 1 3 + hf * Ui * U1 * h * h * Q 2 3 * X 2 3 3 - Ui * U1 * h * h * Q 2 3 * X 3 2 3 - hf * Ui * U1 * h * h * Q 3 3 * X 3 3 3) * he

/-- 表の値を代入する（計算用） -/
local macro "frame_calc4" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [dup, pj, Fin.sum_univ_four, (dlow_v100 $s $hU $he $hh), (dlow_v101 $s $hU $he $hh), 
    (dlow_v102 $s $hU $he $hh), (dlow_v103 $s $hU $he $hh), (dlow_v110 $s $hU $he $hh), 
    (dlow_v111 $s $hU $he $hh), (dlow_v112 $s $hU $he $hh), (dlow_v113 $s $hU $he $hh), 
    (dlow_v120 $s $hU $he $hh), (dlow_v121 $s $hU $he $hh), (dlow_v122 $s $hU $he $hh), 
    (dlow_v123 $s $hU $he $hh), (dlow_v130 $s $hU $he $hh), (dlow_v131 $s $hU $he $hh), 
    (dlow_v132 $s $hU $he $hh), (dlow_v133 $s $hU $he $hh), (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), 
    (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), 
    (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), 
    (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), 
    (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), 
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub])

theorem dup_v10 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 1 0 0 0 = 0 ∧
    dup hf PJ 1 0 0 1 = 0 ∧
    dup hf PJ 1 0 0 2 = 0 ∧
    dup hf PJ 1 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc4 s hU he hh <;>
      ring
  · frame_calc4 s hU he hh <;>
      ring
  · frame_calc4 s hU he hh <;>
      ring
  · frame_calc4 s hU he hh <;>
      ring

theorem dup_v11 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 1 1 0 0 = 0 ∧
    dup hf PJ 1 1 0 1 = hf * e * h1 * X 1 1 1 ∧
    dup hf PJ 1 1 0 2 = hf * e * h1 * X 1 1 2 ∧
    dup hf PJ 1 1 0 3 = hf * e * h1 * X 1 1 3 ∧
    dup hf PJ 1 1 1 0 = hf * e * h1 * X 1 1 1 ∧
    dup hf PJ 1 1 1 1 = hf * e * h * Y 1 1 1 1 ∧
    dup hf PJ 1 1 1 2 = -e * h * X 1 1 3 + hf * e * h * Y 1 2 1 1 ∧
    dup hf PJ 1 1 1 3 = e * h * X 1 1 2 + hf * e * h * Y 1 3 1 1 ∧
    dup hf PJ 1 1 2 0 = hf * e * h1 * X 1 1 2 ∧
    dup hf PJ 1 1 2 1 = -e * h * X 1 1 3 + hf * e * h * Y 1 2 1 1 ∧
    dup hf PJ 1 1 2 2 = -2 * e * h * X 1 2 3 - hf * e * h * Y 1 1 2 2 + e * h * Y 1 2 1 2 ∧
    dup hf PJ 1 1 2 3 = e * h * X 1 2 2 - e * h * X 1 3 3 - hf * e * h * Y 1 1 2 3 + hf * e * h * Y 1 2 1 3 + hf * e * h * Y 1 3 1 2 ∧
    dup hf PJ 1 1 3 0 = hf * e * h1 * X 1 1 3 ∧
    dup hf PJ 1 1 3 1 = e * h * X 1 1 2 + hf * e * h * Y 1 3 1 1 ∧
    dup hf PJ 1 1 3 2 = e * h * X 1 2 2 - e * h * X 1 3 3 - hf * e * h * Y 1 1 2 3 + hf * e * h * Y 1 2 1 3 + hf * e * h * Y 1 3 1 2 ∧
    dup hf PJ 1 1 3 3 = 2 * e * h * X 1 2 3 - hf * e * h * Y 1 1 3 3 + e * h * Y 1 3 1 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · frame_calc4 s hU he hh <;>
      ring
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 1 1 + hf * e * h1 * X 1 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 1 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 1 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 1 3 - U * Ui * h * h1 * Q 1 1 * X 1 1 1 - U * Ui * h * h1 * Q 1 2 * X 1 1 2 - U * Ui * h * h1 * Q 1 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 1 - hf * Ui * U1 * h * h * Q 1 2 * X 1 1 2 - hf * Ui * U1 * h * h * Q 1 3 * X 1 1 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 1 2 + hf * e * h1 * X 1 1 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 2 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 1 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h1 * Q 1 1 * X 1 1 2 - hf * U * Ui * h * h1 * Q 1 2 * X 1 1 1 - hf * U * Ui * h * h1 * Q 1 2 * X 1 2 2 - hf * U * Ui * h * h1 * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h1 * Q 2 2 * X 1 1 2 - hf * U * Ui * h * h1 * Q 2 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 2 - hf * Ui * U1 * h * h * Q 1 2 * X 1 2 2 - hf * Ui * U1 * h * h * Q 1 3 * X 1 2 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 1 3 + hf * e * h1 * X 1 1 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 3 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 1 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 3 3 - hf * U * Ui * h * h1 * Q 1 1 * X 1 1 3 - hf * U * Ui * h * h1 * Q 1 2 * X 1 2 3 - hf * U * Ui * h * h1 * Q 1 3 * X 1 1 1 - hf * U * Ui * h * h1 * Q 1 3 * X 1 3 3 - hf * U * Ui * h * h1 * Q 2 3 * X 1 1 2 - hf * U * Ui * h * h1 * Q 3 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 1 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 1 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 1 1 + hf * e * h1 * X 1 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 1 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 1 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 1 3 - U * Ui * h * h1 * Q 1 1 * X 1 1 1 - U * Ui * h * h1 * Q 1 2 * X 1 1 2 - U * Ui * h * h1 * Q 1 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 1 - hf * Ui * U1 * h * h * Q 1 2 * X 1 1 2 - hf * Ui * U1 * h * h * Q 1 3 * X 1 1 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (hf * e * h * Y 1 1 1 1) * hU + (-2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 3 + 2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 1 1 1 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 3 1 1 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 2 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 2 2 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 3 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 1 1 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 1 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 1 1 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 1 1 - hf * U * Ui * h * h * Q 1 1 * Y 1 1 1 1 - U * Ui * h * h * Q 1 2 * Y 1 1 1 2 + hf * U * Ui * h * h * Q 1 2 * Y 1 2 1 1 - U * Ui * h * h * Q 1 3 * Y 1 1 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 1 3 1 1 - hf * U * Ui * h * h * X 1 1 1 * X 1 1 1 - U * Ui * h * h * X 1 1 2 * X 1 1 2 + hf * U * Ui * h * h * X 1 1 2 * X 2 1 1 - U * Ui * h * h * X 1 1 3 * X 1 1 3 + hf * U * Ui * h * h * X 1 1 3 * X 3 1 1) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-e * h * X 1 1 3 + hf * e * h * Y 1 2 1 1) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 1 + e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 3 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 1 3 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 1 2 - hf * U * Ui * h * h * Q 1 1 * Y 1 2 1 1 - U * Ui * h * h * Q 1 2 * X 1 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 1 2 2 + U * Ui * h * h * Q 1 3 * X 1 2 2 - hf * U * Ui * h * h * Q 1 3 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 2 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 1 3 1 2 + U * Ui * h * h * Q 2 2 * X 1 1 3 - U * Ui * h * h * Q 2 3 * X 1 1 2 - hf * U * Ui * h * h * X 1 1 1 * X 2 1 1 - hf * U * Ui * h * h * X 1 1 2 * X 1 2 2 - hf * U * Ui * h * h * X 1 1 3 * X 1 2 3 - hf * U * Ui * h * h * X 1 1 3 * X 2 1 3 + hf * U * Ui * h * h * X 1 1 3 * X 3 1 2) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (e * h * X 1 1 2 + hf * e * h * Y 1 3 1 1) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 1 - e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 1 3 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 1 3 3 - hf * U * Ui * h * h * Q 1 1 * Y 1 3 1 1 - U * Ui * h * h * Q 1 2 * X 1 3 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 1 2 3 + hf * U * Ui * h * h * Q 1 2 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 3 1 2 + U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 1 3 3 + U * Ui * h * h * Q 2 3 * X 1 1 3 - U * Ui * h * h * Q 3 3 * X 1 1 2 - hf * U * Ui * h * h * X 1 1 1 * X 3 1 1 - hf * U * Ui * h * h * X 1 1 2 * X 1 2 3 + hf * U * Ui * h * h * X 1 1 2 * X 2 1 3 - hf * U * Ui * h * h * X 1 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 1 1 3 * X 1 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 1 2 + hf * e * h1 * X 1 1 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 1 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 2 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 1 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h1 * Q 1 1 * X 1 1 2 - hf * U * Ui * h * h1 * Q 1 2 * X 1 1 1 - hf * U * Ui * h * h1 * Q 1 2 * X 1 2 2 - hf * U * Ui * h * h1 * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h1 * Q 2 2 * X 1 1 2 - hf * U * Ui * h * h1 * Q 2 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 2 - hf * Ui * U1 * h * h * Q 1 2 * X 1 2 2 - hf * Ui * U1 * h * h * Q 1 3 * X 1 2 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-e * h * X 1 1 3 + hf * e * h * Y 1 2 1 1) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 1 + e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 3 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 1 3 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 1 2 - hf * U * Ui * h * h * Q 1 1 * Y 1 2 1 1 - U * Ui * h * h * Q 1 2 * X 1 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 1 2 2 + U * Ui * h * h * Q 1 3 * X 1 2 2 - hf * U * Ui * h * h * Q 1 3 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 2 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 1 3 1 2 + U * Ui * h * h * Q 2 2 * X 1 1 3 - U * Ui * h * h * Q 2 3 * X 1 1 2 - hf * U * Ui * h * h * X 1 1 1 * X 2 1 1 - hf * U * Ui * h * h * X 1 1 2 * X 1 2 2 - hf * U * Ui * h * h * X 1 1 3 * X 1 2 3 - hf * U * Ui * h * h * X 1 1 3 * X 2 1 3 + hf * U * Ui * h * h * X 1 1 3 * X 3 1 2) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-2 * e * h * X 1 2 3 - hf * e * h * Y 1 1 2 2 + e * h * Y 1 2 1 2) * hU + (2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 3 - 2 * e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 1 1 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 3 2 2 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 2 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 3 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 2 2 + e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 2 2 + 2 * U * Ui * h * h * Q 1 1 * X 1 2 3 + hf * U * Ui * h * h * Q 1 1 * Y 1 1 2 2 - U * Ui * h * h * Q 1 1 * Y 1 2 1 2 - 2 * U * Ui * h * h * Q 1 2 * X 1 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 2 2 2 - 2 * U * Ui * h * h * Q 1 3 * X 1 1 2 - U * Ui * h * h * Q 1 3 * Y 1 2 2 3 + hf * U * Ui * h * h * Q 1 3 * Y 1 3 2 2 + 2 * U * Ui * h * h * Q 2 3 * X 1 1 1 + hf * U * Ui * h * h * X 1 1 1 * X 1 2 2 - U * Ui * h * h * X 1 1 1 * X 2 1 2 - hf * U * Ui * h * h * X 1 1 2 * X 2 2 2 - U * Ui * h * h * X 1 1 3 * X 2 2 3 + hf * U * Ui * h * h * X 1 1 3 * X 3 2 2) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (e * h * X 1 2 2 - e * h * X 1 3 3 - hf * e * h * Y 1 1 2 3 + hf * e * h * Y 1 2 1 3 + hf * e * h * Y 1 3 1 2) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 1 1 1 - e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 1 1 1 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 3 3 - U * Ui * h * h * Q 1 1 * X 1 2 2 + U * Ui * h * h * Q 1 1 * X 1 3 3 + hf * U * Ui * h * h * Q 1 1 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 1 1 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 1 1 * Y 1 3 1 2 + 2 * U * Ui * h * h * Q 1 2 * X 1 1 2 - hf * U * Ui * h * h * Q 1 2 * Y 1 3 2 2 - 2 * U * Ui * h * h * Q 1 3 * X 1 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 2 3 3 - U * Ui * h * h * Q 2 2 * X 1 1 1 + U * Ui * h * h * Q 3 3 * X 1 1 1 + hf * U * Ui * h * h * X 1 1 1 * X 1 2 3 - hf * U * Ui * h * h * X 1 1 1 * X 2 1 3 - hf * U * Ui * h * h * X 1 1 1 * X 3 1 2 - hf * U * Ui * h * h * X 1 1 2 * X 3 2 2 - hf * U * Ui * h * h * X 1 1 3 * X 2 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 1 3 + hf * e * h1 * X 1 1 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 1 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 3 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 1 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 1 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 3 3 - hf * U * Ui * h * h1 * Q 1 1 * X 1 1 3 - hf * U * Ui * h * h1 * Q 1 2 * X 1 2 3 - hf * U * Ui * h * h1 * Q 1 3 * X 1 1 1 - hf * U * Ui * h * h1 * Q 1 3 * X 1 3 3 - hf * U * Ui * h * h1 * Q 2 3 * X 1 1 2 - hf * U * Ui * h * h1 * Q 3 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 1 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 1 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 1 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (e * h * X 1 1 2 + hf * e * h * Y 1 3 1 1) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 1 - e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 1 3 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 1 3 3 - hf * U * Ui * h * h * Q 1 1 * Y 1 3 1 1 - U * Ui * h * h * Q 1 2 * X 1 3 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 1 2 3 + hf * U * Ui * h * h * Q 1 2 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 3 1 2 + U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 1 3 3 + U * Ui * h * h * Q 2 3 * X 1 1 3 - U * Ui * h * h * Q 3 3 * X 1 1 2 - hf * U * Ui * h * h * X 1 1 1 * X 3 1 1 - hf * U * Ui * h * h * X 1 1 2 * X 1 2 3 + hf * U * Ui * h * h * X 1 1 2 * X 2 1 3 - hf * U * Ui * h * h * X 1 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 1 1 3 * X 1 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (e * h * X 1 2 2 - e * h * X 1 3 3 - hf * e * h * Y 1 1 2 3 + hf * e * h * Y 1 2 1 3 + hf * e * h * Y 1 3 1 2) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 1 1 1 - e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 1 1 1 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 3 3 - U * Ui * h * h * Q 1 1 * X 1 2 2 + U * Ui * h * h * Q 1 1 * X 1 3 3 + hf * U * Ui * h * h * Q 1 1 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 1 1 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 1 1 * Y 1 3 1 2 + 2 * U * Ui * h * h * Q 1 2 * X 1 1 2 - hf * U * Ui * h * h * Q 1 2 * Y 1 3 2 2 - 2 * U * Ui * h * h * Q 1 3 * X 1 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 2 3 3 - U * Ui * h * h * Q 2 2 * X 1 1 1 + U * Ui * h * h * Q 3 3 * X 1 1 1 + hf * U * Ui * h * h * X 1 1 1 * X 1 2 3 - hf * U * Ui * h * h * X 1 1 1 * X 2 1 3 - hf * U * Ui * h * h * X 1 1 1 * X 3 1 2 - hf * U * Ui * h * h * X 1 1 2 * X 3 2 2 - hf * U * Ui * h * h * X 1 1 3 * X 2 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (2 * e * h * X 1 2 3 - hf * e * h * Y 1 1 3 3 + e * h * Y 1 3 1 3) * hU + (-2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 2 + 2 * e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 1 1 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 3 3 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 2 2 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 3 3 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 2 3 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 3 3 - 2 * U * Ui * h * h * Q 1 1 * X 1 2 3 + hf * U * Ui * h * h * Q 1 1 * Y 1 1 3 3 - U * Ui * h * h * Q 1 1 * Y 1 3 1 3 + 2 * U * Ui * h * h * Q 1 2 * X 1 1 3 + hf * U * Ui * h * h * Q 1 2 * Y 1 2 3 3 - U * Ui * h * h * Q 1 2 * Y 1 3 2 3 + 2 * U * Ui * h * h * Q 1 3 * X 1 1 2 - hf * U * Ui * h * h * Q 1 3 * Y 1 3 3 3 - 2 * U * Ui * h * h * Q 2 3 * X 1 1 1 + hf * U * Ui * h * h * X 1 1 1 * X 1 3 3 - U * Ui * h * h * X 1 1 1 * X 3 1 3 + hf * U * Ui * h * h * X 1 1 2 * X 2 3 3 - U * Ui * h * h * X 1 1 2 * X 3 2 3 - hf * U * Ui * h * h * X 1 1 3 * X 3 3 3) * he

theorem dup_v12 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 1 2 2 0 = hf * e * h1 * X 1 2 2 ∧
    dup hf PJ 1 2 2 1 = e * h * X 1 2 3 + hf * e * h * Y 1 1 2 2 ∧
    dup hf PJ 1 2 2 2 = hf * e * h * Y 1 2 2 2 ∧
    dup hf PJ 1 2 2 3 = -e * h * X 1 1 2 + hf * e * h * Y 1 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 2 2 + hf * e * h1 * X 1 2 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 1 1 1 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 1 1 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 1 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 1 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 1 2 3 - U * Ui * h * h1 * Q 1 2 * X 1 1 2 - U * Ui * h * h1 * Q 2 2 * X 1 2 2 - U * Ui * h * h1 * Q 2 3 * X 1 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 1 1 2 - hf * Ui * U1 * h * h * Q 2 2 * X 1 2 2 - hf * Ui * U1 * h * h * Q 2 3 * X 1 2 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (e * h * X 1 2 3 + hf * e * h * Y 1 1 2 2) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 3 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 1 2 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 1 2 2 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 1 3 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 1 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 1 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 3 1 2 - U * Ui * h * h * Q 1 1 * X 1 2 3 + U * Ui * h * h * Q 1 2 * X 1 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 2 1 1 + U * Ui * h * h * Q 1 3 * X 1 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 1 1 2 2 - U * Ui * h * h * Q 2 3 * X 1 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 1 2 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 1 3 1 2 - hf * U * Ui * h * h * X 1 1 2 * X 2 1 1 - hf * U * Ui * h * h * X 1 2 2 * X 1 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 1 2 3 - hf * U * Ui * h * h * X 1 2 3 * X 2 1 3 + hf * U * Ui * h * h * X 1 2 3 * X 3 1 2) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (hf * e * h * Y 1 2 2 2) * hU + (2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 1 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 2 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 1 1 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 3 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 1 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 1 2 2 + e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 1 2 2 + e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 2 2 + e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 3 2 2 + hf * U * Ui * h * h * Q 1 2 * Y 1 1 2 2 - U * Ui * h * h * Q 1 2 * Y 1 2 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 1 2 2 2 - U * Ui * h * h * Q 2 3 * Y 1 2 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 1 3 2 2 + hf * U * Ui * h * h * X 1 1 2 * X 1 2 2 - U * Ui * h * h * X 1 1 2 * X 2 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 2 2 2 - U * Ui * h * h * X 1 2 3 * X 2 2 3 + hf * U * Ui * h * h * X 1 2 3 * X 3 2 2) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-e * h * X 1 1 2 + hf * e * h * Y 1 3 2 2) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 1 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 2 3 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 1 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 3 3 + U * Ui * h * h * Q 1 2 * X 1 3 3 + hf * U * Ui * h * h * Q 1 2 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 1 3 1 2 - U * Ui * h * h * Q 1 3 * X 1 2 3 - hf * U * Ui * h * h * Q 2 2 * Y 1 3 2 2 - U * Ui * h * h * Q 2 3 * X 1 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 1 2 3 3 + U * Ui * h * h * Q 3 3 * X 1 1 2 + hf * U * Ui * h * h * X 1 1 2 * X 1 2 3 - hf * U * Ui * h * h * X 1 1 2 * X 2 1 3 - hf * U * Ui * h * h * X 1 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 3 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 3 3) * he

theorem dup_v13 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 1 3 3 0 = hf * e * h1 * X 1 3 3 ∧
    dup hf PJ 1 3 3 1 = -e * h * X 1 2 3 + hf * e * h * Y 1 1 3 3 ∧
    dup hf PJ 1 3 3 2 = e * h * X 1 1 3 + hf * e * h * Y 1 2 3 3 ∧
    dup hf PJ 1 3 3 3 = hf * e * h * Y 1 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc4 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 1 3 3 + hf * e * h1 * X 1 3 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 1 1 1 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 1 1 2 + e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 1 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 1 2 2 + e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 1 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 1 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 1 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 1 3 3 - U * Ui * h * h1 * Q 1 3 * X 1 1 3 - U * Ui * h * h1 * Q 2 3 * X 1 2 3 - U * Ui * h * h1 * Q 3 3 * X 1 3 3 - hf * Ui * U1 * h * h * Q 1 3 * X 1 1 3 - hf * Ui * U1 * h * h * Q 2 3 * X 1 2 3 - hf * Ui * U1 * h * h * Q 3 3 * X 1 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (-e * h * X 1 2 3 + hf * e * h * Y 1 1 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 1 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 1 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 1 3 3 - e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 1 2 3 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 1 2 2 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 1 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 1 3 3 + U * Ui * h * h * Q 1 1 * X 1 2 3 - U * Ui * h * h * Q 1 2 * X 1 1 3 - U * Ui * h * h * Q 1 3 * X 1 1 2 - hf * U * Ui * h * h * Q 1 3 * Y 1 3 1 1 + U * Ui * h * h * Q 2 3 * X 1 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 1 1 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 1 3 1 2 - hf * U * Ui * h * h * Q 3 3 * Y 1 1 3 3 - hf * U * Ui * h * h * X 1 1 3 * X 3 1 1 - hf * U * Ui * h * h * X 1 2 3 * X 1 2 3 + hf * U * Ui * h * h * X 1 2 3 * X 2 1 3 - hf * U * Ui * h * h * X 1 2 3 * X 3 1 2 - hf * U * Ui * h * h * X 1 3 3 * X 1 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (e * h * X 1 1 3 + hf * e * h * Y 1 2 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 1 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 1 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 1 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 1 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 2 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 1 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 1 1 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 1 1 2 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 1 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 2 3 3 + U * Ui * h * h * Q 1 2 * X 1 2 3 - U * Ui * h * h * Q 1 3 * X 1 2 2 + hf * U * Ui * h * h * Q 1 3 * Y 1 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 2 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 1 3 1 2 - U * Ui * h * h * Q 2 2 * X 1 1 3 + U * Ui * h * h * Q 2 3 * X 1 1 2 - hf * U * Ui * h * h * Q 2 3 * Y 1 3 2 2 - hf * U * Ui * h * h * Q 3 3 * Y 1 2 3 3 + hf * U * Ui * h * h * X 1 1 3 * X 1 2 3 - hf * U * Ui * h * h * X 1 1 3 * X 2 1 3 - hf * U * Ui * h * h * X 1 1 3 * X 3 1 2 - hf * U * Ui * h * h * X 1 2 3 * X 3 2 2 - hf * U * Ui * h * h * X 1 3 3 * X 2 3 3) * he
  · frame_calc4 s hU he hh <;>
      linear_combination (hf * e * h * Y 1 3 3 3) * hU + (-2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 1 1 2 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 1 1 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 1 2 2 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 1 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 1 3 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 3 3 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 1 1 2 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 1 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 1 3 3 + e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 1 3 3 + e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 3 3 3 + hf * U * Ui * h * h * Q 1 3 * Y 1 1 3 3 - U * Ui * h * h * Q 1 3 * Y 1 3 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 1 2 3 3 - U * Ui * h * h * Q 2 3 * Y 1 3 2 3 - hf * U * Ui * h * h * Q 3 3 * Y 1 3 3 3 + hf * U * Ui * h * h * X 1 1 3 * X 1 3 3 - U * Ui * h * h * X 1 1 3 * X 3 1 3 + hf * U * Ui * h * h * X 1 2 3 * X 2 3 3 - U * Ui * h * h * X 1 2 3 * X 3 2 3 - hf * U * Ui * h * h * X 1 3 3 * X 3 3 3) * he

/-- 表の値を代入する（計算用） -/
local macro "frame_calc5" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [dup, pj, Fin.sum_univ_four, (dlow_v200 $s $hU $he $hh), (dlow_v201 $s $hU $he $hh), 
    (dlow_v202 $s $hU $he $hh), (dlow_v203 $s $hU $he $hh), (dlow_v210 $s $hU $he $hh), 
    (dlow_v211 $s $hU $he $hh), (dlow_v212 $s $hU $he $hh), (dlow_v213 $s $hU $he $hh), 
    (dlow_v220 $s $hU $he $hh), (dlow_v221 $s $hU $he $hh), (dlow_v222 $s $hU $he $hh), 
    (dlow_v223 $s $hU $he $hh), (dlow_v230 $s $hU $he $hh), (dlow_v231 $s $hU $he $hh), 
    (dlow_v232 $s $hU $he $hh), (dlow_v233 $s $hU $he $hh), (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), 
    (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), 
    (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), 
    (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), 
    (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), 
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub])

theorem dup_v20 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 2 0 0 0 = 0 ∧
    dup hf PJ 2 0 0 1 = 0 ∧
    dup hf PJ 2 0 0 2 = 0 ∧
    dup hf PJ 2 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc5 s hU he hh <;>
      ring
  · frame_calc5 s hU he hh <;>
      ring
  · frame_calc5 s hU he hh <;>
      ring
  · frame_calc5 s hU he hh <;>
      ring

theorem dup_v21 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 2 1 1 0 = hf * e * h1 * X 2 1 1 ∧
    dup hf PJ 2 1 1 1 = hf * e * h * Y 2 1 1 1 ∧
    dup hf PJ 2 1 1 2 = -e * h * X 2 1 3 + hf * e * h * Y 2 2 1 1 ∧
    dup hf PJ 2 1 1 3 = e * h * X 2 1 2 + hf * e * h * Y 2 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 1 1 + hf * e * h1 * X 2 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 2 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 2 1 3 - U * Ui * h * h1 * Q 1 1 * X 2 1 1 - U * Ui * h * h1 * Q 1 2 * X 2 1 2 - U * Ui * h * h1 * Q 1 3 * X 2 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 2 1 1 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 2 - hf * Ui * U1 * h * h * Q 1 3 * X 2 1 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (hf * e * h * Y 2 1 1 1) * hU + (-2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 1 3 + 2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 1 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 3 * X 3 1 1 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 2 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 2 2 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 2 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 2 3 * X 3 1 1 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 3 3 * X 3 1 1 - hf * U * Ui * h * h * Q 1 1 * Y 2 1 1 1 - U * Ui * h * h * Q 1 2 * Y 2 1 1 2 + hf * U * Ui * h * h * Q 1 2 * Y 2 2 1 1 - U * Ui * h * h * Q 1 3 * Y 2 1 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 2 3 1 1 - hf * U * Ui * h * h * X 1 1 1 * X 2 1 1 - U * Ui * h * h * X 1 1 2 * X 2 1 2 - U * Ui * h * h * X 1 1 3 * X 2 1 3 + hf * U * Ui * h * h * X 2 1 1 * X 2 1 2 + hf * U * Ui * h * h * X 2 1 3 * X 3 1 1) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-e * h * X 2 1 3 + hf * e * h * Y 2 2 1 1) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 1 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 2 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 3 3 * X 3 1 2 - hf * U * Ui * h * h * Q 1 1 * Y 2 2 1 1 - U * Ui * h * h * Q 1 2 * X 2 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 1 2 2 + U * Ui * h * h * Q 1 3 * X 2 2 2 - hf * U * Ui * h * h * Q 1 3 * Y 2 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 2 2 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 2 3 1 2 + U * Ui * h * h * Q 2 2 * X 2 1 3 - U * Ui * h * h * Q 2 3 * X 2 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 2 1 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 1 * X 2 1 1 - hf * U * Ui * h * h * X 2 1 3 * X 2 1 3 + hf * U * Ui * h * h * X 2 1 3 * X 3 1 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (e * h * X 2 1 2 + hf * e * h * Y 2 3 1 1) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 1 1 - e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 2 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 1 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 2 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 2 3 * X 3 1 2 - hf * U * Ui * h * h * Q 1 1 * Y 2 3 1 1 - U * Ui * h * h * Q 1 2 * X 2 3 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 1 2 3 + hf * U * Ui * h * h * Q 1 2 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 3 1 2 + U * Ui * h * h * Q 1 3 * X 2 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 2 1 3 3 + U * Ui * h * h * Q 2 3 * X 2 1 3 - U * Ui * h * h * Q 3 3 * X 2 1 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 1 2 - hf * U * Ui * h * h * X 1 3 3 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 1 * X 3 1 1 + hf * U * Ui * h * h * X 2 1 2 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 2 * X 3 1 2) * he

theorem dup_v22 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 2 2 0 0 = 0 ∧
    dup hf PJ 2 2 0 1 = hf * e * h1 * X 2 1 2 ∧
    dup hf PJ 2 2 0 2 = hf * e * h1 * X 2 2 2 ∧
    dup hf PJ 2 2 0 3 = hf * e * h1 * X 2 2 3 ∧
    dup hf PJ 2 2 1 0 = hf * e * h1 * X 2 1 2 ∧
    dup hf PJ 2 2 1 1 = 2 * e * h * X 2 1 3 + e * h * Y 2 1 1 2 - hf * e * h * Y 2 2 1 1 ∧
    dup hf PJ 2 2 1 2 = e * h * X 2 2 3 + hf * e * h * Y 2 1 2 2 ∧
    dup hf PJ 2 2 1 3 = -e * h * X 2 1 1 + e * h * X 2 3 3 + hf * e * h * Y 2 1 2 3 - hf * e * h * Y 2 2 1 3 + hf * e * h * Y 2 3 1 2 ∧
    dup hf PJ 2 2 2 0 = hf * e * h1 * X 2 2 2 ∧
    dup hf PJ 2 2 2 1 = e * h * X 2 2 3 + hf * e * h * Y 2 1 2 2 ∧
    dup hf PJ 2 2 2 2 = hf * e * h * Y 2 2 2 2 ∧
    dup hf PJ 2 2 2 3 = -e * h * X 2 1 2 + hf * e * h * Y 2 3 2 2 ∧
    dup hf PJ 2 2 3 0 = hf * e * h1 * X 2 2 3 ∧
    dup hf PJ 2 2 3 1 = -e * h * X 2 1 1 + e * h * X 2 3 3 + hf * e * h * Y 2 1 2 3 - hf * e * h * Y 2 2 1 3 + hf * e * h * Y 2 3 1 2 ∧
    dup hf PJ 2 2 3 2 = -e * h * X 2 1 2 + hf * e * h * Y 2 3 2 2 ∧
    dup hf PJ 2 2 3 3 = -2 * e * h * X 2 1 3 - hf * e * h * Y 2 2 3 3 + e * h * Y 2 3 2 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · frame_calc5 s hU he hh <;>
      ring
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 1 2 + hf * e * h1 * X 2 1 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 2 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 1 3 - hf * U * Ui * h * h1 * Q 1 1 * X 2 1 2 - hf * U * Ui * h * h1 * Q 1 2 * X 2 1 1 - hf * U * Ui * h * h1 * Q 1 2 * X 2 2 2 - hf * U * Ui * h * h1 * Q 1 3 * X 2 2 3 - hf * U * Ui * h * h1 * Q 2 2 * X 2 1 2 - hf * U * Ui * h * h1 * Q 2 3 * X 2 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 1 - hf * Ui * U1 * h * h * Q 2 2 * X 2 1 2 - hf * Ui * U1 * h * h * Q 2 3 * X 2 1 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 2 2 + hf * e * h1 * X 2 2 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 2 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 2 3 - U * Ui * h * h1 * Q 1 2 * X 2 1 2 - U * Ui * h * h1 * Q 2 2 * X 2 2 2 - U * Ui * h * h1 * Q 2 3 * X 2 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 2 - hf * Ui * U1 * h * h * Q 2 2 * X 2 2 2 - hf * Ui * U1 * h * h * Q 2 3 * X 2 2 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 2 3 + hf * e * h1 * X 2 2 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 2 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 3 3 - hf * U * Ui * h * h1 * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h1 * Q 1 3 * X 2 1 2 - hf * U * Ui * h * h1 * Q 2 2 * X 2 2 3 - hf * U * Ui * h * h1 * Q 2 3 * X 2 2 2 - hf * U * Ui * h * h1 * Q 2 3 * X 2 3 3 - hf * U * Ui * h * h1 * Q 3 3 * X 2 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 3 - hf * Ui * U1 * h * h * Q 2 2 * X 2 2 3 - hf * Ui * U1 * h * h * Q 2 3 * X 2 3 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 1 2 + hf * e * h1 * X 2 1 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 2 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 2 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 1 3 - hf * U * Ui * h * h1 * Q 1 1 * X 2 1 2 - hf * U * Ui * h * h1 * Q 1 2 * X 2 1 1 - hf * U * Ui * h * h1 * Q 1 2 * X 2 2 2 - hf * U * Ui * h * h1 * Q 1 3 * X 2 2 3 - hf * U * Ui * h * h1 * Q 2 2 * X 2 1 2 - hf * U * Ui * h * h1 * Q 2 3 * X 2 1 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 1 - hf * Ui * U1 * h * h * Q 2 2 * X 2 1 2 - hf * Ui * U1 * h * h * Q 2 3 * X 2 1 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (2 * e * h * X 2 1 3 + e * h * Y 2 1 1 2 - hf * e * h * Y 2 2 1 1) * hU + (-2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 2 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 2 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 1 1 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 2 2 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 1 1 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 2 * X 1 1 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 2 2 * X 1 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 1 * X 2 2 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 1 * X 2 1 3 + e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 1 1 + 2 * U * Ui * h * h * Q 1 2 * X 2 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 1 1 1 - 2 * U * Ui * h * h * Q 1 3 * X 2 2 2 - 2 * U * Ui * h * h * Q 2 2 * X 2 1 3 - U * Ui * h * h * Q 2 2 * Y 2 1 1 2 + hf * U * Ui * h * h * Q 2 2 * Y 2 2 1 1 + 2 * U * Ui * h * h * Q 2 3 * X 2 1 2 - U * Ui * h * h * Q 2 3 * Y 2 1 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 2 3 1 1 - hf * U * Ui * h * h * X 1 1 1 * X 2 1 2 - U * Ui * h * h * X 1 1 2 * X 2 2 2 - U * Ui * h * h * X 1 1 3 * X 2 2 3 + hf * U * Ui * h * h * X 2 1 1 * X 2 2 2 + hf * U * Ui * h * h * X 2 2 3 * X 3 1 1) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (e * h * X 2 2 3 + hf * e * h * Y 2 1 2 2) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 2 2 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 1 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 1 2 - U * Ui * h * h * Q 1 1 * X 2 2 3 + U * Ui * h * h * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 2 1 1 + U * Ui * h * h * Q 1 3 * X 2 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 2 1 2 2 - U * Ui * h * h * Q 2 3 * X 2 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 2 1 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 2 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 2 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 2 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 2 3 - hf * U * Ui * h * h * X 2 1 1 * X 2 1 2 - hf * U * Ui * h * h * X 2 1 3 * X 2 2 3 + hf * U * Ui * h * h * X 2 2 3 * X 3 1 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-e * h * X 2 1 1 + e * h * X 2 3 3 + hf * e * h * Y 2 1 2 3 - hf * e * h * Y 2 2 1 3 + hf * e * h * Y 2 3 1 2) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 1 2 + U * Ui * h * h * Q 1 1 * X 2 2 2 - 2 * U * Ui * h * h * Q 1 2 * X 2 1 2 - hf * U * Ui * h * h * Q 1 2 * Y 2 3 1 1 + U * Ui * h * h * Q 2 2 * X 2 1 1 - U * Ui * h * h * Q 2 2 * X 2 3 3 - hf * U * Ui * h * h * Q 2 2 * Y 2 1 2 3 + hf * U * Ui * h * h * Q 2 2 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 2 2 * Y 2 3 1 2 + 2 * U * Ui * h * h * Q 2 3 * X 2 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 1 3 3 - U * Ui * h * h * Q 3 3 * X 2 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 2 2 - hf * U * Ui * h * h * X 1 3 3 * X 2 2 3 - hf * U * Ui * h * h * X 2 1 2 * X 3 1 1 + hf * U * Ui * h * h * X 2 1 3 * X 2 2 2 - hf * U * Ui * h * h * X 2 2 2 * X 3 1 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 2 2 + hf * e * h1 * X 2 2 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 2 1 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 2 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 2 3 - U * Ui * h * h1 * Q 1 2 * X 2 1 2 - U * Ui * h * h1 * Q 2 2 * X 2 2 2 - U * Ui * h * h1 * Q 2 3 * X 2 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 2 - hf * Ui * U1 * h * h * Q 2 2 * X 2 2 2 - hf * Ui * U1 * h * h * Q 2 3 * X 2 2 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (e * h * X 2 2 3 + hf * e * h * Y 2 1 2 2) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 2 2 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 1 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 1 2 - U * Ui * h * h * Q 1 1 * X 2 2 3 + U * Ui * h * h * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 2 1 1 + U * Ui * h * h * Q 1 3 * X 2 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 2 1 2 2 - U * Ui * h * h * Q 2 3 * X 2 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 2 1 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 2 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 2 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 2 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 2 3 - hf * U * Ui * h * h * X 2 1 1 * X 2 1 2 - hf * U * Ui * h * h * X 2 1 3 * X 2 2 3 + hf * U * Ui * h * h * X 2 2 3 * X 3 1 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (hf * e * h * Y 2 2 2 2) * hU + (2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 2 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 1 1 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 2 2 2 + e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 2 1 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 2 2 + hf * U * Ui * h * h * Q 1 2 * Y 2 1 2 2 - U * Ui * h * h * Q 1 2 * Y 2 2 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 2 2 2 2 - U * Ui * h * h * Q 2 3 * Y 2 2 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 2 3 2 2 + hf * U * Ui * h * h * X 1 2 2 * X 2 1 2 - U * Ui * h * h * X 2 1 2 * X 2 1 2 - hf * U * Ui * h * h * X 2 2 2 * X 2 2 2 - U * Ui * h * h * X 2 2 3 * X 2 2 3 + hf * U * Ui * h * h * X 2 2 3 * X 3 2 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-e * h * X 2 1 2 + hf * e * h * Y 2 3 2 2) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 2 3 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 2 3 3 + U * Ui * h * h * Q 1 2 * X 2 3 3 + hf * U * Ui * h * h * Q 1 2 * Y 2 1 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 3 1 2 - U * Ui * h * h * Q 1 3 * X 2 2 3 - hf * U * Ui * h * h * Q 2 2 * Y 2 3 2 2 - U * Ui * h * h * Q 2 3 * X 2 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 2 3 3 + U * Ui * h * h * Q 3 3 * X 2 1 2 + hf * U * Ui * h * h * X 1 2 3 * X 2 1 2 - hf * U * Ui * h * h * X 2 1 2 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 2 2 2 * X 3 2 2 - hf * U * Ui * h * h * X 2 2 3 * X 2 3 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 2 3 + hf * e * h1 * X 2 2 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 2 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 2 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 2 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 2 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 3 3 - hf * U * Ui * h * h1 * Q 1 2 * X 2 1 3 - hf * U * Ui * h * h1 * Q 1 3 * X 2 1 2 - hf * U * Ui * h * h1 * Q 2 2 * X 2 2 3 - hf * U * Ui * h * h1 * Q 2 3 * X 2 2 2 - hf * U * Ui * h * h1 * Q 2 3 * X 2 3 3 - hf * U * Ui * h * h1 * Q 3 3 * X 2 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 2 1 3 - hf * Ui * U1 * h * h * Q 2 2 * X 2 2 3 - hf * Ui * U1 * h * h * Q 2 3 * X 2 3 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-e * h * X 2 1 1 + e * h * X 2 3 3 + hf * e * h * Y 2 1 2 3 - hf * e * h * Y 2 2 1 3 + hf * e * h * Y 2 3 1 2) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 1 2 + U * Ui * h * h * Q 1 1 * X 2 2 2 - 2 * U * Ui * h * h * Q 1 2 * X 2 1 2 - hf * U * Ui * h * h * Q 1 2 * Y 2 3 1 1 + U * Ui * h * h * Q 2 2 * X 2 1 1 - U * Ui * h * h * Q 2 2 * X 2 3 3 - hf * U * Ui * h * h * Q 2 2 * Y 2 1 2 3 + hf * U * Ui * h * h * Q 2 2 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 2 2 * Y 2 3 1 2 + 2 * U * Ui * h * h * Q 2 3 * X 2 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 1 3 3 - U * Ui * h * h * Q 3 3 * X 2 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 2 2 2 - hf * U * Ui * h * h * X 1 3 3 * X 2 2 3 - hf * U * Ui * h * h * X 2 1 2 * X 3 1 1 + hf * U * Ui * h * h * X 2 1 3 * X 2 2 2 - hf * U * Ui * h * h * X 2 2 2 * X 3 1 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-e * h * X 2 1 2 + hf * e * h * Y 2 3 2 2) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 2 3 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 2 3 3 + U * Ui * h * h * Q 1 2 * X 2 3 3 + hf * U * Ui * h * h * Q 1 2 * Y 2 1 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 2 3 1 2 - U * Ui * h * h * Q 1 3 * X 2 2 3 - hf * U * Ui * h * h * Q 2 2 * Y 2 3 2 2 - U * Ui * h * h * Q 2 3 * X 2 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 2 3 3 + U * Ui * h * h * Q 3 3 * X 2 1 2 + hf * U * Ui * h * h * X 1 2 3 * X 2 1 2 - hf * U * Ui * h * h * X 2 1 2 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 2 2 2 * X 3 2 2 - hf * U * Ui * h * h * X 2 2 3 * X 2 3 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-2 * e * h * X 2 1 3 - hf * e * h * Y 2 2 3 3 + e * h * Y 2 3 2 3) * hU + (-2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 2 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 3 3 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 3 3 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 2 2 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 2 3 + 2 * e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 3 3 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 3 3 3 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 3 3 - 2 * U * Ui * h * h * Q 1 2 * X 2 2 3 + hf * U * Ui * h * h * Q 1 2 * Y 2 1 3 3 - U * Ui * h * h * Q 1 2 * Y 2 3 1 3 + 2 * U * Ui * h * h * Q 1 3 * X 2 2 2 + 2 * U * Ui * h * h * Q 2 2 * X 2 1 3 + hf * U * Ui * h * h * Q 2 2 * Y 2 2 3 3 - U * Ui * h * h * Q 2 2 * Y 2 3 2 3 - 2 * U * Ui * h * h * Q 2 3 * X 2 1 2 - hf * U * Ui * h * h * Q 2 3 * Y 2 3 3 3 + hf * U * Ui * h * h * X 1 3 3 * X 2 1 2 - U * Ui * h * h * X 2 1 2 * X 3 1 3 + hf * U * Ui * h * h * X 2 2 2 * X 2 3 3 - U * Ui * h * h * X 2 2 2 * X 3 2 3 - hf * U * Ui * h * h * X 2 2 3 * X 3 3 3) * he

theorem dup_v23 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 2 3 3 0 = hf * e * h1 * X 2 3 3 ∧
    dup hf PJ 2 3 3 1 = -e * h * X 2 2 3 + hf * e * h * Y 2 1 3 3 ∧
    dup hf PJ 2 3 3 2 = e * h * X 2 1 3 + hf * e * h * Y 2 2 3 3 ∧
    dup hf PJ 2 3 3 3 = hf * e * h * Y 2 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc5 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 2 3 3 + hf * e * h1 * X 2 3 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 2 1 1 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 2 1 2 + e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 2 2 2 + e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 2 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 2 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 2 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 2 3 3 - U * Ui * h * h1 * Q 1 3 * X 2 1 3 - U * Ui * h * h1 * Q 2 3 * X 2 2 3 - U * Ui * h * h1 * Q 3 3 * X 2 3 3 - hf * Ui * U1 * h * h * Q 1 3 * X 2 1 3 - hf * Ui * U1 * h * h * Q 2 3 * X 2 2 3 - hf * Ui * U1 * h * h * Q 3 3 * X 2 3 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (-e * h * X 2 2 3 + hf * e * h * Y 2 1 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 2 2 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 2 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 2 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 2 3 * X 3 1 2 + U * Ui * h * h * Q 1 1 * X 2 2 3 - U * Ui * h * h * Q 1 2 * X 2 1 3 - U * Ui * h * h * Q 1 3 * X 2 1 2 - hf * U * Ui * h * h * Q 1 3 * Y 2 3 1 1 + U * Ui * h * h * Q 2 3 * X 2 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 2 1 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 2 3 1 2 - hf * U * Ui * h * h * Q 3 3 * Y 2 1 3 3 - hf * U * Ui * h * h * X 1 2 3 * X 2 2 3 - hf * U * Ui * h * h * X 1 3 3 * X 2 3 3 + hf * U * Ui * h * h * X 2 1 3 * X 2 2 3 - hf * U * Ui * h * h * X 2 1 3 * X 3 1 1 - hf * U * Ui * h * h * X 2 2 3 * X 3 1 2) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (e * h * X 2 1 3 + hf * e * h * Y 2 2 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 2 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 2 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 2 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 2 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 2 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 2 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 2 1 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 1 2 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 2 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 2 3 3 - e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 2 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 3 3 * X 2 3 3 + U * Ui * h * h * Q 1 2 * X 2 2 3 - U * Ui * h * h * Q 1 3 * X 2 2 2 + hf * U * Ui * h * h * Q 1 3 * Y 2 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 2 2 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 2 3 1 2 - U * Ui * h * h * Q 2 2 * X 2 1 3 + U * Ui * h * h * Q 2 3 * X 2 1 2 - hf * U * Ui * h * h * Q 2 3 * Y 2 3 2 2 - hf * U * Ui * h * h * Q 3 3 * Y 2 2 3 3 + hf * U * Ui * h * h * X 1 2 3 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 3 * X 2 1 3 - hf * U * Ui * h * h * X 2 1 3 * X 3 1 2 - hf * U * Ui * h * h * X 2 2 3 * X 3 2 2 - hf * U * Ui * h * h * X 2 3 3 * X 2 3 3) * he
  · frame_calc5 s hU he hh <;>
      linear_combination (hf * e * h * Y 2 3 3 3) * hU + (-2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 2 1 2 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 1 1 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 2 2 2 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 2 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 2 1 1 + e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 1 3 * X 2 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 3 3 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 2 1 2 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 2 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 2 1 2 + e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 2 3 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 2 1 3 + e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 2 2 3 * X 2 3 3 + e * U * Ui * h * h * h * Q 3 3 * X 2 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 3 3 * X 3 3 3 + hf * U * Ui * h * h * Q 1 3 * Y 2 1 3 3 - U * Ui * h * h * Q 1 3 * Y 2 3 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 2 2 3 3 - U * Ui * h * h * Q 2 3 * Y 2 3 2 3 - hf * U * Ui * h * h * Q 3 3 * Y 2 3 3 3 + hf * U * Ui * h * h * X 1 3 3 * X 2 1 3 - U * Ui * h * h * X 2 1 3 * X 3 1 3 + hf * U * Ui * h * h * X 2 2 3 * X 2 3 3 - U * Ui * h * h * X 2 2 3 * X 3 2 3 - hf * U * Ui * h * h * X 2 3 3 * X 3 3 3) * he

/-- 表の値を代入する（計算用） -/
local macro "frame_calc6" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [dup, pj, Fin.sum_univ_four, (dlow_v300 $s $hU $he $hh), (dlow_v301 $s $hU $he $hh), 
    (dlow_v302 $s $hU $he $hh), (dlow_v303 $s $hU $he $hh), (dlow_v310 $s $hU $he $hh), 
    (dlow_v311 $s $hU $he $hh), (dlow_v312 $s $hU $he $hh), (dlow_v313 $s $hU $he $hh), 
    (dlow_v320 $s $hU $he $hh), (dlow_v321 $s $hU $he $hh), (dlow_v322 $s $hU $he $hh), 
    (dlow_v323 $s $hU $he $hh), (dlow_v330 $s $hU $he $hh), (dlow_v331 $s $hU $he $hh), 
    (dlow_v332 $s $hU $he $hh), (dlow_v333 $s $hU $he $hh), (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), 
    (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), 
    (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), 
    (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), 
    (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), 
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub])

theorem dup_v30 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 3 0 0 0 = 0 ∧
    dup hf PJ 3 0 0 1 = 0 ∧
    dup hf PJ 3 0 0 2 = 0 ∧
    dup hf PJ 3 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc6 s hU he hh <;>
      ring
  · frame_calc6 s hU he hh <;>
      ring
  · frame_calc6 s hU he hh <;>
      ring
  · frame_calc6 s hU he hh <;>
      ring

theorem dup_v31 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 3 1 1 0 = hf * e * h1 * X 3 1 1 ∧
    dup hf PJ 3 1 1 1 = hf * e * h * Y 3 1 1 1 ∧
    dup hf PJ 3 1 1 2 = -e * h * X 3 1 3 + hf * e * h * Y 3 2 1 1 ∧
    dup hf PJ 3 1 1 3 = e * h * X 3 1 2 + hf * e * h * Y 3 3 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 1 1 + hf * e * h1 * X 3 1 1) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 1 * X 3 1 1 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 2 * X 3 1 2 + e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 3 2 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 1 * X 3 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 3 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 3 - U * Ui * h * h1 * Q 1 1 * X 3 1 1 - U * Ui * h * h1 * Q 1 2 * X 3 1 2 - U * Ui * h * h1 * Q 1 3 * X 3 1 3 - hf * Ui * U1 * h * h * Q 1 1 * X 3 1 1 - hf * Ui * U1 * h * h * Q 1 2 * X 3 1 2 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (hf * e * h * Y 3 1 1 1) * hU + (-2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 3 1 3 + 2 * e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 1 1 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 1 * X 1 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 1 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 1 1 * X 3 1 1 * X 3 1 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 3 2 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 1 1 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 1 2 * X 1 1 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 2 2 - hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 1 * X 3 2 3 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 3 3 - hf * U * Ui * h * h * Q 1 1 * Y 3 1 1 1 - U * Ui * h * h * Q 1 2 * Y 3 1 1 2 + hf * U * Ui * h * h * Q 1 2 * Y 3 2 1 1 - U * Ui * h * h * Q 1 3 * Y 3 1 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 3 3 1 1 - hf * U * Ui * h * h * X 1 1 1 * X 3 1 1 - U * Ui * h * h * X 1 1 2 * X 3 1 2 - U * Ui * h * h * X 1 1 3 * X 3 1 3 + hf * U * Ui * h * h * X 2 1 1 * X 3 1 2 + hf * U * Ui * h * h * X 3 1 1 * X 3 1 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-e * h * X 3 1 3 + hf * e * h * Y 3 2 1 1) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 3 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 3 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 3 1 2 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 2 * X 3 2 3 - e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 3 3 - hf * U * Ui * h * h * Q 1 1 * Y 3 2 1 1 - U * Ui * h * h * Q 1 2 * X 3 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 3 1 2 2 + U * Ui * h * h * Q 1 3 * X 3 2 2 - hf * U * Ui * h * h * Q 1 3 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 2 1 3 + hf * U * Ui * h * h * Q 1 3 * Y 3 3 1 2 + U * Ui * h * h * Q 2 2 * X 3 1 3 - U * Ui * h * h * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 3 1 2 - hf * U * Ui * h * h * X 1 2 3 * X 3 1 3 - hf * U * Ui * h * h * X 2 1 1 * X 3 1 1 - hf * U * Ui * h * h * X 2 1 3 * X 3 1 3 + hf * U * Ui * h * h * X 3 1 2 * X 3 1 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (e * h * X 3 1 2 + hf * e * h * Y 3 3 1 1) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 1 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 3 1 1 - e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 2 3 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 1 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 1 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 1 * X 3 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 1 * X 3 1 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 3 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 2 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 3 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 2 3 - hf * U * Ui * h * h * Q 1 1 * Y 3 3 1 1 - U * Ui * h * h * Q 1 2 * X 3 3 3 - hf * U * Ui * h * h * Q 1 2 * Y 3 1 2 3 + hf * U * Ui * h * h * Q 1 2 * Y 3 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 3 3 1 2 + U * Ui * h * h * Q 1 3 * X 3 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 1 3 3 + U * Ui * h * h * Q 2 3 * X 3 1 3 - U * Ui * h * h * Q 3 3 * X 3 1 2 - hf * U * Ui * h * h * X 1 2 3 * X 3 1 2 - hf * U * Ui * h * h * X 1 3 3 * X 3 1 3 + hf * U * Ui * h * h * X 2 1 3 * X 3 1 2 - hf * U * Ui * h * h * X 3 1 1 * X 3 1 1 - hf * U * Ui * h * h * X 3 1 2 * X 3 1 2) * he

theorem dup_v32 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 3 2 2 0 = hf * e * h1 * X 3 2 2 ∧
    dup hf PJ 3 2 2 1 = e * h * X 3 2 3 + hf * e * h * Y 3 1 2 2 ∧
    dup hf PJ 3 2 2 2 = hf * e * h * Y 3 2 2 2 ∧
    dup hf PJ 3 2 2 3 = -e * h * X 3 1 2 + hf * e * h * Y 3 3 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 2 2 + hf * e * h1 * X 3 2 2) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 2 * X 3 1 1 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 2 * X 3 1 2 + e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 2 * X 3 2 2 + e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 2 * X 3 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 2 * X 3 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 2 3 - U * Ui * h * h1 * Q 1 2 * X 3 1 2 - U * Ui * h * h1 * Q 2 2 * X 3 2 2 - U * Ui * h * h1 * Q 2 3 * X 3 2 3 - hf * Ui * U1 * h * h * Q 1 2 * X 3 1 2 - hf * Ui * U1 * h * h * Q 2 2 * X 3 2 2 - hf * Ui * U1 * h * h * Q 2 3 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (e * h * X 3 2 3 + hf * e * h * Y 3 1 2 2) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 2 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 3 3 - e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 2 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 3 1 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 3 3 - U * Ui * h * h * Q 1 1 * X 3 2 3 + U * Ui * h * h * Q 1 2 * X 3 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 3 2 1 1 + U * Ui * h * h * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 3 1 2 2 - U * Ui * h * h * Q 2 3 * X 3 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 2 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 3 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 3 2 2 - hf * U * Ui * h * h * X 1 2 3 * X 3 2 3 - hf * U * Ui * h * h * X 2 1 1 * X 3 1 2 - hf * U * Ui * h * h * X 2 1 3 * X 3 2 3 + hf * U * Ui * h * h * X 3 1 2 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (hf * e * h * Y 3 2 2 2) * hU + (2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 3 1 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 3 2 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 1 1 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 2 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 2 * X 2 1 2 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 2 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * X 2 2 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 2 * X 2 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 2 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 2 * X 2 2 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 2 * X 3 2 2 * X 3 2 3 - 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 1 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 3 2 2 * X 3 3 3 + hf * U * Ui * h * h * Q 1 2 * Y 3 1 2 2 - U * Ui * h * h * Q 1 2 * Y 3 2 1 2 - hf * U * Ui * h * h * Q 2 2 * Y 3 2 2 2 - U * Ui * h * h * Q 2 3 * Y 3 2 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 3 3 2 2 + hf * U * Ui * h * h * X 1 2 2 * X 3 1 2 - U * Ui * h * h * X 2 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 2 2 2 * X 3 2 2 - U * Ui * h * h * X 2 2 3 * X 3 2 3 + hf * U * Ui * h * h * X 3 2 2 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-e * h * X 3 1 2 + hf * e * h * Y 3 3 2 2) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 3 1 1 - e * U * Ui * h * h * h * Q 1 2 * Q 2 2 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 3 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 2 * X 1 2 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 2 * X 2 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 2 * X 3 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 3 3 + e * U * Ui * h * h * h * Q 2 2 * Q 2 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 2 2 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 2 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 2 * X 3 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 2 * X 3 2 2 * X 3 2 2 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 2 2 * X 3 2 3 + U * Ui * h * h * Q 1 2 * X 3 3 3 + hf * U * Ui * h * h * Q 1 2 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 1 2 * Y 3 2 1 3 - hf * U * Ui * h * h * Q 1 2 * Y 3 3 1 2 - U * Ui * h * h * Q 1 3 * X 3 2 3 - hf * U * Ui * h * h * Q 2 2 * Y 3 3 2 2 - U * Ui * h * h * Q 2 3 * X 3 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 2 3 3 + U * Ui * h * h * Q 3 3 * X 3 1 2 + hf * U * Ui * h * h * X 1 2 3 * X 3 1 2 - hf * U * Ui * h * h * X 2 1 3 * X 3 1 2 - hf * U * Ui * h * h * X 2 3 3 * X 3 2 3 - hf * U * Ui * h * h * X 3 1 2 * X 3 1 2 - hf * U * Ui * h * h * X 3 2 2 * X 3 2 2) * he

theorem dup_v33 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    dup hf PJ 3 3 0 0 = 0 ∧
    dup hf PJ 3 3 0 1 = hf * e * h1 * X 3 1 3 ∧
    dup hf PJ 3 3 0 2 = hf * e * h1 * X 3 2 3 ∧
    dup hf PJ 3 3 0 3 = hf * e * h1 * X 3 3 3 ∧
    dup hf PJ 3 3 1 0 = hf * e * h1 * X 3 1 3 ∧
    dup hf PJ 3 3 1 1 = -2 * e * h * X 3 1 2 + e * h * Y 3 1 1 3 - hf * e * h * Y 3 3 1 1 ∧
    dup hf PJ 3 3 1 2 = e * h * X 3 1 1 - e * h * X 3 2 2 + hf * e * h * Y 3 1 2 3 + hf * e * h * Y 3 2 1 3 - hf * e * h * Y 3 3 1 2 ∧
    dup hf PJ 3 3 1 3 = -e * h * X 3 2 3 + hf * e * h * Y 3 1 3 3 ∧
    dup hf PJ 3 3 2 0 = hf * e * h1 * X 3 2 3 ∧
    dup hf PJ 3 3 2 1 = e * h * X 3 1 1 - e * h * X 3 2 2 + hf * e * h * Y 3 1 2 3 + hf * e * h * Y 3 2 1 3 - hf * e * h * Y 3 3 1 2 ∧
    dup hf PJ 3 3 2 2 = 2 * e * h * X 3 1 2 + e * h * Y 3 2 2 3 - hf * e * h * Y 3 3 2 2 ∧
    dup hf PJ 3 3 2 3 = e * h * X 3 1 3 + hf * e * h * Y 3 2 3 3 ∧
    dup hf PJ 3 3 3 0 = hf * e * h1 * X 3 3 3 ∧
    dup hf PJ 3 3 3 1 = -e * h * X 3 2 3 + hf * e * h * Y 3 1 3 3 ∧
    dup hf PJ 3 3 3 2 = e * h * X 3 1 3 + hf * e * h * Y 3 2 3 3 ∧
    dup hf PJ 3 3 3 3 = hf * e * h * Y 3 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · frame_calc6 s hU he hh <;>
      ring
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 1 3 + hf * e * h1 * X 3 1 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 3 1 3 - hf * U * Ui * h * h1 * Q 1 1 * X 3 1 3 - hf * U * Ui * h * h1 * Q 1 2 * X 3 2 3 - hf * U * Ui * h * h1 * Q 1 3 * X 3 1 1 - hf * U * Ui * h * h1 * Q 1 3 * X 3 3 3 - hf * U * Ui * h * h1 * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h1 * Q 3 3 * X 3 1 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 1 - hf * Ui * U1 * h * h * Q 2 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 3 3 * X 3 1 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 2 3 + hf * e * h1 * X 3 2 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 3 2 3 - hf * U * Ui * h * h1 * Q 1 2 * X 3 1 3 - hf * U * Ui * h * h1 * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h1 * Q 2 2 * X 3 2 3 - hf * U * Ui * h * h1 * Q 2 3 * X 3 2 2 - hf * U * Ui * h * h1 * Q 2 3 * X 3 3 3 - hf * U * Ui * h * h1 * Q 3 3 * X 3 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 2 3 * X 3 2 2 - hf * Ui * U1 * h * h * Q 3 3 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 3 3 + hf * e * h1 * X 3 3 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 1 1 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 2 2 + e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 3 3 3 - U * Ui * h * h1 * Q 1 3 * X 3 1 3 - U * Ui * h * h1 * Q 2 3 * X 3 2 3 - U * Ui * h * h1 * Q 3 3 * X 3 3 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 3 - hf * Ui * U1 * h * h * Q 2 3 * X 3 2 3 - hf * Ui * U1 * h * h * Q 3 3 * X 3 3 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 1 3 + hf * e * h1 * X 3 1 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 1 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 1 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 3 1 3 - hf * U * Ui * h * h1 * Q 1 1 * X 3 1 3 - hf * U * Ui * h * h1 * Q 1 2 * X 3 2 3 - hf * U * Ui * h * h1 * Q 1 3 * X 3 1 1 - hf * U * Ui * h * h1 * Q 1 3 * X 3 3 3 - hf * U * Ui * h * h1 * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h1 * Q 3 3 * X 3 1 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 1 - hf * Ui * U1 * h * h * Q 2 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 3 3 * X 3 1 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-2 * e * h * X 3 1 2 + e * h * Y 3 1 1 3 - hf * e * h * Y 3 3 1 1) * hU + (-2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 3 - 2 * e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 3 3 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 2 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 2 2 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 1 1 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 3 * X 1 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 1 1 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 3 * X 1 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 3 * X 1 1 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 3 2 2 - hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 1 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 1 1 * X 3 1 3 + e * U * Ui * h * h * h * Q 3 3 * X 1 1 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 3 3 * X 1 1 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 1 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 1 * X 3 3 3 + 2 * U * Ui * h * h * Q 1 2 * X 3 3 3 - 2 * U * Ui * h * h * Q 1 3 * X 3 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 1 1 1 - 2 * U * Ui * h * h * Q 2 3 * X 3 1 3 - U * Ui * h * h * Q 2 3 * Y 3 1 1 2 + hf * U * Ui * h * h * Q 2 3 * Y 3 2 1 1 + 2 * U * Ui * h * h * Q 3 3 * X 3 1 2 - U * Ui * h * h * Q 3 3 * Y 3 1 1 3 + hf * U * Ui * h * h * Q 3 3 * Y 3 3 1 1 - hf * U * Ui * h * h * X 1 1 1 * X 3 1 3 - U * Ui * h * h * X 1 1 2 * X 3 2 3 - U * Ui * h * h * X 1 1 3 * X 3 3 3 + hf * U * Ui * h * h * X 2 1 1 * X 3 2 3 + hf * U * Ui * h * h * X 3 1 1 * X 3 3 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (e * h * X 3 1 1 - e * h * X 3 2 2 + hf * e * h * Y 3 1 2 3 + hf * e * h * Y 3 2 1 3 - hf * e * h * Y 3 3 1 2) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 3 3 3 - e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 1 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 2 3 - e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 3 3 3 + e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 2 * X 3 3 3 - U * Ui * h * h * Q 1 1 * X 3 3 3 + 2 * U * Ui * h * h * Q 1 3 * X 3 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 2 1 1 + U * Ui * h * h * Q 2 2 * X 3 3 3 - 2 * U * Ui * h * h * Q 2 3 * X 3 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 1 2 2 - U * Ui * h * h * Q 3 3 * X 3 1 1 + U * Ui * h * h * Q 3 3 * X 3 2 2 - hf * U * Ui * h * h * Q 3 3 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 3 3 * Y 3 2 1 3 + hf * U * Ui * h * h * Q 3 3 * Y 3 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 3 2 3 - hf * U * Ui * h * h * X 1 2 3 * X 3 3 3 - hf * U * Ui * h * h * X 2 1 1 * X 3 1 3 - hf * U * Ui * h * h * X 2 1 3 * X 3 3 3 + hf * U * Ui * h * h * X 3 1 2 * X 3 3 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-e * h * X 3 2 3 + hf * e * h * Y 3 1 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 2 * X 3 2 3 + U * Ui * h * h * Q 1 1 * X 3 2 3 - U * Ui * h * h * Q 1 2 * X 3 1 3 - U * Ui * h * h * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h * Q 1 3 * Y 3 3 1 1 + U * Ui * h * h * Q 2 3 * X 3 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 3 1 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 3 2 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 3 1 2 - hf * U * Ui * h * h * Q 3 3 * Y 3 1 3 3 - hf * U * Ui * h * h * X 1 2 3 * X 3 2 3 - hf * U * Ui * h * h * X 1 3 3 * X 3 3 3 + hf * U * Ui * h * h * X 2 1 3 * X 3 2 3 - hf * U * Ui * h * h * X 3 1 1 * X 3 1 3 - hf * U * Ui * h * h * X 3 1 2 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 2 3 + hf * e * h1 * X 3 2 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 2 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h1 * Q 2 2 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 2 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 2 2 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 3 2 3 - hf * U * Ui * h * h1 * Q 1 2 * X 3 1 3 - hf * U * Ui * h * h1 * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h1 * Q 2 2 * X 3 2 3 - hf * U * Ui * h * h1 * Q 2 3 * X 3 2 2 - hf * U * Ui * h * h1 * Q 2 3 * X 3 3 3 - hf * U * Ui * h * h1 * Q 3 3 * X 3 2 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 2 - hf * Ui * U1 * h * h * Q 2 3 * X 3 2 2 - hf * Ui * U1 * h * h * Q 3 3 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (e * h * X 3 1 1 - e * h * X 3 2 2 + hf * e * h * Y 3 1 2 3 + hf * e * h * Y 3 2 1 3 - hf * e * h * Y 3 3 1 2) * hU + (e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 3 3 3 - e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 1 - e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 1 3 - e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 2 3 - e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 3 3 3 + e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 2 * X 3 3 3 - U * Ui * h * h * Q 1 1 * X 3 3 3 + 2 * U * Ui * h * h * Q 1 3 * X 3 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 2 1 1 + U * Ui * h * h * Q 2 2 * X 3 3 3 - 2 * U * Ui * h * h * Q 2 3 * X 3 2 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 1 2 2 - U * Ui * h * h * Q 3 3 * X 3 1 1 + U * Ui * h * h * Q 3 3 * X 3 2 2 - hf * U * Ui * h * h * Q 3 3 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 3 3 * Y 3 2 1 3 + hf * U * Ui * h * h * Q 3 3 * Y 3 3 1 2 - hf * U * Ui * h * h * X 1 2 2 * X 3 2 3 - hf * U * Ui * h * h * X 1 2 3 * X 3 3 3 - hf * U * Ui * h * h * X 2 1 1 * X 3 1 3 - hf * U * Ui * h * h * X 2 1 3 * X 3 3 3 + hf * U * Ui * h * h * X 3 1 2 * X 3 3 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (2 * e * h * X 3 1 2 + e * h * Y 3 2 2 3 - hf * e * h * Y 3 3 2 2) * hU + (2 * e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 3 + 2 * e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 3 3 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 2 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 3 * X 2 1 2 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 2 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 3 * X 2 2 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 1 2 - 2 * e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 2 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 3 * X 2 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 2 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 3 * X 2 2 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 3 2 2 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 2 * X 3 1 3 + e * U * Ui * h * h * h * Q 3 3 * X 2 1 2 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 2 2 * X 3 2 3 + e * U * Ui * h * h * h * Q 3 3 * X 2 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 3 2 2 * X 3 3 3 - 2 * U * Ui * h * h * Q 1 2 * X 3 3 3 + 2 * U * Ui * h * h * Q 1 3 * X 3 2 3 + hf * U * Ui * h * h * Q 1 3 * Y 3 1 2 2 - U * Ui * h * h * Q 1 3 * Y 3 2 1 2 + 2 * U * Ui * h * h * Q 2 3 * X 3 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 2 2 2 - 2 * U * Ui * h * h * Q 3 3 * X 3 1 2 - U * Ui * h * h * Q 3 3 * Y 3 2 2 3 + hf * U * Ui * h * h * Q 3 3 * Y 3 3 2 2 + hf * U * Ui * h * h * X 1 2 2 * X 3 1 3 - U * Ui * h * h * X 2 1 2 * X 3 1 3 - hf * U * Ui * h * h * X 2 2 2 * X 3 2 3 - U * Ui * h * h * X 2 2 3 * X 3 3 3 + hf * U * Ui * h * h * X 3 2 2 * X 3 3 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (e * h * X 3 1 3 + hf * e * h * Y 3 2 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 2 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 2 2 * X 3 2 2 - e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 3 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 2 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 2 2 * X 3 2 3 + U * Ui * h * h * Q 1 2 * X 3 2 3 - U * Ui * h * h * Q 1 3 * X 3 2 2 + hf * U * Ui * h * h * Q 1 3 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 2 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 3 1 2 - U * Ui * h * h * Q 2 2 * X 3 1 3 + U * Ui * h * h * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h * Q 2 3 * Y 3 3 2 2 - hf * U * Ui * h * h * Q 3 3 * Y 3 2 3 3 + hf * U * Ui * h * h * X 1 2 3 * X 3 1 3 - hf * U * Ui * h * h * X 2 1 3 * X 3 1 3 - hf * U * Ui * h * h * X 2 3 3 * X 3 3 3 - hf * U * Ui * h * h * X 3 1 2 * X 3 1 3 - hf * U * Ui * h * h * X 3 2 2 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-hf * e * Ui * U1 * h * X 3 3 3 + hf * e * h1 * X 3 3 3) * hU + (hf * e * U * Ui * h * h * h1 * Q 1 3 * Q 1 3 * X 3 1 1 + e * U * Ui * h * h * h1 * Q 1 3 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h1 * Q 1 3 * Q 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h1 * Q 2 3 * Q 2 3 * X 3 2 2 + e * U * Ui * h * h * h1 * Q 2 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h1 * Q 3 3 * Q 3 3 * X 3 3 3 + hf * U * Ui * Ui * U1 * h * h * Q 1 3 * X 3 1 3 + hf * U * Ui * Ui * U1 * h * h * Q 2 3 * X 3 2 3 + hf * U * Ui * Ui * U1 * h * h * Q 3 3 * X 3 3 3 - U * Ui * h * h1 * Q 1 3 * X 3 1 3 - U * Ui * h * h1 * Q 2 3 * X 3 2 3 - U * Ui * h * h1 * Q 3 3 * X 3 3 3 - hf * Ui * U1 * h * h * Q 1 3 * X 3 1 3 - hf * Ui * U1 * h * h * Q 2 3 * X 3 2 3 - hf * Ui * U1 * h * h * Q 3 3 * X 3 3 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (-e * h * X 3 2 3 + hf * e * h * Y 3 1 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 1 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 1 * Q 2 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 1 * Q 3 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 1 2 - e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 2 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 1 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 2 * X 3 2 3 + U * Ui * h * h * Q 1 1 * X 3 2 3 - U * Ui * h * h * Q 1 2 * X 3 1 3 - U * Ui * h * h * Q 1 3 * X 3 1 2 - hf * U * Ui * h * h * Q 1 3 * Y 3 3 1 1 + U * Ui * h * h * Q 2 3 * X 3 1 1 - hf * U * Ui * h * h * Q 2 3 * Y 3 1 2 3 + hf * U * Ui * h * h * Q 2 3 * Y 3 2 1 3 - hf * U * Ui * h * h * Q 2 3 * Y 3 3 1 2 - hf * U * Ui * h * h * Q 3 3 * Y 3 1 3 3 - hf * U * Ui * h * h * X 1 2 3 * X 3 2 3 - hf * U * Ui * h * h * X 1 3 3 * X 3 3 3 + hf * U * Ui * h * h * X 2 1 3 * X 3 2 3 - hf * U * Ui * h * h * X 3 1 1 * X 3 1 3 - hf * U * Ui * h * h * X 3 1 2 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (e * h * X 3 1 3 + hf * e * h * Y 3 2 3 3) * hU + (-e * U * Ui * h * h * h * Q 1 2 * Q 1 3 * X 3 1 2 - e * U * Ui * h * h * h * Q 1 2 * Q 2 3 * X 3 2 2 - e * U * Ui * h * h * h * Q 1 2 * Q 3 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 3 * Q 2 2 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 2 3 - e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 1 1 + e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 2 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 1 3 * X 3 1 1 + hf * e * U * Ui * h * h * h * Q 1 3 * X 2 3 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 2 * Q 2 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 2 2 * Q 3 3 * X 3 1 3 - e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 2 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 1 3 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 1 2 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 2 2 * X 3 2 2 - e * U * Ui * h * h * h * Q 3 3 * Q 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 2 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 1 3 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 2 3 3 * X 3 3 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 1 2 * X 3 1 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 2 2 * X 3 2 3 + U * Ui * h * h * Q 1 2 * X 3 2 3 - U * Ui * h * h * Q 1 3 * X 3 2 2 + hf * U * Ui * h * h * Q 1 3 * Y 3 1 2 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 2 1 3 - hf * U * Ui * h * h * Q 1 3 * Y 3 3 1 2 - U * Ui * h * h * Q 2 2 * X 3 1 3 + U * Ui * h * h * Q 2 3 * X 3 1 2 - hf * U * Ui * h * h * Q 2 3 * Y 3 3 2 2 - hf * U * Ui * h * h * Q 3 3 * Y 3 2 3 3 + hf * U * Ui * h * h * X 1 2 3 * X 3 1 3 - hf * U * Ui * h * h * X 2 1 3 * X 3 1 3 - hf * U * Ui * h * h * X 2 3 3 * X 3 3 3 - hf * U * Ui * h * h * X 3 1 2 * X 3 1 3 - hf * U * Ui * h * h * X 3 2 2 * X 3 2 3) * he
  · frame_calc6 s hU he hh <;>
      linear_combination (hf * e * h * Y 3 3 3 3) * hU + (-2 * e * U * Ui * h * h * h * Q 1 3 * Q 1 3 * X 3 1 2 + 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 1 1 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 2 3 * X 3 2 2 - 2 * e * U * Ui * h * h * h * Q 1 3 * Q 3 3 * X 3 2 3 - hf * e * U * Ui * h * h * h * Q 1 3 * X 1 3 3 * X 3 1 1 - hf * e * U * Ui * h * h * h * Q 1 3 * X 2 3 3 * X 3 1 2 + e * U * Ui * h * h * h * Q 1 3 * X 3 1 1 * X 3 1 3 + e * U * Ui * h * h * h * Q 1 3 * X 3 1 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 1 3 * X 3 1 3 * X 3 3 3 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 2 3 * X 3 1 2 + 2 * e * U * Ui * h * h * h * Q 2 3 * Q 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 2 3 * X 1 3 3 * X 3 1 2 - hf * e * U * Ui * h * h * h * Q 2 3 * X 2 3 3 * X 3 2 2 + e * U * Ui * h * h * h * Q 2 3 * X 3 1 2 * X 3 1 3 + e * U * Ui * h * h * h * Q 2 3 * X 3 2 2 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 2 3 * X 3 2 3 * X 3 3 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 1 3 3 * X 3 1 3 - hf * e * U * Ui * h * h * h * Q 3 3 * X 2 3 3 * X 3 2 3 + e * U * Ui * h * h * h * Q 3 3 * X 3 1 3 * X 3 1 3 + e * U * Ui * h * h * h * Q 3 3 * X 3 2 3 * X 3 2 3 + hf * e * U * Ui * h * h * h * Q 3 3 * X 3 3 3 * X 3 3 3 + hf * U * Ui * h * h * Q 1 3 * Y 3 1 3 3 - U * Ui * h * h * Q 1 3 * Y 3 3 1 3 + hf * U * Ui * h * h * Q 2 3 * Y 3 2 3 3 - U * Ui * h * h * Q 2 3 * Y 3 3 2 3 - hf * U * Ui * h * h * Q 3 3 * Y 3 3 3 3 + hf * U * Ui * h * h * X 1 3 3 * X 3 1 3 + hf * U * Ui * h * h * X 2 3 3 * X 3 2 3 - U * Ui * h * h * X 3 1 3 * X 3 1 3 - U * Ui * h * h * X 3 2 3 * X 3 2 3 - hf * U * Ui * h * h * X 3 3 3 * X 3 3 3) * he

/-! 計算：Ricci テンソルの値（TT の条件を使う前） -/

/-- 表の値を代入する（計算用） -/
local macro "frame_calc7" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [ric, pj, Fin.sum_univ_four, (dup_v00 $s $hU $he $hh), (dup_v01 $s $hU $he $hh), (dup_v02 $s $hU $he $hh), 
    (dup_v03 $s $hU $he $hh), (dup_v11 $s $hU $he $hh), (dup_v22 $s $hU $he $hh), (dup_v33 $s $hU $he $hh), 
    (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), 
    (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), 
    (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), 
    (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), 
    st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, zero_add, sub_zero, 
    zero_sub])

theorem ric_v00 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 0 0 = -hf * hf * e * Ui * U1 * h1 * Q 1 1 - hf * hf * e * Ui * U1 * h1 * Q 2 2 - hf * hf * e * Ui * U1 * h1 * Q 3 3 - hf * e * h2 * Q 1 1 - hf * e * h2 * Q 2 2 - hf * e * h2 * Q 3 3 + 3 * hf * Ui * Ui * U1 * U1 - 3 * hf * Ui * U2 := by
  frame_calc7 s hU he hh <;>
      linear_combination (-hf * hf * h1 * h1 * Q 1 1 * Q 1 1 - hf * h1 * h1 * Q 1 2 * Q 1 2 - hf * h1 * h1 * Q 1 3 * Q 1 3 - hf * hf * h1 * h1 * Q 2 2 * Q 2 2 - hf * h1 * h1 * Q 2 3 * Q 2 3 - hf * hf * h1 * h1 * Q 3 3 * Q 3 3) * he

/-- 表の値を代入する（計算用） -/
local macro "frame_calc8" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [ric, pj, Fin.sum_univ_four, (dup_v00 $s $hU $he $hh), (dup_v10 $s $hU $he $hh), (dup_v11 $s $hU $he $hh), 
    (dup_v12 $s $hU $he $hh), (dup_v13 $s $hU $he $hh), (dup_v22 $s $hU $he $hh), (dup_v33 $s $hU $he $hh), 
    (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), 
    (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), 
    (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), 
    (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), 
    st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, zero_add, sub_zero, 
    zero_sub])

theorem ric_v01 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 0 1 = -hf * e * h1 * X 1 2 2 - hf * e * h1 * X 1 3 3 + hf * e * h1 * X 2 1 2 + hf * e * h1 * X 3 1 3 := by
  frame_calc8 s hU he hh <;>
      linear_combination (hf * hf * h * h1 * Q 1 1 * X 1 2 2 + hf * hf * h * h1 * Q 1 1 * X 1 3 3 - hf * h * h1 * Q 1 2 * X 1 1 2 + hf * hf * h * h1 * Q 1 2 * X 2 1 1 + hf * hf * h * h1 * Q 1 2 * X 2 2 2 + hf * hf * h * h1 * Q 1 2 * X 2 3 3 - hf * h * h1 * Q 1 3 * X 1 1 3 + hf * hf * h * h1 * Q 1 3 * X 3 1 1 + hf * hf * h * h1 * Q 1 3 * X 3 2 2 + hf * hf * h * h1 * Q 1 3 * X 3 3 3 - hf * hf * h * h1 * Q 2 2 * X 1 2 2 - hf * h * h1 * Q 2 3 * X 1 2 3 - hf * hf * h * h1 * Q 3 3 * X 1 3 3) * he

/-- 表の値を代入する（計算用） -/
local macro "frame_calc9" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [ric, pj, Fin.sum_univ_four, (dup_v00 $s $hU $he $hh), (dup_v11 $s $hU $he $hh), (dup_v20 $s $hU $he $hh), 
    (dup_v21 $s $hU $he $hh), (dup_v22 $s $hU $he $hh), (dup_v23 $s $hU $he $hh), (dup_v33 $s $hU $he $hh), 
    (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), 
    (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), 
    (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), 
    (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), 
    st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, zero_add, sub_zero, 
    zero_sub])

theorem ric_v02 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 0 2 = hf * e * h1 * X 1 1 2 - hf * e * h1 * X 2 1 1 - hf * e * h1 * X 2 3 3 + hf * e * h1 * X 3 2 3 := by
  frame_calc9 s hU he hh <;>
      linear_combination (-hf * hf * h * h1 * Q 1 1 * X 2 1 1 + hf * hf * h * h1 * Q 1 2 * X 1 1 1 + hf * hf * h * h1 * Q 1 2 * X 1 2 2 + hf * hf * h * h1 * Q 1 2 * X 1 3 3 - hf * h * h1 * Q 1 2 * X 2 1 2 - hf * h * h1 * Q 1 3 * X 2 1 3 + hf * hf * h * h1 * Q 2 2 * X 2 1 1 + hf * hf * h * h1 * Q 2 2 * X 2 3 3 - hf * h * h1 * Q 2 3 * X 2 2 3 + hf * hf * h * h1 * Q 2 3 * X 3 1 1 + hf * hf * h * h1 * Q 2 3 * X 3 2 2 + hf * hf * h * h1 * Q 2 3 * X 3 3 3 - hf * hf * h * h1 * Q 3 3 * X 2 3 3) * he

/-- 表の値を代入する（計算用） -/
local macro "frame_calc10" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [ric, pj, Fin.sum_univ_four, (dup_v00 $s $hU $he $hh), (dup_v11 $s $hU $he $hh), (dup_v22 $s $hU $he $hh), 
    (dup_v30 $s $hU $he $hh), (dup_v31 $s $hU $he $hh), (dup_v32 $s $hU $he $hh), (dup_v33 $s $hU $he $hh), 
    (up_v00 $s $hU $he $hh), (up_v01 $s $hU $he $hh), (up_v02 $s $hU $he $hh), (up_v03 $s $hU $he $hh), 
    (up_v10 $s $hU $he $hh), (up_v11 $s $hU $he $hh), (up_v12 $s $hU $he $hh), (up_v13 $s $hU $he $hh), 
    (up_v20 $s $hU $he $hh), (up_v21 $s $hU $he $hh), (up_v22 $s $hU $he $hh), (up_v23 $s $hU $he $hh), 
    (up_v30 $s $hU $he $hh), (up_v31 $s $hU $he $hh), (up_v32 $s $hU $he $hh), (up_v33 $s $hU $he $hh), 
    st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, zero_add, sub_zero, 
    zero_sub])

theorem ric_v03 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 0 3 = hf * e * h1 * X 1 1 3 + hf * e * h1 * X 2 2 3 - hf * e * h1 * X 3 1 1 - hf * e * h1 * X 3 2 2 := by
  frame_calc10 s hU he hh <;>
      linear_combination (-hf * hf * h * h1 * Q 1 1 * X 3 1 1 - hf * h * h1 * Q 1 2 * X 3 1 2 + hf * hf * h * h1 * Q 1 3 * X 1 1 1 + hf * hf * h * h1 * Q 1 3 * X 1 2 2 + hf * hf * h * h1 * Q 1 3 * X 1 3 3 - hf * h * h1 * Q 1 3 * X 3 1 3 - hf * hf * h * h1 * Q 2 2 * X 3 2 2 + hf * hf * h * h1 * Q 2 3 * X 2 1 1 + hf * hf * h * h1 * Q 2 3 * X 2 2 2 + hf * hf * h * h1 * Q 2 3 * X 2 3 3 - hf * h * h1 * Q 2 3 * X 3 2 3 + hf * hf * h * h1 * Q 3 3 * X 3 1 1 + hf * hf * h * h1 * Q 3 3 * X 3 2 2) * he

theorem ric_v10 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 1 0 = -hf * e * h1 * X 1 2 2 - hf * e * h1 * X 1 3 3 + hf * e * h1 * X 2 1 2 + hf * e * h1 * X 3 1 3 := by
  frame_calc7 s hU he hh <;>
      linear_combination (hf * hf * h * h1 * Q 1 1 * X 1 2 2 + hf * hf * h * h1 * Q 1 1 * X 1 3 3 - hf * h * h1 * Q 1 2 * X 1 1 2 + hf * hf * h * h1 * Q 1 2 * X 2 1 1 + hf * hf * h * h1 * Q 1 2 * X 2 2 2 + hf * hf * h * h1 * Q 1 2 * X 2 3 3 - hf * h * h1 * Q 1 3 * X 1 1 3 + hf * hf * h * h1 * Q 1 3 * X 3 1 1 + hf * hf * h * h1 * Q 1 3 * X 3 2 2 + hf * hf * h * h1 * Q 1 3 * X 3 3 3 - hf * hf * h * h1 * Q 2 2 * X 1 2 2 - hf * h * h1 * Q 2 3 * X 1 2 3 - hf * hf * h * h1 * Q 3 3 * X 1 3 3) * he

theorem ric_v11 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 1 1 = 3 * hf * hf * e * Ui * U1 * h1 * Q 1 1 + hf * hf * e * Ui * U1 * h1 * Q 2 2 + hf * hf * e * Ui * U1 * h1 * Q 3 3 + hf * e * Ui * U2 * h * Q 1 1 + 4 * e * h * Q 1 1 - 2 * e * h * Q 2 2 - 2 * e * h * Q 3 3 + 4 * e * h * X 2 1 3 - 4 * e * h * X 3 1 2 - hf * e * h * Y 1 1 2 2 - hf * e * h * Y 1 1 3 3 + e * h * Y 2 1 1 2 - hf * e * h * Y 2 2 1 1 + e * h * Y 3 1 1 3 - hf * e * h * Y 3 3 1 1 + hf * e * h2 * Q 1 1 + hf * Ui * U2 + 2 := by
  frame_calc8 s hU he hh <;>
      linear_combination (-hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 1 1 + hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 2 2 + hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 3 3 - hf * Ui * U1 * h * h1 * Q 1 2 * Q 1 2 - hf * Ui * U1 * h * h1 * Q 1 3 * Q 1 3 + 2 * h * h * Q 1 1 * Q 1 1 - 2 * h * h * Q 1 1 * Q 2 2 - 2 * h * h * Q 1 1 * Q 3 3 + 2 * h * h * Q 1 1 * X 2 1 3 - 2 * h * h * Q 1 1 * X 3 1 2 + 4 * h * h * Q 1 2 * Q 1 2 - 2 * h * h * Q 1 2 * X 1 1 3 + 2 * h * h * Q 1 2 * X 3 1 1 - h * h * Q 1 2 * X 3 2 2 - h * h * Q 1 2 * X 3 3 3 + 4 * h * h * Q 1 3 * Q 1 3 + 2 * h * h * Q 1 3 * X 1 1 2 - 2 * h * h * Q 1 3 * X 2 1 1 + h * h * Q 1 3 * X 2 2 2 + h * h * Q 1 3 * X 2 3 3 + 2 * h * h * Q 2 2 * Q 3 3 + h * h * Q 2 2 * X 1 2 3 - h * h * Q 2 2 * X 2 1 3 + h * h * Q 2 2 * X 3 1 2 - 2 * h * h * Q 2 3 * Q 2 3 - h * h * Q 2 3 * X 1 2 2 + h * h * Q 2 3 * X 1 3 3 - h * h * Q 3 3 * X 1 2 3 - h * h * Q 3 3 * X 2 1 3 + h * h * Q 3 3 * X 3 1 2 + hf * hf * h * h * X 1 1 1 * X 1 2 2 + hf * hf * h * h * X 1 1 1 * X 1 3 3 - hf * h * h * X 1 1 2 * X 2 1 1 + hf * h * h * X 1 1 2 * X 2 2 2 + hf * h * h * X 1 1 2 * X 2 3 3 - hf * h * h * X 1 1 3 * X 3 1 1 + hf * h * h * X 1 1 3 * X 3 2 2 + hf * h * h * X 1 1 3 * X 3 3 3 - hf * hf * h * h * X 1 2 2 * X 1 2 2 - hf * h * h * X 1 2 3 * X 1 2 3 - hf * hf * h * h * X 1 3 3 * X 1 3 3 + hf * hf * h * h * X 2 1 1 * X 2 1 1 - hf * hf * h * h * X 2 1 1 * X 2 2 2 - hf * hf * h * h * X 2 1 1 * X 2 3 3 + hf * h * h * X 2 1 3 * X 2 1 3 - h * h * X 2 1 3 * X 3 1 2 + hf * hf * h * h * X 3 1 1 * X 3 1 1 - hf * hf * h * h * X 3 1 1 * X 3 2 2 - hf * hf * h * h * X 3 1 1 * X 3 3 3 + hf * h * h * X 3 1 2 * X 3 1 2 - hf * hf * h1 * h1 * Q 1 1 * Q 1 1 + hf * hf * h1 * h1 * Q 1 1 * Q 2 2 + hf * hf * h1 * h1 * Q 1 1 * Q 3 3 - hf * h1 * h1 * Q 1 2 * Q 1 2 - hf * h1 * h1 * Q 1 3 * Q 1 3) * he

theorem ric_v12 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 1 2 = hf * e * Ui * U1 * h1 * Q 1 2 + hf * e * Ui * U2 * h * Q 1 2 + 6 * e * h * Q 1 2 - 2 * e * h * X 1 1 3 + 2 * e * h * X 2 2 3 + 5 * hf * e * h * X 3 1 1 - 3 * hf * e * h * X 3 2 2 + hf * e * h * X 3 3 3 + hf * e * h * Y 1 2 1 1 - hf * e * h * Y 2 1 1 1 - hf * e * h * Y 2 1 3 3 + hf * e * h * Y 3 1 2 3 + hf * e * h * Y 3 2 1 3 - hf * e * h * Y 3 3 1 2 + hf * e * h2 * Q 1 2 := by
  frame_calc9 s hU he hh <;>
      linear_combination (-hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 1 2 - hf * hf * Ui * U1 * h * h1 * Q 1 2 * Q 2 2 + hf * hf * Ui * U1 * h * h1 * Q 1 2 * Q 3 3 - hf * Ui * U1 * h * h1 * Q 1 3 * Q 2 3 + 2 * h * h * Q 1 1 * Q 1 2 + h * h * Q 1 1 * X 2 2 3 - hf * h * h * Q 1 1 * X 3 2 2 + hf * h * h * Q 1 1 * X 3 3 3 + 2 * h * h * Q 1 2 * Q 2 2 - 4 * h * h * Q 1 2 * Q 3 3 - 2 * h * h * Q 1 2 * X 1 2 3 + 2 * h * h * Q 1 2 * X 2 1 3 + 6 * h * h * Q 1 3 * Q 2 3 + h * h * Q 1 3 * X 1 2 2 - h * h * Q 1 3 * X 1 3 3 - 2 * h * h * Q 1 3 * X 2 1 2 - h * h * Q 2 2 * X 1 1 3 + hf * h * h * Q 2 2 * X 3 1 1 - hf * h * h * Q 2 2 * X 3 3 3 + 2 * h * h * Q 2 3 * X 1 1 2 - h * h * Q 2 3 * X 2 1 1 + h * h * Q 2 3 * X 2 3 3 + h * h * Q 3 3 * X 1 1 3 - h * h * Q 3 3 * X 2 2 3 - hf * h * h * Q 3 3 * X 3 1 1 + hf * h * h * Q 3 3 * X 3 2 2 + hf * h * h * X 1 1 2 * X 1 2 2 - h * h * X 1 1 2 * X 2 1 2 + hf * h * h * X 1 1 3 * X 1 2 3 - hf * h * h * X 1 1 3 * X 2 1 3 - hf * h * h * X 1 1 3 * X 3 1 2 + hf * hf * h * h * X 1 2 2 * X 2 3 3 - hf * h * h * X 1 2 3 * X 2 2 3 - hf * hf * h * h * X 1 2 3 * X 3 1 1 + hf * hf * h * h * X 1 2 3 * X 3 2 2 + hf * hf * h * h * X 1 2 3 * X 3 3 3 + hf * hf * h * h * X 1 3 3 * X 2 1 1 - hf * hf * h * h * X 1 3 3 * X 2 3 3 + hf * h * h * X 2 1 1 * X 2 1 2 + hf * h * h * X 2 1 3 * X 2 2 3 + hf * hf * h * h * X 2 1 3 * X 3 1 1 - hf * hf * h * h * X 2 1 3 * X 3 2 2 + hf * hf * h * h * X 2 1 3 * X 3 3 3 - hf * h * h * X 2 2 3 * X 3 1 2 + hf * hf * h * h * X 3 1 1 * X 3 1 2 + hf * hf * h * h * X 3 1 2 * X 3 2 2 - hf * hf * h * h * X 3 1 2 * X 3 3 3 - hf * hf * h1 * h1 * Q 1 1 * Q 1 2 - hf * hf * h1 * h1 * Q 1 2 * Q 2 2 + hf * hf * h1 * h1 * Q 1 2 * Q 3 3 - hf * h1 * h1 * Q 1 3 * Q 2 3) * he

theorem ric_v13 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 1 3 = hf * e * Ui * U1 * h1 * Q 1 3 + hf * e * Ui * U2 * h * Q 1 3 + 6 * e * h * Q 1 3 + 2 * e * h * X 1 1 2 - 5 * hf * e * h * X 2 1 1 - hf * e * h * X 2 2 2 + 3 * hf * e * h * X 2 3 3 - 2 * e * h * X 3 2 3 + hf * e * h * Y 1 3 1 1 + hf * e * h * Y 2 1 2 3 - hf * e * h * Y 2 2 1 3 + hf * e * h * Y 2 3 1 2 - hf * e * h * Y 3 1 1 1 - hf * e * h * Y 3 1 2 2 + hf * e * h2 * Q 1 3 := by
  frame_calc10 s hU he hh <;>
      linear_combination (-hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 1 3 - hf * Ui * U1 * h * h1 * Q 1 2 * Q 2 3 + hf * hf * Ui * U1 * h * h1 * Q 1 3 * Q 2 2 - hf * hf * Ui * U1 * h * h1 * Q 1 3 * Q 3 3 + 2 * h * h * Q 1 1 * Q 1 3 - hf * h * h * Q 1 1 * X 2 2 2 + hf * h * h * Q 1 1 * X 2 3 3 - h * h * Q 1 1 * X 3 2 3 + 6 * h * h * Q 1 2 * Q 2 3 + h * h * Q 1 2 * X 1 2 2 - h * h * Q 1 2 * X 1 3 3 + 2 * h * h * Q 1 2 * X 3 1 3 - 4 * h * h * Q 1 3 * Q 2 2 + 2 * h * h * Q 1 3 * Q 3 3 + 2 * h * h * Q 1 3 * X 1 2 3 - 2 * h * h * Q 1 3 * X 3 1 2 - h * h * Q 2 2 * X 1 1 2 + hf * h * h * Q 2 2 * X 2 1 1 - hf * h * h * Q 2 2 * X 2 3 3 + h * h * Q 2 2 * X 3 2 3 - 2 * h * h * Q 2 3 * X 1 1 3 + h * h * Q 2 3 * X 3 1 1 - h * h * Q 2 3 * X 3 2 2 + h * h * Q 3 3 * X 1 1 2 - hf * h * h * Q 3 3 * X 2 1 1 + hf * h * h * Q 3 3 * X 2 2 2 + hf * h * h * X 1 1 2 * X 1 2 3 - hf * h * h * X 1 1 2 * X 2 1 3 - hf * h * h * X 1 1 2 * X 3 1 2 + hf * h * h * X 1 1 3 * X 1 3 3 - h * h * X 1 1 3 * X 3 1 3 + hf * hf * h * h * X 1 2 2 * X 3 1 1 - hf * hf * h * h * X 1 2 2 * X 3 2 2 - hf * hf * h * h * X 1 2 3 * X 2 1 1 + hf * hf * h * h * X 1 2 3 * X 2 2 2 + hf * hf * h * h * X 1 2 3 * X 2 3 3 - hf * h * h * X 1 2 3 * X 3 2 3 + hf * hf * h * h * X 1 3 3 * X 3 2 2 + hf * hf * h * h * X 2 1 1 * X 2 1 3 + hf * hf * h * h * X 2 1 1 * X 3 1 2 - hf * hf * h * h * X 2 1 3 * X 2 2 2 + hf * hf * h * h * X 2 1 3 * X 2 3 3 - hf * h * h * X 2 1 3 * X 3 2 3 + hf * hf * h * h * X 2 2 2 * X 3 1 2 - hf * hf * h * h * X 2 3 3 * X 3 1 2 + hf * h * h * X 3 1 1 * X 3 1 3 + hf * h * h * X 3 1 2 * X 3 2 3 - hf * hf * h1 * h1 * Q 1 1 * Q 1 3 - hf * h1 * h1 * Q 1 2 * Q 2 3 + hf * hf * h1 * h1 * Q 1 3 * Q 2 2 - hf * hf * h1 * h1 * Q 1 3 * Q 3 3) * he

theorem ric_v20 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 2 0 = hf * e * h1 * X 1 1 2 - hf * e * h1 * X 2 1 1 - hf * e * h1 * X 2 3 3 + hf * e * h1 * X 3 2 3 := by
  frame_calc7 s hU he hh <;>
      linear_combination (-hf * hf * h * h1 * Q 1 1 * X 2 1 1 + hf * hf * h * h1 * Q 1 2 * X 1 1 1 + hf * hf * h * h1 * Q 1 2 * X 1 2 2 + hf * hf * h * h1 * Q 1 2 * X 1 3 3 - hf * h * h1 * Q 1 2 * X 2 1 2 - hf * h * h1 * Q 1 3 * X 2 1 3 + hf * hf * h * h1 * Q 2 2 * X 2 1 1 + hf * hf * h * h1 * Q 2 2 * X 2 3 3 - hf * h * h1 * Q 2 3 * X 2 2 3 + hf * hf * h * h1 * Q 2 3 * X 3 1 1 + hf * hf * h * h1 * Q 2 3 * X 3 2 2 + hf * hf * h * h1 * Q 2 3 * X 3 3 3 - hf * hf * h * h1 * Q 3 3 * X 2 3 3) * he

theorem ric_v21 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 2 1 = hf * e * Ui * U1 * h1 * Q 1 2 + hf * e * Ui * U2 * h * Q 1 2 + 6 * e * h * Q 1 2 - 2 * e * h * X 1 1 3 + 2 * e * h * X 2 2 3 + 3 * hf * e * h * X 3 1 1 - 5 * hf * e * h * X 3 2 2 - hf * e * h * X 3 3 3 - hf * e * h * Y 1 2 2 2 - hf * e * h * Y 1 2 3 3 + hf * e * h * Y 2 1 2 2 + hf * e * h * Y 3 1 2 3 + hf * e * h * Y 3 2 1 3 - hf * e * h * Y 3 3 1 2 + hf * e * h2 * Q 1 2 := by
  frame_calc8 s hU he hh <;>
      linear_combination (-hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 1 2 - hf * hf * Ui * U1 * h * h1 * Q 1 2 * Q 2 2 + hf * hf * Ui * U1 * h * h1 * Q 1 2 * Q 3 3 - hf * Ui * U1 * h * h1 * Q 1 3 * Q 2 3 + 2 * h * h * Q 1 1 * Q 1 2 + h * h * Q 1 1 * X 2 2 3 - hf * h * h * Q 1 1 * X 3 2 2 + hf * h * h * Q 1 1 * X 3 3 3 + 2 * h * h * Q 1 2 * Q 2 2 - 4 * h * h * Q 1 2 * Q 3 3 - 2 * h * h * Q 1 2 * X 1 2 3 + 2 * h * h * Q 1 2 * X 2 1 3 + 6 * h * h * Q 1 3 * Q 2 3 + h * h * Q 1 3 * X 1 2 2 - h * h * Q 1 3 * X 1 3 3 - 2 * h * h * Q 1 3 * X 2 1 2 - h * h * Q 2 2 * X 1 1 3 + hf * h * h * Q 2 2 * X 3 1 1 - hf * h * h * Q 2 2 * X 3 3 3 + 2 * h * h * Q 2 3 * X 1 1 2 - h * h * Q 2 3 * X 2 1 1 + h * h * Q 2 3 * X 2 3 3 + h * h * Q 3 3 * X 1 1 3 - h * h * Q 3 3 * X 2 2 3 - hf * h * h * Q 3 3 * X 3 1 1 + hf * h * h * Q 3 3 * X 3 2 2 + hf * h * h * X 1 1 2 * X 1 2 2 - h * h * X 1 1 2 * X 2 1 2 + hf * h * h * X 1 1 3 * X 1 2 3 - hf * h * h * X 1 1 3 * X 2 1 3 - hf * h * h * X 1 1 3 * X 3 1 2 + hf * hf * h * h * X 1 2 2 * X 2 3 3 - hf * h * h * X 1 2 3 * X 2 2 3 - hf * hf * h * h * X 1 2 3 * X 3 1 1 + hf * hf * h * h * X 1 2 3 * X 3 2 2 + hf * hf * h * h * X 1 2 3 * X 3 3 3 + hf * hf * h * h * X 1 3 3 * X 2 1 1 - hf * hf * h * h * X 1 3 3 * X 2 3 3 + hf * h * h * X 2 1 1 * X 2 1 2 + hf * h * h * X 2 1 3 * X 2 2 3 + hf * hf * h * h * X 2 1 3 * X 3 1 1 - hf * hf * h * h * X 2 1 3 * X 3 2 2 + hf * hf * h * h * X 2 1 3 * X 3 3 3 - hf * h * h * X 2 2 3 * X 3 1 2 + hf * hf * h * h * X 3 1 1 * X 3 1 2 + hf * hf * h * h * X 3 1 2 * X 3 2 2 - hf * hf * h * h * X 3 1 2 * X 3 3 3 - hf * hf * h1 * h1 * Q 1 1 * Q 1 2 - hf * hf * h1 * h1 * Q 1 2 * Q 2 2 + hf * hf * h1 * h1 * Q 1 2 * Q 3 3 - hf * h1 * h1 * Q 1 3 * Q 2 3) * he

theorem ric_v22 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 2 2 = hf * hf * e * Ui * U1 * h1 * Q 1 1 + 3 * hf * hf * e * Ui * U1 * h1 * Q 2 2 + hf * hf * e * Ui * U1 * h1 * Q 3 3 + hf * e * Ui * U2 * h * Q 2 2 - 2 * e * h * Q 1 1 + 4 * e * h * Q 2 2 - 2 * e * h * Q 3 3 - 4 * e * h * X 1 2 3 + 4 * e * h * X 3 1 2 - hf * e * h * Y 1 1 2 2 + e * h * Y 1 2 1 2 - hf * e * h * Y 2 2 1 1 - hf * e * h * Y 2 2 3 3 + e * h * Y 3 2 2 3 - hf * e * h * Y 3 3 2 2 + hf * e * h2 * Q 2 2 + hf * Ui * U2 + 2 := by
  frame_calc9 s hU he hh <;>
      linear_combination (hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 2 2 - hf * Ui * U1 * h * h1 * Q 1 2 * Q 1 2 - hf * hf * Ui * U1 * h * h1 * Q 2 2 * Q 2 2 + hf * hf * Ui * U1 * h * h1 * Q 2 2 * Q 3 3 - hf * Ui * U1 * h * h1 * Q 2 3 * Q 2 3 - 2 * h * h * Q 1 1 * Q 2 2 + 2 * h * h * Q 1 1 * Q 3 3 + h * h * Q 1 1 * X 1 2 3 - h * h * Q 1 1 * X 2 1 3 - h * h * Q 1 1 * X 3 1 2 + 4 * h * h * Q 1 2 * Q 1 2 + 2 * h * h * Q 1 2 * X 2 2 3 + h * h * Q 1 2 * X 3 1 1 - 2 * h * h * Q 1 2 * X 3 2 2 + h * h * Q 1 2 * X 3 3 3 - 2 * h * h * Q 1 3 * Q 1 3 + h * h * Q 1 3 * X 2 1 1 - h * h * Q 1 3 * X 2 3 3 + 2 * h * h * Q 2 2 * Q 2 2 - 2 * h * h * Q 2 2 * Q 3 3 - 2 * h * h * Q 2 2 * X 1 2 3 + 2 * h * h * Q 2 2 * X 3 1 2 + 4 * h * h * Q 2 3 * Q 2 3 - h * h * Q 2 3 * X 1 1 1 + 2 * h * h * Q 2 3 * X 1 2 2 - h * h * Q 2 3 * X 1 3 3 - 2 * h * h * Q 2 3 * X 2 1 2 + h * h * Q 3 3 * X 1 2 3 + h * h * Q 3 3 * X 2 1 3 - h * h * Q 3 3 * X 3 1 2 - hf * hf * h * h * X 1 1 1 * X 1 2 2 + hf * h * h * X 1 1 1 * X 2 1 2 + hf * hf * h * h * X 1 2 2 * X 1 2 2 - hf * hf * h * h * X 1 2 2 * X 1 3 3 - hf * h * h * X 1 2 2 * X 2 1 2 + hf * h * h * X 1 2 3 * X 1 2 3 - h * h * X 1 2 3 * X 3 1 2 + hf * h * h * X 1 3 3 * X 2 1 2 - hf * hf * h * h * X 2 1 1 * X 2 1 1 + hf * hf * h * h * X 2 1 1 * X 2 2 2 - hf * h * h * X 2 1 3 * X 2 1 3 + hf * hf * h * h * X 2 2 2 * X 2 3 3 + hf * h * h * X 2 2 3 * X 3 1 1 - hf * h * h * X 2 2 3 * X 3 2 2 + hf * h * h * X 2 2 3 * X 3 3 3 - hf * hf * h * h * X 2 3 3 * X 2 3 3 - hf * hf * h * h * X 3 1 1 * X 3 2 2 + hf * h * h * X 3 1 2 * X 3 1 2 + hf * hf * h * h * X 3 2 2 * X 3 2 2 - hf * hf * h * h * X 3 2 2 * X 3 3 3 + hf * hf * h1 * h1 * Q 1 1 * Q 2 2 - hf * h1 * h1 * Q 1 2 * Q 1 2 - hf * hf * h1 * h1 * Q 2 2 * Q 2 2 + hf * hf * h1 * h1 * Q 2 2 * Q 3 3 - hf * h1 * h1 * Q 2 3 * Q 2 3) * he

theorem ric_v23 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 2 3 = hf * e * Ui * U1 * h1 * Q 2 3 + hf * e * Ui * U2 * h * Q 2 3 + 6 * e * h * Q 2 3 + hf * e * h * X 1 1 1 + 5 * hf * e * h * X 1 2 2 - 3 * hf * e * h * X 1 3 3 - 2 * e * h * X 2 1 2 + 2 * e * h * X 3 1 3 - hf * e * h * Y 1 1 2 3 + hf * e * h * Y 1 2 1 3 + hf * e * h * Y 1 3 1 2 + hf * e * h * Y 2 3 2 2 - hf * e * h * Y 3 2 1 1 - hf * e * h * Y 3 2 2 2 + hf * e * h2 * Q 2 3 := by
  frame_calc10 s hU he hh <;>
      linear_combination (hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 2 3 - hf * Ui * U1 * h * h1 * Q 1 2 * Q 1 3 - hf * hf * Ui * U1 * h * h1 * Q 2 2 * Q 2 3 - hf * hf * Ui * U1 * h * h1 * Q 2 3 * Q 3 3 - 4 * h * h * Q 1 1 * Q 2 3 - hf * h * h * Q 1 1 * X 1 2 2 + hf * h * h * Q 1 1 * X 1 3 3 + h * h * Q 1 1 * X 2 1 2 - h * h * Q 1 1 * X 3 1 3 + 6 * h * h * Q 1 2 * Q 1 3 - h * h * Q 1 2 * X 2 1 1 + h * h * Q 1 2 * X 2 3 3 - 2 * h * h * Q 1 2 * X 3 2 3 + 2 * h * h * Q 1 3 * X 2 2 3 + h * h * Q 1 3 * X 3 1 1 - h * h * Q 1 3 * X 3 2 2 + 2 * h * h * Q 2 2 * Q 2 3 + hf * h * h * Q 2 2 * X 1 1 1 - hf * h * h * Q 2 2 * X 1 3 3 + h * h * Q 2 2 * X 3 1 3 + 2 * h * h * Q 2 3 * Q 3 3 - 2 * h * h * Q 2 3 * X 2 1 3 + 2 * h * h * Q 2 3 * X 3 1 2 - hf * h * h * Q 3 3 * X 1 1 1 + hf * h * h * Q 3 3 * X 1 2 2 - h * h * Q 3 3 * X 2 1 2 - hf * hf * h * h * X 1 1 1 * X 1 2 3 + hf * hf * h * h * X 1 1 1 * X 2 1 3 + hf * hf * h * h * X 1 1 1 * X 3 1 2 + hf * hf * h * h * X 1 2 2 * X 1 2 3 - hf * hf * h * h * X 1 2 2 * X 2 1 3 + hf * hf * h * h * X 1 2 2 * X 3 1 2 + hf * hf * h * h * X 1 2 3 * X 1 3 3 - hf * h * h * X 1 2 3 * X 2 1 2 - hf * h * h * X 1 2 3 * X 3 1 3 + hf * hf * h * h * X 1 3 3 * X 2 1 3 - hf * hf * h * h * X 1 3 3 * X 3 1 2 - hf * hf * h * h * X 2 1 1 * X 3 1 1 + hf * hf * h * h * X 2 1 1 * X 3 2 2 + hf * h * h * X 2 1 2 * X 2 1 3 - hf * h * h * X 2 1 2 * X 3 1 2 - hf * h * h * X 2 1 3 * X 3 1 3 + hf * h * h * X 2 2 3 * X 2 3 3 - h * h * X 2 2 3 * X 3 2 3 + hf * hf * h * h * X 2 3 3 * X 3 1 1 + hf * h * h * X 3 1 2 * X 3 1 3 + hf * h * h * X 3 2 2 * X 3 2 3 + hf * hf * h1 * h1 * Q 1 1 * Q 2 3 - hf * h1 * h1 * Q 1 2 * Q 1 3 - hf * hf * h1 * h1 * Q 2 2 * Q 2 3 - hf * hf * h1 * h1 * Q 2 3 * Q 3 3) * he

theorem ric_v30 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 3 0 = hf * e * h1 * X 1 1 3 + hf * e * h1 * X 2 2 3 - hf * e * h1 * X 3 1 1 - hf * e * h1 * X 3 2 2 := by
  frame_calc7 s hU he hh <;>
      linear_combination (-hf * hf * h * h1 * Q 1 1 * X 3 1 1 - hf * h * h1 * Q 1 2 * X 3 1 2 + hf * hf * h * h1 * Q 1 3 * X 1 1 1 + hf * hf * h * h1 * Q 1 3 * X 1 2 2 + hf * hf * h * h1 * Q 1 3 * X 1 3 3 - hf * h * h1 * Q 1 3 * X 3 1 3 - hf * hf * h * h1 * Q 2 2 * X 3 2 2 + hf * hf * h * h1 * Q 2 3 * X 2 1 1 + hf * hf * h * h1 * Q 2 3 * X 2 2 2 + hf * hf * h * h1 * Q 2 3 * X 2 3 3 - hf * h * h1 * Q 2 3 * X 3 2 3 + hf * hf * h * h1 * Q 3 3 * X 3 1 1 + hf * hf * h * h1 * Q 3 3 * X 3 2 2) * he

theorem ric_v31 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 3 1 = hf * e * Ui * U1 * h1 * Q 1 3 + hf * e * Ui * U2 * h * Q 1 3 + 6 * e * h * Q 1 3 + 2 * e * h * X 1 1 2 - 3 * hf * e * h * X 2 1 1 + hf * e * h * X 2 2 2 + 5 * hf * e * h * X 2 3 3 - 2 * e * h * X 3 2 3 - hf * e * h * Y 1 3 2 2 - hf * e * h * Y 1 3 3 3 + hf * e * h * Y 2 1 2 3 - hf * e * h * Y 2 2 1 3 + hf * e * h * Y 2 3 1 2 + hf * e * h * Y 3 1 3 3 + hf * e * h2 * Q 1 3 := by
  frame_calc8 s hU he hh <;>
      linear_combination (-hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 1 3 - hf * Ui * U1 * h * h1 * Q 1 2 * Q 2 3 + hf * hf * Ui * U1 * h * h1 * Q 1 3 * Q 2 2 - hf * hf * Ui * U1 * h * h1 * Q 1 3 * Q 3 3 + 2 * h * h * Q 1 1 * Q 1 3 - hf * h * h * Q 1 1 * X 2 2 2 + hf * h * h * Q 1 1 * X 2 3 3 - h * h * Q 1 1 * X 3 2 3 + 6 * h * h * Q 1 2 * Q 2 3 + h * h * Q 1 2 * X 1 2 2 - h * h * Q 1 2 * X 1 3 3 + 2 * h * h * Q 1 2 * X 3 1 3 - 4 * h * h * Q 1 3 * Q 2 2 + 2 * h * h * Q 1 3 * Q 3 3 + 2 * h * h * Q 1 3 * X 1 2 3 - 2 * h * h * Q 1 3 * X 3 1 2 - h * h * Q 2 2 * X 1 1 2 + hf * h * h * Q 2 2 * X 2 1 1 - hf * h * h * Q 2 2 * X 2 3 3 + h * h * Q 2 2 * X 3 2 3 - 2 * h * h * Q 2 3 * X 1 1 3 + h * h * Q 2 3 * X 3 1 1 - h * h * Q 2 3 * X 3 2 2 + h * h * Q 3 3 * X 1 1 2 - hf * h * h * Q 3 3 * X 2 1 1 + hf * h * h * Q 3 3 * X 2 2 2 + hf * h * h * X 1 1 2 * X 1 2 3 - hf * h * h * X 1 1 2 * X 2 1 3 - hf * h * h * X 1 1 2 * X 3 1 2 + hf * h * h * X 1 1 3 * X 1 3 3 - h * h * X 1 1 3 * X 3 1 3 + hf * hf * h * h * X 1 2 2 * X 3 1 1 - hf * hf * h * h * X 1 2 2 * X 3 2 2 - hf * hf * h * h * X 1 2 3 * X 2 1 1 + hf * hf * h * h * X 1 2 3 * X 2 2 2 + hf * hf * h * h * X 1 2 3 * X 2 3 3 - hf * h * h * X 1 2 3 * X 3 2 3 + hf * hf * h * h * X 1 3 3 * X 3 2 2 + hf * hf * h * h * X 2 1 1 * X 2 1 3 + hf * hf * h * h * X 2 1 1 * X 3 1 2 - hf * hf * h * h * X 2 1 3 * X 2 2 2 + hf * hf * h * h * X 2 1 3 * X 2 3 3 - hf * h * h * X 2 1 3 * X 3 2 3 + hf * hf * h * h * X 2 2 2 * X 3 1 2 - hf * hf * h * h * X 2 3 3 * X 3 1 2 + hf * h * h * X 3 1 1 * X 3 1 3 + hf * h * h * X 3 1 2 * X 3 2 3 - hf * hf * h1 * h1 * Q 1 1 * Q 1 3 - hf * h1 * h1 * Q 1 2 * Q 2 3 + hf * hf * h1 * h1 * Q 1 3 * Q 2 2 - hf * hf * h1 * h1 * Q 1 3 * Q 3 3) * he

theorem ric_v32 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 3 2 = hf * e * Ui * U1 * h1 * Q 2 3 + hf * e * Ui * U2 * h * Q 2 3 + 6 * e * h * Q 2 3 - hf * e * h * X 1 1 1 + 3 * hf * e * h * X 1 2 2 - 5 * hf * e * h * X 1 3 3 - 2 * e * h * X 2 1 2 + 2 * e * h * X 3 1 3 - hf * e * h * Y 1 1 2 3 + hf * e * h * Y 1 2 1 3 + hf * e * h * Y 1 3 1 2 - hf * e * h * Y 2 3 1 1 - hf * e * h * Y 2 3 3 3 + hf * e * h * Y 3 2 3 3 + hf * e * h2 * Q 2 3 := by
  frame_calc9 s hU he hh <;>
      linear_combination (hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 2 3 - hf * Ui * U1 * h * h1 * Q 1 2 * Q 1 3 - hf * hf * Ui * U1 * h * h1 * Q 2 2 * Q 2 3 - hf * hf * Ui * U1 * h * h1 * Q 2 3 * Q 3 3 - 4 * h * h * Q 1 1 * Q 2 3 - hf * h * h * Q 1 1 * X 1 2 2 + hf * h * h * Q 1 1 * X 1 3 3 + h * h * Q 1 1 * X 2 1 2 - h * h * Q 1 1 * X 3 1 3 + 6 * h * h * Q 1 2 * Q 1 3 - h * h * Q 1 2 * X 2 1 1 + h * h * Q 1 2 * X 2 3 3 - 2 * h * h * Q 1 2 * X 3 2 3 + 2 * h * h * Q 1 3 * X 2 2 3 + h * h * Q 1 3 * X 3 1 1 - h * h * Q 1 3 * X 3 2 2 + 2 * h * h * Q 2 2 * Q 2 3 + hf * h * h * Q 2 2 * X 1 1 1 - hf * h * h * Q 2 2 * X 1 3 3 + h * h * Q 2 2 * X 3 1 3 + 2 * h * h * Q 2 3 * Q 3 3 - 2 * h * h * Q 2 3 * X 2 1 3 + 2 * h * h * Q 2 3 * X 3 1 2 - hf * h * h * Q 3 3 * X 1 1 1 + hf * h * h * Q 3 3 * X 1 2 2 - h * h * Q 3 3 * X 2 1 2 - hf * hf * h * h * X 1 1 1 * X 1 2 3 + hf * hf * h * h * X 1 1 1 * X 2 1 3 + hf * hf * h * h * X 1 1 1 * X 3 1 2 + hf * hf * h * h * X 1 2 2 * X 1 2 3 - hf * hf * h * h * X 1 2 2 * X 2 1 3 + hf * hf * h * h * X 1 2 2 * X 3 1 2 + hf * hf * h * h * X 1 2 3 * X 1 3 3 - hf * h * h * X 1 2 3 * X 2 1 2 - hf * h * h * X 1 2 3 * X 3 1 3 + hf * hf * h * h * X 1 3 3 * X 2 1 3 - hf * hf * h * h * X 1 3 3 * X 3 1 2 - hf * hf * h * h * X 2 1 1 * X 3 1 1 + hf * hf * h * h * X 2 1 1 * X 3 2 2 + hf * h * h * X 2 1 2 * X 2 1 3 - hf * h * h * X 2 1 2 * X 3 1 2 - hf * h * h * X 2 1 3 * X 3 1 3 + hf * h * h * X 2 2 3 * X 2 3 3 - h * h * X 2 2 3 * X 3 2 3 + hf * hf * h * h * X 2 3 3 * X 3 1 1 + hf * h * h * X 3 1 2 * X 3 1 3 + hf * h * h * X 3 2 2 * X 3 2 3 + hf * hf * h1 * h1 * Q 1 1 * Q 2 3 - hf * h1 * h1 * Q 1 2 * Q 1 3 - hf * hf * h1 * h1 * Q 2 2 * Q 2 3 - hf * hf * h1 * h1 * Q 2 3 * Q 3 3) * he

theorem ric_v33 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) :
    ric hf PJ 3 3 = hf * hf * e * Ui * U1 * h1 * Q 1 1 + hf * hf * e * Ui * U1 * h1 * Q 2 2 + 3 * hf * hf * e * Ui * U1 * h1 * Q 3 3 + hf * e * Ui * U2 * h * Q 3 3 - 2 * e * h * Q 1 1 - 2 * e * h * Q 2 2 + 4 * e * h * Q 3 3 + 4 * e * h * X 1 2 3 - 4 * e * h * X 2 1 3 - hf * e * h * Y 1 1 3 3 + e * h * Y 1 3 1 3 - hf * e * h * Y 2 2 3 3 + e * h * Y 2 3 2 3 - hf * e * h * Y 3 3 1 1 - hf * e * h * Y 3 3 2 2 + hf * e * h2 * Q 3 3 + hf * Ui * U2 + 2 := by
  frame_calc10 s hU he hh <;>
      linear_combination (hf * hf * Ui * U1 * h * h1 * Q 1 1 * Q 3 3 - hf * Ui * U1 * h * h1 * Q 1 3 * Q 1 3 + hf * hf * Ui * U1 * h * h1 * Q 2 2 * Q 3 3 - hf * Ui * U1 * h * h1 * Q 2 3 * Q 2 3 - hf * hf * Ui * U1 * h * h1 * Q 3 3 * Q 3 3 + 2 * h * h * Q 1 1 * Q 2 2 - 2 * h * h * Q 1 1 * Q 3 3 - h * h * Q 1 1 * X 1 2 3 + h * h * Q 1 1 * X 2 1 3 + h * h * Q 1 1 * X 3 1 2 - 2 * h * h * Q 1 2 * Q 1 2 - h * h * Q 1 2 * X 3 1 1 + h * h * Q 1 2 * X 3 2 2 + 4 * h * h * Q 1 3 * Q 1 3 - h * h * Q 1 3 * X 2 1 1 - h * h * Q 1 3 * X 2 2 2 + 2 * h * h * Q 1 3 * X 2 3 3 - 2 * h * h * Q 1 3 * X 3 2 3 - 2 * h * h * Q 2 2 * Q 3 3 - h * h * Q 2 2 * X 1 2 3 + h * h * Q 2 2 * X 2 1 3 - h * h * Q 2 2 * X 3 1 2 + 4 * h * h * Q 2 3 * Q 2 3 + h * h * Q 2 3 * X 1 1 1 + h * h * Q 2 3 * X 1 2 2 - 2 * h * h * Q 2 3 * X 1 3 3 + 2 * h * h * Q 2 3 * X 3 1 3 + 2 * h * h * Q 3 3 * Q 3 3 + 2 * h * h * Q 3 3 * X 1 2 3 - 2 * h * h * Q 3 3 * X 2 1 3 - hf * hf * h * h * X 1 1 1 * X 1 3 3 + hf * h * h * X 1 1 1 * X 3 1 3 - hf * hf * h * h * X 1 2 2 * X 1 3 3 + hf * h * h * X 1 2 2 * X 3 1 3 + hf * h * h * X 1 2 3 * X 1 2 3 - h * h * X 1 2 3 * X 2 1 3 + hf * hf * h * h * X 1 3 3 * X 1 3 3 - hf * h * h * X 1 3 3 * X 3 1 3 - hf * hf * h * h * X 2 1 1 * X 2 3 3 + hf * h * h * X 2 1 1 * X 3 2 3 + hf * h * h * X 2 1 3 * X 2 1 3 - hf * hf * h * h * X 2 2 2 * X 2 3 3 + hf * h * h * X 2 2 2 * X 3 2 3 + hf * hf * h * h * X 2 3 3 * X 2 3 3 - hf * h * h * X 2 3 3 * X 3 2 3 - hf * hf * h * h * X 3 1 1 * X 3 1 1 + hf * hf * h * h * X 3 1 1 * X 3 3 3 - hf * h * h * X 3 1 2 * X 3 1 2 - hf * hf * h * h * X 3 2 2 * X 3 2 2 + hf * hf * h * h * X 3 2 2 * X 3 3 3 + hf * hf * h1 * h1 * Q 1 1 * Q 3 3 - hf * h1 * h1 * Q 1 3 * Q 1 3 + hf * hf * h1 * h1 * Q 2 2 * Q 3 3 - hf * h1 * h1 * Q 2 3 * Q 2 3 - hf * hf * h1 * h1 * Q 3 3 * Q 3 3) * he

/-- TT テンソルの 1 階・2 階の微分がみたす関係（定義）：[X_a, X_b] = −2ε_abc X_c、発散 0、トレース 0 とその微分。
    添字は 1, 2, 3 -/
structure TTRel (Q : Fin 4 → Fin 4 → R) (X : Fin 4 → Fin 4 → Fin 4 → R) (Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R) : Prop where
  c01 : ∀ i j, Y 1 2 i j - Y 2 1 i j = -2 * X 3 i j
  c12 : ∀ i j, Y 2 3 i j - Y 3 2 i j = -2 * X 1 i j
  c20 : ∀ i j, Y 3 1 i j - Y 1 3 i j = -2 * X 2 i j
  dv : ∀ j, X 1 1 j + X 2 2 j + X 3 3 j = 0
  ddv : ∀ c j, Y c 1 1 j + Y c 2 2 j + Y c 3 3 j = 0
  tr : Q 1 1 + Q 2 2 + Q 3 3 = 0
  dt : ∀ c, X c 1 1 + X c 2 2 + X c 3 3 = 0
  ddt : ∀ c d, Y c d 1 1 + Y c d 2 2 + Y c d 3 3 = 0

/-- 表の値を代入する（計算用） -/
local macro "frame_calc11" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [scal, pj, Fin.sum_univ_four, (ric_v00 $s $hU $he $hh), (ric_v01 $s $hU $he $hh), (ric_v02 $s $hU $he $hh), 
    (ric_v03 $s $hU $he $hh), (ric_v10 $s $hU $he $hh), (ric_v11 $s $hU $he $hh), (ric_v12 $s $hU $he $hh), 
    (ric_v13 $s $hU $he $hh), (ric_v20 $s $hU $he $hh), (ric_v21 $s $hU $he $hh), (ric_v22 $s $hU $he $hh), 
    (ric_v23 $s $hU $he $hh), (ric_v30 $s $hU $he $hh), (ric_v31 $s $hU $he $hh), (ric_v32 $s $hU $he $hh), 
    (ric_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), mul_zero, zero_mul, add_zero, 
    zero_add, sub_zero, zero_sub])

/-- 種類：定理。スカラー曲率の 1 次の項は 0：R = 背景の値 -/
theorem scal_lin (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    scal hf PJ = -3 * hf * Ui * Ui * Ui * U1 * U1 + 3 * Ui * Ui * U2 + 6 * Ui := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  frame_calc11 s hU he hh <;>
    linear_combination (3 * hf * e * Ui * Ui * U1 * h1) * tr0 + (e * Ui * h) * ddv0 1 + (e * Ui * h) * ddv1 2 + (e * Ui * h) * ddv2 3 + (-2 * e * Ui * h) * tr0 + (-e * Ui * h) * ddt 1 1 + (-e * Ui * h) * ddt 2 2 + (-e * Ui * h) * ddt 3 3 + (e * Ui * h2) * tr0 + (-3 * hf * hf * Ui * Ui * U1 * h * h1 * Q 1 1 * Q 1 1 - hf * Ui * Ui * U1 * h * h1 * Q 1 1 * Q 2 2 - hf * Ui * Ui * U1 * h * h1 * Q 1 1 * Q 3 3 - Ui * Ui * U1 * h * h1 * Q 1 2 * Q 1 2 - Ui * Ui * U1 * h * h1 * Q 1 3 * Q 1 3 - 3 * hf * hf * Ui * Ui * U1 * h * h1 * Q 2 2 * Q 2 2 - hf * Ui * Ui * U1 * h * h1 * Q 2 2 * Q 3 3 - Ui * Ui * U1 * h * h1 * Q 2 3 * Q 2 3 - 3 * hf * hf * Ui * Ui * U1 * h * h1 * Q 3 3 * Q 3 3 - hf * Ui * Ui * U2 * h * h * Q 1 1 * Q 1 1 - Ui * Ui * U2 * h * h * Q 1 2 * Q 1 2 - Ui * Ui * U2 * h * h * Q 1 3 * Q 1 3 - hf * Ui * Ui * U2 * h * h * Q 2 2 * Q 2 2 - Ui * Ui * U2 * h * h * Q 2 3 * Q 2 3 - hf * Ui * Ui * U2 * h * h * Q 3 3 * Q 3 3 - 4 * Ui * h * h * Q 1 1 * Q 1 1 + 4 * Ui * h * h * Q 1 1 * Q 2 2 + 4 * Ui * h * h * Q 1 1 * Q 3 3 - 4 * Ui * h * h * Q 1 1 * X 2 1 3 + 4 * Ui * h * h * Q 1 1 * X 3 1 2 + hf * Ui * h * h * Q 1 1 * Y 1 1 2 2 + hf * Ui * h * h * Q 1 1 * Y 1 1 3 3 - Ui * h * h * Q 1 1 * Y 2 1 1 2 + hf * Ui * h * h * Q 1 1 * Y 2 2 1 1 - Ui * h * h * Q 1 1 * Y 3 1 1 3 + hf * Ui * h * h * Q 1 1 * Y 3 3 1 1 - 12 * Ui * h * h * Q 1 2 * Q 1 2 + 4 * Ui * h * h * Q 1 2 * X 1 1 3 - 4 * Ui * h * h * Q 1 2 * X 2 2 3 - 4 * Ui * h * h * Q 1 2 * X 3 1 1 + 4 * Ui * h * h * Q 1 2 * X 3 2 2 - hf * Ui * h * h * Q 1 2 * Y 1 2 1 1 + hf * Ui * h * h * Q 1 2 * Y 1 2 2 2 + hf * Ui * h * h * Q 1 2 * Y 1 2 3 3 + hf * Ui * h * h * Q 1 2 * Y 2 1 1 1 - hf * Ui * h * h * Q 1 2 * Y 2 1 2 2 + hf * Ui * h * h * Q 1 2 * Y 2 1 3 3 - Ui * h * h * Q 1 2 * Y 3 1 2 3 - Ui * h * h * Q 1 2 * Y 3 2 1 3 + Ui * h * h * Q 1 2 * Y 3 3 1 2 - 12 * Ui * h * h * Q 1 3 * Q 1 3 - 4 * Ui * h * h * Q 1 3 * X 1 1 2 + 4 * Ui * h * h * Q 1 3 * X 2 1 1 - 4 * Ui * h * h * Q 1 3 * X 2 3 3 + 4 * Ui * h * h * Q 1 3 * X 3 2 3 - hf * Ui * h * h * Q 1 3 * Y 1 3 1 1 + hf * Ui * h * h * Q 1 3 * Y 1 3 2 2 + hf * Ui * h * h * Q 1 3 * Y 1 3 3 3 - Ui * h * h * Q 1 3 * Y 2 1 2 3 + Ui * h * h * Q 1 3 * Y 2 2 1 3 - Ui * h * h * Q 1 3 * Y 2 3 1 2 + hf * Ui * h * h * Q 1 3 * Y 3 1 1 1 + hf * Ui * h * h * Q 1 3 * Y 3 1 2 2 - hf * Ui * h * h * Q 1 3 * Y 3 1 3 3 - 4 * Ui * h * h * Q 2 2 * Q 2 2 + 4 * Ui * h * h * Q 2 2 * Q 3 3 + 4 * Ui * h * h * Q 2 2 * X 1 2 3 - 4 * Ui * h * h * Q 2 2 * X 3 1 2 + hf * Ui * h * h * Q 2 2 * Y 1 1 2 2 - Ui * h * h * Q 2 2 * Y 1 2 1 2 + hf * Ui * h * h * Q 2 2 * Y 2 2 1 1 + hf * Ui * h * h * Q 2 2 * Y 2 2 3 3 - Ui * h * h * Q 2 2 * Y 3 2 2 3 + hf * Ui * h * h * Q 2 2 * Y 3 3 2 2 - 12 * Ui * h * h * Q 2 3 * Q 2 3 - 4 * Ui * h * h * Q 2 3 * X 1 2 2 + 4 * Ui * h * h * Q 2 3 * X 1 3 3 + 4 * Ui * h * h * Q 2 3 * X 2 1 2 - 4 * Ui * h * h * Q 2 3 * X 3 1 3 + Ui * h * h * Q 2 3 * Y 1 1 2 3 - Ui * h * h * Q 2 3 * Y 1 2 1 3 - Ui * h * h * Q 2 3 * Y 1 3 1 2 + hf * Ui * h * h * Q 2 3 * Y 2 3 1 1 - hf * Ui * h * h * Q 2 3 * Y 2 3 2 2 + hf * Ui * h * h * Q 2 3 * Y 2 3 3 3 + hf * Ui * h * h * Q 2 3 * Y 3 2 1 1 + hf * Ui * h * h * Q 2 3 * Y 3 2 2 2 - hf * Ui * h * h * Q 2 3 * Y 3 2 3 3 - 4 * Ui * h * h * Q 3 3 * Q 3 3 - 4 * Ui * h * h * Q 3 3 * X 1 2 3 + 4 * Ui * h * h * Q 3 3 * X 2 1 3 + hf * Ui * h * h * Q 3 3 * Y 1 1 3 3 - Ui * h * h * Q 3 3 * Y 1 3 1 3 + hf * Ui * h * h * Q 3 3 * Y 2 2 3 3 - Ui * h * h * Q 3 3 * Y 2 3 2 3 + hf * Ui * h * h * Q 3 3 * Y 3 3 1 1 + hf * Ui * h * h * Q 3 3 * Y 3 3 2 2 - hf * Ui * h * h2 * Q 1 1 * Q 1 1 - Ui * h * h2 * Q 1 2 * Q 1 2 - Ui * h * h2 * Q 1 3 * Q 1 3 - hf * Ui * h * h2 * Q 2 2 * Q 2 2 - Ui * h * h2 * Q 2 3 * Q 2 3 - hf * Ui * h * h2 * Q 3 3 * Q 3 3) * he

/-- 1 次の空間の部分 (∇²q)_ij = Σ_c X_cX_c q_ij − 4(Dq)_ij − 6q_ij（定義。`TTS3.lapT_frame` の右辺） -/
def lapL (Q : Fin 4 → Fin 4 → R) (X : Fin 4 → Fin 4 → Fin 4 → R) (Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R) (i j : Fin 4) : R :=
  Y 1 1 i j + Y 2 2 i j + Y 3 3 i j
    - 4 * (![0, X 2 3 j - X 3 2 j, X 3 1 j - X 1 3 j, X 1 2 j - X 2 1 j] : Fin 4 → R) i - 6 * Q i j

theorem lapL1 (j : Fin 4) : lapL Q X Y 1 j = Y 1 1 1 j + Y 2 2 1 j + Y 3 3 1 j - 4 * (X 2 3 j - X 3 2 j) - 6 * Q 1 j := rfl
theorem lapL2 (j : Fin 4) : lapL Q X Y 2 j = Y 1 1 2 j + Y 2 2 2 j + Y 3 3 2 j - 4 * (X 3 1 j - X 1 3 j) - 6 * Q 2 j := rfl
theorem lapL3 (j : Fin 4) : lapL Q X Y 3 j = Y 1 1 3 j + Y 2 2 3 j + Y 3 3 3 j - 4 * (X 1 2 j - X 2 1 j) - 6 * Q 3 j := rfl

/-- 表の値を代入する（計算用） -/
local macro "frame_calc12" s:ident hU:ident he:ident hh:ident : tactic =>
  `(tactic| simp only [lapL1, lapL2, lapL3, pj, Fin.sum_univ_four, (ric_v00 $s $hU $he $hh), (ric_v01 $s $hU $he $hh), 
    (ric_v02 $s $hU $he $hh), (ric_v03 $s $hU $he $hh), (ric_v10 $s $hU $he $hh), (ric_v11 $s $hU $he $hh), 
    (ric_v12 $s $hU $he $hh), (ric_v13 $s $hU $he $hh), (ric_v20 $s $hU $he $hh), (ric_v21 $s $hU $he $hh), 
    (ric_v22 $s $hU $he $hh), (ric_v23 $s $hU $he $hh), (ric_v30 $s $hU $he $hh), (ric_v31 $s $hU $he $hh), 
    (ric_v32 $s $hU $he $hh), (ric_v33 $s $hU $he $hh), st_all _, mm_all _, tz_all _, (Spatial.all $s), 
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub])

/-- 種類：定理。Einstein テンソルの (0, 0) 成分（1 次まで） -/
theorem ein00 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 0 0 = 3 * hf * hf * Ui * Ui * U1 * U1 + 3 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (-hf * hf * e * Ui * U1 * h1) * tr0 + (-hf * e * h2) * tr0 + (-3 * hf * hf * Ui * Ui * U1 * U1 + 3 * hf * Ui * U2 + 3) * hU + (-3 * hf * hf * U * Ui * Ui * Ui * U1 * U1 + 3 * hf * U * Ui * Ui * U2 + 3 * U * Ui) * hh

/-- 種類：定理。Einstein テンソルの (0, 1) 成分（1 次まで） -/
theorem ein01 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 0 1 = 0 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * e * h1) * dv0 + (-hf * e * h1) * dt 1

/-- 種類：定理。Einstein テンソルの (0, 2) 成分（1 次まで） -/
theorem ein02 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 0 2 = 0 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * e * h1) * dv1 + (-hf * e * h1) * dt 2

/-- 種類：定理。Einstein テンソルの (0, 3) 成分（1 次まで） -/
theorem ein03 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 0 3 = 0 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (-hf * hf * e * h1) * c01 1 1 + (-hf * hf * e * h1) * c01 2 2 + (-hf * hf * e * h1) * c01 3 3 + (hf * e * h1) * dv2 + (hf * hf * e * h1) * ddt 1 2 + (-hf * hf * e * h1) * ddt 2 1

/-- 種類：定理。Einstein テンソルの (1, 0) 成分（1 次まで） -/
theorem ein10 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 1 0 = 0 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * e * h1) * dv0 + (-hf * e * h1) * dt 1

/-- 種類：定理。Einstein テンソルの (1, 1) 成分（1 次まで） -/
theorem ein11 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 1 1 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 1 1 + e * (hf * (h2 + Ui * U1 * h1) * Q 1 1 - hf * h * lapL Q X Y 1 1 + h * Q 1 1) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * hf * e * Ui * U1 * h1) * tr0 + (-e * h) * c01 1 2 + (e * h) * c20 1 3 + (e * h) * ddv0 1 + (-2 * e * h) * tr0 + (-hf * e * h) * ddt 1 1 + (-hf * e * Ui * U2 * h * Q 1 1 - 2 * e * h * Q 1 1 - hf * Ui * U2 - 2) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 1 1 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 1 1 - 3 * e * U * Ui * h * Q 1 1 - hf * e * Ui * U1 * h1 * Q 1 1 - 3 * e * h * Q 1 1 - 2 * e * h * X 2 1 3 + 2 * e * h * X 3 1 2 + hf * e * h * Y 1 1 1 1 + hf * e * h * Y 2 2 1 1 + hf * e * h * Y 3 3 1 1 - hf * e * h2 * Q 1 1 + 3 * hf * hf * U * Ui * Ui * Ui * U1 * U1 - 3 * hf * U * Ui * Ui * U2 - 3 * U * Ui) * hh

/-- 種類：定理。Einstein テンソルの (1, 2) 成分（1 次まで） -/
theorem ein12 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 1 2 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 1 2 + e * (hf * (h2 + Ui * U1 * h1) * Q 1 2 - hf * h * lapL Q X Y 1 2 + h * Q 1 2) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (5 * hf * hf * e * h) * c01 1 1 + (hf * hf * e * h) * c01 2 2 + (3 * hf * hf * e * h) * c01 3 3 + (-hf * e * h) * c12 1 3 + (hf * e * h) * c20 2 3 + (hf * e * h) * ddv0 2 + (hf * e * h) * ddv1 1 + (-e * h) * dv2 + (-3 * hf * hf * e * h) * ddt 1 2 + (hf * hf * e * h) * ddt 2 1 + (-hf * e * Ui * U2 * h * Q 1 2 - 2 * e * h * Q 1 2) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 1 2 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 1 2 - 3 * e * U * Ui * h * Q 1 2 - hf * e * Ui * U1 * h1 * Q 1 2 - 3 * e * h * Q 1 2 - 2 * e * h * X 2 2 3 + 2 * e * h * X 3 2 2 + hf * e * h * Y 1 1 1 2 + hf * e * h * Y 2 2 1 2 + hf * e * h * Y 3 3 1 2 - hf * e * h2 * Q 1 2) * hh

/-- 種類：定理。Einstein テンソルの (1, 3) 成分（1 次まで） -/
theorem ein13 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 1 3 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 1 3 + e * (hf * (h2 + Ui * U1 * h1) * Q 1 3 - hf * h * lapL Q X Y 1 3 + h * Q 1 3) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (-hf * e * h) * c01 2 3 + (hf * e * h) * c12 1 2 + (-e * h) * c20 1 1 + (-hf * e * h) * c20 2 2 + (hf * e * h) * ddv0 3 + (e * h) * dv1 + (hf * e * h) * ddv2 1 + (-hf * e * h) * ddt 1 3 + (-hf * e * h) * dt 2 + (-hf * e * Ui * U2 * h * Q 1 3 - 2 * e * h * Q 1 3) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 1 3 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 1 3 - 3 * e * U * Ui * h * Q 1 3 - hf * e * Ui * U1 * h1 * Q 1 3 - 3 * e * h * Q 1 3 - 2 * e * h * X 2 3 3 + 2 * e * h * X 3 2 3 + hf * e * h * Y 1 1 1 3 + hf * e * h * Y 2 2 1 3 + hf * e * h * Y 3 3 1 3 - hf * e * h2 * Q 1 3) * hh

/-- 種類：定理。Einstein テンソルの (2, 0) 成分（1 次まで） -/
theorem ein20 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 2 0 = 0 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * e * h1) * dv1 + (-hf * e * h1) * dt 2

/-- 種類：定理。Einstein テンソルの (2, 1) 成分（1 次まで） -/
theorem ein21 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 2 1 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 2 1 + e * (hf * (h2 + Ui * U1 * h1) * Q 2 1 - hf * h * lapL Q X Y 2 1 + h * Q 2 1) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (-hf * hf * e * h) * c01 1 1 + (-5 * hf * hf * e * h) * c01 2 2 + (-3 * hf * hf * e * h) * c01 3 3 + (-hf * e * h) * c12 1 3 + (hf * e * h) * c20 2 3 + (hf * e * h) * ddv0 2 + (hf * e * h) * ddv1 1 + (e * h) * dv2 + (hf * hf * e * h) * ddt 1 2 + (-3 * hf * hf * e * h) * ddt 2 1 + (-hf * e * Ui * U2 * h * Q 1 2 - 2 * e * h * Q 1 2) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 1 2 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 1 2 - 3 * e * U * Ui * h * Q 1 2 - hf * e * Ui * U1 * h1 * Q 1 2 - 3 * e * h * Q 1 2 + 2 * e * h * X 1 1 3 - 2 * e * h * X 3 1 1 + hf * e * h * Y 1 1 1 2 + hf * e * h * Y 2 2 1 2 + hf * e * h * Y 3 3 1 2 - hf * e * h2 * Q 1 2) * hh

/-- 種類：定理。Einstein テンソルの (2, 2) 成分（1 次まで） -/
theorem ein22 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 2 2 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 2 2 + e * (hf * (h2 + Ui * U1 * h1) * Q 2 2 - hf * h * lapL Q X Y 2 2 + h * Q 2 2) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * hf * e * Ui * U1 * h1) * tr0 + (e * h) * c01 1 2 + (-e * h) * c12 2 3 + (e * h) * ddv1 2 + (-2 * e * h) * tr0 + (-hf * e * h) * ddt 2 2 + (-hf * e * Ui * U2 * h * Q 2 2 - 2 * e * h * Q 2 2 - hf * Ui * U2 - 2) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 2 2 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 2 2 - 3 * e * U * Ui * h * Q 2 2 - hf * e * Ui * U1 * h1 * Q 2 2 - 3 * e * h * Q 2 2 + 2 * e * h * X 1 2 3 - 2 * e * h * X 3 1 2 + hf * e * h * Y 1 1 2 2 + hf * e * h * Y 2 2 2 2 + hf * e * h * Y 3 3 2 2 - hf * e * h2 * Q 2 2 + 3 * hf * hf * U * Ui * Ui * Ui * U1 * U1 - 3 * hf * U * Ui * Ui * U2 - 3 * U * Ui) * hh

/-- 種類：定理。Einstein テンソルの (2, 3) 成分（1 次まで） -/
theorem ein23 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 2 3 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 2 3 + e * (hf * (h2 + Ui * U1 * h1) * Q 2 3 - hf * h * lapL Q X Y 2 3 + h * Q 2 3) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * e * h) * c01 1 3 + (hf * e * h) * c12 1 1 + (e * h) * c12 2 2 + (-hf * e * h) * c20 1 2 + (-e * h) * dv0 + (hf * e * h) * ddv1 3 + (hf * e * h) * ddv2 2 + (hf * e * h) * dt 1 + (-hf * e * h) * ddt 2 3 + (-hf * e * Ui * U2 * h * Q 2 3 - 2 * e * h * Q 2 3) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 2 3 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 2 3 - 3 * e * U * Ui * h * Q 2 3 - hf * e * Ui * U1 * h1 * Q 2 3 - 3 * e * h * Q 2 3 + 2 * e * h * X 1 3 3 - 2 * e * h * X 3 1 3 + hf * e * h * Y 1 1 2 3 + hf * e * h * Y 2 2 2 3 + hf * e * h * Y 3 3 2 3 - hf * e * h2 * Q 2 3) * hh

/-- 種類：定理。Einstein テンソルの (3, 0) 成分（1 次まで） -/
theorem ein30 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 3 0 = 0 := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (-hf * hf * e * h1) * c01 1 1 + (-hf * hf * e * h1) * c01 2 2 + (-hf * hf * e * h1) * c01 3 3 + (hf * e * h1) * dv2 + (hf * hf * e * h1) * ddt 1 2 + (-hf * hf * e * h1) * ddt 2 1

/-- 種類：定理。Einstein テンソルの (3, 1) 成分（1 次まで） -/
theorem ein31 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 3 1 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 3 1 + e * (hf * (h2 + Ui * U1 * h1) * Q 3 1 - hf * h * lapL Q X Y 3 1 + h * Q 3 1) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (-hf * e * h) * c01 2 3 + (hf * e * h) * c12 1 2 + (-hf * e * h) * c20 1 1 + (hf * e * h) * c20 3 3 + (hf * e * h) * ddv0 3 + (-e * h) * dv1 + (hf * e * h) * ddv2 1 + (-hf * e * h) * ddt 1 3 + (3 * hf * e * h) * dt 2 + (-hf * e * Ui * U2 * h * Q 1 3 - 2 * e * h * Q 1 3) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 1 3 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 1 3 - 3 * e * U * Ui * h * Q 1 3 - hf * e * Ui * U1 * h1 * Q 1 3 - 3 * e * h * Q 1 3 - 2 * e * h * X 1 1 2 + 2 * e * h * X 2 1 1 + hf * e * h * Y 1 1 1 3 + hf * e * h * Y 2 2 1 3 + hf * e * h * Y 3 3 1 3 - hf * e * h2 * Q 1 3) * hh

/-- 種類：定理。Einstein テンソルの (3, 2) 成分（1 次まで） -/
theorem ein32 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 3 2 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 3 2 + e * (hf * (h2 + Ui * U1 * h1) * Q 3 2 - hf * h * lapL Q X Y 3 2 + h * Q 3 2) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * e * h) * c01 1 3 + (hf * e * h) * c12 2 2 + (-hf * e * h) * c12 3 3 + (-hf * e * h) * c20 1 2 + (e * h) * dv0 + (hf * e * h) * ddv1 3 + (hf * e * h) * ddv2 2 + (-3 * hf * e * h) * dt 1 + (-hf * e * h) * ddt 2 3 + (-hf * e * Ui * U2 * h * Q 2 3 - 2 * e * h * Q 2 3) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 2 3 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 2 3 - 3 * e * U * Ui * h * Q 2 3 - hf * e * Ui * U1 * h1 * Q 2 3 - 3 * e * h * Q 2 3 - 2 * e * h * X 1 2 2 + 2 * e * h * X 2 1 2 + hf * e * h * Y 1 1 2 3 + hf * e * h * Y 2 2 2 3 + hf * e * h * Y 3 3 2 3 - hf * e * h2 * Q 2 3) * hh

/-- 種類：定理。Einstein テンソルの (3, 3) 成分（1 次まで） -/
theorem ein33 (s : Spatial Q X Y) (hU : U * Ui = 1) (he : e * e = 0) (hh : 2 * hf = 1) (r : TTRel Q X Y) :
    ein hf PJ 3 3 = (3 * hf * hf * Ui * Ui * Ui * U1 * U1 - Ui * Ui * U2 - Ui) * PJ.g 3 3 + e * (hf * (h2 + Ui * U1 * h1) * Q 3 3 - hf * h * lapL Q X Y 3 3 + h * Q 3 3) := by
  have c01 := r.c01
  have c12 := r.c12
  have c20 := r.c20
  have dv0 := r.dv 1
  have dv1 := r.dv 2
  have dv2 := r.dv 3
  have ddv0 := fun c => r.ddv c 1
  have ddv1 := fun c => r.ddv c 2
  have ddv2 := fun c => r.ddv c 3
  have tr0 := r.tr
  have dt := r.dt
  have ddt := r.ddt
  simp only [s.all] at dv0 dv1 dv2 ddv0 ddv1 ddv2
  unfold ein
  rw [scal_lin s hU he hh r]
  frame_calc12 s hU he hh <;>
    linear_combination (hf * hf * e * Ui * U1 * h1) * tr0 + (e * h) * c12 2 3 + (-e * h) * c20 1 3 + (e * h) * ddv2 3 + (-2 * e * h) * tr0 + (-hf * e * h) * ddt 3 3 + (-hf * e * Ui * U2 * h * Q 3 3 - 2 * e * h * Q 3 3 - hf * Ui * U2 - 2) * hU + (3 * hf * hf * e * U * Ui * Ui * Ui * U1 * U1 * h * Q 3 3 - 3 * hf * e * U * Ui * Ui * U2 * h * Q 3 3 - 3 * e * U * Ui * h * Q 3 3 - hf * e * Ui * U1 * h1 * Q 3 3 - 3 * e * h * Q 3 3 - 2 * e * h * X 1 2 3 + 2 * e * h * X 2 1 3 + hf * e * h * Y 1 1 3 3 + hf * e * h * Y 2 2 3 3 + hf * e * h * Y 3 3 3 3 - hf * e * h2 * Q 3 3 + 3 * hf * hf * U * Ui * Ui * Ui * U1 * U1 - 3 * hf * U * Ui * Ui * U2 - 3 * U * Ui) * hh

end calc

end CFT.FrameEin
