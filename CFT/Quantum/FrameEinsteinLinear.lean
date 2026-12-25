/-
  鍵 K3（XV.9 の線形化）：帽子の上のテンソルの摂動についての Einstein テンソルの 1 次の項（代数の部分）。

  枠 E₀ = ∂_η、E_a = X_a（[E_a, E_b] = −2ε_abc E_c、`st`）についての Levi-Civita 接続（Koszul の公式、`low`・`up`）、
  その微分（`dup`、E_n g^{ρλ} = −g^{ρα}(E_n g_{αβ})g^{βλ} を使った形）、Ricci テンソル（`ric`）、Einstein テンソル（`ein`）を、
  可換環 R の上の多項式の式として定義する。e² = 0 をみたす元 e について
      g = U(diag(−1, 1, 1, 1) + e P)、 U = a²
  を入れ、e の 1 次の項まで計算する（`scal_lin`、`ein00` ～ `ein33`）。環 R に ε² = 0 の数（双対数）をとると、ε での微分になる（次のモジュール）。
  種類：定理（代数）。
-/
import CFT.Quantum.FrameEinsteinAttr
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 1000000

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

/-- 空間の対称テンソル（定義）：成分 (11, 12, 13, 22, 23, 33) を p 0, …, p 5 と並べる。時間の成分は 0 -/
def sy (p : Fin 6 → R) (i j : Fin 4) : R :=
  (![![0, 0, 0, 0], ![0, p 0, p 1, p 2], ![0, p 1, p 3, p 4], ![0, p 2, p 4, p 5]] : Fin 4 → Fin 4 → R) i j

/-- g = U(m + e P) のデータ（定義）。D k は E_k P、DD k l は E_k E_l P、U1・U2 は U の η での 1 階・2 階の微分 -/
def pj (U Ui U1 U2 e : R) (P : Fin 6 → R) (D : Fin 4 → Fin 6 → R) (DD : Fin 4 → Fin 4 → Fin 6 → R) : Jet R where
  gi i j := Ui * ((mm i j : R) - e * sy P i j)
  g i j := U * ((mm i j : R) + e * sy P i j)
  dg k i j := (tz k : R) * U1 * (mm i j : R) + e * ((tz k : R) * U1 * sy P i j + U * sy (D k) i j)
  ddg k l i j := (tz k : R) * (tz l : R) * U2 * (mm i j : R)
    + e * ((tz k : R) * (tz l : R) * U2 * sy P i j + (tz k : R) * U1 * sy (D l) i j + (tz l : R) * U1 * sy (D k) i j
      + U * sy (DD k l) i j)

/-- 計算の条件（定義）：Ui = U⁻¹、e² = 0、hf = ½ -/
class Ctx (U Ui e hf : R) : Prop where
  hU : U * Ui = 1
  he : e ^ 2 = 0
  hh : 2 * hf = 1

/-- TT テンソルの 1 階・2 階の微分がみたす関係（定義）：[E_a, E_b] = −2ε_abc E_c、[E_0, E_a] = 0、
    発散 0、トレース 0 とその微分 -/
structure TTRel (P : Fin 6 → R) (D : Fin 4 → Fin 6 → R) (DD : Fin 4 → Fin 4 → Fin 6 → R) : Prop where
  c12 : ∀ m, DD 1 2 m - DD 2 1 m + 2 * D 3 m = 0
  c23 : ∀ m, DD 2 3 m - DD 3 2 m + 2 * D 1 m = 0
  c31 : ∀ m, DD 3 1 m - DD 1 3 m + 2 * D 2 m = 0
  c0 : ∀ k m, DD 0 k m - DD k 0 m = 0
  tr : P 0 + P 3 + P 5 = 0
  dv1 : D 1 0 + D 2 1 + D 3 2 = 0
  dv2 : D 1 1 + D 2 3 + D 3 4 = 0
  dv3 : D 1 2 + D 2 4 + D 3 5 = 0
  ddv1 : ∀ k, DD k 1 0 + DD k 2 1 + DD k 3 2 = 0
  ddv2 : ∀ k, DD k 1 1 + DD k 2 3 + DD k 3 4 = 0
  ddv3 : ∀ k, DD k 1 2 + DD k 2 4 + DD k 3 5 = 0
  dt : ∀ k, D k 0 + D k 3 + D k 5 = 0
  ddt : ∀ k l, DD k l 0 + DD k l 3 + DD k l 5 = 0

/-- (∇²P)_ij = Σ_c E_cE_c P_ij − 4 ε_icd E_c P_dj − 6 P_ij の 6 成分（定義。`TTS3.lapT_frame` の右辺） -/
def lapL (P : Fin 6 → R) (D : Fin 4 → Fin 6 → R) (DD : Fin 4 → Fin 4 → Fin 6 → R) (m : Fin 6) : R :=
  DD 1 1 m + DD 2 2 m + DD 3 3 m
    - 4 * (![D 2 2 - D 3 1, D 2 4 - D 3 3, D 2 5 - D 3 4, D 3 1 - D 1 4, D 3 2 - D 1 5, D 1 4 - D 2 2] : Fin 6 → R) m
    - 6 * P m

/-! ### 表 -/

@[frame_ein]
theorem st_v0 (R : Type*) [CommRing R] :
    (((st 0 0 0 : ℤ) : R) = 0) ∧
    (((st 0 0 1 : ℤ) : R) = 0) ∧
    (((st 0 0 2 : ℤ) : R) = 0) ∧
    (((st 0 0 3 : ℤ) : R) = 0) ∧
    (((st 0 1 0 : ℤ) : R) = 0) ∧
    (((st 0 1 1 : ℤ) : R) = 0) ∧
    (((st 0 1 2 : ℤ) : R) = 0) ∧
    (((st 0 1 3 : ℤ) : R) = 0) ∧
    (((st 0 2 0 : ℤ) : R) = 0) ∧
    (((st 0 2 1 : ℤ) : R) = 0) ∧
    (((st 0 2 2 : ℤ) : R) = 0) ∧
    (((st 0 2 3 : ℤ) : R) = 0) ∧
    (((st 0 3 0 : ℤ) : R) = 0) ∧
    (((st 0 3 1 : ℤ) : R) = 0) ∧
    (((st 0 3 2 : ℤ) : R) = 0) ∧
    (((st 0 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : st 0 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 0 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem st_v1 (R : Type*) [CommRing R] :
    (((st 1 0 0 : ℤ) : R) = 0) ∧
    (((st 1 0 1 : ℤ) : R) = 0) ∧
    (((st 1 0 2 : ℤ) : R) = 0) ∧
    (((st 1 0 3 : ℤ) : R) = 0) ∧
    (((st 1 1 0 : ℤ) : R) = 0) ∧
    (((st 1 1 1 : ℤ) : R) = 0) ∧
    (((st 1 1 2 : ℤ) : R) = 0) ∧
    (((st 1 1 3 : ℤ) : R) = 0) ∧
    (((st 1 2 0 : ℤ) : R) = 0) ∧
    (((st 1 2 1 : ℤ) : R) = 0) ∧
    (((st 1 2 2 : ℤ) : R) = 0) ∧
    (((st 1 2 3 : ℤ) : R) = -2) ∧
    (((st 1 3 0 : ℤ) : R) = 0) ∧
    (((st 1 3 1 : ℤ) : R) = 0) ∧
    (((st 1 3 2 : ℤ) : R) = 2) ∧
    (((st 1 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : st 1 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 2 3 = -2)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 3 2 = 2)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 1 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem st_v2 (R : Type*) [CommRing R] :
    (((st 2 0 0 : ℤ) : R) = 0) ∧
    (((st 2 0 1 : ℤ) : R) = 0) ∧
    (((st 2 0 2 : ℤ) : R) = 0) ∧
    (((st 2 0 3 : ℤ) : R) = 0) ∧
    (((st 2 1 0 : ℤ) : R) = 0) ∧
    (((st 2 1 1 : ℤ) : R) = 0) ∧
    (((st 2 1 2 : ℤ) : R) = 0) ∧
    (((st 2 1 3 : ℤ) : R) = 2) ∧
    (((st 2 2 0 : ℤ) : R) = 0) ∧
    (((st 2 2 1 : ℤ) : R) = 0) ∧
    (((st 2 2 2 : ℤ) : R) = 0) ∧
    (((st 2 2 3 : ℤ) : R) = 0) ∧
    (((st 2 3 0 : ℤ) : R) = 0) ∧
    (((st 2 3 1 : ℤ) : R) = -2) ∧
    (((st 2 3 2 : ℤ) : R) = 0) ∧
    (((st 2 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : st 2 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 1 3 = 2)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 3 1 = -2)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 2 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem st_v3 (R : Type*) [CommRing R] :
    (((st 3 0 0 : ℤ) : R) = 0) ∧
    (((st 3 0 1 : ℤ) : R) = 0) ∧
    (((st 3 0 2 : ℤ) : R) = 0) ∧
    (((st 3 0 3 : ℤ) : R) = 0) ∧
    (((st 3 1 0 : ℤ) : R) = 0) ∧
    (((st 3 1 1 : ℤ) : R) = 0) ∧
    (((st 3 1 2 : ℤ) : R) = -2) ∧
    (((st 3 1 3 : ℤ) : R) = 0) ∧
    (((st 3 2 0 : ℤ) : R) = 0) ∧
    (((st 3 2 1 : ℤ) : R) = 2) ∧
    (((st 3 2 2 : ℤ) : R) = 0) ∧
    (((st 3 2 3 : ℤ) : R) = 0) ∧
    (((st 3 3 0 : ℤ) : R) = 0) ∧
    (((st 3 3 1 : ℤ) : R) = 0) ∧
    (((st 3 3 2 : ℤ) : R) = 0) ∧
    (((st 3 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : st 3 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 1 2 = -2)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 2 1 = 2)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : st 3 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem mm_v (R : Type*) [CommRing R] :
    (((mm 0 0 : ℤ) : R) = -1) ∧
    (((mm 0 1 : ℤ) : R) = 0) ∧
    (((mm 0 2 : ℤ) : R) = 0) ∧
    (((mm 0 3 : ℤ) : R) = 0) ∧
    (((mm 1 0 : ℤ) : R) = 0) ∧
    (((mm 1 1 : ℤ) : R) = 1) ∧
    (((mm 1 2 : ℤ) : R) = 0) ∧
    (((mm 1 3 : ℤ) : R) = 0) ∧
    (((mm 2 0 : ℤ) : R) = 0) ∧
    (((mm 2 1 : ℤ) : R) = 0) ∧
    (((mm 2 2 : ℤ) : R) = 1) ∧
    (((mm 2 3 : ℤ) : R) = 0) ∧
    (((mm 3 0 : ℤ) : R) = 0) ∧
    (((mm 3 1 : ℤ) : R) = 0) ∧
    (((mm 3 2 : ℤ) : R) = 0) ∧
    (((mm 3 3 : ℤ) : R) = 1) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : mm 0 0 = -1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 1 1 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 2 2 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : mm 3 3 = 1)).trans (by norm_num)⟩

@[frame_ein]
theorem tz_v (R : Type*) [CommRing R] :
    (((tz 0 : ℤ) : R) = 1) ∧
    (((tz 1 : ℤ) : R) = 0) ∧
    (((tz 2 : ℤ) : R) = 0) ∧
    (((tz 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : tz 0 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : tz 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : tz 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : tz 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem sy_v (p : Fin 6 → R) :
    sy p 0 0 = 0 ∧
    sy p 0 1 = 0 ∧
    sy p 0 2 = 0 ∧
    sy p 0 3 = 0 ∧
    sy p 1 0 = 0 ∧
    sy p 1 1 = p 0 ∧
    sy p 1 2 = p 1 ∧
    sy p 1 3 = p 2 ∧
    sy p 2 0 = 0 ∧
    sy p 2 1 = p 1 ∧
    sy p 2 2 = p 3 ∧
    sy p 2 3 = p 4 ∧
    sy p 3 0 = 0 ∧
    sy p 3 1 = p 2 ∧
    sy p 3 2 = p 4 ∧
    sy p 3 3 = p 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[frame_ein]
theorem lapL_v (P : Fin 6 → R) (D : Fin 4 → Fin 6 → R) (DD : Fin 4 → Fin 4 → Fin 6 → R) :
    lapL P D DD 0 = DD 1 1 0 + DD 2 2 0 + DD 3 3 0 - 4 * (D 2 2 - D 3 1) - 6 * P 0 ∧
    lapL P D DD 1 = DD 1 1 1 + DD 2 2 1 + DD 3 3 1 - 4 * (D 2 4 - D 3 3) - 6 * P 1 ∧
    lapL P D DD 2 = DD 1 1 2 + DD 2 2 2 + DD 3 3 2 - 4 * (D 2 5 - D 3 4) - 6 * P 2 ∧
    lapL P D DD 3 = DD 1 1 3 + DD 2 2 3 + DD 3 3 3 - 4 * (D 3 1 - D 1 4) - 6 * P 3 ∧
    lapL P D DD 4 = DD 1 1 4 + DD 2 2 4 + DD 3 3 4 - 4 * (D 3 2 - D 1 5) - 6 * P 4 ∧
    lapL P D DD 5 = DD 1 1 5 + DD 2 2 5 + DD 3 3 5 - 4 * (D 1 4 - D 2 2) - 6 * P 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section calcs

variable {U Ui U1 U2 e hf : R} {P : Fin 6 → R} {D : Fin 4 → Fin 6 → R} {DD : Fin 4 → Fin 4 → Fin 6 → R}

local notation "PJ" => pj U Ui U1 U2 e P D DD

@[frame_ein]
theorem pj_gi (i j : Fin 4) : (PJ).gi i j = Ui * ((mm i j : R) - e * sy P i j) := rfl
@[frame_ein]
theorem pj_g (i j : Fin 4) : (PJ).g i j = U * ((mm i j : R) + e * sy P i j) := rfl
@[frame_ein]
theorem pj_dg (k i j : Fin 4) :
    (PJ).dg k i j = (tz k : R) * U1 * (mm i j : R) + e * ((tz k : R) * U1 * sy P i j + U * sy (D k) i j) := rfl
@[frame_ein]
theorem pj_ddg (k l i j : Fin 4) :
    (PJ).ddg k l i j = (tz k : R) * (tz l : R) * U2 * (mm i j : R)
      + e * ((tz k : R) * (tz l : R) * U2 * sy P i j + (tz k : R) * U1 * sy (D l) i j + (tz l : R) * U1 * sy (D k) i j
        + U * sy (DD k l) i j) := rfl

attribute [frame_ein] mul_zero zero_mul add_zero zero_add sub_zero zero_sub mul_one one_mul

/-- 表の値を代入して、条件の一次結合として確かめる（計算用） -/
local macro "fr_calc" d:ident "using" t:term : tactic =>
  `(tactic| simp only [$d:ident, Fin.sum_univ_four, frame_ein] <;> linear_combination ($t))

section tables

/-- 種類：定理。`pj` の gi は g の逆行列（e² = 0 のもと） -/
theorem pj_inv0 [c : Ctx U Ui e hf] :
    ∑ k, (PJ).g 0 k * (PJ).gi k 0 = 1 ∧
    ∑ k, (PJ).g 0 k * (PJ).gi k 1 = 0 ∧
    ∑ k, (PJ).g 0 k * (PJ).gi k 2 = 0 ∧
    ∑ k, (PJ).g 0 k * (PJ).gi k 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((1) * c.hU)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((0 : R) * c.hU)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((0 : R) * c.hU)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((0 : R) * c.hU)

theorem pj_inv1 [c : Ctx U Ui e hf] :
    ∑ k, (PJ).g 1 k * (PJ).gi k 0 = 0 ∧
    ∑ k, (PJ).g 1 k * (PJ).gi k 1 = 1 ∧
    ∑ k, (PJ).g 1 k * (PJ).gi k 2 = 0 ∧
    ∑ k, (PJ).g 1 k * (PJ).gi k 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((0 : R) * c.hU)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((1) * c.hU + (-P 0 * P 0 * U * Ui - P 1 * P 1 * U * Ui - P 2 * P 2 * U * Ui) * c.he)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((-P 0 * P 1 * U * Ui - P 1 * P 3 * U * Ui - P 2 * P 4 * U * Ui) * c.he)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((-P 0 * P 2 * U * Ui - P 1 * P 4 * U * Ui - P 2 * P 5 * U * Ui) * c.he)

theorem pj_inv2 [c : Ctx U Ui e hf] :
    ∑ k, (PJ).g 2 k * (PJ).gi k 0 = 0 ∧
    ∑ k, (PJ).g 2 k * (PJ).gi k 1 = 0 ∧
    ∑ k, (PJ).g 2 k * (PJ).gi k 2 = 1 ∧
    ∑ k, (PJ).g 2 k * (PJ).gi k 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((0 : R) * c.hU)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((-P 0 * P 1 * U * Ui - P 1 * P 3 * U * Ui - P 2 * P 4 * U * Ui) * c.he)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((1) * c.hU + (-P 1 * P 1 * U * Ui - P 3 * P 3 * U * Ui - P 4 * P 4 * U * Ui) * c.he)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((-P 1 * P 2 * U * Ui - P 3 * P 4 * U * Ui - P 4 * P 5 * U * Ui) * c.he)

theorem pj_inv3 [c : Ctx U Ui e hf] :
    ∑ k, (PJ).g 3 k * (PJ).gi k 0 = 0 ∧
    ∑ k, (PJ).g 3 k * (PJ).gi k 1 = 0 ∧
    ∑ k, (PJ).g 3 k * (PJ).gi k 2 = 0 ∧
    ∑ k, (PJ).g 3 k * (PJ).gi k 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((0 : R) * c.hU)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((-P 0 * P 2 * U * Ui - P 1 * P 4 * U * Ui - P 2 * P 5 * U * Ui) * c.he)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((-P 1 * P 2 * U * Ui - P 3 * P 4 * U * Ui - P 4 * P 5 * U * Ui) * c.he)
  · simp only [Fin.sum_univ_four, frame_ein] <;> linear_combination ((1) * c.hU + (-P 2 * P 2 * U * Ui - P 4 * P 4 * U * Ui - P 5 * P 5 * U * Ui) * c.he)

/-- 種類：定理。Σ_k g_ik g^kj = δ_ij -/
theorem pj_inv [c : Ctx U Ui e hf] (i j : Fin 4) : ∑ k, (PJ).g i k * (PJ).gi k j = if i = j then 1 else 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := pj_inv0 (U1 := U1) (U2 := U2) (P := P) (D := D) (DD := DD) (c := c)
  obtain ⟨b0, b1, b2, b3⟩ := pj_inv1 (U1 := U1) (U2 := U2) (P := P) (D := D) (DD := DD) (c := c)
  obtain ⟨c0, c1, c2, c3⟩ := pj_inv2 (U1 := U1) (U2 := U2) (P := P) (D := D) (DD := DD) (c := c)
  obtain ⟨d0, d1, d2, d3⟩ := pj_inv3 (U1 := U1) (U2 := U2) (P := P) (D := D) (DD := DD) (c := c)
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
    first
    | exact a0 | exact a1 | exact a2 | exact a3 | exact b0 | exact b1 | exact b2 | exact b3
    | exact c0 | exact c1 | exact c2 | exact c3 | exact d0 | exact d1 | exact d2 | exact d3

/-! Koszul の公式の値 -/

@[frame_ein]
theorem low_v00 [c : Ctx U Ui e hf] :
    low hf PJ 0 0 0 = -U1 * hf ∧
    low hf PJ 0 0 1 = 0 ∧
    low hf PJ 0 0 2 = 0 ∧
    low hf PJ 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v01 [c : Ctx U Ui e hf] :
    low hf PJ 0 1 0 = 0 ∧
    low hf PJ 0 1 1 = -D 0 0 * U * e * hf - P 0 * U1 * e * hf - U1 * hf ∧
    low hf PJ 0 1 2 = -D 0 1 * U * e * hf - P 1 * U1 * e * hf ∧
    low hf PJ 0 1 3 = -D 0 2 * U * e * hf - P 2 * U1 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v02 [c : Ctx U Ui e hf] :
    low hf PJ 0 2 0 = 0 ∧
    low hf PJ 0 2 1 = -D 0 1 * U * e * hf - P 1 * U1 * e * hf ∧
    low hf PJ 0 2 2 = -D 0 3 * U * e * hf - P 3 * U1 * e * hf - U1 * hf ∧
    low hf PJ 0 2 3 = -D 0 4 * U * e * hf - P 4 * U1 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v03 [c : Ctx U Ui e hf] :
    low hf PJ 0 3 0 = 0 ∧
    low hf PJ 0 3 1 = -D 0 2 * U * e * hf - P 2 * U1 * e * hf ∧
    low hf PJ 0 3 2 = -D 0 4 * U * e * hf - P 4 * U1 * e * hf ∧
    low hf PJ 0 3 3 = -D 0 5 * U * e * hf - P 5 * U1 * e * hf - U1 * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v10 [c : Ctx U Ui e hf] :
    low hf PJ 1 0 0 = 0 ∧
    low hf PJ 1 0 1 = D 0 0 * U * e * hf + P 0 * U1 * e * hf + U1 * hf ∧
    low hf PJ 1 0 2 = D 0 1 * U * e * hf + P 1 * U1 * e * hf ∧
    low hf PJ 1 0 3 = D 0 2 * U * e * hf + P 2 * U1 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v11 [c : Ctx U Ui e hf] :
    low hf PJ 1 1 0 = D 0 0 * U * e * hf + P 0 * U1 * e * hf + U1 * hf ∧
    low hf PJ 1 1 1 = D 1 0 * U * e * hf ∧
    low hf PJ 1 1 2 = D 2 0 * U * e * hf - 2 * P 2 * U * e ∧
    low hf PJ 1 1 3 = 2 * P 1 * U * e + D 3 0 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (-2 * P 2 * U * e) * c.hh
  · fr_calc low using (2 * P 1 * U * e) * c.hh

@[frame_ein]
theorem low_v12 [c : Ctx U Ui e hf] :
    low hf PJ 1 2 0 = D 0 1 * U * e * hf + P 1 * U1 * e * hf ∧
    low hf PJ 1 2 1 = D 2 0 * U * e * hf ∧
    low hf PJ 1 2 2 = D 2 1 * U * e - 2 * P 4 * U * e - D 1 3 * U * e * hf ∧
    low hf PJ 1 2 3 = D 2 2 * U * e * hf + D 3 1 * U * e * hf + P 3 * U * e - D 1 4 * U * e * hf - P 0 * U * e - P 5 * U * e - U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (D 2 1 * U * e - 2 * P 4 * U * e) * c.hh
  · fr_calc low using (P 3 * U * e - P 0 * U * e - P 5 * U * e - U) * c.hh

@[frame_ein]
theorem low_v13 [c : Ctx U Ui e hf] :
    low hf PJ 1 3 0 = D 0 2 * U * e * hf + P 2 * U1 * e * hf ∧
    low hf PJ 1 3 1 = D 3 0 * U * e * hf ∧
    low hf PJ 1 3 2 = D 2 2 * U * e * hf + D 3 1 * U * e * hf + P 0 * U * e + P 3 * U * e + U - D 1 4 * U * e * hf - P 5 * U * e ∧
    low hf PJ 1 3 3 = 2 * P 4 * U * e + D 3 2 * U * e - D 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (P 0 * U * e + P 3 * U * e + U - P 5 * U * e) * c.hh
  · fr_calc low using (2 * P 4 * U * e + D 3 2 * U * e) * c.hh

@[frame_ein]
theorem low_v20 [c : Ctx U Ui e hf] :
    low hf PJ 2 0 0 = 0 ∧
    low hf PJ 2 0 1 = D 0 1 * U * e * hf + P 1 * U1 * e * hf ∧
    low hf PJ 2 0 2 = D 0 3 * U * e * hf + P 3 * U1 * e * hf + U1 * hf ∧
    low hf PJ 2 0 3 = D 0 4 * U * e * hf + P 4 * U1 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v21 [c : Ctx U Ui e hf] :
    low hf PJ 2 1 0 = D 0 1 * U * e * hf + P 1 * U1 * e * hf ∧
    low hf PJ 2 1 1 = 2 * P 2 * U * e + D 1 1 * U * e - D 2 0 * U * e * hf ∧
    low hf PJ 2 1 2 = D 1 3 * U * e * hf ∧
    low hf PJ 2 1 3 = D 1 4 * U * e * hf + D 3 1 * U * e * hf + P 3 * U * e + P 5 * U * e + U - D 2 2 * U * e * hf - P 0 * U * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (2 * P 2 * U * e + D 1 1 * U * e) * c.hh
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (P 3 * U * e + P 5 * U * e + U - P 0 * U * e) * c.hh

@[frame_ein]
theorem low_v22 [c : Ctx U Ui e hf] :
    low hf PJ 2 2 0 = D 0 3 * U * e * hf + P 3 * U1 * e * hf + U1 * hf ∧
    low hf PJ 2 2 1 = 2 * P 4 * U * e + D 1 3 * U * e * hf ∧
    low hf PJ 2 2 2 = D 2 3 * U * e * hf ∧
    low hf PJ 2 2 3 = D 3 3 * U * e * hf - 2 * P 1 * U * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (2 * P 4 * U * e) * c.hh
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (-2 * P 1 * U * e) * c.hh

@[frame_ein]
theorem low_v23 [c : Ctx U Ui e hf] :
    low hf PJ 2 3 0 = D 0 4 * U * e * hf + P 4 * U1 * e * hf ∧
    low hf PJ 2 3 1 = D 1 4 * U * e * hf + D 3 1 * U * e * hf + P 5 * U * e - D 2 2 * U * e * hf - P 0 * U * e - P 3 * U * e - U ∧
    low hf PJ 2 3 2 = D 3 3 * U * e * hf ∧
    low hf PJ 2 3 3 = D 3 4 * U * e - 2 * P 2 * U * e - D 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (P 5 * U * e - P 0 * U * e - P 3 * U * e - U) * c.hh
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (D 3 4 * U * e - 2 * P 2 * U * e) * c.hh

@[frame_ein]
theorem low_v30 [c : Ctx U Ui e hf] :
    low hf PJ 3 0 0 = 0 ∧
    low hf PJ 3 0 1 = D 0 2 * U * e * hf + P 2 * U1 * e * hf ∧
    low hf PJ 3 0 2 = D 0 4 * U * e * hf + P 4 * U1 * e * hf ∧
    low hf PJ 3 0 3 = D 0 5 * U * e * hf + P 5 * U1 * e * hf + U1 * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v31 [c : Ctx U Ui e hf] :
    low hf PJ 3 1 0 = D 0 2 * U * e * hf + P 2 * U1 * e * hf ∧
    low hf PJ 3 1 1 = D 1 2 * U * e - 2 * P 1 * U * e - D 3 0 * U * e * hf ∧
    low hf PJ 3 1 2 = D 1 4 * U * e * hf + D 2 2 * U * e * hf + P 0 * U * e - D 3 1 * U * e * hf - P 3 * U * e - P 5 * U * e - U ∧
    low hf PJ 3 1 3 = D 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (D 1 2 * U * e - 2 * P 1 * U * e) * c.hh
  · fr_calc low using (P 0 * U * e - P 3 * U * e - P 5 * U * e - U) * c.hh
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v32 [c : Ctx U Ui e hf] :
    low hf PJ 3 2 0 = D 0 4 * U * e * hf + P 4 * U1 * e * hf ∧
    low hf PJ 3 2 1 = D 1 4 * U * e * hf + D 2 2 * U * e * hf + P 0 * U * e + P 5 * U * e + U - D 3 1 * U * e * hf - P 3 * U * e ∧
    low hf PJ 3 2 2 = 2 * P 1 * U * e + D 2 4 * U * e - D 3 3 * U * e * hf ∧
    low hf PJ 3 2 3 = D 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (P 0 * U * e + P 5 * U * e + U - P 3 * U * e) * c.hh
  · fr_calc low using (2 * P 1 * U * e + D 2 4 * U * e) * c.hh
  · fr_calc low using (0 : R) * c.hU

@[frame_ein]
theorem low_v33 [c : Ctx U Ui e hf] :
    low hf PJ 3 3 0 = D 0 5 * U * e * hf + P 5 * U1 * e * hf + U1 * hf ∧
    low hf PJ 3 3 1 = D 1 5 * U * e * hf - 2 * P 4 * U * e ∧
    low hf PJ 3 3 2 = 2 * P 2 * U * e + D 2 5 * U * e * hf ∧
    low hf PJ 3 3 3 = D 3 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc low using (0 : R) * c.hU
  · fr_calc low using (-2 * P 4 * U * e) * c.hh
  · fr_calc low using (2 * P 2 * U * e) * c.hh
  · fr_calc low using (0 : R) * c.hU

/-! 接続の係数の値 -/

@[frame_ein]
theorem up_v00 [c : Ctx U Ui e hf] :
    up hf PJ 0 0 0 = U1 * Ui * hf ∧
    up hf PJ 0 0 1 = 0 ∧
    up hf PJ 0 0 2 = 0 ∧
    up hf PJ 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (0 : R) * c.hU

@[frame_ein]
theorem up_v01 [c : Ctx U Ui e hf] :
    up hf PJ 0 1 0 = 0 ∧
    up hf PJ 0 1 1 = D 0 0 * e * hf + P 0 * U1 * Ui * e * hf + U1 * Ui * hf ∧
    up hf PJ 0 1 2 = D 0 1 * e * hf + P 1 * U1 * Ui * e * hf ∧
    up hf PJ 0 1 3 = D 0 2 * e * hf + P 2 * U1 * Ui * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (D 0 0 * e * hf) * c.hU
  · fr_calc up using (D 0 1 * e * hf) * c.hU
  · fr_calc up using (D 0 2 * e * hf) * c.hU

@[frame_ein]
theorem up_v02 [c : Ctx U Ui e hf] :
    up hf PJ 0 2 0 = 0 ∧
    up hf PJ 0 2 1 = D 0 1 * e * hf + P 1 * U1 * Ui * e * hf ∧
    up hf PJ 0 2 2 = D 0 3 * e * hf + P 3 * U1 * Ui * e * hf + U1 * Ui * hf ∧
    up hf PJ 0 2 3 = D 0 4 * e * hf + P 4 * U1 * Ui * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (D 0 1 * e * hf) * c.hU
  · fr_calc up using (D 0 3 * e * hf) * c.hU
  · fr_calc up using (D 0 4 * e * hf) * c.hU

@[frame_ein]
theorem up_v03 [c : Ctx U Ui e hf] :
    up hf PJ 0 3 0 = 0 ∧
    up hf PJ 0 3 1 = D 0 2 * e * hf + P 2 * U1 * Ui * e * hf ∧
    up hf PJ 0 3 2 = D 0 4 * e * hf + P 4 * U1 * Ui * e * hf ∧
    up hf PJ 0 3 3 = D 0 5 * e * hf + P 5 * U1 * Ui * e * hf + U1 * Ui * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (D 0 2 * e * hf) * c.hU
  · fr_calc up using (D 0 4 * e * hf) * c.hU
  · fr_calc up using (D 0 5 * e * hf) * c.hU

@[frame_ein]
theorem up_v10 [c : Ctx U Ui e hf] :
    up hf PJ 1 0 0 = 0 ∧
    up hf PJ 1 0 1 = D 0 0 * e * hf + U1 * Ui * hf ∧
    up hf PJ 1 0 2 = D 0 1 * e * hf ∧
    up hf PJ 1 0 3 = D 0 2 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (D 0 0 * e * hf) * c.hU + (-D 0 0 * P 0 * U * Ui * hf - D 0 1 * P 1 * U * Ui * hf - D 0 2 * P 2 * U * Ui * hf - P 0 * P 0 * U1 * Ui * hf - P 1 * P 1 * U1 * Ui * hf - P 2 * P 2 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 0 1 * e * hf) * c.hU + (-D 0 1 * P 0 * U * Ui * hf - D 0 3 * P 1 * U * Ui * hf - D 0 4 * P 2 * U * Ui * hf - P 0 * P 1 * U1 * Ui * hf - P 1 * P 3 * U1 * Ui * hf - P 2 * P 4 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 0 2 * e * hf) * c.hU + (-D 0 2 * P 0 * U * Ui * hf - D 0 4 * P 1 * U * Ui * hf - D 0 5 * P 2 * U * Ui * hf - P 0 * P 2 * U1 * Ui * hf - P 1 * P 4 * U1 * Ui * hf - P 2 * P 5 * U1 * Ui * hf) * c.he

@[frame_ein]
theorem up_v11 [c : Ctx U Ui e hf] :
    up hf PJ 1 1 0 = D 0 0 * e * hf + U1 * Ui * hf ∧
    up hf PJ 1 1 1 = D 1 0 * e * hf ∧
    up hf PJ 1 1 2 = D 2 0 * e * hf - P 2 * e ∧
    up hf PJ 1 1 3 = D 3 0 * e * hf + P 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 0 * e * hf) * c.hU + (-D 0 0 * P 0 * U * Ui * hf - D 0 1 * P 1 * U * Ui * hf - D 0 2 * P 2 * U * Ui * hf - P 0 * P 0 * U1 * Ui * hf - P 1 * P 1 * U1 * Ui * hf - P 2 * P 2 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 1 0 * e * hf) * c.hU + (D 2 0 * P 1 * U * Ui * hf + D 3 0 * P 2 * U * Ui * hf - D 1 0 * P 0 * U * Ui * hf - D 1 1 * P 1 * U * Ui - D 1 2 * P 2 * U * Ui) * c.he
  · fr_calc up using (D 2 0 * e * hf - P 2 * e) * c.hU + (D 3 1 * P 2 * U * Ui * hf + P 0 * P 2 * U * Ui + P 2 * P 3 * U * Ui + P 2 * P 5 * U * Ui - D 1 3 * P 1 * U * Ui * hf - D 1 4 * P 2 * U * Ui * hf - D 2 0 * P 0 * U * Ui * hf - D 2 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc up using (D 3 0 * e * hf + P 1 * e) * c.hU + (D 2 2 * P 1 * U * Ui * hf - D 1 4 * P 1 * U * Ui * hf - D 1 5 * P 2 * U * Ui * hf - D 3 0 * P 0 * U * Ui * hf - D 3 1 * P 1 * U * Ui * hf - P 0 * P 1 * U * Ui - P 1 * P 3 * U * Ui - P 1 * P 5 * U * Ui) * c.he

@[frame_ein]
theorem up_v12 [c : Ctx U Ui e hf] :
    up hf PJ 1 2 0 = D 0 1 * e * hf ∧
    up hf PJ 1 2 1 = D 2 0 * e * hf - P 2 * e ∧
    up hf PJ 1 2 2 = D 2 1 * e - 2 * P 4 * e - D 1 3 * e * hf ∧
    up hf PJ 1 2 3 = D 2 2 * e * hf + D 3 1 * e * hf + P 3 * e - 1 - D 1 4 * e * hf - P 5 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 1 * e * hf) * c.hU + (-D 0 1 * P 0 * U * Ui * hf - D 0 3 * P 1 * U * Ui * hf - D 0 4 * P 2 * U * Ui * hf - P 0 * P 1 * U1 * Ui * hf - P 1 * P 3 * U1 * Ui * hf - P 2 * P 4 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 2 0 * e * hf - P 2 * e) * c.hU + (D 3 1 * P 2 * U * Ui * hf + P 2 * P 3 * U * Ui - 2 * P 1 * P 4 * U * Ui - D 1 3 * P 1 * U * Ui * hf - D 1 4 * P 2 * U * Ui * hf - D 2 0 * P 0 * U * Ui * hf - D 2 2 * P 2 * U * Ui * hf - P 0 * P 2 * U * Ui - P 2 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 2 1 * e - 2 * P 4 * e - D 1 3 * e * hf) * c.hU + (2 * P 0 * P 4 * U * Ui + D 1 3 * P 0 * U * Ui * hf + D 3 3 * P 2 * U * Ui * hf - 2 * P 1 * P 2 * U * Ui - D 2 1 * P 0 * U * Ui - D 2 3 * P 1 * U * Ui * hf - D 2 4 * P 2 * U * Ui) * c.he
  · fr_calc up using (D 2 2 * e * hf + D 3 1 * e * hf + P 3 * e - 1 - D 1 4 * e * hf - P 5 * e) * c.hU + (2 * P 1 * P 1 * U * Ui + D 1 4 * P 0 * U * Ui * hf + P 0 * P 0 * U * Ui + P 0 * P 5 * U * Ui - D 2 2 * P 0 * U * Ui * hf - D 2 5 * P 2 * U * Ui * hf - D 3 1 * P 0 * U * Ui * hf - D 3 3 * P 1 * U * Ui * hf - P 0 * P 3 * U * Ui) * c.he

@[frame_ein]
theorem up_v13 [c : Ctx U Ui e hf] :
    up hf PJ 1 3 0 = D 0 2 * e * hf ∧
    up hf PJ 1 3 1 = D 3 0 * e * hf + P 1 * e ∧
    up hf PJ 1 3 2 = 1 + D 2 2 * e * hf + D 3 1 * e * hf + P 3 * e - D 1 4 * e * hf - P 5 * e ∧
    up hf PJ 1 3 3 = 2 * P 4 * e + D 3 2 * e - D 1 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 2 * e * hf) * c.hU + (-D 0 2 * P 0 * U * Ui * hf - D 0 4 * P 1 * U * Ui * hf - D 0 5 * P 2 * U * Ui * hf - P 0 * P 2 * U1 * Ui * hf - P 1 * P 4 * U1 * Ui * hf - P 2 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 3 0 * e * hf + P 1 * e) * c.hU + (2 * P 2 * P 4 * U * Ui + D 2 2 * P 1 * U * Ui * hf + P 0 * P 1 * U * Ui + P 1 * P 3 * U * Ui - D 1 4 * P 1 * U * Ui * hf - D 1 5 * P 2 * U * Ui * hf - D 3 0 * P 0 * U * Ui * hf - D 3 1 * P 1 * U * Ui * hf - P 1 * P 5 * U * Ui) * c.he
  · fr_calc up using (1 + D 2 2 * e * hf + D 3 1 * e * hf + P 3 * e - D 1 4 * e * hf - P 5 * e) * c.hU + (D 1 4 * P 0 * U * Ui * hf + P 0 * P 5 * U * Ui - 2 * P 2 * P 2 * U * Ui - D 2 2 * P 0 * U * Ui * hf - D 2 5 * P 2 * U * Ui * hf - D 3 1 * P 0 * U * Ui * hf - D 3 3 * P 1 * U * Ui * hf - P 0 * P 0 * U * Ui - P 0 * P 3 * U * Ui) * c.he
  · fr_calc up using (2 * P 4 * e + D 3 2 * e - D 1 5 * e * hf) * c.hU + (2 * P 1 * P 2 * U * Ui + D 1 5 * P 0 * U * Ui * hf + D 2 5 * P 1 * U * Ui * hf - 2 * P 0 * P 4 * U * Ui - D 3 2 * P 0 * U * Ui - D 3 4 * P 1 * U * Ui - D 3 5 * P 2 * U * Ui * hf) * c.he

@[frame_ein]
theorem up_v20 [c : Ctx U Ui e hf] :
    up hf PJ 2 0 0 = 0 ∧
    up hf PJ 2 0 1 = D 0 1 * e * hf ∧
    up hf PJ 2 0 2 = D 0 3 * e * hf + U1 * Ui * hf ∧
    up hf PJ 2 0 3 = D 0 4 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (D 0 1 * e * hf) * c.hU + (-D 0 0 * P 1 * U * Ui * hf - D 0 1 * P 3 * U * Ui * hf - D 0 2 * P 4 * U * Ui * hf - P 0 * P 1 * U1 * Ui * hf - P 1 * P 3 * U1 * Ui * hf - P 2 * P 4 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 0 3 * e * hf) * c.hU + (-D 0 1 * P 1 * U * Ui * hf - D 0 3 * P 3 * U * Ui * hf - D 0 4 * P 4 * U * Ui * hf - P 1 * P 1 * U1 * Ui * hf - P 3 * P 3 * U1 * Ui * hf - P 4 * P 4 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 0 4 * e * hf) * c.hU + (-D 0 2 * P 1 * U * Ui * hf - D 0 4 * P 3 * U * Ui * hf - D 0 5 * P 4 * U * Ui * hf - P 1 * P 2 * U1 * Ui * hf - P 3 * P 4 * U1 * Ui * hf - P 4 * P 5 * U1 * Ui * hf) * c.he

@[frame_ein]
theorem up_v21 [c : Ctx U Ui e hf] :
    up hf PJ 2 1 0 = D 0 1 * e * hf ∧
    up hf PJ 2 1 1 = 2 * P 2 * e + D 1 1 * e - D 2 0 * e * hf ∧
    up hf PJ 2 1 2 = D 1 3 * e * hf + P 4 * e ∧
    up hf PJ 2 1 3 = 1 + D 1 4 * e * hf + D 3 1 * e * hf + P 5 * e - D 2 2 * e * hf - P 0 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 1 * e * hf) * c.hU + (-D 0 0 * P 1 * U * Ui * hf - D 0 1 * P 3 * U * Ui * hf - D 0 2 * P 4 * U * Ui * hf - P 0 * P 1 * U1 * Ui * hf - P 1 * P 3 * U1 * Ui * hf - P 2 * P 4 * U1 * Ui * hf) * c.he
  · fr_calc up using (2 * P 2 * e + D 1 1 * e - D 2 0 * e * hf) * c.hU + (2 * P 1 * P 4 * U * Ui + D 2 0 * P 3 * U * Ui * hf + D 3 0 * P 4 * U * Ui * hf - 2 * P 2 * P 3 * U * Ui - D 1 0 * P 1 * U * Ui * hf - D 1 1 * P 3 * U * Ui - D 1 2 * P 4 * U * Ui) * c.he
  · fr_calc up using (D 1 3 * e * hf + P 4 * e) * c.hU + (2 * P 1 * P 2 * U * Ui + D 3 1 * P 4 * U * Ui * hf + P 3 * P 4 * U * Ui + P 4 * P 5 * U * Ui - D 1 3 * P 3 * U * Ui * hf - D 1 4 * P 4 * U * Ui * hf - D 2 0 * P 1 * U * Ui * hf - D 2 2 * P 4 * U * Ui * hf - P 0 * P 4 * U * Ui) * c.he
  · fr_calc up using (1 + D 1 4 * e * hf + D 3 1 * e * hf + P 5 * e - D 2 2 * e * hf - P 0 * e) * c.hU + (D 2 2 * P 3 * U * Ui * hf + P 0 * P 3 * U * Ui - 2 * P 1 * P 1 * U * Ui - D 1 4 * P 3 * U * Ui * hf - D 1 5 * P 4 * U * Ui * hf - D 3 0 * P 1 * U * Ui * hf - D 3 1 * P 3 * U * Ui * hf - P 3 * P 3 * U * Ui - P 3 * P 5 * U * Ui) * c.he

@[frame_ein]
theorem up_v22 [c : Ctx U Ui e hf] :
    up hf PJ 2 2 0 = D 0 3 * e * hf + U1 * Ui * hf ∧
    up hf PJ 2 2 1 = D 1 3 * e * hf + P 4 * e ∧
    up hf PJ 2 2 2 = D 2 3 * e * hf ∧
    up hf PJ 2 2 3 = D 3 3 * e * hf - P 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 3 * e * hf) * c.hU + (-D 0 1 * P 1 * U * Ui * hf - D 0 3 * P 3 * U * Ui * hf - D 0 4 * P 4 * U * Ui * hf - P 1 * P 1 * U1 * Ui * hf - P 3 * P 3 * U1 * Ui * hf - P 4 * P 4 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 1 3 * e * hf + P 4 * e) * c.hU + (D 3 1 * P 4 * U * Ui * hf - D 1 3 * P 3 * U * Ui * hf - D 1 4 * P 4 * U * Ui * hf - D 2 0 * P 1 * U * Ui * hf - D 2 2 * P 4 * U * Ui * hf - P 0 * P 4 * U * Ui - P 3 * P 4 * U * Ui - P 4 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 2 3 * e * hf) * c.hU + (D 1 3 * P 1 * U * Ui * hf + D 3 3 * P 4 * U * Ui * hf - D 2 1 * P 1 * U * Ui - D 2 3 * P 3 * U * Ui * hf - D 2 4 * P 4 * U * Ui) * c.he
  · fr_calc up using (D 3 3 * e * hf - P 1 * e) * c.hU + (D 1 4 * P 1 * U * Ui * hf + P 0 * P 1 * U * Ui + P 1 * P 3 * U * Ui + P 1 * P 5 * U * Ui - D 2 2 * P 1 * U * Ui * hf - D 2 5 * P 4 * U * Ui * hf - D 3 1 * P 1 * U * Ui * hf - D 3 3 * P 3 * U * Ui * hf) * c.he

@[frame_ein]
theorem up_v23 [c : Ctx U Ui e hf] :
    up hf PJ 2 3 0 = D 0 4 * e * hf ∧
    up hf PJ 2 3 1 = D 1 4 * e * hf + D 3 1 * e * hf + P 5 * e - 1 - D 2 2 * e * hf - P 0 * e ∧
    up hf PJ 2 3 2 = D 3 3 * e * hf - P 1 * e ∧
    up hf PJ 2 3 3 = D 3 4 * e - 2 * P 2 * e - D 2 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 4 * e * hf) * c.hU + (-D 0 2 * P 1 * U * Ui * hf - D 0 4 * P 3 * U * Ui * hf - D 0 5 * P 4 * U * Ui * hf - P 1 * P 2 * U1 * Ui * hf - P 3 * P 4 * U1 * Ui * hf - P 4 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 1 4 * e * hf + D 3 1 * e * hf + P 5 * e - 1 - D 2 2 * e * hf - P 0 * e) * c.hU + (2 * P 4 * P 4 * U * Ui + D 2 2 * P 3 * U * Ui * hf + P 0 * P 3 * U * Ui + P 3 * P 3 * U * Ui - D 1 4 * P 3 * U * Ui * hf - D 1 5 * P 4 * U * Ui * hf - D 3 0 * P 1 * U * Ui * hf - D 3 1 * P 3 * U * Ui * hf - P 3 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 3 3 * e * hf - P 1 * e) * c.hU + (D 1 4 * P 1 * U * Ui * hf + P 1 * P 5 * U * Ui - 2 * P 2 * P 4 * U * Ui - D 2 2 * P 1 * U * Ui * hf - D 2 5 * P 4 * U * Ui * hf - D 3 1 * P 1 * U * Ui * hf - D 3 3 * P 3 * U * Ui * hf - P 0 * P 1 * U * Ui - P 1 * P 3 * U * Ui) * c.he
  · fr_calc up using (D 3 4 * e - 2 * P 2 * e - D 2 5 * e * hf) * c.hU + (2 * P 2 * P 3 * U * Ui + D 1 5 * P 1 * U * Ui * hf + D 2 5 * P 3 * U * Ui * hf - 2 * P 1 * P 4 * U * Ui - D 3 2 * P 1 * U * Ui - D 3 4 * P 3 * U * Ui - D 3 5 * P 4 * U * Ui * hf) * c.he

@[frame_ein]
theorem up_v30 [c : Ctx U Ui e hf] :
    up hf PJ 3 0 0 = 0 ∧
    up hf PJ 3 0 1 = D 0 2 * e * hf ∧
    up hf PJ 3 0 2 = D 0 4 * e * hf ∧
    up hf PJ 3 0 3 = D 0 5 * e * hf + U1 * Ui * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (0 : R) * c.hU
  · fr_calc up using (D 0 2 * e * hf) * c.hU + (-D 0 0 * P 2 * U * Ui * hf - D 0 1 * P 4 * U * Ui * hf - D 0 2 * P 5 * U * Ui * hf - P 0 * P 2 * U1 * Ui * hf - P 1 * P 4 * U1 * Ui * hf - P 2 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 0 4 * e * hf) * c.hU + (-D 0 1 * P 2 * U * Ui * hf - D 0 3 * P 4 * U * Ui * hf - D 0 4 * P 5 * U * Ui * hf - P 1 * P 2 * U1 * Ui * hf - P 3 * P 4 * U1 * Ui * hf - P 4 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 0 5 * e * hf) * c.hU + (-D 0 2 * P 2 * U * Ui * hf - D 0 4 * P 4 * U * Ui * hf - D 0 5 * P 5 * U * Ui * hf - P 2 * P 2 * U1 * Ui * hf - P 4 * P 4 * U1 * Ui * hf - P 5 * P 5 * U1 * Ui * hf) * c.he

@[frame_ein]
theorem up_v31 [c : Ctx U Ui e hf] :
    up hf PJ 3 1 0 = D 0 2 * e * hf ∧
    up hf PJ 3 1 1 = D 1 2 * e - 2 * P 1 * e - D 3 0 * e * hf ∧
    up hf PJ 3 1 2 = D 1 4 * e * hf + D 2 2 * e * hf + P 0 * e - 1 - D 3 1 * e * hf - P 3 * e ∧
    up hf PJ 3 1 3 = D 1 5 * e * hf - P 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 2 * e * hf) * c.hU + (-D 0 0 * P 2 * U * Ui * hf - D 0 1 * P 4 * U * Ui * hf - D 0 2 * P 5 * U * Ui * hf - P 0 * P 2 * U1 * Ui * hf - P 1 * P 4 * U1 * Ui * hf - P 2 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 1 2 * e - 2 * P 1 * e - D 3 0 * e * hf) * c.hU + (2 * P 1 * P 5 * U * Ui + D 2 0 * P 4 * U * Ui * hf + D 3 0 * P 5 * U * Ui * hf - 2 * P 2 * P 4 * U * Ui - D 1 0 * P 2 * U * Ui * hf - D 1 1 * P 4 * U * Ui - D 1 2 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 1 4 * e * hf + D 2 2 * e * hf + P 0 * e - 1 - D 3 1 * e * hf - P 3 * e) * c.hU + (2 * P 2 * P 2 * U * Ui + D 3 1 * P 5 * U * Ui * hf + P 3 * P 5 * U * Ui + P 5 * P 5 * U * Ui - D 1 3 * P 4 * U * Ui * hf - D 1 4 * P 5 * U * Ui * hf - D 2 0 * P 2 * U * Ui * hf - D 2 2 * P 5 * U * Ui * hf - P 0 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 1 5 * e * hf - P 4 * e) * c.hU + (D 2 2 * P 4 * U * Ui * hf + P 0 * P 4 * U * Ui - 2 * P 1 * P 2 * U * Ui - D 1 4 * P 4 * U * Ui * hf - D 1 5 * P 5 * U * Ui * hf - D 3 0 * P 2 * U * Ui * hf - D 3 1 * P 4 * U * Ui * hf - P 3 * P 4 * U * Ui - P 4 * P 5 * U * Ui) * c.he

@[frame_ein]
theorem up_v32 [c : Ctx U Ui e hf] :
    up hf PJ 3 2 0 = D 0 4 * e * hf ∧
    up hf PJ 3 2 1 = 1 + D 1 4 * e * hf + D 2 2 * e * hf + P 0 * e - D 3 1 * e * hf - P 3 * e ∧
    up hf PJ 3 2 2 = 2 * P 1 * e + D 2 4 * e - D 3 3 * e * hf ∧
    up hf PJ 3 2 3 = D 2 5 * e * hf + P 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 4 * e * hf) * c.hU + (-D 0 1 * P 2 * U * Ui * hf - D 0 3 * P 4 * U * Ui * hf - D 0 4 * P 5 * U * Ui * hf - P 1 * P 2 * U1 * Ui * hf - P 3 * P 4 * U1 * Ui * hf - P 4 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (1 + D 1 4 * e * hf + D 2 2 * e * hf + P 0 * e - D 3 1 * e * hf - P 3 * e) * c.hU + (D 3 1 * P 5 * U * Ui * hf + P 3 * P 5 * U * Ui - 2 * P 4 * P 4 * U * Ui - D 1 3 * P 4 * U * Ui * hf - D 1 4 * P 5 * U * Ui * hf - D 2 0 * P 2 * U * Ui * hf - D 2 2 * P 5 * U * Ui * hf - P 0 * P 5 * U * Ui - P 5 * P 5 * U * Ui) * c.he
  · fr_calc up using (2 * P 1 * e + D 2 4 * e - D 3 3 * e * hf) * c.hU + (2 * P 2 * P 4 * U * Ui + D 1 3 * P 2 * U * Ui * hf + D 3 3 * P 5 * U * Ui * hf - 2 * P 1 * P 5 * U * Ui - D 2 1 * P 2 * U * Ui - D 2 3 * P 4 * U * Ui * hf - D 2 4 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 2 5 * e * hf + P 2 * e) * c.hU + (2 * P 1 * P 4 * U * Ui + D 1 4 * P 2 * U * Ui * hf + P 0 * P 2 * U * Ui + P 2 * P 5 * U * Ui - D 2 2 * P 2 * U * Ui * hf - D 2 5 * P 5 * U * Ui * hf - D 3 1 * P 2 * U * Ui * hf - D 3 3 * P 4 * U * Ui * hf - P 2 * P 3 * U * Ui) * c.he

@[frame_ein]
theorem up_v33 [c : Ctx U Ui e hf] :
    up hf PJ 3 3 0 = D 0 5 * e * hf + U1 * Ui * hf ∧
    up hf PJ 3 3 1 = D 1 5 * e * hf - P 4 * e ∧
    up hf PJ 3 3 2 = D 2 5 * e * hf + P 2 * e ∧
    up hf PJ 3 3 3 = D 3 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc up using (D 0 5 * e * hf) * c.hU + (-D 0 2 * P 2 * U * Ui * hf - D 0 4 * P 4 * U * Ui * hf - D 0 5 * P 5 * U * Ui * hf - P 2 * P 2 * U1 * Ui * hf - P 4 * P 4 * U1 * Ui * hf - P 5 * P 5 * U1 * Ui * hf) * c.he
  · fr_calc up using (D 1 5 * e * hf - P 4 * e) * c.hU + (D 2 2 * P 4 * U * Ui * hf + P 0 * P 4 * U * Ui + P 3 * P 4 * U * Ui + P 4 * P 5 * U * Ui - D 1 4 * P 4 * U * Ui * hf - D 1 5 * P 5 * U * Ui * hf - D 3 0 * P 2 * U * Ui * hf - D 3 1 * P 4 * U * Ui * hf) * c.he
  · fr_calc up using (D 2 5 * e * hf + P 2 * e) * c.hU + (D 1 4 * P 2 * U * Ui * hf - D 2 2 * P 2 * U * Ui * hf - D 2 5 * P 5 * U * Ui * hf - D 3 1 * P 2 * U * Ui * hf - D 3 3 * P 4 * U * Ui * hf - P 0 * P 2 * U * Ui - P 2 * P 3 * U * Ui - P 2 * P 5 * U * Ui) * c.he
  · fr_calc up using (D 3 5 * e * hf) * c.hU + (D 1 5 * P 2 * U * Ui * hf + D 2 5 * P 4 * U * Ui * hf - D 3 2 * P 2 * U * Ui - D 3 4 * P 4 * U * Ui - D 3 5 * P 5 * U * Ui * hf) * c.he

/-! Koszul の公式の値の微分 -/

@[frame_ein]
theorem dlow_v000 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 0 0 0 = -U2 * hf ∧
    dlow hf PJ 0 0 0 1 = 0 ∧
    dlow hf PJ 0 0 0 2 = 0 ∧
    dlow hf PJ 0 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v001 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 0 1 0 = 0 ∧
    dlow hf PJ 0 0 1 1 = -D 0 0 * U1 * e - DD 0 0 0 * U * e * hf - P 0 * U2 * e * hf - U2 * hf ∧
    dlow hf PJ 0 0 1 2 = -D 0 1 * U1 * e - DD 0 0 1 * U * e * hf - P 1 * U2 * e * hf ∧
    dlow hf PJ 0 0 1 3 = -D 0 2 * U1 * e - DD 0 0 2 * U * e * hf - P 2 * U2 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-D 0 0 * U1 * e) * c.hh
  · fr_calc dlow using (-D 0 1 * U1 * e) * c.hh
  · fr_calc dlow using (-D 0 2 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v002 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 0 2 0 = 0 ∧
    dlow hf PJ 0 0 2 1 = -D 0 1 * U1 * e - DD 0 0 1 * U * e * hf - P 1 * U2 * e * hf ∧
    dlow hf PJ 0 0 2 2 = -D 0 3 * U1 * e - DD 0 0 3 * U * e * hf - P 3 * U2 * e * hf - U2 * hf ∧
    dlow hf PJ 0 0 2 3 = -D 0 4 * U1 * e - DD 0 0 4 * U * e * hf - P 4 * U2 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-D 0 1 * U1 * e) * c.hh
  · fr_calc dlow using (-D 0 3 * U1 * e) * c.hh
  · fr_calc dlow using (-D 0 4 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v003 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 0 3 0 = 0 ∧
    dlow hf PJ 0 0 3 1 = -D 0 2 * U1 * e - DD 0 0 2 * U * e * hf - P 2 * U2 * e * hf ∧
    dlow hf PJ 0 0 3 2 = -D 0 4 * U1 * e - DD 0 0 4 * U * e * hf - P 4 * U2 * e * hf ∧
    dlow hf PJ 0 0 3 3 = -D 0 5 * U1 * e - DD 0 0 5 * U * e * hf - P 5 * U2 * e * hf - U2 * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-D 0 2 * U1 * e) * c.hh
  · fr_calc dlow using (-D 0 4 * U1 * e) * c.hh
  · fr_calc dlow using (-D 0 5 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v011 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 1 1 0 = D 0 0 * U1 * e + DD 0 0 0 * U * e * hf + P 0 * U2 * e * hf + U2 * hf ∧
    dlow hf PJ 0 1 1 1 = D 1 0 * U1 * e * hf + DD 0 1 0 * U * e * hf ∧
    dlow hf PJ 0 1 1 2 = D 2 0 * U1 * e * hf + DD 0 2 0 * U * e * hf - 2 * D 0 2 * U * e - 2 * P 2 * U1 * e ∧
    dlow hf PJ 0 1 1 3 = 2 * D 0 1 * U * e + 2 * P 1 * U1 * e + D 3 0 * U1 * e * hf + DD 0 3 0 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 0 * U1 * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 0 2 * U * e - 2 * P 2 * U1 * e) * c.hh
  · fr_calc dlow using (2 * D 0 1 * U * e + 2 * P 1 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v012 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 1 2 0 = D 0 1 * U1 * e + DD 0 0 1 * U * e * hf + P 1 * U2 * e * hf ∧
    dlow hf PJ 0 1 2 1 = D 2 0 * U1 * e * hf + DD 0 2 0 * U * e * hf ∧
    dlow hf PJ 0 1 2 2 = D 2 1 * U1 * e + DD 0 2 1 * U * e - 2 * D 0 4 * U * e - 2 * P 4 * U1 * e - D 1 3 * U1 * e * hf - DD 0 1 3 * U * e * hf ∧
    dlow hf PJ 0 1 2 3 = D 0 3 * U * e + D 2 2 * U1 * e * hf + D 3 1 * U1 * e * hf + DD 0 2 2 * U * e * hf + DD 0 3 1 * U * e * hf + P 3 * U1 * e - D 0 0 * U * e - D 0 5 * U * e - D 1 4 * U1 * e * hf - DD 0 1 4 * U * e * hf - P 0 * U1 * e - P 5 * U1 * e - U1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 1 * U1 * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 2 1 * U1 * e + DD 0 2 1 * U * e - 2 * D 0 4 * U * e - 2 * P 4 * U1 * e) * c.hh
  · fr_calc dlow using (D 0 3 * U * e + P 3 * U1 * e - D 0 0 * U * e - D 0 5 * U * e - P 0 * U1 * e - P 5 * U1 * e - U1) * c.hh

@[frame_ein]
theorem dlow_v013 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 1 3 0 = D 0 2 * U1 * e + DD 0 0 2 * U * e * hf + P 2 * U2 * e * hf ∧
    dlow hf PJ 0 1 3 1 = D 3 0 * U1 * e * hf + DD 0 3 0 * U * e * hf ∧
    dlow hf PJ 0 1 3 2 = D 0 0 * U * e + D 0 3 * U * e + D 2 2 * U1 * e * hf + D 3 1 * U1 * e * hf + DD 0 2 2 * U * e * hf + DD 0 3 1 * U * e * hf + P 0 * U1 * e + P 3 * U1 * e + U1 - D 0 5 * U * e - D 1 4 * U1 * e * hf - DD 0 1 4 * U * e * hf - P 5 * U1 * e ∧
    dlow hf PJ 0 1 3 3 = 2 * D 0 4 * U * e + 2 * P 4 * U1 * e + D 3 2 * U1 * e + DD 0 3 2 * U * e - D 1 5 * U1 * e * hf - DD 0 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 2 * U1 * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 0 0 * U * e + D 0 3 * U * e + P 0 * U1 * e + P 3 * U1 * e + U1 - D 0 5 * U * e - P 5 * U1 * e) * c.hh
  · fr_calc dlow using (2 * D 0 4 * U * e + 2 * P 4 * U1 * e + D 3 2 * U1 * e + DD 0 3 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v021 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 2 1 0 = D 0 1 * U1 * e + DD 0 0 1 * U * e * hf + P 1 * U2 * e * hf ∧
    dlow hf PJ 0 2 1 1 = 2 * D 0 2 * U * e + 2 * P 2 * U1 * e + D 1 1 * U1 * e + DD 0 1 1 * U * e - D 2 0 * U1 * e * hf - DD 0 2 0 * U * e * hf ∧
    dlow hf PJ 0 2 1 2 = D 1 3 * U1 * e * hf + DD 0 1 3 * U * e * hf ∧
    dlow hf PJ 0 2 1 3 = D 0 3 * U * e + D 0 5 * U * e + D 1 4 * U1 * e * hf + D 3 1 * U1 * e * hf + DD 0 1 4 * U * e * hf + DD 0 3 1 * U * e * hf + P 3 * U1 * e + P 5 * U1 * e + U1 - D 0 0 * U * e - D 2 2 * U1 * e * hf - DD 0 2 2 * U * e * hf - P 0 * U1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 1 * U1 * e) * c.hh
  · fr_calc dlow using (2 * D 0 2 * U * e + 2 * P 2 * U1 * e + D 1 1 * U1 * e + DD 0 1 1 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 0 3 * U * e + D 0 5 * U * e + P 3 * U1 * e + P 5 * U1 * e + U1 - D 0 0 * U * e - P 0 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v022 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 2 2 0 = D 0 3 * U1 * e + DD 0 0 3 * U * e * hf + P 3 * U2 * e * hf + U2 * hf ∧
    dlow hf PJ 0 2 2 1 = 2 * D 0 4 * U * e + 2 * P 4 * U1 * e + D 1 3 * U1 * e * hf + DD 0 1 3 * U * e * hf ∧
    dlow hf PJ 0 2 2 2 = D 2 3 * U1 * e * hf + DD 0 2 3 * U * e * hf ∧
    dlow hf PJ 0 2 2 3 = D 3 3 * U1 * e * hf + DD 0 3 3 * U * e * hf - 2 * D 0 1 * U * e - 2 * P 1 * U1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 3 * U1 * e) * c.hh
  · fr_calc dlow using (2 * D 0 4 * U * e + 2 * P 4 * U1 * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 0 1 * U * e - 2 * P 1 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v023 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 2 3 0 = D 0 4 * U1 * e + DD 0 0 4 * U * e * hf + P 4 * U2 * e * hf ∧
    dlow hf PJ 0 2 3 1 = D 0 5 * U * e + D 1 4 * U1 * e * hf + D 3 1 * U1 * e * hf + DD 0 1 4 * U * e * hf + DD 0 3 1 * U * e * hf + P 5 * U1 * e - D 0 0 * U * e - D 0 3 * U * e - D 2 2 * U1 * e * hf - DD 0 2 2 * U * e * hf - P 0 * U1 * e - P 3 * U1 * e - U1 ∧
    dlow hf PJ 0 2 3 2 = D 3 3 * U1 * e * hf + DD 0 3 3 * U * e * hf ∧
    dlow hf PJ 0 2 3 3 = D 3 4 * U1 * e + DD 0 3 4 * U * e - 2 * D 0 2 * U * e - 2 * P 2 * U1 * e - D 2 5 * U1 * e * hf - DD 0 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 4 * U1 * e) * c.hh
  · fr_calc dlow using (D 0 5 * U * e + P 5 * U1 * e - D 0 0 * U * e - D 0 3 * U * e - P 0 * U1 * e - P 3 * U1 * e - U1) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 3 4 * U1 * e + DD 0 3 4 * U * e - 2 * D 0 2 * U * e - 2 * P 2 * U1 * e) * c.hh

@[frame_ein]
theorem dlow_v031 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 3 1 0 = D 0 2 * U1 * e + DD 0 0 2 * U * e * hf + P 2 * U2 * e * hf ∧
    dlow hf PJ 0 3 1 1 = D 1 2 * U1 * e + DD 0 1 2 * U * e - 2 * D 0 1 * U * e - 2 * P 1 * U1 * e - D 3 0 * U1 * e * hf - DD 0 3 0 * U * e * hf ∧
    dlow hf PJ 0 3 1 2 = D 0 0 * U * e + D 1 4 * U1 * e * hf + D 2 2 * U1 * e * hf + DD 0 1 4 * U * e * hf + DD 0 2 2 * U * e * hf + P 0 * U1 * e - D 0 3 * U * e - D 0 5 * U * e - D 3 1 * U1 * e * hf - DD 0 3 1 * U * e * hf - P 3 * U1 * e - P 5 * U1 * e - U1 ∧
    dlow hf PJ 0 3 1 3 = D 1 5 * U1 * e * hf + DD 0 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 2 * U1 * e) * c.hh
  · fr_calc dlow using (D 1 2 * U1 * e + DD 0 1 2 * U * e - 2 * D 0 1 * U * e - 2 * P 1 * U1 * e) * c.hh
  · fr_calc dlow using (D 0 0 * U * e + P 0 * U1 * e - D 0 3 * U * e - D 0 5 * U * e - P 3 * U1 * e - P 5 * U1 * e - U1) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v032 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 3 2 0 = D 0 4 * U1 * e + DD 0 0 4 * U * e * hf + P 4 * U2 * e * hf ∧
    dlow hf PJ 0 3 2 1 = D 0 0 * U * e + D 0 5 * U * e + D 1 4 * U1 * e * hf + D 2 2 * U1 * e * hf + DD 0 1 4 * U * e * hf + DD 0 2 2 * U * e * hf + P 0 * U1 * e + P 5 * U1 * e + U1 - D 0 3 * U * e - D 3 1 * U1 * e * hf - DD 0 3 1 * U * e * hf - P 3 * U1 * e ∧
    dlow hf PJ 0 3 2 2 = 2 * D 0 1 * U * e + 2 * P 1 * U1 * e + D 2 4 * U1 * e + DD 0 2 4 * U * e - D 3 3 * U1 * e * hf - DD 0 3 3 * U * e * hf ∧
    dlow hf PJ 0 3 2 3 = D 2 5 * U1 * e * hf + DD 0 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 4 * U1 * e) * c.hh
  · fr_calc dlow using (D 0 0 * U * e + D 0 5 * U * e + P 0 * U1 * e + P 5 * U1 * e + U1 - D 0 3 * U * e - P 3 * U1 * e) * c.hh
  · fr_calc dlow using (2 * D 0 1 * U * e + 2 * P 1 * U1 * e + D 2 4 * U1 * e + DD 0 2 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v033 [c : Ctx U Ui e hf] :
    dlow hf PJ 0 3 3 0 = D 0 5 * U1 * e + DD 0 0 5 * U * e * hf + P 5 * U2 * e * hf + U2 * hf ∧
    dlow hf PJ 0 3 3 1 = D 1 5 * U1 * e * hf + DD 0 1 5 * U * e * hf - 2 * D 0 4 * U * e - 2 * P 4 * U1 * e ∧
    dlow hf PJ 0 3 3 2 = 2 * D 0 2 * U * e + 2 * P 2 * U1 * e + D 2 5 * U1 * e * hf + DD 0 2 5 * U * e * hf ∧
    dlow hf PJ 0 3 3 3 = D 3 5 * U1 * e * hf + DD 0 3 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (D 0 5 * U1 * e) * c.hh
  · fr_calc dlow using (-2 * D 0 4 * U * e - 2 * P 4 * U1 * e) * c.hh
  · fr_calc dlow using (2 * D 0 2 * U * e + 2 * P 2 * U1 * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v100 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 0 0 0 = 0 ∧
    dlow hf PJ 1 0 0 1 = 0 ∧
    dlow hf PJ 1 0 0 2 = 0 ∧
    dlow hf PJ 1 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v110 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 1 0 0 = 0 ∧
    dlow hf PJ 1 1 0 1 = D 1 0 * U1 * e * hf + DD 1 0 0 * U * e * hf ∧
    dlow hf PJ 1 1 0 2 = D 1 1 * U1 * e * hf + DD 1 0 1 * U * e * hf ∧
    dlow hf PJ 1 1 0 3 = D 1 2 * U1 * e * hf + DD 1 0 2 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v111 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 1 1 0 = D 1 0 * U1 * e * hf + DD 1 0 0 * U * e * hf ∧
    dlow hf PJ 1 1 1 1 = DD 1 1 0 * U * e * hf ∧
    dlow hf PJ 1 1 1 2 = DD 1 2 0 * U * e * hf - 2 * D 1 2 * U * e ∧
    dlow hf PJ 1 1 1 3 = 2 * D 1 1 * U * e + DD 1 3 0 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 1 2 * U * e) * c.hh
  · fr_calc dlow using (2 * D 1 1 * U * e) * c.hh

@[frame_ein]
theorem dlow_v112 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 1 2 0 = D 1 1 * U1 * e * hf + DD 1 0 1 * U * e * hf ∧
    dlow hf PJ 1 1 2 1 = DD 1 2 0 * U * e * hf ∧
    dlow hf PJ 1 1 2 2 = DD 1 2 1 * U * e - 2 * D 1 4 * U * e - DD 1 1 3 * U * e * hf ∧
    dlow hf PJ 1 1 2 3 = D 1 3 * U * e + DD 1 2 2 * U * e * hf + DD 1 3 1 * U * e * hf - D 1 0 * U * e - D 1 5 * U * e - DD 1 1 4 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 1 2 1 * U * e - 2 * D 1 4 * U * e) * c.hh
  · fr_calc dlow using (D 1 3 * U * e - D 1 0 * U * e - D 1 5 * U * e) * c.hh

@[frame_ein]
theorem dlow_v113 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 1 3 0 = D 1 2 * U1 * e * hf + DD 1 0 2 * U * e * hf ∧
    dlow hf PJ 1 1 3 1 = DD 1 3 0 * U * e * hf ∧
    dlow hf PJ 1 1 3 2 = D 1 0 * U * e + D 1 3 * U * e + DD 1 2 2 * U * e * hf + DD 1 3 1 * U * e * hf - D 1 5 * U * e - DD 1 1 4 * U * e * hf ∧
    dlow hf PJ 1 1 3 3 = 2 * D 1 4 * U * e + DD 1 3 2 * U * e - DD 1 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 1 0 * U * e + D 1 3 * U * e - D 1 5 * U * e) * c.hh
  · fr_calc dlow using (2 * D 1 4 * U * e + DD 1 3 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v120 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 2 0 0 = 0 ∧
    dlow hf PJ 1 2 0 1 = D 1 1 * U1 * e * hf + DD 1 0 1 * U * e * hf ∧
    dlow hf PJ 1 2 0 2 = D 1 3 * U1 * e * hf + DD 1 0 3 * U * e * hf ∧
    dlow hf PJ 1 2 0 3 = D 1 4 * U1 * e * hf + DD 1 0 4 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v121 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 2 1 0 = D 1 1 * U1 * e * hf + DD 1 0 1 * U * e * hf ∧
    dlow hf PJ 1 2 1 1 = 2 * D 1 2 * U * e + DD 1 1 1 * U * e - DD 1 2 0 * U * e * hf ∧
    dlow hf PJ 1 2 1 2 = DD 1 1 3 * U * e * hf ∧
    dlow hf PJ 1 2 1 3 = D 1 3 * U * e + D 1 5 * U * e + DD 1 1 4 * U * e * hf + DD 1 3 1 * U * e * hf - D 1 0 * U * e - DD 1 2 2 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (2 * D 1 2 * U * e + DD 1 1 1 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 1 3 * U * e + D 1 5 * U * e - D 1 0 * U * e) * c.hh

@[frame_ein]
theorem dlow_v122 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 2 2 0 = D 1 3 * U1 * e * hf + DD 1 0 3 * U * e * hf ∧
    dlow hf PJ 1 2 2 1 = 2 * D 1 4 * U * e + DD 1 1 3 * U * e * hf ∧
    dlow hf PJ 1 2 2 2 = DD 1 2 3 * U * e * hf ∧
    dlow hf PJ 1 2 2 3 = DD 1 3 3 * U * e * hf - 2 * D 1 1 * U * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (2 * D 1 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 1 1 * U * e) * c.hh

@[frame_ein]
theorem dlow_v123 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 2 3 0 = D 1 4 * U1 * e * hf + DD 1 0 4 * U * e * hf ∧
    dlow hf PJ 1 2 3 1 = D 1 5 * U * e + DD 1 1 4 * U * e * hf + DD 1 3 1 * U * e * hf - D 1 0 * U * e - D 1 3 * U * e - DD 1 2 2 * U * e * hf ∧
    dlow hf PJ 1 2 3 2 = DD 1 3 3 * U * e * hf ∧
    dlow hf PJ 1 2 3 3 = DD 1 3 4 * U * e - 2 * D 1 2 * U * e - DD 1 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 1 5 * U * e - D 1 0 * U * e - D 1 3 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 1 3 4 * U * e - 2 * D 1 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v130 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 3 0 0 = 0 ∧
    dlow hf PJ 1 3 0 1 = D 1 2 * U1 * e * hf + DD 1 0 2 * U * e * hf ∧
    dlow hf PJ 1 3 0 2 = D 1 4 * U1 * e * hf + DD 1 0 4 * U * e * hf ∧
    dlow hf PJ 1 3 0 3 = D 1 5 * U1 * e * hf + DD 1 0 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v131 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 3 1 0 = D 1 2 * U1 * e * hf + DD 1 0 2 * U * e * hf ∧
    dlow hf PJ 1 3 1 1 = DD 1 1 2 * U * e - 2 * D 1 1 * U * e - DD 1 3 0 * U * e * hf ∧
    dlow hf PJ 1 3 1 2 = D 1 0 * U * e + DD 1 1 4 * U * e * hf + DD 1 2 2 * U * e * hf - D 1 3 * U * e - D 1 5 * U * e - DD 1 3 1 * U * e * hf ∧
    dlow hf PJ 1 3 1 3 = DD 1 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 1 1 2 * U * e - 2 * D 1 1 * U * e) * c.hh
  · fr_calc dlow using (D 1 0 * U * e - D 1 3 * U * e - D 1 5 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v132 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 3 2 0 = D 1 4 * U1 * e * hf + DD 1 0 4 * U * e * hf ∧
    dlow hf PJ 1 3 2 1 = D 1 0 * U * e + D 1 5 * U * e + DD 1 1 4 * U * e * hf + DD 1 2 2 * U * e * hf - D 1 3 * U * e - DD 1 3 1 * U * e * hf ∧
    dlow hf PJ 1 3 2 2 = 2 * D 1 1 * U * e + DD 1 2 4 * U * e - DD 1 3 3 * U * e * hf ∧
    dlow hf PJ 1 3 2 3 = DD 1 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 1 0 * U * e + D 1 5 * U * e - D 1 3 * U * e) * c.hh
  · fr_calc dlow using (2 * D 1 1 * U * e + DD 1 2 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v133 [c : Ctx U Ui e hf] :
    dlow hf PJ 1 3 3 0 = D 1 5 * U1 * e * hf + DD 1 0 5 * U * e * hf ∧
    dlow hf PJ 1 3 3 1 = DD 1 1 5 * U * e * hf - 2 * D 1 4 * U * e ∧
    dlow hf PJ 1 3 3 2 = 2 * D 1 2 * U * e + DD 1 2 5 * U * e * hf ∧
    dlow hf PJ 1 3 3 3 = DD 1 3 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 1 4 * U * e) * c.hh
  · fr_calc dlow using (2 * D 1 2 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v200 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 0 0 0 = 0 ∧
    dlow hf PJ 2 0 0 1 = 0 ∧
    dlow hf PJ 2 0 0 2 = 0 ∧
    dlow hf PJ 2 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v210 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 1 0 0 = 0 ∧
    dlow hf PJ 2 1 0 1 = D 2 0 * U1 * e * hf + DD 2 0 0 * U * e * hf ∧
    dlow hf PJ 2 1 0 2 = D 2 1 * U1 * e * hf + DD 2 0 1 * U * e * hf ∧
    dlow hf PJ 2 1 0 3 = D 2 2 * U1 * e * hf + DD 2 0 2 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v211 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 1 1 0 = D 2 0 * U1 * e * hf + DD 2 0 0 * U * e * hf ∧
    dlow hf PJ 2 1 1 1 = DD 2 1 0 * U * e * hf ∧
    dlow hf PJ 2 1 1 2 = DD 2 2 0 * U * e * hf - 2 * D 2 2 * U * e ∧
    dlow hf PJ 2 1 1 3 = 2 * D 2 1 * U * e + DD 2 3 0 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 2 2 * U * e) * c.hh
  · fr_calc dlow using (2 * D 2 1 * U * e) * c.hh

@[frame_ein]
theorem dlow_v212 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 1 2 0 = D 2 1 * U1 * e * hf + DD 2 0 1 * U * e * hf ∧
    dlow hf PJ 2 1 2 1 = DD 2 2 0 * U * e * hf ∧
    dlow hf PJ 2 1 2 2 = DD 2 2 1 * U * e - 2 * D 2 4 * U * e - DD 2 1 3 * U * e * hf ∧
    dlow hf PJ 2 1 2 3 = D 2 3 * U * e + DD 2 2 2 * U * e * hf + DD 2 3 1 * U * e * hf - D 2 0 * U * e - D 2 5 * U * e - DD 2 1 4 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 2 2 1 * U * e - 2 * D 2 4 * U * e) * c.hh
  · fr_calc dlow using (D 2 3 * U * e - D 2 0 * U * e - D 2 5 * U * e) * c.hh

@[frame_ein]
theorem dlow_v213 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 1 3 0 = D 2 2 * U1 * e * hf + DD 2 0 2 * U * e * hf ∧
    dlow hf PJ 2 1 3 1 = DD 2 3 0 * U * e * hf ∧
    dlow hf PJ 2 1 3 2 = D 2 0 * U * e + D 2 3 * U * e + DD 2 2 2 * U * e * hf + DD 2 3 1 * U * e * hf - D 2 5 * U * e - DD 2 1 4 * U * e * hf ∧
    dlow hf PJ 2 1 3 3 = 2 * D 2 4 * U * e + DD 2 3 2 * U * e - DD 2 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 2 0 * U * e + D 2 3 * U * e - D 2 5 * U * e) * c.hh
  · fr_calc dlow using (2 * D 2 4 * U * e + DD 2 3 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v220 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 2 0 0 = 0 ∧
    dlow hf PJ 2 2 0 1 = D 2 1 * U1 * e * hf + DD 2 0 1 * U * e * hf ∧
    dlow hf PJ 2 2 0 2 = D 2 3 * U1 * e * hf + DD 2 0 3 * U * e * hf ∧
    dlow hf PJ 2 2 0 3 = D 2 4 * U1 * e * hf + DD 2 0 4 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v221 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 2 1 0 = D 2 1 * U1 * e * hf + DD 2 0 1 * U * e * hf ∧
    dlow hf PJ 2 2 1 1 = 2 * D 2 2 * U * e + DD 2 1 1 * U * e - DD 2 2 0 * U * e * hf ∧
    dlow hf PJ 2 2 1 2 = DD 2 1 3 * U * e * hf ∧
    dlow hf PJ 2 2 1 3 = D 2 3 * U * e + D 2 5 * U * e + DD 2 1 4 * U * e * hf + DD 2 3 1 * U * e * hf - D 2 0 * U * e - DD 2 2 2 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (2 * D 2 2 * U * e + DD 2 1 1 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 2 3 * U * e + D 2 5 * U * e - D 2 0 * U * e) * c.hh

@[frame_ein]
theorem dlow_v222 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 2 2 0 = D 2 3 * U1 * e * hf + DD 2 0 3 * U * e * hf ∧
    dlow hf PJ 2 2 2 1 = 2 * D 2 4 * U * e + DD 2 1 3 * U * e * hf ∧
    dlow hf PJ 2 2 2 2 = DD 2 2 3 * U * e * hf ∧
    dlow hf PJ 2 2 2 3 = DD 2 3 3 * U * e * hf - 2 * D 2 1 * U * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (2 * D 2 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 2 1 * U * e) * c.hh

@[frame_ein]
theorem dlow_v223 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 2 3 0 = D 2 4 * U1 * e * hf + DD 2 0 4 * U * e * hf ∧
    dlow hf PJ 2 2 3 1 = D 2 5 * U * e + DD 2 1 4 * U * e * hf + DD 2 3 1 * U * e * hf - D 2 0 * U * e - D 2 3 * U * e - DD 2 2 2 * U * e * hf ∧
    dlow hf PJ 2 2 3 2 = DD 2 3 3 * U * e * hf ∧
    dlow hf PJ 2 2 3 3 = DD 2 3 4 * U * e - 2 * D 2 2 * U * e - DD 2 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 2 5 * U * e - D 2 0 * U * e - D 2 3 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 2 3 4 * U * e - 2 * D 2 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v230 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 3 0 0 = 0 ∧
    dlow hf PJ 2 3 0 1 = D 2 2 * U1 * e * hf + DD 2 0 2 * U * e * hf ∧
    dlow hf PJ 2 3 0 2 = D 2 4 * U1 * e * hf + DD 2 0 4 * U * e * hf ∧
    dlow hf PJ 2 3 0 3 = D 2 5 * U1 * e * hf + DD 2 0 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v231 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 3 1 0 = D 2 2 * U1 * e * hf + DD 2 0 2 * U * e * hf ∧
    dlow hf PJ 2 3 1 1 = DD 2 1 2 * U * e - 2 * D 2 1 * U * e - DD 2 3 0 * U * e * hf ∧
    dlow hf PJ 2 3 1 2 = D 2 0 * U * e + DD 2 1 4 * U * e * hf + DD 2 2 2 * U * e * hf - D 2 3 * U * e - D 2 5 * U * e - DD 2 3 1 * U * e * hf ∧
    dlow hf PJ 2 3 1 3 = DD 2 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 2 1 2 * U * e - 2 * D 2 1 * U * e) * c.hh
  · fr_calc dlow using (D 2 0 * U * e - D 2 3 * U * e - D 2 5 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v232 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 3 2 0 = D 2 4 * U1 * e * hf + DD 2 0 4 * U * e * hf ∧
    dlow hf PJ 2 3 2 1 = D 2 0 * U * e + D 2 5 * U * e + DD 2 1 4 * U * e * hf + DD 2 2 2 * U * e * hf - D 2 3 * U * e - DD 2 3 1 * U * e * hf ∧
    dlow hf PJ 2 3 2 2 = 2 * D 2 1 * U * e + DD 2 2 4 * U * e - DD 2 3 3 * U * e * hf ∧
    dlow hf PJ 2 3 2 3 = DD 2 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 2 0 * U * e + D 2 5 * U * e - D 2 3 * U * e) * c.hh
  · fr_calc dlow using (2 * D 2 1 * U * e + DD 2 2 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v233 [c : Ctx U Ui e hf] :
    dlow hf PJ 2 3 3 0 = D 2 5 * U1 * e * hf + DD 2 0 5 * U * e * hf ∧
    dlow hf PJ 2 3 3 1 = DD 2 1 5 * U * e * hf - 2 * D 2 4 * U * e ∧
    dlow hf PJ 2 3 3 2 = 2 * D 2 2 * U * e + DD 2 2 5 * U * e * hf ∧
    dlow hf PJ 2 3 3 3 = DD 2 3 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 2 4 * U * e) * c.hh
  · fr_calc dlow using (2 * D 2 2 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v300 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 0 0 0 = 0 ∧
    dlow hf PJ 3 0 0 1 = 0 ∧
    dlow hf PJ 3 0 0 2 = 0 ∧
    dlow hf PJ 3 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v310 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 1 0 0 = 0 ∧
    dlow hf PJ 3 1 0 1 = D 3 0 * U1 * e * hf + DD 3 0 0 * U * e * hf ∧
    dlow hf PJ 3 1 0 2 = D 3 1 * U1 * e * hf + DD 3 0 1 * U * e * hf ∧
    dlow hf PJ 3 1 0 3 = D 3 2 * U1 * e * hf + DD 3 0 2 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v311 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 1 1 0 = D 3 0 * U1 * e * hf + DD 3 0 0 * U * e * hf ∧
    dlow hf PJ 3 1 1 1 = DD 3 1 0 * U * e * hf ∧
    dlow hf PJ 3 1 1 2 = DD 3 2 0 * U * e * hf - 2 * D 3 2 * U * e ∧
    dlow hf PJ 3 1 1 3 = 2 * D 3 1 * U * e + DD 3 3 0 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 3 2 * U * e) * c.hh
  · fr_calc dlow using (2 * D 3 1 * U * e) * c.hh

@[frame_ein]
theorem dlow_v312 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 1 2 0 = D 3 1 * U1 * e * hf + DD 3 0 1 * U * e * hf ∧
    dlow hf PJ 3 1 2 1 = DD 3 2 0 * U * e * hf ∧
    dlow hf PJ 3 1 2 2 = DD 3 2 1 * U * e - 2 * D 3 4 * U * e - DD 3 1 3 * U * e * hf ∧
    dlow hf PJ 3 1 2 3 = D 3 3 * U * e + DD 3 2 2 * U * e * hf + DD 3 3 1 * U * e * hf - D 3 0 * U * e - D 3 5 * U * e - DD 3 1 4 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 3 2 1 * U * e - 2 * D 3 4 * U * e) * c.hh
  · fr_calc dlow using (D 3 3 * U * e - D 3 0 * U * e - D 3 5 * U * e) * c.hh

@[frame_ein]
theorem dlow_v313 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 1 3 0 = D 3 2 * U1 * e * hf + DD 3 0 2 * U * e * hf ∧
    dlow hf PJ 3 1 3 1 = DD 3 3 0 * U * e * hf ∧
    dlow hf PJ 3 1 3 2 = D 3 0 * U * e + D 3 3 * U * e + DD 3 2 2 * U * e * hf + DD 3 3 1 * U * e * hf - D 3 5 * U * e - DD 3 1 4 * U * e * hf ∧
    dlow hf PJ 3 1 3 3 = 2 * D 3 4 * U * e + DD 3 3 2 * U * e - DD 3 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 3 0 * U * e + D 3 3 * U * e - D 3 5 * U * e) * c.hh
  · fr_calc dlow using (2 * D 3 4 * U * e + DD 3 3 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v320 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 2 0 0 = 0 ∧
    dlow hf PJ 3 2 0 1 = D 3 1 * U1 * e * hf + DD 3 0 1 * U * e * hf ∧
    dlow hf PJ 3 2 0 2 = D 3 3 * U1 * e * hf + DD 3 0 3 * U * e * hf ∧
    dlow hf PJ 3 2 0 3 = D 3 4 * U1 * e * hf + DD 3 0 4 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v321 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 2 1 0 = D 3 1 * U1 * e * hf + DD 3 0 1 * U * e * hf ∧
    dlow hf PJ 3 2 1 1 = 2 * D 3 2 * U * e + DD 3 1 1 * U * e - DD 3 2 0 * U * e * hf ∧
    dlow hf PJ 3 2 1 2 = DD 3 1 3 * U * e * hf ∧
    dlow hf PJ 3 2 1 3 = D 3 3 * U * e + D 3 5 * U * e + DD 3 1 4 * U * e * hf + DD 3 3 1 * U * e * hf - D 3 0 * U * e - DD 3 2 2 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (2 * D 3 2 * U * e + DD 3 1 1 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 3 3 * U * e + D 3 5 * U * e - D 3 0 * U * e) * c.hh

@[frame_ein]
theorem dlow_v322 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 2 2 0 = D 3 3 * U1 * e * hf + DD 3 0 3 * U * e * hf ∧
    dlow hf PJ 3 2 2 1 = 2 * D 3 4 * U * e + DD 3 1 3 * U * e * hf ∧
    dlow hf PJ 3 2 2 2 = DD 3 2 3 * U * e * hf ∧
    dlow hf PJ 3 2 2 3 = DD 3 3 3 * U * e * hf - 2 * D 3 1 * U * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (2 * D 3 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 3 1 * U * e) * c.hh

@[frame_ein]
theorem dlow_v323 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 2 3 0 = D 3 4 * U1 * e * hf + DD 3 0 4 * U * e * hf ∧
    dlow hf PJ 3 2 3 1 = D 3 5 * U * e + DD 3 1 4 * U * e * hf + DD 3 3 1 * U * e * hf - D 3 0 * U * e - D 3 3 * U * e - DD 3 2 2 * U * e * hf ∧
    dlow hf PJ 3 2 3 2 = DD 3 3 3 * U * e * hf ∧
    dlow hf PJ 3 2 3 3 = DD 3 3 4 * U * e - 2 * D 3 2 * U * e - DD 3 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 3 5 * U * e - D 3 0 * U * e - D 3 3 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 3 3 4 * U * e - 2 * D 3 2 * U * e) * c.hh

@[frame_ein]
theorem dlow_v330 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 3 0 0 = 0 ∧
    dlow hf PJ 3 3 0 1 = D 3 2 * U1 * e * hf + DD 3 0 2 * U * e * hf ∧
    dlow hf PJ 3 3 0 2 = D 3 4 * U1 * e * hf + DD 3 0 4 * U * e * hf ∧
    dlow hf PJ 3 3 0 3 = D 3 5 * U1 * e * hf + DD 3 0 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v331 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 3 1 0 = D 3 2 * U1 * e * hf + DD 3 0 2 * U * e * hf ∧
    dlow hf PJ 3 3 1 1 = DD 3 1 2 * U * e - 2 * D 3 1 * U * e - DD 3 3 0 * U * e * hf ∧
    dlow hf PJ 3 3 1 2 = D 3 0 * U * e + DD 3 1 4 * U * e * hf + DD 3 2 2 * U * e * hf - D 3 3 * U * e - D 3 5 * U * e - DD 3 3 1 * U * e * hf ∧
    dlow hf PJ 3 3 1 3 = DD 3 1 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (DD 3 1 2 * U * e - 2 * D 3 1 * U * e) * c.hh
  · fr_calc dlow using (D 3 0 * U * e - D 3 3 * U * e - D 3 5 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v332 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 3 2 0 = D 3 4 * U1 * e * hf + DD 3 0 4 * U * e * hf ∧
    dlow hf PJ 3 3 2 1 = D 3 0 * U * e + D 3 5 * U * e + DD 3 1 4 * U * e * hf + DD 3 2 2 * U * e * hf - D 3 3 * U * e - DD 3 3 1 * U * e * hf ∧
    dlow hf PJ 3 3 2 2 = 2 * D 3 1 * U * e + DD 3 2 4 * U * e - DD 3 3 3 * U * e * hf ∧
    dlow hf PJ 3 3 2 3 = DD 3 2 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (D 3 0 * U * e + D 3 5 * U * e - D 3 3 * U * e) * c.hh
  · fr_calc dlow using (2 * D 3 1 * U * e + DD 3 2 4 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

@[frame_ein]
theorem dlow_v333 [c : Ctx U Ui e hf] :
    dlow hf PJ 3 3 3 0 = D 3 5 * U1 * e * hf + DD 3 0 5 * U * e * hf ∧
    dlow hf PJ 3 3 3 1 = DD 3 1 5 * U * e * hf - 2 * D 3 4 * U * e ∧
    dlow hf PJ 3 3 3 2 = 2 * D 3 2 * U * e + DD 3 2 5 * U * e * hf ∧
    dlow hf PJ 3 3 3 3 = DD 3 3 5 * U * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dlow using (0 : R) * c.hU
  · fr_calc dlow using (-2 * D 3 4 * U * e) * c.hh
  · fr_calc dlow using (2 * D 3 2 * U * e) * c.hh
  · fr_calc dlow using (0 : R) * c.hU

/-! 接続の係数の微分の値 -/

@[frame_ein]
theorem dup_v000 [c : Ctx U Ui e hf] :
    dup hf PJ 0 0 0 0 = U2 * Ui * hf - U1 * U1 * Ui * Ui * hf ∧
    dup hf PJ 0 0 0 1 = 0 ∧
    dup hf PJ 0 0 0 2 = 0 ∧
    dup hf PJ 0 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU

@[frame_ein]
theorem dup_v001 [c : Ctx U Ui e hf] :
    dup hf PJ 0 0 1 0 = 0 ∧
    dup hf PJ 0 0 1 1 = D 0 0 * U1 * Ui * e * hf + DD 0 0 0 * e * hf + P 0 * U2 * Ui * e * hf + U2 * Ui * hf - P 0 * U1 * U1 * Ui * Ui * e * hf - U1 * U1 * Ui * Ui * hf ∧
    dup hf PJ 0 0 1 2 = D 0 1 * U1 * Ui * e * hf + DD 0 0 1 * e * hf + P 1 * U2 * Ui * e * hf - P 1 * U1 * U1 * Ui * Ui * e * hf ∧
    dup hf PJ 0 0 1 3 = D 0 2 * U1 * Ui * e * hf + DD 0 0 2 * e * hf + P 2 * U2 * Ui * e * hf - P 2 * U1 * U1 * Ui * Ui * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (DD 0 0 0 * e * hf) * c.hU + (-D 0 0 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 0 1 * e * hf) * c.hU + (-D 0 1 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 0 2 * e * hf) * c.hU + (-D 0 2 * U1 * Ui * e) * c.hh

@[frame_ein]
theorem dup_v002 [c : Ctx U Ui e hf] :
    dup hf PJ 0 0 2 0 = 0 ∧
    dup hf PJ 0 0 2 1 = D 0 1 * U1 * Ui * e * hf + DD 0 0 1 * e * hf + P 1 * U2 * Ui * e * hf - P 1 * U1 * U1 * Ui * Ui * e * hf ∧
    dup hf PJ 0 0 2 2 = D 0 3 * U1 * Ui * e * hf + DD 0 0 3 * e * hf + P 3 * U2 * Ui * e * hf + U2 * Ui * hf - P 3 * U1 * U1 * Ui * Ui * e * hf - U1 * U1 * Ui * Ui * hf ∧
    dup hf PJ 0 0 2 3 = D 0 4 * U1 * Ui * e * hf + DD 0 0 4 * e * hf + P 4 * U2 * Ui * e * hf - P 4 * U1 * U1 * Ui * Ui * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (DD 0 0 1 * e * hf) * c.hU + (-D 0 1 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 0 3 * e * hf) * c.hU + (-D 0 3 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 0 4 * e * hf) * c.hU + (-D 0 4 * U1 * Ui * e) * c.hh

@[frame_ein]
theorem dup_v003 [c : Ctx U Ui e hf] :
    dup hf PJ 0 0 3 0 = 0 ∧
    dup hf PJ 0 0 3 1 = D 0 2 * U1 * Ui * e * hf + DD 0 0 2 * e * hf + P 2 * U2 * Ui * e * hf - P 2 * U1 * U1 * Ui * Ui * e * hf ∧
    dup hf PJ 0 0 3 2 = D 0 4 * U1 * Ui * e * hf + DD 0 0 4 * e * hf + P 4 * U2 * Ui * e * hf - P 4 * U1 * U1 * Ui * Ui * e * hf ∧
    dup hf PJ 0 0 3 3 = D 0 5 * U1 * Ui * e * hf + DD 0 0 5 * e * hf + P 5 * U2 * Ui * e * hf + U2 * Ui * hf - P 5 * U1 * U1 * Ui * Ui * e * hf - U1 * U1 * Ui * Ui * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (DD 0 0 2 * e * hf) * c.hU + (-D 0 2 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 0 4 * e * hf) * c.hU + (-D 0 4 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 0 5 * e * hf) * c.hU + (-D 0 5 * U1 * Ui * e) * c.hh

@[frame_ein]
theorem dup_v011 [c : Ctx U Ui e hf] :
    dup hf PJ 0 1 1 0 = DD 0 0 0 * e * hf + U2 * Ui * hf - U1 * U1 * Ui * Ui * hf ∧
    dup hf PJ 0 1 1 1 = DD 0 1 0 * e * hf ∧
    dup hf PJ 0 1 1 2 = DD 0 2 0 * e * hf - D 0 2 * e ∧
    dup hf PJ 0 1 1 3 = D 0 1 * e + DD 0 3 0 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 0 0 0 * e * hf - D 0 0 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 0 0 * P 0 * U * Ui * e * hf + D 0 0 * D 0 1 * P 1 * U * Ui * e * hf + D 0 0 * D 0 2 * P 2 * U * Ui * e * hf + D 0 0 * P 0 * P 0 * U1 * Ui * e * hf + D 0 0 * P 0 * U * U1 * Ui * Ui * hf + D 0 0 * P 1 * P 1 * U1 * Ui * e * hf + D 0 0 * P 2 * P 2 * U1 * Ui * e * hf + D 0 1 * D 0 1 * P 0 * U * Ui * e * hf + D 0 1 * D 0 3 * P 1 * U * Ui * e * hf + D 0 1 * D 0 4 * P 2 * U * Ui * e * hf + D 0 1 * P 0 * P 1 * U1 * Ui * e * hf + D 0 1 * P 1 * P 3 * U1 * Ui * e * hf + D 0 1 * P 1 * U * U1 * Ui * Ui * hf + D 0 1 * P 2 * P 4 * U1 * Ui * e * hf + D 0 2 * D 0 2 * P 0 * U * Ui * e * hf + D 0 2 * D 0 4 * P 1 * U * Ui * e * hf + D 0 2 * D 0 5 * P 2 * U * Ui * e * hf + D 0 2 * P 0 * P 2 * U1 * Ui * e * hf + D 0 2 * P 1 * P 4 * U1 * Ui * e * hf + D 0 2 * P 2 * P 5 * U1 * Ui * e * hf + D 0 2 * P 2 * U * U1 * Ui * Ui * hf + P 0 * P 0 * U1 * U1 * Ui * Ui * hf + P 1 * P 1 * U1 * U1 * Ui * Ui * hf + P 2 * P 2 * U1 * U1 * Ui * Ui * hf - D 0 0 * D 0 0 * U * Ui * hf - D 0 0 * P 0 * U1 * Ui - D 0 1 * D 0 1 * U * Ui * hf - D 0 1 * P 1 * U1 * Ui - D 0 2 * D 0 2 * U * Ui * hf - D 0 2 * P 2 * U1 * Ui - DD 0 0 0 * P 0 * U * Ui * hf - DD 0 0 1 * P 1 * U * Ui * hf - DD 0 0 2 * P 2 * U * Ui * hf - P 0 * P 0 * U2 * Ui * hf - P 1 * P 1 * U2 * Ui * hf - P 2 * P 2 * U2 * Ui * hf) * c.he + (-D 0 0 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 1 0 * e * hf) * c.hU + (2 * D 0 1 * P 0 * P 2 * U * Ui * e + 2 * D 0 3 * P 1 * P 2 * U * Ui * e + 2 * D 0 4 * P 2 * P 2 * U * Ui * e + 2 * P 1 * P 2 * P 3 * U1 * Ui * e + 2 * P 2 * P 2 * P 4 * U1 * Ui * e + D 0 0 * D 1 0 * P 0 * U * Ui * e * hf + D 0 1 * D 1 0 * P 1 * U * Ui * e * hf + D 0 1 * D 1 1 * P 0 * U * Ui * e + D 0 1 * D 2 0 * U * Ui * hf + D 0 2 * D 1 0 * P 2 * U * Ui * e * hf + D 0 2 * D 1 2 * P 0 * U * Ui * e + D 0 2 * D 3 0 * U * Ui * hf + D 0 3 * D 1 1 * P 1 * U * Ui * e + D 0 4 * D 1 1 * P 2 * U * Ui * e + D 0 4 * D 1 2 * P 1 * U * Ui * e + D 0 5 * D 1 2 * P 2 * U * Ui * e + D 1 0 * P 0 * P 0 * U1 * Ui * e * hf + D 1 0 * P 1 * P 1 * U1 * Ui * e * hf + D 1 0 * P 2 * P 2 * U1 * Ui * e * hf + D 1 1 * P 0 * P 1 * U1 * Ui * e + D 1 1 * P 1 * P 3 * U1 * Ui * e + D 1 1 * P 2 * P 4 * U1 * Ui * e + D 1 2 * P 0 * P 2 * U1 * Ui * e + D 1 2 * P 1 * P 4 * U1 * Ui * e + D 1 2 * P 2 * P 5 * U1 * Ui * e + D 2 0 * P 1 * U1 * Ui * hf + D 3 0 * P 2 * U1 * Ui * hf + DD 0 2 0 * P 1 * U * Ui * hf + DD 0 3 0 * P 2 * U * Ui * hf - 2 * D 0 2 * P 0 * P 1 * U * Ui * e - 2 * D 0 4 * P 1 * P 1 * U * Ui * e - 2 * D 0 5 * P 1 * P 2 * U * Ui * e - 2 * P 1 * P 1 * P 4 * U1 * Ui * e - 2 * P 1 * P 2 * P 5 * U1 * Ui * e - D 0 0 * D 1 0 * U * Ui * hf - D 0 1 * D 1 1 * U * Ui - D 0 1 * D 2 0 * P 0 * U * Ui * e * hf - D 0 2 * D 1 2 * U * Ui - D 0 2 * D 3 0 * P 0 * U * Ui * e * hf - D 0 3 * D 2 0 * P 1 * U * Ui * e * hf - D 0 4 * D 2 0 * P 2 * U * Ui * e * hf - D 0 4 * D 3 0 * P 1 * U * Ui * e * hf - D 0 5 * D 3 0 * P 2 * U * Ui * e * hf - D 1 0 * P 0 * U1 * Ui * hf - D 1 1 * P 1 * U1 * Ui - D 1 2 * P 2 * U1 * Ui - D 2 0 * P 0 * P 1 * U1 * Ui * e * hf - D 2 0 * P 1 * P 3 * U1 * Ui * e * hf - D 2 0 * P 2 * P 4 * U1 * Ui * e * hf - D 3 0 * P 0 * P 2 * U1 * Ui * e * hf - D 3 0 * P 1 * P 4 * U1 * Ui * e * hf - D 3 0 * P 2 * P 5 * U1 * Ui * e * hf - DD 0 1 0 * P 0 * U * Ui * hf - DD 0 1 1 * P 1 * U * Ui - DD 0 1 2 * P 2 * U * Ui) * c.he
  · fr_calc dup using (DD 0 2 0 * e * hf - D 0 2 * e) * c.hU + (2 * P 0 * P 1 * P 4 * U1 * Ui * e + D 0 0 * D 2 0 * P 0 * U * Ui * e * hf + D 0 1 * D 1 3 * P 0 * U * Ui * e * hf + D 0 1 * D 2 0 * P 1 * U * Ui * e * hf + D 0 1 * P 0 * P 4 * U * Ui * e + D 0 2 * D 1 4 * P 0 * U * Ui * e * hf + D 0 2 * D 2 0 * P 2 * U * Ui * e * hf + D 0 2 * D 2 2 * P 0 * U * Ui * e * hf + D 0 2 * D 3 1 * U * Ui * hf + D 0 2 * P 0 * P 0 * U * Ui * e + D 0 2 * P 3 * U * Ui + D 0 3 * D 1 3 * P 1 * U * Ui * e * hf + D 0 3 * P 1 * P 4 * U * Ui * e + D 0 3 * P 2 * U * Ui + D 0 4 * D 1 3 * P 2 * U * Ui * e * hf + D 0 4 * D 1 4 * P 1 * U * Ui * e * hf + D 0 4 * D 2 2 * P 1 * U * Ui * e * hf + D 0 4 * P 0 * P 1 * U * Ui * e + D 0 4 * P 2 * P 4 * U * Ui * e + D 0 5 * D 1 4 * P 2 * U * Ui * e * hf + D 0 5 * D 2 2 * P 2 * U * Ui * e * hf + D 0 5 * P 0 * P 2 * U * Ui * e + D 1 3 * P 0 * P 1 * U1 * Ui * e * hf + D 1 3 * P 1 * P 3 * U1 * Ui * e * hf + D 1 3 * P 2 * P 4 * U1 * Ui * e * hf + D 1 4 * P 0 * P 2 * U1 * Ui * e * hf + D 1 4 * P 1 * P 4 * U1 * Ui * e * hf + D 1 4 * P 2 * P 5 * U1 * Ui * e * hf + D 2 0 * P 0 * P 0 * U1 * Ui * e * hf + D 2 0 * P 1 * P 1 * U1 * Ui * e * hf + D 2 0 * P 2 * P 2 * U1 * Ui * e * hf + D 2 2 * P 0 * P 2 * U1 * Ui * e * hf + D 2 2 * P 1 * P 4 * U1 * Ui * e * hf + D 2 2 * P 2 * P 5 * U1 * Ui * e * hf + D 3 1 * P 2 * U1 * Ui * hf + DD 0 3 1 * P 2 * U * Ui * hf + P 0 * P 2 * P 5 * U1 * Ui * e + P 2 * P 3 * U1 * Ui + P 2 * P 4 * P 4 * U1 * Ui * e - D 0 0 * D 2 0 * U * Ui * hf - D 0 0 * P 0 * P 2 * U * Ui * e - D 0 1 * D 1 3 * U * Ui * hf - D 0 1 * P 1 * P 2 * U * Ui * e - D 0 1 * P 4 * U * Ui - D 0 2 * D 1 4 * U * Ui * hf - D 0 2 * D 2 2 * U * Ui * hf - D 0 2 * D 3 1 * P 0 * U * Ui * e * hf - D 0 2 * P 0 * P 3 * U * Ui * e - D 0 2 * P 2 * P 2 * U * Ui * e - D 0 4 * D 3 1 * P 1 * U * Ui * e * hf - D 0 4 * P 1 * P 3 * U * Ui * e - D 0 4 * P 1 * U * Ui - D 0 5 * D 3 1 * P 2 * U * Ui * e * hf - D 0 5 * P 2 * P 3 * U * Ui * e - D 1 3 * P 1 * U1 * Ui * hf - D 1 4 * P 2 * U1 * Ui * hf - D 2 0 * P 0 * U1 * Ui * hf - D 2 2 * P 2 * U1 * Ui * hf - D 3 1 * P 0 * P 2 * U1 * Ui * e * hf - D 3 1 * P 1 * P 4 * U1 * Ui * e * hf - D 3 1 * P 2 * P 5 * U1 * Ui * e * hf - DD 0 1 3 * P 1 * U * Ui * hf - DD 0 1 4 * P 2 * U * Ui * hf - DD 0 2 0 * P 0 * U * Ui * hf - DD 0 2 2 * P 2 * U * Ui * hf - P 0 * P 2 * P 3 * U1 * Ui * e - P 1 * P 1 * P 2 * U1 * Ui * e - P 1 * P 4 * U1 * Ui - P 2 * P 2 * P 2 * U1 * Ui * e - P 2 * P 3 * P 5 * U1 * Ui * e) * c.he
  · fr_calc dup using (D 0 1 * e + DD 0 3 0 * e * hf) * c.hU + (D 0 0 * D 3 0 * P 0 * U * Ui * e * hf + D 0 0 * P 0 * P 1 * U * Ui * e + D 0 1 * D 1 4 * P 0 * U * Ui * e * hf + D 0 1 * D 2 2 * U * Ui * hf + D 0 1 * D 3 0 * P 1 * U * Ui * e * hf + D 0 1 * D 3 1 * P 0 * U * Ui * e * hf + D 0 1 * P 0 * P 5 * U * Ui * e + D 0 1 * P 1 * P 1 * U * Ui * e + D 0 2 * D 1 5 * P 0 * U * Ui * e * hf + D 0 2 * D 3 0 * P 2 * U * Ui * e * hf + D 0 2 * P 1 * P 2 * U * Ui * e + D 0 2 * P 4 * U * Ui + D 0 3 * D 1 4 * P 1 * U * Ui * e * hf + D 0 3 * D 3 1 * P 1 * U * Ui * e * hf + D 0 3 * P 1 * P 5 * U * Ui * e + D 0 4 * D 1 4 * P 2 * U * Ui * e * hf + D 0 4 * D 1 5 * P 1 * U * Ui * e * hf + D 0 4 * D 3 1 * P 2 * U * Ui * e * hf + D 0 4 * P 2 * P 5 * U * Ui * e + D 0 4 * P 2 * U * Ui + D 0 5 * D 1 5 * P 2 * U * Ui * e * hf + D 1 4 * P 0 * P 1 * U1 * Ui * e * hf + D 1 4 * P 1 * P 3 * U1 * Ui * e * hf + D 1 4 * P 2 * P 4 * U1 * Ui * e * hf + D 1 5 * P 0 * P 2 * U1 * Ui * e * hf + D 1 5 * P 1 * P 4 * U1 * Ui * e * hf + D 1 5 * P 2 * P 5 * U1 * Ui * e * hf + D 2 2 * P 1 * U1 * Ui * hf + D 3 0 * P 0 * P 0 * U1 * Ui * e * hf + D 3 0 * P 1 * P 1 * U1 * Ui * e * hf + D 3 0 * P 2 * P 2 * U1 * Ui * e * hf + D 3 1 * P 0 * P 1 * U1 * Ui * e * hf + D 3 1 * P 1 * P 3 * U1 * Ui * e * hf + D 3 1 * P 2 * P 4 * U1 * Ui * e * hf + DD 0 2 2 * P 1 * U * Ui * hf + P 0 * P 1 * P 5 * U1 * Ui * e + P 1 * P 1 * P 1 * U1 * Ui * e + P 1 * P 2 * P 2 * U1 * Ui * e + P 1 * P 3 * P 5 * U1 * Ui * e + P 2 * P 4 * U1 * Ui - 2 * P 0 * P 2 * P 4 * U1 * Ui * e - D 0 0 * D 3 0 * U * Ui * hf - D 0 1 * D 1 4 * U * Ui * hf - D 0 1 * D 2 2 * P 0 * U * Ui * e * hf - D 0 1 * D 3 1 * U * Ui * hf - D 0 1 * P 0 * P 0 * U * Ui * e - D 0 1 * P 5 * U * Ui - D 0 2 * D 1 5 * U * Ui * hf - D 0 2 * P 0 * P 4 * U * Ui * e - D 0 3 * D 2 2 * P 1 * U * Ui * e * hf - D 0 3 * P 0 * P 1 * U * Ui * e - D 0 4 * D 2 2 * P 2 * U * Ui * e * hf - D 0 4 * P 0 * P 2 * U * Ui * e - D 0 4 * P 1 * P 4 * U * Ui * e - D 0 5 * P 1 * U * Ui - D 0 5 * P 2 * P 4 * U * Ui * e - D 1 4 * P 1 * U1 * Ui * hf - D 1 5 * P 2 * U1 * Ui * hf - D 2 2 * P 0 * P 1 * U1 * Ui * e * hf - D 2 2 * P 1 * P 3 * U1 * Ui * e * hf - D 2 2 * P 2 * P 4 * U1 * Ui * e * hf - D 3 0 * P 0 * U1 * Ui * hf - D 3 1 * P 1 * U1 * Ui * hf - DD 0 1 4 * P 1 * U * Ui * hf - DD 0 1 5 * P 2 * U * Ui * hf - DD 0 3 0 * P 0 * U * Ui * hf - DD 0 3 1 * P 1 * U * Ui * hf - P 0 * P 1 * P 3 * U1 * Ui * e - P 1 * P 4 * P 4 * U1 * Ui * e - P 1 * P 5 * U1 * Ui) * c.he

@[frame_ein]
theorem dup_v022 [c : Ctx U Ui e hf] :
    dup hf PJ 0 2 2 0 = DD 0 0 3 * e * hf + U2 * Ui * hf - U1 * U1 * Ui * Ui * hf ∧
    dup hf PJ 0 2 2 1 = D 0 4 * e + DD 0 1 3 * e * hf ∧
    dup hf PJ 0 2 2 2 = DD 0 2 3 * e * hf ∧
    dup hf PJ 0 2 2 3 = DD 0 3 3 * e * hf - D 0 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 0 0 3 * e * hf - D 0 3 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 0 1 * P 1 * U * Ui * e * hf + D 0 1 * D 0 1 * P 3 * U * Ui * e * hf + D 0 1 * D 0 2 * P 4 * U * Ui * e * hf + D 0 1 * D 0 3 * P 1 * U * Ui * e * hf + D 0 1 * P 0 * P 1 * U1 * Ui * e * hf + D 0 1 * P 1 * P 3 * U1 * Ui * e * hf + D 0 1 * P 1 * U * U1 * Ui * Ui * hf + D 0 1 * P 2 * P 4 * U1 * Ui * e * hf + D 0 2 * D 0 4 * P 1 * U * Ui * e * hf + D 0 3 * D 0 3 * P 3 * U * Ui * e * hf + D 0 3 * D 0 4 * P 4 * U * Ui * e * hf + D 0 3 * P 1 * P 1 * U1 * Ui * e * hf + D 0 3 * P 3 * P 3 * U1 * Ui * e * hf + D 0 3 * P 3 * U * U1 * Ui * Ui * hf + D 0 3 * P 4 * P 4 * U1 * Ui * e * hf + D 0 4 * D 0 4 * P 3 * U * Ui * e * hf + D 0 4 * D 0 5 * P 4 * U * Ui * e * hf + D 0 4 * P 1 * P 2 * U1 * Ui * e * hf + D 0 4 * P 3 * P 4 * U1 * Ui * e * hf + D 0 4 * P 4 * P 5 * U1 * Ui * e * hf + D 0 4 * P 4 * U * U1 * Ui * Ui * hf + P 1 * P 1 * U1 * U1 * Ui * Ui * hf + P 3 * P 3 * U1 * U1 * Ui * Ui * hf + P 4 * P 4 * U1 * U1 * Ui * Ui * hf - D 0 1 * D 0 1 * U * Ui * hf - D 0 1 * P 1 * U1 * Ui - D 0 3 * D 0 3 * U * Ui * hf - D 0 3 * P 3 * U1 * Ui - D 0 4 * D 0 4 * U * Ui * hf - D 0 4 * P 4 * U1 * Ui - DD 0 0 1 * P 1 * U * Ui * hf - DD 0 0 3 * P 3 * U * Ui * hf - DD 0 0 4 * P 4 * U * Ui * hf - P 1 * P 1 * U2 * Ui * hf - P 3 * P 3 * U2 * Ui * hf - P 4 * P 4 * U2 * Ui * hf) * c.he + (-D 0 3 * U1 * Ui * e) * c.hh
  · fr_calc dup using (D 0 4 * e + DD 0 1 3 * e * hf) * c.hU + (D 0 0 * D 2 0 * P 1 * U * Ui * e * hf + D 0 1 * D 1 3 * P 1 * U * Ui * e * hf + D 0 1 * D 2 0 * P 3 * U * Ui * e * hf + D 0 1 * P 1 * P 4 * U * Ui * e + D 0 1 * P 2 * U * Ui + D 0 2 * D 1 4 * P 1 * U * Ui * e * hf + D 0 2 * D 2 0 * P 4 * U * Ui * e * hf + D 0 2 * D 2 2 * P 1 * U * Ui * e * hf + D 0 2 * P 0 * P 1 * U * Ui * e + D 0 2 * P 1 * U * Ui + D 0 3 * D 1 3 * P 3 * U * Ui * e * hf + D 0 3 * P 3 * P 4 * U * Ui * e + D 0 4 * D 1 3 * P 4 * U * Ui * e * hf + D 0 4 * D 1 4 * P 3 * U * Ui * e * hf + D 0 4 * D 2 2 * P 3 * U * Ui * e * hf + D 0 4 * D 3 1 * U * Ui * hf + D 0 4 * P 0 * P 3 * U * Ui * e + D 0 4 * P 4 * P 4 * U * Ui * e + D 0 5 * D 1 4 * P 4 * U * Ui * e * hf + D 0 5 * D 2 2 * P 4 * U * Ui * e * hf + D 0 5 * P 0 * P 4 * U * Ui * e + D 1 3 * P 1 * P 1 * U1 * Ui * e * hf + D 1 3 * P 3 * P 3 * U1 * Ui * e * hf + D 1 3 * P 4 * P 4 * U1 * Ui * e * hf + D 1 4 * P 1 * P 2 * U1 * Ui * e * hf + D 1 4 * P 3 * P 4 * U1 * Ui * e * hf + D 1 4 * P 4 * P 5 * U1 * Ui * e * hf + D 2 0 * P 0 * P 1 * U1 * Ui * e * hf + D 2 0 * P 1 * P 3 * U1 * Ui * e * hf + D 2 0 * P 2 * P 4 * U1 * Ui * e * hf + D 2 2 * P 1 * P 2 * U1 * Ui * e * hf + D 2 2 * P 3 * P 4 * U1 * Ui * e * hf + D 2 2 * P 4 * P 5 * U1 * Ui * e * hf + D 3 1 * P 4 * U1 * Ui * hf + DD 0 3 1 * P 4 * U * Ui * hf + P 0 * P 3 * P 4 * U1 * Ui * e + P 0 * P 4 * P 5 * U1 * Ui * e + P 1 * P 1 * P 4 * U1 * Ui * e + P 1 * P 2 * U1 * Ui + P 4 * P 4 * P 4 * U1 * Ui * e - 2 * P 1 * P 2 * P 3 * U1 * Ui * e - D 0 0 * P 1 * P 2 * U * Ui * e - D 0 0 * P 4 * U * Ui - D 0 1 * D 2 0 * U * Ui * hf - D 0 1 * P 2 * P 3 * U * Ui * e - D 0 2 * D 3 1 * P 1 * U * Ui * e * hf - D 0 2 * P 1 * P 3 * U * Ui * e - D 0 2 * P 2 * P 4 * U * Ui * e - D 0 3 * D 1 3 * U * Ui * hf - D 0 4 * D 1 4 * U * Ui * hf - D 0 4 * D 2 2 * U * Ui * hf - D 0 4 * D 3 1 * P 3 * U * Ui * e * hf - D 0 4 * P 0 * U * Ui - D 0 4 * P 3 * P 3 * U * Ui * e - D 0 5 * D 3 1 * P 4 * U * Ui * e * hf - D 0 5 * P 3 * P 4 * U * Ui * e - D 1 3 * P 3 * U1 * Ui * hf - D 1 4 * P 4 * U1 * Ui * hf - D 2 0 * P 1 * U1 * Ui * hf - D 2 2 * P 4 * U1 * Ui * hf - D 3 1 * P 1 * P 2 * U1 * Ui * e * hf - D 3 1 * P 3 * P 4 * U1 * Ui * e * hf - D 3 1 * P 4 * P 5 * U1 * Ui * e * hf - DD 0 1 3 * P 3 * U * Ui * hf - DD 0 1 4 * P 4 * U * Ui * hf - DD 0 2 0 * P 1 * U * Ui * hf - DD 0 2 2 * P 4 * U * Ui * hf - P 0 * P 4 * U1 * Ui - P 2 * P 2 * P 4 * U1 * Ui * e - P 3 * P 4 * P 5 * U1 * Ui * e) * c.he
  · fr_calc dup using (DD 0 2 3 * e * hf) * c.hU + (2 * D 0 2 * P 1 * P 1 * U * Ui * e + 2 * D 0 4 * P 1 * P 3 * U * Ui * e + 2 * D 0 5 * P 1 * P 4 * U * Ui * e + 2 * P 1 * P 1 * P 2 * U1 * Ui * e + 2 * P 1 * P 4 * P 5 * U1 * Ui * e + D 0 0 * D 2 1 * P 1 * U * Ui * e + D 0 1 * D 1 3 * U * Ui * hf + D 0 1 * D 2 1 * P 3 * U * Ui * e + D 0 1 * D 2 3 * P 1 * U * Ui * e * hf + D 0 2 * D 2 1 * P 4 * U * Ui * e + D 0 2 * D 2 4 * P 1 * U * Ui * e + D 0 3 * D 2 3 * P 3 * U * Ui * e * hf + D 0 4 * D 2 3 * P 4 * U * Ui * e * hf + D 0 4 * D 2 4 * P 3 * U * Ui * e + D 0 4 * D 3 3 * U * Ui * hf + D 0 5 * D 2 4 * P 4 * U * Ui * e + D 1 3 * P 1 * U1 * Ui * hf + D 2 1 * P 0 * P 1 * U1 * Ui * e + D 2 1 * P 1 * P 3 * U1 * Ui * e + D 2 1 * P 2 * P 4 * U1 * Ui * e + D 2 3 * P 1 * P 1 * U1 * Ui * e * hf + D 2 3 * P 3 * P 3 * U1 * Ui * e * hf + D 2 3 * P 4 * P 4 * U1 * Ui * e * hf + D 2 4 * P 1 * P 2 * U1 * Ui * e + D 2 4 * P 3 * P 4 * U1 * Ui * e + D 2 4 * P 4 * P 5 * U1 * Ui * e + D 3 3 * P 4 * U1 * Ui * hf + DD 0 1 3 * P 1 * U * Ui * hf + DD 0 3 3 * P 4 * U * Ui * hf - 2 * D 0 0 * P 1 * P 4 * U * Ui * e - 2 * D 0 1 * P 3 * P 4 * U * Ui * e - 2 * D 0 2 * P 4 * P 4 * U * Ui * e - 2 * P 0 * P 1 * P 4 * U1 * Ui * e - 2 * P 2 * P 4 * P 4 * U1 * Ui * e - D 0 0 * D 1 3 * P 1 * U * Ui * e * hf - D 0 1 * D 1 3 * P 3 * U * Ui * e * hf - D 0 1 * D 2 1 * U * Ui - D 0 2 * D 1 3 * P 4 * U * Ui * e * hf - D 0 2 * D 3 3 * P 1 * U * Ui * e * hf - D 0 3 * D 2 3 * U * Ui * hf - D 0 4 * D 2 4 * U * Ui - D 0 4 * D 3 3 * P 3 * U * Ui * e * hf - D 0 5 * D 3 3 * P 4 * U * Ui * e * hf - D 1 3 * P 0 * P 1 * U1 * Ui * e * hf - D 1 3 * P 1 * P 3 * U1 * Ui * e * hf - D 1 3 * P 2 * P 4 * U1 * Ui * e * hf - D 2 1 * P 1 * U1 * Ui - D 2 3 * P 3 * U1 * Ui * hf - D 2 4 * P 4 * U1 * Ui - D 3 3 * P 1 * P 2 * U1 * Ui * e * hf - D 3 3 * P 3 * P 4 * U1 * Ui * e * hf - D 3 3 * P 4 * P 5 * U1 * Ui * e * hf - DD 0 2 1 * P 1 * U * Ui - DD 0 2 3 * P 3 * U * Ui * hf - DD 0 2 4 * P 4 * U * Ui) * c.he
  · fr_calc dup using (DD 0 3 3 * e * hf - D 0 1 * e) * c.hU + (2 * P 2 * P 3 * P 4 * U1 * Ui * e + D 0 0 * D 2 2 * P 1 * U * Ui * e * hf + D 0 0 * D 3 1 * P 1 * U * Ui * e * hf + D 0 0 * P 1 * P 3 * U * Ui * e + D 0 1 * D 1 4 * U * Ui * hf + D 0 1 * D 2 2 * P 3 * U * Ui * e * hf + D 0 1 * D 3 1 * P 3 * U * Ui * e * hf + D 0 1 * D 3 3 * P 1 * U * Ui * e * hf + D 0 1 * P 3 * P 3 * U * Ui * e + D 0 1 * P 5 * U * Ui + D 0 2 * D 2 2 * P 4 * U * Ui * e * hf + D 0 2 * D 2 5 * P 1 * U * Ui * e * hf + D 0 2 * D 3 1 * P 4 * U * Ui * e * hf + D 0 2 * P 1 * P 2 * U * Ui * e + D 0 2 * P 3 * P 4 * U * Ui * e + D 0 3 * D 3 3 * P 3 * U * Ui * e * hf + D 0 4 * D 2 5 * P 3 * U * Ui * e * hf + D 0 4 * D 3 3 * P 4 * U * Ui * e * hf + D 0 4 * P 2 * P 3 * U * Ui * e + D 0 5 * D 2 5 * P 4 * U * Ui * e * hf + D 0 5 * P 1 * U * Ui + D 0 5 * P 2 * P 4 * U * Ui * e + D 1 4 * P 1 * U1 * Ui * hf + D 2 2 * P 0 * P 1 * U1 * Ui * e * hf + D 2 2 * P 1 * P 3 * U1 * Ui * e * hf + D 2 2 * P 2 * P 4 * U1 * Ui * e * hf + D 2 5 * P 1 * P 2 * U1 * Ui * e * hf + D 2 5 * P 3 * P 4 * U1 * Ui * e * hf + D 2 5 * P 4 * P 5 * U1 * Ui * e * hf + D 3 1 * P 0 * P 1 * U1 * Ui * e * hf + D 3 1 * P 1 * P 3 * U1 * Ui * e * hf + D 3 1 * P 2 * P 4 * U1 * Ui * e * hf + D 3 3 * P 1 * P 1 * U1 * Ui * e * hf + D 3 3 * P 3 * P 3 * U1 * Ui * e * hf + D 3 3 * P 4 * P 4 * U1 * Ui * e * hf + DD 0 1 4 * P 1 * U * Ui * hf + P 0 * P 1 * P 3 * U1 * Ui * e + P 1 * P 2 * P 2 * U1 * Ui * e + P 1 * P 5 * U1 * Ui - D 0 0 * D 1 4 * P 1 * U * Ui * e * hf - D 0 0 * P 1 * P 5 * U * Ui * e - D 0 1 * D 1 4 * P 3 * U * Ui * e * hf - D 0 1 * D 2 2 * U * Ui * hf - D 0 1 * D 3 1 * U * Ui * hf - D 0 1 * P 1 * P 1 * U * Ui * e - D 0 1 * P 3 * P 5 * U * Ui * e - D 0 2 * D 1 4 * P 4 * U * Ui * e * hf - D 0 2 * P 4 * P 5 * U * Ui * e - D 0 2 * P 4 * U * Ui - D 0 3 * D 3 3 * U * Ui * hf - D 0 3 * P 1 * P 3 * U * Ui * e - D 0 4 * D 2 5 * U * Ui * hf - D 0 4 * P 1 * P 4 * U * Ui * e - D 0 4 * P 2 * U * Ui - D 1 4 * P 0 * P 1 * U1 * Ui * e * hf - D 1 4 * P 1 * P 3 * U1 * Ui * e * hf - D 1 4 * P 2 * P 4 * U1 * Ui * e * hf - D 2 2 * P 1 * U1 * Ui * hf - D 2 5 * P 4 * U1 * Ui * hf - D 3 1 * P 1 * U1 * Ui * hf - D 3 3 * P 3 * U1 * Ui * hf - DD 0 2 2 * P 1 * U * Ui * hf - DD 0 2 5 * P 4 * U * Ui * hf - DD 0 3 1 * P 1 * U * Ui * hf - DD 0 3 3 * P 3 * U * Ui * hf - P 0 * P 1 * P 5 * U1 * Ui * e - P 1 * P 1 * P 1 * U1 * Ui * e - P 1 * P 3 * P 5 * U1 * Ui * e - P 1 * P 4 * P 4 * U1 * Ui * e - P 2 * P 4 * U1 * Ui) * c.he

@[frame_ein]
theorem dup_v033 [c : Ctx U Ui e hf] :
    dup hf PJ 0 3 3 0 = DD 0 0 5 * e * hf + U2 * Ui * hf - U1 * U1 * Ui * Ui * hf ∧
    dup hf PJ 0 3 3 1 = DD 0 1 5 * e * hf - D 0 4 * e ∧
    dup hf PJ 0 3 3 2 = D 0 2 * e + DD 0 2 5 * e * hf ∧
    dup hf PJ 0 3 3 3 = DD 0 3 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 0 0 5 * e * hf - D 0 5 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 0 2 * P 2 * U * Ui * e * hf + D 0 1 * D 0 2 * P 4 * U * Ui * e * hf + D 0 1 * D 0 4 * P 2 * U * Ui * e * hf + D 0 2 * D 0 2 * P 5 * U * Ui * e * hf + D 0 2 * D 0 5 * P 2 * U * Ui * e * hf + D 0 2 * P 0 * P 2 * U1 * Ui * e * hf + D 0 2 * P 1 * P 4 * U1 * Ui * e * hf + D 0 2 * P 2 * P 5 * U1 * Ui * e * hf + D 0 2 * P 2 * U * U1 * Ui * Ui * hf + D 0 3 * D 0 4 * P 4 * U * Ui * e * hf + D 0 4 * D 0 4 * P 5 * U * Ui * e * hf + D 0 4 * D 0 5 * P 4 * U * Ui * e * hf + D 0 4 * P 1 * P 2 * U1 * Ui * e * hf + D 0 4 * P 3 * P 4 * U1 * Ui * e * hf + D 0 4 * P 4 * P 5 * U1 * Ui * e * hf + D 0 4 * P 4 * U * U1 * Ui * Ui * hf + D 0 5 * D 0 5 * P 5 * U * Ui * e * hf + D 0 5 * P 2 * P 2 * U1 * Ui * e * hf + D 0 5 * P 4 * P 4 * U1 * Ui * e * hf + D 0 5 * P 5 * P 5 * U1 * Ui * e * hf + D 0 5 * P 5 * U * U1 * Ui * Ui * hf + P 2 * P 2 * U1 * U1 * Ui * Ui * hf + P 4 * P 4 * U1 * U1 * Ui * Ui * hf + P 5 * P 5 * U1 * U1 * Ui * Ui * hf - D 0 2 * D 0 2 * U * Ui * hf - D 0 2 * P 2 * U1 * Ui - D 0 4 * D 0 4 * U * Ui * hf - D 0 4 * P 4 * U1 * Ui - D 0 5 * D 0 5 * U * Ui * hf - D 0 5 * P 5 * U1 * Ui - DD 0 0 2 * P 2 * U * Ui * hf - DD 0 0 4 * P 4 * U * Ui * hf - DD 0 0 5 * P 5 * U * Ui * hf - P 2 * P 2 * U2 * Ui * hf - P 4 * P 4 * U2 * Ui * hf - P 5 * P 5 * U2 * Ui * hf) * c.he + (-D 0 5 * U1 * Ui * e) * c.hh
  · fr_calc dup using (DD 0 1 5 * e * hf - D 0 4 * e) * c.hU + (2 * P 1 * P 2 * P 5 * U1 * Ui * e + D 0 0 * D 3 0 * P 2 * U * Ui * e * hf + D 0 0 * P 1 * P 2 * U * Ui * e + D 0 0 * P 4 * U * Ui + D 0 1 * D 1 4 * P 2 * U * Ui * e * hf + D 0 1 * D 3 0 * P 4 * U * Ui * e * hf + D 0 1 * D 3 1 * P 2 * U * Ui * e * hf + D 0 1 * P 1 * P 4 * U * Ui * e + D 0 1 * P 2 * P 5 * U * Ui * e + D 0 2 * D 1 5 * P 2 * U * Ui * e * hf + D 0 2 * D 3 0 * P 5 * U * Ui * e * hf + D 0 2 * P 1 * P 5 * U * Ui * e + D 0 3 * D 1 4 * P 4 * U * Ui * e * hf + D 0 3 * D 3 1 * P 4 * U * Ui * e * hf + D 0 3 * P 4 * P 5 * U * Ui * e + D 0 4 * D 1 4 * P 5 * U * Ui * e * hf + D 0 4 * D 1 5 * P 4 * U * Ui * e * hf + D 0 4 * D 2 2 * U * Ui * hf + D 0 4 * D 3 1 * P 5 * U * Ui * e * hf + D 0 4 * P 0 * U * Ui + D 0 4 * P 5 * P 5 * U * Ui * e + D 0 5 * D 1 5 * P 5 * U * Ui * e * hf + D 1 4 * P 1 * P 2 * U1 * Ui * e * hf + D 1 4 * P 3 * P 4 * U1 * Ui * e * hf + D 1 4 * P 4 * P 5 * U1 * Ui * e * hf + D 1 5 * P 2 * P 2 * U1 * Ui * e * hf + D 1 5 * P 4 * P 4 * U1 * Ui * e * hf + D 1 5 * P 5 * P 5 * U1 * Ui * e * hf + D 2 2 * P 4 * U1 * Ui * hf + D 3 0 * P 0 * P 2 * U1 * Ui * e * hf + D 3 0 * P 1 * P 4 * U1 * Ui * e * hf + D 3 0 * P 2 * P 5 * U1 * Ui * e * hf + D 3 1 * P 1 * P 2 * U1 * Ui * e * hf + D 3 1 * P 3 * P 4 * U1 * Ui * e * hf + D 3 1 * P 4 * P 5 * U1 * Ui * e * hf + DD 0 2 2 * P 4 * U * Ui * hf + P 0 * P 4 * U1 * Ui + P 1 * P 1 * P 4 * U1 * Ui * e + P 3 * P 4 * P 5 * U1 * Ui * e - D 0 1 * D 2 2 * P 2 * U * Ui * e * hf - D 0 1 * P 0 * P 2 * U * Ui * e - D 0 1 * P 2 * U * Ui - D 0 2 * D 3 0 * U * Ui * hf - D 0 2 * P 1 * U * Ui - D 0 2 * P 2 * P 4 * U * Ui * e - D 0 3 * D 2 2 * P 4 * U * Ui * e * hf - D 0 3 * P 0 * P 4 * U * Ui * e - D 0 4 * D 1 4 * U * Ui * hf - D 0 4 * D 2 2 * P 5 * U * Ui * e * hf - D 0 4 * D 3 1 * U * Ui * hf - D 0 4 * P 0 * P 5 * U * Ui * e - D 0 4 * P 4 * P 4 * U * Ui * e - D 0 5 * D 1 5 * U * Ui * hf - D 0 5 * P 4 * P 5 * U * Ui * e - D 1 4 * P 4 * U1 * Ui * hf - D 1 5 * P 5 * U1 * Ui * hf - D 2 2 * P 1 * P 2 * U1 * Ui * e * hf - D 2 2 * P 3 * P 4 * U1 * Ui * e * hf - D 2 2 * P 4 * P 5 * U1 * Ui * e * hf - D 3 0 * P 2 * U1 * Ui * hf - D 3 1 * P 4 * U1 * Ui * hf - DD 0 1 4 * P 4 * U * Ui * hf - DD 0 1 5 * P 5 * U * Ui * hf - DD 0 3 0 * P 2 * U * Ui * hf - DD 0 3 1 * P 4 * U * Ui * hf - P 0 * P 3 * P 4 * U1 * Ui * e - P 0 * P 4 * P 5 * U1 * Ui * e - P 1 * P 2 * U1 * Ui - P 2 * P 2 * P 4 * U1 * Ui * e - P 4 * P 4 * P 4 * U1 * Ui * e) * c.he
  · fr_calc dup using (D 0 2 * e + DD 0 2 5 * e * hf) * c.hU + (D 0 0 * D 2 2 * P 2 * U * Ui * e * hf + D 0 0 * D 3 1 * P 2 * U * Ui * e * hf + D 0 0 * P 2 * P 3 * U * Ui * e + D 0 1 * D 2 2 * P 4 * U * Ui * e * hf + D 0 1 * D 3 1 * P 4 * U * Ui * e * hf + D 0 1 * D 3 3 * P 2 * U * Ui * e * hf + D 0 1 * P 3 * P 4 * U * Ui * e + D 0 1 * P 4 * U * Ui + D 0 2 * D 1 4 * U * Ui * hf + D 0 2 * D 2 2 * P 5 * U * Ui * e * hf + D 0 2 * D 2 5 * P 2 * U * Ui * e * hf + D 0 2 * D 3 1 * P 5 * U * Ui * e * hf + D 0 2 * P 2 * P 2 * U * Ui * e + D 0 2 * P 3 * P 5 * U * Ui * e + D 0 3 * D 3 3 * P 4 * U * Ui * e * hf + D 0 4 * D 2 5 * P 4 * U * Ui * e * hf + D 0 4 * D 3 3 * P 5 * U * Ui * e * hf + D 0 4 * P 1 * U * Ui + D 0 4 * P 2 * P 4 * U * Ui * e + D 0 5 * D 2 5 * P 5 * U * Ui * e * hf + D 0 5 * P 2 * P 5 * U * Ui * e + D 1 4 * P 2 * U1 * Ui * hf + D 2 2 * P 0 * P 2 * U1 * Ui * e * hf + D 2 2 * P 1 * P 4 * U1 * Ui * e * hf + D 2 2 * P 2 * P 5 * U1 * Ui * e * hf + D 2 5 * P 2 * P 2 * U1 * Ui * e * hf + D 2 5 * P 4 * P 4 * U1 * Ui * e * hf + D 2 5 * P 5 * P 5 * U1 * Ui * e * hf + D 3 1 * P 0 * P 2 * U1 * Ui * e * hf + D 3 1 * P 1 * P 4 * U1 * Ui * e * hf + D 3 1 * P 2 * P 5 * U1 * Ui * e * hf + D 3 3 * P 1 * P 2 * U1 * Ui * e * hf + D 3 3 * P 3 * P 4 * U1 * Ui * e * hf + D 3 3 * P 4 * P 5 * U1 * Ui * e * hf + DD 0 1 4 * P 2 * U * Ui * hf + P 0 * P 2 * P 3 * U1 * Ui * e + P 1 * P 4 * U1 * Ui + P 2 * P 2 * P 2 * U1 * Ui * e + P 2 * P 3 * P 5 * U1 * Ui * e + P 2 * P 4 * P 4 * U1 * Ui * e - 2 * P 1 * P 4 * P 5 * U1 * Ui * e - D 0 0 * D 1 4 * P 2 * U * Ui * e * hf - D 0 0 * P 2 * P 5 * U * Ui * e - D 0 1 * D 1 4 * P 4 * U * Ui * e * hf - D 0 1 * P 1 * P 2 * U * Ui * e - D 0 1 * P 4 * P 5 * U * Ui * e - D 0 2 * D 1 4 * P 5 * U * Ui * e * hf - D 0 2 * D 2 2 * U * Ui * hf - D 0 2 * D 3 1 * U * Ui * hf - D 0 2 * P 3 * U * Ui - D 0 2 * P 5 * P 5 * U * Ui * e - D 0 3 * P 1 * P 4 * U * Ui * e - D 0 3 * P 2 * U * Ui - D 0 4 * D 3 3 * U * Ui * hf - D 0 4 * P 1 * P 5 * U * Ui * e - D 0 5 * D 2 5 * U * Ui * hf - D 1 4 * P 0 * P 2 * U1 * Ui * e * hf - D 1 4 * P 1 * P 4 * U1 * Ui * e * hf - D 1 4 * P 2 * P 5 * U1 * Ui * e * hf - D 2 2 * P 2 * U1 * Ui * hf - D 2 5 * P 5 * U1 * Ui * hf - D 3 1 * P 2 * U1 * Ui * hf - D 3 3 * P 4 * U1 * Ui * hf - DD 0 2 2 * P 2 * U * Ui * hf - DD 0 2 5 * P 5 * U * Ui * hf - DD 0 3 1 * P 2 * U * Ui * hf - DD 0 3 3 * P 4 * U * Ui * hf - P 0 * P 2 * P 5 * U1 * Ui * e - P 1 * P 1 * P 2 * U1 * Ui * e - P 2 * P 3 * U1 * Ui) * c.he
  · fr_calc dup using (DD 0 3 5 * e * hf) * c.hU + (2 * D 0 0 * P 2 * P 4 * U * Ui * e + 2 * D 0 1 * P 4 * P 4 * U * Ui * e + 2 * D 0 2 * P 4 * P 5 * U * Ui * e + 2 * P 0 * P 2 * P 4 * U1 * Ui * e + 2 * P 1 * P 4 * P 4 * U1 * Ui * e + D 0 0 * D 3 2 * P 2 * U * Ui * e + D 0 1 * D 3 2 * P 4 * U * Ui * e + D 0 1 * D 3 4 * P 2 * U * Ui * e + D 0 2 * D 1 5 * U * Ui * hf + D 0 2 * D 3 2 * P 5 * U * Ui * e + D 0 2 * D 3 5 * P 2 * U * Ui * e * hf + D 0 3 * D 3 4 * P 4 * U * Ui * e + D 0 4 * D 2 5 * U * Ui * hf + D 0 4 * D 3 4 * P 5 * U * Ui * e + D 0 4 * D 3 5 * P 4 * U * Ui * e * hf + D 0 5 * D 3 5 * P 5 * U * Ui * e * hf + D 1 5 * P 2 * U1 * Ui * hf + D 2 5 * P 4 * U1 * Ui * hf + D 3 2 * P 0 * P 2 * U1 * Ui * e + D 3 2 * P 1 * P 4 * U1 * Ui * e + D 3 2 * P 2 * P 5 * U1 * Ui * e + D 3 4 * P 1 * P 2 * U1 * Ui * e + D 3 4 * P 3 * P 4 * U1 * Ui * e + D 3 4 * P 4 * P 5 * U1 * Ui * e + D 3 5 * P 2 * P 2 * U1 * Ui * e * hf + D 3 5 * P 4 * P 4 * U1 * Ui * e * hf + D 3 5 * P 5 * P 5 * U1 * Ui * e * hf + DD 0 1 5 * P 2 * U * Ui * hf + DD 0 2 5 * P 4 * U * Ui * hf - 2 * D 0 1 * P 2 * P 2 * U * Ui * e - 2 * D 0 3 * P 2 * P 4 * U * Ui * e - 2 * D 0 4 * P 2 * P 5 * U * Ui * e - 2 * P 1 * P 2 * P 2 * U1 * Ui * e - 2 * P 2 * P 3 * P 4 * U1 * Ui * e - D 0 0 * D 1 5 * P 2 * U * Ui * e * hf - D 0 1 * D 1 5 * P 4 * U * Ui * e * hf - D 0 1 * D 2 5 * P 2 * U * Ui * e * hf - D 0 2 * D 1 5 * P 5 * U * Ui * e * hf - D 0 2 * D 3 2 * U * Ui - D 0 3 * D 2 5 * P 4 * U * Ui * e * hf - D 0 4 * D 2 5 * P 5 * U * Ui * e * hf - D 0 4 * D 3 4 * U * Ui - D 0 5 * D 3 5 * U * Ui * hf - D 1 5 * P 0 * P 2 * U1 * Ui * e * hf - D 1 5 * P 1 * P 4 * U1 * Ui * e * hf - D 1 5 * P 2 * P 5 * U1 * Ui * e * hf - D 2 5 * P 1 * P 2 * U1 * Ui * e * hf - D 2 5 * P 3 * P 4 * U1 * Ui * e * hf - D 2 5 * P 4 * P 5 * U1 * Ui * e * hf - D 3 2 * P 2 * U1 * Ui - D 3 4 * P 4 * U1 * Ui - D 3 5 * P 5 * U1 * Ui * hf - DD 0 3 2 * P 2 * U * Ui - DD 0 3 4 * P 4 * U * Ui - DD 0 3 5 * P 5 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v100 [c : Ctx U Ui e hf] :
    dup hf PJ 1 0 0 0 = 0 ∧
    dup hf PJ 1 0 0 1 = 0 ∧
    dup hf PJ 1 0 0 2 = 0 ∧
    dup hf PJ 1 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU

@[frame_ein]
theorem dup_v110 [c : Ctx U Ui e hf] :
    dup hf PJ 1 1 0 0 = 0 ∧
    dup hf PJ 1 1 0 1 = DD 1 0 0 * e * hf ∧
    dup hf PJ 1 1 0 2 = DD 1 0 1 * e * hf ∧
    dup hf PJ 1 1 0 3 = DD 1 0 2 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (DD 1 0 0 * e * hf - D 1 0 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 1 0 * P 0 * U * Ui * e * hf + D 0 0 * D 1 1 * P 1 * U * Ui * e * hf + D 0 0 * D 1 2 * P 2 * U * Ui * e * hf + D 0 1 * D 1 1 * P 0 * U * Ui * e * hf + D 0 1 * D 1 3 * P 1 * U * Ui * e * hf + D 0 1 * D 1 4 * P 2 * U * Ui * e * hf + D 0 2 * D 1 2 * P 0 * U * Ui * e * hf + D 0 2 * D 1 4 * P 1 * U * Ui * e * hf + D 0 2 * D 1 5 * P 2 * U * Ui * e * hf + D 1 0 * P 0 * U * U1 * Ui * Ui * hf + D 1 1 * P 1 * U * U1 * Ui * Ui * hf + D 1 2 * P 2 * U * U1 * Ui * Ui * hf - D 0 0 * D 1 0 * U * Ui * hf - D 0 1 * D 1 1 * U * Ui * hf - D 0 2 * D 1 2 * U * Ui * hf - D 1 0 * P 0 * U1 * Ui * hf - D 1 1 * P 1 * U1 * Ui * hf - D 1 2 * P 2 * U1 * Ui * hf - DD 1 0 0 * P 0 * U * Ui * hf - DD 1 0 1 * P 1 * U * Ui * hf - DD 1 0 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 0 1 * e * hf - D 1 1 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 1 0 * P 0 * U * Ui * e * hf + D 0 1 * D 1 1 * P 1 * U * Ui * e * hf + D 0 1 * D 1 2 * P 2 * U * Ui * e * hf + D 0 3 * D 1 1 * P 0 * U * Ui * e * hf + D 0 3 * D 1 3 * P 1 * U * Ui * e * hf + D 0 3 * D 1 4 * P 2 * U * Ui * e * hf + D 0 4 * D 1 2 * P 0 * U * Ui * e * hf + D 0 4 * D 1 4 * P 1 * U * Ui * e * hf + D 0 4 * D 1 5 * P 2 * U * Ui * e * hf + D 1 1 * P 0 * U * U1 * Ui * Ui * hf + D 1 3 * P 1 * U * U1 * Ui * Ui * hf + D 1 4 * P 2 * U * U1 * Ui * Ui * hf - D 0 1 * D 1 0 * U * Ui * hf - D 0 3 * D 1 1 * U * Ui * hf - D 0 4 * D 1 2 * U * Ui * hf - D 1 1 * P 0 * U1 * Ui * hf - D 1 3 * P 1 * U1 * Ui * hf - D 1 4 * P 2 * U1 * Ui * hf - DD 1 0 1 * P 0 * U * Ui * hf - DD 1 0 3 * P 1 * U * Ui * hf - DD 1 0 4 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 0 2 * e * hf - D 1 2 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 1 0 * P 0 * U * Ui * e * hf + D 0 2 * D 1 1 * P 1 * U * Ui * e * hf + D 0 2 * D 1 2 * P 2 * U * Ui * e * hf + D 0 4 * D 1 1 * P 0 * U * Ui * e * hf + D 0 4 * D 1 3 * P 1 * U * Ui * e * hf + D 0 4 * D 1 4 * P 2 * U * Ui * e * hf + D 0 5 * D 1 2 * P 0 * U * Ui * e * hf + D 0 5 * D 1 4 * P 1 * U * Ui * e * hf + D 0 5 * D 1 5 * P 2 * U * Ui * e * hf + D 1 2 * P 0 * U * U1 * Ui * Ui * hf + D 1 4 * P 1 * U * U1 * Ui * Ui * hf + D 1 5 * P 2 * U * U1 * Ui * Ui * hf - D 0 2 * D 1 0 * U * Ui * hf - D 0 4 * D 1 1 * U * Ui * hf - D 0 5 * D 1 2 * U * Ui * hf - D 1 2 * P 0 * U1 * Ui * hf - D 1 4 * P 1 * U1 * Ui * hf - D 1 5 * P 2 * U1 * Ui * hf - DD 1 0 2 * P 0 * U * Ui * hf - DD 1 0 4 * P 1 * U * Ui * hf - DD 1 0 5 * P 2 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v111 [c : Ctx U Ui e hf] :
    dup hf PJ 1 1 1 0 = DD 1 0 0 * e * hf ∧
    dup hf PJ 1 1 1 1 = DD 1 1 0 * e * hf ∧
    dup hf PJ 1 1 1 2 = DD 1 2 0 * e * hf - D 1 2 * e ∧
    dup hf PJ 1 1 1 3 = D 1 1 * e + DD 1 3 0 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 1 0 0 * e * hf - D 1 0 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 1 0 * P 0 * U * Ui * e * hf + D 0 0 * D 1 1 * P 1 * U * Ui * e * hf + D 0 0 * D 1 2 * P 2 * U * Ui * e * hf + D 0 1 * D 1 1 * P 0 * U * Ui * e * hf + D 0 1 * D 1 3 * P 1 * U * Ui * e * hf + D 0 1 * D 1 4 * P 2 * U * Ui * e * hf + D 0 2 * D 1 2 * P 0 * U * Ui * e * hf + D 0 2 * D 1 4 * P 1 * U * Ui * e * hf + D 0 2 * D 1 5 * P 2 * U * Ui * e * hf + D 1 0 * P 0 * U * U1 * Ui * Ui * hf + D 1 1 * P 1 * U * U1 * Ui * Ui * hf + D 1 2 * P 2 * U * U1 * Ui * Ui * hf - D 0 0 * D 1 0 * U * Ui * hf - D 0 1 * D 1 1 * U * Ui * hf - D 0 2 * D 1 2 * U * Ui * hf - D 1 0 * P 0 * U1 * Ui * hf - D 1 1 * P 1 * U1 * Ui * hf - D 1 2 * P 2 * U1 * Ui * hf - DD 1 0 0 * P 0 * U * Ui * hf - DD 1 0 1 * P 1 * U * Ui * hf - DD 1 0 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 1 0 * e * hf) * c.hU + (2 * D 1 1 * P 0 * P 2 * U * Ui * e + 2 * D 1 3 * P 1 * P 2 * U * Ui * e + 2 * D 1 4 * P 2 * P 2 * U * Ui * e + D 1 0 * D 1 0 * P 0 * U * Ui * e * hf + D 1 0 * D 1 1 * P 1 * U * Ui * e * hf + D 1 0 * D 1 2 * P 2 * U * Ui * e * hf + D 1 1 * D 1 1 * P 0 * U * Ui * e + D 1 1 * D 1 3 * P 1 * U * Ui * e + D 1 1 * D 1 4 * P 2 * U * Ui * e + D 1 1 * D 2 0 * U * Ui * hf + D 1 2 * D 1 2 * P 0 * U * Ui * e + D 1 2 * D 1 4 * P 1 * U * Ui * e + D 1 2 * D 1 5 * P 2 * U * Ui * e + D 1 2 * D 3 0 * U * Ui * hf + DD 1 2 0 * P 1 * U * Ui * hf + DD 1 3 0 * P 2 * U * Ui * hf - 2 * D 1 2 * P 0 * P 1 * U * Ui * e - 2 * D 1 4 * P 1 * P 1 * U * Ui * e - 2 * D 1 5 * P 1 * P 2 * U * Ui * e - D 1 0 * D 1 0 * U * Ui * hf - D 1 1 * D 1 1 * U * Ui - D 1 1 * D 2 0 * P 0 * U * Ui * e * hf - D 1 2 * D 1 2 * U * Ui - D 1 2 * D 3 0 * P 0 * U * Ui * e * hf - D 1 3 * D 2 0 * P 1 * U * Ui * e * hf - D 1 4 * D 2 0 * P 2 * U * Ui * e * hf - D 1 4 * D 3 0 * P 1 * U * Ui * e * hf - D 1 5 * D 3 0 * P 2 * U * Ui * e * hf - DD 1 1 0 * P 0 * U * Ui * hf - DD 1 1 1 * P 1 * U * Ui - DD 1 1 2 * P 2 * U * Ui) * c.he
  · fr_calc dup using (DD 1 2 0 * e * hf - D 1 2 * e) * c.hU + (D 1 0 * D 2 0 * P 0 * U * Ui * e * hf + D 1 1 * D 1 3 * P 0 * U * Ui * e * hf + D 1 1 * D 2 0 * P 1 * U * Ui * e * hf + D 1 1 * P 0 * P 4 * U * Ui * e + D 1 2 * D 1 4 * P 0 * U * Ui * e * hf + D 1 2 * D 2 0 * P 2 * U * Ui * e * hf + D 1 2 * D 2 2 * P 0 * U * Ui * e * hf + D 1 2 * D 3 1 * U * Ui * hf + D 1 2 * P 0 * P 0 * U * Ui * e + D 1 2 * P 3 * U * Ui + D 1 3 * D 1 3 * P 1 * U * Ui * e * hf + D 1 3 * D 1 4 * P 2 * U * Ui * e * hf + D 1 3 * P 1 * P 4 * U * Ui * e + D 1 3 * P 2 * U * Ui + D 1 4 * D 1 4 * P 1 * U * Ui * e * hf + D 1 4 * D 1 5 * P 2 * U * Ui * e * hf + D 1 4 * D 2 2 * P 1 * U * Ui * e * hf + D 1 4 * P 0 * P 1 * U * Ui * e + D 1 4 * P 2 * P 4 * U * Ui * e + D 1 5 * D 2 2 * P 2 * U * Ui * e * hf + D 1 5 * P 0 * P 2 * U * Ui * e + DD 1 3 1 * P 2 * U * Ui * hf - D 1 0 * D 2 0 * U * Ui * hf - D 1 0 * P 0 * P 2 * U * Ui * e - D 1 1 * D 1 3 * U * Ui * hf - D 1 1 * P 1 * P 2 * U * Ui * e - D 1 1 * P 4 * U * Ui - D 1 2 * D 1 4 * U * Ui * hf - D 1 2 * D 2 2 * U * Ui * hf - D 1 2 * D 3 1 * P 0 * U * Ui * e * hf - D 1 2 * P 0 * P 3 * U * Ui * e - D 1 2 * P 2 * P 2 * U * Ui * e - D 1 4 * D 3 1 * P 1 * U * Ui * e * hf - D 1 4 * P 1 * P 3 * U * Ui * e - D 1 4 * P 1 * U * Ui - D 1 5 * D 3 1 * P 2 * U * Ui * e * hf - D 1 5 * P 2 * P 3 * U * Ui * e - DD 1 1 3 * P 1 * U * Ui * hf - DD 1 1 4 * P 2 * U * Ui * hf - DD 1 2 0 * P 0 * U * Ui * hf - DD 1 2 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (D 1 1 * e + DD 1 3 0 * e * hf) * c.hU + (D 1 0 * D 3 0 * P 0 * U * Ui * e * hf + D 1 0 * P 0 * P 1 * U * Ui * e + D 1 1 * D 1 4 * P 0 * U * Ui * e * hf + D 1 1 * D 2 2 * U * Ui * hf + D 1 1 * D 3 0 * P 1 * U * Ui * e * hf + D 1 1 * D 3 1 * P 0 * U * Ui * e * hf + D 1 1 * P 0 * P 5 * U * Ui * e + D 1 1 * P 1 * P 1 * U * Ui * e + D 1 2 * D 1 5 * P 0 * U * Ui * e * hf + D 1 2 * D 3 0 * P 2 * U * Ui * e * hf + D 1 2 * P 1 * P 2 * U * Ui * e + D 1 2 * P 4 * U * Ui + D 1 3 * D 1 4 * P 1 * U * Ui * e * hf + D 1 3 * D 3 1 * P 1 * U * Ui * e * hf + D 1 3 * P 1 * P 5 * U * Ui * e + D 1 4 * D 1 4 * P 2 * U * Ui * e * hf + D 1 4 * D 1 5 * P 1 * U * Ui * e * hf + D 1 4 * D 3 1 * P 2 * U * Ui * e * hf + D 1 4 * P 2 * P 5 * U * Ui * e + D 1 4 * P 2 * U * Ui + D 1 5 * D 1 5 * P 2 * U * Ui * e * hf + DD 1 2 2 * P 1 * U * Ui * hf - D 1 0 * D 3 0 * U * Ui * hf - D 1 1 * D 1 4 * U * Ui * hf - D 1 1 * D 2 2 * P 0 * U * Ui * e * hf - D 1 1 * D 3 1 * U * Ui * hf - D 1 1 * P 0 * P 0 * U * Ui * e - D 1 1 * P 5 * U * Ui - D 1 2 * D 1 5 * U * Ui * hf - D 1 2 * P 0 * P 4 * U * Ui * e - D 1 3 * D 2 2 * P 1 * U * Ui * e * hf - D 1 3 * P 0 * P 1 * U * Ui * e - D 1 4 * D 2 2 * P 2 * U * Ui * e * hf - D 1 4 * P 0 * P 2 * U * Ui * e - D 1 4 * P 1 * P 4 * U * Ui * e - D 1 5 * P 1 * U * Ui - D 1 5 * P 2 * P 4 * U * Ui * e - DD 1 1 4 * P 1 * U * Ui * hf - DD 1 1 5 * P 2 * U * Ui * hf - DD 1 3 0 * P 0 * U * Ui * hf - DD 1 3 1 * P 1 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v112 [c : Ctx U Ui e hf] :
    dup hf PJ 1 1 2 0 = DD 1 0 1 * e * hf ∧
    dup hf PJ 1 1 2 1 = DD 1 2 0 * e * hf - D 1 2 * e ∧
    dup hf PJ 1 1 2 2 = DD 1 2 1 * e - 2 * D 1 4 * e - DD 1 1 3 * e * hf ∧
    dup hf PJ 1 1 2 3 = D 1 3 * e + DD 1 2 2 * e * hf + DD 1 3 1 * e * hf - D 1 5 * e - DD 1 1 4 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 1 0 1 * e * hf - D 1 1 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 1 0 * P 0 * U * Ui * e * hf + D 0 1 * D 1 1 * P 1 * U * Ui * e * hf + D 0 1 * D 1 2 * P 2 * U * Ui * e * hf + D 0 3 * D 1 1 * P 0 * U * Ui * e * hf + D 0 3 * D 1 3 * P 1 * U * Ui * e * hf + D 0 3 * D 1 4 * P 2 * U * Ui * e * hf + D 0 4 * D 1 2 * P 0 * U * Ui * e * hf + D 0 4 * D 1 4 * P 1 * U * Ui * e * hf + D 0 4 * D 1 5 * P 2 * U * Ui * e * hf + D 1 1 * P 0 * U * U1 * Ui * Ui * hf + D 1 3 * P 1 * U * U1 * Ui * Ui * hf + D 1 4 * P 2 * U * U1 * Ui * Ui * hf - D 0 1 * D 1 0 * U * Ui * hf - D 0 3 * D 1 1 * U * Ui * hf - D 0 4 * D 1 2 * U * Ui * hf - D 1 1 * P 0 * U1 * Ui * hf - D 1 3 * P 1 * U1 * Ui * hf - D 1 4 * P 2 * U1 * Ui * hf - DD 1 0 1 * P 0 * U * Ui * hf - DD 1 0 3 * P 1 * U * Ui * hf - DD 1 0 4 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 2 0 * e * hf - D 1 2 * e) * c.hU + (D 1 0 * D 2 0 * P 0 * U * Ui * e * hf + D 1 1 * D 1 3 * P 0 * U * Ui * e * hf + D 1 1 * D 2 0 * P 1 * U * Ui * e * hf + D 1 1 * P 0 * P 4 * U * Ui * e + D 1 2 * D 1 4 * P 0 * U * Ui * e * hf + D 1 2 * D 2 0 * P 2 * U * Ui * e * hf + D 1 2 * D 2 2 * P 0 * U * Ui * e * hf + D 1 2 * D 3 1 * U * Ui * hf + D 1 2 * P 0 * P 0 * U * Ui * e + D 1 2 * P 3 * U * Ui + D 1 3 * D 1 3 * P 1 * U * Ui * e * hf + D 1 3 * D 1 4 * P 2 * U * Ui * e * hf + D 1 3 * P 1 * P 4 * U * Ui * e + D 1 3 * P 2 * U * Ui + D 1 4 * D 1 4 * P 1 * U * Ui * e * hf + D 1 4 * D 1 5 * P 2 * U * Ui * e * hf + D 1 4 * D 2 2 * P 1 * U * Ui * e * hf + D 1 4 * P 0 * P 1 * U * Ui * e + D 1 4 * P 2 * P 4 * U * Ui * e + D 1 5 * D 2 2 * P 2 * U * Ui * e * hf + D 1 5 * P 0 * P 2 * U * Ui * e + DD 1 3 1 * P 2 * U * Ui * hf - D 1 0 * D 2 0 * U * Ui * hf - D 1 0 * P 0 * P 2 * U * Ui * e - D 1 1 * D 1 3 * U * Ui * hf - D 1 1 * P 1 * P 2 * U * Ui * e - D 1 1 * P 4 * U * Ui - D 1 2 * D 1 4 * U * Ui * hf - D 1 2 * D 2 2 * U * Ui * hf - D 1 2 * D 3 1 * P 0 * U * Ui * e * hf - D 1 2 * P 0 * P 3 * U * Ui * e - D 1 2 * P 2 * P 2 * U * Ui * e - D 1 4 * D 3 1 * P 1 * U * Ui * e * hf - D 1 4 * P 1 * P 3 * U * Ui * e - D 1 4 * P 1 * U * Ui - D 1 5 * D 3 1 * P 2 * U * Ui * e * hf - D 1 5 * P 2 * P 3 * U * Ui * e - DD 1 1 3 * P 1 * U * Ui * hf - DD 1 1 4 * P 2 * U * Ui * hf - DD 1 2 0 * P 0 * U * Ui * hf - DD 1 2 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 2 1 * e - 2 * D 1 4 * e - DD 1 1 3 * e * hf) * c.hU + (2 * D 1 0 * P 4 * U * Ui + 2 * D 1 2 * P 0 * P 1 * U * Ui * e + 2 * D 1 4 * P 0 * U * Ui + 2 * D 1 4 * P 1 * P 1 * U * Ui * e + 2 * D 1 5 * P 1 * P 2 * U * Ui * e + D 1 0 * D 1 3 * U * Ui * hf + D 1 0 * D 2 1 * P 0 * U * Ui * e + D 1 1 * D 2 1 * P 1 * U * Ui * e + D 1 1 * D 2 3 * P 0 * U * Ui * e * hf + D 1 2 * D 2 1 * P 2 * U * Ui * e + D 1 2 * D 2 4 * P 0 * U * Ui * e + D 1 2 * D 3 3 * U * Ui * hf + D 1 3 * D 2 3 * P 1 * U * Ui * e * hf + D 1 4 * D 2 3 * P 2 * U * Ui * e * hf + D 1 4 * D 2 4 * P 1 * U * Ui * e + D 1 5 * D 2 4 * P 2 * U * Ui * e + DD 1 1 3 * P 0 * U * Ui * hf + DD 1 3 3 * P 2 * U * Ui * hf - 2 * D 1 0 * P 0 * P 4 * U * Ui * e - 2 * D 1 1 * P 1 * P 4 * U * Ui * e - 2 * D 1 1 * P 2 * U * Ui - 2 * D 1 2 * P 1 * U * Ui - 2 * D 1 2 * P 2 * P 4 * U * Ui * e - D 1 0 * D 1 3 * P 0 * U * Ui * e * hf - D 1 0 * D 2 1 * U * Ui - D 1 1 * D 1 3 * P 1 * U * Ui * e * hf - D 1 1 * D 2 3 * U * Ui * hf - D 1 2 * D 1 3 * P 2 * U * Ui * e * hf - D 1 2 * D 2 4 * U * Ui - D 1 2 * D 3 3 * P 0 * U * Ui * e * hf - D 1 4 * D 3 3 * P 1 * U * Ui * e * hf - D 1 5 * D 3 3 * P 2 * U * Ui * e * hf - DD 1 2 1 * P 0 * U * Ui - DD 1 2 3 * P 1 * U * Ui * hf - DD 1 2 4 * P 2 * U * Ui) * c.he
  · fr_calc dup using (D 1 3 * e + DD 1 2 2 * e * hf + DD 1 3 1 * e * hf - D 1 5 * e - DD 1 1 4 * e * hf) * c.hU + (2 * D 1 1 * P 1 * U * Ui + D 1 0 * D 1 4 * U * Ui * hf + D 1 0 * D 2 2 * P 0 * U * Ui * e * hf + D 1 0 * D 3 1 * P 0 * U * Ui * e * hf + D 1 0 * P 0 * P 3 * U * Ui * e + D 1 0 * P 5 * U * Ui + D 1 1 * D 2 2 * P 1 * U * Ui * e * hf + D 1 1 * D 3 1 * P 1 * U * Ui * e * hf + D 1 1 * D 3 3 * P 0 * U * Ui * e * hf + D 1 1 * P 1 * P 3 * U * Ui * e + D 1 2 * D 2 2 * P 2 * U * Ui * e * hf + D 1 2 * D 2 5 * P 0 * U * Ui * e * hf + D 1 2 * D 3 1 * P 2 * U * Ui * e * hf + D 1 2 * P 0 * P 2 * U * Ui * e + D 1 2 * P 2 * P 3 * U * Ui * e + D 1 3 * D 3 3 * P 1 * U * Ui * e * hf + D 1 4 * D 2 5 * P 1 * U * Ui * e * hf + D 1 4 * D 3 3 * P 2 * U * Ui * e * hf + D 1 5 * D 2 5 * P 2 * U * Ui * e * hf + D 1 5 * P 0 * U * Ui + D 1 5 * P 2 * P 2 * U * Ui * e + DD 1 1 4 * P 0 * U * Ui * hf - 2 * D 1 2 * P 2 * U * Ui - D 1 0 * D 1 4 * P 0 * U * Ui * e * hf - D 1 0 * D 2 2 * U * Ui * hf - D 1 0 * D 3 1 * U * Ui * hf - D 1 0 * P 0 * P 5 * U * Ui * e - D 1 0 * P 3 * U * Ui - D 1 1 * D 1 4 * P 1 * U * Ui * e * hf - D 1 1 * D 3 3 * U * Ui * hf - D 1 1 * P 0 * P 1 * U * Ui * e - D 1 1 * P 1 * P 5 * U * Ui * e - D 1 2 * D 1 4 * P 2 * U * Ui * e * hf - D 1 2 * D 2 5 * U * Ui * hf - D 1 2 * P 2 * P 5 * U * Ui * e - D 1 3 * P 0 * U * Ui - D 1 3 * P 1 * P 1 * U * Ui * e - DD 1 2 2 * P 0 * U * Ui * hf - DD 1 2 5 * P 2 * U * Ui * hf - DD 1 3 1 * P 0 * U * Ui * hf - DD 1 3 3 * P 1 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v113 [c : Ctx U Ui e hf] :
    dup hf PJ 1 1 3 0 = DD 1 0 2 * e * hf ∧
    dup hf PJ 1 1 3 1 = D 1 1 * e + DD 1 3 0 * e * hf ∧
    dup hf PJ 1 1 3 2 = D 1 3 * e + DD 1 2 2 * e * hf + DD 1 3 1 * e * hf - D 1 5 * e - DD 1 1 4 * e * hf ∧
    dup hf PJ 1 1 3 3 = 2 * D 1 4 * e + DD 1 3 2 * e - DD 1 1 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 1 0 2 * e * hf - D 1 2 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 1 0 * P 0 * U * Ui * e * hf + D 0 2 * D 1 1 * P 1 * U * Ui * e * hf + D 0 2 * D 1 2 * P 2 * U * Ui * e * hf + D 0 4 * D 1 1 * P 0 * U * Ui * e * hf + D 0 4 * D 1 3 * P 1 * U * Ui * e * hf + D 0 4 * D 1 4 * P 2 * U * Ui * e * hf + D 0 5 * D 1 2 * P 0 * U * Ui * e * hf + D 0 5 * D 1 4 * P 1 * U * Ui * e * hf + D 0 5 * D 1 5 * P 2 * U * Ui * e * hf + D 1 2 * P 0 * U * U1 * Ui * Ui * hf + D 1 4 * P 1 * U * U1 * Ui * Ui * hf + D 1 5 * P 2 * U * U1 * Ui * Ui * hf - D 0 2 * D 1 0 * U * Ui * hf - D 0 4 * D 1 1 * U * Ui * hf - D 0 5 * D 1 2 * U * Ui * hf - D 1 2 * P 0 * U1 * Ui * hf - D 1 4 * P 1 * U1 * Ui * hf - D 1 5 * P 2 * U1 * Ui * hf - DD 1 0 2 * P 0 * U * Ui * hf - DD 1 0 4 * P 1 * U * Ui * hf - DD 1 0 5 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (D 1 1 * e + DD 1 3 0 * e * hf) * c.hU + (D 1 0 * D 3 0 * P 0 * U * Ui * e * hf + D 1 0 * P 0 * P 1 * U * Ui * e + D 1 1 * D 1 4 * P 0 * U * Ui * e * hf + D 1 1 * D 2 2 * U * Ui * hf + D 1 1 * D 3 0 * P 1 * U * Ui * e * hf + D 1 1 * D 3 1 * P 0 * U * Ui * e * hf + D 1 1 * P 0 * P 5 * U * Ui * e + D 1 1 * P 1 * P 1 * U * Ui * e + D 1 2 * D 1 5 * P 0 * U * Ui * e * hf + D 1 2 * D 3 0 * P 2 * U * Ui * e * hf + D 1 2 * P 1 * P 2 * U * Ui * e + D 1 2 * P 4 * U * Ui + D 1 3 * D 1 4 * P 1 * U * Ui * e * hf + D 1 3 * D 3 1 * P 1 * U * Ui * e * hf + D 1 3 * P 1 * P 5 * U * Ui * e + D 1 4 * D 1 4 * P 2 * U * Ui * e * hf + D 1 4 * D 1 5 * P 1 * U * Ui * e * hf + D 1 4 * D 3 1 * P 2 * U * Ui * e * hf + D 1 4 * P 2 * P 5 * U * Ui * e + D 1 4 * P 2 * U * Ui + D 1 5 * D 1 5 * P 2 * U * Ui * e * hf + DD 1 2 2 * P 1 * U * Ui * hf - D 1 0 * D 3 0 * U * Ui * hf - D 1 1 * D 1 4 * U * Ui * hf - D 1 1 * D 2 2 * P 0 * U * Ui * e * hf - D 1 1 * D 3 1 * U * Ui * hf - D 1 1 * P 0 * P 0 * U * Ui * e - D 1 1 * P 5 * U * Ui - D 1 2 * D 1 5 * U * Ui * hf - D 1 2 * P 0 * P 4 * U * Ui * e - D 1 3 * D 2 2 * P 1 * U * Ui * e * hf - D 1 3 * P 0 * P 1 * U * Ui * e - D 1 4 * D 2 2 * P 2 * U * Ui * e * hf - D 1 4 * P 0 * P 2 * U * Ui * e - D 1 4 * P 1 * P 4 * U * Ui * e - D 1 5 * P 1 * U * Ui - D 1 5 * P 2 * P 4 * U * Ui * e - DD 1 1 4 * P 1 * U * Ui * hf - DD 1 1 5 * P 2 * U * Ui * hf - DD 1 3 0 * P 0 * U * Ui * hf - DD 1 3 1 * P 1 * U * Ui * hf) * c.he
  · fr_calc dup using (D 1 3 * e + DD 1 2 2 * e * hf + DD 1 3 1 * e * hf - D 1 5 * e - DD 1 1 4 * e * hf) * c.hU + (2 * D 1 1 * P 1 * U * Ui + D 1 0 * D 1 4 * U * Ui * hf + D 1 0 * D 2 2 * P 0 * U * Ui * e * hf + D 1 0 * D 3 1 * P 0 * U * Ui * e * hf + D 1 0 * P 0 * P 3 * U * Ui * e + D 1 0 * P 5 * U * Ui + D 1 1 * D 2 2 * P 1 * U * Ui * e * hf + D 1 1 * D 3 1 * P 1 * U * Ui * e * hf + D 1 1 * D 3 3 * P 0 * U * Ui * e * hf + D 1 1 * P 1 * P 3 * U * Ui * e + D 1 2 * D 2 2 * P 2 * U * Ui * e * hf + D 1 2 * D 2 5 * P 0 * U * Ui * e * hf + D 1 2 * D 3 1 * P 2 * U * Ui * e * hf + D 1 2 * P 0 * P 2 * U * Ui * e + D 1 2 * P 2 * P 3 * U * Ui * e + D 1 3 * D 3 3 * P 1 * U * Ui * e * hf + D 1 4 * D 2 5 * P 1 * U * Ui * e * hf + D 1 4 * D 3 3 * P 2 * U * Ui * e * hf + D 1 5 * D 2 5 * P 2 * U * Ui * e * hf + D 1 5 * P 0 * U * Ui + D 1 5 * P 2 * P 2 * U * Ui * e + DD 1 1 4 * P 0 * U * Ui * hf - 2 * D 1 2 * P 2 * U * Ui - D 1 0 * D 1 4 * P 0 * U * Ui * e * hf - D 1 0 * D 2 2 * U * Ui * hf - D 1 0 * D 3 1 * U * Ui * hf - D 1 0 * P 0 * P 5 * U * Ui * e - D 1 0 * P 3 * U * Ui - D 1 1 * D 1 4 * P 1 * U * Ui * e * hf - D 1 1 * D 3 3 * U * Ui * hf - D 1 1 * P 0 * P 1 * U * Ui * e - D 1 1 * P 1 * P 5 * U * Ui * e - D 1 2 * D 1 4 * P 2 * U * Ui * e * hf - D 1 2 * D 2 5 * U * Ui * hf - D 1 2 * P 2 * P 5 * U * Ui * e - D 1 3 * P 0 * U * Ui - D 1 3 * P 1 * P 1 * U * Ui * e - DD 1 2 2 * P 0 * U * Ui * hf - DD 1 2 5 * P 2 * U * Ui * hf - DD 1 3 1 * P 0 * U * Ui * hf - DD 1 3 3 * P 1 * U * Ui * hf) * c.he
  · fr_calc dup using (2 * D 1 4 * e + DD 1 3 2 * e - DD 1 1 5 * e * hf) * c.hU + (2 * D 1 0 * P 0 * P 4 * U * Ui * e + 2 * D 1 1 * P 1 * P 4 * U * Ui * e + 2 * D 1 1 * P 2 * U * Ui + 2 * D 1 2 * P 1 * U * Ui + 2 * D 1 2 * P 2 * P 4 * U * Ui * e + D 1 0 * D 1 5 * U * Ui * hf + D 1 0 * D 3 2 * P 0 * U * Ui * e + D 1 1 * D 2 5 * U * Ui * hf + D 1 1 * D 3 2 * P 1 * U * Ui * e + D 1 1 * D 3 4 * P 0 * U * Ui * e + D 1 2 * D 3 2 * P 2 * U * Ui * e + D 1 2 * D 3 5 * P 0 * U * Ui * e * hf + D 1 3 * D 3 4 * P 1 * U * Ui * e + D 1 4 * D 3 4 * P 2 * U * Ui * e + D 1 4 * D 3 5 * P 1 * U * Ui * e * hf + D 1 5 * D 3 5 * P 2 * U * Ui * e * hf + DD 1 1 5 * P 0 * U * Ui * hf + DD 1 2 5 * P 1 * U * Ui * hf - 2 * D 1 0 * P 4 * U * Ui - 2 * D 1 1 * P 0 * P 2 * U * Ui * e - 2 * D 1 3 * P 1 * P 2 * U * Ui * e - 2 * D 1 4 * P 0 * U * Ui - 2 * D 1 4 * P 2 * P 2 * U * Ui * e - D 1 0 * D 1 5 * P 0 * U * Ui * e * hf - D 1 0 * D 3 2 * U * Ui - D 1 1 * D 1 5 * P 1 * U * Ui * e * hf - D 1 1 * D 2 5 * P 0 * U * Ui * e * hf - D 1 1 * D 3 4 * U * Ui - D 1 2 * D 1 5 * P 2 * U * Ui * e * hf - D 1 2 * D 3 5 * U * Ui * hf - D 1 3 * D 2 5 * P 1 * U * Ui * e * hf - D 1 4 * D 2 5 * P 2 * U * Ui * e * hf - DD 1 3 2 * P 0 * U * Ui - DD 1 3 4 * P 1 * U * Ui - DD 1 3 5 * P 2 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v122 [c : Ctx U Ui e hf] :
    dup hf PJ 1 2 2 0 = DD 1 0 3 * e * hf ∧
    dup hf PJ 1 2 2 1 = D 1 4 * e + DD 1 1 3 * e * hf ∧
    dup hf PJ 1 2 2 2 = DD 1 2 3 * e * hf ∧
    dup hf PJ 1 2 2 3 = DD 1 3 3 * e * hf - D 1 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 1 0 3 * e * hf - D 1 3 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 1 0 * P 1 * U * Ui * e * hf + D 0 1 * D 1 1 * P 3 * U * Ui * e * hf + D 0 1 * D 1 2 * P 4 * U * Ui * e * hf + D 0 3 * D 1 1 * P 1 * U * Ui * e * hf + D 0 3 * D 1 3 * P 3 * U * Ui * e * hf + D 0 3 * D 1 4 * P 4 * U * Ui * e * hf + D 0 4 * D 1 2 * P 1 * U * Ui * e * hf + D 0 4 * D 1 4 * P 3 * U * Ui * e * hf + D 0 4 * D 1 5 * P 4 * U * Ui * e * hf + D 1 1 * P 1 * U * U1 * Ui * Ui * hf + D 1 3 * P 3 * U * U1 * Ui * Ui * hf + D 1 4 * P 4 * U * U1 * Ui * Ui * hf - D 0 1 * D 1 1 * U * Ui * hf - D 0 3 * D 1 3 * U * Ui * hf - D 0 4 * D 1 4 * U * Ui * hf - D 1 1 * P 1 * U1 * Ui * hf - D 1 3 * P 3 * U1 * Ui * hf - D 1 4 * P 4 * U1 * Ui * hf - DD 1 0 1 * P 1 * U * Ui * hf - DD 1 0 3 * P 3 * U * Ui * hf - DD 1 0 4 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 1 4 * e + DD 1 1 3 * e * hf) * c.hU + (D 1 0 * D 2 0 * P 1 * U * Ui * e * hf + D 1 1 * D 1 3 * P 1 * U * Ui * e * hf + D 1 1 * D 2 0 * P 3 * U * Ui * e * hf + D 1 1 * P 1 * P 4 * U * Ui * e + D 1 1 * P 2 * U * Ui + D 1 2 * D 1 4 * P 1 * U * Ui * e * hf + D 1 2 * D 2 0 * P 4 * U * Ui * e * hf + D 1 2 * D 2 2 * P 1 * U * Ui * e * hf + D 1 2 * P 0 * P 1 * U * Ui * e + D 1 2 * P 1 * U * Ui + D 1 3 * D 1 3 * P 3 * U * Ui * e * hf + D 1 3 * D 1 4 * P 4 * U * Ui * e * hf + D 1 3 * P 3 * P 4 * U * Ui * e + D 1 4 * D 1 4 * P 3 * U * Ui * e * hf + D 1 4 * D 1 5 * P 4 * U * Ui * e * hf + D 1 4 * D 2 2 * P 3 * U * Ui * e * hf + D 1 4 * D 3 1 * U * Ui * hf + D 1 4 * P 0 * P 3 * U * Ui * e + D 1 4 * P 4 * P 4 * U * Ui * e + D 1 5 * D 2 2 * P 4 * U * Ui * e * hf + D 1 5 * P 0 * P 4 * U * Ui * e + DD 1 3 1 * P 4 * U * Ui * hf - D 1 0 * P 1 * P 2 * U * Ui * e - D 1 0 * P 4 * U * Ui - D 1 1 * D 2 0 * U * Ui * hf - D 1 1 * P 2 * P 3 * U * Ui * e - D 1 2 * D 3 1 * P 1 * U * Ui * e * hf - D 1 2 * P 1 * P 3 * U * Ui * e - D 1 2 * P 2 * P 4 * U * Ui * e - D 1 3 * D 1 3 * U * Ui * hf - D 1 4 * D 1 4 * U * Ui * hf - D 1 4 * D 2 2 * U * Ui * hf - D 1 4 * D 3 1 * P 3 * U * Ui * e * hf - D 1 4 * P 0 * U * Ui - D 1 4 * P 3 * P 3 * U * Ui * e - D 1 5 * D 3 1 * P 4 * U * Ui * e * hf - D 1 5 * P 3 * P 4 * U * Ui * e - DD 1 1 3 * P 3 * U * Ui * hf - DD 1 1 4 * P 4 * U * Ui * hf - DD 1 2 0 * P 1 * U * Ui * hf - DD 1 2 2 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 2 3 * e * hf) * c.hU + (2 * D 1 2 * P 1 * P 1 * U * Ui * e + 2 * D 1 4 * P 1 * P 3 * U * Ui * e + 2 * D 1 5 * P 1 * P 4 * U * Ui * e + D 1 0 * D 2 1 * P 1 * U * Ui * e + D 1 1 * D 1 3 * U * Ui * hf + D 1 1 * D 2 1 * P 3 * U * Ui * e + D 1 1 * D 2 3 * P 1 * U * Ui * e * hf + D 1 2 * D 2 1 * P 4 * U * Ui * e + D 1 2 * D 2 4 * P 1 * U * Ui * e + D 1 3 * D 2 3 * P 3 * U * Ui * e * hf + D 1 4 * D 2 3 * P 4 * U * Ui * e * hf + D 1 4 * D 2 4 * P 3 * U * Ui * e + D 1 4 * D 3 3 * U * Ui * hf + D 1 5 * D 2 4 * P 4 * U * Ui * e + DD 1 1 3 * P 1 * U * Ui * hf + DD 1 3 3 * P 4 * U * Ui * hf - 2 * D 1 0 * P 1 * P 4 * U * Ui * e - 2 * D 1 1 * P 3 * P 4 * U * Ui * e - 2 * D 1 2 * P 4 * P 4 * U * Ui * e - D 1 0 * D 1 3 * P 1 * U * Ui * e * hf - D 1 1 * D 1 3 * P 3 * U * Ui * e * hf - D 1 1 * D 2 1 * U * Ui - D 1 2 * D 1 3 * P 4 * U * Ui * e * hf - D 1 2 * D 3 3 * P 1 * U * Ui * e * hf - D 1 3 * D 2 3 * U * Ui * hf - D 1 4 * D 2 4 * U * Ui - D 1 4 * D 3 3 * P 3 * U * Ui * e * hf - D 1 5 * D 3 3 * P 4 * U * Ui * e * hf - DD 1 2 1 * P 1 * U * Ui - DD 1 2 3 * P 3 * U * Ui * hf - DD 1 2 4 * P 4 * U * Ui) * c.he
  · fr_calc dup using (DD 1 3 3 * e * hf - D 1 1 * e) * c.hU + (D 1 0 * D 2 2 * P 1 * U * Ui * e * hf + D 1 0 * D 3 1 * P 1 * U * Ui * e * hf + D 1 0 * P 1 * P 3 * U * Ui * e + D 1 1 * D 1 4 * U * Ui * hf + D 1 1 * D 2 2 * P 3 * U * Ui * e * hf + D 1 1 * D 3 1 * P 3 * U * Ui * e * hf + D 1 1 * D 3 3 * P 1 * U * Ui * e * hf + D 1 1 * P 3 * P 3 * U * Ui * e + D 1 1 * P 5 * U * Ui + D 1 2 * D 2 2 * P 4 * U * Ui * e * hf + D 1 2 * D 2 5 * P 1 * U * Ui * e * hf + D 1 2 * D 3 1 * P 4 * U * Ui * e * hf + D 1 2 * P 1 * P 2 * U * Ui * e + D 1 2 * P 3 * P 4 * U * Ui * e + D 1 3 * D 3 3 * P 3 * U * Ui * e * hf + D 1 4 * D 2 5 * P 3 * U * Ui * e * hf + D 1 4 * D 3 3 * P 4 * U * Ui * e * hf + D 1 4 * P 2 * P 3 * U * Ui * e + D 1 5 * D 2 5 * P 4 * U * Ui * e * hf + D 1 5 * P 1 * U * Ui + D 1 5 * P 2 * P 4 * U * Ui * e + DD 1 1 4 * P 1 * U * Ui * hf - D 1 0 * D 1 4 * P 1 * U * Ui * e * hf - D 1 0 * P 1 * P 5 * U * Ui * e - D 1 1 * D 1 4 * P 3 * U * Ui * e * hf - D 1 1 * D 2 2 * U * Ui * hf - D 1 1 * D 3 1 * U * Ui * hf - D 1 1 * P 1 * P 1 * U * Ui * e - D 1 1 * P 3 * P 5 * U * Ui * e - D 1 2 * D 1 4 * P 4 * U * Ui * e * hf - D 1 2 * P 4 * P 5 * U * Ui * e - D 1 2 * P 4 * U * Ui - D 1 3 * D 3 3 * U * Ui * hf - D 1 3 * P 1 * P 3 * U * Ui * e - D 1 4 * D 2 5 * U * Ui * hf - D 1 4 * P 1 * P 4 * U * Ui * e - D 1 4 * P 2 * U * Ui - DD 1 2 2 * P 1 * U * Ui * hf - DD 1 2 5 * P 4 * U * Ui * hf - DD 1 3 1 * P 1 * U * Ui * hf - DD 1 3 3 * P 3 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v133 [c : Ctx U Ui e hf] :
    dup hf PJ 1 3 3 0 = DD 1 0 5 * e * hf ∧
    dup hf PJ 1 3 3 1 = DD 1 1 5 * e * hf - D 1 4 * e ∧
    dup hf PJ 1 3 3 2 = D 1 2 * e + DD 1 2 5 * e * hf ∧
    dup hf PJ 1 3 3 3 = DD 1 3 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 1 0 5 * e * hf - D 1 5 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 1 0 * P 2 * U * Ui * e * hf + D 0 2 * D 1 1 * P 4 * U * Ui * e * hf + D 0 2 * D 1 2 * P 5 * U * Ui * e * hf + D 0 4 * D 1 1 * P 2 * U * Ui * e * hf + D 0 4 * D 1 3 * P 4 * U * Ui * e * hf + D 0 4 * D 1 4 * P 5 * U * Ui * e * hf + D 0 5 * D 1 2 * P 2 * U * Ui * e * hf + D 0 5 * D 1 4 * P 4 * U * Ui * e * hf + D 0 5 * D 1 5 * P 5 * U * Ui * e * hf + D 1 2 * P 2 * U * U1 * Ui * Ui * hf + D 1 4 * P 4 * U * U1 * Ui * Ui * hf + D 1 5 * P 5 * U * U1 * Ui * Ui * hf - D 0 2 * D 1 2 * U * Ui * hf - D 0 4 * D 1 4 * U * Ui * hf - D 0 5 * D 1 5 * U * Ui * hf - D 1 2 * P 2 * U1 * Ui * hf - D 1 4 * P 4 * U1 * Ui * hf - D 1 5 * P 5 * U1 * Ui * hf - DD 1 0 2 * P 2 * U * Ui * hf - DD 1 0 4 * P 4 * U * Ui * hf - DD 1 0 5 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 1 5 * e * hf - D 1 4 * e) * c.hU + (D 1 0 * D 3 0 * P 2 * U * Ui * e * hf + D 1 0 * P 1 * P 2 * U * Ui * e + D 1 0 * P 4 * U * Ui + D 1 1 * D 1 4 * P 2 * U * Ui * e * hf + D 1 1 * D 3 0 * P 4 * U * Ui * e * hf + D 1 1 * D 3 1 * P 2 * U * Ui * e * hf + D 1 1 * P 1 * P 4 * U * Ui * e + D 1 1 * P 2 * P 5 * U * Ui * e + D 1 2 * D 1 5 * P 2 * U * Ui * e * hf + D 1 2 * D 3 0 * P 5 * U * Ui * e * hf + D 1 2 * P 1 * P 5 * U * Ui * e + D 1 3 * D 1 4 * P 4 * U * Ui * e * hf + D 1 3 * D 3 1 * P 4 * U * Ui * e * hf + D 1 3 * P 4 * P 5 * U * Ui * e + D 1 4 * D 1 4 * P 5 * U * Ui * e * hf + D 1 4 * D 1 5 * P 4 * U * Ui * e * hf + D 1 4 * D 2 2 * U * Ui * hf + D 1 4 * D 3 1 * P 5 * U * Ui * e * hf + D 1 4 * P 0 * U * Ui + D 1 4 * P 5 * P 5 * U * Ui * e + D 1 5 * D 1 5 * P 5 * U * Ui * e * hf + DD 1 2 2 * P 4 * U * Ui * hf - D 1 1 * D 2 2 * P 2 * U * Ui * e * hf - D 1 1 * P 0 * P 2 * U * Ui * e - D 1 1 * P 2 * U * Ui - D 1 2 * D 3 0 * U * Ui * hf - D 1 2 * P 1 * U * Ui - D 1 2 * P 2 * P 4 * U * Ui * e - D 1 3 * D 2 2 * P 4 * U * Ui * e * hf - D 1 3 * P 0 * P 4 * U * Ui * e - D 1 4 * D 1 4 * U * Ui * hf - D 1 4 * D 2 2 * P 5 * U * Ui * e * hf - D 1 4 * D 3 1 * U * Ui * hf - D 1 4 * P 0 * P 5 * U * Ui * e - D 1 4 * P 4 * P 4 * U * Ui * e - D 1 5 * D 1 5 * U * Ui * hf - D 1 5 * P 4 * P 5 * U * Ui * e - DD 1 1 4 * P 4 * U * Ui * hf - DD 1 1 5 * P 5 * U * Ui * hf - DD 1 3 0 * P 2 * U * Ui * hf - DD 1 3 1 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 1 2 * e + DD 1 2 5 * e * hf) * c.hU + (D 1 0 * D 2 2 * P 2 * U * Ui * e * hf + D 1 0 * D 3 1 * P 2 * U * Ui * e * hf + D 1 0 * P 2 * P 3 * U * Ui * e + D 1 1 * D 2 2 * P 4 * U * Ui * e * hf + D 1 1 * D 3 1 * P 4 * U * Ui * e * hf + D 1 1 * D 3 3 * P 2 * U * Ui * e * hf + D 1 1 * P 3 * P 4 * U * Ui * e + D 1 1 * P 4 * U * Ui + D 1 2 * D 1 4 * U * Ui * hf + D 1 2 * D 2 2 * P 5 * U * Ui * e * hf + D 1 2 * D 2 5 * P 2 * U * Ui * e * hf + D 1 2 * D 3 1 * P 5 * U * Ui * e * hf + D 1 2 * P 2 * P 2 * U * Ui * e + D 1 2 * P 3 * P 5 * U * Ui * e + D 1 3 * D 3 3 * P 4 * U * Ui * e * hf + D 1 4 * D 2 5 * P 4 * U * Ui * e * hf + D 1 4 * D 3 3 * P 5 * U * Ui * e * hf + D 1 4 * P 1 * U * Ui + D 1 4 * P 2 * P 4 * U * Ui * e + D 1 5 * D 2 5 * P 5 * U * Ui * e * hf + D 1 5 * P 2 * P 5 * U * Ui * e + DD 1 1 4 * P 2 * U * Ui * hf - D 1 0 * D 1 4 * P 2 * U * Ui * e * hf - D 1 0 * P 2 * P 5 * U * Ui * e - D 1 1 * D 1 4 * P 4 * U * Ui * e * hf - D 1 1 * P 1 * P 2 * U * Ui * e - D 1 1 * P 4 * P 5 * U * Ui * e - D 1 2 * D 1 4 * P 5 * U * Ui * e * hf - D 1 2 * D 2 2 * U * Ui * hf - D 1 2 * D 3 1 * U * Ui * hf - D 1 2 * P 3 * U * Ui - D 1 2 * P 5 * P 5 * U * Ui * e - D 1 3 * P 1 * P 4 * U * Ui * e - D 1 3 * P 2 * U * Ui - D 1 4 * D 3 3 * U * Ui * hf - D 1 4 * P 1 * P 5 * U * Ui * e - D 1 5 * D 2 5 * U * Ui * hf - DD 1 2 2 * P 2 * U * Ui * hf - DD 1 2 5 * P 5 * U * Ui * hf - DD 1 3 1 * P 2 * U * Ui * hf - DD 1 3 3 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 1 3 5 * e * hf) * c.hU + (2 * D 1 0 * P 2 * P 4 * U * Ui * e + 2 * D 1 1 * P 4 * P 4 * U * Ui * e + 2 * D 1 2 * P 4 * P 5 * U * Ui * e + D 1 0 * D 3 2 * P 2 * U * Ui * e + D 1 1 * D 3 2 * P 4 * U * Ui * e + D 1 1 * D 3 4 * P 2 * U * Ui * e + D 1 2 * D 1 5 * U * Ui * hf + D 1 2 * D 3 2 * P 5 * U * Ui * e + D 1 2 * D 3 5 * P 2 * U * Ui * e * hf + D 1 3 * D 3 4 * P 4 * U * Ui * e + D 1 4 * D 2 5 * U * Ui * hf + D 1 4 * D 3 4 * P 5 * U * Ui * e + D 1 4 * D 3 5 * P 4 * U * Ui * e * hf + D 1 5 * D 3 5 * P 5 * U * Ui * e * hf + DD 1 1 5 * P 2 * U * Ui * hf + DD 1 2 5 * P 4 * U * Ui * hf - 2 * D 1 1 * P 2 * P 2 * U * Ui * e - 2 * D 1 3 * P 2 * P 4 * U * Ui * e - 2 * D 1 4 * P 2 * P 5 * U * Ui * e - D 1 0 * D 1 5 * P 2 * U * Ui * e * hf - D 1 1 * D 1 5 * P 4 * U * Ui * e * hf - D 1 1 * D 2 5 * P 2 * U * Ui * e * hf - D 1 2 * D 1 5 * P 5 * U * Ui * e * hf - D 1 2 * D 3 2 * U * Ui - D 1 3 * D 2 5 * P 4 * U * Ui * e * hf - D 1 4 * D 2 5 * P 5 * U * Ui * e * hf - D 1 4 * D 3 4 * U * Ui - D 1 5 * D 3 5 * U * Ui * hf - DD 1 3 2 * P 2 * U * Ui - DD 1 3 4 * P 4 * U * Ui - DD 1 3 5 * P 5 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v200 [c : Ctx U Ui e hf] :
    dup hf PJ 2 0 0 0 = 0 ∧
    dup hf PJ 2 0 0 1 = 0 ∧
    dup hf PJ 2 0 0 2 = 0 ∧
    dup hf PJ 2 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU

@[frame_ein]
theorem dup_v211 [c : Ctx U Ui e hf] :
    dup hf PJ 2 1 1 0 = DD 2 0 0 * e * hf ∧
    dup hf PJ 2 1 1 1 = DD 2 1 0 * e * hf ∧
    dup hf PJ 2 1 1 2 = DD 2 2 0 * e * hf - D 2 2 * e ∧
    dup hf PJ 2 1 1 3 = D 2 1 * e + DD 2 3 0 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 2 0 0 * e * hf - D 2 0 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 2 0 * P 0 * U * Ui * e * hf + D 0 0 * D 2 1 * P 1 * U * Ui * e * hf + D 0 0 * D 2 2 * P 2 * U * Ui * e * hf + D 0 1 * D 2 1 * P 0 * U * Ui * e * hf + D 0 1 * D 2 3 * P 1 * U * Ui * e * hf + D 0 1 * D 2 4 * P 2 * U * Ui * e * hf + D 0 2 * D 2 2 * P 0 * U * Ui * e * hf + D 0 2 * D 2 4 * P 1 * U * Ui * e * hf + D 0 2 * D 2 5 * P 2 * U * Ui * e * hf + D 2 0 * P 0 * U * U1 * Ui * Ui * hf + D 2 1 * P 1 * U * U1 * Ui * Ui * hf + D 2 2 * P 2 * U * U1 * Ui * Ui * hf - D 0 0 * D 2 0 * U * Ui * hf - D 0 1 * D 2 1 * U * Ui * hf - D 0 2 * D 2 2 * U * Ui * hf - D 2 0 * P 0 * U1 * Ui * hf - D 2 1 * P 1 * U1 * Ui * hf - D 2 2 * P 2 * U1 * Ui * hf - DD 2 0 0 * P 0 * U * Ui * hf - DD 2 0 1 * P 1 * U * Ui * hf - DD 2 0 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 1 0 * e * hf) * c.hU + (2 * D 2 1 * P 0 * P 2 * U * Ui * e + 2 * D 2 3 * P 1 * P 2 * U * Ui * e + 2 * D 2 4 * P 2 * P 2 * U * Ui * e + D 1 0 * D 2 0 * P 0 * U * Ui * e * hf + D 1 0 * D 2 1 * P 1 * U * Ui * e * hf + D 1 0 * D 2 2 * P 2 * U * Ui * e * hf + D 1 1 * D 2 1 * P 0 * U * Ui * e + D 1 1 * D 2 3 * P 1 * U * Ui * e + D 1 1 * D 2 4 * P 2 * U * Ui * e + D 1 2 * D 2 2 * P 0 * U * Ui * e + D 1 2 * D 2 4 * P 1 * U * Ui * e + D 1 2 * D 2 5 * P 2 * U * Ui * e + D 2 0 * D 2 1 * U * Ui * hf + D 2 2 * D 3 0 * U * Ui * hf + DD 2 2 0 * P 1 * U * Ui * hf + DD 2 3 0 * P 2 * U * Ui * hf - 2 * D 2 2 * P 0 * P 1 * U * Ui * e - 2 * D 2 4 * P 1 * P 1 * U * Ui * e - 2 * D 2 5 * P 1 * P 2 * U * Ui * e - D 1 0 * D 2 0 * U * Ui * hf - D 1 1 * D 2 1 * U * Ui - D 1 2 * D 2 2 * U * Ui - D 2 0 * D 2 1 * P 0 * U * Ui * e * hf - D 2 0 * D 2 3 * P 1 * U * Ui * e * hf - D 2 0 * D 2 4 * P 2 * U * Ui * e * hf - D 2 2 * D 3 0 * P 0 * U * Ui * e * hf - D 2 4 * D 3 0 * P 1 * U * Ui * e * hf - D 2 5 * D 3 0 * P 2 * U * Ui * e * hf - DD 2 1 0 * P 0 * U * Ui * hf - DD 2 1 1 * P 1 * U * Ui - DD 2 1 2 * P 2 * U * Ui) * c.he
  · fr_calc dup using (DD 2 2 0 * e * hf - D 2 2 * e) * c.hU + (D 1 3 * D 2 1 * P 0 * U * Ui * e * hf + D 1 3 * D 2 3 * P 1 * U * Ui * e * hf + D 1 3 * D 2 4 * P 2 * U * Ui * e * hf + D 1 4 * D 2 2 * P 0 * U * Ui * e * hf + D 1 4 * D 2 4 * P 1 * U * Ui * e * hf + D 1 4 * D 2 5 * P 2 * U * Ui * e * hf + D 2 0 * D 2 0 * P 0 * U * Ui * e * hf + D 2 0 * D 2 1 * P 1 * U * Ui * e * hf + D 2 0 * D 2 2 * P 2 * U * Ui * e * hf + D 2 1 * P 0 * P 4 * U * Ui * e + D 2 2 * D 2 2 * P 0 * U * Ui * e * hf + D 2 2 * D 2 4 * P 1 * U * Ui * e * hf + D 2 2 * D 2 5 * P 2 * U * Ui * e * hf + D 2 2 * D 3 1 * U * Ui * hf + D 2 2 * P 0 * P 0 * U * Ui * e + D 2 2 * P 3 * U * Ui + D 2 3 * P 1 * P 4 * U * Ui * e + D 2 3 * P 2 * U * Ui + D 2 4 * P 0 * P 1 * U * Ui * e + D 2 4 * P 2 * P 4 * U * Ui * e + D 2 5 * P 0 * P 2 * U * Ui * e + DD 2 3 1 * P 2 * U * Ui * hf - D 1 3 * D 2 1 * U * Ui * hf - D 1 4 * D 2 2 * U * Ui * hf - D 2 0 * D 2 0 * U * Ui * hf - D 2 0 * P 0 * P 2 * U * Ui * e - D 2 1 * P 1 * P 2 * U * Ui * e - D 2 1 * P 4 * U * Ui - D 2 2 * D 2 2 * U * Ui * hf - D 2 2 * D 3 1 * P 0 * U * Ui * e * hf - D 2 2 * P 0 * P 3 * U * Ui * e - D 2 2 * P 2 * P 2 * U * Ui * e - D 2 4 * D 3 1 * P 1 * U * Ui * e * hf - D 2 4 * P 1 * P 3 * U * Ui * e - D 2 4 * P 1 * U * Ui - D 2 5 * D 3 1 * P 2 * U * Ui * e * hf - D 2 5 * P 2 * P 3 * U * Ui * e - DD 2 1 3 * P 1 * U * Ui * hf - DD 2 1 4 * P 2 * U * Ui * hf - DD 2 2 0 * P 0 * U * Ui * hf - DD 2 2 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (D 2 1 * e + DD 2 3 0 * e * hf) * c.hU + (D 1 4 * D 2 1 * P 0 * U * Ui * e * hf + D 1 4 * D 2 3 * P 1 * U * Ui * e * hf + D 1 4 * D 2 4 * P 2 * U * Ui * e * hf + D 1 5 * D 2 2 * P 0 * U * Ui * e * hf + D 1 5 * D 2 4 * P 1 * U * Ui * e * hf + D 1 5 * D 2 5 * P 2 * U * Ui * e * hf + D 2 0 * D 3 0 * P 0 * U * Ui * e * hf + D 2 0 * P 0 * P 1 * U * Ui * e + D 2 1 * D 2 2 * U * Ui * hf + D 2 1 * D 3 0 * P 1 * U * Ui * e * hf + D 2 1 * D 3 1 * P 0 * U * Ui * e * hf + D 2 1 * P 0 * P 5 * U * Ui * e + D 2 1 * P 1 * P 1 * U * Ui * e + D 2 2 * D 3 0 * P 2 * U * Ui * e * hf + D 2 2 * P 1 * P 2 * U * Ui * e + D 2 2 * P 4 * U * Ui + D 2 3 * D 3 1 * P 1 * U * Ui * e * hf + D 2 3 * P 1 * P 5 * U * Ui * e + D 2 4 * D 3 1 * P 2 * U * Ui * e * hf + D 2 4 * P 2 * P 5 * U * Ui * e + D 2 4 * P 2 * U * Ui + DD 2 2 2 * P 1 * U * Ui * hf - D 1 4 * D 2 1 * U * Ui * hf - D 1 5 * D 2 2 * U * Ui * hf - D 2 0 * D 3 0 * U * Ui * hf - D 2 1 * D 2 2 * P 0 * U * Ui * e * hf - D 2 1 * D 3 1 * U * Ui * hf - D 2 1 * P 0 * P 0 * U * Ui * e - D 2 1 * P 5 * U * Ui - D 2 2 * D 2 3 * P 1 * U * Ui * e * hf - D 2 2 * D 2 4 * P 2 * U * Ui * e * hf - D 2 2 * P 0 * P 4 * U * Ui * e - D 2 3 * P 0 * P 1 * U * Ui * e - D 2 4 * P 0 * P 2 * U * Ui * e - D 2 4 * P 1 * P 4 * U * Ui * e - D 2 5 * P 1 * U * Ui - D 2 5 * P 2 * P 4 * U * Ui * e - DD 2 1 4 * P 1 * U * Ui * hf - DD 2 1 5 * P 2 * U * Ui * hf - DD 2 3 0 * P 0 * U * Ui * hf - DD 2 3 1 * P 1 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v220 [c : Ctx U Ui e hf] :
    dup hf PJ 2 2 0 0 = 0 ∧
    dup hf PJ 2 2 0 1 = DD 2 0 1 * e * hf ∧
    dup hf PJ 2 2 0 2 = DD 2 0 3 * e * hf ∧
    dup hf PJ 2 2 0 3 = DD 2 0 4 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (DD 2 0 1 * e * hf - D 2 1 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 2 0 * P 1 * U * Ui * e * hf + D 0 0 * D 2 1 * P 3 * U * Ui * e * hf + D 0 0 * D 2 2 * P 4 * U * Ui * e * hf + D 0 1 * D 2 1 * P 1 * U * Ui * e * hf + D 0 1 * D 2 3 * P 3 * U * Ui * e * hf + D 0 1 * D 2 4 * P 4 * U * Ui * e * hf + D 0 2 * D 2 2 * P 1 * U * Ui * e * hf + D 0 2 * D 2 4 * P 3 * U * Ui * e * hf + D 0 2 * D 2 5 * P 4 * U * Ui * e * hf + D 2 0 * P 1 * U * U1 * Ui * Ui * hf + D 2 1 * P 3 * U * U1 * Ui * Ui * hf + D 2 2 * P 4 * U * U1 * Ui * Ui * hf - D 0 0 * D 2 1 * U * Ui * hf - D 0 1 * D 2 3 * U * Ui * hf - D 0 2 * D 2 4 * U * Ui * hf - D 2 0 * P 1 * U1 * Ui * hf - D 2 1 * P 3 * U1 * Ui * hf - D 2 2 * P 4 * U1 * Ui * hf - DD 2 0 0 * P 1 * U * Ui * hf - DD 2 0 1 * P 3 * U * Ui * hf - DD 2 0 2 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 0 3 * e * hf - D 2 3 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 2 0 * P 1 * U * Ui * e * hf + D 0 1 * D 2 1 * P 3 * U * Ui * e * hf + D 0 1 * D 2 2 * P 4 * U * Ui * e * hf + D 0 3 * D 2 1 * P 1 * U * Ui * e * hf + D 0 3 * D 2 3 * P 3 * U * Ui * e * hf + D 0 3 * D 2 4 * P 4 * U * Ui * e * hf + D 0 4 * D 2 2 * P 1 * U * Ui * e * hf + D 0 4 * D 2 4 * P 3 * U * Ui * e * hf + D 0 4 * D 2 5 * P 4 * U * Ui * e * hf + D 2 1 * P 1 * U * U1 * Ui * Ui * hf + D 2 3 * P 3 * U * U1 * Ui * Ui * hf + D 2 4 * P 4 * U * U1 * Ui * Ui * hf - D 0 1 * D 2 1 * U * Ui * hf - D 0 3 * D 2 3 * U * Ui * hf - D 0 4 * D 2 4 * U * Ui * hf - D 2 1 * P 1 * U1 * Ui * hf - D 2 3 * P 3 * U1 * Ui * hf - D 2 4 * P 4 * U1 * Ui * hf - DD 2 0 1 * P 1 * U * Ui * hf - DD 2 0 3 * P 3 * U * Ui * hf - DD 2 0 4 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 0 4 * e * hf - D 2 4 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 2 0 * P 1 * U * Ui * e * hf + D 0 2 * D 2 1 * P 3 * U * Ui * e * hf + D 0 2 * D 2 2 * P 4 * U * Ui * e * hf + D 0 4 * D 2 1 * P 1 * U * Ui * e * hf + D 0 4 * D 2 3 * P 3 * U * Ui * e * hf + D 0 4 * D 2 4 * P 4 * U * Ui * e * hf + D 0 5 * D 2 2 * P 1 * U * Ui * e * hf + D 0 5 * D 2 4 * P 3 * U * Ui * e * hf + D 0 5 * D 2 5 * P 4 * U * Ui * e * hf + D 2 2 * P 1 * U * U1 * Ui * Ui * hf + D 2 4 * P 3 * U * U1 * Ui * Ui * hf + D 2 5 * P 4 * U * U1 * Ui * Ui * hf - D 0 2 * D 2 1 * U * Ui * hf - D 0 4 * D 2 3 * U * Ui * hf - D 0 5 * D 2 4 * U * Ui * hf - D 2 2 * P 1 * U1 * Ui * hf - D 2 4 * P 3 * U1 * Ui * hf - D 2 5 * P 4 * U1 * Ui * hf - DD 2 0 2 * P 1 * U * Ui * hf - DD 2 0 4 * P 3 * U * Ui * hf - DD 2 0 5 * P 4 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v221 [c : Ctx U Ui e hf] :
    dup hf PJ 2 2 1 0 = DD 2 0 1 * e * hf ∧
    dup hf PJ 2 2 1 1 = 2 * D 2 2 * e + DD 2 1 1 * e - DD 2 2 0 * e * hf ∧
    dup hf PJ 2 2 1 2 = D 2 4 * e + DD 2 1 3 * e * hf ∧
    dup hf PJ 2 2 1 3 = D 2 5 * e + DD 2 1 4 * e * hf + DD 2 3 1 * e * hf - D 2 0 * e - DD 2 2 2 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 2 0 1 * e * hf - D 2 1 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 2 0 * P 1 * U * Ui * e * hf + D 0 0 * D 2 1 * P 3 * U * Ui * e * hf + D 0 0 * D 2 2 * P 4 * U * Ui * e * hf + D 0 1 * D 2 1 * P 1 * U * Ui * e * hf + D 0 1 * D 2 3 * P 3 * U * Ui * e * hf + D 0 1 * D 2 4 * P 4 * U * Ui * e * hf + D 0 2 * D 2 2 * P 1 * U * Ui * e * hf + D 0 2 * D 2 4 * P 3 * U * Ui * e * hf + D 0 2 * D 2 5 * P 4 * U * Ui * e * hf + D 2 0 * P 1 * U * U1 * Ui * Ui * hf + D 2 1 * P 3 * U * U1 * Ui * Ui * hf + D 2 2 * P 4 * U * U1 * Ui * Ui * hf - D 0 0 * D 2 1 * U * Ui * hf - D 0 1 * D 2 3 * U * Ui * hf - D 0 2 * D 2 4 * U * Ui * hf - D 2 0 * P 1 * U1 * Ui * hf - D 2 1 * P 3 * U1 * Ui * hf - D 2 2 * P 4 * U1 * Ui * hf - DD 2 0 0 * P 1 * U * Ui * hf - DD 2 0 1 * P 3 * U * Ui * hf - DD 2 0 2 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (2 * D 2 2 * e + DD 2 1 1 * e - DD 2 2 0 * e * hf) * c.hU + (2 * D 2 1 * P 1 * P 2 * U * Ui * e + 2 * D 2 1 * P 4 * U * Ui + 2 * D 2 3 * P 2 * P 3 * U * Ui * e + 2 * D 2 4 * P 1 * U * Ui + 2 * D 2 4 * P 2 * P 4 * U * Ui * e + D 1 0 * D 2 0 * P 1 * U * Ui * e * hf + D 1 0 * D 2 1 * P 3 * U * Ui * e * hf + D 1 0 * D 2 2 * P 4 * U * Ui * e * hf + D 1 1 * D 2 1 * P 1 * U * Ui * e + D 1 1 * D 2 3 * P 3 * U * Ui * e + D 1 1 * D 2 4 * P 4 * U * Ui * e + D 1 2 * D 2 2 * P 1 * U * Ui * e + D 1 2 * D 2 4 * P 3 * U * Ui * e + D 1 2 * D 2 5 * P 4 * U * Ui * e + D 2 0 * D 2 3 * U * Ui * hf + D 2 4 * D 3 0 * U * Ui * hf + DD 2 2 0 * P 3 * U * Ui * hf + DD 2 3 0 * P 4 * U * Ui * hf - 2 * D 2 2 * P 1 * P 1 * U * Ui * e - 2 * D 2 2 * P 3 * U * Ui - 2 * D 2 3 * P 2 * U * Ui - 2 * D 2 4 * P 1 * P 3 * U * Ui * e - 2 * D 2 5 * P 1 * P 4 * U * Ui * e - D 1 0 * D 2 1 * U * Ui * hf - D 1 1 * D 2 3 * U * Ui - D 1 2 * D 2 4 * U * Ui - D 2 0 * D 2 1 * P 1 * U * Ui * e * hf - D 2 0 * D 2 3 * P 3 * U * Ui * e * hf - D 2 0 * D 2 4 * P 4 * U * Ui * e * hf - D 2 2 * D 3 0 * P 1 * U * Ui * e * hf - D 2 4 * D 3 0 * P 3 * U * Ui * e * hf - D 2 5 * D 3 0 * P 4 * U * Ui * e * hf - DD 2 1 0 * P 1 * U * Ui * hf - DD 2 1 1 * P 3 * U * Ui - DD 2 1 2 * P 4 * U * Ui) * c.he
  · fr_calc dup using (D 2 4 * e + DD 2 1 3 * e * hf) * c.hU + (D 1 3 * D 2 1 * P 1 * U * Ui * e * hf + D 1 3 * D 2 3 * P 3 * U * Ui * e * hf + D 1 3 * D 2 4 * P 4 * U * Ui * e * hf + D 1 4 * D 2 2 * P 1 * U * Ui * e * hf + D 1 4 * D 2 4 * P 3 * U * Ui * e * hf + D 1 4 * D 2 5 * P 4 * U * Ui * e * hf + D 2 0 * D 2 0 * P 1 * U * Ui * e * hf + D 2 0 * D 2 1 * P 3 * U * Ui * e * hf + D 2 0 * D 2 2 * P 4 * U * Ui * e * hf + D 2 1 * P 1 * P 4 * U * Ui * e + D 2 1 * P 2 * U * Ui + D 2 2 * D 2 2 * P 1 * U * Ui * e * hf + D 2 2 * D 2 4 * P 3 * U * Ui * e * hf + D 2 2 * D 2 5 * P 4 * U * Ui * e * hf + D 2 2 * P 0 * P 1 * U * Ui * e + D 2 2 * P 1 * U * Ui + D 2 3 * P 3 * P 4 * U * Ui * e + D 2 4 * D 3 1 * U * Ui * hf + D 2 4 * P 0 * P 3 * U * Ui * e + D 2 4 * P 4 * P 4 * U * Ui * e + D 2 5 * P 0 * P 4 * U * Ui * e + DD 2 3 1 * P 4 * U * Ui * hf - D 1 3 * D 2 3 * U * Ui * hf - D 1 4 * D 2 4 * U * Ui * hf - D 2 0 * D 2 1 * U * Ui * hf - D 2 0 * P 1 * P 2 * U * Ui * e - D 2 0 * P 4 * U * Ui - D 2 1 * P 2 * P 3 * U * Ui * e - D 2 2 * D 2 4 * U * Ui * hf - D 2 2 * D 3 1 * P 1 * U * Ui * e * hf - D 2 2 * P 1 * P 3 * U * Ui * e - D 2 2 * P 2 * P 4 * U * Ui * e - D 2 4 * D 3 1 * P 3 * U * Ui * e * hf - D 2 4 * P 0 * U * Ui - D 2 4 * P 3 * P 3 * U * Ui * e - D 2 5 * D 3 1 * P 4 * U * Ui * e * hf - D 2 5 * P 3 * P 4 * U * Ui * e - DD 2 1 3 * P 3 * U * Ui * hf - DD 2 1 4 * P 4 * U * Ui * hf - DD 2 2 0 * P 1 * U * Ui * hf - DD 2 2 2 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 2 5 * e + DD 2 1 4 * e * hf + DD 2 3 1 * e * hf - D 2 0 * e - DD 2 2 2 * e * hf) * c.hU + (2 * D 2 4 * P 4 * U * Ui + D 1 4 * D 2 1 * P 1 * U * Ui * e * hf + D 1 4 * D 2 3 * P 3 * U * Ui * e * hf + D 1 4 * D 2 4 * P 4 * U * Ui * e * hf + D 1 5 * D 2 2 * P 1 * U * Ui * e * hf + D 1 5 * D 2 4 * P 3 * U * Ui * e * hf + D 1 5 * D 2 5 * P 4 * U * Ui * e * hf + D 2 0 * D 3 0 * P 1 * U * Ui * e * hf + D 2 0 * P 1 * P 1 * U * Ui * e + D 2 0 * P 3 * U * Ui + D 2 1 * D 3 0 * P 3 * U * Ui * e * hf + D 2 1 * D 3 1 * P 1 * U * Ui * e * hf + D 2 1 * P 1 * P 3 * U * Ui * e + D 2 1 * P 1 * P 5 * U * Ui * e + D 2 2 * D 2 3 * U * Ui * hf + D 2 2 * D 3 0 * P 4 * U * Ui * e * hf + D 2 3 * D 3 1 * P 3 * U * Ui * e * hf + D 2 3 * P 0 * U * Ui + D 2 3 * P 3 * P 5 * U * Ui * e + D 2 4 * D 3 1 * P 4 * U * Ui * e * hf + D 2 4 * P 4 * P 5 * U * Ui * e + DD 2 2 2 * P 3 * U * Ui * hf - 2 * D 2 1 * P 1 * U * Ui - D 1 4 * D 2 3 * U * Ui * hf - D 1 5 * D 2 4 * U * Ui * hf - D 2 1 * D 2 2 * P 1 * U * Ui * e * hf - D 2 1 * D 3 0 * U * Ui * hf - D 2 1 * P 0 * P 1 * U * Ui * e - D 2 2 * D 2 3 * P 3 * U * Ui * e * hf - D 2 2 * D 2 4 * P 4 * U * Ui * e * hf - D 2 3 * D 3 1 * U * Ui * hf - D 2 3 * P 0 * P 3 * U * Ui * e - D 2 3 * P 5 * U * Ui - D 2 4 * P 0 * P 4 * U * Ui * e - D 2 4 * P 3 * P 4 * U * Ui * e - D 2 5 * P 3 * U * Ui - D 2 5 * P 4 * P 4 * U * Ui * e - DD 2 1 4 * P 3 * U * Ui * hf - DD 2 1 5 * P 4 * U * Ui * hf - DD 2 3 0 * P 1 * U * Ui * hf - DD 2 3 1 * P 3 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v222 [c : Ctx U Ui e hf] :
    dup hf PJ 2 2 2 0 = DD 2 0 3 * e * hf ∧
    dup hf PJ 2 2 2 1 = D 2 4 * e + DD 2 1 3 * e * hf ∧
    dup hf PJ 2 2 2 2 = DD 2 2 3 * e * hf ∧
    dup hf PJ 2 2 2 3 = DD 2 3 3 * e * hf - D 2 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 2 0 3 * e * hf - D 2 3 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 2 0 * P 1 * U * Ui * e * hf + D 0 1 * D 2 1 * P 3 * U * Ui * e * hf + D 0 1 * D 2 2 * P 4 * U * Ui * e * hf + D 0 3 * D 2 1 * P 1 * U * Ui * e * hf + D 0 3 * D 2 3 * P 3 * U * Ui * e * hf + D 0 3 * D 2 4 * P 4 * U * Ui * e * hf + D 0 4 * D 2 2 * P 1 * U * Ui * e * hf + D 0 4 * D 2 4 * P 3 * U * Ui * e * hf + D 0 4 * D 2 5 * P 4 * U * Ui * e * hf + D 2 1 * P 1 * U * U1 * Ui * Ui * hf + D 2 3 * P 3 * U * U1 * Ui * Ui * hf + D 2 4 * P 4 * U * U1 * Ui * Ui * hf - D 0 1 * D 2 1 * U * Ui * hf - D 0 3 * D 2 3 * U * Ui * hf - D 0 4 * D 2 4 * U * Ui * hf - D 2 1 * P 1 * U1 * Ui * hf - D 2 3 * P 3 * U1 * Ui * hf - D 2 4 * P 4 * U1 * Ui * hf - DD 2 0 1 * P 1 * U * Ui * hf - DD 2 0 3 * P 3 * U * Ui * hf - DD 2 0 4 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 2 4 * e + DD 2 1 3 * e * hf) * c.hU + (D 1 3 * D 2 1 * P 1 * U * Ui * e * hf + D 1 3 * D 2 3 * P 3 * U * Ui * e * hf + D 1 3 * D 2 4 * P 4 * U * Ui * e * hf + D 1 4 * D 2 2 * P 1 * U * Ui * e * hf + D 1 4 * D 2 4 * P 3 * U * Ui * e * hf + D 1 4 * D 2 5 * P 4 * U * Ui * e * hf + D 2 0 * D 2 0 * P 1 * U * Ui * e * hf + D 2 0 * D 2 1 * P 3 * U * Ui * e * hf + D 2 0 * D 2 2 * P 4 * U * Ui * e * hf + D 2 1 * P 1 * P 4 * U * Ui * e + D 2 1 * P 2 * U * Ui + D 2 2 * D 2 2 * P 1 * U * Ui * e * hf + D 2 2 * D 2 4 * P 3 * U * Ui * e * hf + D 2 2 * D 2 5 * P 4 * U * Ui * e * hf + D 2 2 * P 0 * P 1 * U * Ui * e + D 2 2 * P 1 * U * Ui + D 2 3 * P 3 * P 4 * U * Ui * e + D 2 4 * D 3 1 * U * Ui * hf + D 2 4 * P 0 * P 3 * U * Ui * e + D 2 4 * P 4 * P 4 * U * Ui * e + D 2 5 * P 0 * P 4 * U * Ui * e + DD 2 3 1 * P 4 * U * Ui * hf - D 1 3 * D 2 3 * U * Ui * hf - D 1 4 * D 2 4 * U * Ui * hf - D 2 0 * D 2 1 * U * Ui * hf - D 2 0 * P 1 * P 2 * U * Ui * e - D 2 0 * P 4 * U * Ui - D 2 1 * P 2 * P 3 * U * Ui * e - D 2 2 * D 2 4 * U * Ui * hf - D 2 2 * D 3 1 * P 1 * U * Ui * e * hf - D 2 2 * P 1 * P 3 * U * Ui * e - D 2 2 * P 2 * P 4 * U * Ui * e - D 2 4 * D 3 1 * P 3 * U * Ui * e * hf - D 2 4 * P 0 * U * Ui - D 2 4 * P 3 * P 3 * U * Ui * e - D 2 5 * D 3 1 * P 4 * U * Ui * e * hf - D 2 5 * P 3 * P 4 * U * Ui * e - DD 2 1 3 * P 3 * U * Ui * hf - DD 2 1 4 * P 4 * U * Ui * hf - DD 2 2 0 * P 1 * U * Ui * hf - DD 2 2 2 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 2 3 * e * hf) * c.hU + (2 * D 2 2 * P 1 * P 1 * U * Ui * e + 2 * D 2 4 * P 1 * P 3 * U * Ui * e + 2 * D 2 5 * P 1 * P 4 * U * Ui * e + D 1 3 * D 2 1 * U * Ui * hf + D 2 0 * D 2 1 * P 1 * U * Ui * e + D 2 1 * D 2 1 * P 3 * U * Ui * e + D 2 1 * D 2 2 * P 4 * U * Ui * e + D 2 1 * D 2 3 * P 1 * U * Ui * e * hf + D 2 2 * D 2 4 * P 1 * U * Ui * e + D 2 3 * D 2 3 * P 3 * U * Ui * e * hf + D 2 3 * D 2 4 * P 4 * U * Ui * e * hf + D 2 4 * D 2 4 * P 3 * U * Ui * e + D 2 4 * D 2 5 * P 4 * U * Ui * e + D 2 4 * D 3 3 * U * Ui * hf + DD 2 1 3 * P 1 * U * Ui * hf + DD 2 3 3 * P 4 * U * Ui * hf - 2 * D 2 0 * P 1 * P 4 * U * Ui * e - 2 * D 2 1 * P 3 * P 4 * U * Ui * e - 2 * D 2 2 * P 4 * P 4 * U * Ui * e - D 1 3 * D 2 0 * P 1 * U * Ui * e * hf - D 1 3 * D 2 1 * P 3 * U * Ui * e * hf - D 1 3 * D 2 2 * P 4 * U * Ui * e * hf - D 2 1 * D 2 1 * U * Ui - D 2 2 * D 3 3 * P 1 * U * Ui * e * hf - D 2 3 * D 2 3 * U * Ui * hf - D 2 4 * D 2 4 * U * Ui - D 2 4 * D 3 3 * P 3 * U * Ui * e * hf - D 2 5 * D 3 3 * P 4 * U * Ui * e * hf - DD 2 2 1 * P 1 * U * Ui - DD 2 2 3 * P 3 * U * Ui * hf - DD 2 2 4 * P 4 * U * Ui) * c.he
  · fr_calc dup using (DD 2 3 3 * e * hf - D 2 1 * e) * c.hU + (D 1 4 * D 2 1 * U * Ui * hf + D 2 0 * D 2 2 * P 1 * U * Ui * e * hf + D 2 0 * D 3 1 * P 1 * U * Ui * e * hf + D 2 0 * P 1 * P 3 * U * Ui * e + D 2 1 * D 2 2 * P 3 * U * Ui * e * hf + D 2 1 * D 3 1 * P 3 * U * Ui * e * hf + D 2 1 * D 3 3 * P 1 * U * Ui * e * hf + D 2 1 * P 3 * P 3 * U * Ui * e + D 2 1 * P 5 * U * Ui + D 2 2 * D 2 2 * P 4 * U * Ui * e * hf + D 2 2 * D 2 5 * P 1 * U * Ui * e * hf + D 2 2 * D 3 1 * P 4 * U * Ui * e * hf + D 2 2 * P 1 * P 2 * U * Ui * e + D 2 2 * P 3 * P 4 * U * Ui * e + D 2 3 * D 3 3 * P 3 * U * Ui * e * hf + D 2 4 * D 2 5 * P 3 * U * Ui * e * hf + D 2 4 * D 3 3 * P 4 * U * Ui * e * hf + D 2 4 * P 2 * P 3 * U * Ui * e + D 2 5 * D 2 5 * P 4 * U * Ui * e * hf + D 2 5 * P 1 * U * Ui + D 2 5 * P 2 * P 4 * U * Ui * e + DD 2 1 4 * P 1 * U * Ui * hf - D 1 4 * D 2 0 * P 1 * U * Ui * e * hf - D 1 4 * D 2 1 * P 3 * U * Ui * e * hf - D 1 4 * D 2 2 * P 4 * U * Ui * e * hf - D 2 0 * P 1 * P 5 * U * Ui * e - D 2 1 * D 2 2 * U * Ui * hf - D 2 1 * D 3 1 * U * Ui * hf - D 2 1 * P 1 * P 1 * U * Ui * e - D 2 1 * P 3 * P 5 * U * Ui * e - D 2 2 * P 4 * P 5 * U * Ui * e - D 2 2 * P 4 * U * Ui - D 2 3 * D 3 3 * U * Ui * hf - D 2 3 * P 1 * P 3 * U * Ui * e - D 2 4 * D 2 5 * U * Ui * hf - D 2 4 * P 1 * P 4 * U * Ui * e - D 2 4 * P 2 * U * Ui - DD 2 2 2 * P 1 * U * Ui * hf - DD 2 2 5 * P 4 * U * Ui * hf - DD 2 3 1 * P 1 * U * Ui * hf - DD 2 3 3 * P 3 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v223 [c : Ctx U Ui e hf] :
    dup hf PJ 2 2 3 0 = DD 2 0 4 * e * hf ∧
    dup hf PJ 2 2 3 1 = D 2 5 * e + DD 2 1 4 * e * hf + DD 2 3 1 * e * hf - D 2 0 * e - DD 2 2 2 * e * hf ∧
    dup hf PJ 2 2 3 2 = DD 2 3 3 * e * hf - D 2 1 * e ∧
    dup hf PJ 2 2 3 3 = DD 2 3 4 * e - 2 * D 2 2 * e - DD 2 2 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 2 0 4 * e * hf - D 2 4 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 2 0 * P 1 * U * Ui * e * hf + D 0 2 * D 2 1 * P 3 * U * Ui * e * hf + D 0 2 * D 2 2 * P 4 * U * Ui * e * hf + D 0 4 * D 2 1 * P 1 * U * Ui * e * hf + D 0 4 * D 2 3 * P 3 * U * Ui * e * hf + D 0 4 * D 2 4 * P 4 * U * Ui * e * hf + D 0 5 * D 2 2 * P 1 * U * Ui * e * hf + D 0 5 * D 2 4 * P 3 * U * Ui * e * hf + D 0 5 * D 2 5 * P 4 * U * Ui * e * hf + D 2 2 * P 1 * U * U1 * Ui * Ui * hf + D 2 4 * P 3 * U * U1 * Ui * Ui * hf + D 2 5 * P 4 * U * U1 * Ui * Ui * hf - D 0 2 * D 2 1 * U * Ui * hf - D 0 4 * D 2 3 * U * Ui * hf - D 0 5 * D 2 4 * U * Ui * hf - D 2 2 * P 1 * U1 * Ui * hf - D 2 4 * P 3 * U1 * Ui * hf - D 2 5 * P 4 * U1 * Ui * hf - DD 2 0 2 * P 1 * U * Ui * hf - DD 2 0 4 * P 3 * U * Ui * hf - DD 2 0 5 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 2 5 * e + DD 2 1 4 * e * hf + DD 2 3 1 * e * hf - D 2 0 * e - DD 2 2 2 * e * hf) * c.hU + (2 * D 2 4 * P 4 * U * Ui + D 1 4 * D 2 1 * P 1 * U * Ui * e * hf + D 1 4 * D 2 3 * P 3 * U * Ui * e * hf + D 1 4 * D 2 4 * P 4 * U * Ui * e * hf + D 1 5 * D 2 2 * P 1 * U * Ui * e * hf + D 1 5 * D 2 4 * P 3 * U * Ui * e * hf + D 1 5 * D 2 5 * P 4 * U * Ui * e * hf + D 2 0 * D 3 0 * P 1 * U * Ui * e * hf + D 2 0 * P 1 * P 1 * U * Ui * e + D 2 0 * P 3 * U * Ui + D 2 1 * D 3 0 * P 3 * U * Ui * e * hf + D 2 1 * D 3 1 * P 1 * U * Ui * e * hf + D 2 1 * P 1 * P 3 * U * Ui * e + D 2 1 * P 1 * P 5 * U * Ui * e + D 2 2 * D 2 3 * U * Ui * hf + D 2 2 * D 3 0 * P 4 * U * Ui * e * hf + D 2 3 * D 3 1 * P 3 * U * Ui * e * hf + D 2 3 * P 0 * U * Ui + D 2 3 * P 3 * P 5 * U * Ui * e + D 2 4 * D 3 1 * P 4 * U * Ui * e * hf + D 2 4 * P 4 * P 5 * U * Ui * e + DD 2 2 2 * P 3 * U * Ui * hf - 2 * D 2 1 * P 1 * U * Ui - D 1 4 * D 2 3 * U * Ui * hf - D 1 5 * D 2 4 * U * Ui * hf - D 2 1 * D 2 2 * P 1 * U * Ui * e * hf - D 2 1 * D 3 0 * U * Ui * hf - D 2 1 * P 0 * P 1 * U * Ui * e - D 2 2 * D 2 3 * P 3 * U * Ui * e * hf - D 2 2 * D 2 4 * P 4 * U * Ui * e * hf - D 2 3 * D 3 1 * U * Ui * hf - D 2 3 * P 0 * P 3 * U * Ui * e - D 2 3 * P 5 * U * Ui - D 2 4 * P 0 * P 4 * U * Ui * e - D 2 4 * P 3 * P 4 * U * Ui * e - D 2 5 * P 3 * U * Ui - D 2 5 * P 4 * P 4 * U * Ui * e - DD 2 1 4 * P 3 * U * Ui * hf - DD 2 1 5 * P 4 * U * Ui * hf - DD 2 3 0 * P 1 * U * Ui * hf - DD 2 3 1 * P 3 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 3 3 * e * hf - D 2 1 * e) * c.hU + (D 1 4 * D 2 1 * U * Ui * hf + D 2 0 * D 2 2 * P 1 * U * Ui * e * hf + D 2 0 * D 3 1 * P 1 * U * Ui * e * hf + D 2 0 * P 1 * P 3 * U * Ui * e + D 2 1 * D 2 2 * P 3 * U * Ui * e * hf + D 2 1 * D 3 1 * P 3 * U * Ui * e * hf + D 2 1 * D 3 3 * P 1 * U * Ui * e * hf + D 2 1 * P 3 * P 3 * U * Ui * e + D 2 1 * P 5 * U * Ui + D 2 2 * D 2 2 * P 4 * U * Ui * e * hf + D 2 2 * D 2 5 * P 1 * U * Ui * e * hf + D 2 2 * D 3 1 * P 4 * U * Ui * e * hf + D 2 2 * P 1 * P 2 * U * Ui * e + D 2 2 * P 3 * P 4 * U * Ui * e + D 2 3 * D 3 3 * P 3 * U * Ui * e * hf + D 2 4 * D 2 5 * P 3 * U * Ui * e * hf + D 2 4 * D 3 3 * P 4 * U * Ui * e * hf + D 2 4 * P 2 * P 3 * U * Ui * e + D 2 5 * D 2 5 * P 4 * U * Ui * e * hf + D 2 5 * P 1 * U * Ui + D 2 5 * P 2 * P 4 * U * Ui * e + DD 2 1 4 * P 1 * U * Ui * hf - D 1 4 * D 2 0 * P 1 * U * Ui * e * hf - D 1 4 * D 2 1 * P 3 * U * Ui * e * hf - D 1 4 * D 2 2 * P 4 * U * Ui * e * hf - D 2 0 * P 1 * P 5 * U * Ui * e - D 2 1 * D 2 2 * U * Ui * hf - D 2 1 * D 3 1 * U * Ui * hf - D 2 1 * P 1 * P 1 * U * Ui * e - D 2 1 * P 3 * P 5 * U * Ui * e - D 2 2 * P 4 * P 5 * U * Ui * e - D 2 2 * P 4 * U * Ui - D 2 3 * D 3 3 * U * Ui * hf - D 2 3 * P 1 * P 3 * U * Ui * e - D 2 4 * D 2 5 * U * Ui * hf - D 2 4 * P 1 * P 4 * U * Ui * e - D 2 4 * P 2 * U * Ui - DD 2 2 2 * P 1 * U * Ui * hf - DD 2 2 5 * P 4 * U * Ui * hf - DD 2 3 1 * P 1 * U * Ui * hf - DD 2 3 3 * P 3 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 3 4 * e - 2 * D 2 2 * e - DD 2 2 5 * e * hf) * c.hU + (2 * D 2 0 * P 1 * P 4 * U * Ui * e + 2 * D 2 1 * P 3 * P 4 * U * Ui * e + 2 * D 2 2 * P 3 * U * Ui + 2 * D 2 2 * P 4 * P 4 * U * Ui * e + 2 * D 2 3 * P 2 * U * Ui + D 1 5 * D 2 1 * U * Ui * hf + D 2 0 * D 3 2 * P 1 * U * Ui * e + D 2 1 * D 3 2 * P 3 * U * Ui * e + D 2 1 * D 3 4 * P 1 * U * Ui * e + D 2 2 * D 3 2 * P 4 * U * Ui * e + D 2 2 * D 3 5 * P 1 * U * Ui * e * hf + D 2 3 * D 2 5 * U * Ui * hf + D 2 3 * D 3 4 * P 3 * U * Ui * e + D 2 4 * D 3 4 * P 4 * U * Ui * e + D 2 4 * D 3 5 * P 3 * U * Ui * e * hf + D 2 5 * D 3 5 * P 4 * U * Ui * e * hf + DD 2 1 5 * P 1 * U * Ui * hf + DD 2 2 5 * P 3 * U * Ui * hf - 2 * D 2 1 * P 1 * P 2 * U * Ui * e - 2 * D 2 1 * P 4 * U * Ui - 2 * D 2 3 * P 2 * P 3 * U * Ui * e - 2 * D 2 4 * P 1 * U * Ui - 2 * D 2 4 * P 2 * P 4 * U * Ui * e - D 1 5 * D 2 0 * P 1 * U * Ui * e * hf - D 1 5 * D 2 1 * P 3 * U * Ui * e * hf - D 1 5 * D 2 2 * P 4 * U * Ui * e * hf - D 2 1 * D 2 5 * P 1 * U * Ui * e * hf - D 2 1 * D 3 2 * U * Ui - D 2 3 * D 2 5 * P 3 * U * Ui * e * hf - D 2 3 * D 3 4 * U * Ui - D 2 4 * D 2 5 * P 4 * U * Ui * e * hf - D 2 4 * D 3 5 * U * Ui * hf - DD 2 3 2 * P 1 * U * Ui - DD 2 3 4 * P 3 * U * Ui - DD 2 3 5 * P 4 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v233 [c : Ctx U Ui e hf] :
    dup hf PJ 2 3 3 0 = DD 2 0 5 * e * hf ∧
    dup hf PJ 2 3 3 1 = DD 2 1 5 * e * hf - D 2 4 * e ∧
    dup hf PJ 2 3 3 2 = D 2 2 * e + DD 2 2 5 * e * hf ∧
    dup hf PJ 2 3 3 3 = DD 2 3 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 2 0 5 * e * hf - D 2 5 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 2 0 * P 2 * U * Ui * e * hf + D 0 2 * D 2 1 * P 4 * U * Ui * e * hf + D 0 2 * D 2 2 * P 5 * U * Ui * e * hf + D 0 4 * D 2 1 * P 2 * U * Ui * e * hf + D 0 4 * D 2 3 * P 4 * U * Ui * e * hf + D 0 4 * D 2 4 * P 5 * U * Ui * e * hf + D 0 5 * D 2 2 * P 2 * U * Ui * e * hf + D 0 5 * D 2 4 * P 4 * U * Ui * e * hf + D 0 5 * D 2 5 * P 5 * U * Ui * e * hf + D 2 2 * P 2 * U * U1 * Ui * Ui * hf + D 2 4 * P 4 * U * U1 * Ui * Ui * hf + D 2 5 * P 5 * U * U1 * Ui * Ui * hf - D 0 2 * D 2 2 * U * Ui * hf - D 0 4 * D 2 4 * U * Ui * hf - D 0 5 * D 2 5 * U * Ui * hf - D 2 2 * P 2 * U1 * Ui * hf - D 2 4 * P 4 * U1 * Ui * hf - D 2 5 * P 5 * U1 * Ui * hf - DD 2 0 2 * P 2 * U * Ui * hf - DD 2 0 4 * P 4 * U * Ui * hf - DD 2 0 5 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 1 5 * e * hf - D 2 4 * e) * c.hU + (D 1 4 * D 2 1 * P 2 * U * Ui * e * hf + D 1 4 * D 2 3 * P 4 * U * Ui * e * hf + D 1 4 * D 2 4 * P 5 * U * Ui * e * hf + D 1 5 * D 2 2 * P 2 * U * Ui * e * hf + D 1 5 * D 2 4 * P 4 * U * Ui * e * hf + D 1 5 * D 2 5 * P 5 * U * Ui * e * hf + D 2 0 * D 3 0 * P 2 * U * Ui * e * hf + D 2 0 * P 1 * P 2 * U * Ui * e + D 2 0 * P 4 * U * Ui + D 2 1 * D 3 0 * P 4 * U * Ui * e * hf + D 2 1 * D 3 1 * P 2 * U * Ui * e * hf + D 2 1 * P 1 * P 4 * U * Ui * e + D 2 1 * P 2 * P 5 * U * Ui * e + D 2 2 * D 2 4 * U * Ui * hf + D 2 2 * D 3 0 * P 5 * U * Ui * e * hf + D 2 2 * P 1 * P 5 * U * Ui * e + D 2 3 * D 3 1 * P 4 * U * Ui * e * hf + D 2 3 * P 4 * P 5 * U * Ui * e + D 2 4 * D 3 1 * P 5 * U * Ui * e * hf + D 2 4 * P 0 * U * Ui + D 2 4 * P 5 * P 5 * U * Ui * e + DD 2 2 2 * P 4 * U * Ui * hf - D 1 4 * D 2 4 * U * Ui * hf - D 1 5 * D 2 5 * U * Ui * hf - D 2 1 * D 2 2 * P 2 * U * Ui * e * hf - D 2 1 * P 0 * P 2 * U * Ui * e - D 2 1 * P 2 * U * Ui - D 2 2 * D 2 3 * P 4 * U * Ui * e * hf - D 2 2 * D 2 4 * P 5 * U * Ui * e * hf - D 2 2 * D 3 0 * U * Ui * hf - D 2 2 * P 1 * U * Ui - D 2 2 * P 2 * P 4 * U * Ui * e - D 2 3 * P 0 * P 4 * U * Ui * e - D 2 4 * D 3 1 * U * Ui * hf - D 2 4 * P 0 * P 5 * U * Ui * e - D 2 4 * P 4 * P 4 * U * Ui * e - D 2 5 * P 4 * P 5 * U * Ui * e - DD 2 1 4 * P 4 * U * Ui * hf - DD 2 1 5 * P 5 * U * Ui * hf - DD 2 3 0 * P 2 * U * Ui * hf - DD 2 3 1 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 2 2 * e + DD 2 2 5 * e * hf) * c.hU + (D 1 4 * D 2 2 * U * Ui * hf + D 2 0 * D 2 2 * P 2 * U * Ui * e * hf + D 2 0 * D 3 1 * P 2 * U * Ui * e * hf + D 2 0 * P 2 * P 3 * U * Ui * e + D 2 1 * D 2 2 * P 4 * U * Ui * e * hf + D 2 1 * D 3 1 * P 4 * U * Ui * e * hf + D 2 1 * D 3 3 * P 2 * U * Ui * e * hf + D 2 1 * P 3 * P 4 * U * Ui * e + D 2 1 * P 4 * U * Ui + D 2 2 * D 2 2 * P 5 * U * Ui * e * hf + D 2 2 * D 2 5 * P 2 * U * Ui * e * hf + D 2 2 * D 3 1 * P 5 * U * Ui * e * hf + D 2 2 * P 2 * P 2 * U * Ui * e + D 2 2 * P 3 * P 5 * U * Ui * e + D 2 3 * D 3 3 * P 4 * U * Ui * e * hf + D 2 4 * D 2 5 * P 4 * U * Ui * e * hf + D 2 4 * D 3 3 * P 5 * U * Ui * e * hf + D 2 4 * P 1 * U * Ui + D 2 4 * P 2 * P 4 * U * Ui * e + D 2 5 * D 2 5 * P 5 * U * Ui * e * hf + D 2 5 * P 2 * P 5 * U * Ui * e + DD 2 1 4 * P 2 * U * Ui * hf - D 1 4 * D 2 0 * P 2 * U * Ui * e * hf - D 1 4 * D 2 1 * P 4 * U * Ui * e * hf - D 1 4 * D 2 2 * P 5 * U * Ui * e * hf - D 2 0 * P 2 * P 5 * U * Ui * e - D 2 1 * P 1 * P 2 * U * Ui * e - D 2 1 * P 4 * P 5 * U * Ui * e - D 2 2 * D 2 2 * U * Ui * hf - D 2 2 * D 3 1 * U * Ui * hf - D 2 2 * P 3 * U * Ui - D 2 2 * P 5 * P 5 * U * Ui * e - D 2 3 * P 1 * P 4 * U * Ui * e - D 2 3 * P 2 * U * Ui - D 2 4 * D 3 3 * U * Ui * hf - D 2 4 * P 1 * P 5 * U * Ui * e - D 2 5 * D 2 5 * U * Ui * hf - DD 2 2 2 * P 2 * U * Ui * hf - DD 2 2 5 * P 5 * U * Ui * hf - DD 2 3 1 * P 2 * U * Ui * hf - DD 2 3 3 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 2 3 5 * e * hf) * c.hU + (2 * D 2 0 * P 2 * P 4 * U * Ui * e + 2 * D 2 1 * P 4 * P 4 * U * Ui * e + 2 * D 2 2 * P 4 * P 5 * U * Ui * e + D 1 5 * D 2 2 * U * Ui * hf + D 2 0 * D 3 2 * P 2 * U * Ui * e + D 2 1 * D 3 2 * P 4 * U * Ui * e + D 2 1 * D 3 4 * P 2 * U * Ui * e + D 2 2 * D 3 2 * P 5 * U * Ui * e + D 2 2 * D 3 5 * P 2 * U * Ui * e * hf + D 2 3 * D 3 4 * P 4 * U * Ui * e + D 2 4 * D 2 5 * U * Ui * hf + D 2 4 * D 3 4 * P 5 * U * Ui * e + D 2 4 * D 3 5 * P 4 * U * Ui * e * hf + D 2 5 * D 3 5 * P 5 * U * Ui * e * hf + DD 2 1 5 * P 2 * U * Ui * hf + DD 2 2 5 * P 4 * U * Ui * hf - 2 * D 2 1 * P 2 * P 2 * U * Ui * e - 2 * D 2 3 * P 2 * P 4 * U * Ui * e - 2 * D 2 4 * P 2 * P 5 * U * Ui * e - D 1 5 * D 2 0 * P 2 * U * Ui * e * hf - D 1 5 * D 2 1 * P 4 * U * Ui * e * hf - D 1 5 * D 2 2 * P 5 * U * Ui * e * hf - D 2 1 * D 2 5 * P 2 * U * Ui * e * hf - D 2 2 * D 3 2 * U * Ui - D 2 3 * D 2 5 * P 4 * U * Ui * e * hf - D 2 4 * D 2 5 * P 5 * U * Ui * e * hf - D 2 4 * D 3 4 * U * Ui - D 2 5 * D 3 5 * U * Ui * hf - DD 2 3 2 * P 2 * U * Ui - DD 2 3 4 * P 4 * U * Ui - DD 2 3 5 * P 5 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v300 [c : Ctx U Ui e hf] :
    dup hf PJ 3 0 0 0 = 0 ∧
    dup hf PJ 3 0 0 1 = 0 ∧
    dup hf PJ 3 0 0 2 = 0 ∧
    dup hf PJ 3 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (0 : R) * c.hU

@[frame_ein]
theorem dup_v311 [c : Ctx U Ui e hf] :
    dup hf PJ 3 1 1 0 = DD 3 0 0 * e * hf ∧
    dup hf PJ 3 1 1 1 = DD 3 1 0 * e * hf ∧
    dup hf PJ 3 1 1 2 = DD 3 2 0 * e * hf - D 3 2 * e ∧
    dup hf PJ 3 1 1 3 = D 3 1 * e + DD 3 3 0 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 3 0 0 * e * hf - D 3 0 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 3 0 * P 0 * U * Ui * e * hf + D 0 0 * D 3 1 * P 1 * U * Ui * e * hf + D 0 0 * D 3 2 * P 2 * U * Ui * e * hf + D 0 1 * D 3 1 * P 0 * U * Ui * e * hf + D 0 1 * D 3 3 * P 1 * U * Ui * e * hf + D 0 1 * D 3 4 * P 2 * U * Ui * e * hf + D 0 2 * D 3 2 * P 0 * U * Ui * e * hf + D 0 2 * D 3 4 * P 1 * U * Ui * e * hf + D 0 2 * D 3 5 * P 2 * U * Ui * e * hf + D 3 0 * P 0 * U * U1 * Ui * Ui * hf + D 3 1 * P 1 * U * U1 * Ui * Ui * hf + D 3 2 * P 2 * U * U1 * Ui * Ui * hf - D 0 0 * D 3 0 * U * Ui * hf - D 0 1 * D 3 1 * U * Ui * hf - D 0 2 * D 3 2 * U * Ui * hf - D 3 0 * P 0 * U1 * Ui * hf - D 3 1 * P 1 * U1 * Ui * hf - D 3 2 * P 2 * U1 * Ui * hf - DD 3 0 0 * P 0 * U * Ui * hf - DD 3 0 1 * P 1 * U * Ui * hf - DD 3 0 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 1 0 * e * hf) * c.hU + (2 * D 3 1 * P 0 * P 2 * U * Ui * e + 2 * D 3 3 * P 1 * P 2 * U * Ui * e + 2 * D 3 4 * P 2 * P 2 * U * Ui * e + D 1 0 * D 3 0 * P 0 * U * Ui * e * hf + D 1 0 * D 3 1 * P 1 * U * Ui * e * hf + D 1 0 * D 3 2 * P 2 * U * Ui * e * hf + D 1 1 * D 3 1 * P 0 * U * Ui * e + D 1 1 * D 3 3 * P 1 * U * Ui * e + D 1 1 * D 3 4 * P 2 * U * Ui * e + D 1 2 * D 3 2 * P 0 * U * Ui * e + D 1 2 * D 3 4 * P 1 * U * Ui * e + D 1 2 * D 3 5 * P 2 * U * Ui * e + D 2 0 * D 3 1 * U * Ui * hf + D 3 0 * D 3 2 * U * Ui * hf + DD 3 2 0 * P 1 * U * Ui * hf + DD 3 3 0 * P 2 * U * Ui * hf - 2 * D 3 2 * P 0 * P 1 * U * Ui * e - 2 * D 3 4 * P 1 * P 1 * U * Ui * e - 2 * D 3 5 * P 1 * P 2 * U * Ui * e - D 1 0 * D 3 0 * U * Ui * hf - D 1 1 * D 3 1 * U * Ui - D 1 2 * D 3 2 * U * Ui - D 2 0 * D 3 1 * P 0 * U * Ui * e * hf - D 2 0 * D 3 3 * P 1 * U * Ui * e * hf - D 2 0 * D 3 4 * P 2 * U * Ui * e * hf - D 3 0 * D 3 2 * P 0 * U * Ui * e * hf - D 3 0 * D 3 4 * P 1 * U * Ui * e * hf - D 3 0 * D 3 5 * P 2 * U * Ui * e * hf - DD 3 1 0 * P 0 * U * Ui * hf - DD 3 1 1 * P 1 * U * Ui - DD 3 1 2 * P 2 * U * Ui) * c.he
  · fr_calc dup using (DD 3 2 0 * e * hf - D 3 2 * e) * c.hU + (D 1 3 * D 3 1 * P 0 * U * Ui * e * hf + D 1 3 * D 3 3 * P 1 * U * Ui * e * hf + D 1 3 * D 3 4 * P 2 * U * Ui * e * hf + D 1 4 * D 3 2 * P 0 * U * Ui * e * hf + D 1 4 * D 3 4 * P 1 * U * Ui * e * hf + D 1 4 * D 3 5 * P 2 * U * Ui * e * hf + D 2 0 * D 3 0 * P 0 * U * Ui * e * hf + D 2 0 * D 3 1 * P 1 * U * Ui * e * hf + D 2 0 * D 3 2 * P 2 * U * Ui * e * hf + D 2 2 * D 3 2 * P 0 * U * Ui * e * hf + D 2 2 * D 3 4 * P 1 * U * Ui * e * hf + D 2 2 * D 3 5 * P 2 * U * Ui * e * hf + D 3 1 * D 3 2 * U * Ui * hf + D 3 1 * P 0 * P 4 * U * Ui * e + D 3 2 * P 0 * P 0 * U * Ui * e + D 3 2 * P 3 * U * Ui + D 3 3 * P 1 * P 4 * U * Ui * e + D 3 3 * P 2 * U * Ui + D 3 4 * P 0 * P 1 * U * Ui * e + D 3 4 * P 2 * P 4 * U * Ui * e + D 3 5 * P 0 * P 2 * U * Ui * e + DD 3 3 1 * P 2 * U * Ui * hf - D 1 3 * D 3 1 * U * Ui * hf - D 1 4 * D 3 2 * U * Ui * hf - D 2 0 * D 3 0 * U * Ui * hf - D 2 2 * D 3 2 * U * Ui * hf - D 3 0 * P 0 * P 2 * U * Ui * e - D 3 1 * D 3 2 * P 0 * U * Ui * e * hf - D 3 1 * D 3 4 * P 1 * U * Ui * e * hf - D 3 1 * D 3 5 * P 2 * U * Ui * e * hf - D 3 1 * P 1 * P 2 * U * Ui * e - D 3 1 * P 4 * U * Ui - D 3 2 * P 0 * P 3 * U * Ui * e - D 3 2 * P 2 * P 2 * U * Ui * e - D 3 4 * P 1 * P 3 * U * Ui * e - D 3 4 * P 1 * U * Ui - D 3 5 * P 2 * P 3 * U * Ui * e - DD 3 1 3 * P 1 * U * Ui * hf - DD 3 1 4 * P 2 * U * Ui * hf - DD 3 2 0 * P 0 * U * Ui * hf - DD 3 2 2 * P 2 * U * Ui * hf) * c.he
  · fr_calc dup using (D 3 1 * e + DD 3 3 0 * e * hf) * c.hU + (D 1 4 * D 3 1 * P 0 * U * Ui * e * hf + D 1 4 * D 3 3 * P 1 * U * Ui * e * hf + D 1 4 * D 3 4 * P 2 * U * Ui * e * hf + D 1 5 * D 3 2 * P 0 * U * Ui * e * hf + D 1 5 * D 3 4 * P 1 * U * Ui * e * hf + D 1 5 * D 3 5 * P 2 * U * Ui * e * hf + D 2 2 * D 3 1 * U * Ui * hf + D 3 0 * D 3 0 * P 0 * U * Ui * e * hf + D 3 0 * D 3 1 * P 1 * U * Ui * e * hf + D 3 0 * D 3 2 * P 2 * U * Ui * e * hf + D 3 0 * P 0 * P 1 * U * Ui * e + D 3 1 * D 3 1 * P 0 * U * Ui * e * hf + D 3 1 * D 3 3 * P 1 * U * Ui * e * hf + D 3 1 * D 3 4 * P 2 * U * Ui * e * hf + D 3 1 * P 0 * P 5 * U * Ui * e + D 3 1 * P 1 * P 1 * U * Ui * e + D 3 2 * P 1 * P 2 * U * Ui * e + D 3 2 * P 4 * U * Ui + D 3 3 * P 1 * P 5 * U * Ui * e + D 3 4 * P 2 * P 5 * U * Ui * e + D 3 4 * P 2 * U * Ui + DD 3 2 2 * P 1 * U * Ui * hf - D 1 4 * D 3 1 * U * Ui * hf - D 1 5 * D 3 2 * U * Ui * hf - D 2 2 * D 3 1 * P 0 * U * Ui * e * hf - D 2 2 * D 3 3 * P 1 * U * Ui * e * hf - D 2 2 * D 3 4 * P 2 * U * Ui * e * hf - D 3 0 * D 3 0 * U * Ui * hf - D 3 1 * D 3 1 * U * Ui * hf - D 3 1 * P 0 * P 0 * U * Ui * e - D 3 1 * P 5 * U * Ui - D 3 2 * P 0 * P 4 * U * Ui * e - D 3 3 * P 0 * P 1 * U * Ui * e - D 3 4 * P 0 * P 2 * U * Ui * e - D 3 4 * P 1 * P 4 * U * Ui * e - D 3 5 * P 1 * U * Ui - D 3 5 * P 2 * P 4 * U * Ui * e - DD 3 1 4 * P 1 * U * Ui * hf - DD 3 1 5 * P 2 * U * Ui * hf - DD 3 3 0 * P 0 * U * Ui * hf - DD 3 3 1 * P 1 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v322 [c : Ctx U Ui e hf] :
    dup hf PJ 3 2 2 0 = DD 3 0 3 * e * hf ∧
    dup hf PJ 3 2 2 1 = D 3 4 * e + DD 3 1 3 * e * hf ∧
    dup hf PJ 3 2 2 2 = DD 3 2 3 * e * hf ∧
    dup hf PJ 3 2 2 3 = DD 3 3 3 * e * hf - D 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 3 0 3 * e * hf - D 3 3 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 3 0 * P 1 * U * Ui * e * hf + D 0 1 * D 3 1 * P 3 * U * Ui * e * hf + D 0 1 * D 3 2 * P 4 * U * Ui * e * hf + D 0 3 * D 3 1 * P 1 * U * Ui * e * hf + D 0 3 * D 3 3 * P 3 * U * Ui * e * hf + D 0 3 * D 3 4 * P 4 * U * Ui * e * hf + D 0 4 * D 3 2 * P 1 * U * Ui * e * hf + D 0 4 * D 3 4 * P 3 * U * Ui * e * hf + D 0 4 * D 3 5 * P 4 * U * Ui * e * hf + D 3 1 * P 1 * U * U1 * Ui * Ui * hf + D 3 3 * P 3 * U * U1 * Ui * Ui * hf + D 3 4 * P 4 * U * U1 * Ui * Ui * hf - D 0 1 * D 3 1 * U * Ui * hf - D 0 3 * D 3 3 * U * Ui * hf - D 0 4 * D 3 4 * U * Ui * hf - D 3 1 * P 1 * U1 * Ui * hf - D 3 3 * P 3 * U1 * Ui * hf - D 3 4 * P 4 * U1 * Ui * hf - DD 3 0 1 * P 1 * U * Ui * hf - DD 3 0 3 * P 3 * U * Ui * hf - DD 3 0 4 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 3 4 * e + DD 3 1 3 * e * hf) * c.hU + (D 1 3 * D 3 1 * P 1 * U * Ui * e * hf + D 1 3 * D 3 3 * P 3 * U * Ui * e * hf + D 1 3 * D 3 4 * P 4 * U * Ui * e * hf + D 1 4 * D 3 2 * P 1 * U * Ui * e * hf + D 1 4 * D 3 4 * P 3 * U * Ui * e * hf + D 1 4 * D 3 5 * P 4 * U * Ui * e * hf + D 2 0 * D 3 0 * P 1 * U * Ui * e * hf + D 2 0 * D 3 1 * P 3 * U * Ui * e * hf + D 2 0 * D 3 2 * P 4 * U * Ui * e * hf + D 2 2 * D 3 2 * P 1 * U * Ui * e * hf + D 2 2 * D 3 4 * P 3 * U * Ui * e * hf + D 2 2 * D 3 5 * P 4 * U * Ui * e * hf + D 3 1 * D 3 4 * U * Ui * hf + D 3 1 * P 1 * P 4 * U * Ui * e + D 3 1 * P 2 * U * Ui + D 3 2 * P 0 * P 1 * U * Ui * e + D 3 2 * P 1 * U * Ui + D 3 3 * P 3 * P 4 * U * Ui * e + D 3 4 * P 0 * P 3 * U * Ui * e + D 3 4 * P 4 * P 4 * U * Ui * e + D 3 5 * P 0 * P 4 * U * Ui * e + DD 3 3 1 * P 4 * U * Ui * hf - D 1 3 * D 3 3 * U * Ui * hf - D 1 4 * D 3 4 * U * Ui * hf - D 2 0 * D 3 1 * U * Ui * hf - D 2 2 * D 3 4 * U * Ui * hf - D 3 0 * P 1 * P 2 * U * Ui * e - D 3 0 * P 4 * U * Ui - D 3 1 * D 3 2 * P 1 * U * Ui * e * hf - D 3 1 * D 3 4 * P 3 * U * Ui * e * hf - D 3 1 * D 3 5 * P 4 * U * Ui * e * hf - D 3 1 * P 2 * P 3 * U * Ui * e - D 3 2 * P 1 * P 3 * U * Ui * e - D 3 2 * P 2 * P 4 * U * Ui * e - D 3 4 * P 0 * U * Ui - D 3 4 * P 3 * P 3 * U * Ui * e - D 3 5 * P 3 * P 4 * U * Ui * e - DD 3 1 3 * P 3 * U * Ui * hf - DD 3 1 4 * P 4 * U * Ui * hf - DD 3 2 0 * P 1 * U * Ui * hf - DD 3 2 2 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 2 3 * e * hf) * c.hU + (2 * D 3 2 * P 1 * P 1 * U * Ui * e + 2 * D 3 4 * P 1 * P 3 * U * Ui * e + 2 * D 3 5 * P 1 * P 4 * U * Ui * e + D 1 3 * D 3 1 * U * Ui * hf + D 2 1 * D 3 0 * P 1 * U * Ui * e + D 2 1 * D 3 1 * P 3 * U * Ui * e + D 2 1 * D 3 2 * P 4 * U * Ui * e + D 2 3 * D 3 1 * P 1 * U * Ui * e * hf + D 2 3 * D 3 3 * P 3 * U * Ui * e * hf + D 2 3 * D 3 4 * P 4 * U * Ui * e * hf + D 2 4 * D 3 2 * P 1 * U * Ui * e + D 2 4 * D 3 4 * P 3 * U * Ui * e + D 2 4 * D 3 5 * P 4 * U * Ui * e + D 3 3 * D 3 4 * U * Ui * hf + DD 3 1 3 * P 1 * U * Ui * hf + DD 3 3 3 * P 4 * U * Ui * hf - 2 * D 3 0 * P 1 * P 4 * U * Ui * e - 2 * D 3 1 * P 3 * P 4 * U * Ui * e - 2 * D 3 2 * P 4 * P 4 * U * Ui * e - D 1 3 * D 3 0 * P 1 * U * Ui * e * hf - D 1 3 * D 3 1 * P 3 * U * Ui * e * hf - D 1 3 * D 3 2 * P 4 * U * Ui * e * hf - D 2 1 * D 3 1 * U * Ui - D 2 3 * D 3 3 * U * Ui * hf - D 2 4 * D 3 4 * U * Ui - D 3 2 * D 3 3 * P 1 * U * Ui * e * hf - D 3 3 * D 3 4 * P 3 * U * Ui * e * hf - D 3 3 * D 3 5 * P 4 * U * Ui * e * hf - DD 3 2 1 * P 1 * U * Ui - DD 3 2 3 * P 3 * U * Ui * hf - DD 3 2 4 * P 4 * U * Ui) * c.he
  · fr_calc dup using (DD 3 3 3 * e * hf - D 3 1 * e) * c.hU + (D 1 4 * D 3 1 * U * Ui * hf + D 2 2 * D 3 0 * P 1 * U * Ui * e * hf + D 2 2 * D 3 1 * P 3 * U * Ui * e * hf + D 2 2 * D 3 2 * P 4 * U * Ui * e * hf + D 2 5 * D 3 2 * P 1 * U * Ui * e * hf + D 2 5 * D 3 4 * P 3 * U * Ui * e * hf + D 2 5 * D 3 5 * P 4 * U * Ui * e * hf + D 3 0 * D 3 1 * P 1 * U * Ui * e * hf + D 3 0 * P 1 * P 3 * U * Ui * e + D 3 1 * D 3 1 * P 3 * U * Ui * e * hf + D 3 1 * D 3 2 * P 4 * U * Ui * e * hf + D 3 1 * D 3 3 * P 1 * U * Ui * e * hf + D 3 1 * P 3 * P 3 * U * Ui * e + D 3 1 * P 5 * U * Ui + D 3 2 * P 1 * P 2 * U * Ui * e + D 3 2 * P 3 * P 4 * U * Ui * e + D 3 3 * D 3 3 * P 3 * U * Ui * e * hf + D 3 3 * D 3 4 * P 4 * U * Ui * e * hf + D 3 4 * P 2 * P 3 * U * Ui * e + D 3 5 * P 1 * U * Ui + D 3 5 * P 2 * P 4 * U * Ui * e + DD 3 1 4 * P 1 * U * Ui * hf - D 1 4 * D 3 0 * P 1 * U * Ui * e * hf - D 1 4 * D 3 1 * P 3 * U * Ui * e * hf - D 1 4 * D 3 2 * P 4 * U * Ui * e * hf - D 2 2 * D 3 1 * U * Ui * hf - D 2 5 * D 3 4 * U * Ui * hf - D 3 0 * P 1 * P 5 * U * Ui * e - D 3 1 * D 3 1 * U * Ui * hf - D 3 1 * P 1 * P 1 * U * Ui * e - D 3 1 * P 3 * P 5 * U * Ui * e - D 3 2 * P 4 * P 5 * U * Ui * e - D 3 2 * P 4 * U * Ui - D 3 3 * D 3 3 * U * Ui * hf - D 3 3 * P 1 * P 3 * U * Ui * e - D 3 4 * P 1 * P 4 * U * Ui * e - D 3 4 * P 2 * U * Ui - DD 3 2 2 * P 1 * U * Ui * hf - DD 3 2 5 * P 4 * U * Ui * hf - DD 3 3 1 * P 1 * U * Ui * hf - DD 3 3 3 * P 3 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v330 [c : Ctx U Ui e hf] :
    dup hf PJ 3 3 0 0 = 0 ∧
    dup hf PJ 3 3 0 1 = DD 3 0 2 * e * hf ∧
    dup hf PJ 3 3 0 2 = DD 3 0 4 * e * hf ∧
    dup hf PJ 3 3 0 3 = DD 3 0 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (0 : R) * c.hU
  · fr_calc dup using (DD 3 0 2 * e * hf - D 3 2 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 3 0 * P 2 * U * Ui * e * hf + D 0 0 * D 3 1 * P 4 * U * Ui * e * hf + D 0 0 * D 3 2 * P 5 * U * Ui * e * hf + D 0 1 * D 3 1 * P 2 * U * Ui * e * hf + D 0 1 * D 3 3 * P 4 * U * Ui * e * hf + D 0 1 * D 3 4 * P 5 * U * Ui * e * hf + D 0 2 * D 3 2 * P 2 * U * Ui * e * hf + D 0 2 * D 3 4 * P 4 * U * Ui * e * hf + D 0 2 * D 3 5 * P 5 * U * Ui * e * hf + D 3 0 * P 2 * U * U1 * Ui * Ui * hf + D 3 1 * P 4 * U * U1 * Ui * Ui * hf + D 3 2 * P 5 * U * U1 * Ui * Ui * hf - D 0 0 * D 3 2 * U * Ui * hf - D 0 1 * D 3 4 * U * Ui * hf - D 0 2 * D 3 5 * U * Ui * hf - D 3 0 * P 2 * U1 * Ui * hf - D 3 1 * P 4 * U1 * Ui * hf - D 3 2 * P 5 * U1 * Ui * hf - DD 3 0 0 * P 2 * U * Ui * hf - DD 3 0 1 * P 4 * U * Ui * hf - DD 3 0 2 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 0 4 * e * hf - D 3 4 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 3 0 * P 2 * U * Ui * e * hf + D 0 1 * D 3 1 * P 4 * U * Ui * e * hf + D 0 1 * D 3 2 * P 5 * U * Ui * e * hf + D 0 3 * D 3 1 * P 2 * U * Ui * e * hf + D 0 3 * D 3 3 * P 4 * U * Ui * e * hf + D 0 3 * D 3 4 * P 5 * U * Ui * e * hf + D 0 4 * D 3 2 * P 2 * U * Ui * e * hf + D 0 4 * D 3 4 * P 4 * U * Ui * e * hf + D 0 4 * D 3 5 * P 5 * U * Ui * e * hf + D 3 1 * P 2 * U * U1 * Ui * Ui * hf + D 3 3 * P 4 * U * U1 * Ui * Ui * hf + D 3 4 * P 5 * U * U1 * Ui * Ui * hf - D 0 1 * D 3 2 * U * Ui * hf - D 0 3 * D 3 4 * U * Ui * hf - D 0 4 * D 3 5 * U * Ui * hf - D 3 1 * P 2 * U1 * Ui * hf - D 3 3 * P 4 * U1 * Ui * hf - D 3 4 * P 5 * U1 * Ui * hf - DD 3 0 1 * P 2 * U * Ui * hf - DD 3 0 3 * P 4 * U * Ui * hf - DD 3 0 4 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 0 5 * e * hf - D 3 5 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 3 0 * P 2 * U * Ui * e * hf + D 0 2 * D 3 1 * P 4 * U * Ui * e * hf + D 0 2 * D 3 2 * P 5 * U * Ui * e * hf + D 0 4 * D 3 1 * P 2 * U * Ui * e * hf + D 0 4 * D 3 3 * P 4 * U * Ui * e * hf + D 0 4 * D 3 4 * P 5 * U * Ui * e * hf + D 0 5 * D 3 2 * P 2 * U * Ui * e * hf + D 0 5 * D 3 4 * P 4 * U * Ui * e * hf + D 0 5 * D 3 5 * P 5 * U * Ui * e * hf + D 3 2 * P 2 * U * U1 * Ui * Ui * hf + D 3 4 * P 4 * U * U1 * Ui * Ui * hf + D 3 5 * P 5 * U * U1 * Ui * Ui * hf - D 0 2 * D 3 2 * U * Ui * hf - D 0 4 * D 3 4 * U * Ui * hf - D 0 5 * D 3 5 * U * Ui * hf - D 3 2 * P 2 * U1 * Ui * hf - D 3 4 * P 4 * U1 * Ui * hf - D 3 5 * P 5 * U1 * Ui * hf - DD 3 0 2 * P 2 * U * Ui * hf - DD 3 0 4 * P 4 * U * Ui * hf - DD 3 0 5 * P 5 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v331 [c : Ctx U Ui e hf] :
    dup hf PJ 3 3 1 0 = DD 3 0 2 * e * hf ∧
    dup hf PJ 3 3 1 1 = DD 3 1 2 * e - 2 * D 3 1 * e - DD 3 3 0 * e * hf ∧
    dup hf PJ 3 3 1 2 = D 3 0 * e + DD 3 1 4 * e * hf + DD 3 2 2 * e * hf - D 3 3 * e - DD 3 3 1 * e * hf ∧
    dup hf PJ 3 3 1 3 = DD 3 1 5 * e * hf - D 3 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 3 0 2 * e * hf - D 3 2 * U1 * Ui * e * hf) * c.hU + (D 0 0 * D 3 0 * P 2 * U * Ui * e * hf + D 0 0 * D 3 1 * P 4 * U * Ui * e * hf + D 0 0 * D 3 2 * P 5 * U * Ui * e * hf + D 0 1 * D 3 1 * P 2 * U * Ui * e * hf + D 0 1 * D 3 3 * P 4 * U * Ui * e * hf + D 0 1 * D 3 4 * P 5 * U * Ui * e * hf + D 0 2 * D 3 2 * P 2 * U * Ui * e * hf + D 0 2 * D 3 4 * P 4 * U * Ui * e * hf + D 0 2 * D 3 5 * P 5 * U * Ui * e * hf + D 3 0 * P 2 * U * U1 * Ui * Ui * hf + D 3 1 * P 4 * U * U1 * Ui * Ui * hf + D 3 2 * P 5 * U * U1 * Ui * Ui * hf - D 0 0 * D 3 2 * U * Ui * hf - D 0 1 * D 3 4 * U * Ui * hf - D 0 2 * D 3 5 * U * Ui * hf - D 3 0 * P 2 * U1 * Ui * hf - D 3 1 * P 4 * U1 * Ui * hf - D 3 2 * P 5 * U1 * Ui * hf - DD 3 0 0 * P 2 * U * Ui * hf - DD 3 0 1 * P 4 * U * Ui * hf - DD 3 0 2 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 1 2 * e - 2 * D 3 1 * e - DD 3 3 0 * e * hf) * c.hU + (2 * D 3 1 * P 2 * P 2 * U * Ui * e + 2 * D 3 1 * P 5 * U * Ui + 2 * D 3 3 * P 2 * P 4 * U * Ui * e + 2 * D 3 4 * P 2 * P 5 * U * Ui * e + 2 * D 3 5 * P 1 * U * Ui + D 1 0 * D 3 0 * P 2 * U * Ui * e * hf + D 1 0 * D 3 1 * P 4 * U * Ui * e * hf + D 1 0 * D 3 2 * P 5 * U * Ui * e * hf + D 1 1 * D 3 1 * P 2 * U * Ui * e + D 1 1 * D 3 3 * P 4 * U * Ui * e + D 1 1 * D 3 4 * P 5 * U * Ui * e + D 1 2 * D 3 2 * P 2 * U * Ui * e + D 1 2 * D 3 4 * P 4 * U * Ui * e + D 1 2 * D 3 5 * P 5 * U * Ui * e + D 2 0 * D 3 4 * U * Ui * hf + D 3 0 * D 3 5 * U * Ui * hf + DD 3 2 0 * P 4 * U * Ui * hf + DD 3 3 0 * P 5 * U * Ui * hf - 2 * D 3 2 * P 1 * P 2 * U * Ui * e - 2 * D 3 2 * P 4 * U * Ui - 2 * D 3 4 * P 1 * P 4 * U * Ui * e - 2 * D 3 4 * P 2 * U * Ui - 2 * D 3 5 * P 1 * P 5 * U * Ui * e - D 1 0 * D 3 2 * U * Ui * hf - D 1 1 * D 3 4 * U * Ui - D 1 2 * D 3 5 * U * Ui - D 2 0 * D 3 1 * P 2 * U * Ui * e * hf - D 2 0 * D 3 3 * P 4 * U * Ui * e * hf - D 2 0 * D 3 4 * P 5 * U * Ui * e * hf - D 3 0 * D 3 2 * P 2 * U * Ui * e * hf - D 3 0 * D 3 4 * P 4 * U * Ui * e * hf - D 3 0 * D 3 5 * P 5 * U * Ui * e * hf - DD 3 1 0 * P 2 * U * Ui * hf - DD 3 1 1 * P 4 * U * Ui - DD 3 1 2 * P 5 * U * Ui) * c.he
  · fr_calc dup using (D 3 0 * e + DD 3 1 4 * e * hf + DD 3 2 2 * e * hf - D 3 3 * e - DD 3 3 1 * e * hf) * c.hU + (2 * D 3 2 * P 2 * U * Ui + D 1 3 * D 3 1 * P 2 * U * Ui * e * hf + D 1 3 * D 3 3 * P 4 * U * Ui * e * hf + D 1 3 * D 3 4 * P 5 * U * Ui * e * hf + D 1 4 * D 3 2 * P 2 * U * Ui * e * hf + D 1 4 * D 3 4 * P 4 * U * Ui * e * hf + D 1 4 * D 3 5 * P 5 * U * Ui * e * hf + D 2 0 * D 3 0 * P 2 * U * Ui * e * hf + D 2 0 * D 3 1 * P 4 * U * Ui * e * hf + D 2 0 * D 3 2 * P 5 * U * Ui * e * hf + D 2 2 * D 3 2 * P 2 * U * Ui * e * hf + D 2 2 * D 3 4 * P 4 * U * Ui * e * hf + D 2 2 * D 3 5 * P 5 * U * Ui * e * hf + D 3 1 * D 3 5 * U * Ui * hf + D 3 2 * P 0 * P 2 * U * Ui * e + D 3 3 * P 4 * P 4 * U * Ui * e + D 3 3 * P 5 * U * Ui + D 3 4 * P 0 * P 4 * U * Ui * e + D 3 4 * P 4 * P 5 * U * Ui * e + D 3 5 * P 0 * P 5 * U * Ui * e + D 3 5 * P 3 * U * Ui + DD 3 3 1 * P 5 * U * Ui * hf - 2 * D 3 4 * P 4 * U * Ui - D 1 3 * D 3 4 * U * Ui * hf - D 1 4 * D 3 5 * U * Ui * hf - D 2 0 * D 3 2 * U * Ui * hf - D 2 2 * D 3 5 * U * Ui * hf - D 3 0 * P 2 * P 2 * U * Ui * e - D 3 0 * P 5 * U * Ui - D 3 1 * D 3 2 * P 2 * U * Ui * e * hf - D 3 1 * D 3 4 * P 4 * U * Ui * e * hf - D 3 1 * D 3 5 * P 5 * U * Ui * e * hf - D 3 2 * P 2 * P 3 * U * Ui * e - D 3 2 * P 2 * P 5 * U * Ui * e - D 3 4 * P 3 * P 4 * U * Ui * e - D 3 5 * P 0 * U * Ui - D 3 5 * P 3 * P 5 * U * Ui * e - DD 3 1 3 * P 4 * U * Ui * hf - DD 3 1 4 * P 5 * U * Ui * hf - DD 3 2 0 * P 2 * U * Ui * hf - DD 3 2 2 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 1 5 * e * hf - D 3 4 * e) * c.hU + (D 1 4 * D 3 1 * P 2 * U * Ui * e * hf + D 1 4 * D 3 3 * P 4 * U * Ui * e * hf + D 1 4 * D 3 4 * P 5 * U * Ui * e * hf + D 1 5 * D 3 2 * P 2 * U * Ui * e * hf + D 1 5 * D 3 4 * P 4 * U * Ui * e * hf + D 1 5 * D 3 5 * P 5 * U * Ui * e * hf + D 2 2 * D 3 4 * U * Ui * hf + D 3 0 * D 3 0 * P 2 * U * Ui * e * hf + D 3 0 * D 3 1 * P 4 * U * Ui * e * hf + D 3 0 * D 3 2 * P 5 * U * Ui * e * hf + D 3 0 * P 1 * P 2 * U * Ui * e + D 3 0 * P 4 * U * Ui + D 3 1 * D 3 1 * P 2 * U * Ui * e * hf + D 3 1 * D 3 3 * P 4 * U * Ui * e * hf + D 3 1 * D 3 4 * P 5 * U * Ui * e * hf + D 3 1 * P 1 * P 4 * U * Ui * e + D 3 1 * P 2 * P 5 * U * Ui * e + D 3 2 * P 1 * P 5 * U * Ui * e + D 3 3 * P 4 * P 5 * U * Ui * e + D 3 4 * P 0 * U * Ui + D 3 4 * P 5 * P 5 * U * Ui * e + DD 3 2 2 * P 4 * U * Ui * hf - D 1 4 * D 3 4 * U * Ui * hf - D 1 5 * D 3 5 * U * Ui * hf - D 2 2 * D 3 1 * P 2 * U * Ui * e * hf - D 2 2 * D 3 3 * P 4 * U * Ui * e * hf - D 2 2 * D 3 4 * P 5 * U * Ui * e * hf - D 3 0 * D 3 2 * U * Ui * hf - D 3 1 * D 3 4 * U * Ui * hf - D 3 1 * P 0 * P 2 * U * Ui * e - D 3 1 * P 2 * U * Ui - D 3 2 * P 1 * U * Ui - D 3 2 * P 2 * P 4 * U * Ui * e - D 3 3 * P 0 * P 4 * U * Ui * e - D 3 4 * P 0 * P 5 * U * Ui * e - D 3 4 * P 4 * P 4 * U * Ui * e - D 3 5 * P 4 * P 5 * U * Ui * e - DD 3 1 4 * P 4 * U * Ui * hf - DD 3 1 5 * P 5 * U * Ui * hf - DD 3 3 0 * P 2 * U * Ui * hf - DD 3 3 1 * P 4 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v332 [c : Ctx U Ui e hf] :
    dup hf PJ 3 3 2 0 = DD 3 0 4 * e * hf ∧
    dup hf PJ 3 3 2 1 = D 3 0 * e + DD 3 1 4 * e * hf + DD 3 2 2 * e * hf - D 3 3 * e - DD 3 3 1 * e * hf ∧
    dup hf PJ 3 3 2 2 = 2 * D 3 1 * e + DD 3 2 4 * e - DD 3 3 3 * e * hf ∧
    dup hf PJ 3 3 2 3 = D 3 2 * e + DD 3 2 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 3 0 4 * e * hf - D 3 4 * U1 * Ui * e * hf) * c.hU + (D 0 1 * D 3 0 * P 2 * U * Ui * e * hf + D 0 1 * D 3 1 * P 4 * U * Ui * e * hf + D 0 1 * D 3 2 * P 5 * U * Ui * e * hf + D 0 3 * D 3 1 * P 2 * U * Ui * e * hf + D 0 3 * D 3 3 * P 4 * U * Ui * e * hf + D 0 3 * D 3 4 * P 5 * U * Ui * e * hf + D 0 4 * D 3 2 * P 2 * U * Ui * e * hf + D 0 4 * D 3 4 * P 4 * U * Ui * e * hf + D 0 4 * D 3 5 * P 5 * U * Ui * e * hf + D 3 1 * P 2 * U * U1 * Ui * Ui * hf + D 3 3 * P 4 * U * U1 * Ui * Ui * hf + D 3 4 * P 5 * U * U1 * Ui * Ui * hf - D 0 1 * D 3 2 * U * Ui * hf - D 0 3 * D 3 4 * U * Ui * hf - D 0 4 * D 3 5 * U * Ui * hf - D 3 1 * P 2 * U1 * Ui * hf - D 3 3 * P 4 * U1 * Ui * hf - D 3 4 * P 5 * U1 * Ui * hf - DD 3 0 1 * P 2 * U * Ui * hf - DD 3 0 3 * P 4 * U * Ui * hf - DD 3 0 4 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (D 3 0 * e + DD 3 1 4 * e * hf + DD 3 2 2 * e * hf - D 3 3 * e - DD 3 3 1 * e * hf) * c.hU + (2 * D 3 2 * P 2 * U * Ui + D 1 3 * D 3 1 * P 2 * U * Ui * e * hf + D 1 3 * D 3 3 * P 4 * U * Ui * e * hf + D 1 3 * D 3 4 * P 5 * U * Ui * e * hf + D 1 4 * D 3 2 * P 2 * U * Ui * e * hf + D 1 4 * D 3 4 * P 4 * U * Ui * e * hf + D 1 4 * D 3 5 * P 5 * U * Ui * e * hf + D 2 0 * D 3 0 * P 2 * U * Ui * e * hf + D 2 0 * D 3 1 * P 4 * U * Ui * e * hf + D 2 0 * D 3 2 * P 5 * U * Ui * e * hf + D 2 2 * D 3 2 * P 2 * U * Ui * e * hf + D 2 2 * D 3 4 * P 4 * U * Ui * e * hf + D 2 2 * D 3 5 * P 5 * U * Ui * e * hf + D 3 1 * D 3 5 * U * Ui * hf + D 3 2 * P 0 * P 2 * U * Ui * e + D 3 3 * P 4 * P 4 * U * Ui * e + D 3 3 * P 5 * U * Ui + D 3 4 * P 0 * P 4 * U * Ui * e + D 3 4 * P 4 * P 5 * U * Ui * e + D 3 5 * P 0 * P 5 * U * Ui * e + D 3 5 * P 3 * U * Ui + DD 3 3 1 * P 5 * U * Ui * hf - 2 * D 3 4 * P 4 * U * Ui - D 1 3 * D 3 4 * U * Ui * hf - D 1 4 * D 3 5 * U * Ui * hf - D 2 0 * D 3 2 * U * Ui * hf - D 2 2 * D 3 5 * U * Ui * hf - D 3 0 * P 2 * P 2 * U * Ui * e - D 3 0 * P 5 * U * Ui - D 3 1 * D 3 2 * P 2 * U * Ui * e * hf - D 3 1 * D 3 4 * P 4 * U * Ui * e * hf - D 3 1 * D 3 5 * P 5 * U * Ui * e * hf - D 3 2 * P 2 * P 3 * U * Ui * e - D 3 2 * P 2 * P 5 * U * Ui * e - D 3 4 * P 3 * P 4 * U * Ui * e - D 3 5 * P 0 * U * Ui - D 3 5 * P 3 * P 5 * U * Ui * e - DD 3 1 3 * P 4 * U * Ui * hf - DD 3 1 4 * P 5 * U * Ui * hf - DD 3 2 0 * P 2 * U * Ui * hf - DD 3 2 2 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (2 * D 3 1 * e + DD 3 2 4 * e - DD 3 3 3 * e * hf) * c.hU + (2 * D 3 2 * P 1 * P 2 * U * Ui * e + 2 * D 3 2 * P 4 * U * Ui + 2 * D 3 4 * P 1 * P 4 * U * Ui * e + 2 * D 3 4 * P 2 * U * Ui + 2 * D 3 5 * P 1 * P 5 * U * Ui * e + D 1 3 * D 3 2 * U * Ui * hf + D 2 1 * D 3 0 * P 2 * U * Ui * e + D 2 1 * D 3 1 * P 4 * U * Ui * e + D 2 1 * D 3 2 * P 5 * U * Ui * e + D 2 3 * D 3 1 * P 2 * U * Ui * e * hf + D 2 3 * D 3 3 * P 4 * U * Ui * e * hf + D 2 3 * D 3 4 * P 5 * U * Ui * e * hf + D 2 4 * D 3 2 * P 2 * U * Ui * e + D 2 4 * D 3 4 * P 4 * U * Ui * e + D 2 4 * D 3 5 * P 5 * U * Ui * e + D 3 3 * D 3 5 * U * Ui * hf + DD 3 1 3 * P 2 * U * Ui * hf + DD 3 3 3 * P 5 * U * Ui * hf - 2 * D 3 0 * P 2 * P 4 * U * Ui * e - 2 * D 3 1 * P 4 * P 4 * U * Ui * e - 2 * D 3 1 * P 5 * U * Ui - 2 * D 3 2 * P 4 * P 5 * U * Ui * e - 2 * D 3 5 * P 1 * U * Ui - D 1 3 * D 3 0 * P 2 * U * Ui * e * hf - D 1 3 * D 3 1 * P 4 * U * Ui * e * hf - D 1 3 * D 3 2 * P 5 * U * Ui * e * hf - D 2 1 * D 3 2 * U * Ui - D 2 3 * D 3 4 * U * Ui * hf - D 2 4 * D 3 5 * U * Ui - D 3 2 * D 3 3 * P 2 * U * Ui * e * hf - D 3 3 * D 3 4 * P 4 * U * Ui * e * hf - D 3 3 * D 3 5 * P 5 * U * Ui * e * hf - DD 3 2 1 * P 2 * U * Ui - DD 3 2 3 * P 4 * U * Ui * hf - DD 3 2 4 * P 5 * U * Ui) * c.he
  · fr_calc dup using (D 3 2 * e + DD 3 2 5 * e * hf) * c.hU + (D 1 4 * D 3 2 * U * Ui * hf + D 2 2 * D 3 0 * P 2 * U * Ui * e * hf + D 2 2 * D 3 1 * P 4 * U * Ui * e * hf + D 2 2 * D 3 2 * P 5 * U * Ui * e * hf + D 2 5 * D 3 2 * P 2 * U * Ui * e * hf + D 2 5 * D 3 4 * P 4 * U * Ui * e * hf + D 2 5 * D 3 5 * P 5 * U * Ui * e * hf + D 3 0 * D 3 1 * P 2 * U * Ui * e * hf + D 3 0 * P 2 * P 3 * U * Ui * e + D 3 1 * D 3 1 * P 4 * U * Ui * e * hf + D 3 1 * D 3 2 * P 5 * U * Ui * e * hf + D 3 1 * D 3 3 * P 2 * U * Ui * e * hf + D 3 1 * P 3 * P 4 * U * Ui * e + D 3 1 * P 4 * U * Ui + D 3 2 * P 2 * P 2 * U * Ui * e + D 3 2 * P 3 * P 5 * U * Ui * e + D 3 3 * D 3 3 * P 4 * U * Ui * e * hf + D 3 3 * D 3 4 * P 5 * U * Ui * e * hf + D 3 4 * P 1 * U * Ui + D 3 4 * P 2 * P 4 * U * Ui * e + D 3 5 * P 2 * P 5 * U * Ui * e + DD 3 1 4 * P 2 * U * Ui * hf - D 1 4 * D 3 0 * P 2 * U * Ui * e * hf - D 1 4 * D 3 1 * P 4 * U * Ui * e * hf - D 1 4 * D 3 2 * P 5 * U * Ui * e * hf - D 2 2 * D 3 2 * U * Ui * hf - D 2 5 * D 3 5 * U * Ui * hf - D 3 0 * P 2 * P 5 * U * Ui * e - D 3 1 * D 3 2 * U * Ui * hf - D 3 1 * P 1 * P 2 * U * Ui * e - D 3 1 * P 4 * P 5 * U * Ui * e - D 3 2 * P 3 * U * Ui - D 3 2 * P 5 * P 5 * U * Ui * e - D 3 3 * D 3 4 * U * Ui * hf - D 3 3 * P 1 * P 4 * U * Ui * e - D 3 3 * P 2 * U * Ui - D 3 4 * P 1 * P 5 * U * Ui * e - DD 3 2 2 * P 2 * U * Ui * hf - DD 3 2 5 * P 5 * U * Ui * hf - DD 3 3 1 * P 2 * U * Ui * hf - DD 3 3 3 * P 4 * U * Ui * hf) * c.he

@[frame_ein]
theorem dup_v333 [c : Ctx U Ui e hf] :
    dup hf PJ 3 3 3 0 = DD 3 0 5 * e * hf ∧
    dup hf PJ 3 3 3 1 = DD 3 1 5 * e * hf - D 3 4 * e ∧
    dup hf PJ 3 3 3 2 = D 3 2 * e + DD 3 2 5 * e * hf ∧
    dup hf PJ 3 3 3 3 = DD 3 3 5 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dup using (DD 3 0 5 * e * hf - D 3 5 * U1 * Ui * e * hf) * c.hU + (D 0 2 * D 3 0 * P 2 * U * Ui * e * hf + D 0 2 * D 3 1 * P 4 * U * Ui * e * hf + D 0 2 * D 3 2 * P 5 * U * Ui * e * hf + D 0 4 * D 3 1 * P 2 * U * Ui * e * hf + D 0 4 * D 3 3 * P 4 * U * Ui * e * hf + D 0 4 * D 3 4 * P 5 * U * Ui * e * hf + D 0 5 * D 3 2 * P 2 * U * Ui * e * hf + D 0 5 * D 3 4 * P 4 * U * Ui * e * hf + D 0 5 * D 3 5 * P 5 * U * Ui * e * hf + D 3 2 * P 2 * U * U1 * Ui * Ui * hf + D 3 4 * P 4 * U * U1 * Ui * Ui * hf + D 3 5 * P 5 * U * U1 * Ui * Ui * hf - D 0 2 * D 3 2 * U * Ui * hf - D 0 4 * D 3 4 * U * Ui * hf - D 0 5 * D 3 5 * U * Ui * hf - D 3 2 * P 2 * U1 * Ui * hf - D 3 4 * P 4 * U1 * Ui * hf - D 3 5 * P 5 * U1 * Ui * hf - DD 3 0 2 * P 2 * U * Ui * hf - DD 3 0 4 * P 4 * U * Ui * hf - DD 3 0 5 * P 5 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 1 5 * e * hf - D 3 4 * e) * c.hU + (D 1 4 * D 3 1 * P 2 * U * Ui * e * hf + D 1 4 * D 3 3 * P 4 * U * Ui * e * hf + D 1 4 * D 3 4 * P 5 * U * Ui * e * hf + D 1 5 * D 3 2 * P 2 * U * Ui * e * hf + D 1 5 * D 3 4 * P 4 * U * Ui * e * hf + D 1 5 * D 3 5 * P 5 * U * Ui * e * hf + D 2 2 * D 3 4 * U * Ui * hf + D 3 0 * D 3 0 * P 2 * U * Ui * e * hf + D 3 0 * D 3 1 * P 4 * U * Ui * e * hf + D 3 0 * D 3 2 * P 5 * U * Ui * e * hf + D 3 0 * P 1 * P 2 * U * Ui * e + D 3 0 * P 4 * U * Ui + D 3 1 * D 3 1 * P 2 * U * Ui * e * hf + D 3 1 * D 3 3 * P 4 * U * Ui * e * hf + D 3 1 * D 3 4 * P 5 * U * Ui * e * hf + D 3 1 * P 1 * P 4 * U * Ui * e + D 3 1 * P 2 * P 5 * U * Ui * e + D 3 2 * P 1 * P 5 * U * Ui * e + D 3 3 * P 4 * P 5 * U * Ui * e + D 3 4 * P 0 * U * Ui + D 3 4 * P 5 * P 5 * U * Ui * e + DD 3 2 2 * P 4 * U * Ui * hf - D 1 4 * D 3 4 * U * Ui * hf - D 1 5 * D 3 5 * U * Ui * hf - D 2 2 * D 3 1 * P 2 * U * Ui * e * hf - D 2 2 * D 3 3 * P 4 * U * Ui * e * hf - D 2 2 * D 3 4 * P 5 * U * Ui * e * hf - D 3 0 * D 3 2 * U * Ui * hf - D 3 1 * D 3 4 * U * Ui * hf - D 3 1 * P 0 * P 2 * U * Ui * e - D 3 1 * P 2 * U * Ui - D 3 2 * P 1 * U * Ui - D 3 2 * P 2 * P 4 * U * Ui * e - D 3 3 * P 0 * P 4 * U * Ui * e - D 3 4 * P 0 * P 5 * U * Ui * e - D 3 4 * P 4 * P 4 * U * Ui * e - D 3 5 * P 4 * P 5 * U * Ui * e - DD 3 1 4 * P 4 * U * Ui * hf - DD 3 1 5 * P 5 * U * Ui * hf - DD 3 3 0 * P 2 * U * Ui * hf - DD 3 3 1 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (D 3 2 * e + DD 3 2 5 * e * hf) * c.hU + (D 1 4 * D 3 2 * U * Ui * hf + D 2 2 * D 3 0 * P 2 * U * Ui * e * hf + D 2 2 * D 3 1 * P 4 * U * Ui * e * hf + D 2 2 * D 3 2 * P 5 * U * Ui * e * hf + D 2 5 * D 3 2 * P 2 * U * Ui * e * hf + D 2 5 * D 3 4 * P 4 * U * Ui * e * hf + D 2 5 * D 3 5 * P 5 * U * Ui * e * hf + D 3 0 * D 3 1 * P 2 * U * Ui * e * hf + D 3 0 * P 2 * P 3 * U * Ui * e + D 3 1 * D 3 1 * P 4 * U * Ui * e * hf + D 3 1 * D 3 2 * P 5 * U * Ui * e * hf + D 3 1 * D 3 3 * P 2 * U * Ui * e * hf + D 3 1 * P 3 * P 4 * U * Ui * e + D 3 1 * P 4 * U * Ui + D 3 2 * P 2 * P 2 * U * Ui * e + D 3 2 * P 3 * P 5 * U * Ui * e + D 3 3 * D 3 3 * P 4 * U * Ui * e * hf + D 3 3 * D 3 4 * P 5 * U * Ui * e * hf + D 3 4 * P 1 * U * Ui + D 3 4 * P 2 * P 4 * U * Ui * e + D 3 5 * P 2 * P 5 * U * Ui * e + DD 3 1 4 * P 2 * U * Ui * hf - D 1 4 * D 3 0 * P 2 * U * Ui * e * hf - D 1 4 * D 3 1 * P 4 * U * Ui * e * hf - D 1 4 * D 3 2 * P 5 * U * Ui * e * hf - D 2 2 * D 3 2 * U * Ui * hf - D 2 5 * D 3 5 * U * Ui * hf - D 3 0 * P 2 * P 5 * U * Ui * e - D 3 1 * D 3 2 * U * Ui * hf - D 3 1 * P 1 * P 2 * U * Ui * e - D 3 1 * P 4 * P 5 * U * Ui * e - D 3 2 * P 3 * U * Ui - D 3 2 * P 5 * P 5 * U * Ui * e - D 3 3 * D 3 4 * U * Ui * hf - D 3 3 * P 1 * P 4 * U * Ui * e - D 3 3 * P 2 * U * Ui - D 3 4 * P 1 * P 5 * U * Ui * e - DD 3 2 2 * P 2 * U * Ui * hf - DD 3 2 5 * P 5 * U * Ui * hf - DD 3 3 1 * P 2 * U * Ui * hf - DD 3 3 3 * P 4 * U * Ui * hf) * c.he
  · fr_calc dup using (DD 3 3 5 * e * hf) * c.hU + (2 * D 3 0 * P 2 * P 4 * U * Ui * e + 2 * D 3 1 * P 4 * P 4 * U * Ui * e + 2 * D 3 2 * P 4 * P 5 * U * Ui * e + D 1 5 * D 3 2 * U * Ui * hf + D 2 5 * D 3 4 * U * Ui * hf + D 3 0 * D 3 2 * P 2 * U * Ui * e + D 3 1 * D 3 2 * P 4 * U * Ui * e + D 3 1 * D 3 4 * P 2 * U * Ui * e + D 3 2 * D 3 2 * P 5 * U * Ui * e + D 3 2 * D 3 5 * P 2 * U * Ui * e * hf + D 3 3 * D 3 4 * P 4 * U * Ui * e + D 3 4 * D 3 4 * P 5 * U * Ui * e + D 3 4 * D 3 5 * P 4 * U * Ui * e * hf + D 3 5 * D 3 5 * P 5 * U * Ui * e * hf + DD 3 1 5 * P 2 * U * Ui * hf + DD 3 2 5 * P 4 * U * Ui * hf - 2 * D 3 1 * P 2 * P 2 * U * Ui * e - 2 * D 3 3 * P 2 * P 4 * U * Ui * e - 2 * D 3 4 * P 2 * P 5 * U * Ui * e - D 1 5 * D 3 0 * P 2 * U * Ui * e * hf - D 1 5 * D 3 1 * P 4 * U * Ui * e * hf - D 1 5 * D 3 2 * P 5 * U * Ui * e * hf - D 2 5 * D 3 1 * P 2 * U * Ui * e * hf - D 2 5 * D 3 3 * P 4 * U * Ui * e * hf - D 2 5 * D 3 4 * P 5 * U * Ui * e * hf - D 3 2 * D 3 2 * U * Ui - D 3 4 * D 3 4 * U * Ui - D 3 5 * D 3 5 * U * Ui * hf - DD 3 3 2 * P 2 * U * Ui - DD 3 3 4 * P 4 * U * Ui - DD 3 3 5 * P 5 * U * Ui * hf) * c.he

/-! Ricci テンソルの値（横波・トレース 0 の条件を使う前） -/

@[frame_ein]
theorem ric_v0 [c : Ctx U Ui e hf] :
    ric hf PJ 0 0 = 3 * U1 * U1 * Ui * Ui * hf - 3 * U2 * Ui * hf - D 0 0 * U1 * Ui * e * hf * hf - D 0 3 * U1 * Ui * e * hf * hf - D 0 5 * U1 * Ui * e * hf * hf - DD 0 0 0 * e * hf - DD 0 0 3 * e * hf - DD 0 0 5 * e * hf ∧
    ric hf PJ 0 1 = DD 2 0 1 * e * hf + DD 3 0 2 * e * hf - DD 1 0 3 * e * hf - DD 1 0 5 * e * hf ∧
    ric hf PJ 0 2 = DD 1 0 1 * e * hf + DD 3 0 4 * e * hf - DD 2 0 0 * e * hf - DD 2 0 5 * e * hf ∧
    ric hf PJ 0 3 = DD 1 0 2 * e * hf + DD 2 0 4 * e * hf - DD 3 0 0 * e * hf - DD 3 0 3 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc ric using (-D 0 0 * D 0 0 * hf * hf - D 0 1 * D 0 1 * hf - D 0 2 * D 0 2 * hf - D 0 3 * D 0 3 * hf * hf - D 0 4 * D 0 4 * hf - D 0 5 * D 0 5 * hf * hf) * c.he + (-D 0 1 * D 0 1 * e * e * hf - D 0 2 * D 0 2 * e * e * hf - D 0 4 * D 0 4 * e * e * hf) * c.hh
  · fr_calc ric using (D 0 0 * D 1 3 * hf * hf + D 0 0 * D 1 5 * hf * hf + D 0 1 * D 2 0 * hf * hf + D 0 1 * D 2 3 * hf * hf + D 0 1 * D 2 5 * hf * hf + D 0 2 * D 3 0 * hf * hf + D 0 2 * D 3 3 * hf * hf + D 0 2 * D 3 5 * hf * hf + D 0 2 * P 1 * hf + D 0 4 * P 3 * hf + D 0 5 * P 4 * hf - D 0 1 * D 1 1 * hf - D 0 1 * P 2 * hf - D 0 2 * D 1 2 * hf - D 0 3 * D 1 3 * hf * hf - D 0 3 * P 4 * hf - D 0 4 * D 1 4 * hf - D 0 4 * P 5 * hf - D 0 5 * D 1 5 * hf * hf) * c.he + (-D 0 4 * D 1 4 * e * e * hf) * c.hh
  · fr_calc ric using (D 0 0 * P 2 * hf + D 0 1 * D 1 0 * hf * hf + D 0 1 * D 1 3 * hf * hf + D 0 1 * D 1 5 * hf * hf + D 0 1 * P 4 * hf + D 0 2 * P 5 * hf + D 0 3 * D 2 0 * hf * hf + D 0 3 * D 2 5 * hf * hf + D 0 4 * D 3 0 * hf * hf + D 0 4 * D 3 3 * hf * hf + D 0 4 * D 3 5 * hf * hf - D 0 0 * D 2 0 * hf * hf - D 0 1 * D 2 1 * hf - D 0 2 * D 2 2 * hf - D 0 2 * P 0 * hf - D 0 4 * D 2 4 * hf - D 0 4 * P 1 * hf - D 0 5 * D 2 5 * hf * hf - D 0 5 * P 2 * hf) * c.he + (-D 0 2 * D 2 2 * e * e * hf) * c.hh
  · fr_calc ric using (D 0 1 * P 0 * hf + D 0 2 * D 1 0 * hf * hf + D 0 2 * D 1 3 * hf * hf + D 0 2 * D 1 5 * hf * hf + D 0 3 * P 1 * hf + D 0 4 * D 2 0 * hf * hf + D 0 4 * D 2 3 * hf * hf + D 0 4 * D 2 5 * hf * hf + D 0 4 * P 2 * hf + D 0 5 * D 3 0 * hf * hf + D 0 5 * D 3 3 * hf * hf - D 0 0 * D 3 0 * hf * hf - D 0 0 * P 1 * hf - D 0 1 * D 3 1 * hf - D 0 1 * P 3 * hf - D 0 2 * D 3 2 * hf - D 0 2 * P 4 * hf - D 0 3 * D 3 3 * hf * hf - D 0 4 * D 3 4 * hf) * c.he + (-D 0 1 * D 3 1 * e * e * hf) * c.hh

@[frame_ein]
theorem ric_v1 [c : Ctx U Ui e hf] :
    ric hf PJ 1 0 = DD 1 0 0 * e * hf + DD 2 0 1 * e * hf + DD 3 0 2 * e * hf - DD 0 1 0 * e * hf - DD 0 1 3 * e * hf - DD 0 1 5 * e * hf ∧
    ric hf PJ 1 1 = 2 + 3 * D 0 0 * U1 * Ui * e * hf * hf + 4 * D 2 2 * e + 4 * P 0 * e + D 0 3 * U1 * Ui * e * hf * hf + D 0 5 * U1 * Ui * e * hf * hf + DD 0 0 0 * e * hf + DD 2 1 1 * e + DD 3 1 2 * e + P 0 * U2 * Ui * e * hf + U2 * Ui * hf - 2 * P 3 * e - 2 * P 5 * e - 4 * D 3 1 * e - DD 1 1 3 * e * hf - DD 1 1 5 * e * hf - DD 2 2 0 * e * hf - DD 3 3 0 * e * hf ∧
    ric hf PJ 1 2 = 2 * D 2 4 * e + 5 * D 3 0 * e * hf + 6 * P 1 * e + D 0 1 * U1 * Ui * e * hf + D 3 5 * e * hf + DD 0 0 1 * e * hf + DD 1 2 0 * e * hf + DD 3 1 4 * e * hf + DD 3 2 2 * e * hf + P 1 * U2 * Ui * e * hf - 2 * D 1 2 * e - 3 * D 3 3 * e * hf - DD 2 1 0 * e * hf - DD 2 1 5 * e * hf - DD 3 3 1 * e * hf ∧
    ric hf PJ 1 3 = 2 * D 1 1 * e + 3 * D 2 5 * e * hf + 6 * P 2 * e + D 0 2 * U1 * Ui * e * hf + DD 0 0 2 * e * hf + DD 1 3 0 * e * hf + DD 2 1 4 * e * hf + DD 2 3 1 * e * hf + P 2 * U2 * Ui * e * hf - 2 * D 3 4 * e - 5 * D 2 0 * e * hf - D 2 3 * e * hf - DD 2 2 2 * e * hf - DD 3 1 0 * e * hf - DD 3 1 3 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc ric using (D 0 0 * D 1 3 * hf * hf + D 0 0 * D 1 5 * hf * hf + D 0 1 * D 2 0 * hf * hf + D 0 1 * D 2 3 * hf * hf + D 0 1 * D 2 5 * hf * hf + D 0 2 * D 3 0 * hf * hf + D 0 2 * D 3 3 * hf * hf + D 0 2 * D 3 5 * hf * hf + D 0 2 * P 1 * hf + D 0 4 * P 3 * hf + D 0 5 * P 4 * hf - D 0 1 * D 1 1 * hf - D 0 1 * P 2 * hf - D 0 2 * D 1 2 * hf - D 0 3 * D 1 3 * hf * hf - D 0 3 * P 4 * hf - D 0 4 * D 1 4 * hf - D 0 4 * P 5 * hf - D 0 5 * D 1 5 * hf * hf) * c.he + (-D 0 4 * D 1 4 * e * e * hf) * c.hh
  · fr_calc ric using (2 * D 1 1 * P 2 + 2 * D 2 2 * P 0 + 2 * D 3 0 * P 1 + 2 * P 0 * P 0 + 2 * P 3 * P 5 + 4 * P 1 * P 1 + 4 * P 2 * P 2 + D 0 0 * D 0 3 * hf * hf + D 0 0 * D 0 5 * hf * hf + D 0 3 * P 0 * U1 * Ui * hf * hf + D 0 5 * P 0 * U1 * Ui * hf * hf + D 1 0 * D 1 3 * hf * hf + D 1 0 * D 1 5 * hf * hf + D 1 1 * D 2 3 * hf + D 1 1 * D 2 5 * hf + D 1 2 * D 3 3 * hf + D 1 2 * D 3 5 * hf + D 1 4 * P 3 + D 1 5 * P 4 + D 2 0 * D 2 0 * hf * hf + D 2 2 * D 2 2 * hf + D 2 3 * P 2 + D 2 5 * P 2 + D 3 0 * D 3 0 * hf * hf + D 3 1 * D 3 1 * hf + D 3 1 * P 3 + D 3 1 * P 5 - 2 * D 1 2 * P 1 - 2 * D 2 0 * P 2 - 2 * D 3 1 * P 0 - 2 * P 0 * P 3 - 2 * P 0 * P 5 - 2 * P 4 * P 4 - D 0 0 * D 0 0 * hf * hf - D 0 0 * P 0 * U1 * Ui * hf * hf - D 0 1 * D 0 1 * hf - D 0 1 * P 1 * U1 * Ui * hf - D 0 2 * D 0 2 * hf - D 0 2 * P 2 * U1 * Ui * hf - D 1 1 * D 2 0 * hf - D 1 2 * D 3 0 * hf - D 1 3 * D 1 3 * hf * hf - D 1 3 * P 4 - D 1 4 * D 1 4 * hf - D 1 4 * P 5 - D 1 5 * D 1 5 * hf * hf - D 2 0 * D 2 3 * hf * hf - D 2 0 * D 2 5 * hf * hf - D 2 2 * D 3 1 - D 2 2 * P 3 - D 2 2 * P 5 - D 3 0 * D 3 3 * hf * hf - D 3 0 * D 3 5 * hf * hf - D 3 3 * P 1 - D 3 5 * P 1) * c.he + (2 * D 2 2 * P 0 * e * e + 2 * D 2 2 * e + 2 * D 3 0 * P 1 * e * e + D 1 4 * P 3 * e * e + D 1 5 * P 4 * e * e + D 2 2 * D 2 2 * e * e * hf + D 2 3 * P 2 * e * e + D 2 5 * P 2 * e * e + D 3 1 * D 3 1 * e * e * hf + D 3 1 * P 3 * e * e + D 3 1 * P 5 * e * e + P 0 * U1 * U1 * Ui * Ui * e * hf + U1 * U1 * Ui * Ui * hf - 2 * D 2 0 * P 2 * e * e - 2 * D 2 2 * D 3 1 * e * e * hf - 2 * D 3 1 * P 0 * e * e - 2 * D 3 1 * e - D 0 0 * U1 * Ui * e * hf - D 0 1 * D 0 1 * e * e * hf - D 0 1 * P 1 * U1 * Ui * e * e * hf - D 0 2 * D 0 2 * e * e * hf - D 0 2 * P 2 * U1 * Ui * e * e * hf - D 1 3 * P 4 * e * e - D 1 4 * D 1 4 * e * e * hf - D 1 4 * P 5 * e * e - D 2 2 * D 3 1 * e * e - D 2 2 * P 3 * e * e - D 2 2 * P 5 * e * e - D 3 3 * P 1 * e * e - D 3 5 * P 1 * e * e) * c.hh
  · fr_calc ric using (2 * D 1 1 * P 4 + 2 * D 2 2 * P 1 + 2 * P 0 * P 1 + 2 * P 1 * P 3 + 6 * P 2 * P 4 + D 0 1 * D 0 5 * hf * hf + D 0 5 * P 1 * U1 * Ui * hf * hf + D 1 1 * D 1 3 * hf + D 1 2 * D 1 4 * hf + D 1 2 * P 5 + D 1 3 * D 2 5 * hf * hf + D 1 3 * P 2 + D 1 4 * D 3 3 * hf * hf + D 1 4 * D 3 5 * hf * hf + D 1 5 * D 2 0 * hf * hf + D 2 0 * D 2 1 * hf + D 2 2 * D 2 4 * hf + D 2 2 * D 3 0 * hf * hf + D 2 2 * D 3 5 * hf * hf + D 2 4 * P 0 + D 2 5 * P 4 + D 3 0 * D 3 1 * hf * hf + D 3 0 * P 3 * hf + D 3 1 * D 3 3 * hf * hf + D 3 3 * P 5 * hf + D 3 5 * P 0 * hf - 2 * D 1 4 * P 1 - 2 * D 2 1 * P 2 - 4 * P 1 * P 5 - D 0 0 * D 0 1 * hf * hf - D 0 1 * D 0 3 * hf * hf - D 0 1 * P 0 * U1 * Ui * hf * hf - D 0 1 * P 3 * U1 * Ui * hf * hf - D 0 2 * D 0 4 * hf - D 0 2 * P 4 * U1 * Ui * hf * hf - D 0 4 * P 2 * U1 * Ui * hf * hf - D 1 1 * D 2 1 - D 1 2 * D 2 2 * hf - D 1 2 * D 3 1 * hf - D 1 2 * P 3 - D 1 4 * D 2 4 * hf - D 1 4 * D 3 0 * hf * hf - D 1 5 * D 2 5 * hf * hf - D 1 5 * P 2 - D 2 0 * P 4 - D 2 2 * D 3 3 * hf * hf - D 2 4 * D 3 1 * hf - D 2 4 * P 5 - D 3 0 * P 5 * hf - D 3 1 * D 3 5 * hf * hf - D 3 3 * P 0 * hf - D 3 5 * P 3 * hf) * c.he + (2 * D 2 2 * P 1 * e * e + D 1 3 * P 2 * e * e + D 2 5 * P 4 * e * e + D 3 3 * e + P 1 * U1 * U1 * Ui * Ui * e * hf - 2 * D 1 4 * P 1 * e * e - D 0 2 * D 0 4 * e * e * hf - D 1 5 * P 2 * e * e - D 2 0 * P 4 * e * e - D 3 0 * e) * c.hh
  · fr_calc ric using (2 * D 1 4 * P 2 + 2 * D 3 2 * P 1 + 2 * P 0 * P 2 + 2 * P 2 * P 5 + 6 * P 1 * P 4 + D 0 2 * D 0 3 * hf * hf + D 0 3 * P 2 * U1 * Ui * hf * hf + D 1 1 * D 1 4 * hf + D 1 1 * P 5 + D 1 2 * D 1 5 * hf + D 1 3 * D 3 0 * hf * hf + D 1 3 * P 1 + D 1 4 * D 2 3 * hf * hf + D 1 4 * D 2 5 * hf * hf + D 1 5 * D 3 3 * hf * hf + D 2 0 * D 2 2 * hf * hf + D 2 0 * D 3 1 * hf * hf + D 2 0 * P 3 * hf + D 2 2 * D 2 5 * hf * hf + D 2 3 * D 3 1 * hf * hf + D 2 3 * P 5 * hf + D 2 5 * P 0 * hf + D 3 0 * D 3 2 * hf + D 3 0 * P 4 + D 3 1 * D 3 4 * hf + D 3 4 * P 3 - 2 * D 1 2 * P 4 - 2 * D 3 1 * P 2 - 4 * P 2 * P 3 - D 0 0 * D 0 2 * hf * hf - D 0 1 * D 0 4 * hf - D 0 1 * P 4 * U1 * Ui * hf * hf - D 0 2 * D 0 5 * hf * hf - D 0 2 * P 0 * U1 * Ui * hf * hf - D 0 2 * P 5 * U1 * Ui * hf * hf - D 0 4 * P 1 * U1 * Ui * hf * hf - D 1 1 * D 2 2 * hf - D 1 1 * D 3 1 * hf - D 1 1 * P 3 - D 1 2 * D 3 2 - D 1 3 * D 3 3 * hf * hf - D 1 4 * D 2 0 * hf * hf - D 1 4 * D 3 4 * hf - D 1 5 * P 1 - D 2 0 * P 5 * hf - D 2 2 * D 2 3 * hf * hf - D 2 2 * D 3 4 * hf - D 2 3 * P 0 * hf - D 2 5 * D 3 1 * hf * hf - D 2 5 * P 3 * hf - D 3 3 * P 4 - D 3 4 * P 0) * c.he + (2 * D 1 4 * P 2 * e * e + D 1 3 * P 1 * e * e + D 2 0 * e + D 3 0 * P 4 * e * e + P 2 * U1 * U1 * Ui * Ui * e * hf - 2 * D 3 1 * P 2 * e * e - D 0 1 * D 0 4 * e * e * hf - D 1 5 * P 1 * e * e - D 2 5 * e - D 3 3 * P 4 * e * e) * c.hh

@[frame_ein]
theorem ric_v2 [c : Ctx U Ui e hf] :
    ric hf PJ 2 0 = DD 1 0 1 * e * hf + DD 2 0 3 * e * hf + DD 3 0 4 * e * hf - DD 0 2 0 * e * hf - DD 0 2 3 * e * hf - DD 0 2 5 * e * hf ∧
    ric hf PJ 2 1 = 2 * D 2 4 * e + 3 * D 3 0 * e * hf + 6 * P 1 * e + D 0 1 * U1 * Ui * e * hf + DD 0 0 1 * e * hf + DD 2 1 3 * e * hf + DD 3 1 4 * e * hf + DD 3 2 2 * e * hf + P 1 * U2 * Ui * e * hf - 2 * D 1 2 * e - 5 * D 3 3 * e * hf - D 3 5 * e * hf - DD 1 2 3 * e * hf - DD 1 2 5 * e * hf - DD 3 3 1 * e * hf ∧
    ric hf PJ 2 2 = 2 + 3 * D 0 3 * U1 * Ui * e * hf * hf + 4 * D 3 1 * e + 4 * P 3 * e + D 0 0 * U1 * Ui * e * hf * hf + D 0 5 * U1 * Ui * e * hf * hf + DD 0 0 3 * e * hf + DD 1 2 1 * e + DD 3 2 4 * e + P 3 * U2 * Ui * e * hf + U2 * Ui * hf - 2 * P 0 * e - 2 * P 5 * e - 4 * D 1 4 * e - DD 1 1 3 * e * hf - DD 2 2 0 * e * hf - DD 2 2 5 * e * hf - DD 3 3 3 * e * hf ∧
    ric hf PJ 2 3 = 2 * D 3 2 * e + 5 * D 1 3 * e * hf + 6 * P 4 * e + D 0 4 * U1 * Ui * e * hf + D 1 0 * e * hf + DD 0 0 4 * e * hf + DD 1 2 2 * e * hf + DD 1 3 1 * e * hf + DD 2 3 3 * e * hf + P 4 * U2 * Ui * e * hf - 2 * D 2 1 * e - 3 * D 1 5 * e * hf - DD 1 1 4 * e * hf - DD 3 2 0 * e * hf - DD 3 2 3 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc ric using (D 0 0 * P 2 * hf + D 0 1 * D 1 0 * hf * hf + D 0 1 * D 1 3 * hf * hf + D 0 1 * D 1 5 * hf * hf + D 0 1 * P 4 * hf + D 0 2 * P 5 * hf + D 0 3 * D 2 0 * hf * hf + D 0 3 * D 2 5 * hf * hf + D 0 4 * D 3 0 * hf * hf + D 0 4 * D 3 3 * hf * hf + D 0 4 * D 3 5 * hf * hf - D 0 0 * D 2 0 * hf * hf - D 0 1 * D 2 1 * hf - D 0 2 * D 2 2 * hf - D 0 2 * P 0 * hf - D 0 4 * D 2 4 * hf - D 0 4 * P 1 * hf - D 0 5 * D 2 5 * hf * hf - D 0 5 * P 2 * hf) * c.he + (-D 0 2 * D 2 2 * e * e * hf) * c.hh
  · fr_calc ric using (2 * D 1 1 * P 4 + 2 * D 2 2 * P 1 + 2 * P 0 * P 1 + 2 * P 1 * P 3 + 6 * P 2 * P 4 + D 0 1 * D 0 5 * hf * hf + D 0 5 * P 1 * U1 * Ui * hf * hf + D 1 1 * D 1 3 * hf + D 1 2 * D 1 4 * hf + D 1 2 * P 5 + D 1 3 * D 2 5 * hf * hf + D 1 3 * P 2 + D 1 4 * D 3 3 * hf * hf + D 1 4 * D 3 5 * hf * hf + D 1 5 * D 2 0 * hf * hf + D 2 0 * D 2 1 * hf + D 2 2 * D 2 4 * hf + D 2 2 * D 3 0 * hf * hf + D 2 2 * D 3 5 * hf * hf + D 2 4 * P 0 + D 2 5 * P 4 + D 3 0 * D 3 1 * hf * hf + D 3 0 * P 3 * hf + D 3 1 * D 3 3 * hf * hf + D 3 3 * P 5 * hf + D 3 5 * P 0 * hf - 2 * D 1 4 * P 1 - 2 * D 2 1 * P 2 - 4 * P 1 * P 5 - D 0 0 * D 0 1 * hf * hf - D 0 1 * D 0 3 * hf * hf - D 0 1 * P 0 * U1 * Ui * hf * hf - D 0 1 * P 3 * U1 * Ui * hf * hf - D 0 2 * D 0 4 * hf - D 0 2 * P 4 * U1 * Ui * hf * hf - D 0 4 * P 2 * U1 * Ui * hf * hf - D 1 1 * D 2 1 - D 1 2 * D 2 2 * hf - D 1 2 * D 3 1 * hf - D 1 2 * P 3 - D 1 4 * D 2 4 * hf - D 1 4 * D 3 0 * hf * hf - D 1 5 * D 2 5 * hf * hf - D 1 5 * P 2 - D 2 0 * P 4 - D 2 2 * D 3 3 * hf * hf - D 2 4 * D 3 1 * hf - D 2 4 * P 5 - D 3 0 * P 5 * hf - D 3 1 * D 3 5 * hf * hf - D 3 3 * P 0 * hf - D 3 5 * P 3 * hf) * c.he + (2 * D 2 2 * P 1 * e * e + D 1 3 * P 2 * e * e + D 2 5 * P 4 * e * e + D 3 3 * e + P 1 * U1 * U1 * Ui * Ui * e * hf - 2 * D 1 4 * P 1 * e * e - D 0 2 * D 0 4 * e * e * hf - D 1 5 * P 2 * e * e - D 2 0 * P 4 * e * e - D 3 0 * e) * c.hh
  · fr_calc ric using (2 * D 1 3 * P 4 + 2 * D 2 4 * P 1 + 2 * D 3 1 * P 3 + 2 * P 0 * P 5 + 2 * P 3 * P 3 + 4 * P 1 * P 1 + 4 * P 4 * P 4 + D 0 0 * D 0 3 * hf * hf + D 0 0 * P 3 * U1 * Ui * hf * hf + D 0 3 * D 0 5 * hf * hf + D 0 5 * P 3 * U1 * Ui * hf * hf + D 1 0 * D 2 1 * hf + D 1 3 * D 1 3 * hf * hf + D 1 4 * D 1 4 * hf + D 1 4 * P 0 + D 1 4 * P 5 + D 1 5 * D 2 1 * hf + D 2 0 * D 2 3 * hf * hf + D 2 0 * P 2 + D 2 2 * P 5 + D 2 3 * D 2 5 * hf * hf + D 2 4 * D 3 0 * hf + D 2 4 * D 3 5 * hf + D 3 0 * P 1 + D 3 1 * D 3 1 * hf + D 3 3 * D 3 3 * hf * hf + D 3 5 * P 1 - 2 * D 1 4 * P 3 - 2 * D 2 1 * P 4 - 2 * D 3 3 * P 1 - 2 * P 0 * P 3 - 2 * P 2 * P 2 - 2 * P 3 * P 5 - D 0 1 * D 0 1 * hf - D 0 1 * P 1 * U1 * Ui * hf - D 0 3 * D 0 3 * hf * hf - D 0 3 * P 3 * U1 * Ui * hf * hf - D 0 4 * D 0 4 * hf - D 0 4 * P 4 * U1 * Ui * hf - D 1 0 * D 1 3 * hf * hf - D 1 0 * P 4 - D 1 3 * D 1 5 * hf * hf - D 1 3 * D 2 1 * hf - D 1 4 * D 3 1 - D 1 5 * P 4 - D 2 0 * D 2 0 * hf * hf - D 2 2 * D 2 2 * hf - D 2 2 * P 0 - D 2 4 * D 3 3 * hf - D 2 5 * D 2 5 * hf * hf - D 2 5 * P 2 - D 3 0 * D 3 3 * hf * hf - D 3 1 * P 0 - D 3 1 * P 5 - D 3 3 * D 3 5 * hf * hf) * c.he + (2 * D 1 3 * P 4 * e * e + 2 * D 3 1 * P 3 * e * e + 2 * D 3 1 * e + D 1 4 * D 1 4 * e * e * hf + D 1 4 * P 0 * e * e + D 1 4 * P 5 * e * e + D 2 0 * P 2 * e * e + D 2 2 * P 5 * e * e + D 3 0 * P 1 * e * e + D 3 1 * D 3 1 * e * e * hf + D 3 5 * P 1 * e * e + P 3 * U1 * U1 * Ui * Ui * e * hf + U1 * U1 * Ui * Ui * hf - 2 * D 1 4 * D 3 1 * e * e * hf - 2 * D 1 4 * P 3 * e * e - 2 * D 1 4 * e - 2 * D 3 3 * P 1 * e * e - D 0 1 * D 0 1 * e * e * hf - D 0 1 * P 1 * U1 * Ui * e * e * hf - D 0 3 * U1 * Ui * e * hf - D 0 4 * D 0 4 * e * e * hf - D 0 4 * P 4 * U1 * Ui * e * e * hf - D 1 0 * P 4 * e * e - D 1 4 * D 3 1 * e * e - D 1 5 * P 4 * e * e - D 2 2 * D 2 2 * e * e * hf - D 2 2 * P 0 * e * e - D 2 5 * P 2 * e * e - D 3 1 * P 0 * e * e - D 3 1 * P 5 * e * e) * c.hh
  · fr_calc ric using (2 * D 2 4 * P 2 + 2 * D 3 1 * P 4 + 2 * P 3 * P 4 + 2 * P 4 * P 5 + 6 * P 1 * P 2 + D 0 0 * D 0 4 * hf * hf + D 0 0 * P 4 * U1 * Ui * hf * hf + D 1 0 * D 2 2 * hf * hf + D 1 0 * D 3 1 * hf * hf + D 1 0 * P 3 * hf + D 1 3 * D 1 4 * hf * hf + D 1 3 * D 3 1 * hf * hf + D 1 3 * P 5 * hf + D 1 4 * D 1 5 * hf * hf + D 1 5 * D 2 2 * hf * hf + D 1 5 * P 0 * hf + D 2 0 * D 3 3 * hf * hf + D 2 1 * D 2 2 * hf + D 2 1 * P 0 + D 2 4 * D 2 5 * hf + D 2 5 * D 3 0 * hf * hf + D 2 5 * P 1 + D 3 0 * P 2 + D 3 1 * D 3 2 * hf + D 3 2 * P 3 + D 3 3 * D 3 4 * hf - 2 * D 2 2 * P 4 - 2 * D 3 4 * P 1 - 4 * P 0 * P 4 - D 0 1 * D 0 2 * hf - D 0 1 * P 2 * U1 * Ui * hf * hf - D 0 2 * P 1 * U1 * Ui * hf * hf - D 0 3 * D 0 4 * hf * hf - D 0 4 * D 0 5 * hf * hf - D 0 4 * P 3 * U1 * Ui * hf * hf - D 0 4 * P 5 * U1 * Ui * hf * hf - D 1 0 * D 1 4 * hf * hf - D 1 0 * P 5 * hf - D 1 3 * D 2 2 * hf * hf - D 1 3 * P 0 * hf - D 1 4 * D 2 1 * hf - D 1 4 * D 3 2 * hf - D 1 5 * D 3 1 * hf * hf - D 1 5 * P 3 * hf - D 2 0 * D 3 0 * hf * hf - D 2 0 * P 1 - D 2 1 * D 3 1 * hf - D 2 1 * P 5 - D 2 2 * D 3 2 * hf - D 2 4 * D 3 4 - D 3 2 * P 0 - D 3 3 * P 2) * c.he + (2 * D 3 1 * P 4 * e * e + D 1 5 * e + D 2 5 * P 1 * e * e + D 3 0 * P 2 * e * e + P 4 * U1 * U1 * Ui * Ui * e * hf - 2 * D 2 2 * P 4 * e * e - D 0 1 * D 0 2 * e * e * hf - D 1 3 * e - D 2 0 * P 1 * e * e - D 3 3 * P 2 * e * e) * c.hh

@[frame_ein]
theorem ric_v3 [c : Ctx U Ui e hf] :
    ric hf PJ 3 0 = DD 1 0 2 * e * hf + DD 2 0 4 * e * hf + DD 3 0 5 * e * hf - DD 0 3 0 * e * hf - DD 0 3 3 * e * hf - DD 0 3 5 * e * hf ∧
    ric hf PJ 3 1 = 2 * D 1 1 * e + 5 * D 2 5 * e * hf + 6 * P 2 * e + D 0 2 * U1 * Ui * e * hf + D 2 3 * e * hf + DD 0 0 2 * e * hf + DD 2 1 4 * e * hf + DD 2 3 1 * e * hf + DD 3 1 5 * e * hf + P 2 * U2 * Ui * e * hf - 2 * D 3 4 * e - 3 * D 2 0 * e * hf - DD 1 3 3 * e * hf - DD 1 3 5 * e * hf - DD 2 2 2 * e * hf ∧
    ric hf PJ 3 2 = 2 * D 3 2 * e + 3 * D 1 3 * e * hf + 6 * P 4 * e + D 0 4 * U1 * Ui * e * hf + DD 0 0 4 * e * hf + DD 1 2 2 * e * hf + DD 1 3 1 * e * hf + DD 3 2 5 * e * hf + P 4 * U2 * Ui * e * hf - 2 * D 2 1 * e - 5 * D 1 5 * e * hf - D 1 0 * e * hf - DD 1 1 4 * e * hf - DD 2 3 0 * e * hf - DD 2 3 5 * e * hf ∧
    ric hf PJ 3 3 = 2 + 3 * D 0 5 * U1 * Ui * e * hf * hf + 4 * D 1 4 * e + 4 * P 5 * e + D 0 0 * U1 * Ui * e * hf * hf + D 0 3 * U1 * Ui * e * hf * hf + DD 0 0 5 * e * hf + DD 1 3 2 * e + DD 2 3 4 * e + P 5 * U2 * Ui * e * hf + U2 * Ui * hf - 2 * P 0 * e - 2 * P 3 * e - 4 * D 2 2 * e - DD 1 1 5 * e * hf - DD 2 2 5 * e * hf - DD 3 3 0 * e * hf - DD 3 3 3 * e * hf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc ric using (D 0 1 * P 0 * hf + D 0 2 * D 1 0 * hf * hf + D 0 2 * D 1 3 * hf * hf + D 0 2 * D 1 5 * hf * hf + D 0 3 * P 1 * hf + D 0 4 * D 2 0 * hf * hf + D 0 4 * D 2 3 * hf * hf + D 0 4 * D 2 5 * hf * hf + D 0 4 * P 2 * hf + D 0 5 * D 3 0 * hf * hf + D 0 5 * D 3 3 * hf * hf - D 0 0 * D 3 0 * hf * hf - D 0 0 * P 1 * hf - D 0 1 * D 3 1 * hf - D 0 1 * P 3 * hf - D 0 2 * D 3 2 * hf - D 0 2 * P 4 * hf - D 0 3 * D 3 3 * hf * hf - D 0 4 * D 3 4 * hf) * c.he + (-D 0 1 * D 3 1 * e * e * hf) * c.hh
  · fr_calc ric using (2 * D 1 4 * P 2 + 2 * D 3 2 * P 1 + 2 * P 0 * P 2 + 2 * P 2 * P 5 + 6 * P 1 * P 4 + D 0 2 * D 0 3 * hf * hf + D 0 3 * P 2 * U1 * Ui * hf * hf + D 1 1 * D 1 4 * hf + D 1 1 * P 5 + D 1 2 * D 1 5 * hf + D 1 3 * D 3 0 * hf * hf + D 1 3 * P 1 + D 1 4 * D 2 3 * hf * hf + D 1 4 * D 2 5 * hf * hf + D 1 5 * D 3 3 * hf * hf + D 2 0 * D 2 2 * hf * hf + D 2 0 * D 3 1 * hf * hf + D 2 0 * P 3 * hf + D 2 2 * D 2 5 * hf * hf + D 2 3 * D 3 1 * hf * hf + D 2 3 * P 5 * hf + D 2 5 * P 0 * hf + D 3 0 * D 3 2 * hf + D 3 0 * P 4 + D 3 1 * D 3 4 * hf + D 3 4 * P 3 - 2 * D 1 2 * P 4 - 2 * D 3 1 * P 2 - 4 * P 2 * P 3 - D 0 0 * D 0 2 * hf * hf - D 0 1 * D 0 4 * hf - D 0 1 * P 4 * U1 * Ui * hf * hf - D 0 2 * D 0 5 * hf * hf - D 0 2 * P 0 * U1 * Ui * hf * hf - D 0 2 * P 5 * U1 * Ui * hf * hf - D 0 4 * P 1 * U1 * Ui * hf * hf - D 1 1 * D 2 2 * hf - D 1 1 * D 3 1 * hf - D 1 1 * P 3 - D 1 2 * D 3 2 - D 1 3 * D 3 3 * hf * hf - D 1 4 * D 2 0 * hf * hf - D 1 4 * D 3 4 * hf - D 1 5 * P 1 - D 2 0 * P 5 * hf - D 2 2 * D 2 3 * hf * hf - D 2 2 * D 3 4 * hf - D 2 3 * P 0 * hf - D 2 5 * D 3 1 * hf * hf - D 2 5 * P 3 * hf - D 3 3 * P 4 - D 3 4 * P 0) * c.he + (2 * D 1 4 * P 2 * e * e + D 1 3 * P 1 * e * e + D 2 0 * e + D 3 0 * P 4 * e * e + P 2 * U1 * U1 * Ui * Ui * e * hf - 2 * D 3 1 * P 2 * e * e - D 0 1 * D 0 4 * e * e * hf - D 1 5 * P 1 * e * e - D 2 5 * e - D 3 3 * P 4 * e * e) * c.hh
  · fr_calc ric using (2 * D 2 4 * P 2 + 2 * D 3 1 * P 4 + 2 * P 3 * P 4 + 2 * P 4 * P 5 + 6 * P 1 * P 2 + D 0 0 * D 0 4 * hf * hf + D 0 0 * P 4 * U1 * Ui * hf * hf + D 1 0 * D 2 2 * hf * hf + D 1 0 * D 3 1 * hf * hf + D 1 0 * P 3 * hf + D 1 3 * D 1 4 * hf * hf + D 1 3 * D 3 1 * hf * hf + D 1 3 * P 5 * hf + D 1 4 * D 1 5 * hf * hf + D 1 5 * D 2 2 * hf * hf + D 1 5 * P 0 * hf + D 2 0 * D 3 3 * hf * hf + D 2 1 * D 2 2 * hf + D 2 1 * P 0 + D 2 4 * D 2 5 * hf + D 2 5 * D 3 0 * hf * hf + D 2 5 * P 1 + D 3 0 * P 2 + D 3 1 * D 3 2 * hf + D 3 2 * P 3 + D 3 3 * D 3 4 * hf - 2 * D 2 2 * P 4 - 2 * D 3 4 * P 1 - 4 * P 0 * P 4 - D 0 1 * D 0 2 * hf - D 0 1 * P 2 * U1 * Ui * hf * hf - D 0 2 * P 1 * U1 * Ui * hf * hf - D 0 3 * D 0 4 * hf * hf - D 0 4 * D 0 5 * hf * hf - D 0 4 * P 3 * U1 * Ui * hf * hf - D 0 4 * P 5 * U1 * Ui * hf * hf - D 1 0 * D 1 4 * hf * hf - D 1 0 * P 5 * hf - D 1 3 * D 2 2 * hf * hf - D 1 3 * P 0 * hf - D 1 4 * D 2 1 * hf - D 1 4 * D 3 2 * hf - D 1 5 * D 3 1 * hf * hf - D 1 5 * P 3 * hf - D 2 0 * D 3 0 * hf * hf - D 2 0 * P 1 - D 2 1 * D 3 1 * hf - D 2 1 * P 5 - D 2 2 * D 3 2 * hf - D 2 4 * D 3 4 - D 3 2 * P 0 - D 3 3 * P 2) * c.he + (2 * D 3 1 * P 4 * e * e + D 1 5 * e + D 2 5 * P 1 * e * e + D 3 0 * P 2 * e * e + P 4 * U1 * U1 * Ui * Ui * e * hf - 2 * D 2 2 * P 4 * e * e - D 0 1 * D 0 2 * e * e * hf - D 1 3 * e - D 2 0 * P 1 * e * e - D 3 3 * P 2 * e * e) * c.hh
  · fr_calc ric using (2 * D 1 4 * P 5 + 2 * D 2 5 * P 2 + 2 * D 3 2 * P 4 + 2 * P 0 * P 3 + 2 * P 5 * P 5 + 4 * P 2 * P 2 + 4 * P 4 * P 4 + D 0 0 * D 0 5 * hf * hf + D 0 0 * P 5 * U1 * Ui * hf * hf + D 0 3 * D 0 5 * hf * hf + D 0 3 * P 5 * U1 * Ui * hf * hf + D 1 0 * D 3 2 * hf + D 1 0 * P 4 + D 1 3 * D 3 2 * hf + D 1 3 * P 4 + D 1 4 * D 1 4 * hf + D 1 5 * D 1 5 * hf * hf + D 2 0 * D 3 4 * hf + D 2 2 * D 2 2 * hf + D 2 2 * P 0 + D 2 2 * P 3 + D 2 3 * D 3 4 * hf + D 2 5 * D 2 5 * hf * hf + D 3 0 * D 3 5 * hf * hf + D 3 1 * P 0 + D 3 3 * D 3 5 * hf * hf + D 3 3 * P 1 - 2 * D 1 5 * P 4 - 2 * D 2 2 * P 5 - 2 * D 3 4 * P 2 - 2 * P 0 * P 5 - 2 * P 1 * P 1 - 2 * P 3 * P 5 - D 0 2 * D 0 2 * hf - D 0 2 * P 2 * U1 * Ui * hf - D 0 4 * D 0 4 * hf - D 0 4 * P 4 * U1 * Ui * hf - D 0 5 * D 0 5 * hf * hf - D 0 5 * P 5 * U1 * Ui * hf * hf - D 1 0 * D 1 5 * hf * hf - D 1 3 * D 1 5 * hf * hf - D 1 4 * D 2 2 - D 1 4 * P 0 - D 1 4 * P 3 - D 1 5 * D 3 2 * hf - D 2 0 * D 2 5 * hf * hf - D 2 0 * P 2 - D 2 3 * D 2 5 * hf * hf - D 2 3 * P 2 - D 2 5 * D 3 4 * hf - D 3 0 * D 3 0 * hf * hf - D 3 0 * P 1 - D 3 1 * D 3 1 * hf - D 3 1 * P 3 - D 3 3 * D 3 3 * hf * hf) * c.he + (2 * D 1 4 * P 5 * e * e + 2 * D 1 4 * e + 2 * D 2 5 * P 2 * e * e + D 1 0 * P 4 * e * e + D 1 3 * P 4 * e * e + D 1 4 * D 1 4 * e * e * hf + D 2 2 * D 2 2 * e * e * hf + D 2 2 * P 0 * e * e + D 2 2 * P 3 * e * e + D 3 1 * P 0 * e * e + D 3 3 * P 1 * e * e + P 5 * U1 * U1 * Ui * Ui * e * hf + U1 * U1 * Ui * Ui * hf - 2 * D 1 4 * D 2 2 * e * e * hf - 2 * D 1 5 * P 4 * e * e - 2 * D 2 2 * P 5 * e * e - 2 * D 2 2 * e - D 0 2 * D 0 2 * e * e * hf - D 0 2 * P 2 * U1 * Ui * e * e * hf - D 0 4 * D 0 4 * e * e * hf - D 0 4 * P 4 * U1 * Ui * e * e * hf - D 0 5 * U1 * Ui * e * hf - D 1 4 * D 2 2 * e * e - D 1 4 * P 0 * e * e - D 1 4 * P 3 * e * e - D 2 0 * P 2 * e * e - D 2 3 * P 2 * e * e - D 3 0 * P 1 * e * e - D 3 1 * D 3 1 * e * e * hf - D 3 1 * P 3 * e * e) * c.hh

end tables

/-- 種類：定理。スカラー曲率は 1 次まで背景の値のまま -/
theorem scal_lin [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    scal hf PJ = 3 * U2 * Ui * Ui + 6 * Ui - 3 * U1 * U1 * Ui * Ui * Ui * hf := by
  fr_calc scal using (3 * U1 * Ui * Ui * e * hf) * r.dt 0 + (-2 * Ui * e) * r.tr + (Ui * e) * r.ddv1 1 + (Ui * e) * r.ddv2 2 + (Ui * e) * r.ddv3 3 + (Ui * e) * r.ddt 0 0 + (-Ui * e) * r.ddt 1 1 + (-Ui * e) * r.ddt 2 2 + (-Ui * e) * r.ddt 3 3 + (4 * D 1 2 * P 1 * Ui + 4 * D 1 4 * P 3 * Ui + 4 * D 1 5 * P 4 * Ui + 4 * D 2 0 * P 2 * Ui + 4 * D 2 1 * P 4 * Ui + 4 * D 2 2 * P 5 * Ui + 4 * D 3 1 * P 0 * Ui + 4 * D 3 3 * P 1 * Ui + 4 * D 3 4 * P 2 * Ui + 4 * P 0 * P 3 * Ui + 4 * P 0 * P 5 * Ui + 4 * P 3 * P 5 * Ui + DD 1 1 3 * P 0 * Ui * hf + DD 1 1 3 * P 3 * Ui * hf + DD 1 1 4 * P 4 * Ui + DD 1 1 5 * P 0 * Ui * hf + DD 1 1 5 * P 5 * Ui * hf + DD 1 2 3 * P 1 * Ui * hf + DD 1 2 5 * P 1 * Ui * hf + DD 1 3 3 * P 2 * Ui * hf + DD 1 3 5 * P 2 * Ui * hf + DD 2 1 0 * P 1 * Ui * hf + DD 2 1 5 * P 1 * Ui * hf + DD 2 2 0 * P 0 * Ui * hf + DD 2 2 0 * P 3 * Ui * hf + DD 2 2 2 * P 2 * Ui + DD 2 2 5 * P 3 * Ui * hf + DD 2 2 5 * P 5 * Ui * hf + DD 2 3 0 * P 4 * Ui * hf + DD 2 3 5 * P 4 * Ui * hf + DD 3 1 0 * P 2 * Ui * hf + DD 3 1 3 * P 2 * Ui * hf + DD 3 2 0 * P 4 * Ui * hf + DD 3 2 3 * P 4 * Ui * hf + DD 3 3 0 * P 0 * Ui * hf + DD 3 3 0 * P 5 * Ui * hf + DD 3 3 1 * P 1 * Ui + DD 3 3 3 * P 3 * Ui * hf + DD 3 3 3 * P 5 * Ui * hf - 12 * P 1 * P 1 * Ui - 12 * P 2 * P 2 * Ui - 12 * P 4 * P 4 * Ui - 3 * D 0 0 * P 0 * U1 * Ui * Ui * hf * hf - 3 * D 0 3 * P 3 * U1 * Ui * Ui * hf * hf - 3 * D 0 5 * P 5 * U1 * Ui * Ui * hf * hf - 4 * D 1 1 * P 2 * Ui - 4 * D 1 3 * P 4 * Ui - 4 * D 1 4 * P 5 * Ui - 4 * D 2 2 * P 0 * Ui - 4 * D 2 4 * P 1 * Ui - 4 * D 2 5 * P 2 * Ui - 4 * D 3 0 * P 1 * Ui - 4 * D 3 1 * P 3 * Ui - 4 * D 3 2 * P 4 * Ui - 4 * P 0 * P 0 * Ui - 4 * P 3 * P 3 * Ui - 4 * P 5 * P 5 * Ui - D 0 0 * P 3 * U1 * Ui * Ui * hf * hf - D 0 0 * P 5 * U1 * Ui * Ui * hf * hf - D 0 1 * P 1 * U1 * Ui * Ui - D 0 2 * P 2 * U1 * Ui * Ui - D 0 3 * P 0 * U1 * Ui * Ui * hf * hf - D 0 3 * P 5 * U1 * Ui * Ui * hf * hf - D 0 4 * P 4 * U1 * Ui * Ui - D 0 5 * P 0 * U1 * Ui * Ui * hf * hf - D 0 5 * P 3 * U1 * Ui * Ui * hf * hf - DD 0 0 0 * P 0 * Ui * hf - DD 0 0 1 * P 1 * Ui - DD 0 0 2 * P 2 * Ui - DD 0 0 3 * P 3 * Ui * hf - DD 0 0 4 * P 4 * Ui - DD 0 0 5 * P 5 * Ui * hf - DD 1 2 0 * P 1 * Ui * hf - DD 1 2 1 * P 3 * Ui - DD 1 2 2 * P 4 * Ui - DD 1 3 0 * P 2 * Ui * hf - DD 1 3 1 * P 4 * Ui - DD 1 3 2 * P 5 * Ui - DD 2 1 1 * P 0 * Ui - DD 2 1 3 * P 1 * Ui * hf - DD 2 1 4 * P 2 * Ui - DD 2 3 1 * P 2 * Ui - DD 2 3 3 * P 4 * Ui * hf - DD 2 3 4 * P 5 * Ui - DD 3 1 2 * P 0 * Ui - DD 3 1 4 * P 1 * Ui - DD 3 1 5 * P 2 * Ui * hf - DD 3 2 2 * P 1 * Ui - DD 3 2 4 * P 3 * Ui - DD 3 2 5 * P 4 * Ui * hf - P 0 * P 0 * U2 * Ui * Ui * hf - P 1 * P 1 * U2 * Ui * Ui - P 2 * P 2 * U2 * Ui * Ui - P 3 * P 3 * U2 * Ui * Ui * hf - P 4 * P 4 * U2 * Ui * Ui - P 5 * P 5 * U2 * Ui * Ui * hf) * c.he + (3 * D 0 0 * U1 * Ui * Ui * e * hf + 3 * D 0 3 * U1 * Ui * Ui * e * hf + 3 * D 0 5 * U1 * Ui * Ui * e * hf + 3 * U2 * Ui * Ui + 4 * D 1 5 * P 4 * Ui * e * e + 4 * D 2 0 * P 2 * Ui * e * e + 4 * D 3 3 * P 1 * Ui * e * e + DD 0 0 0 * Ui * e + DD 0 0 3 * Ui * e + DD 0 0 5 * Ui * e + DD 1 1 4 * P 4 * Ui * e * e + DD 2 2 2 * P 2 * Ui * e * e + DD 3 3 1 * P 1 * Ui * e * e - 4 * D 1 3 * P 4 * Ui * e * e - 4 * D 2 5 * P 2 * Ui * e * e - 4 * D 3 0 * P 1 * Ui * e * e - D 0 1 * P 1 * U1 * Ui * Ui * e * e - D 0 2 * P 2 * U1 * Ui * Ui * e * e - D 0 4 * P 4 * U1 * Ui * Ui * e * e - DD 0 0 1 * P 1 * Ui * e * e - DD 0 0 2 * P 2 * Ui * e * e - DD 0 0 4 * P 4 * Ui * e * e - DD 1 1 3 * Ui * e - DD 1 1 5 * Ui * e - DD 1 2 2 * P 4 * Ui * e * e - DD 1 3 1 * P 4 * Ui * e * e - DD 2 1 4 * P 2 * Ui * e * e - DD 2 2 0 * Ui * e - DD 2 2 5 * Ui * e - DD 2 3 1 * P 2 * Ui * e * e - DD 3 1 4 * P 1 * Ui * e * e - DD 3 2 2 * P 1 * Ui * e * e - DD 3 3 0 * Ui * e - DD 3 3 3 * Ui * e - P 1 * P 1 * U2 * Ui * Ui * e * e - P 2 * P 2 * U2 * Ui * Ui * e * e - P 4 * P 4 * U2 * Ui * Ui * e * e) * c.hh

/-- 種類：定理。Einstein テンソルの (0, 0) 成分（1 次まで） -/
theorem ein00 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 0 0 = 3 + 3 * U1 * U1 * Ui * Ui * hf * hf := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-U1 * Ui * e * hf * hf) * r.dt 0 + (-e * hf) * r.ddt 0 0 + (3 + 3 * U2 * Ui * hf - 3 * U1 * U1 * Ui * Ui * hf * hf) * c.hU + (3 * U * Ui - 3 * U1 * U1 * Ui * Ui * hf) * c.hh

/-- 種類：定理。Einstein テンソルの (0, 1) 成分（1 次まで） -/
theorem ein01 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 0 1 = 0 := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e * hf) * r.c0 2 1 + (-e * hf) * r.c0 3 2 + (e * hf) * r.c0 1 3 + (e * hf) * r.c0 1 5 + (e * hf) * r.ddv1 0 + (-e * hf) * r.ddt 0 1

/-- 種類：定理。Einstein テンソルの (0, 2) 成分（1 次まで） -/
theorem ein02 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 0 2 = 0 := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (e * hf) * r.c0 2 0 + (-e * hf) * r.c0 1 1 + (-e * hf) * r.c0 3 4 + (e * hf) * r.c0 2 5 + (e * hf) * r.ddv2 0 + (-e * hf) * r.ddt 0 2

/-- 種類：定理。Einstein テンソルの (0, 3) 成分（1 次まで） -/
theorem ein03 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 0 3 = 0 := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (e * hf) * r.c0 3 0 + (-e * hf) * r.c0 1 2 + (e * hf) * r.c0 3 3 + (-e * hf) * r.c0 2 4 + (e * hf) * r.ddv3 0 + (-e * hf) * r.ddt 0 3

/-- 種類：定理。Einstein テンソルの (1, 0) 成分（1 次まで） -/
theorem ein10 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 1 0 = 0 := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e * hf) * r.c0 1 0 + (-e * hf) * r.c0 2 1 + (-e * hf) * r.c0 3 2 + (e * hf) * r.ddv1 0 + (-e * hf) * r.ddt 0 1

/-- 種類：定理。Einstein テンソルの (1, 1) 成分（1 次まで） -/
theorem ein11 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 1 1 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 1 1
      + e * (hf * (DD 0 0 0 + Ui * U1 * D 0 0) - hf * lapL P D DD 0 + P 0) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (U1 * Ui * e * hf * hf) * r.dt 0 + (-e) * r.c12 1 + (e) * r.c31 2 + (-2 * e) * r.tr + (e) * r.ddv1 1 + (-e * hf) * r.ddt 1 1 + (-2 - 2 * P 0 * e - P 0 * U2 * Ui * e * hf - U2 * Ui * hf) * c.hU + (2 * D 3 1 * e + D 0 0 * U1 * Ui * e * hf + DD 1 1 0 * e - 2 * D 2 2 * e - 3 * P 0 * U * Ui * e - 3 * P 0 * e - 3 * U * Ui - P 0 * U * U2 * Ui * Ui * e - U * U2 * Ui * Ui) * c.hh

/-- 種類：定理。Einstein テンソルの (1, 2) 成分（1 次まで） -/
theorem ein12 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 1 2 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 1 2
      + e * (hf * (DD 0 0 1 + Ui * U1 * D 0 1) - hf * lapL P D DD 1 + P 1) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (5 * e * hf * hf) * r.c12 0 + (-e * hf) * r.c23 2 + (e * hf * hf) * r.c12 3 + (e * hf) * r.c31 4 + (3 * e * hf * hf) * r.c12 5 + (e * hf) * r.ddv1 2 + (e * hf) * r.ddv2 1 + (-e) * r.dv3 + (-3 * e * hf * hf) * r.ddt 1 2 + (e * hf * hf) * r.ddt 2 1 + (-2 * P 1 * e - P 1 * U2 * Ui * e * hf) * c.hU + (2 * DD 2 1 0 * e * hf + D 1 2 * e + DD 1 2 3 * e * hf + DD 2 1 5 * e * hf - 3 * D 2 4 * e - 3 * D 3 5 * e * hf - 3 * P 1 * U * Ui * e - 3 * P 1 * e - 5 * D 3 0 * e * hf - D 3 3 * e * hf - D 3 5 * e - DD 1 2 0 * e * hf - P 1 * U * U2 * Ui * Ui * e) * c.hh

/-- 種類：定理。Einstein テンソルの (1, 3) 成分（1 次まで） -/
theorem ein13 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 1 3 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 1 3
      + e * (hf * (DD 0 0 2 + Ui * U1 * D 0 2) - hf * lapL P D DD 2 + P 2) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e) * r.c31 0 + (e * hf) * r.c23 1 + (-e * hf) * r.c31 3 + (-e * hf) * r.c12 4 + (e * hf) * r.ddv1 3 + (e) * r.dv2 + (e * hf) * r.ddv3 1 + (-e * hf) * r.ddt 1 3 + (-e * hf) * r.dt 2 + (-2 * P 2 * e - P 2 * U2 * Ui * e * hf) * c.hU + (3 * D 3 4 * e + D 2 3 * e + DD 1 3 0 * e - 2 * D 2 0 * e - 3 * P 2 * U * Ui * e - 3 * P 2 * e - D 1 1 * e - DD 3 1 0 * e - P 2 * U * U2 * Ui * Ui * e) * c.hh

/-- 種類：定理。Einstein テンソルの (2, 0) 成分（1 次まで） -/
theorem ein20 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 2 0 = 0 := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e * hf) * r.c0 1 1 + (-e * hf) * r.c0 2 3 + (-e * hf) * r.c0 3 4 + (e * hf) * r.ddv2 0 + (-e * hf) * r.ddt 0 2

/-- 種類：定理。Einstein テンソルの (2, 1) 成分（1 次まで） -/
theorem ein21 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 2 1 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 2 1
      + e * (hf * (DD 0 0 1 + Ui * U1 * D 0 1) - hf * lapL P D DD 1 + P 1) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (3 * e * hf * hf) * r.c12 0 + (-e * hf) * r.c23 2 + (-e * hf * hf) * r.c12 3 + (e * hf) * r.c31 4 + (e * hf * hf) * r.c12 5 + (e * hf) * r.ddv1 2 + (e * hf) * r.ddv2 1 + (-e) * r.dv3 + (-3 * e * hf * hf) * r.ddt 1 2 + (e * hf * hf) * r.ddt 2 1 + (-2 * P 1 * e - P 1 * U2 * Ui * e * hf) * c.hU + (2 * DD 1 2 3 * e * hf + D 1 2 * e + D 3 3 * e * hf + DD 1 2 5 * e * hf + DD 2 1 0 * e * hf - 3 * D 2 4 * e - 3 * D 3 0 * e * hf - 3 * P 1 * U * Ui * e - 3 * P 1 * e - D 3 5 * e - D 3 5 * e * hf - DD 2 1 3 * e * hf - P 1 * U * U2 * Ui * Ui * e) * c.hh

/-- 種類：定理。Einstein テンソルの (2, 2) 成分（1 次まで） -/
theorem ein22 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 2 2 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 2 2
      + e * (hf * (DD 0 0 3 + Ui * U1 * D 0 3) - hf * lapL P D DD 3 + P 3) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (U1 * Ui * e * hf * hf) * r.dt 0 + (e) * r.c12 1 + (-e) * r.c23 4 + (-2 * e) * r.tr + (e) * r.ddv2 2 + (-e * hf) * r.ddt 2 2 + (-2 - 2 * P 3 * e - P 3 * U2 * Ui * e * hf - U2 * Ui * hf) * c.hU + (2 * D 1 4 * e + D 0 3 * U1 * Ui * e * hf + DD 2 2 3 * e - 2 * D 3 1 * e - 3 * P 3 * U * Ui * e - 3 * P 3 * e - 3 * U * Ui - P 3 * U * U2 * Ui * Ui * e - U * U2 * Ui * Ui) * c.hh

/-- 種類：定理。Einstein テンソルの (2, 3) 成分（1 次まで） -/
theorem ein23 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 2 3 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 2 3
      + e * (hf * (DD 0 0 4 + Ui * U1 * D 0 4) - hf * lapL P D DD 4 + P 4) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (e * hf) * r.c23 0 + (-e * hf) * r.c31 1 + (e * hf) * r.c12 2 + (e) * r.c23 3 + (-e) * r.dv1 + (e * hf) * r.ddv2 3 + (e * hf) * r.ddv3 2 + (e * hf) * r.dt 1 + (-e * hf) * r.ddt 2 3 + (-2 * P 4 * e - P 4 * U2 * Ui * e * hf) * c.hU + (2 * D 1 3 * e + D 2 1 * e + DD 2 3 3 * e - 3 * D 3 2 * e - 3 * P 4 * U * Ui * e - 3 * P 4 * e - D 1 0 * e - DD 3 2 3 * e - P 4 * U * U2 * Ui * Ui * e) * c.hh

/-- 種類：定理。Einstein テンソルの (3, 0) 成分（1 次まで） -/
theorem ein30 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 3 0 = 0 := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e * hf) * r.c0 1 2 + (-e * hf) * r.c0 2 4 + (-e * hf) * r.c0 3 5 + (e * hf) * r.ddv3 0 + (-e * hf) * r.ddt 0 3

/-- 種類：定理。Einstein テンソルの (3, 1) 成分（1 次まで） -/
theorem ein31 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 3 1 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 3 1
      + e * (hf * (DD 0 0 2 + Ui * U1 * D 0 2) - hf * lapL P D DD 2 + P 2) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e * hf) * r.c31 0 + (e * hf) * r.c23 1 + (-e * hf) * r.c12 4 + (e * hf) * r.c31 5 + (e * hf) * r.ddv1 3 + (e) * r.dv2 + (e * hf) * r.ddv3 1 + (-e * hf) * r.ddt 1 3 + (-e * hf) * r.dt 2 + (-2 * P 2 * e - P 2 * U2 * Ui * e * hf) * c.hU + (3 * D 3 4 * e + D 2 3 * e - 3 * P 2 * U * Ui * e - 3 * P 2 * e - D 1 1 * e - P 2 * U * U2 * Ui * Ui * e) * c.hh

/-- 種類：定理。Einstein テンソルの (3, 2) 成分（1 次まで） -/
theorem ein32 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 3 2 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 3 2
      + e * (hf * (DD 0 0 4 + Ui * U1 * D 0 4) - hf * lapL P D DD 4 + P 4) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (-e * hf) * r.c31 1 + (e * hf) * r.c12 2 + (e * hf) * r.c23 3 + (-e * hf) * r.c23 5 + (-e) * r.dv1 + (e * hf) * r.ddv2 3 + (e * hf) * r.ddv3 2 + (e * hf) * r.dt 1 + (-e * hf) * r.ddt 2 3 + (-2 * P 4 * e - P 4 * U2 * Ui * e * hf) * c.hU + (D 2 1 * e - 3 * D 3 2 * e - 3 * P 4 * U * Ui * e - 3 * P 4 * e - D 1 0 * e - P 4 * U * U2 * Ui * Ui * e) * c.hh

/-- 種類：定理。Einstein テンソルの (3, 3) 成分（1 次まで） -/
theorem ein33 [c : Ctx U Ui e hf] (r : TTRel P D DD) :
    ein hf PJ 3 3 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * (PJ).g 3 3
      + e * (hf * (DD 0 0 5 + Ui * U1 * D 0 5) - hf * lapL P D DD 5 + P 5) := by
  unfold ein
  rw [scal_lin r]
  fr_calc ein using (U1 * Ui * e * hf * hf) * r.dt 0 + (-e) * r.c31 2 + (e) * r.c23 4 + (-2 * e) * r.tr + (e) * r.ddv3 3 + (-e * hf) * r.ddt 3 3 + (-2 - 2 * P 5 * e - P 5 * U2 * Ui * e * hf - U2 * Ui * hf) * c.hU + (2 * D 2 2 * e + D 0 5 * U1 * Ui * e * hf + DD 3 3 5 * e - 2 * D 1 4 * e - 3 * P 5 * U * Ui * e - 3 * P 5 * e - 3 * U * Ui - P 5 * U * U2 * Ui * Ui * e - U * U2 * Ui * Ui) * c.hh

/-- 背景の Einstein テンソルの対角成分の係数（定義）：G_ij = m_ij·bgc i -/
def bgc (U Ui U1 U2 hf : R) (i : Fin 4) : R :=
  (![-(3 + 3 * U1 * U1 * Ui * Ui * hf * hf), (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U,
    (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U,
    (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U] : Fin 4 → R) i

/-- 1 次の部分（定義）：p U P + ½(E_0E_0 P + (U′/U)E_0 P) − ½ ∇²P + P -/
def lin1 (U Ui U1 U2 hf : R) (P : Fin 6 → R) (D : Fin 4 → Fin 6 → R) (DD : Fin 4 → Fin 4 → Fin 6 → R) (m : Fin 6) : R :=
  (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U * P m
    + (hf * (DD 0 0 m + Ui * U1 * D 0 m) - hf * lapL P D DD m + P m)

/-- 種類：定理。Einstein テンソルの全成分（1 次まで）：G_ij = m_ij·bgc i + e·(lin1)_ij。時間を含む成分の 1 次の項は 0 -/
theorem ein_all [c : Ctx U Ui e hf] (r : TTRel P D DD) (i j : Fin 4) :
    ein hf PJ i j = (mm i j : R) * bgc U Ui U1 U2 hf i + e * sy (lin1 U Ui U1 U2 hf P D DD) i j := by
  have z0 : bgc U Ui U1 U2 hf 0 = -(3 + 3 * U1 * U1 * Ui * Ui * hf * hf) := rfl
  have z1 : bgc U Ui U1 U2 hf 1 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U := rfl
  have z2 : bgc U Ui U1 U2 hf 2 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U := rfl
  have z3 : bgc U Ui U1 U2 hf 3 = (3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U := rfl
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl
  · rw [ein00 r, z0]; simp only [frame_ein, lin1] <;> ring
  · rw [ein01 r, z0]; simp only [frame_ein, lin1] <;> ring
  · rw [ein02 r, z0]; simp only [frame_ein, lin1] <;> ring
  · rw [ein03 r, z0]; simp only [frame_ein, lin1] <;> ring
  · rw [ein10 r, z1]; simp only [frame_ein, lin1] <;> ring
  · rw [ein11 r, z1]; simp only [frame_ein, lin1] <;> ring
  · rw [ein12 r, z1]; simp only [frame_ein, lin1] <;> ring
  · rw [ein13 r, z1]; simp only [frame_ein, lin1] <;> ring
  · rw [ein20 r, z2]; simp only [frame_ein, lin1] <;> ring
  · rw [ein21 r, z2]; simp only [frame_ein, lin1] <;> ring
  · rw [ein22 r, z2]; simp only [frame_ein, lin1] <;> ring
  · rw [ein23 r, z2]; simp only [frame_ein, lin1] <;> ring
  · rw [ein30 r, z3]; simp only [frame_ein, lin1] <;> ring
  · rw [ein31 r, z3]; simp only [frame_ein, lin1] <;> ring
  · rw [ein32 r, z3]; simp only [frame_ein, lin1] <;> ring
  · rw [ein33 r, z3]; simp only [frame_ein, lin1] <;> ring

end calcs

end CFT.FrameEin
