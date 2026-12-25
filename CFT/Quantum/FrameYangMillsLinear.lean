/-
  鍵 K3（XV.10-T の線形化）：帽子の上のゲージ場のテンソルの摂動についての Yang–Mills 方程式の 1 次の項（代数の部分）。

  枠 E₀ = ∂_η、E_a = X_a（`FrameEinsteinLinear` と同じ）で、SU(2) のゲージ場 A^i_μ（i = 1, 2, 3。添字をそろえるため i = 0 の成分は 0）の
  * 場の強さ F^i_μν = E_μA^i_ν − E_νA^i_μ − C^l_μν A^i_l + ε_ijk A^j_μ A^k_ν（`fs`）
  * Yang–Mills の左辺 D_μF^{iμν} = E_μF^{iμν} + Γ^μ_μλ F^{iλν} + Γ^ν_μλ F^{iμλ} + ε_ijk A^j_μ F^{kμν}（`ymR`）
  を、可換環の上の多項式の式として定義する。e² = 0 をみたす e について、計量 U(m + e P)、ゲージ場 al·δ^i_a + e Q_ia
  （al = −(1 + f)、P と Q は TT テンソルの関係をみたすもの）を入れ、e の 1 次の項まで計算する（`ym_all`）：
      D_μF^{iμν} = U⁻²(f″ − 2f(1 − f²))δ^iν − e U⁻²[Q″ + (C + f)²Q − (f² − 1)Q + (f′P)′ + (f² − 1)(C + f)P]、 C = D + 3。
  環 R に双対数をとると、摂動の大きさでの微分になる（次のモジュール）。種類：定理（代数）。
-/
import CFT.Quantum.FrameEinsteinLinear

set_option maxHeartbeats 1000000

namespace CFT.FrameEin

variable {R : Type*} [CommRing R]

/-- ε_ijk（定義、i, j, k = 1, 2, 3。0 を含むときは 0）。枠の構造定数とは st l i j = −2 ep l i j -/
def ep (l i j : Fin 4) : ℤ :=
  (![0, ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) l i j

theorem st_ep : ∀ l i j, st l i j = -2 * ep l i j := by decide

/-- δ^i_μ（定義、i, μ = 1, 2, 3。0 を含むときは 0） -/
def de (i μ : Fin 4) : ℤ := if i = μ ∧ i ≠ 0 then 1 else 0

/-- 計算の条件（定義）：e² = 0 -/
class Nil (e : R) : Prop where
  he : e ^ 2 = 0

/-- 計算の条件（定義）：Ui = U⁻¹、e² = 0 -/
class CtU (U Ui e : R) : Prop where
  hU : U * Ui = 1
  he : e ^ 2 = 0

/-- 一点でのゲージ場のデータ（定義）：A^i_μ、E_k A^i_μ、E_k E_l A^i_μ -/
structure GJet (R : Type*) where
  A : Fin 4 → Fin 4 → R
  dA : Fin 4 → Fin 4 → Fin 4 → R
  ddA : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R

/-- 場の強さ F^i_μν（定義） -/
def fs (B : GJet R) (i μ ν : Fin 4) : R :=
  B.dA μ i ν - B.dA ν i μ - ∑ l, (st l μ ν : R) * B.A i l + ∑ j, ∑ k, (ep i j k : R) * B.A j μ * B.A k ν

/-- E_n F^i_μν（定義、積の微分） -/
def dfs (B : GJet R) (n i μ ν : Fin 4) : R :=
  B.ddA n μ i ν - B.ddA n ν i μ - ∑ l, (st l μ ν : R) * B.dA n i l
    + ∑ j, ∑ k, (ep i j k : R) * (B.dA n j μ * B.A k ν + B.A j μ * B.dA n k ν)

/-- E_n g^{μκ} = −g^{μα}(E_n g_αβ)g^{βκ}（定義） -/
def dgi (J : Jet R) (n μ κ : Fin 4) : R := -∑ α, ∑ β, J.gi μ α * J.dg n α β * J.gi β κ

/-- F^{iμν} = g^{μκ}g^{νλ}F^i_κλ（定義） -/
def fu (J : Jet R) (B : GJet R) (i μ ν : Fin 4) : R := ∑ κ, ∑ l, J.gi μ κ * J.gi ν l * fs B i κ l

/-- E_n F^{iμν}（定義、積の微分） -/
def dfu (J : Jet R) (B : GJet R) (n i μ ν : Fin 4) : R :=
  ∑ κ, ∑ l, (dgi J n μ κ * J.gi ν l * fs B i κ l + J.gi μ κ * dgi J n ν l * fs B i κ l + J.gi μ κ * J.gi ν l * dfs B n i κ l)

/-- Yang–Mills の左辺 D_μF^{iμν}（定義） -/
def ymR (hf : R) (J : Jet R) (B : GJet R) (i ν : Fin 4) : R :=
  ∑ μ, (dfu J B μ i μ ν + ∑ l, (up hf J μ μ l * fu J B i l ν + up hf J ν μ l * fu J B i μ l)
    + ∑ j, ∑ k, (ep i j k : R) * B.A j μ * fu J B k μ ν)

/-- 摂動のデータ（定義）：A^i_μ = al δ^i_μ + e Q_iμ。al1, al2 は al の η での微分、G k = E_k Q、GG k l = E_k E_l Q -/
def pa (al al1 al2 e : R) (Q : Fin 6 → R) (G : Fin 4 → Fin 6 → R) (GG : Fin 4 → Fin 4 → Fin 6 → R) : GJet R where
  A i μ := al * (de i μ : R) + e * sy Q i μ
  dA k i μ := (tz k : R) * al1 * (de i μ : R) + e * sy (G k) i μ
  ddA k l i μ := (tz k : R) * (tz l : R) * al2 * (de i μ : R) + e * sy (GG k l) i μ

/-- 枠の回転 (Dp)_ia = ε_icd E_c p_da の 6 成分（定義） -/
def rotL (D : Fin 4 → Fin 6 → R) (m : Fin 6) : R :=
  (![D 2 2 - D 3 1, D 2 4 - D 3 3, D 2 5 - D 3 4, D 3 1 - D 1 4, D 3 2 - D 1 5, D 1 4 - D 2 2] : Fin 6 → R) m

/-- 背景の式 f″ − 2f(1 − f²)、f = −(1 + al)（定義） -/
def ymb (al al2 : R) : R := -al2 + 2 * (1 + al) * (1 - (1 + al) * (1 + al))

/-- 1 次の式（定義）：f = −(1 + al)、f′ = −al1、f″ = −al2 で
    Q″ − ΣE_c²Q + 4DQ + 10Q + 2f(DQ + 3Q) + f″P + f′P′ + (f² − 1)(DP + 3P + fP)。
    C = D + 3、C² = −ΣE_c² + 4D + 9 なので、最初の部分は Q″ + C²Q + 2fCQ + Q -/
def yml (al al1 al2 : R) (P : Fin 6 → R) (D : Fin 4 → Fin 6 → R) (Q : Fin 6 → R) (G : Fin 4 → Fin 6 → R)
    (GG : Fin 4 → Fin 4 → Fin 6 → R) (m : Fin 6) : R :=
  GG 0 0 m - (GG 1 1 m + GG 2 2 m + GG 3 3 m) + 4 * rotL G m + 10 * Q m - 2 * (1 + al) * (rotL G m + 3 * Q m)
    - al2 * P m - al1 * D 0 m + ((1 + al) * (1 + al) - 1) * (rotL D m + (2 - al) * P m)

/-! ### 表 -/

@[frame_ein]
theorem ep_v0 (R : Type*) [CommRing R] :
    (((ep 0 0 0 : ℤ) : R) = 0) ∧
    (((ep 0 0 1 : ℤ) : R) = 0) ∧
    (((ep 0 0 2 : ℤ) : R) = 0) ∧
    (((ep 0 0 3 : ℤ) : R) = 0) ∧
    (((ep 0 1 0 : ℤ) : R) = 0) ∧
    (((ep 0 1 1 : ℤ) : R) = 0) ∧
    (((ep 0 1 2 : ℤ) : R) = 0) ∧
    (((ep 0 1 3 : ℤ) : R) = 0) ∧
    (((ep 0 2 0 : ℤ) : R) = 0) ∧
    (((ep 0 2 1 : ℤ) : R) = 0) ∧
    (((ep 0 2 2 : ℤ) : R) = 0) ∧
    (((ep 0 2 3 : ℤ) : R) = 0) ∧
    (((ep 0 3 0 : ℤ) : R) = 0) ∧
    (((ep 0 3 1 : ℤ) : R) = 0) ∧
    (((ep 0 3 2 : ℤ) : R) = 0) ∧
    (((ep 0 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : ep 0 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 0 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem ep_v1 (R : Type*) [CommRing R] :
    (((ep 1 0 0 : ℤ) : R) = 0) ∧
    (((ep 1 0 1 : ℤ) : R) = 0) ∧
    (((ep 1 0 2 : ℤ) : R) = 0) ∧
    (((ep 1 0 3 : ℤ) : R) = 0) ∧
    (((ep 1 1 0 : ℤ) : R) = 0) ∧
    (((ep 1 1 1 : ℤ) : R) = 0) ∧
    (((ep 1 1 2 : ℤ) : R) = 0) ∧
    (((ep 1 1 3 : ℤ) : R) = 0) ∧
    (((ep 1 2 0 : ℤ) : R) = 0) ∧
    (((ep 1 2 1 : ℤ) : R) = 0) ∧
    (((ep 1 2 2 : ℤ) : R) = 0) ∧
    (((ep 1 2 3 : ℤ) : R) = 1) ∧
    (((ep 1 3 0 : ℤ) : R) = 0) ∧
    (((ep 1 3 1 : ℤ) : R) = 0) ∧
    (((ep 1 3 2 : ℤ) : R) = -1) ∧
    (((ep 1 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : ep 1 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 2 3 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 3 2 = -1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 1 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem ep_v2 (R : Type*) [CommRing R] :
    (((ep 2 0 0 : ℤ) : R) = 0) ∧
    (((ep 2 0 1 : ℤ) : R) = 0) ∧
    (((ep 2 0 2 : ℤ) : R) = 0) ∧
    (((ep 2 0 3 : ℤ) : R) = 0) ∧
    (((ep 2 1 0 : ℤ) : R) = 0) ∧
    (((ep 2 1 1 : ℤ) : R) = 0) ∧
    (((ep 2 1 2 : ℤ) : R) = 0) ∧
    (((ep 2 1 3 : ℤ) : R) = -1) ∧
    (((ep 2 2 0 : ℤ) : R) = 0) ∧
    (((ep 2 2 1 : ℤ) : R) = 0) ∧
    (((ep 2 2 2 : ℤ) : R) = 0) ∧
    (((ep 2 2 3 : ℤ) : R) = 0) ∧
    (((ep 2 3 0 : ℤ) : R) = 0) ∧
    (((ep 2 3 1 : ℤ) : R) = 1) ∧
    (((ep 2 3 2 : ℤ) : R) = 0) ∧
    (((ep 2 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : ep 2 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 1 3 = -1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 3 1 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 2 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem ep_v3 (R : Type*) [CommRing R] :
    (((ep 3 0 0 : ℤ) : R) = 0) ∧
    (((ep 3 0 1 : ℤ) : R) = 0) ∧
    (((ep 3 0 2 : ℤ) : R) = 0) ∧
    (((ep 3 0 3 : ℤ) : R) = 0) ∧
    (((ep 3 1 0 : ℤ) : R) = 0) ∧
    (((ep 3 1 1 : ℤ) : R) = 0) ∧
    (((ep 3 1 2 : ℤ) : R) = 1) ∧
    (((ep 3 1 3 : ℤ) : R) = 0) ∧
    (((ep 3 2 0 : ℤ) : R) = 0) ∧
    (((ep 3 2 1 : ℤ) : R) = -1) ∧
    (((ep 3 2 2 : ℤ) : R) = 0) ∧
    (((ep 3 2 3 : ℤ) : R) = 0) ∧
    (((ep 3 3 0 : ℤ) : R) = 0) ∧
    (((ep 3 3 1 : ℤ) : R) = 0) ∧
    (((ep 3 3 2 : ℤ) : R) = 0) ∧
    (((ep 3 3 3 : ℤ) : R) = 0) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : ep 3 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 1 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 1 2 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 2 1 = -1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 2 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : ep 3 3 3 = 0)).trans (by norm_num)⟩

@[frame_ein]
theorem de_v (R : Type*) [CommRing R] :
    (((de 0 0 : ℤ) : R) = 0) ∧
    (((de 0 1 : ℤ) : R) = 0) ∧
    (((de 0 2 : ℤ) : R) = 0) ∧
    (((de 0 3 : ℤ) : R) = 0) ∧
    (((de 1 0 : ℤ) : R) = 0) ∧
    (((de 1 1 : ℤ) : R) = 1) ∧
    (((de 1 2 : ℤ) : R) = 0) ∧
    (((de 1 3 : ℤ) : R) = 0) ∧
    (((de 2 0 : ℤ) : R) = 0) ∧
    (((de 2 1 : ℤ) : R) = 0) ∧
    (((de 2 2 : ℤ) : R) = 1) ∧
    (((de 2 3 : ℤ) : R) = 0) ∧
    (((de 3 0 : ℤ) : R) = 0) ∧
    (((de 3 1 : ℤ) : R) = 0) ∧
    (((de 3 2 : ℤ) : R) = 0) ∧
    (((de 3 3 : ℤ) : R) = 1) :=
  ⟨(congrArg (Int.cast : ℤ → R) (by decide : de 0 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 0 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 0 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 0 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 1 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 1 1 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 1 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 1 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 2 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 2 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 2 2 = 1)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 2 3 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 3 0 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 3 1 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 3 2 = 0)).trans (by norm_num),
    (congrArg (Int.cast : ℤ → R) (by decide : de 3 3 = 1)).trans (by norm_num)⟩

@[frame_ein]
theorem rotL_v (D : Fin 4 → Fin 6 → R) :
    rotL D 0 = D 2 2 - D 3 1 ∧
    rotL D 1 = D 2 4 - D 3 3 ∧
    rotL D 2 = D 2 5 - D 3 4 ∧
    rotL D 3 = D 3 1 - D 1 4 ∧
    rotL D 4 = D 3 2 - D 1 5 ∧
    rotL D 5 = D 1 4 - D 2 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section calcs

variable {U Ui U1 U2 e hf al al1 al2 : R} {P Q : Fin 6 → R} {D G : Fin 4 → Fin 6 → R} {DD GG : Fin 4 → Fin 4 → Fin 6 → R}

local notation "JJ" => pj U Ui U1 U2 e P D DD
local notation "AJ" => pa al al1 al2 e Q G GG

@[frame_ein]
theorem pa_A (i μ : Fin 4) : (AJ).A i μ = al * (de i μ : R) + e * sy Q i μ := rfl
@[frame_ein]
theorem pa_dA (k i μ : Fin 4) : (AJ).dA k i μ = (tz k : R) * al1 * (de i μ : R) + e * sy (G k) i μ := rfl
@[frame_ein]
theorem pa_ddA (k l i μ : Fin 4) :
    (AJ).ddA k l i μ = (tz k : R) * (tz l : R) * al2 * (de i μ : R) + e * sy (GG k l) i μ := rfl

/-- 表の値を代入して、条件の一次結合として確かめる（計算用） -/
local macro "fr_calc" d:ident "using" t:term : tactic =>
  `(tactic| simp only [$d:ident, Fin.sum_univ_four, frame_ein, ymb, yml] <;> linear_combination ($t))

section tables

/-! 場の強さの値 -/

@[frame_ein]
theorem fs_v10 [c : Nil e] :
    fs AJ 1 0 0 = 0 ∧
    fs AJ 1 0 1 = G 0 0 * e + al1 ∧
    fs AJ 1 0 2 = G 0 1 * e ∧
    fs AJ 1 0 3 = G 0 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he

@[frame_ein]
theorem fs_v11 [c : Nil e] :
    fs AJ 1 1 0 = -G 0 0 * e - al1 ∧
    fs AJ 1 1 1 = 0 ∧
    fs AJ 1 1 2 = 2 * Q 2 * e + G 1 1 * e - G 2 0 * e - Q 2 * al * e ∧
    fs AJ 1 1 3 = G 1 2 * e + Q 1 * al * e - 2 * Q 1 * e - G 3 0 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 1 * Q 4 - Q 2 * Q 3) * c.he
  · fr_calc fs using (Q 1 * Q 5 - Q 2 * Q 4) * c.he

@[frame_ein]
theorem fs_v12 [c : Nil e] :
    fs AJ 1 2 0 = -G 0 1 * e ∧
    fs AJ 1 2 1 = G 2 0 * e + Q 2 * al * e - 2 * Q 2 * e - G 1 1 * e ∧
    fs AJ 1 2 2 = 0 ∧
    fs AJ 1 2 3 = 2 * Q 0 * e + 2 * al + G 2 2 * e + Q 3 * al * e + Q 5 * al * e + al * al - G 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 2 * Q 3 - Q 1 * Q 4) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 3 * Q 5 - Q 4 * Q 4) * c.he

@[frame_ein]
theorem fs_v13 [c : Nil e] :
    fs AJ 1 3 0 = -G 0 2 * e ∧
    fs AJ 1 3 1 = 2 * Q 1 * e + G 3 0 * e - G 1 2 * e - Q 1 * al * e ∧
    fs AJ 1 3 2 = G 3 1 * e - 2 * Q 0 * e - 2 * al - G 2 2 * e - Q 3 * al * e - Q 5 * al * e - al * al ∧
    fs AJ 1 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 2 * Q 4 - Q 1 * Q 5) * c.he
  · fr_calc fs using (Q 4 * Q 4 - Q 3 * Q 5) * c.he
  · fr_calc fs using (0 : R) * c.he

@[frame_ein]
theorem fs_v20 [c : Nil e] :
    fs AJ 2 0 0 = 0 ∧
    fs AJ 2 0 1 = G 0 1 * e ∧
    fs AJ 2 0 2 = G 0 3 * e + al1 ∧
    fs AJ 2 0 3 = G 0 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he

@[frame_ein]
theorem fs_v21 [c : Nil e] :
    fs AJ 2 1 0 = -G 0 1 * e ∧
    fs AJ 2 1 1 = 0 ∧
    fs AJ 2 1 2 = 2 * Q 4 * e + G 1 3 * e - G 2 1 * e - Q 4 * al * e ∧
    fs AJ 2 1 3 = G 1 4 * e - 2 * Q 3 * e - 2 * al - G 3 1 * e - Q 0 * al * e - Q 5 * al * e - al * al := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 1 * Q 2 - Q 0 * Q 4) * c.he
  · fr_calc fs using (Q 2 * Q 2 - Q 0 * Q 5) * c.he

@[frame_ein]
theorem fs_v22 [c : Nil e] :
    fs AJ 2 2 0 = -G 0 3 * e - al1 ∧
    fs AJ 2 2 1 = G 2 1 * e + Q 4 * al * e - 2 * Q 4 * e - G 1 3 * e ∧
    fs AJ 2 2 2 = 0 ∧
    fs AJ 2 2 3 = 2 * Q 1 * e + G 2 4 * e - G 3 3 * e - Q 1 * al * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 0 * Q 4 - Q 1 * Q 2) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 2 * Q 4 - Q 1 * Q 5) * c.he

@[frame_ein]
theorem fs_v23 [c : Nil e] :
    fs AJ 2 3 0 = -G 0 4 * e ∧
    fs AJ 2 3 1 = 2 * Q 3 * e + 2 * al + G 3 1 * e + Q 0 * al * e + Q 5 * al * e + al * al - G 1 4 * e ∧
    fs AJ 2 3 2 = G 3 3 * e + Q 1 * al * e - 2 * Q 1 * e - G 2 4 * e ∧
    fs AJ 2 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 0 * Q 5 - Q 2 * Q 2) * c.he
  · fr_calc fs using (Q 1 * Q 5 - Q 2 * Q 4) * c.he
  · fr_calc fs using (0 : R) * c.he

@[frame_ein]
theorem fs_v30 [c : Nil e] :
    fs AJ 3 0 0 = 0 ∧
    fs AJ 3 0 1 = G 0 2 * e ∧
    fs AJ 3 0 2 = G 0 4 * e ∧
    fs AJ 3 0 3 = G 0 5 * e + al1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he

@[frame_ein]
theorem fs_v31 [c : Nil e] :
    fs AJ 3 1 0 = -G 0 2 * e ∧
    fs AJ 3 1 1 = 0 ∧
    fs AJ 3 1 2 = 2 * Q 5 * e + 2 * al + G 1 4 * e + Q 0 * al * e + Q 3 * al * e + al * al - G 2 2 * e ∧
    fs AJ 3 1 3 = G 1 5 * e + Q 4 * al * e - 2 * Q 4 * e - G 3 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 0 * Q 3 - Q 1 * Q 1) * c.he
  · fr_calc fs using (Q 0 * Q 4 - Q 1 * Q 2) * c.he

@[frame_ein]
theorem fs_v32 [c : Nil e] :
    fs AJ 3 2 0 = -G 0 4 * e ∧
    fs AJ 3 2 1 = G 2 2 * e - 2 * Q 5 * e - 2 * al - G 1 4 * e - Q 0 * al * e - Q 3 * al * e - al * al ∧
    fs AJ 3 2 2 = 0 ∧
    fs AJ 3 2 3 = 2 * Q 2 * e + G 2 5 * e - G 3 4 * e - Q 2 * al * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 1 * Q 1 - Q 0 * Q 3) * c.he
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 1 * Q 4 - Q 2 * Q 3) * c.he

@[frame_ein]
theorem fs_v33 [c : Nil e] :
    fs AJ 3 3 0 = -G 0 5 * e - al1 ∧
    fs AJ 3 3 1 = 2 * Q 4 * e + G 3 2 * e - G 1 5 * e - Q 4 * al * e ∧
    fs AJ 3 3 2 = G 3 4 * e + Q 2 * al * e - 2 * Q 2 * e - G 2 5 * e ∧
    fs AJ 3 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fs using (0 : R) * c.he
  · fr_calc fs using (Q 1 * Q 2 - Q 0 * Q 4) * c.he
  · fr_calc fs using (Q 2 * Q 3 - Q 1 * Q 4) * c.he
  · fr_calc fs using (0 : R) * c.he

/-! 場の強さの微分の値 -/

@[frame_ein]
theorem dfs_v010 [c : Nil e] :
    dfs AJ 0 1 0 0 = 0 ∧
    dfs AJ 0 1 0 1 = GG 0 0 0 * e + al2 ∧
    dfs AJ 0 1 0 2 = GG 0 0 1 * e ∧
    dfs AJ 0 1 0 3 = GG 0 0 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v011 [c : Nil e] :
    dfs AJ 0 1 1 0 = -GG 0 0 0 * e - al2 ∧
    dfs AJ 0 1 1 1 = 0 ∧
    dfs AJ 0 1 1 2 = 2 * G 0 2 * e + GG 0 1 1 * e - G 0 2 * al * e - GG 0 2 0 * e - Q 2 * al1 * e ∧
    dfs AJ 0 1 1 3 = G 0 1 * al * e + GG 0 1 2 * e + Q 1 * al1 * e - 2 * G 0 1 * e - GG 0 3 0 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 1 * Q 4 + G 0 4 * Q 1 - G 0 2 * Q 3 - G 0 3 * Q 2) * c.he
  · fr_calc dfs using (G 0 1 * Q 5 + G 0 5 * Q 1 - G 0 2 * Q 4 - G 0 4 * Q 2) * c.he

@[frame_ein]
theorem dfs_v012 [c : Nil e] :
    dfs AJ 0 1 2 0 = -GG 0 0 1 * e ∧
    dfs AJ 0 1 2 1 = G 0 2 * al * e + GG 0 2 0 * e + Q 2 * al1 * e - 2 * G 0 2 * e - GG 0 1 1 * e ∧
    dfs AJ 0 1 2 2 = 0 ∧
    dfs AJ 0 1 2 3 = 2 * G 0 0 * e + 2 * al * al1 + 2 * al1 + G 0 3 * al * e + G 0 5 * al * e + GG 0 2 2 * e + Q 3 * al1 * e + Q 5 * al1 * e - GG 0 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 2 * Q 3 + G 0 3 * Q 2 - G 0 1 * Q 4 - G 0 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 3 * Q 5 + G 0 5 * Q 3 - 2 * G 0 4 * Q 4) * c.he

@[frame_ein]
theorem dfs_v013 [c : Nil e] :
    dfs AJ 0 1 3 0 = -GG 0 0 2 * e ∧
    dfs AJ 0 1 3 1 = 2 * G 0 1 * e + GG 0 3 0 * e - G 0 1 * al * e - GG 0 1 2 * e - Q 1 * al1 * e ∧
    dfs AJ 0 1 3 2 = GG 0 3 1 * e - 2 * G 0 0 * e - 2 * al * al1 - 2 * al1 - G 0 3 * al * e - G 0 5 * al * e - GG 0 2 2 * e - Q 3 * al1 * e - Q 5 * al1 * e ∧
    dfs AJ 0 1 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 2 * Q 4 + G 0 4 * Q 2 - G 0 1 * Q 5 - G 0 5 * Q 1) * c.he
  · fr_calc dfs using (2 * G 0 4 * Q 4 - G 0 3 * Q 5 - G 0 5 * Q 3) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v020 [c : Nil e] :
    dfs AJ 0 2 0 0 = 0 ∧
    dfs AJ 0 2 0 1 = GG 0 0 1 * e ∧
    dfs AJ 0 2 0 2 = GG 0 0 3 * e + al2 ∧
    dfs AJ 0 2 0 3 = GG 0 0 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v021 [c : Nil e] :
    dfs AJ 0 2 1 0 = -GG 0 0 1 * e ∧
    dfs AJ 0 2 1 1 = 0 ∧
    dfs AJ 0 2 1 2 = 2 * G 0 4 * e + GG 0 1 3 * e - G 0 4 * al * e - GG 0 2 1 * e - Q 4 * al1 * e ∧
    dfs AJ 0 2 1 3 = GG 0 1 4 * e - 2 * G 0 3 * e - 2 * al * al1 - 2 * al1 - G 0 0 * al * e - G 0 5 * al * e - GG 0 3 1 * e - Q 0 * al1 * e - Q 5 * al1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 1 * Q 2 + G 0 2 * Q 1 - G 0 0 * Q 4 - G 0 4 * Q 0) * c.he
  · fr_calc dfs using (2 * G 0 2 * Q 2 - G 0 0 * Q 5 - G 0 5 * Q 0) * c.he

@[frame_ein]
theorem dfs_v022 [c : Nil e] :
    dfs AJ 0 2 2 0 = -GG 0 0 3 * e - al2 ∧
    dfs AJ 0 2 2 1 = G 0 4 * al * e + GG 0 2 1 * e + Q 4 * al1 * e - 2 * G 0 4 * e - GG 0 1 3 * e ∧
    dfs AJ 0 2 2 2 = 0 ∧
    dfs AJ 0 2 2 3 = 2 * G 0 1 * e + GG 0 2 4 * e - G 0 1 * al * e - GG 0 3 3 * e - Q 1 * al1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 0 * Q 4 + G 0 4 * Q 0 - G 0 1 * Q 2 - G 0 2 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 2 * Q 4 + G 0 4 * Q 2 - G 0 1 * Q 5 - G 0 5 * Q 1) * c.he

@[frame_ein]
theorem dfs_v023 [c : Nil e] :
    dfs AJ 0 2 3 0 = -GG 0 0 4 * e ∧
    dfs AJ 0 2 3 1 = 2 * G 0 3 * e + 2 * al * al1 + 2 * al1 + G 0 0 * al * e + G 0 5 * al * e + GG 0 3 1 * e + Q 0 * al1 * e + Q 5 * al1 * e - GG 0 1 4 * e ∧
    dfs AJ 0 2 3 2 = G 0 1 * al * e + GG 0 3 3 * e + Q 1 * al1 * e - 2 * G 0 1 * e - GG 0 2 4 * e ∧
    dfs AJ 0 2 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 0 * Q 5 + G 0 5 * Q 0 - 2 * G 0 2 * Q 2) * c.he
  · fr_calc dfs using (G 0 1 * Q 5 + G 0 5 * Q 1 - G 0 2 * Q 4 - G 0 4 * Q 2) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v030 [c : Nil e] :
    dfs AJ 0 3 0 0 = 0 ∧
    dfs AJ 0 3 0 1 = GG 0 0 2 * e ∧
    dfs AJ 0 3 0 2 = GG 0 0 4 * e ∧
    dfs AJ 0 3 0 3 = GG 0 0 5 * e + al2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v031 [c : Nil e] :
    dfs AJ 0 3 1 0 = -GG 0 0 2 * e ∧
    dfs AJ 0 3 1 1 = 0 ∧
    dfs AJ 0 3 1 2 = 2 * G 0 5 * e + 2 * al * al1 + 2 * al1 + G 0 0 * al * e + G 0 3 * al * e + GG 0 1 4 * e + Q 0 * al1 * e + Q 3 * al1 * e - GG 0 2 2 * e ∧
    dfs AJ 0 3 1 3 = G 0 4 * al * e + GG 0 1 5 * e + Q 4 * al1 * e - 2 * G 0 4 * e - GG 0 3 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 0 * Q 3 + G 0 3 * Q 0 - 2 * G 0 1 * Q 1) * c.he
  · fr_calc dfs using (G 0 0 * Q 4 + G 0 4 * Q 0 - G 0 1 * Q 2 - G 0 2 * Q 1) * c.he

@[frame_ein]
theorem dfs_v032 [c : Nil e] :
    dfs AJ 0 3 2 0 = -GG 0 0 4 * e ∧
    dfs AJ 0 3 2 1 = GG 0 2 2 * e - 2 * G 0 5 * e - 2 * al * al1 - 2 * al1 - G 0 0 * al * e - G 0 3 * al * e - GG 0 1 4 * e - Q 0 * al1 * e - Q 3 * al1 * e ∧
    dfs AJ 0 3 2 2 = 0 ∧
    dfs AJ 0 3 2 3 = 2 * G 0 2 * e + GG 0 2 5 * e - G 0 2 * al * e - GG 0 3 4 * e - Q 2 * al1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (2 * G 0 1 * Q 1 - G 0 0 * Q 3 - G 0 3 * Q 0) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 1 * Q 4 + G 0 4 * Q 1 - G 0 2 * Q 3 - G 0 3 * Q 2) * c.he

@[frame_ein]
theorem dfs_v033 [c : Nil e] :
    dfs AJ 0 3 3 0 = -GG 0 0 5 * e - al2 ∧
    dfs AJ 0 3 3 1 = 2 * G 0 4 * e + GG 0 3 2 * e - G 0 4 * al * e - GG 0 1 5 * e - Q 4 * al1 * e ∧
    dfs AJ 0 3 3 2 = G 0 2 * al * e + GG 0 3 4 * e + Q 2 * al1 * e - 2 * G 0 2 * e - GG 0 2 5 * e ∧
    dfs AJ 0 3 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 0 1 * Q 2 + G 0 2 * Q 1 - G 0 0 * Q 4 - G 0 4 * Q 0) * c.he
  · fr_calc dfs using (G 0 2 * Q 3 + G 0 3 * Q 2 - G 0 1 * Q 4 - G 0 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v110 [c : Nil e] :
    dfs AJ 1 1 0 0 = 0 ∧
    dfs AJ 1 1 0 1 = GG 1 0 0 * e ∧
    dfs AJ 1 1 0 2 = GG 1 0 1 * e ∧
    dfs AJ 1 1 0 3 = GG 1 0 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v111 [c : Nil e] :
    dfs AJ 1 1 1 0 = -GG 1 0 0 * e ∧
    dfs AJ 1 1 1 1 = 0 ∧
    dfs AJ 1 1 1 2 = 2 * G 1 2 * e + GG 1 1 1 * e - G 1 2 * al * e - GG 1 2 0 * e ∧
    dfs AJ 1 1 1 3 = G 1 1 * al * e + GG 1 1 2 * e - 2 * G 1 1 * e - GG 1 3 0 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 1 * Q 4 + G 1 4 * Q 1 - G 1 2 * Q 3 - G 1 3 * Q 2) * c.he
  · fr_calc dfs using (G 1 1 * Q 5 + G 1 5 * Q 1 - G 1 2 * Q 4 - G 1 4 * Q 2) * c.he

@[frame_ein]
theorem dfs_v112 [c : Nil e] :
    dfs AJ 1 1 2 0 = -GG 1 0 1 * e ∧
    dfs AJ 1 1 2 1 = G 1 2 * al * e + GG 1 2 0 * e - 2 * G 1 2 * e - GG 1 1 1 * e ∧
    dfs AJ 1 1 2 2 = 0 ∧
    dfs AJ 1 1 2 3 = 2 * G 1 0 * e + G 1 3 * al * e + G 1 5 * al * e + GG 1 2 2 * e - GG 1 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 2 * Q 3 + G 1 3 * Q 2 - G 1 1 * Q 4 - G 1 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 3 * Q 5 + G 1 5 * Q 3 - 2 * G 1 4 * Q 4) * c.he

@[frame_ein]
theorem dfs_v113 [c : Nil e] :
    dfs AJ 1 1 3 0 = -GG 1 0 2 * e ∧
    dfs AJ 1 1 3 1 = 2 * G 1 1 * e + GG 1 3 0 * e - G 1 1 * al * e - GG 1 1 2 * e ∧
    dfs AJ 1 1 3 2 = GG 1 3 1 * e - 2 * G 1 0 * e - G 1 3 * al * e - G 1 5 * al * e - GG 1 2 2 * e ∧
    dfs AJ 1 1 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 2 * Q 4 + G 1 4 * Q 2 - G 1 1 * Q 5 - G 1 5 * Q 1) * c.he
  · fr_calc dfs using (2 * G 1 4 * Q 4 - G 1 3 * Q 5 - G 1 5 * Q 3) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v120 [c : Nil e] :
    dfs AJ 1 2 0 0 = 0 ∧
    dfs AJ 1 2 0 1 = GG 1 0 1 * e ∧
    dfs AJ 1 2 0 2 = GG 1 0 3 * e ∧
    dfs AJ 1 2 0 3 = GG 1 0 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v121 [c : Nil e] :
    dfs AJ 1 2 1 0 = -GG 1 0 1 * e ∧
    dfs AJ 1 2 1 1 = 0 ∧
    dfs AJ 1 2 1 2 = 2 * G 1 4 * e + GG 1 1 3 * e - G 1 4 * al * e - GG 1 2 1 * e ∧
    dfs AJ 1 2 1 3 = GG 1 1 4 * e - 2 * G 1 3 * e - G 1 0 * al * e - G 1 5 * al * e - GG 1 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 1 * Q 2 + G 1 2 * Q 1 - G 1 0 * Q 4 - G 1 4 * Q 0) * c.he
  · fr_calc dfs using (2 * G 1 2 * Q 2 - G 1 0 * Q 5 - G 1 5 * Q 0) * c.he

@[frame_ein]
theorem dfs_v122 [c : Nil e] :
    dfs AJ 1 2 2 0 = -GG 1 0 3 * e ∧
    dfs AJ 1 2 2 1 = G 1 4 * al * e + GG 1 2 1 * e - 2 * G 1 4 * e - GG 1 1 3 * e ∧
    dfs AJ 1 2 2 2 = 0 ∧
    dfs AJ 1 2 2 3 = 2 * G 1 1 * e + GG 1 2 4 * e - G 1 1 * al * e - GG 1 3 3 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 0 * Q 4 + G 1 4 * Q 0 - G 1 1 * Q 2 - G 1 2 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 2 * Q 4 + G 1 4 * Q 2 - G 1 1 * Q 5 - G 1 5 * Q 1) * c.he

@[frame_ein]
theorem dfs_v123 [c : Nil e] :
    dfs AJ 1 2 3 0 = -GG 1 0 4 * e ∧
    dfs AJ 1 2 3 1 = 2 * G 1 3 * e + G 1 0 * al * e + G 1 5 * al * e + GG 1 3 1 * e - GG 1 1 4 * e ∧
    dfs AJ 1 2 3 2 = G 1 1 * al * e + GG 1 3 3 * e - 2 * G 1 1 * e - GG 1 2 4 * e ∧
    dfs AJ 1 2 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 0 * Q 5 + G 1 5 * Q 0 - 2 * G 1 2 * Q 2) * c.he
  · fr_calc dfs using (G 1 1 * Q 5 + G 1 5 * Q 1 - G 1 2 * Q 4 - G 1 4 * Q 2) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v130 [c : Nil e] :
    dfs AJ 1 3 0 0 = 0 ∧
    dfs AJ 1 3 0 1 = GG 1 0 2 * e ∧
    dfs AJ 1 3 0 2 = GG 1 0 4 * e ∧
    dfs AJ 1 3 0 3 = GG 1 0 5 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v131 [c : Nil e] :
    dfs AJ 1 3 1 0 = -GG 1 0 2 * e ∧
    dfs AJ 1 3 1 1 = 0 ∧
    dfs AJ 1 3 1 2 = 2 * G 1 5 * e + G 1 0 * al * e + G 1 3 * al * e + GG 1 1 4 * e - GG 1 2 2 * e ∧
    dfs AJ 1 3 1 3 = G 1 4 * al * e + GG 1 1 5 * e - 2 * G 1 4 * e - GG 1 3 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 0 * Q 3 + G 1 3 * Q 0 - 2 * G 1 1 * Q 1) * c.he
  · fr_calc dfs using (G 1 0 * Q 4 + G 1 4 * Q 0 - G 1 1 * Q 2 - G 1 2 * Q 1) * c.he

@[frame_ein]
theorem dfs_v132 [c : Nil e] :
    dfs AJ 1 3 2 0 = -GG 1 0 4 * e ∧
    dfs AJ 1 3 2 1 = GG 1 2 2 * e - 2 * G 1 5 * e - G 1 0 * al * e - G 1 3 * al * e - GG 1 1 4 * e ∧
    dfs AJ 1 3 2 2 = 0 ∧
    dfs AJ 1 3 2 3 = 2 * G 1 2 * e + GG 1 2 5 * e - G 1 2 * al * e - GG 1 3 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (2 * G 1 1 * Q 1 - G 1 0 * Q 3 - G 1 3 * Q 0) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 1 * Q 4 + G 1 4 * Q 1 - G 1 2 * Q 3 - G 1 3 * Q 2) * c.he

@[frame_ein]
theorem dfs_v133 [c : Nil e] :
    dfs AJ 1 3 3 0 = -GG 1 0 5 * e ∧
    dfs AJ 1 3 3 1 = 2 * G 1 4 * e + GG 1 3 2 * e - G 1 4 * al * e - GG 1 1 5 * e ∧
    dfs AJ 1 3 3 2 = G 1 2 * al * e + GG 1 3 4 * e - 2 * G 1 2 * e - GG 1 2 5 * e ∧
    dfs AJ 1 3 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 1 1 * Q 2 + G 1 2 * Q 1 - G 1 0 * Q 4 - G 1 4 * Q 0) * c.he
  · fr_calc dfs using (G 1 2 * Q 3 + G 1 3 * Q 2 - G 1 1 * Q 4 - G 1 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v210 [c : Nil e] :
    dfs AJ 2 1 0 0 = 0 ∧
    dfs AJ 2 1 0 1 = GG 2 0 0 * e ∧
    dfs AJ 2 1 0 2 = GG 2 0 1 * e ∧
    dfs AJ 2 1 0 3 = GG 2 0 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v211 [c : Nil e] :
    dfs AJ 2 1 1 0 = -GG 2 0 0 * e ∧
    dfs AJ 2 1 1 1 = 0 ∧
    dfs AJ 2 1 1 2 = 2 * G 2 2 * e + GG 2 1 1 * e - G 2 2 * al * e - GG 2 2 0 * e ∧
    dfs AJ 2 1 1 3 = G 2 1 * al * e + GG 2 1 2 * e - 2 * G 2 1 * e - GG 2 3 0 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 1 * Q 4 + G 2 4 * Q 1 - G 2 2 * Q 3 - G 2 3 * Q 2) * c.he
  · fr_calc dfs using (G 2 1 * Q 5 + G 2 5 * Q 1 - G 2 2 * Q 4 - G 2 4 * Q 2) * c.he

@[frame_ein]
theorem dfs_v212 [c : Nil e] :
    dfs AJ 2 1 2 0 = -GG 2 0 1 * e ∧
    dfs AJ 2 1 2 1 = G 2 2 * al * e + GG 2 2 0 * e - 2 * G 2 2 * e - GG 2 1 1 * e ∧
    dfs AJ 2 1 2 2 = 0 ∧
    dfs AJ 2 1 2 3 = 2 * G 2 0 * e + G 2 3 * al * e + G 2 5 * al * e + GG 2 2 2 * e - GG 2 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 2 * Q 3 + G 2 3 * Q 2 - G 2 1 * Q 4 - G 2 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 3 * Q 5 + G 2 5 * Q 3 - 2 * G 2 4 * Q 4) * c.he

@[frame_ein]
theorem dfs_v213 [c : Nil e] :
    dfs AJ 2 1 3 0 = -GG 2 0 2 * e ∧
    dfs AJ 2 1 3 1 = 2 * G 2 1 * e + GG 2 3 0 * e - G 2 1 * al * e - GG 2 1 2 * e ∧
    dfs AJ 2 1 3 2 = GG 2 3 1 * e - 2 * G 2 0 * e - G 2 3 * al * e - G 2 5 * al * e - GG 2 2 2 * e ∧
    dfs AJ 2 1 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 2 * Q 4 + G 2 4 * Q 2 - G 2 1 * Q 5 - G 2 5 * Q 1) * c.he
  · fr_calc dfs using (2 * G 2 4 * Q 4 - G 2 3 * Q 5 - G 2 5 * Q 3) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v220 [c : Nil e] :
    dfs AJ 2 2 0 0 = 0 ∧
    dfs AJ 2 2 0 1 = GG 2 0 1 * e ∧
    dfs AJ 2 2 0 2 = GG 2 0 3 * e ∧
    dfs AJ 2 2 0 3 = GG 2 0 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v221 [c : Nil e] :
    dfs AJ 2 2 1 0 = -GG 2 0 1 * e ∧
    dfs AJ 2 2 1 1 = 0 ∧
    dfs AJ 2 2 1 2 = 2 * G 2 4 * e + GG 2 1 3 * e - G 2 4 * al * e - GG 2 2 1 * e ∧
    dfs AJ 2 2 1 3 = GG 2 1 4 * e - 2 * G 2 3 * e - G 2 0 * al * e - G 2 5 * al * e - GG 2 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 1 * Q 2 + G 2 2 * Q 1 - G 2 0 * Q 4 - G 2 4 * Q 0) * c.he
  · fr_calc dfs using (2 * G 2 2 * Q 2 - G 2 0 * Q 5 - G 2 5 * Q 0) * c.he

@[frame_ein]
theorem dfs_v222 [c : Nil e] :
    dfs AJ 2 2 2 0 = -GG 2 0 3 * e ∧
    dfs AJ 2 2 2 1 = G 2 4 * al * e + GG 2 2 1 * e - 2 * G 2 4 * e - GG 2 1 3 * e ∧
    dfs AJ 2 2 2 2 = 0 ∧
    dfs AJ 2 2 2 3 = 2 * G 2 1 * e + GG 2 2 4 * e - G 2 1 * al * e - GG 2 3 3 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 0 * Q 4 + G 2 4 * Q 0 - G 2 1 * Q 2 - G 2 2 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 2 * Q 4 + G 2 4 * Q 2 - G 2 1 * Q 5 - G 2 5 * Q 1) * c.he

@[frame_ein]
theorem dfs_v223 [c : Nil e] :
    dfs AJ 2 2 3 0 = -GG 2 0 4 * e ∧
    dfs AJ 2 2 3 1 = 2 * G 2 3 * e + G 2 0 * al * e + G 2 5 * al * e + GG 2 3 1 * e - GG 2 1 4 * e ∧
    dfs AJ 2 2 3 2 = G 2 1 * al * e + GG 2 3 3 * e - 2 * G 2 1 * e - GG 2 2 4 * e ∧
    dfs AJ 2 2 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 0 * Q 5 + G 2 5 * Q 0 - 2 * G 2 2 * Q 2) * c.he
  · fr_calc dfs using (G 2 1 * Q 5 + G 2 5 * Q 1 - G 2 2 * Q 4 - G 2 4 * Q 2) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v230 [c : Nil e] :
    dfs AJ 2 3 0 0 = 0 ∧
    dfs AJ 2 3 0 1 = GG 2 0 2 * e ∧
    dfs AJ 2 3 0 2 = GG 2 0 4 * e ∧
    dfs AJ 2 3 0 3 = GG 2 0 5 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v231 [c : Nil e] :
    dfs AJ 2 3 1 0 = -GG 2 0 2 * e ∧
    dfs AJ 2 3 1 1 = 0 ∧
    dfs AJ 2 3 1 2 = 2 * G 2 5 * e + G 2 0 * al * e + G 2 3 * al * e + GG 2 1 4 * e - GG 2 2 2 * e ∧
    dfs AJ 2 3 1 3 = G 2 4 * al * e + GG 2 1 5 * e - 2 * G 2 4 * e - GG 2 3 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 0 * Q 3 + G 2 3 * Q 0 - 2 * G 2 1 * Q 1) * c.he
  · fr_calc dfs using (G 2 0 * Q 4 + G 2 4 * Q 0 - G 2 1 * Q 2 - G 2 2 * Q 1) * c.he

@[frame_ein]
theorem dfs_v232 [c : Nil e] :
    dfs AJ 2 3 2 0 = -GG 2 0 4 * e ∧
    dfs AJ 2 3 2 1 = GG 2 2 2 * e - 2 * G 2 5 * e - G 2 0 * al * e - G 2 3 * al * e - GG 2 1 4 * e ∧
    dfs AJ 2 3 2 2 = 0 ∧
    dfs AJ 2 3 2 3 = 2 * G 2 2 * e + GG 2 2 5 * e - G 2 2 * al * e - GG 2 3 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (2 * G 2 1 * Q 1 - G 2 0 * Q 3 - G 2 3 * Q 0) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 1 * Q 4 + G 2 4 * Q 1 - G 2 2 * Q 3 - G 2 3 * Q 2) * c.he

@[frame_ein]
theorem dfs_v233 [c : Nil e] :
    dfs AJ 2 3 3 0 = -GG 2 0 5 * e ∧
    dfs AJ 2 3 3 1 = 2 * G 2 4 * e + GG 2 3 2 * e - G 2 4 * al * e - GG 2 1 5 * e ∧
    dfs AJ 2 3 3 2 = G 2 2 * al * e + GG 2 3 4 * e - 2 * G 2 2 * e - GG 2 2 5 * e ∧
    dfs AJ 2 3 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 2 1 * Q 2 + G 2 2 * Q 1 - G 2 0 * Q 4 - G 2 4 * Q 0) * c.he
  · fr_calc dfs using (G 2 2 * Q 3 + G 2 3 * Q 2 - G 2 1 * Q 4 - G 2 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v310 [c : Nil e] :
    dfs AJ 3 1 0 0 = 0 ∧
    dfs AJ 3 1 0 1 = GG 3 0 0 * e ∧
    dfs AJ 3 1 0 2 = GG 3 0 1 * e ∧
    dfs AJ 3 1 0 3 = GG 3 0 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v311 [c : Nil e] :
    dfs AJ 3 1 1 0 = -GG 3 0 0 * e ∧
    dfs AJ 3 1 1 1 = 0 ∧
    dfs AJ 3 1 1 2 = 2 * G 3 2 * e + GG 3 1 1 * e - G 3 2 * al * e - GG 3 2 0 * e ∧
    dfs AJ 3 1 1 3 = G 3 1 * al * e + GG 3 1 2 * e - 2 * G 3 1 * e - GG 3 3 0 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 1 * Q 4 + G 3 4 * Q 1 - G 3 2 * Q 3 - G 3 3 * Q 2) * c.he
  · fr_calc dfs using (G 3 1 * Q 5 + G 3 5 * Q 1 - G 3 2 * Q 4 - G 3 4 * Q 2) * c.he

@[frame_ein]
theorem dfs_v312 [c : Nil e] :
    dfs AJ 3 1 2 0 = -GG 3 0 1 * e ∧
    dfs AJ 3 1 2 1 = G 3 2 * al * e + GG 3 2 0 * e - 2 * G 3 2 * e - GG 3 1 1 * e ∧
    dfs AJ 3 1 2 2 = 0 ∧
    dfs AJ 3 1 2 3 = 2 * G 3 0 * e + G 3 3 * al * e + G 3 5 * al * e + GG 3 2 2 * e - GG 3 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 2 * Q 3 + G 3 3 * Q 2 - G 3 1 * Q 4 - G 3 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 3 * Q 5 + G 3 5 * Q 3 - 2 * G 3 4 * Q 4) * c.he

@[frame_ein]
theorem dfs_v313 [c : Nil e] :
    dfs AJ 3 1 3 0 = -GG 3 0 2 * e ∧
    dfs AJ 3 1 3 1 = 2 * G 3 1 * e + GG 3 3 0 * e - G 3 1 * al * e - GG 3 1 2 * e ∧
    dfs AJ 3 1 3 2 = GG 3 3 1 * e - 2 * G 3 0 * e - G 3 3 * al * e - G 3 5 * al * e - GG 3 2 2 * e ∧
    dfs AJ 3 1 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 2 * Q 4 + G 3 4 * Q 2 - G 3 1 * Q 5 - G 3 5 * Q 1) * c.he
  · fr_calc dfs using (2 * G 3 4 * Q 4 - G 3 3 * Q 5 - G 3 5 * Q 3) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v320 [c : Nil e] :
    dfs AJ 3 2 0 0 = 0 ∧
    dfs AJ 3 2 0 1 = GG 3 0 1 * e ∧
    dfs AJ 3 2 0 2 = GG 3 0 3 * e ∧
    dfs AJ 3 2 0 3 = GG 3 0 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v321 [c : Nil e] :
    dfs AJ 3 2 1 0 = -GG 3 0 1 * e ∧
    dfs AJ 3 2 1 1 = 0 ∧
    dfs AJ 3 2 1 2 = 2 * G 3 4 * e + GG 3 1 3 * e - G 3 4 * al * e - GG 3 2 1 * e ∧
    dfs AJ 3 2 1 3 = GG 3 1 4 * e - 2 * G 3 3 * e - G 3 0 * al * e - G 3 5 * al * e - GG 3 3 1 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 1 * Q 2 + G 3 2 * Q 1 - G 3 0 * Q 4 - G 3 4 * Q 0) * c.he
  · fr_calc dfs using (2 * G 3 2 * Q 2 - G 3 0 * Q 5 - G 3 5 * Q 0) * c.he

@[frame_ein]
theorem dfs_v322 [c : Nil e] :
    dfs AJ 3 2 2 0 = -GG 3 0 3 * e ∧
    dfs AJ 3 2 2 1 = G 3 4 * al * e + GG 3 2 1 * e - 2 * G 3 4 * e - GG 3 1 3 * e ∧
    dfs AJ 3 2 2 2 = 0 ∧
    dfs AJ 3 2 2 3 = 2 * G 3 1 * e + GG 3 2 4 * e - G 3 1 * al * e - GG 3 3 3 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 0 * Q 4 + G 3 4 * Q 0 - G 3 1 * Q 2 - G 3 2 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 2 * Q 4 + G 3 4 * Q 2 - G 3 1 * Q 5 - G 3 5 * Q 1) * c.he

@[frame_ein]
theorem dfs_v323 [c : Nil e] :
    dfs AJ 3 2 3 0 = -GG 3 0 4 * e ∧
    dfs AJ 3 2 3 1 = 2 * G 3 3 * e + G 3 0 * al * e + G 3 5 * al * e + GG 3 3 1 * e - GG 3 1 4 * e ∧
    dfs AJ 3 2 3 2 = G 3 1 * al * e + GG 3 3 3 * e - 2 * G 3 1 * e - GG 3 2 4 * e ∧
    dfs AJ 3 2 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 0 * Q 5 + G 3 5 * Q 0 - 2 * G 3 2 * Q 2) * c.he
  · fr_calc dfs using (G 3 1 * Q 5 + G 3 5 * Q 1 - G 3 2 * Q 4 - G 3 4 * Q 2) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v330 [c : Nil e] :
    dfs AJ 3 3 0 0 = 0 ∧
    dfs AJ 3 3 0 1 = GG 3 0 2 * e ∧
    dfs AJ 3 3 0 2 = GG 3 0 4 * e ∧
    dfs AJ 3 3 0 3 = GG 3 0 5 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he

@[frame_ein]
theorem dfs_v331 [c : Nil e] :
    dfs AJ 3 3 1 0 = -GG 3 0 2 * e ∧
    dfs AJ 3 3 1 1 = 0 ∧
    dfs AJ 3 3 1 2 = 2 * G 3 5 * e + G 3 0 * al * e + G 3 3 * al * e + GG 3 1 4 * e - GG 3 2 2 * e ∧
    dfs AJ 3 3 1 3 = G 3 4 * al * e + GG 3 1 5 * e - 2 * G 3 4 * e - GG 3 3 2 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 0 * Q 3 + G 3 3 * Q 0 - 2 * G 3 1 * Q 1) * c.he
  · fr_calc dfs using (G 3 0 * Q 4 + G 3 4 * Q 0 - G 3 1 * Q 2 - G 3 2 * Q 1) * c.he

@[frame_ein]
theorem dfs_v332 [c : Nil e] :
    dfs AJ 3 3 2 0 = -GG 3 0 4 * e ∧
    dfs AJ 3 3 2 1 = GG 3 2 2 * e - 2 * G 3 5 * e - G 3 0 * al * e - G 3 3 * al * e - GG 3 1 4 * e ∧
    dfs AJ 3 3 2 2 = 0 ∧
    dfs AJ 3 3 2 3 = 2 * G 3 2 * e + GG 3 2 5 * e - G 3 2 * al * e - GG 3 3 4 * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (2 * G 3 1 * Q 1 - G 3 0 * Q 3 - G 3 3 * Q 0) * c.he
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 1 * Q 4 + G 3 4 * Q 1 - G 3 2 * Q 3 - G 3 3 * Q 2) * c.he

@[frame_ein]
theorem dfs_v333 [c : Nil e] :
    dfs AJ 3 3 3 0 = -GG 3 0 5 * e ∧
    dfs AJ 3 3 3 1 = 2 * G 3 4 * e + GG 3 3 2 * e - G 3 4 * al * e - GG 3 1 5 * e ∧
    dfs AJ 3 3 3 2 = G 3 2 * al * e + GG 3 3 4 * e - 2 * G 3 2 * e - GG 3 2 5 * e ∧
    dfs AJ 3 3 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfs using (0 : R) * c.he
  · fr_calc dfs using (G 3 1 * Q 2 + G 3 2 * Q 1 - G 3 0 * Q 4 - G 3 4 * Q 0) * c.he
  · fr_calc dfs using (G 3 2 * Q 3 + G 3 3 * Q 2 - G 3 1 * Q 4 - G 3 4 * Q 1) * c.he
  · fr_calc dfs using (0 : R) * c.he

/-! 逆計量の微分の値 -/

@[frame_ein]
theorem dgi_v00 [c : CtU U Ui e] :
    dgi JJ 0 0 0 = U1 * Ui * Ui ∧
    dgi JJ 0 0 1 = 0 ∧
    dgi JJ 0 0 2 = 0 ∧
    dgi JJ 0 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he

@[frame_ein]
theorem dgi_v01 [c : CtU U Ui e] :
    dgi JJ 0 1 0 = 0 ∧
    dgi JJ 0 1 1 = P 0 * U1 * Ui * Ui * e - D 0 0 * Ui * e - U1 * Ui * Ui ∧
    dgi JJ 0 1 2 = P 1 * U1 * Ui * Ui * e - D 0 1 * Ui * e ∧
    dgi JJ 0 1 3 = P 2 * U1 * Ui * Ui * e - D 0 2 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 0 0 * Ui * e) * c.hU + (2 * D 0 0 * P 0 * U * Ui * Ui + 2 * D 0 1 * P 1 * U * Ui * Ui + 2 * D 0 2 * P 2 * U * Ui * Ui + P 0 * P 0 * U1 * Ui * Ui + P 1 * P 1 * U1 * Ui * Ui + P 2 * P 2 * U1 * Ui * Ui - 2 * D 0 1 * P 0 * P 1 * U * Ui * Ui * e - 2 * D 0 2 * P 0 * P 2 * U * Ui * Ui * e - 2 * D 0 4 * P 1 * P 2 * U * Ui * Ui * e - 2 * P 0 * P 1 * P 1 * U1 * Ui * Ui * e - 2 * P 0 * P 2 * P 2 * U1 * Ui * Ui * e - 2 * P 1 * P 2 * P 4 * U1 * Ui * Ui * e - D 0 0 * P 0 * P 0 * U * Ui * Ui * e - D 0 3 * P 1 * P 1 * U * Ui * Ui * e - D 0 5 * P 2 * P 2 * U * Ui * Ui * e - P 0 * P 0 * P 0 * U1 * Ui * Ui * e - P 1 * P 1 * P 3 * U1 * Ui * Ui * e - P 2 * P 2 * P 5 * U1 * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 0 1 * Ui * e) * c.hU + (D 0 0 * P 1 * U * Ui * Ui + D 0 1 * P 0 * U * Ui * Ui + D 0 1 * P 3 * U * Ui * Ui + D 0 2 * P 4 * U * Ui * Ui + D 0 3 * P 1 * U * Ui * Ui + D 0 4 * P 2 * U * Ui * Ui + P 0 * P 1 * U1 * Ui * Ui + P 1 * P 3 * U1 * Ui * Ui + P 2 * P 4 * U1 * Ui * Ui - D 0 0 * P 0 * P 1 * U * Ui * Ui * e - D 0 1 * P 0 * P 3 * U * Ui * Ui * e - D 0 1 * P 1 * P 1 * U * Ui * Ui * e - D 0 2 * P 0 * P 4 * U * Ui * Ui * e - D 0 2 * P 1 * P 2 * U * Ui * Ui * e - D 0 3 * P 1 * P 3 * U * Ui * Ui * e - D 0 4 * P 1 * P 4 * U * Ui * Ui * e - D 0 4 * P 2 * P 3 * U * Ui * Ui * e - D 0 5 * P 2 * P 4 * U * Ui * Ui * e - P 0 * P 0 * P 1 * U1 * Ui * Ui * e - P 0 * P 1 * P 3 * U1 * Ui * Ui * e - P 0 * P 2 * P 4 * U1 * Ui * Ui * e - P 1 * P 1 * P 1 * U1 * Ui * Ui * e - P 1 * P 2 * P 2 * U1 * Ui * Ui * e - P 1 * P 3 * P 3 * U1 * Ui * Ui * e - P 1 * P 4 * P 4 * U1 * Ui * Ui * e - P 2 * P 3 * P 4 * U1 * Ui * Ui * e - P 2 * P 4 * P 5 * U1 * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 0 2 * Ui * e) * c.hU + (D 0 0 * P 2 * U * Ui * Ui + D 0 1 * P 4 * U * Ui * Ui + D 0 2 * P 0 * U * Ui * Ui + D 0 2 * P 5 * U * Ui * Ui + D 0 4 * P 1 * U * Ui * Ui + D 0 5 * P 2 * U * Ui * Ui + P 0 * P 2 * U1 * Ui * Ui + P 1 * P 4 * U1 * Ui * Ui + P 2 * P 5 * U1 * Ui * Ui - D 0 0 * P 0 * P 2 * U * Ui * Ui * e - D 0 1 * P 0 * P 4 * U * Ui * Ui * e - D 0 1 * P 1 * P 2 * U * Ui * Ui * e - D 0 2 * P 0 * P 5 * U * Ui * Ui * e - D 0 2 * P 2 * P 2 * U * Ui * Ui * e - D 0 3 * P 1 * P 4 * U * Ui * Ui * e - D 0 4 * P 1 * P 5 * U * Ui * Ui * e - D 0 4 * P 2 * P 4 * U * Ui * Ui * e - D 0 5 * P 2 * P 5 * U * Ui * Ui * e - P 0 * P 0 * P 2 * U1 * Ui * Ui * e - P 0 * P 1 * P 4 * U1 * Ui * Ui * e - P 0 * P 2 * P 5 * U1 * Ui * Ui * e - P 1 * P 1 * P 2 * U1 * Ui * Ui * e - P 1 * P 3 * P 4 * U1 * Ui * Ui * e - P 1 * P 4 * P 5 * U1 * Ui * Ui * e - P 2 * P 2 * P 2 * U1 * Ui * Ui * e - P 2 * P 4 * P 4 * U1 * Ui * Ui * e - P 2 * P 5 * P 5 * U1 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v02 [c : CtU U Ui e] :
    dgi JJ 0 2 0 = 0 ∧
    dgi JJ 0 2 1 = P 1 * U1 * Ui * Ui * e - D 0 1 * Ui * e ∧
    dgi JJ 0 2 2 = P 3 * U1 * Ui * Ui * e - D 0 3 * Ui * e - U1 * Ui * Ui ∧
    dgi JJ 0 2 3 = P 4 * U1 * Ui * Ui * e - D 0 4 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 0 1 * Ui * e) * c.hU + (D 0 0 * P 1 * U * Ui * Ui + D 0 1 * P 0 * U * Ui * Ui + D 0 1 * P 3 * U * Ui * Ui + D 0 2 * P 4 * U * Ui * Ui + D 0 3 * P 1 * U * Ui * Ui + D 0 4 * P 2 * U * Ui * Ui + P 0 * P 1 * U1 * Ui * Ui + P 1 * P 3 * U1 * Ui * Ui + P 2 * P 4 * U1 * Ui * Ui - D 0 0 * P 0 * P 1 * U * Ui * Ui * e - D 0 1 * P 0 * P 3 * U * Ui * Ui * e - D 0 1 * P 1 * P 1 * U * Ui * Ui * e - D 0 2 * P 0 * P 4 * U * Ui * Ui * e - D 0 2 * P 1 * P 2 * U * Ui * Ui * e - D 0 3 * P 1 * P 3 * U * Ui * Ui * e - D 0 4 * P 1 * P 4 * U * Ui * Ui * e - D 0 4 * P 2 * P 3 * U * Ui * Ui * e - D 0 5 * P 2 * P 4 * U * Ui * Ui * e - P 0 * P 0 * P 1 * U1 * Ui * Ui * e - P 0 * P 1 * P 3 * U1 * Ui * Ui * e - P 0 * P 2 * P 4 * U1 * Ui * Ui * e - P 1 * P 1 * P 1 * U1 * Ui * Ui * e - P 1 * P 2 * P 2 * U1 * Ui * Ui * e - P 1 * P 3 * P 3 * U1 * Ui * Ui * e - P 1 * P 4 * P 4 * U1 * Ui * Ui * e - P 2 * P 3 * P 4 * U1 * Ui * Ui * e - P 2 * P 4 * P 5 * U1 * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 0 3 * Ui * e) * c.hU + (2 * D 0 1 * P 1 * U * Ui * Ui + 2 * D 0 3 * P 3 * U * Ui * Ui + 2 * D 0 4 * P 4 * U * Ui * Ui + P 1 * P 1 * U1 * Ui * Ui + P 3 * P 3 * U1 * Ui * Ui + P 4 * P 4 * U1 * Ui * Ui - 2 * D 0 1 * P 1 * P 3 * U * Ui * Ui * e - 2 * D 0 2 * P 1 * P 4 * U * Ui * Ui * e - 2 * D 0 4 * P 3 * P 4 * U * Ui * Ui * e - 2 * P 1 * P 1 * P 3 * U1 * Ui * Ui * e - 2 * P 1 * P 2 * P 4 * U1 * Ui * Ui * e - 2 * P 3 * P 4 * P 4 * U1 * Ui * Ui * e - D 0 0 * P 1 * P 1 * U * Ui * Ui * e - D 0 3 * P 3 * P 3 * U * Ui * Ui * e - D 0 5 * P 4 * P 4 * U * Ui * Ui * e - P 0 * P 1 * P 1 * U1 * Ui * Ui * e - P 3 * P 3 * P 3 * U1 * Ui * Ui * e - P 4 * P 4 * P 5 * U1 * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 0 4 * Ui * e) * c.hU + (D 0 1 * P 2 * U * Ui * Ui + D 0 2 * P 1 * U * Ui * Ui + D 0 3 * P 4 * U * Ui * Ui + D 0 4 * P 3 * U * Ui * Ui + D 0 4 * P 5 * U * Ui * Ui + D 0 5 * P 4 * U * Ui * Ui + P 1 * P 2 * U1 * Ui * Ui + P 3 * P 4 * U1 * Ui * Ui + P 4 * P 5 * U1 * Ui * Ui - D 0 0 * P 1 * P 2 * U * Ui * Ui * e - D 0 1 * P 1 * P 4 * U * Ui * Ui * e - D 0 1 * P 2 * P 3 * U * Ui * Ui * e - D 0 2 * P 1 * P 5 * U * Ui * Ui * e - D 0 2 * P 2 * P 4 * U * Ui * Ui * e - D 0 3 * P 3 * P 4 * U * Ui * Ui * e - D 0 4 * P 3 * P 5 * U * Ui * Ui * e - D 0 4 * P 4 * P 4 * U * Ui * Ui * e - D 0 5 * P 4 * P 5 * U * Ui * Ui * e - P 0 * P 1 * P 2 * U1 * Ui * Ui * e - P 1 * P 1 * P 4 * U1 * Ui * Ui * e - P 1 * P 2 * P 3 * U1 * Ui * Ui * e - P 1 * P 2 * P 5 * U1 * Ui * Ui * e - P 2 * P 2 * P 4 * U1 * Ui * Ui * e - P 3 * P 3 * P 4 * U1 * Ui * Ui * e - P 3 * P 4 * P 5 * U1 * Ui * Ui * e - P 4 * P 4 * P 4 * U1 * Ui * Ui * e - P 4 * P 5 * P 5 * U1 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v03 [c : CtU U Ui e] :
    dgi JJ 0 3 0 = 0 ∧
    dgi JJ 0 3 1 = P 2 * U1 * Ui * Ui * e - D 0 2 * Ui * e ∧
    dgi JJ 0 3 2 = P 4 * U1 * Ui * Ui * e - D 0 4 * Ui * e ∧
    dgi JJ 0 3 3 = P 5 * U1 * Ui * Ui * e - D 0 5 * Ui * e - U1 * Ui * Ui := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 0 2 * Ui * e) * c.hU + (D 0 0 * P 2 * U * Ui * Ui + D 0 1 * P 4 * U * Ui * Ui + D 0 2 * P 0 * U * Ui * Ui + D 0 2 * P 5 * U * Ui * Ui + D 0 4 * P 1 * U * Ui * Ui + D 0 5 * P 2 * U * Ui * Ui + P 0 * P 2 * U1 * Ui * Ui + P 1 * P 4 * U1 * Ui * Ui + P 2 * P 5 * U1 * Ui * Ui - D 0 0 * P 0 * P 2 * U * Ui * Ui * e - D 0 1 * P 0 * P 4 * U * Ui * Ui * e - D 0 1 * P 1 * P 2 * U * Ui * Ui * e - D 0 2 * P 0 * P 5 * U * Ui * Ui * e - D 0 2 * P 2 * P 2 * U * Ui * Ui * e - D 0 3 * P 1 * P 4 * U * Ui * Ui * e - D 0 4 * P 1 * P 5 * U * Ui * Ui * e - D 0 4 * P 2 * P 4 * U * Ui * Ui * e - D 0 5 * P 2 * P 5 * U * Ui * Ui * e - P 0 * P 0 * P 2 * U1 * Ui * Ui * e - P 0 * P 1 * P 4 * U1 * Ui * Ui * e - P 0 * P 2 * P 5 * U1 * Ui * Ui * e - P 1 * P 1 * P 2 * U1 * Ui * Ui * e - P 1 * P 3 * P 4 * U1 * Ui * Ui * e - P 1 * P 4 * P 5 * U1 * Ui * Ui * e - P 2 * P 2 * P 2 * U1 * Ui * Ui * e - P 2 * P 4 * P 4 * U1 * Ui * Ui * e - P 2 * P 5 * P 5 * U1 * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 0 4 * Ui * e) * c.hU + (D 0 1 * P 2 * U * Ui * Ui + D 0 2 * P 1 * U * Ui * Ui + D 0 3 * P 4 * U * Ui * Ui + D 0 4 * P 3 * U * Ui * Ui + D 0 4 * P 5 * U * Ui * Ui + D 0 5 * P 4 * U * Ui * Ui + P 1 * P 2 * U1 * Ui * Ui + P 3 * P 4 * U1 * Ui * Ui + P 4 * P 5 * U1 * Ui * Ui - D 0 0 * P 1 * P 2 * U * Ui * Ui * e - D 0 1 * P 1 * P 4 * U * Ui * Ui * e - D 0 1 * P 2 * P 3 * U * Ui * Ui * e - D 0 2 * P 1 * P 5 * U * Ui * Ui * e - D 0 2 * P 2 * P 4 * U * Ui * Ui * e - D 0 3 * P 3 * P 4 * U * Ui * Ui * e - D 0 4 * P 3 * P 5 * U * Ui * Ui * e - D 0 4 * P 4 * P 4 * U * Ui * Ui * e - D 0 5 * P 4 * P 5 * U * Ui * Ui * e - P 0 * P 1 * P 2 * U1 * Ui * Ui * e - P 1 * P 1 * P 4 * U1 * Ui * Ui * e - P 1 * P 2 * P 3 * U1 * Ui * Ui * e - P 1 * P 2 * P 5 * U1 * Ui * Ui * e - P 2 * P 2 * P 4 * U1 * Ui * Ui * e - P 3 * P 3 * P 4 * U1 * Ui * Ui * e - P 3 * P 4 * P 5 * U1 * Ui * Ui * e - P 4 * P 4 * P 4 * U1 * Ui * Ui * e - P 4 * P 5 * P 5 * U1 * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 0 5 * Ui * e) * c.hU + (2 * D 0 2 * P 2 * U * Ui * Ui + 2 * D 0 4 * P 4 * U * Ui * Ui + 2 * D 0 5 * P 5 * U * Ui * Ui + P 2 * P 2 * U1 * Ui * Ui + P 4 * P 4 * U1 * Ui * Ui + P 5 * P 5 * U1 * Ui * Ui - 2 * D 0 1 * P 2 * P 4 * U * Ui * Ui * e - 2 * D 0 2 * P 2 * P 5 * U * Ui * Ui * e - 2 * D 0 4 * P 4 * P 5 * U * Ui * Ui * e - 2 * P 1 * P 2 * P 4 * U1 * Ui * Ui * e - 2 * P 2 * P 2 * P 5 * U1 * Ui * Ui * e - 2 * P 4 * P 4 * P 5 * U1 * Ui * Ui * e - D 0 0 * P 2 * P 2 * U * Ui * Ui * e - D 0 3 * P 4 * P 4 * U * Ui * Ui * e - D 0 5 * P 5 * P 5 * U * Ui * Ui * e - P 0 * P 2 * P 2 * U1 * Ui * Ui * e - P 3 * P 4 * P 4 * U1 * Ui * Ui * e - P 5 * P 5 * P 5 * U1 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v10 [c : CtU U Ui e] :
    dgi JJ 1 0 0 = 0 ∧
    dgi JJ 1 0 1 = 0 ∧
    dgi JJ 1 0 2 = 0 ∧
    dgi JJ 1 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he

@[frame_ein]
theorem dgi_v11 [c : CtU U Ui e] :
    dgi JJ 1 1 0 = 0 ∧
    dgi JJ 1 1 1 = -D 1 0 * Ui * e ∧
    dgi JJ 1 1 2 = -D 1 1 * Ui * e ∧
    dgi JJ 1 1 3 = -D 1 2 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 1 0 * Ui * e) * c.hU + (2 * D 1 0 * P 0 * U * Ui * Ui + 2 * D 1 1 * P 1 * U * Ui * Ui + 2 * D 1 2 * P 2 * U * Ui * Ui - 2 * D 1 1 * P 0 * P 1 * U * Ui * Ui * e - 2 * D 1 2 * P 0 * P 2 * U * Ui * Ui * e - 2 * D 1 4 * P 1 * P 2 * U * Ui * Ui * e - D 1 0 * P 0 * P 0 * U * Ui * Ui * e - D 1 3 * P 1 * P 1 * U * Ui * Ui * e - D 1 5 * P 2 * P 2 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 1 1 * Ui * e) * c.hU + (D 1 0 * P 1 * U * Ui * Ui + D 1 1 * P 0 * U * Ui * Ui + D 1 1 * P 3 * U * Ui * Ui + D 1 2 * P 4 * U * Ui * Ui + D 1 3 * P 1 * U * Ui * Ui + D 1 4 * P 2 * U * Ui * Ui - D 1 0 * P 0 * P 1 * U * Ui * Ui * e - D 1 1 * P 0 * P 3 * U * Ui * Ui * e - D 1 1 * P 1 * P 1 * U * Ui * Ui * e - D 1 2 * P 0 * P 4 * U * Ui * Ui * e - D 1 2 * P 1 * P 2 * U * Ui * Ui * e - D 1 3 * P 1 * P 3 * U * Ui * Ui * e - D 1 4 * P 1 * P 4 * U * Ui * Ui * e - D 1 4 * P 2 * P 3 * U * Ui * Ui * e - D 1 5 * P 2 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 1 2 * Ui * e) * c.hU + (D 1 0 * P 2 * U * Ui * Ui + D 1 1 * P 4 * U * Ui * Ui + D 1 2 * P 0 * U * Ui * Ui + D 1 2 * P 5 * U * Ui * Ui + D 1 4 * P 1 * U * Ui * Ui + D 1 5 * P 2 * U * Ui * Ui - D 1 0 * P 0 * P 2 * U * Ui * Ui * e - D 1 1 * P 0 * P 4 * U * Ui * Ui * e - D 1 1 * P 1 * P 2 * U * Ui * Ui * e - D 1 2 * P 0 * P 5 * U * Ui * Ui * e - D 1 2 * P 2 * P 2 * U * Ui * Ui * e - D 1 3 * P 1 * P 4 * U * Ui * Ui * e - D 1 4 * P 1 * P 5 * U * Ui * Ui * e - D 1 4 * P 2 * P 4 * U * Ui * Ui * e - D 1 5 * P 2 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v12 [c : CtU U Ui e] :
    dgi JJ 1 2 0 = 0 ∧
    dgi JJ 1 2 1 = -D 1 1 * Ui * e ∧
    dgi JJ 1 2 2 = -D 1 3 * Ui * e ∧
    dgi JJ 1 2 3 = -D 1 4 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 1 1 * Ui * e) * c.hU + (D 1 0 * P 1 * U * Ui * Ui + D 1 1 * P 0 * U * Ui * Ui + D 1 1 * P 3 * U * Ui * Ui + D 1 2 * P 4 * U * Ui * Ui + D 1 3 * P 1 * U * Ui * Ui + D 1 4 * P 2 * U * Ui * Ui - D 1 0 * P 0 * P 1 * U * Ui * Ui * e - D 1 1 * P 0 * P 3 * U * Ui * Ui * e - D 1 1 * P 1 * P 1 * U * Ui * Ui * e - D 1 2 * P 0 * P 4 * U * Ui * Ui * e - D 1 2 * P 1 * P 2 * U * Ui * Ui * e - D 1 3 * P 1 * P 3 * U * Ui * Ui * e - D 1 4 * P 1 * P 4 * U * Ui * Ui * e - D 1 4 * P 2 * P 3 * U * Ui * Ui * e - D 1 5 * P 2 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 1 3 * Ui * e) * c.hU + (2 * D 1 1 * P 1 * U * Ui * Ui + 2 * D 1 3 * P 3 * U * Ui * Ui + 2 * D 1 4 * P 4 * U * Ui * Ui - 2 * D 1 1 * P 1 * P 3 * U * Ui * Ui * e - 2 * D 1 2 * P 1 * P 4 * U * Ui * Ui * e - 2 * D 1 4 * P 3 * P 4 * U * Ui * Ui * e - D 1 0 * P 1 * P 1 * U * Ui * Ui * e - D 1 3 * P 3 * P 3 * U * Ui * Ui * e - D 1 5 * P 4 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 1 4 * Ui * e) * c.hU + (D 1 1 * P 2 * U * Ui * Ui + D 1 2 * P 1 * U * Ui * Ui + D 1 3 * P 4 * U * Ui * Ui + D 1 4 * P 3 * U * Ui * Ui + D 1 4 * P 5 * U * Ui * Ui + D 1 5 * P 4 * U * Ui * Ui - D 1 0 * P 1 * P 2 * U * Ui * Ui * e - D 1 1 * P 1 * P 4 * U * Ui * Ui * e - D 1 1 * P 2 * P 3 * U * Ui * Ui * e - D 1 2 * P 1 * P 5 * U * Ui * Ui * e - D 1 2 * P 2 * P 4 * U * Ui * Ui * e - D 1 3 * P 3 * P 4 * U * Ui * Ui * e - D 1 4 * P 3 * P 5 * U * Ui * Ui * e - D 1 4 * P 4 * P 4 * U * Ui * Ui * e - D 1 5 * P 4 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v13 [c : CtU U Ui e] :
    dgi JJ 1 3 0 = 0 ∧
    dgi JJ 1 3 1 = -D 1 2 * Ui * e ∧
    dgi JJ 1 3 2 = -D 1 4 * Ui * e ∧
    dgi JJ 1 3 3 = -D 1 5 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 1 2 * Ui * e) * c.hU + (D 1 0 * P 2 * U * Ui * Ui + D 1 1 * P 4 * U * Ui * Ui + D 1 2 * P 0 * U * Ui * Ui + D 1 2 * P 5 * U * Ui * Ui + D 1 4 * P 1 * U * Ui * Ui + D 1 5 * P 2 * U * Ui * Ui - D 1 0 * P 0 * P 2 * U * Ui * Ui * e - D 1 1 * P 0 * P 4 * U * Ui * Ui * e - D 1 1 * P 1 * P 2 * U * Ui * Ui * e - D 1 2 * P 0 * P 5 * U * Ui * Ui * e - D 1 2 * P 2 * P 2 * U * Ui * Ui * e - D 1 3 * P 1 * P 4 * U * Ui * Ui * e - D 1 4 * P 1 * P 5 * U * Ui * Ui * e - D 1 4 * P 2 * P 4 * U * Ui * Ui * e - D 1 5 * P 2 * P 5 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 1 4 * Ui * e) * c.hU + (D 1 1 * P 2 * U * Ui * Ui + D 1 2 * P 1 * U * Ui * Ui + D 1 3 * P 4 * U * Ui * Ui + D 1 4 * P 3 * U * Ui * Ui + D 1 4 * P 5 * U * Ui * Ui + D 1 5 * P 4 * U * Ui * Ui - D 1 0 * P 1 * P 2 * U * Ui * Ui * e - D 1 1 * P 1 * P 4 * U * Ui * Ui * e - D 1 1 * P 2 * P 3 * U * Ui * Ui * e - D 1 2 * P 1 * P 5 * U * Ui * Ui * e - D 1 2 * P 2 * P 4 * U * Ui * Ui * e - D 1 3 * P 3 * P 4 * U * Ui * Ui * e - D 1 4 * P 3 * P 5 * U * Ui * Ui * e - D 1 4 * P 4 * P 4 * U * Ui * Ui * e - D 1 5 * P 4 * P 5 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 1 5 * Ui * e) * c.hU + (2 * D 1 2 * P 2 * U * Ui * Ui + 2 * D 1 4 * P 4 * U * Ui * Ui + 2 * D 1 5 * P 5 * U * Ui * Ui - 2 * D 1 1 * P 2 * P 4 * U * Ui * Ui * e - 2 * D 1 2 * P 2 * P 5 * U * Ui * Ui * e - 2 * D 1 4 * P 4 * P 5 * U * Ui * Ui * e - D 1 0 * P 2 * P 2 * U * Ui * Ui * e - D 1 3 * P 4 * P 4 * U * Ui * Ui * e - D 1 5 * P 5 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v20 [c : CtU U Ui e] :
    dgi JJ 2 0 0 = 0 ∧
    dgi JJ 2 0 1 = 0 ∧
    dgi JJ 2 0 2 = 0 ∧
    dgi JJ 2 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he

@[frame_ein]
theorem dgi_v21 [c : CtU U Ui e] :
    dgi JJ 2 1 0 = 0 ∧
    dgi JJ 2 1 1 = -D 2 0 * Ui * e ∧
    dgi JJ 2 1 2 = -D 2 1 * Ui * e ∧
    dgi JJ 2 1 3 = -D 2 2 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 2 0 * Ui * e) * c.hU + (2 * D 2 0 * P 0 * U * Ui * Ui + 2 * D 2 1 * P 1 * U * Ui * Ui + 2 * D 2 2 * P 2 * U * Ui * Ui - 2 * D 2 1 * P 0 * P 1 * U * Ui * Ui * e - 2 * D 2 2 * P 0 * P 2 * U * Ui * Ui * e - 2 * D 2 4 * P 1 * P 2 * U * Ui * Ui * e - D 2 0 * P 0 * P 0 * U * Ui * Ui * e - D 2 3 * P 1 * P 1 * U * Ui * Ui * e - D 2 5 * P 2 * P 2 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 2 1 * Ui * e) * c.hU + (D 2 0 * P 1 * U * Ui * Ui + D 2 1 * P 0 * U * Ui * Ui + D 2 1 * P 3 * U * Ui * Ui + D 2 2 * P 4 * U * Ui * Ui + D 2 3 * P 1 * U * Ui * Ui + D 2 4 * P 2 * U * Ui * Ui - D 2 0 * P 0 * P 1 * U * Ui * Ui * e - D 2 1 * P 0 * P 3 * U * Ui * Ui * e - D 2 1 * P 1 * P 1 * U * Ui * Ui * e - D 2 2 * P 0 * P 4 * U * Ui * Ui * e - D 2 2 * P 1 * P 2 * U * Ui * Ui * e - D 2 3 * P 1 * P 3 * U * Ui * Ui * e - D 2 4 * P 1 * P 4 * U * Ui * Ui * e - D 2 4 * P 2 * P 3 * U * Ui * Ui * e - D 2 5 * P 2 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 2 2 * Ui * e) * c.hU + (D 2 0 * P 2 * U * Ui * Ui + D 2 1 * P 4 * U * Ui * Ui + D 2 2 * P 0 * U * Ui * Ui + D 2 2 * P 5 * U * Ui * Ui + D 2 4 * P 1 * U * Ui * Ui + D 2 5 * P 2 * U * Ui * Ui - D 2 0 * P 0 * P 2 * U * Ui * Ui * e - D 2 1 * P 0 * P 4 * U * Ui * Ui * e - D 2 1 * P 1 * P 2 * U * Ui * Ui * e - D 2 2 * P 0 * P 5 * U * Ui * Ui * e - D 2 2 * P 2 * P 2 * U * Ui * Ui * e - D 2 3 * P 1 * P 4 * U * Ui * Ui * e - D 2 4 * P 1 * P 5 * U * Ui * Ui * e - D 2 4 * P 2 * P 4 * U * Ui * Ui * e - D 2 5 * P 2 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v22 [c : CtU U Ui e] :
    dgi JJ 2 2 0 = 0 ∧
    dgi JJ 2 2 1 = -D 2 1 * Ui * e ∧
    dgi JJ 2 2 2 = -D 2 3 * Ui * e ∧
    dgi JJ 2 2 3 = -D 2 4 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 2 1 * Ui * e) * c.hU + (D 2 0 * P 1 * U * Ui * Ui + D 2 1 * P 0 * U * Ui * Ui + D 2 1 * P 3 * U * Ui * Ui + D 2 2 * P 4 * U * Ui * Ui + D 2 3 * P 1 * U * Ui * Ui + D 2 4 * P 2 * U * Ui * Ui - D 2 0 * P 0 * P 1 * U * Ui * Ui * e - D 2 1 * P 0 * P 3 * U * Ui * Ui * e - D 2 1 * P 1 * P 1 * U * Ui * Ui * e - D 2 2 * P 0 * P 4 * U * Ui * Ui * e - D 2 2 * P 1 * P 2 * U * Ui * Ui * e - D 2 3 * P 1 * P 3 * U * Ui * Ui * e - D 2 4 * P 1 * P 4 * U * Ui * Ui * e - D 2 4 * P 2 * P 3 * U * Ui * Ui * e - D 2 5 * P 2 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 2 3 * Ui * e) * c.hU + (2 * D 2 1 * P 1 * U * Ui * Ui + 2 * D 2 3 * P 3 * U * Ui * Ui + 2 * D 2 4 * P 4 * U * Ui * Ui - 2 * D 2 1 * P 1 * P 3 * U * Ui * Ui * e - 2 * D 2 2 * P 1 * P 4 * U * Ui * Ui * e - 2 * D 2 4 * P 3 * P 4 * U * Ui * Ui * e - D 2 0 * P 1 * P 1 * U * Ui * Ui * e - D 2 3 * P 3 * P 3 * U * Ui * Ui * e - D 2 5 * P 4 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 2 4 * Ui * e) * c.hU + (D 2 1 * P 2 * U * Ui * Ui + D 2 2 * P 1 * U * Ui * Ui + D 2 3 * P 4 * U * Ui * Ui + D 2 4 * P 3 * U * Ui * Ui + D 2 4 * P 5 * U * Ui * Ui + D 2 5 * P 4 * U * Ui * Ui - D 2 0 * P 1 * P 2 * U * Ui * Ui * e - D 2 1 * P 1 * P 4 * U * Ui * Ui * e - D 2 1 * P 2 * P 3 * U * Ui * Ui * e - D 2 2 * P 1 * P 5 * U * Ui * Ui * e - D 2 2 * P 2 * P 4 * U * Ui * Ui * e - D 2 3 * P 3 * P 4 * U * Ui * Ui * e - D 2 4 * P 3 * P 5 * U * Ui * Ui * e - D 2 4 * P 4 * P 4 * U * Ui * Ui * e - D 2 5 * P 4 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v23 [c : CtU U Ui e] :
    dgi JJ 2 3 0 = 0 ∧
    dgi JJ 2 3 1 = -D 2 2 * Ui * e ∧
    dgi JJ 2 3 2 = -D 2 4 * Ui * e ∧
    dgi JJ 2 3 3 = -D 2 5 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 2 2 * Ui * e) * c.hU + (D 2 0 * P 2 * U * Ui * Ui + D 2 1 * P 4 * U * Ui * Ui + D 2 2 * P 0 * U * Ui * Ui + D 2 2 * P 5 * U * Ui * Ui + D 2 4 * P 1 * U * Ui * Ui + D 2 5 * P 2 * U * Ui * Ui - D 2 0 * P 0 * P 2 * U * Ui * Ui * e - D 2 1 * P 0 * P 4 * U * Ui * Ui * e - D 2 1 * P 1 * P 2 * U * Ui * Ui * e - D 2 2 * P 0 * P 5 * U * Ui * Ui * e - D 2 2 * P 2 * P 2 * U * Ui * Ui * e - D 2 3 * P 1 * P 4 * U * Ui * Ui * e - D 2 4 * P 1 * P 5 * U * Ui * Ui * e - D 2 4 * P 2 * P 4 * U * Ui * Ui * e - D 2 5 * P 2 * P 5 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 2 4 * Ui * e) * c.hU + (D 2 1 * P 2 * U * Ui * Ui + D 2 2 * P 1 * U * Ui * Ui + D 2 3 * P 4 * U * Ui * Ui + D 2 4 * P 3 * U * Ui * Ui + D 2 4 * P 5 * U * Ui * Ui + D 2 5 * P 4 * U * Ui * Ui - D 2 0 * P 1 * P 2 * U * Ui * Ui * e - D 2 1 * P 1 * P 4 * U * Ui * Ui * e - D 2 1 * P 2 * P 3 * U * Ui * Ui * e - D 2 2 * P 1 * P 5 * U * Ui * Ui * e - D 2 2 * P 2 * P 4 * U * Ui * Ui * e - D 2 3 * P 3 * P 4 * U * Ui * Ui * e - D 2 4 * P 3 * P 5 * U * Ui * Ui * e - D 2 4 * P 4 * P 4 * U * Ui * Ui * e - D 2 5 * P 4 * P 5 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 2 5 * Ui * e) * c.hU + (2 * D 2 2 * P 2 * U * Ui * Ui + 2 * D 2 4 * P 4 * U * Ui * Ui + 2 * D 2 5 * P 5 * U * Ui * Ui - 2 * D 2 1 * P 2 * P 4 * U * Ui * Ui * e - 2 * D 2 2 * P 2 * P 5 * U * Ui * Ui * e - 2 * D 2 4 * P 4 * P 5 * U * Ui * Ui * e - D 2 0 * P 2 * P 2 * U * Ui * Ui * e - D 2 3 * P 4 * P 4 * U * Ui * Ui * e - D 2 5 * P 5 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v30 [c : CtU U Ui e] :
    dgi JJ 3 0 0 = 0 ∧
    dgi JJ 3 0 1 = 0 ∧
    dgi JJ 3 0 2 = 0 ∧
    dgi JJ 3 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (0 : R) * c.he

@[frame_ein]
theorem dgi_v31 [c : CtU U Ui e] :
    dgi JJ 3 1 0 = 0 ∧
    dgi JJ 3 1 1 = -D 3 0 * Ui * e ∧
    dgi JJ 3 1 2 = -D 3 1 * Ui * e ∧
    dgi JJ 3 1 3 = -D 3 2 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 3 0 * Ui * e) * c.hU + (2 * D 3 0 * P 0 * U * Ui * Ui + 2 * D 3 1 * P 1 * U * Ui * Ui + 2 * D 3 2 * P 2 * U * Ui * Ui - 2 * D 3 1 * P 0 * P 1 * U * Ui * Ui * e - 2 * D 3 2 * P 0 * P 2 * U * Ui * Ui * e - 2 * D 3 4 * P 1 * P 2 * U * Ui * Ui * e - D 3 0 * P 0 * P 0 * U * Ui * Ui * e - D 3 3 * P 1 * P 1 * U * Ui * Ui * e - D 3 5 * P 2 * P 2 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 3 1 * Ui * e) * c.hU + (D 3 0 * P 1 * U * Ui * Ui + D 3 1 * P 0 * U * Ui * Ui + D 3 1 * P 3 * U * Ui * Ui + D 3 2 * P 4 * U * Ui * Ui + D 3 3 * P 1 * U * Ui * Ui + D 3 4 * P 2 * U * Ui * Ui - D 3 0 * P 0 * P 1 * U * Ui * Ui * e - D 3 1 * P 0 * P 3 * U * Ui * Ui * e - D 3 1 * P 1 * P 1 * U * Ui * Ui * e - D 3 2 * P 0 * P 4 * U * Ui * Ui * e - D 3 2 * P 1 * P 2 * U * Ui * Ui * e - D 3 3 * P 1 * P 3 * U * Ui * Ui * e - D 3 4 * P 1 * P 4 * U * Ui * Ui * e - D 3 4 * P 2 * P 3 * U * Ui * Ui * e - D 3 5 * P 2 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 3 2 * Ui * e) * c.hU + (D 3 0 * P 2 * U * Ui * Ui + D 3 1 * P 4 * U * Ui * Ui + D 3 2 * P 0 * U * Ui * Ui + D 3 2 * P 5 * U * Ui * Ui + D 3 4 * P 1 * U * Ui * Ui + D 3 5 * P 2 * U * Ui * Ui - D 3 0 * P 0 * P 2 * U * Ui * Ui * e - D 3 1 * P 0 * P 4 * U * Ui * Ui * e - D 3 1 * P 1 * P 2 * U * Ui * Ui * e - D 3 2 * P 0 * P 5 * U * Ui * Ui * e - D 3 2 * P 2 * P 2 * U * Ui * Ui * e - D 3 3 * P 1 * P 4 * U * Ui * Ui * e - D 3 4 * P 1 * P 5 * U * Ui * Ui * e - D 3 4 * P 2 * P 4 * U * Ui * Ui * e - D 3 5 * P 2 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v32 [c : CtU U Ui e] :
    dgi JJ 3 2 0 = 0 ∧
    dgi JJ 3 2 1 = -D 3 1 * Ui * e ∧
    dgi JJ 3 2 2 = -D 3 3 * Ui * e ∧
    dgi JJ 3 2 3 = -D 3 4 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 3 1 * Ui * e) * c.hU + (D 3 0 * P 1 * U * Ui * Ui + D 3 1 * P 0 * U * Ui * Ui + D 3 1 * P 3 * U * Ui * Ui + D 3 2 * P 4 * U * Ui * Ui + D 3 3 * P 1 * U * Ui * Ui + D 3 4 * P 2 * U * Ui * Ui - D 3 0 * P 0 * P 1 * U * Ui * Ui * e - D 3 1 * P 0 * P 3 * U * Ui * Ui * e - D 3 1 * P 1 * P 1 * U * Ui * Ui * e - D 3 2 * P 0 * P 4 * U * Ui * Ui * e - D 3 2 * P 1 * P 2 * U * Ui * Ui * e - D 3 3 * P 1 * P 3 * U * Ui * Ui * e - D 3 4 * P 1 * P 4 * U * Ui * Ui * e - D 3 4 * P 2 * P 3 * U * Ui * Ui * e - D 3 5 * P 2 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 3 3 * Ui * e) * c.hU + (2 * D 3 1 * P 1 * U * Ui * Ui + 2 * D 3 3 * P 3 * U * Ui * Ui + 2 * D 3 4 * P 4 * U * Ui * Ui - 2 * D 3 1 * P 1 * P 3 * U * Ui * Ui * e - 2 * D 3 2 * P 1 * P 4 * U * Ui * Ui * e - 2 * D 3 4 * P 3 * P 4 * U * Ui * Ui * e - D 3 0 * P 1 * P 1 * U * Ui * Ui * e - D 3 3 * P 3 * P 3 * U * Ui * Ui * e - D 3 5 * P 4 * P 4 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 3 4 * Ui * e) * c.hU + (D 3 1 * P 2 * U * Ui * Ui + D 3 2 * P 1 * U * Ui * Ui + D 3 3 * P 4 * U * Ui * Ui + D 3 4 * P 3 * U * Ui * Ui + D 3 4 * P 5 * U * Ui * Ui + D 3 5 * P 4 * U * Ui * Ui - D 3 0 * P 1 * P 2 * U * Ui * Ui * e - D 3 1 * P 1 * P 4 * U * Ui * Ui * e - D 3 1 * P 2 * P 3 * U * Ui * Ui * e - D 3 2 * P 1 * P 5 * U * Ui * Ui * e - D 3 2 * P 2 * P 4 * U * Ui * Ui * e - D 3 3 * P 3 * P 4 * U * Ui * Ui * e - D 3 4 * P 3 * P 5 * U * Ui * Ui * e - D 3 4 * P 4 * P 4 * U * Ui * Ui * e - D 3 5 * P 4 * P 5 * U * Ui * Ui * e) * c.he

@[frame_ein]
theorem dgi_v33 [c : CtU U Ui e] :
    dgi JJ 3 3 0 = 0 ∧
    dgi JJ 3 3 1 = -D 3 2 * Ui * e ∧
    dgi JJ 3 3 2 = -D 3 4 * Ui * e ∧
    dgi JJ 3 3 3 = -D 3 5 * Ui * e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dgi using (0 : R) * c.he
  · fr_calc dgi using (-D 3 2 * Ui * e) * c.hU + (D 3 0 * P 2 * U * Ui * Ui + D 3 1 * P 4 * U * Ui * Ui + D 3 2 * P 0 * U * Ui * Ui + D 3 2 * P 5 * U * Ui * Ui + D 3 4 * P 1 * U * Ui * Ui + D 3 5 * P 2 * U * Ui * Ui - D 3 0 * P 0 * P 2 * U * Ui * Ui * e - D 3 1 * P 0 * P 4 * U * Ui * Ui * e - D 3 1 * P 1 * P 2 * U * Ui * Ui * e - D 3 2 * P 0 * P 5 * U * Ui * Ui * e - D 3 2 * P 2 * P 2 * U * Ui * Ui * e - D 3 3 * P 1 * P 4 * U * Ui * Ui * e - D 3 4 * P 1 * P 5 * U * Ui * Ui * e - D 3 4 * P 2 * P 4 * U * Ui * Ui * e - D 3 5 * P 2 * P 5 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 3 4 * Ui * e) * c.hU + (D 3 1 * P 2 * U * Ui * Ui + D 3 2 * P 1 * U * Ui * Ui + D 3 3 * P 4 * U * Ui * Ui + D 3 4 * P 3 * U * Ui * Ui + D 3 4 * P 5 * U * Ui * Ui + D 3 5 * P 4 * U * Ui * Ui - D 3 0 * P 1 * P 2 * U * Ui * Ui * e - D 3 1 * P 1 * P 4 * U * Ui * Ui * e - D 3 1 * P 2 * P 3 * U * Ui * Ui * e - D 3 2 * P 1 * P 5 * U * Ui * Ui * e - D 3 2 * P 2 * P 4 * U * Ui * Ui * e - D 3 3 * P 3 * P 4 * U * Ui * Ui * e - D 3 4 * P 3 * P 5 * U * Ui * Ui * e - D 3 4 * P 4 * P 4 * U * Ui * Ui * e - D 3 5 * P 4 * P 5 * U * Ui * Ui * e) * c.he
  · fr_calc dgi using (-D 3 5 * Ui * e) * c.hU + (2 * D 3 2 * P 2 * U * Ui * Ui + 2 * D 3 4 * P 4 * U * Ui * Ui + 2 * D 3 5 * P 5 * U * Ui * Ui - 2 * D 3 1 * P 2 * P 4 * U * Ui * Ui * e - 2 * D 3 2 * P 2 * P 5 * U * Ui * Ui * e - 2 * D 3 4 * P 4 * P 5 * U * Ui * Ui * e - D 3 0 * P 2 * P 2 * U * Ui * Ui * e - D 3 3 * P 4 * P 4 * U * Ui * Ui * e - D 3 5 * P 5 * P 5 * U * Ui * Ui * e) * c.he

/-! F^{μν} の値 -/

@[frame_ein]
theorem fu_v10 [c : CtU U Ui e] :
    fu JJ AJ 1 0 0 = 0 ∧
    fu JJ AJ 1 0 1 = P 0 * Ui * Ui * al1 * e - G 0 0 * Ui * Ui * e - Ui * Ui * al1 ∧
    fu JJ AJ 1 0 2 = P 1 * Ui * Ui * al1 * e - G 0 1 * Ui * Ui * e ∧
    fu JJ AJ 1 0 3 = P 2 * Ui * Ui * al1 * e - G 0 2 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (G 0 0 * P 0 * Ui * Ui + G 0 1 * P 1 * Ui * Ui + G 0 2 * P 2 * Ui * Ui) * c.he
  · fr_calc fu using (G 0 0 * P 1 * Ui * Ui + G 0 1 * P 3 * Ui * Ui + G 0 2 * P 4 * Ui * Ui) * c.he
  · fr_calc fu using (G 0 0 * P 2 * Ui * Ui + G 0 1 * P 4 * Ui * Ui + G 0 2 * P 5 * Ui * Ui) * c.he

@[frame_ein]
theorem fu_v11 [c : CtU U Ui e] :
    fu JJ AJ 1 1 0 = G 0 0 * Ui * Ui * e + Ui * Ui * al1 - P 0 * Ui * Ui * al1 * e ∧
    fu JJ AJ 1 1 1 = 0 ∧
    fu JJ AJ 1 1 2 = 2 * P 2 * Ui * Ui * al * e + 2 * Q 2 * Ui * Ui * e + G 1 1 * Ui * Ui * e + P 2 * Ui * Ui * al * al * e - G 2 0 * Ui * Ui * e - Q 2 * Ui * Ui * al * e ∧
    fu JJ AJ 1 1 3 = G 1 2 * Ui * Ui * e + Q 1 * Ui * Ui * al * e - 2 * P 1 * Ui * Ui * al * e - 2 * Q 1 * Ui * Ui * e - G 3 0 * Ui * Ui * e - P 1 * Ui * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 0 * P 0 * Ui * Ui - G 0 1 * P 1 * Ui * Ui - G 0 2 * P 2 * Ui * Ui) * c.he
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (2 * P 0 * P 3 * Q 2 * Ui * Ui * e + 2 * P 1 * P 2 * Q 1 * Ui * Ui * e + 2 * P 1 * P 4 * Q 0 * Ui * Ui * e + 2 * P 1 * P 4 * Ui * Ui * al + 2 * P 2 * Q 0 * Ui * Ui + 2 * P 4 * Q 1 * Ui * Ui + G 1 1 * P 0 * P 3 * Ui * Ui * e + G 1 2 * P 0 * P 4 * Ui * Ui * e + G 2 0 * P 0 * Ui * Ui + G 2 0 * P 1 * P 1 * Ui * Ui * e + G 2 0 * P 3 * Ui * Ui + G 2 2 * P 1 * P 4 * Ui * Ui * e + G 2 2 * P 2 * Ui * Ui + G 3 0 * P 1 * P 2 * Ui * Ui * e + G 3 0 * P 4 * Ui * Ui + G 3 1 * P 2 * P 3 * Ui * Ui * e + P 0 * P 4 * Q 1 * Ui * Ui * al * e + P 0 * Q 2 * Ui * Ui * al + P 1 * P 1 * Q 2 * Ui * Ui * al * e + P 1 * P 4 * Q 3 * Ui * Ui * al * e + P 1 * P 4 * Q 5 * Ui * Ui * al * e + P 1 * P 4 * Ui * Ui * al * al + P 2 * Q 3 * Ui * Ui * al + P 2 * Q 5 * Ui * Ui * al + P 3 * Q 2 * Ui * Ui * al - 2 * P 0 * P 4 * Q 1 * Ui * Ui * e - 2 * P 0 * Q 2 * Ui * Ui - 2 * P 1 * P 1 * Q 2 * Ui * Ui * e - 2 * P 2 * P 3 * Q 0 * Ui * Ui * e - 2 * P 2 * P 3 * Ui * Ui * al - 2 * P 3 * Q 2 * Ui * Ui - G 1 1 * P 0 * Ui * Ui - G 1 1 * P 1 * P 1 * Ui * Ui * e - G 1 1 * P 3 * Ui * Ui - G 1 2 * P 1 * P 2 * Ui * Ui * e - G 1 2 * P 4 * Ui * Ui - G 2 0 * P 0 * P 3 * Ui * Ui * e - G 2 2 * P 2 * P 3 * Ui * Ui * e - G 3 0 * P 0 * P 4 * Ui * Ui * e - G 3 1 * P 1 * P 4 * Ui * Ui * e - G 3 1 * P 2 * Ui * Ui - P 0 * P 3 * Q 2 * Ui * Ui * al * e - P 1 * P 2 * Q 1 * Ui * Ui * al * e - P 2 * P 3 * Q 3 * Ui * Ui * al * e - P 2 * P 3 * Q 5 * Ui * Ui * al * e - P 2 * P 3 * Ui * Ui * al * al - P 4 * Q 1 * Ui * Ui * al) * c.he
  · fr_calc fu using (2 * P 0 * P 4 * Q 2 * Ui * Ui * e + 2 * P 0 * Q 1 * Ui * Ui + 2 * P 1 * P 5 * Q 0 * Ui * Ui * e + 2 * P 1 * P 5 * Ui * Ui * al + 2 * P 2 * P 2 * Q 1 * Ui * Ui * e + 2 * P 5 * Q 1 * Ui * Ui + G 1 1 * P 0 * P 4 * Ui * Ui * e + G 1 2 * P 0 * P 5 * Ui * Ui * e + G 2 0 * P 1 * P 2 * Ui * Ui * e + G 2 0 * P 4 * Ui * Ui + G 2 2 * P 1 * P 5 * Ui * Ui * e + G 3 0 * P 0 * Ui * Ui + G 3 0 * P 2 * P 2 * Ui * Ui * e + G 3 0 * P 5 * Ui * Ui + G 3 1 * P 1 * Ui * Ui + G 3 1 * P 2 * P 4 * Ui * Ui * e + P 0 * P 5 * Q 1 * Ui * Ui * al * e + P 1 * P 2 * Q 2 * Ui * Ui * al * e + P 1 * P 5 * Q 3 * Ui * Ui * al * e + P 1 * P 5 * Q 5 * Ui * Ui * al * e + P 1 * P 5 * Ui * Ui * al * al + P 4 * Q 2 * Ui * Ui * al - 2 * P 0 * P 5 * Q 1 * Ui * Ui * e - 2 * P 1 * P 2 * Q 2 * Ui * Ui * e - 2 * P 1 * Q 0 * Ui * Ui - 2 * P 2 * P 4 * Q 0 * Ui * Ui * e - 2 * P 2 * P 4 * Ui * Ui * al - 2 * P 4 * Q 2 * Ui * Ui - G 1 1 * P 1 * P 2 * Ui * Ui * e - G 1 1 * P 4 * Ui * Ui - G 1 2 * P 0 * Ui * Ui - G 1 2 * P 2 * P 2 * Ui * Ui * e - G 1 2 * P 5 * Ui * Ui - G 2 0 * P 0 * P 4 * Ui * Ui * e - G 2 2 * P 1 * Ui * Ui - G 2 2 * P 2 * P 4 * Ui * Ui * e - G 3 0 * P 0 * P 5 * Ui * Ui * e - G 3 1 * P 1 * P 5 * Ui * Ui * e - P 0 * P 4 * Q 2 * Ui * Ui * al * e - P 0 * Q 1 * Ui * Ui * al - P 1 * Q 3 * Ui * Ui * al - P 1 * Q 5 * Ui * Ui * al - P 2 * P 2 * Q 1 * Ui * Ui * al * e - P 2 * P 4 * Q 3 * Ui * Ui * al * e - P 2 * P 4 * Q 5 * Ui * Ui * al * e - P 2 * P 4 * Ui * Ui * al * al - P 5 * Q 1 * Ui * Ui * al) * c.he

@[frame_ein]
theorem fu_v12 [c : CtU U Ui e] :
    fu JJ AJ 1 2 0 = G 0 1 * Ui * Ui * e - P 1 * Ui * Ui * al1 * e ∧
    fu JJ AJ 1 2 1 = G 2 0 * Ui * Ui * e + Q 2 * Ui * Ui * al * e - 2 * P 2 * Ui * Ui * al * e - 2 * Q 2 * Ui * Ui * e - G 1 1 * Ui * Ui * e - P 2 * Ui * Ui * al * al * e ∧
    fu JJ AJ 1 2 2 = 0 ∧
    fu JJ AJ 1 2 3 = 2 * Q 0 * Ui * Ui * e + 2 * Ui * Ui * al + G 2 2 * Ui * Ui * e + Q 3 * Ui * Ui * al * e + Q 5 * Ui * Ui * al * e + Ui * Ui * al * al - 2 * P 3 * Ui * Ui * al * e - 2 * P 5 * Ui * Ui * al * e - G 3 1 * Ui * Ui * e - P 3 * Ui * Ui * al * al * e - P 5 * Ui * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 0 * P 1 * Ui * Ui - G 0 1 * P 3 * Ui * Ui - G 0 2 * P 4 * Ui * Ui) * c.he
  · fr_calc fu using (2 * P 0 * P 4 * Q 1 * Ui * Ui * e + 2 * P 0 * Q 2 * Ui * Ui + 2 * P 1 * P 1 * Q 2 * Ui * Ui * e + 2 * P 2 * P 3 * Q 0 * Ui * Ui * e + 2 * P 2 * P 3 * Ui * Ui * al + 2 * P 3 * Q 2 * Ui * Ui + G 1 1 * P 0 * Ui * Ui + G 1 1 * P 1 * P 1 * Ui * Ui * e + G 1 1 * P 3 * Ui * Ui + G 1 2 * P 1 * P 2 * Ui * Ui * e + G 1 2 * P 4 * Ui * Ui + G 2 0 * P 0 * P 3 * Ui * Ui * e + G 2 2 * P 2 * P 3 * Ui * Ui * e + G 3 0 * P 0 * P 4 * Ui * Ui * e + G 3 1 * P 1 * P 4 * Ui * Ui * e + G 3 1 * P 2 * Ui * Ui + P 0 * P 3 * Q 2 * Ui * Ui * al * e + P 1 * P 2 * Q 1 * Ui * Ui * al * e + P 2 * P 3 * Q 3 * Ui * Ui * al * e + P 2 * P 3 * Q 5 * Ui * Ui * al * e + P 2 * P 3 * Ui * Ui * al * al + P 4 * Q 1 * Ui * Ui * al - 2 * P 0 * P 3 * Q 2 * Ui * Ui * e - 2 * P 1 * P 2 * Q 1 * Ui * Ui * e - 2 * P 1 * P 4 * Q 0 * Ui * Ui * e - 2 * P 1 * P 4 * Ui * Ui * al - 2 * P 2 * Q 0 * Ui * Ui - 2 * P 4 * Q 1 * Ui * Ui - G 1 1 * P 0 * P 3 * Ui * Ui * e - G 1 2 * P 0 * P 4 * Ui * Ui * e - G 2 0 * P 0 * Ui * Ui - G 2 0 * P 1 * P 1 * Ui * Ui * e - G 2 0 * P 3 * Ui * Ui - G 2 2 * P 1 * P 4 * Ui * Ui * e - G 2 2 * P 2 * Ui * Ui - G 3 0 * P 1 * P 2 * Ui * Ui * e - G 3 0 * P 4 * Ui * Ui - G 3 1 * P 2 * P 3 * Ui * Ui * e - P 0 * P 4 * Q 1 * Ui * Ui * al * e - P 0 * Q 2 * Ui * Ui * al - P 1 * P 1 * Q 2 * Ui * Ui * al * e - P 1 * P 4 * Q 3 * Ui * Ui * al * e - P 1 * P 4 * Q 5 * Ui * Ui * al * e - P 1 * P 4 * Ui * Ui * al * al - P 2 * Q 3 * Ui * Ui * al - P 2 * Q 5 * Ui * Ui * al - P 3 * Q 2 * Ui * Ui * al) * c.he
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (2 * P 1 * P 4 * Q 2 * Ui * Ui * e + 2 * P 1 * Q 1 * Ui * Ui + 2 * P 2 * P 4 * Q 1 * Ui * Ui * e + 2 * P 2 * Q 2 * Ui * Ui + 2 * P 3 * P 5 * Q 0 * Ui * Ui * e + 2 * P 3 * P 5 * Ui * Ui * al + G 1 1 * P 1 * P 4 * Ui * Ui * e + G 1 1 * P 2 * Ui * Ui + G 1 2 * P 1 * P 5 * Ui * Ui * e + G 2 0 * P 2 * P 3 * Ui * Ui * e + G 2 2 * P 3 * P 5 * Ui * Ui * e + G 3 0 * P 1 * Ui * Ui + G 3 0 * P 2 * P 4 * Ui * Ui * e + G 3 1 * P 3 * Ui * Ui + G 3 1 * P 4 * P 4 * Ui * Ui * e + G 3 1 * P 5 * Ui * Ui + P 1 * P 5 * Q 1 * Ui * Ui * al * e + P 2 * P 3 * Q 2 * Ui * Ui * al * e + P 3 * P 5 * Q 3 * Ui * Ui * al * e + P 3 * P 5 * Q 5 * Ui * Ui * al * e + P 3 * P 5 * Ui * Ui * al * al - 2 * P 1 * P 5 * Q 1 * Ui * Ui * e - 2 * P 2 * P 3 * Q 2 * Ui * Ui * e - 2 * P 3 * Q 0 * Ui * Ui - 2 * P 4 * P 4 * Q 0 * Ui * Ui * e - 2 * P 4 * P 4 * Ui * Ui * al - 2 * P 5 * Q 0 * Ui * Ui - G 1 1 * P 2 * P 3 * Ui * Ui * e - G 1 2 * P 1 * Ui * Ui - G 1 2 * P 2 * P 4 * Ui * Ui * e - G 2 0 * P 1 * P 4 * Ui * Ui * e - G 2 0 * P 2 * Ui * Ui - G 2 2 * P 3 * Ui * Ui - G 2 2 * P 4 * P 4 * Ui * Ui * e - G 2 2 * P 5 * Ui * Ui - G 3 0 * P 1 * P 5 * Ui * Ui * e - G 3 1 * P 3 * P 5 * Ui * Ui * e - P 1 * P 4 * Q 2 * Ui * Ui * al * e - P 1 * Q 1 * Ui * Ui * al - P 2 * P 4 * Q 1 * Ui * Ui * al * e - P 2 * Q 2 * Ui * Ui * al - P 3 * Q 3 * Ui * Ui * al - P 3 * Q 5 * Ui * Ui * al - P 4 * P 4 * Q 3 * Ui * Ui * al * e - P 4 * P 4 * Q 5 * Ui * Ui * al * e - P 4 * P 4 * Ui * Ui * al * al - P 5 * Q 3 * Ui * Ui * al - P 5 * Q 5 * Ui * Ui * al) * c.he

@[frame_ein]
theorem fu_v13 [c : CtU U Ui e] :
    fu JJ AJ 1 3 0 = G 0 2 * Ui * Ui * e - P 2 * Ui * Ui * al1 * e ∧
    fu JJ AJ 1 3 1 = 2 * P 1 * Ui * Ui * al * e + 2 * Q 1 * Ui * Ui * e + G 3 0 * Ui * Ui * e + P 1 * Ui * Ui * al * al * e - G 1 2 * Ui * Ui * e - Q 1 * Ui * Ui * al * e ∧
    fu JJ AJ 1 3 2 = 2 * P 3 * Ui * Ui * al * e + 2 * P 5 * Ui * Ui * al * e + G 3 1 * Ui * Ui * e + P 3 * Ui * Ui * al * al * e + P 5 * Ui * Ui * al * al * e - 2 * Q 0 * Ui * Ui * e - 2 * Ui * Ui * al - G 2 2 * Ui * Ui * e - Q 3 * Ui * Ui * al * e - Q 5 * Ui * Ui * al * e - Ui * Ui * al * al ∧
    fu JJ AJ 1 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 0 * P 2 * Ui * Ui - G 0 1 * P 4 * Ui * Ui - G 0 2 * P 5 * Ui * Ui) * c.he
  · fr_calc fu using (2 * P 0 * P 5 * Q 1 * Ui * Ui * e + 2 * P 1 * P 2 * Q 2 * Ui * Ui * e + 2 * P 1 * Q 0 * Ui * Ui + 2 * P 2 * P 4 * Q 0 * Ui * Ui * e + 2 * P 2 * P 4 * Ui * Ui * al + 2 * P 4 * Q 2 * Ui * Ui + G 1 1 * P 1 * P 2 * Ui * Ui * e + G 1 1 * P 4 * Ui * Ui + G 1 2 * P 0 * Ui * Ui + G 1 2 * P 2 * P 2 * Ui * Ui * e + G 1 2 * P 5 * Ui * Ui + G 2 0 * P 0 * P 4 * Ui * Ui * e + G 2 2 * P 1 * Ui * Ui + G 2 2 * P 2 * P 4 * Ui * Ui * e + G 3 0 * P 0 * P 5 * Ui * Ui * e + G 3 1 * P 1 * P 5 * Ui * Ui * e + P 0 * P 4 * Q 2 * Ui * Ui * al * e + P 0 * Q 1 * Ui * Ui * al + P 1 * Q 3 * Ui * Ui * al + P 1 * Q 5 * Ui * Ui * al + P 2 * P 2 * Q 1 * Ui * Ui * al * e + P 2 * P 4 * Q 3 * Ui * Ui * al * e + P 2 * P 4 * Q 5 * Ui * Ui * al * e + P 2 * P 4 * Ui * Ui * al * al + P 5 * Q 1 * Ui * Ui * al - 2 * P 0 * P 4 * Q 2 * Ui * Ui * e - 2 * P 0 * Q 1 * Ui * Ui - 2 * P 1 * P 5 * Q 0 * Ui * Ui * e - 2 * P 1 * P 5 * Ui * Ui * al - 2 * P 2 * P 2 * Q 1 * Ui * Ui * e - 2 * P 5 * Q 1 * Ui * Ui - G 1 1 * P 0 * P 4 * Ui * Ui * e - G 1 2 * P 0 * P 5 * Ui * Ui * e - G 2 0 * P 1 * P 2 * Ui * Ui * e - G 2 0 * P 4 * Ui * Ui - G 2 2 * P 1 * P 5 * Ui * Ui * e - G 3 0 * P 0 * Ui * Ui - G 3 0 * P 2 * P 2 * Ui * Ui * e - G 3 0 * P 5 * Ui * Ui - G 3 1 * P 1 * Ui * Ui - G 3 1 * P 2 * P 4 * Ui * Ui * e - P 0 * P 5 * Q 1 * Ui * Ui * al * e - P 1 * P 2 * Q 2 * Ui * Ui * al * e - P 1 * P 5 * Q 3 * Ui * Ui * al * e - P 1 * P 5 * Q 5 * Ui * Ui * al * e - P 1 * P 5 * Ui * Ui * al * al - P 4 * Q 2 * Ui * Ui * al) * c.he
  · fr_calc fu using (2 * P 1 * P 5 * Q 1 * Ui * Ui * e + 2 * P 2 * P 3 * Q 2 * Ui * Ui * e + 2 * P 3 * Q 0 * Ui * Ui + 2 * P 4 * P 4 * Q 0 * Ui * Ui * e + 2 * P 4 * P 4 * Ui * Ui * al + 2 * P 5 * Q 0 * Ui * Ui + G 1 1 * P 2 * P 3 * Ui * Ui * e + G 1 2 * P 1 * Ui * Ui + G 1 2 * P 2 * P 4 * Ui * Ui * e + G 2 0 * P 1 * P 4 * Ui * Ui * e + G 2 0 * P 2 * Ui * Ui + G 2 2 * P 3 * Ui * Ui + G 2 2 * P 4 * P 4 * Ui * Ui * e + G 2 2 * P 5 * Ui * Ui + G 3 0 * P 1 * P 5 * Ui * Ui * e + G 3 1 * P 3 * P 5 * Ui * Ui * e + P 1 * P 4 * Q 2 * Ui * Ui * al * e + P 1 * Q 1 * Ui * Ui * al + P 2 * P 4 * Q 1 * Ui * Ui * al * e + P 2 * Q 2 * Ui * Ui * al + P 3 * Q 3 * Ui * Ui * al + P 3 * Q 5 * Ui * Ui * al + P 4 * P 4 * Q 3 * Ui * Ui * al * e + P 4 * P 4 * Q 5 * Ui * Ui * al * e + P 4 * P 4 * Ui * Ui * al * al + P 5 * Q 3 * Ui * Ui * al + P 5 * Q 5 * Ui * Ui * al - 2 * P 1 * P 4 * Q 2 * Ui * Ui * e - 2 * P 1 * Q 1 * Ui * Ui - 2 * P 2 * P 4 * Q 1 * Ui * Ui * e - 2 * P 2 * Q 2 * Ui * Ui - 2 * P 3 * P 5 * Q 0 * Ui * Ui * e - 2 * P 3 * P 5 * Ui * Ui * al - G 1 1 * P 1 * P 4 * Ui * Ui * e - G 1 1 * P 2 * Ui * Ui - G 1 2 * P 1 * P 5 * Ui * Ui * e - G 2 0 * P 2 * P 3 * Ui * Ui * e - G 2 2 * P 3 * P 5 * Ui * Ui * e - G 3 0 * P 1 * Ui * Ui - G 3 0 * P 2 * P 4 * Ui * Ui * e - G 3 1 * P 3 * Ui * Ui - G 3 1 * P 4 * P 4 * Ui * Ui * e - G 3 1 * P 5 * Ui * Ui - P 1 * P 5 * Q 1 * Ui * Ui * al * e - P 2 * P 3 * Q 2 * Ui * Ui * al * e - P 3 * P 5 * Q 3 * Ui * Ui * al * e - P 3 * P 5 * Q 5 * Ui * Ui * al * e - P 3 * P 5 * Ui * Ui * al * al) * c.he
  · fr_calc fu using (0 : R) * c.he

@[frame_ein]
theorem fu_v20 [c : CtU U Ui e] :
    fu JJ AJ 2 0 0 = 0 ∧
    fu JJ AJ 2 0 1 = P 1 * Ui * Ui * al1 * e - G 0 1 * Ui * Ui * e ∧
    fu JJ AJ 2 0 2 = P 3 * Ui * Ui * al1 * e - G 0 3 * Ui * Ui * e - Ui * Ui * al1 ∧
    fu JJ AJ 2 0 3 = P 4 * Ui * Ui * al1 * e - G 0 4 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (G 0 1 * P 0 * Ui * Ui + G 0 3 * P 1 * Ui * Ui + G 0 4 * P 2 * Ui * Ui) * c.he
  · fr_calc fu using (G 0 1 * P 1 * Ui * Ui + G 0 3 * P 3 * Ui * Ui + G 0 4 * P 4 * Ui * Ui) * c.he
  · fr_calc fu using (G 0 1 * P 2 * Ui * Ui + G 0 3 * P 4 * Ui * Ui + G 0 4 * P 5 * Ui * Ui) * c.he

@[frame_ein]
theorem fu_v21 [c : CtU U Ui e] :
    fu JJ AJ 2 1 0 = G 0 1 * Ui * Ui * e - P 1 * Ui * Ui * al1 * e ∧
    fu JJ AJ 2 1 1 = 0 ∧
    fu JJ AJ 2 1 2 = 2 * P 4 * Ui * Ui * al * e + 2 * Q 4 * Ui * Ui * e + G 1 3 * Ui * Ui * e + P 4 * Ui * Ui * al * al * e - G 2 1 * Ui * Ui * e - Q 4 * Ui * Ui * al * e ∧
    fu JJ AJ 2 1 3 = 2 * P 0 * Ui * Ui * al * e + 2 * P 5 * Ui * Ui * al * e + G 1 4 * Ui * Ui * e + P 0 * Ui * Ui * al * al * e + P 5 * Ui * Ui * al * al * e - 2 * Q 3 * Ui * Ui * e - 2 * Ui * Ui * al - G 3 1 * Ui * Ui * e - Q 0 * Ui * Ui * al * e - Q 5 * Ui * Ui * al * e - Ui * Ui * al * al := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 1 * P 0 * Ui * Ui - G 0 3 * P 1 * Ui * Ui - G 0 4 * P 2 * Ui * Ui) * c.he
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (2 * P 0 * P 3 * Q 4 * Ui * Ui * e + 2 * P 1 * P 2 * Q 3 * Ui * Ui * e + 2 * P 1 * P 2 * Ui * Ui * al + 2 * P 1 * P 4 * Q 1 * Ui * Ui * e + 2 * P 2 * Q 1 * Ui * Ui + 2 * P 4 * Q 3 * Ui * Ui + G 1 3 * P 0 * P 3 * Ui * Ui * e + G 1 4 * P 0 * P 4 * Ui * Ui * e + G 2 1 * P 0 * Ui * Ui + G 2 1 * P 1 * P 1 * Ui * Ui * e + G 2 1 * P 3 * Ui * Ui + G 2 4 * P 1 * P 4 * Ui * Ui * e + G 2 4 * P 2 * Ui * Ui + G 3 1 * P 1 * P 2 * Ui * Ui * e + G 3 1 * P 4 * Ui * Ui + G 3 3 * P 2 * P 3 * Ui * Ui * e + P 0 * Q 4 * Ui * Ui * al + P 1 * P 1 * Q 4 * Ui * Ui * al * e + P 1 * P 2 * Q 0 * Ui * Ui * al * e + P 1 * P 2 * Q 5 * Ui * Ui * al * e + P 1 * P 2 * Ui * Ui * al * al + P 2 * P 3 * Q 1 * Ui * Ui * al * e + P 3 * Q 4 * Ui * Ui * al + P 4 * Q 0 * Ui * Ui * al + P 4 * Q 5 * Ui * Ui * al - 2 * P 0 * P 4 * Q 3 * Ui * Ui * e - 2 * P 0 * P 4 * Ui * Ui * al - 2 * P 0 * Q 4 * Ui * Ui - 2 * P 1 * P 1 * Q 4 * Ui * Ui * e - 2 * P 2 * P 3 * Q 1 * Ui * Ui * e - 2 * P 3 * Q 4 * Ui * Ui - G 1 3 * P 0 * Ui * Ui - G 1 3 * P 1 * P 1 * Ui * Ui * e - G 1 3 * P 3 * Ui * Ui - G 1 4 * P 1 * P 2 * Ui * Ui * e - G 1 4 * P 4 * Ui * Ui - G 2 1 * P 0 * P 3 * Ui * Ui * e - G 2 4 * P 2 * P 3 * Ui * Ui * e - G 3 1 * P 0 * P 4 * Ui * Ui * e - G 3 3 * P 1 * P 4 * Ui * Ui * e - G 3 3 * P 2 * Ui * Ui - P 0 * P 3 * Q 4 * Ui * Ui * al * e - P 0 * P 4 * Q 0 * Ui * Ui * al * e - P 0 * P 4 * Q 5 * Ui * Ui * al * e - P 0 * P 4 * Ui * Ui * al * al - P 1 * P 4 * Q 1 * Ui * Ui * al * e - P 2 * Q 1 * Ui * Ui * al) * c.he
  · fr_calc fu using (2 * P 0 * P 4 * Q 4 * Ui * Ui * e + 2 * P 0 * Q 3 * Ui * Ui + 2 * P 1 * P 5 * Q 1 * Ui * Ui * e + 2 * P 2 * P 2 * Q 3 * Ui * Ui * e + 2 * P 2 * P 2 * Ui * Ui * al + 2 * P 5 * Q 3 * Ui * Ui + G 1 3 * P 0 * P 4 * Ui * Ui * e + G 1 4 * P 0 * P 5 * Ui * Ui * e + G 2 1 * P 1 * P 2 * Ui * Ui * e + G 2 1 * P 4 * Ui * Ui + G 2 4 * P 1 * P 5 * Ui * Ui * e + G 3 1 * P 0 * Ui * Ui + G 3 1 * P 2 * P 2 * Ui * Ui * e + G 3 1 * P 5 * Ui * Ui + G 3 3 * P 1 * Ui * Ui + G 3 3 * P 2 * P 4 * Ui * Ui * e + P 0 * Q 0 * Ui * Ui * al + P 0 * Q 5 * Ui * Ui * al + P 1 * P 2 * Q 4 * Ui * Ui * al * e + P 1 * Q 1 * Ui * Ui * al + P 2 * P 2 * Q 0 * Ui * Ui * al * e + P 2 * P 2 * Q 5 * Ui * Ui * al * e + P 2 * P 2 * Ui * Ui * al * al + P 2 * P 4 * Q 1 * Ui * Ui * al * e + P 4 * Q 4 * Ui * Ui * al + P 5 * Q 0 * Ui * Ui * al + P 5 * Q 5 * Ui * Ui * al - 2 * P 0 * P 5 * Q 3 * Ui * Ui * e - 2 * P 0 * P 5 * Ui * Ui * al - 2 * P 1 * P 2 * Q 4 * Ui * Ui * e - 2 * P 1 * Q 1 * Ui * Ui - 2 * P 2 * P 4 * Q 1 * Ui * Ui * e - 2 * P 4 * Q 4 * Ui * Ui - G 1 3 * P 1 * P 2 * Ui * Ui * e - G 1 3 * P 4 * Ui * Ui - G 1 4 * P 0 * Ui * Ui - G 1 4 * P 2 * P 2 * Ui * Ui * e - G 1 4 * P 5 * Ui * Ui - G 2 1 * P 0 * P 4 * Ui * Ui * e - G 2 4 * P 1 * Ui * Ui - G 2 4 * P 2 * P 4 * Ui * Ui * e - G 3 1 * P 0 * P 5 * Ui * Ui * e - G 3 3 * P 1 * P 5 * Ui * Ui * e - P 0 * P 4 * Q 4 * Ui * Ui * al * e - P 0 * P 5 * Q 0 * Ui * Ui * al * e - P 0 * P 5 * Q 5 * Ui * Ui * al * e - P 0 * P 5 * Ui * Ui * al * al - P 1 * P 5 * Q 1 * Ui * Ui * al * e) * c.he

@[frame_ein]
theorem fu_v22 [c : CtU U Ui e] :
    fu JJ AJ 2 2 0 = G 0 3 * Ui * Ui * e + Ui * Ui * al1 - P 3 * Ui * Ui * al1 * e ∧
    fu JJ AJ 2 2 1 = G 2 1 * Ui * Ui * e + Q 4 * Ui * Ui * al * e - 2 * P 4 * Ui * Ui * al * e - 2 * Q 4 * Ui * Ui * e - G 1 3 * Ui * Ui * e - P 4 * Ui * Ui * al * al * e ∧
    fu JJ AJ 2 2 2 = 0 ∧
    fu JJ AJ 2 2 3 = 2 * P 1 * Ui * Ui * al * e + 2 * Q 1 * Ui * Ui * e + G 2 4 * Ui * Ui * e + P 1 * Ui * Ui * al * al * e - G 3 3 * Ui * Ui * e - Q 1 * Ui * Ui * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 1 * P 1 * Ui * Ui - G 0 3 * P 3 * Ui * Ui - G 0 4 * P 4 * Ui * Ui) * c.he
  · fr_calc fu using (2 * P 0 * P 4 * Q 3 * Ui * Ui * e + 2 * P 0 * P 4 * Ui * Ui * al + 2 * P 0 * Q 4 * Ui * Ui + 2 * P 1 * P 1 * Q 4 * Ui * Ui * e + 2 * P 2 * P 3 * Q 1 * Ui * Ui * e + 2 * P 3 * Q 4 * Ui * Ui + G 1 3 * P 0 * Ui * Ui + G 1 3 * P 1 * P 1 * Ui * Ui * e + G 1 3 * P 3 * Ui * Ui + G 1 4 * P 1 * P 2 * Ui * Ui * e + G 1 4 * P 4 * Ui * Ui + G 2 1 * P 0 * P 3 * Ui * Ui * e + G 2 4 * P 2 * P 3 * Ui * Ui * e + G 3 1 * P 0 * P 4 * Ui * Ui * e + G 3 3 * P 1 * P 4 * Ui * Ui * e + G 3 3 * P 2 * Ui * Ui + P 0 * P 3 * Q 4 * Ui * Ui * al * e + P 0 * P 4 * Q 0 * Ui * Ui * al * e + P 0 * P 4 * Q 5 * Ui * Ui * al * e + P 0 * P 4 * Ui * Ui * al * al + P 1 * P 4 * Q 1 * Ui * Ui * al * e + P 2 * Q 1 * Ui * Ui * al - 2 * P 0 * P 3 * Q 4 * Ui * Ui * e - 2 * P 1 * P 2 * Q 3 * Ui * Ui * e - 2 * P 1 * P 2 * Ui * Ui * al - 2 * P 1 * P 4 * Q 1 * Ui * Ui * e - 2 * P 2 * Q 1 * Ui * Ui - 2 * P 4 * Q 3 * Ui * Ui - G 1 3 * P 0 * P 3 * Ui * Ui * e - G 1 4 * P 0 * P 4 * Ui * Ui * e - G 2 1 * P 0 * Ui * Ui - G 2 1 * P 1 * P 1 * Ui * Ui * e - G 2 1 * P 3 * Ui * Ui - G 2 4 * P 1 * P 4 * Ui * Ui * e - G 2 4 * P 2 * Ui * Ui - G 3 1 * P 1 * P 2 * Ui * Ui * e - G 3 1 * P 4 * Ui * Ui - G 3 3 * P 2 * P 3 * Ui * Ui * e - P 0 * Q 4 * Ui * Ui * al - P 1 * P 1 * Q 4 * Ui * Ui * al * e - P 1 * P 2 * Q 0 * Ui * Ui * al * e - P 1 * P 2 * Q 5 * Ui * Ui * al * e - P 1 * P 2 * Ui * Ui * al * al - P 2 * P 3 * Q 1 * Ui * Ui * al * e - P 3 * Q 4 * Ui * Ui * al - P 4 * Q 0 * Ui * Ui * al - P 4 * Q 5 * Ui * Ui * al) * c.he
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (2 * P 1 * P 4 * Q 4 * Ui * Ui * e + 2 * P 1 * Q 3 * Ui * Ui + 2 * P 2 * P 4 * Q 3 * Ui * Ui * e + 2 * P 2 * P 4 * Ui * Ui * al + 2 * P 2 * Q 4 * Ui * Ui + 2 * P 3 * P 5 * Q 1 * Ui * Ui * e + G 1 3 * P 1 * P 4 * Ui * Ui * e + G 1 3 * P 2 * Ui * Ui + G 1 4 * P 1 * P 5 * Ui * Ui * e + G 2 1 * P 2 * P 3 * Ui * Ui * e + G 2 4 * P 3 * P 5 * Ui * Ui * e + G 3 1 * P 1 * Ui * Ui + G 3 1 * P 2 * P 4 * Ui * Ui * e + G 3 3 * P 3 * Ui * Ui + G 3 3 * P 4 * P 4 * Ui * Ui * e + G 3 3 * P 5 * Ui * Ui + P 1 * Q 0 * Ui * Ui * al + P 1 * Q 5 * Ui * Ui * al + P 2 * P 3 * Q 4 * Ui * Ui * al * e + P 2 * P 4 * Q 0 * Ui * Ui * al * e + P 2 * P 4 * Q 5 * Ui * Ui * al * e + P 2 * P 4 * Ui * Ui * al * al + P 3 * Q 1 * Ui * Ui * al + P 4 * P 4 * Q 1 * Ui * Ui * al * e + P 5 * Q 1 * Ui * Ui * al - 2 * P 1 * P 5 * Q 3 * Ui * Ui * e - 2 * P 1 * P 5 * Ui * Ui * al - 2 * P 2 * P 3 * Q 4 * Ui * Ui * e - 2 * P 3 * Q 1 * Ui * Ui - 2 * P 4 * P 4 * Q 1 * Ui * Ui * e - 2 * P 5 * Q 1 * Ui * Ui - G 1 3 * P 2 * P 3 * Ui * Ui * e - G 1 4 * P 1 * Ui * Ui - G 1 4 * P 2 * P 4 * Ui * Ui * e - G 2 1 * P 1 * P 4 * Ui * Ui * e - G 2 1 * P 2 * Ui * Ui - G 2 4 * P 3 * Ui * Ui - G 2 4 * P 4 * P 4 * Ui * Ui * e - G 2 4 * P 5 * Ui * Ui - G 3 1 * P 1 * P 5 * Ui * Ui * e - G 3 3 * P 3 * P 5 * Ui * Ui * e - P 1 * P 4 * Q 4 * Ui * Ui * al * e - P 1 * P 5 * Q 0 * Ui * Ui * al * e - P 1 * P 5 * Q 5 * Ui * Ui * al * e - P 1 * P 5 * Ui * Ui * al * al - P 2 * Q 4 * Ui * Ui * al - P 3 * P 5 * Q 1 * Ui * Ui * al * e) * c.he

@[frame_ein]
theorem fu_v23 [c : CtU U Ui e] :
    fu JJ AJ 2 3 0 = G 0 4 * Ui * Ui * e - P 4 * Ui * Ui * al1 * e ∧
    fu JJ AJ 2 3 1 = 2 * Q 3 * Ui * Ui * e + 2 * Ui * Ui * al + G 3 1 * Ui * Ui * e + Q 0 * Ui * Ui * al * e + Q 5 * Ui * Ui * al * e + Ui * Ui * al * al - 2 * P 0 * Ui * Ui * al * e - 2 * P 5 * Ui * Ui * al * e - G 1 4 * Ui * Ui * e - P 0 * Ui * Ui * al * al * e - P 5 * Ui * Ui * al * al * e ∧
    fu JJ AJ 2 3 2 = G 3 3 * Ui * Ui * e + Q 1 * Ui * Ui * al * e - 2 * P 1 * Ui * Ui * al * e - 2 * Q 1 * Ui * Ui * e - G 2 4 * Ui * Ui * e - P 1 * Ui * Ui * al * al * e ∧
    fu JJ AJ 2 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 1 * P 2 * Ui * Ui - G 0 3 * P 4 * Ui * Ui - G 0 4 * P 5 * Ui * Ui) * c.he
  · fr_calc fu using (2 * P 0 * P 5 * Q 3 * Ui * Ui * e + 2 * P 0 * P 5 * Ui * Ui * al + 2 * P 1 * P 2 * Q 4 * Ui * Ui * e + 2 * P 1 * Q 1 * Ui * Ui + 2 * P 2 * P 4 * Q 1 * Ui * Ui * e + 2 * P 4 * Q 4 * Ui * Ui + G 1 3 * P 1 * P 2 * Ui * Ui * e + G 1 3 * P 4 * Ui * Ui + G 1 4 * P 0 * Ui * Ui + G 1 4 * P 2 * P 2 * Ui * Ui * e + G 1 4 * P 5 * Ui * Ui + G 2 1 * P 0 * P 4 * Ui * Ui * e + G 2 4 * P 1 * Ui * Ui + G 2 4 * P 2 * P 4 * Ui * Ui * e + G 3 1 * P 0 * P 5 * Ui * Ui * e + G 3 3 * P 1 * P 5 * Ui * Ui * e + P 0 * P 4 * Q 4 * Ui * Ui * al * e + P 0 * P 5 * Q 0 * Ui * Ui * al * e + P 0 * P 5 * Q 5 * Ui * Ui * al * e + P 0 * P 5 * Ui * Ui * al * al + P 1 * P 5 * Q 1 * Ui * Ui * al * e - 2 * P 0 * P 4 * Q 4 * Ui * Ui * e - 2 * P 0 * Q 3 * Ui * Ui - 2 * P 1 * P 5 * Q 1 * Ui * Ui * e - 2 * P 2 * P 2 * Q 3 * Ui * Ui * e - 2 * P 2 * P 2 * Ui * Ui * al - 2 * P 5 * Q 3 * Ui * Ui - G 1 3 * P 0 * P 4 * Ui * Ui * e - G 1 4 * P 0 * P 5 * Ui * Ui * e - G 2 1 * P 1 * P 2 * Ui * Ui * e - G 2 1 * P 4 * Ui * Ui - G 2 4 * P 1 * P 5 * Ui * Ui * e - G 3 1 * P 0 * Ui * Ui - G 3 1 * P 2 * P 2 * Ui * Ui * e - G 3 1 * P 5 * Ui * Ui - G 3 3 * P 1 * Ui * Ui - G 3 3 * P 2 * P 4 * Ui * Ui * e - P 0 * Q 0 * Ui * Ui * al - P 0 * Q 5 * Ui * Ui * al - P 1 * P 2 * Q 4 * Ui * Ui * al * e - P 1 * Q 1 * Ui * Ui * al - P 2 * P 2 * Q 0 * Ui * Ui * al * e - P 2 * P 2 * Q 5 * Ui * Ui * al * e - P 2 * P 2 * Ui * Ui * al * al - P 2 * P 4 * Q 1 * Ui * Ui * al * e - P 4 * Q 4 * Ui * Ui * al - P 5 * Q 0 * Ui * Ui * al - P 5 * Q 5 * Ui * Ui * al) * c.he
  · fr_calc fu using (2 * P 1 * P 5 * Q 3 * Ui * Ui * e + 2 * P 1 * P 5 * Ui * Ui * al + 2 * P 2 * P 3 * Q 4 * Ui * Ui * e + 2 * P 3 * Q 1 * Ui * Ui + 2 * P 4 * P 4 * Q 1 * Ui * Ui * e + 2 * P 5 * Q 1 * Ui * Ui + G 1 3 * P 2 * P 3 * Ui * Ui * e + G 1 4 * P 1 * Ui * Ui + G 1 4 * P 2 * P 4 * Ui * Ui * e + G 2 1 * P 1 * P 4 * Ui * Ui * e + G 2 1 * P 2 * Ui * Ui + G 2 4 * P 3 * Ui * Ui + G 2 4 * P 4 * P 4 * Ui * Ui * e + G 2 4 * P 5 * Ui * Ui + G 3 1 * P 1 * P 5 * Ui * Ui * e + G 3 3 * P 3 * P 5 * Ui * Ui * e + P 1 * P 4 * Q 4 * Ui * Ui * al * e + P 1 * P 5 * Q 0 * Ui * Ui * al * e + P 1 * P 5 * Q 5 * Ui * Ui * al * e + P 1 * P 5 * Ui * Ui * al * al + P 2 * Q 4 * Ui * Ui * al + P 3 * P 5 * Q 1 * Ui * Ui * al * e - 2 * P 1 * P 4 * Q 4 * Ui * Ui * e - 2 * P 1 * Q 3 * Ui * Ui - 2 * P 2 * P 4 * Q 3 * Ui * Ui * e - 2 * P 2 * P 4 * Ui * Ui * al - 2 * P 2 * Q 4 * Ui * Ui - 2 * P 3 * P 5 * Q 1 * Ui * Ui * e - G 1 3 * P 1 * P 4 * Ui * Ui * e - G 1 3 * P 2 * Ui * Ui - G 1 4 * P 1 * P 5 * Ui * Ui * e - G 2 1 * P 2 * P 3 * Ui * Ui * e - G 2 4 * P 3 * P 5 * Ui * Ui * e - G 3 1 * P 1 * Ui * Ui - G 3 1 * P 2 * P 4 * Ui * Ui * e - G 3 3 * P 3 * Ui * Ui - G 3 3 * P 4 * P 4 * Ui * Ui * e - G 3 3 * P 5 * Ui * Ui - P 1 * Q 0 * Ui * Ui * al - P 1 * Q 5 * Ui * Ui * al - P 2 * P 3 * Q 4 * Ui * Ui * al * e - P 2 * P 4 * Q 0 * Ui * Ui * al * e - P 2 * P 4 * Q 5 * Ui * Ui * al * e - P 2 * P 4 * Ui * Ui * al * al - P 3 * Q 1 * Ui * Ui * al - P 4 * P 4 * Q 1 * Ui * Ui * al * e - P 5 * Q 1 * Ui * Ui * al) * c.he
  · fr_calc fu using (0 : R) * c.he

@[frame_ein]
theorem fu_v30 [c : CtU U Ui e] :
    fu JJ AJ 3 0 0 = 0 ∧
    fu JJ AJ 3 0 1 = P 2 * Ui * Ui * al1 * e - G 0 2 * Ui * Ui * e ∧
    fu JJ AJ 3 0 2 = P 4 * Ui * Ui * al1 * e - G 0 4 * Ui * Ui * e ∧
    fu JJ AJ 3 0 3 = P 5 * Ui * Ui * al1 * e - G 0 5 * Ui * Ui * e - Ui * Ui * al1 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (G 0 2 * P 0 * Ui * Ui + G 0 4 * P 1 * Ui * Ui + G 0 5 * P 2 * Ui * Ui) * c.he
  · fr_calc fu using (G 0 2 * P 1 * Ui * Ui + G 0 4 * P 3 * Ui * Ui + G 0 5 * P 4 * Ui * Ui) * c.he
  · fr_calc fu using (G 0 2 * P 2 * Ui * Ui + G 0 4 * P 4 * Ui * Ui + G 0 5 * P 5 * Ui * Ui) * c.he

@[frame_ein]
theorem fu_v31 [c : CtU U Ui e] :
    fu JJ AJ 3 1 0 = G 0 2 * Ui * Ui * e - P 2 * Ui * Ui * al1 * e ∧
    fu JJ AJ 3 1 1 = 0 ∧
    fu JJ AJ 3 1 2 = 2 * Q 5 * Ui * Ui * e + 2 * Ui * Ui * al + G 1 4 * Ui * Ui * e + Q 0 * Ui * Ui * al * e + Q 3 * Ui * Ui * al * e + Ui * Ui * al * al - 2 * P 0 * Ui * Ui * al * e - 2 * P 3 * Ui * Ui * al * e - G 2 2 * Ui * Ui * e - P 0 * Ui * Ui * al * al * e - P 3 * Ui * Ui * al * al * e ∧
    fu JJ AJ 3 1 3 = G 1 5 * Ui * Ui * e + Q 4 * Ui * Ui * al * e - 2 * P 4 * Ui * Ui * al * e - 2 * Q 4 * Ui * Ui * e - G 3 2 * Ui * Ui * e - P 4 * Ui * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 2 * P 0 * Ui * Ui - G 0 4 * P 1 * Ui * Ui - G 0 5 * P 2 * Ui * Ui) * c.he
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (2 * P 0 * P 3 * Q 5 * Ui * Ui * e + 2 * P 0 * P 3 * Ui * Ui * al + 2 * P 1 * P 2 * Q 4 * Ui * Ui * e + 2 * P 1 * P 4 * Q 2 * Ui * Ui * e + 2 * P 2 * Q 2 * Ui * Ui + 2 * P 4 * Q 4 * Ui * Ui + G 1 4 * P 0 * P 3 * Ui * Ui * e + G 1 5 * P 0 * P 4 * Ui * Ui * e + G 2 2 * P 0 * Ui * Ui + G 2 2 * P 1 * P 1 * Ui * Ui * e + G 2 2 * P 3 * Ui * Ui + G 2 5 * P 1 * P 4 * Ui * Ui * e + G 2 5 * P 2 * Ui * Ui + G 3 2 * P 1 * P 2 * Ui * Ui * e + G 3 2 * P 4 * Ui * Ui + G 3 4 * P 2 * P 3 * Ui * Ui * e + P 0 * P 3 * Q 0 * Ui * Ui * al * e + P 0 * P 3 * Q 3 * Ui * Ui * al * e + P 0 * P 3 * Ui * Ui * al * al + P 0 * P 4 * Q 4 * Ui * Ui * al * e + P 2 * P 3 * Q 2 * Ui * Ui * al * e - 2 * P 0 * P 4 * Q 4 * Ui * Ui * e - 2 * P 0 * Q 5 * Ui * Ui - 2 * P 1 * P 1 * Q 5 * Ui * Ui * e - 2 * P 1 * P 1 * Ui * Ui * al - 2 * P 2 * P 3 * Q 2 * Ui * Ui * e - 2 * P 3 * Q 5 * Ui * Ui - G 1 4 * P 0 * Ui * Ui - G 1 4 * P 1 * P 1 * Ui * Ui * e - G 1 4 * P 3 * Ui * Ui - G 1 5 * P 1 * P 2 * Ui * Ui * e - G 1 5 * P 4 * Ui * Ui - G 2 2 * P 0 * P 3 * Ui * Ui * e - G 2 5 * P 2 * P 3 * Ui * Ui * e - G 3 2 * P 0 * P 4 * Ui * Ui * e - G 3 4 * P 1 * P 4 * Ui * Ui * e - G 3 4 * P 2 * Ui * Ui - P 0 * Q 0 * Ui * Ui * al - P 0 * Q 3 * Ui * Ui * al - P 1 * P 1 * Q 0 * Ui * Ui * al * e - P 1 * P 1 * Q 3 * Ui * Ui * al * e - P 1 * P 1 * Ui * Ui * al * al - P 1 * P 2 * Q 4 * Ui * Ui * al * e - P 1 * P 4 * Q 2 * Ui * Ui * al * e - P 2 * Q 2 * Ui * Ui * al - P 3 * Q 0 * Ui * Ui * al - P 3 * Q 3 * Ui * Ui * al - P 4 * Q 4 * Ui * Ui * al) * c.he
  · fr_calc fu using (2 * P 0 * P 4 * Q 5 * Ui * Ui * e + 2 * P 0 * P 4 * Ui * Ui * al + 2 * P 0 * Q 4 * Ui * Ui + 2 * P 1 * P 5 * Q 2 * Ui * Ui * e + 2 * P 2 * P 2 * Q 4 * Ui * Ui * e + 2 * P 5 * Q 4 * Ui * Ui + G 1 4 * P 0 * P 4 * Ui * Ui * e + G 1 5 * P 0 * P 5 * Ui * Ui * e + G 2 2 * P 1 * P 2 * Ui * Ui * e + G 2 2 * P 4 * Ui * Ui + G 2 5 * P 1 * P 5 * Ui * Ui * e + G 3 2 * P 0 * Ui * Ui + G 3 2 * P 2 * P 2 * Ui * Ui * e + G 3 2 * P 5 * Ui * Ui + G 3 4 * P 1 * Ui * Ui + G 3 4 * P 2 * P 4 * Ui * Ui * e + P 0 * P 4 * Q 0 * Ui * Ui * al * e + P 0 * P 4 * Q 3 * Ui * Ui * al * e + P 0 * P 4 * Ui * Ui * al * al + P 0 * P 5 * Q 4 * Ui * Ui * al * e + P 1 * Q 2 * Ui * Ui * al + P 2 * P 4 * Q 2 * Ui * Ui * al * e - 2 * P 0 * P 5 * Q 4 * Ui * Ui * e - 2 * P 1 * P 2 * Q 5 * Ui * Ui * e - 2 * P 1 * P 2 * Ui * Ui * al - 2 * P 1 * Q 2 * Ui * Ui - 2 * P 2 * P 4 * Q 2 * Ui * Ui * e - 2 * P 4 * Q 5 * Ui * Ui - G 1 4 * P 1 * P 2 * Ui * Ui * e - G 1 4 * P 4 * Ui * Ui - G 1 5 * P 0 * Ui * Ui - G 1 5 * P 2 * P 2 * Ui * Ui * e - G 1 5 * P 5 * Ui * Ui - G 2 2 * P 0 * P 4 * Ui * Ui * e - G 2 5 * P 1 * Ui * Ui - G 2 5 * P 2 * P 4 * Ui * Ui * e - G 3 2 * P 0 * P 5 * Ui * Ui * e - G 3 4 * P 1 * P 5 * Ui * Ui * e - P 0 * Q 4 * Ui * Ui * al - P 1 * P 2 * Q 0 * Ui * Ui * al * e - P 1 * P 2 * Q 3 * Ui * Ui * al * e - P 1 * P 2 * Ui * Ui * al * al - P 1 * P 5 * Q 2 * Ui * Ui * al * e - P 2 * P 2 * Q 4 * Ui * Ui * al * e - P 4 * Q 0 * Ui * Ui * al - P 4 * Q 3 * Ui * Ui * al - P 5 * Q 4 * Ui * Ui * al) * c.he

@[frame_ein]
theorem fu_v32 [c : CtU U Ui e] :
    fu JJ AJ 3 2 0 = G 0 4 * Ui * Ui * e - P 4 * Ui * Ui * al1 * e ∧
    fu JJ AJ 3 2 1 = 2 * P 0 * Ui * Ui * al * e + 2 * P 3 * Ui * Ui * al * e + G 2 2 * Ui * Ui * e + P 0 * Ui * Ui * al * al * e + P 3 * Ui * Ui * al * al * e - 2 * Q 5 * Ui * Ui * e - 2 * Ui * Ui * al - G 1 4 * Ui * Ui * e - Q 0 * Ui * Ui * al * e - Q 3 * Ui * Ui * al * e - Ui * Ui * al * al ∧
    fu JJ AJ 3 2 2 = 0 ∧
    fu JJ AJ 3 2 3 = 2 * P 2 * Ui * Ui * al * e + 2 * Q 2 * Ui * Ui * e + G 2 5 * Ui * Ui * e + P 2 * Ui * Ui * al * al * e - G 3 4 * Ui * Ui * e - Q 2 * Ui * Ui * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 2 * P 1 * Ui * Ui - G 0 4 * P 3 * Ui * Ui - G 0 5 * P 4 * Ui * Ui) * c.he
  · fr_calc fu using (2 * P 0 * P 4 * Q 4 * Ui * Ui * e + 2 * P 0 * Q 5 * Ui * Ui + 2 * P 1 * P 1 * Q 5 * Ui * Ui * e + 2 * P 1 * P 1 * Ui * Ui * al + 2 * P 2 * P 3 * Q 2 * Ui * Ui * e + 2 * P 3 * Q 5 * Ui * Ui + G 1 4 * P 0 * Ui * Ui + G 1 4 * P 1 * P 1 * Ui * Ui * e + G 1 4 * P 3 * Ui * Ui + G 1 5 * P 1 * P 2 * Ui * Ui * e + G 1 5 * P 4 * Ui * Ui + G 2 2 * P 0 * P 3 * Ui * Ui * e + G 2 5 * P 2 * P 3 * Ui * Ui * e + G 3 2 * P 0 * P 4 * Ui * Ui * e + G 3 4 * P 1 * P 4 * Ui * Ui * e + G 3 4 * P 2 * Ui * Ui + P 0 * Q 0 * Ui * Ui * al + P 0 * Q 3 * Ui * Ui * al + P 1 * P 1 * Q 0 * Ui * Ui * al * e + P 1 * P 1 * Q 3 * Ui * Ui * al * e + P 1 * P 1 * Ui * Ui * al * al + P 1 * P 2 * Q 4 * Ui * Ui * al * e + P 1 * P 4 * Q 2 * Ui * Ui * al * e + P 2 * Q 2 * Ui * Ui * al + P 3 * Q 0 * Ui * Ui * al + P 3 * Q 3 * Ui * Ui * al + P 4 * Q 4 * Ui * Ui * al - 2 * P 0 * P 3 * Q 5 * Ui * Ui * e - 2 * P 0 * P 3 * Ui * Ui * al - 2 * P 1 * P 2 * Q 4 * Ui * Ui * e - 2 * P 1 * P 4 * Q 2 * Ui * Ui * e - 2 * P 2 * Q 2 * Ui * Ui - 2 * P 4 * Q 4 * Ui * Ui - G 1 4 * P 0 * P 3 * Ui * Ui * e - G 1 5 * P 0 * P 4 * Ui * Ui * e - G 2 2 * P 0 * Ui * Ui - G 2 2 * P 1 * P 1 * Ui * Ui * e - G 2 2 * P 3 * Ui * Ui - G 2 5 * P 1 * P 4 * Ui * Ui * e - G 2 5 * P 2 * Ui * Ui - G 3 2 * P 1 * P 2 * Ui * Ui * e - G 3 2 * P 4 * Ui * Ui - G 3 4 * P 2 * P 3 * Ui * Ui * e - P 0 * P 3 * Q 0 * Ui * Ui * al * e - P 0 * P 3 * Q 3 * Ui * Ui * al * e - P 0 * P 3 * Ui * Ui * al * al - P 0 * P 4 * Q 4 * Ui * Ui * al * e - P 2 * P 3 * Q 2 * Ui * Ui * al * e) * c.he
  · fr_calc fu using (0 : R) * c.he
  · fr_calc fu using (2 * P 1 * P 4 * Q 5 * Ui * Ui * e + 2 * P 1 * P 4 * Ui * Ui * al + 2 * P 1 * Q 4 * Ui * Ui + 2 * P 2 * P 4 * Q 4 * Ui * Ui * e + 2 * P 2 * Q 5 * Ui * Ui + 2 * P 3 * P 5 * Q 2 * Ui * Ui * e + G 1 4 * P 1 * P 4 * Ui * Ui * e + G 1 4 * P 2 * Ui * Ui + G 1 5 * P 1 * P 5 * Ui * Ui * e + G 2 2 * P 2 * P 3 * Ui * Ui * e + G 2 5 * P 3 * P 5 * Ui * Ui * e + G 3 2 * P 1 * Ui * Ui + G 3 2 * P 2 * P 4 * Ui * Ui * e + G 3 4 * P 3 * Ui * Ui + G 3 4 * P 4 * P 4 * Ui * Ui * e + G 3 4 * P 5 * Ui * Ui + P 1 * P 4 * Q 0 * Ui * Ui * al * e + P 1 * P 4 * Q 3 * Ui * Ui * al * e + P 1 * P 4 * Ui * Ui * al * al + P 1 * P 5 * Q 4 * Ui * Ui * al * e + P 2 * Q 0 * Ui * Ui * al + P 2 * Q 3 * Ui * Ui * al + P 3 * Q 2 * Ui * Ui * al + P 4 * P 4 * Q 2 * Ui * Ui * al * e + P 5 * Q 2 * Ui * Ui * al - 2 * P 1 * P 5 * Q 4 * Ui * Ui * e - 2 * P 2 * P 3 * Q 5 * Ui * Ui * e - 2 * P 2 * P 3 * Ui * Ui * al - 2 * P 3 * Q 2 * Ui * Ui - 2 * P 4 * P 4 * Q 2 * Ui * Ui * e - 2 * P 5 * Q 2 * Ui * Ui - G 1 4 * P 2 * P 3 * Ui * Ui * e - G 1 5 * P 1 * Ui * Ui - G 1 5 * P 2 * P 4 * Ui * Ui * e - G 2 2 * P 1 * P 4 * Ui * Ui * e - G 2 2 * P 2 * Ui * Ui - G 2 5 * P 3 * Ui * Ui - G 2 5 * P 4 * P 4 * Ui * Ui * e - G 2 5 * P 5 * Ui * Ui - G 3 2 * P 1 * P 5 * Ui * Ui * e - G 3 4 * P 3 * P 5 * Ui * Ui * e - P 1 * Q 4 * Ui * Ui * al - P 2 * P 3 * Q 0 * Ui * Ui * al * e - P 2 * P 3 * Q 3 * Ui * Ui * al * e - P 2 * P 3 * Ui * Ui * al * al - P 2 * P 4 * Q 4 * Ui * Ui * al * e - P 3 * P 5 * Q 2 * Ui * Ui * al * e) * c.he

@[frame_ein]
theorem fu_v33 [c : CtU U Ui e] :
    fu JJ AJ 3 3 0 = G 0 5 * Ui * Ui * e + Ui * Ui * al1 - P 5 * Ui * Ui * al1 * e ∧
    fu JJ AJ 3 3 1 = 2 * P 4 * Ui * Ui * al * e + 2 * Q 4 * Ui * Ui * e + G 3 2 * Ui * Ui * e + P 4 * Ui * Ui * al * al * e - G 1 5 * Ui * Ui * e - Q 4 * Ui * Ui * al * e ∧
    fu JJ AJ 3 3 2 = G 3 4 * Ui * Ui * e + Q 2 * Ui * Ui * al * e - 2 * P 2 * Ui * Ui * al * e - 2 * Q 2 * Ui * Ui * e - G 2 5 * Ui * Ui * e - P 2 * Ui * Ui * al * al * e ∧
    fu JJ AJ 3 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fu using (-G 0 2 * P 2 * Ui * Ui - G 0 4 * P 4 * Ui * Ui - G 0 5 * P 5 * Ui * Ui) * c.he
  · fr_calc fu using (2 * P 0 * P 5 * Q 4 * Ui * Ui * e + 2 * P 1 * P 2 * Q 5 * Ui * Ui * e + 2 * P 1 * P 2 * Ui * Ui * al + 2 * P 1 * Q 2 * Ui * Ui + 2 * P 2 * P 4 * Q 2 * Ui * Ui * e + 2 * P 4 * Q 5 * Ui * Ui + G 1 4 * P 1 * P 2 * Ui * Ui * e + G 1 4 * P 4 * Ui * Ui + G 1 5 * P 0 * Ui * Ui + G 1 5 * P 2 * P 2 * Ui * Ui * e + G 1 5 * P 5 * Ui * Ui + G 2 2 * P 0 * P 4 * Ui * Ui * e + G 2 5 * P 1 * Ui * Ui + G 2 5 * P 2 * P 4 * Ui * Ui * e + G 3 2 * P 0 * P 5 * Ui * Ui * e + G 3 4 * P 1 * P 5 * Ui * Ui * e + P 0 * Q 4 * Ui * Ui * al + P 1 * P 2 * Q 0 * Ui * Ui * al * e + P 1 * P 2 * Q 3 * Ui * Ui * al * e + P 1 * P 2 * Ui * Ui * al * al + P 1 * P 5 * Q 2 * Ui * Ui * al * e + P 2 * P 2 * Q 4 * Ui * Ui * al * e + P 4 * Q 0 * Ui * Ui * al + P 4 * Q 3 * Ui * Ui * al + P 5 * Q 4 * Ui * Ui * al - 2 * P 0 * P 4 * Q 5 * Ui * Ui * e - 2 * P 0 * P 4 * Ui * Ui * al - 2 * P 0 * Q 4 * Ui * Ui - 2 * P 1 * P 5 * Q 2 * Ui * Ui * e - 2 * P 2 * P 2 * Q 4 * Ui * Ui * e - 2 * P 5 * Q 4 * Ui * Ui - G 1 4 * P 0 * P 4 * Ui * Ui * e - G 1 5 * P 0 * P 5 * Ui * Ui * e - G 2 2 * P 1 * P 2 * Ui * Ui * e - G 2 2 * P 4 * Ui * Ui - G 2 5 * P 1 * P 5 * Ui * Ui * e - G 3 2 * P 0 * Ui * Ui - G 3 2 * P 2 * P 2 * Ui * Ui * e - G 3 2 * P 5 * Ui * Ui - G 3 4 * P 1 * Ui * Ui - G 3 4 * P 2 * P 4 * Ui * Ui * e - P 0 * P 4 * Q 0 * Ui * Ui * al * e - P 0 * P 4 * Q 3 * Ui * Ui * al * e - P 0 * P 4 * Ui * Ui * al * al - P 0 * P 5 * Q 4 * Ui * Ui * al * e - P 1 * Q 2 * Ui * Ui * al - P 2 * P 4 * Q 2 * Ui * Ui * al * e) * c.he
  · fr_calc fu using (2 * P 1 * P 5 * Q 4 * Ui * Ui * e + 2 * P 2 * P 3 * Q 5 * Ui * Ui * e + 2 * P 2 * P 3 * Ui * Ui * al + 2 * P 3 * Q 2 * Ui * Ui + 2 * P 4 * P 4 * Q 2 * Ui * Ui * e + 2 * P 5 * Q 2 * Ui * Ui + G 1 4 * P 2 * P 3 * Ui * Ui * e + G 1 5 * P 1 * Ui * Ui + G 1 5 * P 2 * P 4 * Ui * Ui * e + G 2 2 * P 1 * P 4 * Ui * Ui * e + G 2 2 * P 2 * Ui * Ui + G 2 5 * P 3 * Ui * Ui + G 2 5 * P 4 * P 4 * Ui * Ui * e + G 2 5 * P 5 * Ui * Ui + G 3 2 * P 1 * P 5 * Ui * Ui * e + G 3 4 * P 3 * P 5 * Ui * Ui * e + P 1 * Q 4 * Ui * Ui * al + P 2 * P 3 * Q 0 * Ui * Ui * al * e + P 2 * P 3 * Q 3 * Ui * Ui * al * e + P 2 * P 3 * Ui * Ui * al * al + P 2 * P 4 * Q 4 * Ui * Ui * al * e + P 3 * P 5 * Q 2 * Ui * Ui * al * e - 2 * P 1 * P 4 * Q 5 * Ui * Ui * e - 2 * P 1 * P 4 * Ui * Ui * al - 2 * P 1 * Q 4 * Ui * Ui - 2 * P 2 * P 4 * Q 4 * Ui * Ui * e - 2 * P 2 * Q 5 * Ui * Ui - 2 * P 3 * P 5 * Q 2 * Ui * Ui * e - G 1 4 * P 1 * P 4 * Ui * Ui * e - G 1 4 * P 2 * Ui * Ui - G 1 5 * P 1 * P 5 * Ui * Ui * e - G 2 2 * P 2 * P 3 * Ui * Ui * e - G 2 5 * P 3 * P 5 * Ui * Ui * e - G 3 2 * P 1 * Ui * Ui - G 3 2 * P 2 * P 4 * Ui * Ui * e - G 3 4 * P 3 * Ui * Ui - G 3 4 * P 4 * P 4 * Ui * Ui * e - G 3 4 * P 5 * Ui * Ui - P 1 * P 4 * Q 0 * Ui * Ui * al * e - P 1 * P 4 * Q 3 * Ui * Ui * al * e - P 1 * P 4 * Ui * Ui * al * al - P 1 * P 5 * Q 4 * Ui * Ui * al * e - P 2 * Q 0 * Ui * Ui * al - P 2 * Q 3 * Ui * Ui * al - P 3 * Q 2 * Ui * Ui * al - P 4 * P 4 * Q 2 * Ui * Ui * al * e - P 5 * Q 2 * Ui * Ui * al) * c.he
  · fr_calc fu using (0 : R) * c.he

/-! F^{μν} の微分の値（発散に要る成分） -/

@[frame_ein]
theorem dfu_v01 [c : CtU U Ui e] :
    dfu JJ AJ 0 1 0 0 = 0 ∧
    dfu JJ AJ 0 1 0 1 = 2 * G 0 0 * U1 * Ui * Ui * Ui * e + 2 * U1 * Ui * Ui * Ui * al1 + D 0 0 * Ui * Ui * al1 * e + P 0 * Ui * Ui * al2 * e - 2 * P 0 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 0 * Ui * Ui * e - Ui * Ui * al2 ∧
    dfu JJ AJ 0 1 0 2 = 2 * G 0 1 * U1 * Ui * Ui * Ui * e + D 0 1 * Ui * Ui * al1 * e + P 1 * Ui * Ui * al2 * e - 2 * P 1 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 1 * Ui * Ui * e ∧
    dfu JJ AJ 0 1 0 3 = 2 * G 0 2 * U1 * Ui * Ui * Ui * e + D 0 2 * Ui * Ui * al1 * e + P 2 * Ui * Ui * al2 * e - 2 * P 2 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 2 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (D 0 0 * G 0 0 * Ui * Ui + D 0 1 * G 0 1 * Ui * Ui + D 0 2 * G 0 2 * Ui * Ui + GG 0 0 0 * P 0 * Ui * Ui + GG 0 0 1 * P 1 * Ui * Ui + GG 0 0 2 * P 2 * Ui * Ui - 2 * G 0 0 * P 0 * U1 * Ui * Ui * Ui - 2 * G 0 1 * P 1 * U1 * Ui * Ui * Ui - 2 * G 0 2 * P 2 * U1 * Ui * Ui * Ui) * c.he
  · fr_calc dfu using (D 0 1 * G 0 0 * Ui * Ui + D 0 3 * G 0 1 * Ui * Ui + D 0 4 * G 0 2 * Ui * Ui + GG 0 0 0 * P 1 * Ui * Ui + GG 0 0 1 * P 3 * Ui * Ui + GG 0 0 2 * P 4 * Ui * Ui - 2 * G 0 0 * P 1 * U1 * Ui * Ui * Ui - 2 * G 0 1 * P 3 * U1 * Ui * Ui * Ui - 2 * G 0 2 * P 4 * U1 * Ui * Ui * Ui) * c.he
  · fr_calc dfu using (D 0 2 * G 0 0 * Ui * Ui + D 0 4 * G 0 1 * Ui * Ui + D 0 5 * G 0 2 * Ui * Ui + GG 0 0 0 * P 2 * Ui * Ui + GG 0 0 1 * P 4 * Ui * Ui + GG 0 0 2 * P 5 * Ui * Ui - 2 * G 0 0 * P 2 * U1 * Ui * Ui * Ui - 2 * G 0 1 * P 4 * U1 * Ui * Ui * Ui - 2 * G 0 2 * P 5 * U1 * Ui * Ui * Ui) * c.he

@[frame_ein]
theorem dfu_v11 [c : CtU U Ui e] :
    dfu JJ AJ 1 1 1 0 = GG 1 0 0 * Ui * Ui * e - D 1 0 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 1 1 1 1 = 0 ∧
    dfu JJ AJ 1 1 1 2 = 2 * D 1 2 * Ui * Ui * al * e + 2 * G 1 2 * Ui * Ui * e + D 1 2 * Ui * Ui * al * al * e + GG 1 1 1 * Ui * Ui * e - G 1 2 * Ui * Ui * al * e - GG 1 2 0 * Ui * Ui * e ∧
    dfu JJ AJ 1 1 1 3 = G 1 1 * Ui * Ui * al * e + GG 1 1 2 * Ui * Ui * e - 2 * D 1 1 * Ui * Ui * al * e - 2 * G 1 1 * Ui * Ui * e - D 1 1 * Ui * Ui * al * al * e - GG 1 3 0 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 1 0 * G 0 0 * Ui * Ui - D 1 1 * G 0 1 * Ui * Ui - D 1 2 * G 0 2 * Ui * Ui - GG 1 0 0 * P 0 * Ui * Ui - GG 1 0 1 * P 1 * Ui * Ui - GG 1 0 2 * P 2 * Ui * Ui) * c.he
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (2 * D 1 0 * P 3 * Q 2 * Ui * Ui * e + 2 * D 1 1 * G 2 0 * P 1 * Ui * Ui * e + 2 * D 1 1 * P 1 * Q 2 * Ui * Ui * al * e + 2 * D 1 1 * P 2 * Q 1 * Ui * Ui * e + 2 * D 1 1 * P 4 * Q 0 * Ui * Ui * e + 2 * D 1 1 * P 4 * Ui * Ui * al + 2 * D 1 2 * P 1 * Q 1 * Ui * Ui * e + 2 * D 1 2 * Q 0 * Ui * Ui + 2 * D 1 3 * P 0 * Q 2 * Ui * Ui * e + 2 * D 1 4 * P 1 * Q 0 * Ui * Ui * e + 2 * D 1 4 * P 1 * Ui * Ui * al + 2 * D 1 4 * Q 1 * Ui * Ui + 2 * G 1 0 * P 1 * P 4 * Ui * Ui * e + 2 * G 1 0 * P 2 * Ui * Ui + 2 * G 1 1 * P 1 * P 2 * Ui * Ui * e + 2 * G 1 1 * P 4 * Ui * Ui + 2 * G 1 2 * P 0 * P 3 * Ui * Ui * e + D 1 0 * G 1 1 * P 3 * Ui * Ui * e + D 1 0 * G 1 2 * P 4 * Ui * Ui * e + D 1 0 * G 2 0 * Ui * Ui + D 1 0 * P 4 * Q 1 * Ui * Ui * al * e + D 1 0 * Q 2 * Ui * Ui * al + D 1 1 * G 2 2 * P 4 * Ui * Ui * e + D 1 1 * G 3 0 * P 2 * Ui * Ui * e + D 1 1 * P 4 * Q 3 * Ui * Ui * al * e + D 1 1 * P 4 * Q 5 * Ui * Ui * al * e + D 1 1 * P 4 * Ui * Ui * al * al + D 1 2 * G 2 2 * Ui * Ui + D 1 2 * G 3 0 * P 1 * Ui * Ui * e + D 1 2 * G 3 1 * P 3 * Ui * Ui * e + D 1 2 * Q 3 * Ui * Ui * al + D 1 2 * Q 5 * Ui * Ui * al + D 1 3 * G 1 1 * P 0 * Ui * Ui * e + D 1 3 * G 2 0 * Ui * Ui + D 1 3 * G 3 1 * P 2 * Ui * Ui * e + D 1 3 * Q 2 * Ui * Ui * al + D 1 4 * G 1 2 * P 0 * Ui * Ui * e + D 1 4 * G 2 2 * P 1 * Ui * Ui * e + D 1 4 * G 3 0 * Ui * Ui + D 1 4 * P 0 * Q 1 * Ui * Ui * al * e + D 1 4 * P 1 * Q 3 * Ui * Ui * al * e + D 1 4 * P 1 * Q 5 * Ui * Ui * al * e + D 1 4 * P 1 * Ui * Ui * al * al + G 1 1 * P 0 * P 4 * Ui * Ui * al * e + G 1 2 * P 0 * Ui * Ui * al + G 1 2 * P 1 * P 1 * Ui * Ui * al * e + G 1 2 * P 3 * Ui * Ui * al + G 1 3 * P 1 * P 4 * Ui * Ui * al * e + G 1 3 * P 2 * Ui * Ui * al + G 1 5 * P 1 * P 4 * Ui * Ui * al * e + G 1 5 * P 2 * Ui * Ui * al + GG 1 1 1 * P 0 * P 3 * Ui * Ui * e + GG 1 1 2 * P 0 * P 4 * Ui * Ui * e + GG 1 2 0 * P 0 * Ui * Ui + GG 1 2 0 * P 1 * P 1 * Ui * Ui * e + GG 1 2 0 * P 3 * Ui * Ui + GG 1 2 2 * P 1 * P 4 * Ui * Ui * e + GG 1 2 2 * P 2 * Ui * Ui + GG 1 3 0 * P 1 * P 2 * Ui * Ui * e + GG 1 3 0 * P 4 * Ui * Ui + GG 1 3 1 * P 2 * P 3 * Ui * Ui * e - 2 * D 1 0 * P 4 * Q 1 * Ui * Ui * e - 2 * D 1 0 * Q 2 * Ui * Ui - 2 * D 1 1 * G 1 1 * P 1 * Ui * Ui * e - 2 * D 1 2 * P 3 * Q 0 * Ui * Ui * e - 2 * D 1 2 * P 3 * Ui * Ui * al - 2 * D 1 3 * P 2 * Q 0 * Ui * Ui * e - 2 * D 1 3 * P 2 * Ui * Ui * al - 2 * D 1 3 * Q 2 * Ui * Ui - 2 * D 1 4 * P 0 * Q 1 * Ui * Ui * e - 2 * G 1 0 * P 2 * P 3 * Ui * Ui * e - 2 * G 1 1 * P 0 * P 4 * Ui * Ui * e - 2 * G 1 2 * P 0 * Ui * Ui - 2 * G 1 2 * P 1 * P 1 * Ui * Ui * e - 2 * G 1 2 * P 3 * Ui * Ui - 4 * D 1 1 * P 1 * Q 2 * Ui * Ui * e - D 1 0 * G 1 1 * Ui * Ui - D 1 0 * G 2 0 * P 3 * Ui * Ui * e - D 1 0 * G 3 0 * P 4 * Ui * Ui * e - D 1 0 * P 3 * Q 2 * Ui * Ui * al * e - D 1 1 * G 1 2 * P 2 * Ui * Ui * e - D 1 1 * G 3 1 * P 4 * Ui * Ui * e - D 1 1 * P 2 * Q 1 * Ui * Ui * al * e - D 1 2 * G 1 2 * P 1 * Ui * Ui * e - D 1 2 * G 2 2 * P 3 * Ui * Ui * e - D 1 2 * G 3 1 * Ui * Ui - D 1 2 * P 1 * Q 1 * Ui * Ui * al * e - D 1 2 * P 3 * Q 3 * Ui * Ui * al * e - D 1 2 * P 3 * Q 5 * Ui * Ui * al * e - D 1 2 * P 3 * Ui * Ui * al * al - D 1 3 * G 1 1 * Ui * Ui - D 1 3 * G 2 0 * P 0 * Ui * Ui * e - D 1 3 * G 2 2 * P 2 * Ui * Ui * e - D 1 3 * P 0 * Q 2 * Ui * Ui * al * e - D 1 3 * P 2 * Q 3 * Ui * Ui * al * e - D 1 3 * P 2 * Q 5 * Ui * Ui * al * e - D 1 3 * P 2 * Ui * Ui * al * al - D 1 4 * G 1 2 * Ui * Ui - D 1 4 * G 3 0 * P 0 * Ui * Ui * e - D 1 4 * G 3 1 * P 1 * Ui * Ui * e - D 1 4 * Q 1 * Ui * Ui * al - G 1 1 * P 1 * P 2 * Ui * Ui * al * e - G 1 1 * P 4 * Ui * Ui * al - G 1 2 * P 0 * P 3 * Ui * Ui * al * e - G 1 3 * P 2 * P 3 * Ui * Ui * al * e - G 1 5 * P 2 * P 3 * Ui * Ui * al * e - GG 1 1 1 * P 0 * Ui * Ui - GG 1 1 1 * P 1 * P 1 * Ui * Ui * e - GG 1 1 1 * P 3 * Ui * Ui - GG 1 1 2 * P 1 * P 2 * Ui * Ui * e - GG 1 1 2 * P 4 * Ui * Ui - GG 1 2 0 * P 0 * P 3 * Ui * Ui * e - GG 1 2 2 * P 2 * P 3 * Ui * Ui * e - GG 1 3 0 * P 0 * P 4 * Ui * Ui * e - GG 1 3 1 * P 1 * P 4 * Ui * Ui * e - GG 1 3 1 * P 2 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 1 0 * P 4 * Q 2 * Ui * Ui * e + 2 * D 1 0 * Q 1 * Ui * Ui + 2 * D 1 1 * P 5 * Q 0 * Ui * Ui * e + 2 * D 1 1 * P 5 * Ui * Ui * al + 2 * D 1 2 * G 3 0 * P 2 * Ui * Ui * e + 2 * D 1 4 * P 0 * Q 2 * Ui * Ui * e + 2 * D 1 5 * P 1 * Q 0 * Ui * Ui * e + 2 * D 1 5 * P 1 * Ui * Ui * al + 2 * D 1 5 * Q 1 * Ui * Ui + 2 * G 1 0 * P 1 * P 5 * Ui * Ui * e + 2 * G 1 1 * P 0 * Ui * Ui + 2 * G 1 1 * P 2 * P 2 * Ui * Ui * e + 2 * G 1 1 * P 5 * Ui * Ui + 2 * G 1 2 * P 0 * P 4 * Ui * Ui * e + 4 * D 1 2 * P 2 * Q 1 * Ui * Ui * e + D 1 0 * G 1 1 * P 4 * Ui * Ui * e + D 1 0 * G 1 2 * P 5 * Ui * Ui * e + D 1 0 * G 3 0 * Ui * Ui + D 1 0 * P 5 * Q 1 * Ui * Ui * al * e + D 1 1 * G 2 0 * P 2 * Ui * Ui * e + D 1 1 * G 2 2 * P 5 * Ui * Ui * e + D 1 1 * G 3 1 * Ui * Ui + D 1 1 * P 2 * Q 2 * Ui * Ui * al * e + D 1 1 * P 5 * Q 3 * Ui * Ui * al * e + D 1 1 * P 5 * Q 5 * Ui * Ui * al * e + D 1 1 * P 5 * Ui * Ui * al * al + D 1 2 * G 2 0 * P 1 * Ui * Ui * e + D 1 2 * G 3 1 * P 4 * Ui * Ui * e + D 1 2 * P 1 * Q 2 * Ui * Ui * al * e + D 1 4 * G 1 1 * P 0 * Ui * Ui * e + D 1 4 * G 2 0 * Ui * Ui + D 1 4 * G 3 1 * P 2 * Ui * Ui * e + D 1 4 * Q 2 * Ui * Ui * al + D 1 5 * G 1 2 * P 0 * Ui * Ui * e + D 1 5 * G 2 2 * P 1 * Ui * Ui * e + D 1 5 * G 3 0 * Ui * Ui + D 1 5 * P 0 * Q 1 * Ui * Ui * al * e + D 1 5 * P 1 * Q 3 * Ui * Ui * al * e + D 1 5 * P 1 * Q 5 * Ui * Ui * al * e + D 1 5 * P 1 * Ui * Ui * al * al + G 1 1 * P 0 * P 5 * Ui * Ui * al * e + G 1 2 * P 1 * P 2 * Ui * Ui * al * e + G 1 2 * P 4 * Ui * Ui * al + G 1 3 * P 1 * P 5 * Ui * Ui * al * e + G 1 5 * P 1 * P 5 * Ui * Ui * al * e + GG 1 1 1 * P 0 * P 4 * Ui * Ui * e + GG 1 1 2 * P 0 * P 5 * Ui * Ui * e + GG 1 2 0 * P 1 * P 2 * Ui * Ui * e + GG 1 2 0 * P 4 * Ui * Ui + GG 1 2 2 * P 1 * P 5 * Ui * Ui * e + GG 1 3 0 * P 0 * Ui * Ui + GG 1 3 0 * P 2 * P 2 * Ui * Ui * e + GG 1 3 0 * P 5 * Ui * Ui + GG 1 3 1 * P 1 * Ui * Ui + GG 1 3 1 * P 2 * P 4 * Ui * Ui * e - 2 * D 1 0 * P 5 * Q 1 * Ui * Ui * e - 2 * D 1 1 * P 2 * Q 2 * Ui * Ui * e - 2 * D 1 1 * Q 0 * Ui * Ui - 2 * D 1 2 * G 1 2 * P 2 * Ui * Ui * e - 2 * D 1 2 * P 1 * Q 2 * Ui * Ui * e - 2 * D 1 2 * P 2 * Q 1 * Ui * Ui * al * e - 2 * D 1 2 * P 4 * Q 0 * Ui * Ui * e - 2 * D 1 2 * P 4 * Ui * Ui * al - 2 * D 1 4 * P 2 * Q 0 * Ui * Ui * e - 2 * D 1 4 * P 2 * Ui * Ui * al - 2 * D 1 4 * Q 2 * Ui * Ui - 2 * D 1 5 * P 0 * Q 1 * Ui * Ui * e - 2 * G 1 0 * P 1 * Ui * Ui - 2 * G 1 0 * P 2 * P 4 * Ui * Ui * e - 2 * G 1 1 * P 0 * P 5 * Ui * Ui * e - 2 * G 1 2 * P 1 * P 2 * Ui * Ui * e - 2 * G 1 2 * P 4 * Ui * Ui - D 1 0 * G 1 2 * Ui * Ui - D 1 0 * G 2 0 * P 4 * Ui * Ui * e - D 1 0 * G 3 0 * P 5 * Ui * Ui * e - D 1 0 * P 4 * Q 2 * Ui * Ui * al * e - D 1 0 * Q 1 * Ui * Ui * al - D 1 1 * G 1 1 * P 2 * Ui * Ui * e - D 1 1 * G 2 2 * Ui * Ui - D 1 1 * G 3 1 * P 5 * Ui * Ui * e - D 1 1 * Q 3 * Ui * Ui * al - D 1 1 * Q 5 * Ui * Ui * al - D 1 2 * G 1 1 * P 1 * Ui * Ui * e - D 1 2 * G 2 2 * P 4 * Ui * Ui * e - D 1 2 * P 4 * Q 3 * Ui * Ui * al * e - D 1 2 * P 4 * Q 5 * Ui * Ui * al * e - D 1 2 * P 4 * Ui * Ui * al * al - D 1 4 * G 1 1 * Ui * Ui - D 1 4 * G 2 0 * P 0 * Ui * Ui * e - D 1 4 * G 2 2 * P 2 * Ui * Ui * e - D 1 4 * P 0 * Q 2 * Ui * Ui * al * e - D 1 4 * P 2 * Q 3 * Ui * Ui * al * e - D 1 4 * P 2 * Q 5 * Ui * Ui * al * e - D 1 4 * P 2 * Ui * Ui * al * al - D 1 5 * G 1 2 * Ui * Ui - D 1 5 * G 3 0 * P 0 * Ui * Ui * e - D 1 5 * G 3 1 * P 1 * Ui * Ui * e - D 1 5 * Q 1 * Ui * Ui * al - G 1 1 * P 0 * Ui * Ui * al - G 1 1 * P 2 * P 2 * Ui * Ui * al * e - G 1 1 * P 5 * Ui * Ui * al - G 1 2 * P 0 * P 4 * Ui * Ui * al * e - G 1 3 * P 1 * Ui * Ui * al - G 1 3 * P 2 * P 4 * Ui * Ui * al * e - G 1 5 * P 1 * Ui * Ui * al - G 1 5 * P 2 * P 4 * Ui * Ui * al * e - GG 1 1 1 * P 1 * P 2 * Ui * Ui * e - GG 1 1 1 * P 4 * Ui * Ui - GG 1 1 2 * P 0 * Ui * Ui - GG 1 1 2 * P 2 * P 2 * Ui * Ui * e - GG 1 1 2 * P 5 * Ui * Ui - GG 1 2 0 * P 0 * P 4 * Ui * Ui * e - GG 1 2 2 * P 1 * Ui * Ui - GG 1 2 2 * P 2 * P 4 * Ui * Ui * e - GG 1 3 0 * P 0 * P 5 * Ui * Ui * e - GG 1 3 1 * P 1 * P 5 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dfu_v21 [c : CtU U Ui e] :
    dfu JJ AJ 2 1 2 0 = GG 2 0 1 * Ui * Ui * e - D 2 1 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 2 1 2 1 = G 2 2 * Ui * Ui * al * e + GG 2 2 0 * Ui * Ui * e - 2 * D 2 2 * Ui * Ui * al * e - 2 * G 2 2 * Ui * Ui * e - D 2 2 * Ui * Ui * al * al * e - GG 2 1 1 * Ui * Ui * e ∧
    dfu JJ AJ 2 1 2 2 = 0 ∧
    dfu JJ AJ 2 1 2 3 = 2 * G 2 0 * Ui * Ui * e + G 2 3 * Ui * Ui * al * e + G 2 5 * Ui * Ui * al * e + GG 2 2 2 * Ui * Ui * e - 2 * D 2 3 * Ui * Ui * al * e - 2 * D 2 5 * Ui * Ui * al * e - D 2 3 * Ui * Ui * al * al * e - D 2 5 * Ui * Ui * al * al * e - GG 2 3 1 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 2 1 * G 0 0 * Ui * Ui - D 2 3 * G 0 1 * Ui * Ui - D 2 4 * G 0 2 * Ui * Ui - GG 2 0 0 * P 1 * Ui * Ui - GG 2 0 1 * P 3 * Ui * Ui - GG 2 0 2 * P 4 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 2 0 * P 4 * Q 1 * Ui * Ui * e + 2 * D 2 0 * Q 2 * Ui * Ui + 2 * D 2 1 * G 1 1 * P 1 * Ui * Ui * e + 2 * D 2 2 * P 3 * Q 0 * Ui * Ui * e + 2 * D 2 2 * P 3 * Ui * Ui * al + 2 * D 2 3 * P 2 * Q 0 * Ui * Ui * e + 2 * D 2 3 * P 2 * Ui * Ui * al + 2 * D 2 3 * Q 2 * Ui * Ui + 2 * D 2 4 * P 0 * Q 1 * Ui * Ui * e + 2 * G 2 0 * P 2 * P 3 * Ui * Ui * e + 2 * G 2 1 * P 0 * P 4 * Ui * Ui * e + 2 * G 2 2 * P 0 * Ui * Ui + 2 * G 2 2 * P 1 * P 1 * Ui * Ui * e + 2 * G 2 2 * P 3 * Ui * Ui + 4 * D 2 1 * P 1 * Q 2 * Ui * Ui * e + D 2 0 * G 1 1 * Ui * Ui + D 2 0 * G 2 0 * P 3 * Ui * Ui * e + D 2 0 * G 3 0 * P 4 * Ui * Ui * e + D 2 0 * P 3 * Q 2 * Ui * Ui * al * e + D 2 1 * G 1 2 * P 2 * Ui * Ui * e + D 2 1 * G 3 1 * P 4 * Ui * Ui * e + D 2 1 * P 2 * Q 1 * Ui * Ui * al * e + D 2 2 * G 1 2 * P 1 * Ui * Ui * e + D 2 2 * G 2 2 * P 3 * Ui * Ui * e + D 2 2 * G 3 1 * Ui * Ui + D 2 2 * P 1 * Q 1 * Ui * Ui * al * e + D 2 2 * P 3 * Q 3 * Ui * Ui * al * e + D 2 2 * P 3 * Q 5 * Ui * Ui * al * e + D 2 2 * P 3 * Ui * Ui * al * al + D 2 3 * G 1 1 * Ui * Ui + D 2 3 * G 2 0 * P 0 * Ui * Ui * e + D 2 3 * G 2 2 * P 2 * Ui * Ui * e + D 2 3 * P 0 * Q 2 * Ui * Ui * al * e + D 2 3 * P 2 * Q 3 * Ui * Ui * al * e + D 2 3 * P 2 * Q 5 * Ui * Ui * al * e + D 2 3 * P 2 * Ui * Ui * al * al + D 2 4 * G 1 2 * Ui * Ui + D 2 4 * G 3 0 * P 0 * Ui * Ui * e + D 2 4 * G 3 1 * P 1 * Ui * Ui * e + D 2 4 * Q 1 * Ui * Ui * al + G 2 1 * P 1 * P 2 * Ui * Ui * al * e + G 2 1 * P 4 * Ui * Ui * al + G 2 2 * P 0 * P 3 * Ui * Ui * al * e + G 2 3 * P 2 * P 3 * Ui * Ui * al * e + G 2 5 * P 2 * P 3 * Ui * Ui * al * e + GG 2 1 1 * P 0 * Ui * Ui + GG 2 1 1 * P 1 * P 1 * Ui * Ui * e + GG 2 1 1 * P 3 * Ui * Ui + GG 2 1 2 * P 1 * P 2 * Ui * Ui * e + GG 2 1 2 * P 4 * Ui * Ui + GG 2 2 0 * P 0 * P 3 * Ui * Ui * e + GG 2 2 2 * P 2 * P 3 * Ui * Ui * e + GG 2 3 0 * P 0 * P 4 * Ui * Ui * e + GG 2 3 1 * P 1 * P 4 * Ui * Ui * e + GG 2 3 1 * P 2 * Ui * Ui - 2 * D 2 0 * P 3 * Q 2 * Ui * Ui * e - 2 * D 2 1 * G 2 0 * P 1 * Ui * Ui * e - 2 * D 2 1 * P 1 * Q 2 * Ui * Ui * al * e - 2 * D 2 1 * P 2 * Q 1 * Ui * Ui * e - 2 * D 2 1 * P 4 * Q 0 * Ui * Ui * e - 2 * D 2 1 * P 4 * Ui * Ui * al - 2 * D 2 2 * P 1 * Q 1 * Ui * Ui * e - 2 * D 2 2 * Q 0 * Ui * Ui - 2 * D 2 3 * P 0 * Q 2 * Ui * Ui * e - 2 * D 2 4 * P 1 * Q 0 * Ui * Ui * e - 2 * D 2 4 * P 1 * Ui * Ui * al - 2 * D 2 4 * Q 1 * Ui * Ui - 2 * G 2 0 * P 1 * P 4 * Ui * Ui * e - 2 * G 2 0 * P 2 * Ui * Ui - 2 * G 2 1 * P 1 * P 2 * Ui * Ui * e - 2 * G 2 1 * P 4 * Ui * Ui - 2 * G 2 2 * P 0 * P 3 * Ui * Ui * e - D 2 0 * G 1 1 * P 3 * Ui * Ui * e - D 2 0 * G 1 2 * P 4 * Ui * Ui * e - D 2 0 * G 2 0 * Ui * Ui - D 2 0 * P 4 * Q 1 * Ui * Ui * al * e - D 2 0 * Q 2 * Ui * Ui * al - D 2 1 * G 2 2 * P 4 * Ui * Ui * e - D 2 1 * G 3 0 * P 2 * Ui * Ui * e - D 2 1 * P 4 * Q 3 * Ui * Ui * al * e - D 2 1 * P 4 * Q 5 * Ui * Ui * al * e - D 2 1 * P 4 * Ui * Ui * al * al - D 2 2 * G 2 2 * Ui * Ui - D 2 2 * G 3 0 * P 1 * Ui * Ui * e - D 2 2 * G 3 1 * P 3 * Ui * Ui * e - D 2 2 * Q 3 * Ui * Ui * al - D 2 2 * Q 5 * Ui * Ui * al - D 2 3 * G 1 1 * P 0 * Ui * Ui * e - D 2 3 * G 2 0 * Ui * Ui - D 2 3 * G 3 1 * P 2 * Ui * Ui * e - D 2 3 * Q 2 * Ui * Ui * al - D 2 4 * G 1 2 * P 0 * Ui * Ui * e - D 2 4 * G 2 2 * P 1 * Ui * Ui * e - D 2 4 * G 3 0 * Ui * Ui - D 2 4 * P 0 * Q 1 * Ui * Ui * al * e - D 2 4 * P 1 * Q 3 * Ui * Ui * al * e - D 2 4 * P 1 * Q 5 * Ui * Ui * al * e - D 2 4 * P 1 * Ui * Ui * al * al - G 2 1 * P 0 * P 4 * Ui * Ui * al * e - G 2 2 * P 0 * Ui * Ui * al - G 2 2 * P 1 * P 1 * Ui * Ui * al * e - G 2 2 * P 3 * Ui * Ui * al - G 2 3 * P 1 * P 4 * Ui * Ui * al * e - G 2 3 * P 2 * Ui * Ui * al - G 2 5 * P 1 * P 4 * Ui * Ui * al * e - G 2 5 * P 2 * Ui * Ui * al - GG 2 1 1 * P 0 * P 3 * Ui * Ui * e - GG 2 1 2 * P 0 * P 4 * Ui * Ui * e - GG 2 2 0 * P 0 * Ui * Ui - GG 2 2 0 * P 1 * P 1 * Ui * Ui * e - GG 2 2 0 * P 3 * Ui * Ui - GG 2 2 2 * P 1 * P 4 * Ui * Ui * e - GG 2 2 2 * P 2 * Ui * Ui - GG 2 3 0 * P 1 * P 2 * Ui * Ui * e - GG 2 3 0 * P 4 * Ui * Ui - GG 2 3 1 * P 2 * P 3 * Ui * Ui * e) * c.he
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (2 * D 2 1 * P 4 * Q 2 * Ui * Ui * e + 2 * D 2 1 * Q 1 * Ui * Ui + 2 * D 2 2 * P 4 * Q 1 * Ui * Ui * e + 2 * D 2 2 * Q 2 * Ui * Ui + 2 * D 2 3 * P 5 * Q 0 * Ui * Ui * e + 2 * D 2 3 * P 5 * Ui * Ui * al + 2 * D 2 4 * G 3 1 * P 4 * Ui * Ui * e + 2 * D 2 4 * P 1 * Q 2 * Ui * Ui * e + 2 * D 2 4 * P 2 * Q 1 * Ui * Ui * e + 2 * D 2 5 * P 3 * Q 0 * Ui * Ui * e + 2 * D 2 5 * P 3 * Ui * Ui * al + 2 * G 2 0 * P 3 * P 5 * Ui * Ui * e + 2 * G 2 1 * P 1 * Ui * Ui + 2 * G 2 1 * P 2 * P 4 * Ui * Ui * e + 2 * G 2 2 * P 1 * P 4 * Ui * Ui * e + 2 * G 2 2 * P 2 * Ui * Ui + D 2 1 * G 1 1 * P 4 * Ui * Ui * e + D 2 1 * G 1 2 * P 5 * Ui * Ui * e + D 2 1 * G 3 0 * Ui * Ui + D 2 1 * P 5 * Q 1 * Ui * Ui * al * e + D 2 2 * G 1 1 * Ui * Ui + D 2 2 * G 2 0 * P 3 * Ui * Ui * e + D 2 2 * G 3 0 * P 4 * Ui * Ui * e + D 2 2 * P 3 * Q 2 * Ui * Ui * al * e + D 2 3 * G 2 0 * P 2 * Ui * Ui * e + D 2 3 * G 2 2 * P 5 * Ui * Ui * e + D 2 3 * G 3 1 * Ui * Ui + D 2 3 * P 2 * Q 2 * Ui * Ui * al * e + D 2 3 * P 5 * Q 3 * Ui * Ui * al * e + D 2 3 * P 5 * Q 5 * Ui * Ui * al * e + D 2 3 * P 5 * Ui * Ui * al * al + D 2 4 * G 1 1 * P 1 * Ui * Ui * e + D 2 4 * G 3 0 * P 2 * Ui * Ui * e + D 2 5 * G 1 2 * P 1 * Ui * Ui * e + D 2 5 * G 2 2 * P 3 * Ui * Ui * e + D 2 5 * G 3 1 * Ui * Ui + D 2 5 * P 1 * Q 1 * Ui * Ui * al * e + D 2 5 * P 3 * Q 3 * Ui * Ui * al * e + D 2 5 * P 3 * Q 5 * Ui * Ui * al * e + D 2 5 * P 3 * Ui * Ui * al * al + G 2 1 * P 1 * P 5 * Ui * Ui * al * e + G 2 2 * P 2 * P 3 * Ui * Ui * al * e + G 2 3 * P 3 * P 5 * Ui * Ui * al * e + G 2 5 * P 3 * P 5 * Ui * Ui * al * e + GG 2 1 1 * P 1 * P 4 * Ui * Ui * e + GG 2 1 1 * P 2 * Ui * Ui + GG 2 1 2 * P 1 * P 5 * Ui * Ui * e + GG 2 2 0 * P 2 * P 3 * Ui * Ui * e + GG 2 2 2 * P 3 * P 5 * Ui * Ui * e + GG 2 3 0 * P 1 * Ui * Ui + GG 2 3 0 * P 2 * P 4 * Ui * Ui * e + GG 2 3 1 * P 3 * Ui * Ui + GG 2 3 1 * P 4 * P 4 * Ui * Ui * e + GG 2 3 1 * P 5 * Ui * Ui - 2 * D 2 1 * P 5 * Q 1 * Ui * Ui * e - 2 * D 2 2 * P 3 * Q 2 * Ui * Ui * e - 2 * D 2 3 * P 2 * Q 2 * Ui * Ui * e - 2 * D 2 3 * Q 0 * Ui * Ui - 2 * D 2 4 * G 2 2 * P 4 * Ui * Ui * e - 2 * D 2 4 * P 4 * Q 3 * Ui * Ui * al * e - 2 * D 2 4 * P 4 * Q 5 * Ui * Ui * al * e - 2 * D 2 4 * P 4 * Ui * Ui * al * al - 2 * D 2 5 * P 1 * Q 1 * Ui * Ui * e - 2 * D 2 5 * Q 0 * Ui * Ui - 2 * G 2 0 * P 3 * Ui * Ui - 2 * G 2 0 * P 4 * P 4 * Ui * Ui * e - 2 * G 2 0 * P 5 * Ui * Ui - 2 * G 2 1 * P 1 * P 5 * Ui * Ui * e - 2 * G 2 2 * P 2 * P 3 * Ui * Ui * e - 4 * D 2 4 * P 4 * Q 0 * Ui * Ui * e - 4 * D 2 4 * P 4 * Ui * Ui * al - D 2 1 * G 1 2 * Ui * Ui - D 2 1 * G 2 0 * P 4 * Ui * Ui * e - D 2 1 * G 3 0 * P 5 * Ui * Ui * e - D 2 1 * P 4 * Q 2 * Ui * Ui * al * e - D 2 1 * Q 1 * Ui * Ui * al - D 2 2 * G 1 1 * P 3 * Ui * Ui * e - D 2 2 * G 1 2 * P 4 * Ui * Ui * e - D 2 2 * G 2 0 * Ui * Ui - D 2 2 * P 4 * Q 1 * Ui * Ui * al * e - D 2 2 * Q 2 * Ui * Ui * al - D 2 3 * G 1 1 * P 2 * Ui * Ui * e - D 2 3 * G 2 2 * Ui * Ui - D 2 3 * G 3 1 * P 5 * Ui * Ui * e - D 2 3 * Q 3 * Ui * Ui * al - D 2 3 * Q 5 * Ui * Ui * al - D 2 4 * G 1 2 * P 2 * Ui * Ui * e - D 2 4 * G 2 0 * P 1 * Ui * Ui * e - D 2 4 * P 1 * Q 2 * Ui * Ui * al * e - D 2 4 * P 2 * Q 1 * Ui * Ui * al * e - D 2 5 * G 2 2 * Ui * Ui - D 2 5 * G 3 0 * P 1 * Ui * Ui * e - D 2 5 * G 3 1 * P 3 * Ui * Ui * e - D 2 5 * Q 3 * Ui * Ui * al - D 2 5 * Q 5 * Ui * Ui * al - G 2 1 * P 1 * Ui * Ui * al - G 2 1 * P 2 * P 4 * Ui * Ui * al * e - G 2 2 * P 1 * P 4 * Ui * Ui * al * e - G 2 2 * P 2 * Ui * Ui * al - G 2 3 * P 3 * Ui * Ui * al - G 2 3 * P 4 * P 4 * Ui * Ui * al * e - G 2 3 * P 5 * Ui * Ui * al - G 2 5 * P 3 * Ui * Ui * al - G 2 5 * P 4 * P 4 * Ui * Ui * al * e - G 2 5 * P 5 * Ui * Ui * al - GG 2 1 1 * P 2 * P 3 * Ui * Ui * e - GG 2 1 2 * P 1 * Ui * Ui - GG 2 1 2 * P 2 * P 4 * Ui * Ui * e - GG 2 2 0 * P 1 * P 4 * Ui * Ui * e - GG 2 2 0 * P 2 * Ui * Ui - GG 2 2 2 * P 3 * Ui * Ui - GG 2 2 2 * P 4 * P 4 * Ui * Ui * e - GG 2 2 2 * P 5 * Ui * Ui - GG 2 3 0 * P 1 * P 5 * Ui * Ui * e - GG 2 3 1 * P 3 * P 5 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dfu_v31 [c : CtU U Ui e] :
    dfu JJ AJ 3 1 3 0 = GG 3 0 2 * Ui * Ui * e - D 3 2 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 3 1 3 1 = 2 * D 3 1 * Ui * Ui * al * e + 2 * G 3 1 * Ui * Ui * e + D 3 1 * Ui * Ui * al * al * e + GG 3 3 0 * Ui * Ui * e - G 3 1 * Ui * Ui * al * e - GG 3 1 2 * Ui * Ui * e ∧
    dfu JJ AJ 3 1 3 2 = 2 * D 3 3 * Ui * Ui * al * e + 2 * D 3 5 * Ui * Ui * al * e + D 3 3 * Ui * Ui * al * al * e + D 3 5 * Ui * Ui * al * al * e + GG 3 3 1 * Ui * Ui * e - 2 * G 3 0 * Ui * Ui * e - G 3 3 * Ui * Ui * al * e - G 3 5 * Ui * Ui * al * e - GG 3 2 2 * Ui * Ui * e ∧
    dfu JJ AJ 3 1 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 3 2 * G 0 0 * Ui * Ui - D 3 4 * G 0 1 * Ui * Ui - D 3 5 * G 0 2 * Ui * Ui - GG 3 0 0 * P 2 * Ui * Ui - GG 3 0 1 * P 4 * Ui * Ui - GG 3 0 2 * P 5 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 3 0 * P 5 * Q 1 * Ui * Ui * e + 2 * D 3 1 * P 2 * Q 2 * Ui * Ui * e + 2 * D 3 1 * Q 0 * Ui * Ui + 2 * D 3 2 * G 1 2 * P 2 * Ui * Ui * e + 2 * D 3 2 * P 1 * Q 2 * Ui * Ui * e + 2 * D 3 2 * P 2 * Q 1 * Ui * Ui * al * e + 2 * D 3 2 * P 4 * Q 0 * Ui * Ui * e + 2 * D 3 2 * P 4 * Ui * Ui * al + 2 * D 3 4 * P 2 * Q 0 * Ui * Ui * e + 2 * D 3 4 * P 2 * Ui * Ui * al + 2 * D 3 4 * Q 2 * Ui * Ui + 2 * D 3 5 * P 0 * Q 1 * Ui * Ui * e + 2 * G 3 0 * P 1 * Ui * Ui + 2 * G 3 0 * P 2 * P 4 * Ui * Ui * e + 2 * G 3 1 * P 0 * P 5 * Ui * Ui * e + 2 * G 3 2 * P 1 * P 2 * Ui * Ui * e + 2 * G 3 2 * P 4 * Ui * Ui + D 3 0 * G 1 2 * Ui * Ui + D 3 0 * G 2 0 * P 4 * Ui * Ui * e + D 3 0 * G 3 0 * P 5 * Ui * Ui * e + D 3 0 * P 4 * Q 2 * Ui * Ui * al * e + D 3 0 * Q 1 * Ui * Ui * al + D 3 1 * G 1 1 * P 2 * Ui * Ui * e + D 3 1 * G 2 2 * Ui * Ui + D 3 1 * G 3 1 * P 5 * Ui * Ui * e + D 3 1 * Q 3 * Ui * Ui * al + D 3 1 * Q 5 * Ui * Ui * al + D 3 2 * G 1 1 * P 1 * Ui * Ui * e + D 3 2 * G 2 2 * P 4 * Ui * Ui * e + D 3 2 * P 4 * Q 3 * Ui * Ui * al * e + D 3 2 * P 4 * Q 5 * Ui * Ui * al * e + D 3 2 * P 4 * Ui * Ui * al * al + D 3 4 * G 1 1 * Ui * Ui + D 3 4 * G 2 0 * P 0 * Ui * Ui * e + D 3 4 * G 2 2 * P 2 * Ui * Ui * e + D 3 4 * P 0 * Q 2 * Ui * Ui * al * e + D 3 4 * P 2 * Q 3 * Ui * Ui * al * e + D 3 4 * P 2 * Q 5 * Ui * Ui * al * e + D 3 4 * P 2 * Ui * Ui * al * al + D 3 5 * G 1 2 * Ui * Ui + D 3 5 * G 3 0 * P 0 * Ui * Ui * e + D 3 5 * G 3 1 * P 1 * Ui * Ui * e + D 3 5 * Q 1 * Ui * Ui * al + G 3 1 * P 0 * Ui * Ui * al + G 3 1 * P 2 * P 2 * Ui * Ui * al * e + G 3 1 * P 5 * Ui * Ui * al + G 3 2 * P 0 * P 4 * Ui * Ui * al * e + G 3 3 * P 1 * Ui * Ui * al + G 3 3 * P 2 * P 4 * Ui * Ui * al * e + G 3 5 * P 1 * Ui * Ui * al + G 3 5 * P 2 * P 4 * Ui * Ui * al * e + GG 3 1 1 * P 1 * P 2 * Ui * Ui * e + GG 3 1 1 * P 4 * Ui * Ui + GG 3 1 2 * P 0 * Ui * Ui + GG 3 1 2 * P 2 * P 2 * Ui * Ui * e + GG 3 1 2 * P 5 * Ui * Ui + GG 3 2 0 * P 0 * P 4 * Ui * Ui * e + GG 3 2 2 * P 1 * Ui * Ui + GG 3 2 2 * P 2 * P 4 * Ui * Ui * e + GG 3 3 0 * P 0 * P 5 * Ui * Ui * e + GG 3 3 1 * P 1 * P 5 * Ui * Ui * e - 2 * D 3 0 * P 4 * Q 2 * Ui * Ui * e - 2 * D 3 0 * Q 1 * Ui * Ui - 2 * D 3 1 * P 5 * Q 0 * Ui * Ui * e - 2 * D 3 1 * P 5 * Ui * Ui * al - 2 * D 3 2 * G 3 0 * P 2 * Ui * Ui * e - 2 * D 3 4 * P 0 * Q 2 * Ui * Ui * e - 2 * D 3 5 * P 1 * Q 0 * Ui * Ui * e - 2 * D 3 5 * P 1 * Ui * Ui * al - 2 * D 3 5 * Q 1 * Ui * Ui - 2 * G 3 0 * P 1 * P 5 * Ui * Ui * e - 2 * G 3 1 * P 0 * Ui * Ui - 2 * G 3 1 * P 2 * P 2 * Ui * Ui * e - 2 * G 3 1 * P 5 * Ui * Ui - 2 * G 3 2 * P 0 * P 4 * Ui * Ui * e - 4 * D 3 2 * P 2 * Q 1 * Ui * Ui * e - D 3 0 * G 1 1 * P 4 * Ui * Ui * e - D 3 0 * G 1 2 * P 5 * Ui * Ui * e - D 3 0 * G 3 0 * Ui * Ui - D 3 0 * P 5 * Q 1 * Ui * Ui * al * e - D 3 1 * G 2 0 * P 2 * Ui * Ui * e - D 3 1 * G 2 2 * P 5 * Ui * Ui * e - D 3 1 * G 3 1 * Ui * Ui - D 3 1 * P 2 * Q 2 * Ui * Ui * al * e - D 3 1 * P 5 * Q 3 * Ui * Ui * al * e - D 3 1 * P 5 * Q 5 * Ui * Ui * al * e - D 3 1 * P 5 * Ui * Ui * al * al - D 3 2 * G 2 0 * P 1 * Ui * Ui * e - D 3 2 * G 3 1 * P 4 * Ui * Ui * e - D 3 2 * P 1 * Q 2 * Ui * Ui * al * e - D 3 4 * G 1 1 * P 0 * Ui * Ui * e - D 3 4 * G 2 0 * Ui * Ui - D 3 4 * G 3 1 * P 2 * Ui * Ui * e - D 3 4 * Q 2 * Ui * Ui * al - D 3 5 * G 1 2 * P 0 * Ui * Ui * e - D 3 5 * G 2 2 * P 1 * Ui * Ui * e - D 3 5 * G 3 0 * Ui * Ui - D 3 5 * P 0 * Q 1 * Ui * Ui * al * e - D 3 5 * P 1 * Q 3 * Ui * Ui * al * e - D 3 5 * P 1 * Q 5 * Ui * Ui * al * e - D 3 5 * P 1 * Ui * Ui * al * al - G 3 1 * P 0 * P 5 * Ui * Ui * al * e - G 3 2 * P 1 * P 2 * Ui * Ui * al * e - G 3 2 * P 4 * Ui * Ui * al - G 3 3 * P 1 * P 5 * Ui * Ui * al * e - G 3 5 * P 1 * P 5 * Ui * Ui * al * e - GG 3 1 1 * P 0 * P 4 * Ui * Ui * e - GG 3 1 2 * P 0 * P 5 * Ui * Ui * e - GG 3 2 0 * P 1 * P 2 * Ui * Ui * e - GG 3 2 0 * P 4 * Ui * Ui - GG 3 2 2 * P 1 * P 5 * Ui * Ui * e - GG 3 3 0 * P 0 * Ui * Ui - GG 3 3 0 * P 2 * P 2 * Ui * Ui * e - GG 3 3 0 * P 5 * Ui * Ui - GG 3 3 1 * P 1 * Ui * Ui - GG 3 3 1 * P 2 * P 4 * Ui * Ui * e) * c.he
  · fr_calc dfu using (2 * D 3 1 * P 5 * Q 1 * Ui * Ui * e + 2 * D 3 2 * P 3 * Q 2 * Ui * Ui * e + 2 * D 3 3 * P 2 * Q 2 * Ui * Ui * e + 2 * D 3 3 * Q 0 * Ui * Ui + 2 * D 3 4 * G 2 2 * P 4 * Ui * Ui * e + 2 * D 3 4 * P 4 * Q 3 * Ui * Ui * al * e + 2 * D 3 4 * P 4 * Q 5 * Ui * Ui * al * e + 2 * D 3 4 * P 4 * Ui * Ui * al * al + 2 * D 3 5 * P 1 * Q 1 * Ui * Ui * e + 2 * D 3 5 * Q 0 * Ui * Ui + 2 * G 3 0 * P 3 * Ui * Ui + 2 * G 3 0 * P 4 * P 4 * Ui * Ui * e + 2 * G 3 0 * P 5 * Ui * Ui + 2 * G 3 1 * P 1 * P 5 * Ui * Ui * e + 2 * G 3 2 * P 2 * P 3 * Ui * Ui * e + 4 * D 3 4 * P 4 * Q 0 * Ui * Ui * e + 4 * D 3 4 * P 4 * Ui * Ui * al + D 3 1 * G 1 2 * Ui * Ui + D 3 1 * G 2 0 * P 4 * Ui * Ui * e + D 3 1 * G 3 0 * P 5 * Ui * Ui * e + D 3 1 * P 4 * Q 2 * Ui * Ui * al * e + D 3 1 * Q 1 * Ui * Ui * al + D 3 2 * G 1 1 * P 3 * Ui * Ui * e + D 3 2 * G 1 2 * P 4 * Ui * Ui * e + D 3 2 * G 2 0 * Ui * Ui + D 3 2 * P 4 * Q 1 * Ui * Ui * al * e + D 3 2 * Q 2 * Ui * Ui * al + D 3 3 * G 1 1 * P 2 * Ui * Ui * e + D 3 3 * G 2 2 * Ui * Ui + D 3 3 * G 3 1 * P 5 * Ui * Ui * e + D 3 3 * Q 3 * Ui * Ui * al + D 3 3 * Q 5 * Ui * Ui * al + D 3 4 * G 1 2 * P 2 * Ui * Ui * e + D 3 4 * G 2 0 * P 1 * Ui * Ui * e + D 3 4 * P 1 * Q 2 * Ui * Ui * al * e + D 3 4 * P 2 * Q 1 * Ui * Ui * al * e + D 3 5 * G 2 2 * Ui * Ui + D 3 5 * G 3 0 * P 1 * Ui * Ui * e + D 3 5 * G 3 1 * P 3 * Ui * Ui * e + D 3 5 * Q 3 * Ui * Ui * al + D 3 5 * Q 5 * Ui * Ui * al + G 3 1 * P 1 * Ui * Ui * al + G 3 1 * P 2 * P 4 * Ui * Ui * al * e + G 3 2 * P 1 * P 4 * Ui * Ui * al * e + G 3 2 * P 2 * Ui * Ui * al + G 3 3 * P 3 * Ui * Ui * al + G 3 3 * P 4 * P 4 * Ui * Ui * al * e + G 3 3 * P 5 * Ui * Ui * al + G 3 5 * P 3 * Ui * Ui * al + G 3 5 * P 4 * P 4 * Ui * Ui * al * e + G 3 5 * P 5 * Ui * Ui * al + GG 3 1 1 * P 2 * P 3 * Ui * Ui * e + GG 3 1 2 * P 1 * Ui * Ui + GG 3 1 2 * P 2 * P 4 * Ui * Ui * e + GG 3 2 0 * P 1 * P 4 * Ui * Ui * e + GG 3 2 0 * P 2 * Ui * Ui + GG 3 2 2 * P 3 * Ui * Ui + GG 3 2 2 * P 4 * P 4 * Ui * Ui * e + GG 3 2 2 * P 5 * Ui * Ui + GG 3 3 0 * P 1 * P 5 * Ui * Ui * e + GG 3 3 1 * P 3 * P 5 * Ui * Ui * e - 2 * D 3 1 * P 4 * Q 2 * Ui * Ui * e - 2 * D 3 1 * Q 1 * Ui * Ui - 2 * D 3 2 * P 4 * Q 1 * Ui * Ui * e - 2 * D 3 2 * Q 2 * Ui * Ui - 2 * D 3 3 * P 5 * Q 0 * Ui * Ui * e - 2 * D 3 3 * P 5 * Ui * Ui * al - 2 * D 3 4 * G 3 1 * P 4 * Ui * Ui * e - 2 * D 3 4 * P 1 * Q 2 * Ui * Ui * e - 2 * D 3 4 * P 2 * Q 1 * Ui * Ui * e - 2 * D 3 5 * P 3 * Q 0 * Ui * Ui * e - 2 * D 3 5 * P 3 * Ui * Ui * al - 2 * G 3 0 * P 3 * P 5 * Ui * Ui * e - 2 * G 3 1 * P 1 * Ui * Ui - 2 * G 3 1 * P 2 * P 4 * Ui * Ui * e - 2 * G 3 2 * P 1 * P 4 * Ui * Ui * e - 2 * G 3 2 * P 2 * Ui * Ui - D 3 1 * G 1 1 * P 4 * Ui * Ui * e - D 3 1 * G 1 2 * P 5 * Ui * Ui * e - D 3 1 * G 3 0 * Ui * Ui - D 3 1 * P 5 * Q 1 * Ui * Ui * al * e - D 3 2 * G 1 1 * Ui * Ui - D 3 2 * G 2 0 * P 3 * Ui * Ui * e - D 3 2 * G 3 0 * P 4 * Ui * Ui * e - D 3 2 * P 3 * Q 2 * Ui * Ui * al * e - D 3 3 * G 2 0 * P 2 * Ui * Ui * e - D 3 3 * G 2 2 * P 5 * Ui * Ui * e - D 3 3 * G 3 1 * Ui * Ui - D 3 3 * P 2 * Q 2 * Ui * Ui * al * e - D 3 3 * P 5 * Q 3 * Ui * Ui * al * e - D 3 3 * P 5 * Q 5 * Ui * Ui * al * e - D 3 3 * P 5 * Ui * Ui * al * al - D 3 4 * G 1 1 * P 1 * Ui * Ui * e - D 3 4 * G 3 0 * P 2 * Ui * Ui * e - D 3 5 * G 1 2 * P 1 * Ui * Ui * e - D 3 5 * G 2 2 * P 3 * Ui * Ui * e - D 3 5 * G 3 1 * Ui * Ui - D 3 5 * P 1 * Q 1 * Ui * Ui * al * e - D 3 5 * P 3 * Q 3 * Ui * Ui * al * e - D 3 5 * P 3 * Q 5 * Ui * Ui * al * e - D 3 5 * P 3 * Ui * Ui * al * al - G 3 1 * P 1 * P 5 * Ui * Ui * al * e - G 3 2 * P 2 * P 3 * Ui * Ui * al * e - G 3 3 * P 3 * P 5 * Ui * Ui * al * e - G 3 5 * P 3 * P 5 * Ui * Ui * al * e - GG 3 1 1 * P 1 * P 4 * Ui * Ui * e - GG 3 1 1 * P 2 * Ui * Ui - GG 3 1 2 * P 1 * P 5 * Ui * Ui * e - GG 3 2 0 * P 2 * P 3 * Ui * Ui * e - GG 3 2 2 * P 3 * P 5 * Ui * Ui * e - GG 3 3 0 * P 1 * Ui * Ui - GG 3 3 0 * P 2 * P 4 * Ui * Ui * e - GG 3 3 1 * P 3 * Ui * Ui - GG 3 3 1 * P 4 * P 4 * Ui * Ui * e - GG 3 3 1 * P 5 * Ui * Ui) * c.he
  · fr_calc dfu using (0 : R) * c.he

@[frame_ein]
theorem dfu_v02 [c : CtU U Ui e] :
    dfu JJ AJ 0 2 0 0 = 0 ∧
    dfu JJ AJ 0 2 0 1 = 2 * G 0 1 * U1 * Ui * Ui * Ui * e + D 0 1 * Ui * Ui * al1 * e + P 1 * Ui * Ui * al2 * e - 2 * P 1 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 1 * Ui * Ui * e ∧
    dfu JJ AJ 0 2 0 2 = 2 * G 0 3 * U1 * Ui * Ui * Ui * e + 2 * U1 * Ui * Ui * Ui * al1 + D 0 3 * Ui * Ui * al1 * e + P 3 * Ui * Ui * al2 * e - 2 * P 3 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 3 * Ui * Ui * e - Ui * Ui * al2 ∧
    dfu JJ AJ 0 2 0 3 = 2 * G 0 4 * U1 * Ui * Ui * Ui * e + D 0 4 * Ui * Ui * al1 * e + P 4 * Ui * Ui * al2 * e - 2 * P 4 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 4 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (D 0 0 * G 0 1 * Ui * Ui + D 0 1 * G 0 3 * Ui * Ui + D 0 2 * G 0 4 * Ui * Ui + GG 0 0 1 * P 0 * Ui * Ui + GG 0 0 3 * P 1 * Ui * Ui + GG 0 0 4 * P 2 * Ui * Ui - 2 * G 0 1 * P 0 * U1 * Ui * Ui * Ui - 2 * G 0 3 * P 1 * U1 * Ui * Ui * Ui - 2 * G 0 4 * P 2 * U1 * Ui * Ui * Ui) * c.he
  · fr_calc dfu using (D 0 1 * G 0 1 * Ui * Ui + D 0 3 * G 0 3 * Ui * Ui + D 0 4 * G 0 4 * Ui * Ui + GG 0 0 1 * P 1 * Ui * Ui + GG 0 0 3 * P 3 * Ui * Ui + GG 0 0 4 * P 4 * Ui * Ui - 2 * G 0 1 * P 1 * U1 * Ui * Ui * Ui - 2 * G 0 3 * P 3 * U1 * Ui * Ui * Ui - 2 * G 0 4 * P 4 * U1 * Ui * Ui * Ui) * c.he
  · fr_calc dfu using (D 0 2 * G 0 1 * Ui * Ui + D 0 4 * G 0 3 * Ui * Ui + D 0 5 * G 0 4 * Ui * Ui + GG 0 0 1 * P 2 * Ui * Ui + GG 0 0 3 * P 4 * Ui * Ui + GG 0 0 4 * P 5 * Ui * Ui - 2 * G 0 1 * P 2 * U1 * Ui * Ui * Ui - 2 * G 0 3 * P 4 * U1 * Ui * Ui * Ui - 2 * G 0 4 * P 5 * U1 * Ui * Ui * Ui) * c.he

@[frame_ein]
theorem dfu_v12 [c : CtU U Ui e] :
    dfu JJ AJ 1 2 1 0 = GG 1 0 1 * Ui * Ui * e - D 1 1 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 1 2 1 1 = 0 ∧
    dfu JJ AJ 1 2 1 2 = 2 * D 1 4 * Ui * Ui * al * e + 2 * G 1 4 * Ui * Ui * e + D 1 4 * Ui * Ui * al * al * e + GG 1 1 3 * Ui * Ui * e - G 1 4 * Ui * Ui * al * e - GG 1 2 1 * Ui * Ui * e ∧
    dfu JJ AJ 1 2 1 3 = 2 * D 1 0 * Ui * Ui * al * e + 2 * D 1 5 * Ui * Ui * al * e + D 1 0 * Ui * Ui * al * al * e + D 1 5 * Ui * Ui * al * al * e + GG 1 1 4 * Ui * Ui * e - 2 * G 1 3 * Ui * Ui * e - G 1 0 * Ui * Ui * al * e - G 1 5 * Ui * Ui * al * e - GG 1 3 1 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 1 0 * G 0 1 * Ui * Ui - D 1 1 * G 0 3 * Ui * Ui - D 1 2 * G 0 4 * Ui * Ui - GG 1 0 1 * P 0 * Ui * Ui - GG 1 0 3 * P 1 * Ui * Ui - GG 1 0 4 * P 2 * Ui * Ui) * c.he
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (2 * D 1 0 * P 3 * Q 4 * Ui * Ui * e + 2 * D 1 1 * G 2 1 * P 1 * Ui * Ui * e + 2 * D 1 1 * P 1 * Q 4 * Ui * Ui * al * e + 2 * D 1 1 * P 2 * Q 3 * Ui * Ui * e + 2 * D 1 1 * P 2 * Ui * Ui * al + 2 * D 1 1 * P 4 * Q 1 * Ui * Ui * e + 2 * D 1 2 * P 1 * Q 3 * Ui * Ui * e + 2 * D 1 2 * P 1 * Ui * Ui * al + 2 * D 1 2 * Q 1 * Ui * Ui + 2 * D 1 3 * P 0 * Q 4 * Ui * Ui * e + 2 * D 1 4 * P 1 * Q 1 * Ui * Ui * e + 2 * D 1 4 * Q 3 * Ui * Ui + 2 * G 1 1 * P 1 * P 4 * Ui * Ui * e + 2 * G 1 1 * P 2 * Ui * Ui + 2 * G 1 3 * P 1 * P 2 * Ui * Ui * e + 2 * G 1 3 * P 4 * Ui * Ui + 2 * G 1 4 * P 0 * P 3 * Ui * Ui * e + D 1 0 * G 1 3 * P 3 * Ui * Ui * e + D 1 0 * G 1 4 * P 4 * Ui * Ui * e + D 1 0 * G 2 1 * Ui * Ui + D 1 0 * Q 4 * Ui * Ui * al + D 1 1 * G 2 4 * P 4 * Ui * Ui * e + D 1 1 * G 3 1 * P 2 * Ui * Ui * e + D 1 1 * P 2 * Q 0 * Ui * Ui * al * e + D 1 1 * P 2 * Q 5 * Ui * Ui * al * e + D 1 1 * P 2 * Ui * Ui * al * al + D 1 2 * G 2 4 * Ui * Ui + D 1 2 * G 3 1 * P 1 * Ui * Ui * e + D 1 2 * G 3 3 * P 3 * Ui * Ui * e + D 1 2 * P 1 * Q 0 * Ui * Ui * al * e + D 1 2 * P 1 * Q 5 * Ui * Ui * al * e + D 1 2 * P 1 * Ui * Ui * al * al + D 1 2 * P 3 * Q 1 * Ui * Ui * al * e + D 1 3 * G 1 3 * P 0 * Ui * Ui * e + D 1 3 * G 2 1 * Ui * Ui + D 1 3 * G 3 3 * P 2 * Ui * Ui * e + D 1 3 * P 2 * Q 1 * Ui * Ui * al * e + D 1 3 * Q 4 * Ui * Ui * al + D 1 4 * G 1 4 * P 0 * Ui * Ui * e + D 1 4 * G 2 4 * P 1 * Ui * Ui * e + D 1 4 * G 3 1 * Ui * Ui + D 1 4 * Q 0 * Ui * Ui * al + D 1 4 * Q 5 * Ui * Ui * al + G 1 0 * P 1 * P 2 * Ui * Ui * al * e + G 1 0 * P 4 * Ui * Ui * al + G 1 1 * P 2 * P 3 * Ui * Ui * al * e + G 1 4 * P 0 * Ui * Ui * al + G 1 4 * P 1 * P 1 * Ui * Ui * al * e + G 1 4 * P 3 * Ui * Ui * al + G 1 5 * P 1 * P 2 * Ui * Ui * al * e + G 1 5 * P 4 * Ui * Ui * al + GG 1 1 3 * P 0 * P 3 * Ui * Ui * e + GG 1 1 4 * P 0 * P 4 * Ui * Ui * e + GG 1 2 1 * P 0 * Ui * Ui + GG 1 2 1 * P 1 * P 1 * Ui * Ui * e + GG 1 2 1 * P 3 * Ui * Ui + GG 1 2 4 * P 1 * P 4 * Ui * Ui * e + GG 1 2 4 * P 2 * Ui * Ui + GG 1 3 1 * P 1 * P 2 * Ui * Ui * e + GG 1 3 1 * P 4 * Ui * Ui + GG 1 3 3 * P 2 * P 3 * Ui * Ui * e - 2 * D 1 0 * P 4 * Q 3 * Ui * Ui * e - 2 * D 1 0 * P 4 * Ui * Ui * al - 2 * D 1 0 * Q 4 * Ui * Ui - 2 * D 1 1 * G 1 3 * P 1 * Ui * Ui * e - 2 * D 1 2 * P 3 * Q 1 * Ui * Ui * e - 2 * D 1 3 * P 2 * Q 1 * Ui * Ui * e - 2 * D 1 3 * Q 4 * Ui * Ui - 2 * D 1 4 * P 0 * Q 3 * Ui * Ui * e - 2 * D 1 4 * P 0 * Ui * Ui * al - 2 * G 1 1 * P 2 * P 3 * Ui * Ui * e - 2 * G 1 3 * P 0 * P 4 * Ui * Ui * e - 2 * G 1 4 * P 0 * Ui * Ui - 2 * G 1 4 * P 1 * P 1 * Ui * Ui * e - 2 * G 1 4 * P 3 * Ui * Ui - 4 * D 1 1 * P 1 * Q 4 * Ui * Ui * e - D 1 0 * G 1 3 * Ui * Ui - D 1 0 * G 2 1 * P 3 * Ui * Ui * e - D 1 0 * G 3 1 * P 4 * Ui * Ui * e - D 1 0 * P 3 * Q 4 * Ui * Ui * al * e - D 1 0 * P 4 * Q 0 * Ui * Ui * al * e - D 1 0 * P 4 * Q 5 * Ui * Ui * al * e - D 1 0 * P 4 * Ui * Ui * al * al - D 1 1 * G 1 4 * P 2 * Ui * Ui * e - D 1 1 * G 3 3 * P 4 * Ui * Ui * e - D 1 1 * P 4 * Q 1 * Ui * Ui * al * e - D 1 2 * G 1 4 * P 1 * Ui * Ui * e - D 1 2 * G 2 4 * P 3 * Ui * Ui * e - D 1 2 * G 3 3 * Ui * Ui - D 1 2 * Q 1 * Ui * Ui * al - D 1 3 * G 1 3 * Ui * Ui - D 1 3 * G 2 1 * P 0 * Ui * Ui * e - D 1 3 * G 2 4 * P 2 * Ui * Ui * e - D 1 3 * P 0 * Q 4 * Ui * Ui * al * e - D 1 4 * G 1 4 * Ui * Ui - D 1 4 * G 3 1 * P 0 * Ui * Ui * e - D 1 4 * G 3 3 * P 1 * Ui * Ui * e - D 1 4 * P 0 * Q 0 * Ui * Ui * al * e - D 1 4 * P 0 * Q 5 * Ui * Ui * al * e - D 1 4 * P 0 * Ui * Ui * al * al - D 1 4 * P 1 * Q 1 * Ui * Ui * al * e - G 1 0 * P 0 * P 4 * Ui * Ui * al * e - G 1 1 * P 1 * P 4 * Ui * Ui * al * e - G 1 1 * P 2 * Ui * Ui * al - G 1 4 * P 0 * P 3 * Ui * Ui * al * e - G 1 5 * P 0 * P 4 * Ui * Ui * al * e - GG 1 1 3 * P 0 * Ui * Ui - GG 1 1 3 * P 1 * P 1 * Ui * Ui * e - GG 1 1 3 * P 3 * Ui * Ui - GG 1 1 4 * P 1 * P 2 * Ui * Ui * e - GG 1 1 4 * P 4 * Ui * Ui - GG 1 2 1 * P 0 * P 3 * Ui * Ui * e - GG 1 2 4 * P 2 * P 3 * Ui * Ui * e - GG 1 3 1 * P 0 * P 4 * Ui * Ui * e - GG 1 3 3 * P 1 * P 4 * Ui * Ui * e - GG 1 3 3 * P 2 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 1 0 * P 4 * Q 4 * Ui * Ui * e + 2 * D 1 0 * Q 3 * Ui * Ui + 2 * D 1 1 * P 5 * Q 1 * Ui * Ui * e + 2 * D 1 2 * G 3 1 * P 2 * Ui * Ui * e + 2 * D 1 2 * P 2 * Q 0 * Ui * Ui * al * e + 2 * D 1 2 * P 2 * Q 5 * Ui * Ui * al * e + 2 * D 1 2 * P 2 * Ui * Ui * al * al + 2 * D 1 4 * P 0 * Q 4 * Ui * Ui * e + 2 * D 1 5 * P 1 * Q 1 * Ui * Ui * e + 2 * D 1 5 * Q 3 * Ui * Ui + 2 * G 1 1 * P 1 * P 5 * Ui * Ui * e + 2 * G 1 3 * P 0 * Ui * Ui + 2 * G 1 3 * P 2 * P 2 * Ui * Ui * e + 2 * G 1 3 * P 5 * Ui * Ui + 2 * G 1 4 * P 0 * P 4 * Ui * Ui * e + 4 * D 1 2 * P 2 * Q 3 * Ui * Ui * e + 4 * D 1 2 * P 2 * Ui * Ui * al + D 1 0 * G 1 3 * P 4 * Ui * Ui * e + D 1 0 * G 1 4 * P 5 * Ui * Ui * e + D 1 0 * G 3 1 * Ui * Ui + D 1 0 * Q 0 * Ui * Ui * al + D 1 0 * Q 5 * Ui * Ui * al + D 1 1 * G 2 1 * P 2 * Ui * Ui * e + D 1 1 * G 2 4 * P 5 * Ui * Ui * e + D 1 1 * G 3 3 * Ui * Ui + D 1 1 * P 2 * Q 4 * Ui * Ui * al * e + D 1 1 * Q 1 * Ui * Ui * al + D 1 2 * G 2 1 * P 1 * Ui * Ui * e + D 1 2 * G 3 3 * P 4 * Ui * Ui * e + D 1 2 * P 1 * Q 4 * Ui * Ui * al * e + D 1 2 * P 4 * Q 1 * Ui * Ui * al * e + D 1 4 * G 1 3 * P 0 * Ui * Ui * e + D 1 4 * G 2 1 * Ui * Ui + D 1 4 * G 3 3 * P 2 * Ui * Ui * e + D 1 4 * P 2 * Q 1 * Ui * Ui * al * e + D 1 4 * Q 4 * Ui * Ui * al + D 1 5 * G 1 4 * P 0 * Ui * Ui * e + D 1 5 * G 2 4 * P 1 * Ui * Ui * e + D 1 5 * G 3 1 * Ui * Ui + D 1 5 * Q 0 * Ui * Ui * al + D 1 5 * Q 5 * Ui * Ui * al + G 1 0 * P 0 * Ui * Ui * al + G 1 0 * P 2 * P 2 * Ui * Ui * al * e + G 1 0 * P 5 * Ui * Ui * al + G 1 1 * P 1 * Ui * Ui * al + G 1 1 * P 2 * P 4 * Ui * Ui * al * e + G 1 4 * P 1 * P 2 * Ui * Ui * al * e + G 1 4 * P 4 * Ui * Ui * al + G 1 5 * P 0 * Ui * Ui * al + G 1 5 * P 2 * P 2 * Ui * Ui * al * e + G 1 5 * P 5 * Ui * Ui * al + GG 1 1 3 * P 0 * P 4 * Ui * Ui * e + GG 1 1 4 * P 0 * P 5 * Ui * Ui * e + GG 1 2 1 * P 1 * P 2 * Ui * Ui * e + GG 1 2 1 * P 4 * Ui * Ui + GG 1 2 4 * P 1 * P 5 * Ui * Ui * e + GG 1 3 1 * P 0 * Ui * Ui + GG 1 3 1 * P 2 * P 2 * Ui * Ui * e + GG 1 3 1 * P 5 * Ui * Ui + GG 1 3 3 * P 1 * Ui * Ui + GG 1 3 3 * P 2 * P 4 * Ui * Ui * e - 2 * D 1 0 * P 5 * Q 3 * Ui * Ui * e - 2 * D 1 0 * P 5 * Ui * Ui * al - 2 * D 1 1 * P 2 * Q 4 * Ui * Ui * e - 2 * D 1 1 * Q 1 * Ui * Ui - 2 * D 1 2 * G 1 4 * P 2 * Ui * Ui * e - 2 * D 1 2 * P 1 * Q 4 * Ui * Ui * e - 2 * D 1 2 * P 4 * Q 1 * Ui * Ui * e - 2 * D 1 4 * P 2 * Q 1 * Ui * Ui * e - 2 * D 1 4 * Q 4 * Ui * Ui - 2 * D 1 5 * P 0 * Q 3 * Ui * Ui * e - 2 * D 1 5 * P 0 * Ui * Ui * al - 2 * G 1 1 * P 1 * Ui * Ui - 2 * G 1 1 * P 2 * P 4 * Ui * Ui * e - 2 * G 1 3 * P 0 * P 5 * Ui * Ui * e - 2 * G 1 4 * P 1 * P 2 * Ui * Ui * e - 2 * G 1 4 * P 4 * Ui * Ui - D 1 0 * G 1 4 * Ui * Ui - D 1 0 * G 2 1 * P 4 * Ui * Ui * e - D 1 0 * G 3 1 * P 5 * Ui * Ui * e - D 1 0 * P 4 * Q 4 * Ui * Ui * al * e - D 1 0 * P 5 * Q 0 * Ui * Ui * al * e - D 1 0 * P 5 * Q 5 * Ui * Ui * al * e - D 1 0 * P 5 * Ui * Ui * al * al - D 1 1 * G 1 3 * P 2 * Ui * Ui * e - D 1 1 * G 2 4 * Ui * Ui - D 1 1 * G 3 3 * P 5 * Ui * Ui * e - D 1 1 * P 5 * Q 1 * Ui * Ui * al * e - D 1 2 * G 1 3 * P 1 * Ui * Ui * e - D 1 2 * G 2 4 * P 4 * Ui * Ui * e - D 1 4 * G 1 3 * Ui * Ui - D 1 4 * G 2 1 * P 0 * Ui * Ui * e - D 1 4 * G 2 4 * P 2 * Ui * Ui * e - D 1 4 * P 0 * Q 4 * Ui * Ui * al * e - D 1 5 * G 1 4 * Ui * Ui - D 1 5 * G 3 1 * P 0 * Ui * Ui * e - D 1 5 * G 3 3 * P 1 * Ui * Ui * e - D 1 5 * P 0 * Q 0 * Ui * Ui * al * e - D 1 5 * P 0 * Q 5 * Ui * Ui * al * e - D 1 5 * P 0 * Ui * Ui * al * al - D 1 5 * P 1 * Q 1 * Ui * Ui * al * e - G 1 0 * P 0 * P 5 * Ui * Ui * al * e - G 1 1 * P 1 * P 5 * Ui * Ui * al * e - G 1 4 * P 0 * P 4 * Ui * Ui * al * e - G 1 5 * P 0 * P 5 * Ui * Ui * al * e - GG 1 1 3 * P 1 * P 2 * Ui * Ui * e - GG 1 1 3 * P 4 * Ui * Ui - GG 1 1 4 * P 0 * Ui * Ui - GG 1 1 4 * P 2 * P 2 * Ui * Ui * e - GG 1 1 4 * P 5 * Ui * Ui - GG 1 2 1 * P 0 * P 4 * Ui * Ui * e - GG 1 2 4 * P 1 * Ui * Ui - GG 1 2 4 * P 2 * P 4 * Ui * Ui * e - GG 1 3 1 * P 0 * P 5 * Ui * Ui * e - GG 1 3 3 * P 1 * P 5 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dfu_v22 [c : CtU U Ui e] :
    dfu JJ AJ 2 2 2 0 = GG 2 0 3 * Ui * Ui * e - D 2 3 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 2 2 2 1 = G 2 4 * Ui * Ui * al * e + GG 2 2 1 * Ui * Ui * e - 2 * D 2 4 * Ui * Ui * al * e - 2 * G 2 4 * Ui * Ui * e - D 2 4 * Ui * Ui * al * al * e - GG 2 1 3 * Ui * Ui * e ∧
    dfu JJ AJ 2 2 2 2 = 0 ∧
    dfu JJ AJ 2 2 2 3 = 2 * D 2 1 * Ui * Ui * al * e + 2 * G 2 1 * Ui * Ui * e + D 2 1 * Ui * Ui * al * al * e + GG 2 2 4 * Ui * Ui * e - G 2 1 * Ui * Ui * al * e - GG 2 3 3 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 2 1 * G 0 1 * Ui * Ui - D 2 3 * G 0 3 * Ui * Ui - D 2 4 * G 0 4 * Ui * Ui - GG 2 0 1 * P 1 * Ui * Ui - GG 2 0 3 * P 3 * Ui * Ui - GG 2 0 4 * P 4 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 2 0 * P 4 * Q 3 * Ui * Ui * e + 2 * D 2 0 * P 4 * Ui * Ui * al + 2 * D 2 0 * Q 4 * Ui * Ui + 2 * D 2 1 * G 1 3 * P 1 * Ui * Ui * e + 2 * D 2 2 * P 3 * Q 1 * Ui * Ui * e + 2 * D 2 3 * P 2 * Q 1 * Ui * Ui * e + 2 * D 2 3 * Q 4 * Ui * Ui + 2 * D 2 4 * P 0 * Q 3 * Ui * Ui * e + 2 * D 2 4 * P 0 * Ui * Ui * al + 2 * G 2 1 * P 2 * P 3 * Ui * Ui * e + 2 * G 2 3 * P 0 * P 4 * Ui * Ui * e + 2 * G 2 4 * P 0 * Ui * Ui + 2 * G 2 4 * P 1 * P 1 * Ui * Ui * e + 2 * G 2 4 * P 3 * Ui * Ui + 4 * D 2 1 * P 1 * Q 4 * Ui * Ui * e + D 2 0 * G 1 3 * Ui * Ui + D 2 0 * G 2 1 * P 3 * Ui * Ui * e + D 2 0 * G 3 1 * P 4 * Ui * Ui * e + D 2 0 * P 3 * Q 4 * Ui * Ui * al * e + D 2 0 * P 4 * Q 0 * Ui * Ui * al * e + D 2 0 * P 4 * Q 5 * Ui * Ui * al * e + D 2 0 * P 4 * Ui * Ui * al * al + D 2 1 * G 1 4 * P 2 * Ui * Ui * e + D 2 1 * G 3 3 * P 4 * Ui * Ui * e + D 2 1 * P 4 * Q 1 * Ui * Ui * al * e + D 2 2 * G 1 4 * P 1 * Ui * Ui * e + D 2 2 * G 2 4 * P 3 * Ui * Ui * e + D 2 2 * G 3 3 * Ui * Ui + D 2 2 * Q 1 * Ui * Ui * al + D 2 3 * G 1 3 * Ui * Ui + D 2 3 * G 2 1 * P 0 * Ui * Ui * e + D 2 3 * G 2 4 * P 2 * Ui * Ui * e + D 2 3 * P 0 * Q 4 * Ui * Ui * al * e + D 2 4 * G 1 4 * Ui * Ui + D 2 4 * G 3 1 * P 0 * Ui * Ui * e + D 2 4 * G 3 3 * P 1 * Ui * Ui * e + D 2 4 * P 0 * Q 0 * Ui * Ui * al * e + D 2 4 * P 0 * Q 5 * Ui * Ui * al * e + D 2 4 * P 0 * Ui * Ui * al * al + D 2 4 * P 1 * Q 1 * Ui * Ui * al * e + G 2 0 * P 0 * P 4 * Ui * Ui * al * e + G 2 1 * P 1 * P 4 * Ui * Ui * al * e + G 2 1 * P 2 * Ui * Ui * al + G 2 4 * P 0 * P 3 * Ui * Ui * al * e + G 2 5 * P 0 * P 4 * Ui * Ui * al * e + GG 2 1 3 * P 0 * Ui * Ui + GG 2 1 3 * P 1 * P 1 * Ui * Ui * e + GG 2 1 3 * P 3 * Ui * Ui + GG 2 1 4 * P 1 * P 2 * Ui * Ui * e + GG 2 1 4 * P 4 * Ui * Ui + GG 2 2 1 * P 0 * P 3 * Ui * Ui * e + GG 2 2 4 * P 2 * P 3 * Ui * Ui * e + GG 2 3 1 * P 0 * P 4 * Ui * Ui * e + GG 2 3 3 * P 1 * P 4 * Ui * Ui * e + GG 2 3 3 * P 2 * Ui * Ui - 2 * D 2 0 * P 3 * Q 4 * Ui * Ui * e - 2 * D 2 1 * G 2 1 * P 1 * Ui * Ui * e - 2 * D 2 1 * P 1 * Q 4 * Ui * Ui * al * e - 2 * D 2 1 * P 2 * Q 3 * Ui * Ui * e - 2 * D 2 1 * P 2 * Ui * Ui * al - 2 * D 2 1 * P 4 * Q 1 * Ui * Ui * e - 2 * D 2 2 * P 1 * Q 3 * Ui * Ui * e - 2 * D 2 2 * P 1 * Ui * Ui * al - 2 * D 2 2 * Q 1 * Ui * Ui - 2 * D 2 3 * P 0 * Q 4 * Ui * Ui * e - 2 * D 2 4 * P 1 * Q 1 * Ui * Ui * e - 2 * D 2 4 * Q 3 * Ui * Ui - 2 * G 2 1 * P 1 * P 4 * Ui * Ui * e - 2 * G 2 1 * P 2 * Ui * Ui - 2 * G 2 3 * P 1 * P 2 * Ui * Ui * e - 2 * G 2 3 * P 4 * Ui * Ui - 2 * G 2 4 * P 0 * P 3 * Ui * Ui * e - D 2 0 * G 1 3 * P 3 * Ui * Ui * e - D 2 0 * G 1 4 * P 4 * Ui * Ui * e - D 2 0 * G 2 1 * Ui * Ui - D 2 0 * Q 4 * Ui * Ui * al - D 2 1 * G 2 4 * P 4 * Ui * Ui * e - D 2 1 * G 3 1 * P 2 * Ui * Ui * e - D 2 1 * P 2 * Q 0 * Ui * Ui * al * e - D 2 1 * P 2 * Q 5 * Ui * Ui * al * e - D 2 1 * P 2 * Ui * Ui * al * al - D 2 2 * G 2 4 * Ui * Ui - D 2 2 * G 3 1 * P 1 * Ui * Ui * e - D 2 2 * G 3 3 * P 3 * Ui * Ui * e - D 2 2 * P 1 * Q 0 * Ui * Ui * al * e - D 2 2 * P 1 * Q 5 * Ui * Ui * al * e - D 2 2 * P 1 * Ui * Ui * al * al - D 2 2 * P 3 * Q 1 * Ui * Ui * al * e - D 2 3 * G 1 3 * P 0 * Ui * Ui * e - D 2 3 * G 2 1 * Ui * Ui - D 2 3 * G 3 3 * P 2 * Ui * Ui * e - D 2 3 * P 2 * Q 1 * Ui * Ui * al * e - D 2 3 * Q 4 * Ui * Ui * al - D 2 4 * G 1 4 * P 0 * Ui * Ui * e - D 2 4 * G 2 4 * P 1 * Ui * Ui * e - D 2 4 * G 3 1 * Ui * Ui - D 2 4 * Q 0 * Ui * Ui * al - D 2 4 * Q 5 * Ui * Ui * al - G 2 0 * P 1 * P 2 * Ui * Ui * al * e - G 2 0 * P 4 * Ui * Ui * al - G 2 1 * P 2 * P 3 * Ui * Ui * al * e - G 2 4 * P 0 * Ui * Ui * al - G 2 4 * P 1 * P 1 * Ui * Ui * al * e - G 2 4 * P 3 * Ui * Ui * al - G 2 5 * P 1 * P 2 * Ui * Ui * al * e - G 2 5 * P 4 * Ui * Ui * al - GG 2 1 3 * P 0 * P 3 * Ui * Ui * e - GG 2 1 4 * P 0 * P 4 * Ui * Ui * e - GG 2 2 1 * P 0 * Ui * Ui - GG 2 2 1 * P 1 * P 1 * Ui * Ui * e - GG 2 2 1 * P 3 * Ui * Ui - GG 2 2 4 * P 1 * P 4 * Ui * Ui * e - GG 2 2 4 * P 2 * Ui * Ui - GG 2 3 1 * P 1 * P 2 * Ui * Ui * e - GG 2 3 1 * P 4 * Ui * Ui - GG 2 3 3 * P 2 * P 3 * Ui * Ui * e) * c.he
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (2 * D 2 1 * P 4 * Q 4 * Ui * Ui * e + 2 * D 2 1 * Q 3 * Ui * Ui + 2 * D 2 2 * P 4 * Q 3 * Ui * Ui * e + 2 * D 2 2 * P 4 * Ui * Ui * al + 2 * D 2 2 * Q 4 * Ui * Ui + 2 * D 2 3 * P 5 * Q 1 * Ui * Ui * e + 2 * D 2 4 * G 3 3 * P 4 * Ui * Ui * e + 2 * D 2 4 * P 1 * Q 4 * Ui * Ui * e + 2 * D 2 4 * P 2 * Q 3 * Ui * Ui * e + 2 * D 2 4 * P 2 * Ui * Ui * al + 2 * D 2 4 * P 4 * Q 1 * Ui * Ui * al * e + 2 * D 2 5 * P 3 * Q 1 * Ui * Ui * e + 2 * G 2 1 * P 3 * P 5 * Ui * Ui * e + 2 * G 2 3 * P 1 * Ui * Ui + 2 * G 2 3 * P 2 * P 4 * Ui * Ui * e + 2 * G 2 4 * P 1 * P 4 * Ui * Ui * e + 2 * G 2 4 * P 2 * Ui * Ui + D 2 1 * G 1 3 * P 4 * Ui * Ui * e + D 2 1 * G 1 4 * P 5 * Ui * Ui * e + D 2 1 * G 3 1 * Ui * Ui + D 2 1 * Q 0 * Ui * Ui * al + D 2 1 * Q 5 * Ui * Ui * al + D 2 2 * G 1 3 * Ui * Ui + D 2 2 * G 2 1 * P 3 * Ui * Ui * e + D 2 2 * G 3 1 * P 4 * Ui * Ui * e + D 2 2 * P 3 * Q 4 * Ui * Ui * al * e + D 2 2 * P 4 * Q 0 * Ui * Ui * al * e + D 2 2 * P 4 * Q 5 * Ui * Ui * al * e + D 2 2 * P 4 * Ui * Ui * al * al + D 2 3 * G 2 1 * P 2 * Ui * Ui * e + D 2 3 * G 2 4 * P 5 * Ui * Ui * e + D 2 3 * G 3 3 * Ui * Ui + D 2 3 * P 2 * Q 4 * Ui * Ui * al * e + D 2 3 * Q 1 * Ui * Ui * al + D 2 4 * G 1 3 * P 1 * Ui * Ui * e + D 2 4 * G 3 1 * P 2 * Ui * Ui * e + D 2 4 * P 2 * Q 0 * Ui * Ui * al * e + D 2 4 * P 2 * Q 5 * Ui * Ui * al * e + D 2 4 * P 2 * Ui * Ui * al * al + D 2 5 * G 1 4 * P 1 * Ui * Ui * e + D 2 5 * G 2 4 * P 3 * Ui * Ui * e + D 2 5 * G 3 3 * Ui * Ui + D 2 5 * Q 1 * Ui * Ui * al + G 2 0 * P 1 * Ui * Ui * al + G 2 0 * P 2 * P 4 * Ui * Ui * al * e + G 2 1 * P 3 * Ui * Ui * al + G 2 1 * P 4 * P 4 * Ui * Ui * al * e + G 2 1 * P 5 * Ui * Ui * al + G 2 4 * P 2 * P 3 * Ui * Ui * al * e + G 2 5 * P 1 * Ui * Ui * al + G 2 5 * P 2 * P 4 * Ui * Ui * al * e + GG 2 1 3 * P 1 * P 4 * Ui * Ui * e + GG 2 1 3 * P 2 * Ui * Ui + GG 2 1 4 * P 1 * P 5 * Ui * Ui * e + GG 2 2 1 * P 2 * P 3 * Ui * Ui * e + GG 2 2 4 * P 3 * P 5 * Ui * Ui * e + GG 2 3 1 * P 1 * Ui * Ui + GG 2 3 1 * P 2 * P 4 * Ui * Ui * e + GG 2 3 3 * P 3 * Ui * Ui + GG 2 3 3 * P 4 * P 4 * Ui * Ui * e + GG 2 3 3 * P 5 * Ui * Ui - 2 * D 2 1 * P 5 * Q 3 * Ui * Ui * e - 2 * D 2 1 * P 5 * Ui * Ui * al - 2 * D 2 2 * P 3 * Q 4 * Ui * Ui * e - 2 * D 2 3 * P 2 * Q 4 * Ui * Ui * e - 2 * D 2 3 * Q 1 * Ui * Ui - 2 * D 2 4 * G 2 4 * P 4 * Ui * Ui * e - 2 * D 2 5 * P 1 * Q 3 * Ui * Ui * e - 2 * D 2 5 * P 1 * Ui * Ui * al - 2 * D 2 5 * Q 1 * Ui * Ui - 2 * G 2 1 * P 3 * Ui * Ui - 2 * G 2 1 * P 4 * P 4 * Ui * Ui * e - 2 * G 2 1 * P 5 * Ui * Ui - 2 * G 2 3 * P 1 * P 5 * Ui * Ui * e - 2 * G 2 4 * P 2 * P 3 * Ui * Ui * e - 4 * D 2 4 * P 4 * Q 1 * Ui * Ui * e - D 2 1 * G 1 4 * Ui * Ui - D 2 1 * G 2 1 * P 4 * Ui * Ui * e - D 2 1 * G 3 1 * P 5 * Ui * Ui * e - D 2 1 * P 4 * Q 4 * Ui * Ui * al * e - D 2 1 * P 5 * Q 0 * Ui * Ui * al * e - D 2 1 * P 5 * Q 5 * Ui * Ui * al * e - D 2 1 * P 5 * Ui * Ui * al * al - D 2 2 * G 1 3 * P 3 * Ui * Ui * e - D 2 2 * G 1 4 * P 4 * Ui * Ui * e - D 2 2 * G 2 1 * Ui * Ui - D 2 2 * Q 4 * Ui * Ui * al - D 2 3 * G 1 3 * P 2 * Ui * Ui * e - D 2 3 * G 2 4 * Ui * Ui - D 2 3 * G 3 3 * P 5 * Ui * Ui * e - D 2 3 * P 5 * Q 1 * Ui * Ui * al * e - D 2 4 * G 1 4 * P 2 * Ui * Ui * e - D 2 4 * G 2 1 * P 1 * Ui * Ui * e - D 2 4 * P 1 * Q 4 * Ui * Ui * al * e - D 2 5 * G 2 4 * Ui * Ui - D 2 5 * G 3 1 * P 1 * Ui * Ui * e - D 2 5 * G 3 3 * P 3 * Ui * Ui * e - D 2 5 * P 1 * Q 0 * Ui * Ui * al * e - D 2 5 * P 1 * Q 5 * Ui * Ui * al * e - D 2 5 * P 1 * Ui * Ui * al * al - D 2 5 * P 3 * Q 1 * Ui * Ui * al * e - G 2 0 * P 1 * P 5 * Ui * Ui * al * e - G 2 1 * P 3 * P 5 * Ui * Ui * al * e - G 2 4 * P 1 * P 4 * Ui * Ui * al * e - G 2 4 * P 2 * Ui * Ui * al - G 2 5 * P 1 * P 5 * Ui * Ui * al * e - GG 2 1 3 * P 2 * P 3 * Ui * Ui * e - GG 2 1 4 * P 1 * Ui * Ui - GG 2 1 4 * P 2 * P 4 * Ui * Ui * e - GG 2 2 1 * P 1 * P 4 * Ui * Ui * e - GG 2 2 1 * P 2 * Ui * Ui - GG 2 2 4 * P 3 * Ui * Ui - GG 2 2 4 * P 4 * P 4 * Ui * Ui * e - GG 2 2 4 * P 5 * Ui * Ui - GG 2 3 1 * P 1 * P 5 * Ui * Ui * e - GG 2 3 3 * P 3 * P 5 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dfu_v32 [c : CtU U Ui e] :
    dfu JJ AJ 3 2 3 0 = GG 3 0 4 * Ui * Ui * e - D 3 4 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 3 2 3 1 = 2 * G 3 3 * Ui * Ui * e + G 3 0 * Ui * Ui * al * e + G 3 5 * Ui * Ui * al * e + GG 3 3 1 * Ui * Ui * e - 2 * D 3 0 * Ui * Ui * al * e - 2 * D 3 5 * Ui * Ui * al * e - D 3 0 * Ui * Ui * al * al * e - D 3 5 * Ui * Ui * al * al * e - GG 3 1 4 * Ui * Ui * e ∧
    dfu JJ AJ 3 2 3 2 = G 3 1 * Ui * Ui * al * e + GG 3 3 3 * Ui * Ui * e - 2 * D 3 1 * Ui * Ui * al * e - 2 * G 3 1 * Ui * Ui * e - D 3 1 * Ui * Ui * al * al * e - GG 3 2 4 * Ui * Ui * e ∧
    dfu JJ AJ 3 2 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 3 2 * G 0 1 * Ui * Ui - D 3 4 * G 0 3 * Ui * Ui - D 3 5 * G 0 4 * Ui * Ui - GG 3 0 1 * P 2 * Ui * Ui - GG 3 0 3 * P 4 * Ui * Ui - GG 3 0 4 * P 5 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 3 0 * P 5 * Q 3 * Ui * Ui * e + 2 * D 3 0 * P 5 * Ui * Ui * al + 2 * D 3 1 * P 2 * Q 4 * Ui * Ui * e + 2 * D 3 1 * Q 1 * Ui * Ui + 2 * D 3 2 * G 1 4 * P 2 * Ui * Ui * e + 2 * D 3 2 * P 1 * Q 4 * Ui * Ui * e + 2 * D 3 2 * P 4 * Q 1 * Ui * Ui * e + 2 * D 3 4 * P 2 * Q 1 * Ui * Ui * e + 2 * D 3 4 * Q 4 * Ui * Ui + 2 * D 3 5 * P 0 * Q 3 * Ui * Ui * e + 2 * D 3 5 * P 0 * Ui * Ui * al + 2 * G 3 1 * P 1 * Ui * Ui + 2 * G 3 1 * P 2 * P 4 * Ui * Ui * e + 2 * G 3 3 * P 0 * P 5 * Ui * Ui * e + 2 * G 3 4 * P 1 * P 2 * Ui * Ui * e + 2 * G 3 4 * P 4 * Ui * Ui + D 3 0 * G 1 4 * Ui * Ui + D 3 0 * G 2 1 * P 4 * Ui * Ui * e + D 3 0 * G 3 1 * P 5 * Ui * Ui * e + D 3 0 * P 4 * Q 4 * Ui * Ui * al * e + D 3 0 * P 5 * Q 0 * Ui * Ui * al * e + D 3 0 * P 5 * Q 5 * Ui * Ui * al * e + D 3 0 * P 5 * Ui * Ui * al * al + D 3 1 * G 1 3 * P 2 * Ui * Ui * e + D 3 1 * G 2 4 * Ui * Ui + D 3 1 * G 3 3 * P 5 * Ui * Ui * e + D 3 1 * P 5 * Q 1 * Ui * Ui * al * e + D 3 2 * G 1 3 * P 1 * Ui * Ui * e + D 3 2 * G 2 4 * P 4 * Ui * Ui * e + D 3 4 * G 1 3 * Ui * Ui + D 3 4 * G 2 1 * P 0 * Ui * Ui * e + D 3 4 * G 2 4 * P 2 * Ui * Ui * e + D 3 4 * P 0 * Q 4 * Ui * Ui * al * e + D 3 5 * G 1 4 * Ui * Ui + D 3 5 * G 3 1 * P 0 * Ui * Ui * e + D 3 5 * G 3 3 * P 1 * Ui * Ui * e + D 3 5 * P 0 * Q 0 * Ui * Ui * al * e + D 3 5 * P 0 * Q 5 * Ui * Ui * al * e + D 3 5 * P 0 * Ui * Ui * al * al + D 3 5 * P 1 * Q 1 * Ui * Ui * al * e + G 3 0 * P 0 * P 5 * Ui * Ui * al * e + G 3 1 * P 1 * P 5 * Ui * Ui * al * e + G 3 4 * P 0 * P 4 * Ui * Ui * al * e + G 3 5 * P 0 * P 5 * Ui * Ui * al * e + GG 3 1 3 * P 1 * P 2 * Ui * Ui * e + GG 3 1 3 * P 4 * Ui * Ui + GG 3 1 4 * P 0 * Ui * Ui + GG 3 1 4 * P 2 * P 2 * Ui * Ui * e + GG 3 1 4 * P 5 * Ui * Ui + GG 3 2 1 * P 0 * P 4 * Ui * Ui * e + GG 3 2 4 * P 1 * Ui * Ui + GG 3 2 4 * P 2 * P 4 * Ui * Ui * e + GG 3 3 1 * P 0 * P 5 * Ui * Ui * e + GG 3 3 3 * P 1 * P 5 * Ui * Ui * e - 2 * D 3 0 * P 4 * Q 4 * Ui * Ui * e - 2 * D 3 0 * Q 3 * Ui * Ui - 2 * D 3 1 * P 5 * Q 1 * Ui * Ui * e - 2 * D 3 2 * G 3 1 * P 2 * Ui * Ui * e - 2 * D 3 2 * P 2 * Q 0 * Ui * Ui * al * e - 2 * D 3 2 * P 2 * Q 5 * Ui * Ui * al * e - 2 * D 3 2 * P 2 * Ui * Ui * al * al - 2 * D 3 4 * P 0 * Q 4 * Ui * Ui * e - 2 * D 3 5 * P 1 * Q 1 * Ui * Ui * e - 2 * D 3 5 * Q 3 * Ui * Ui - 2 * G 3 1 * P 1 * P 5 * Ui * Ui * e - 2 * G 3 3 * P 0 * Ui * Ui - 2 * G 3 3 * P 2 * P 2 * Ui * Ui * e - 2 * G 3 3 * P 5 * Ui * Ui - 2 * G 3 4 * P 0 * P 4 * Ui * Ui * e - 4 * D 3 2 * P 2 * Q 3 * Ui * Ui * e - 4 * D 3 2 * P 2 * Ui * Ui * al - D 3 0 * G 1 3 * P 4 * Ui * Ui * e - D 3 0 * G 1 4 * P 5 * Ui * Ui * e - D 3 0 * G 3 1 * Ui * Ui - D 3 0 * Q 0 * Ui * Ui * al - D 3 0 * Q 5 * Ui * Ui * al - D 3 1 * G 2 1 * P 2 * Ui * Ui * e - D 3 1 * G 2 4 * P 5 * Ui * Ui * e - D 3 1 * G 3 3 * Ui * Ui - D 3 1 * P 2 * Q 4 * Ui * Ui * al * e - D 3 1 * Q 1 * Ui * Ui * al - D 3 2 * G 2 1 * P 1 * Ui * Ui * e - D 3 2 * G 3 3 * P 4 * Ui * Ui * e - D 3 2 * P 1 * Q 4 * Ui * Ui * al * e - D 3 2 * P 4 * Q 1 * Ui * Ui * al * e - D 3 4 * G 1 3 * P 0 * Ui * Ui * e - D 3 4 * G 2 1 * Ui * Ui - D 3 4 * G 3 3 * P 2 * Ui * Ui * e - D 3 4 * P 2 * Q 1 * Ui * Ui * al * e - D 3 4 * Q 4 * Ui * Ui * al - D 3 5 * G 1 4 * P 0 * Ui * Ui * e - D 3 5 * G 2 4 * P 1 * Ui * Ui * e - D 3 5 * G 3 1 * Ui * Ui - D 3 5 * Q 0 * Ui * Ui * al - D 3 5 * Q 5 * Ui * Ui * al - G 3 0 * P 0 * Ui * Ui * al - G 3 0 * P 2 * P 2 * Ui * Ui * al * e - G 3 0 * P 5 * Ui * Ui * al - G 3 1 * P 1 * Ui * Ui * al - G 3 1 * P 2 * P 4 * Ui * Ui * al * e - G 3 4 * P 1 * P 2 * Ui * Ui * al * e - G 3 4 * P 4 * Ui * Ui * al - G 3 5 * P 0 * Ui * Ui * al - G 3 5 * P 2 * P 2 * Ui * Ui * al * e - G 3 5 * P 5 * Ui * Ui * al - GG 3 1 3 * P 0 * P 4 * Ui * Ui * e - GG 3 1 4 * P 0 * P 5 * Ui * Ui * e - GG 3 2 1 * P 1 * P 2 * Ui * Ui * e - GG 3 2 1 * P 4 * Ui * Ui - GG 3 2 4 * P 1 * P 5 * Ui * Ui * e - GG 3 3 1 * P 0 * Ui * Ui - GG 3 3 1 * P 2 * P 2 * Ui * Ui * e - GG 3 3 1 * P 5 * Ui * Ui - GG 3 3 3 * P 1 * Ui * Ui - GG 3 3 3 * P 2 * P 4 * Ui * Ui * e) * c.he
  · fr_calc dfu using (2 * D 3 1 * P 5 * Q 3 * Ui * Ui * e + 2 * D 3 1 * P 5 * Ui * Ui * al + 2 * D 3 2 * P 3 * Q 4 * Ui * Ui * e + 2 * D 3 3 * P 2 * Q 4 * Ui * Ui * e + 2 * D 3 3 * Q 1 * Ui * Ui + 2 * D 3 4 * G 2 4 * P 4 * Ui * Ui * e + 2 * D 3 5 * P 1 * Q 3 * Ui * Ui * e + 2 * D 3 5 * P 1 * Ui * Ui * al + 2 * D 3 5 * Q 1 * Ui * Ui + 2 * G 3 1 * P 3 * Ui * Ui + 2 * G 3 1 * P 4 * P 4 * Ui * Ui * e + 2 * G 3 1 * P 5 * Ui * Ui + 2 * G 3 3 * P 1 * P 5 * Ui * Ui * e + 2 * G 3 4 * P 2 * P 3 * Ui * Ui * e + 4 * D 3 4 * P 4 * Q 1 * Ui * Ui * e + D 3 1 * G 1 4 * Ui * Ui + D 3 1 * G 2 1 * P 4 * Ui * Ui * e + D 3 1 * G 3 1 * P 5 * Ui * Ui * e + D 3 1 * P 4 * Q 4 * Ui * Ui * al * e + D 3 1 * P 5 * Q 0 * Ui * Ui * al * e + D 3 1 * P 5 * Q 5 * Ui * Ui * al * e + D 3 1 * P 5 * Ui * Ui * al * al + D 3 2 * G 1 3 * P 3 * Ui * Ui * e + D 3 2 * G 1 4 * P 4 * Ui * Ui * e + D 3 2 * G 2 1 * Ui * Ui + D 3 2 * Q 4 * Ui * Ui * al + D 3 3 * G 1 3 * P 2 * Ui * Ui * e + D 3 3 * G 2 4 * Ui * Ui + D 3 3 * G 3 3 * P 5 * Ui * Ui * e + D 3 3 * P 5 * Q 1 * Ui * Ui * al * e + D 3 4 * G 1 4 * P 2 * Ui * Ui * e + D 3 4 * G 2 1 * P 1 * Ui * Ui * e + D 3 4 * P 1 * Q 4 * Ui * Ui * al * e + D 3 5 * G 2 4 * Ui * Ui + D 3 5 * G 3 1 * P 1 * Ui * Ui * e + D 3 5 * G 3 3 * P 3 * Ui * Ui * e + D 3 5 * P 1 * Q 0 * Ui * Ui * al * e + D 3 5 * P 1 * Q 5 * Ui * Ui * al * e + D 3 5 * P 1 * Ui * Ui * al * al + D 3 5 * P 3 * Q 1 * Ui * Ui * al * e + G 3 0 * P 1 * P 5 * Ui * Ui * al * e + G 3 1 * P 3 * P 5 * Ui * Ui * al * e + G 3 4 * P 1 * P 4 * Ui * Ui * al * e + G 3 4 * P 2 * Ui * Ui * al + G 3 5 * P 1 * P 5 * Ui * Ui * al * e + GG 3 1 3 * P 2 * P 3 * Ui * Ui * e + GG 3 1 4 * P 1 * Ui * Ui + GG 3 1 4 * P 2 * P 4 * Ui * Ui * e + GG 3 2 1 * P 1 * P 4 * Ui * Ui * e + GG 3 2 1 * P 2 * Ui * Ui + GG 3 2 4 * P 3 * Ui * Ui + GG 3 2 4 * P 4 * P 4 * Ui * Ui * e + GG 3 2 4 * P 5 * Ui * Ui + GG 3 3 1 * P 1 * P 5 * Ui * Ui * e + GG 3 3 3 * P 3 * P 5 * Ui * Ui * e - 2 * D 3 1 * P 4 * Q 4 * Ui * Ui * e - 2 * D 3 1 * Q 3 * Ui * Ui - 2 * D 3 2 * P 4 * Q 3 * Ui * Ui * e - 2 * D 3 2 * P 4 * Ui * Ui * al - 2 * D 3 2 * Q 4 * Ui * Ui - 2 * D 3 3 * P 5 * Q 1 * Ui * Ui * e - 2 * D 3 4 * G 3 3 * P 4 * Ui * Ui * e - 2 * D 3 4 * P 1 * Q 4 * Ui * Ui * e - 2 * D 3 4 * P 2 * Q 3 * Ui * Ui * e - 2 * D 3 4 * P 2 * Ui * Ui * al - 2 * D 3 4 * P 4 * Q 1 * Ui * Ui * al * e - 2 * D 3 5 * P 3 * Q 1 * Ui * Ui * e - 2 * G 3 1 * P 3 * P 5 * Ui * Ui * e - 2 * G 3 3 * P 1 * Ui * Ui - 2 * G 3 3 * P 2 * P 4 * Ui * Ui * e - 2 * G 3 4 * P 1 * P 4 * Ui * Ui * e - 2 * G 3 4 * P 2 * Ui * Ui - D 3 1 * G 1 3 * P 4 * Ui * Ui * e - D 3 1 * G 1 4 * P 5 * Ui * Ui * e - D 3 1 * G 3 1 * Ui * Ui - D 3 1 * Q 0 * Ui * Ui * al - D 3 1 * Q 5 * Ui * Ui * al - D 3 2 * G 1 3 * Ui * Ui - D 3 2 * G 2 1 * P 3 * Ui * Ui * e - D 3 2 * G 3 1 * P 4 * Ui * Ui * e - D 3 2 * P 3 * Q 4 * Ui * Ui * al * e - D 3 2 * P 4 * Q 0 * Ui * Ui * al * e - D 3 2 * P 4 * Q 5 * Ui * Ui * al * e - D 3 2 * P 4 * Ui * Ui * al * al - D 3 3 * G 2 1 * P 2 * Ui * Ui * e - D 3 3 * G 2 4 * P 5 * Ui * Ui * e - D 3 3 * G 3 3 * Ui * Ui - D 3 3 * P 2 * Q 4 * Ui * Ui * al * e - D 3 3 * Q 1 * Ui * Ui * al - D 3 4 * G 1 3 * P 1 * Ui * Ui * e - D 3 4 * G 3 1 * P 2 * Ui * Ui * e - D 3 4 * P 2 * Q 0 * Ui * Ui * al * e - D 3 4 * P 2 * Q 5 * Ui * Ui * al * e - D 3 4 * P 2 * Ui * Ui * al * al - D 3 5 * G 1 4 * P 1 * Ui * Ui * e - D 3 5 * G 2 4 * P 3 * Ui * Ui * e - D 3 5 * G 3 3 * Ui * Ui - D 3 5 * Q 1 * Ui * Ui * al - G 3 0 * P 1 * Ui * Ui * al - G 3 0 * P 2 * P 4 * Ui * Ui * al * e - G 3 1 * P 3 * Ui * Ui * al - G 3 1 * P 4 * P 4 * Ui * Ui * al * e - G 3 1 * P 5 * Ui * Ui * al - G 3 4 * P 2 * P 3 * Ui * Ui * al * e - G 3 5 * P 1 * Ui * Ui * al - G 3 5 * P 2 * P 4 * Ui * Ui * al * e - GG 3 1 3 * P 1 * P 4 * Ui * Ui * e - GG 3 1 3 * P 2 * Ui * Ui - GG 3 1 4 * P 1 * P 5 * Ui * Ui * e - GG 3 2 1 * P 2 * P 3 * Ui * Ui * e - GG 3 2 4 * P 3 * P 5 * Ui * Ui * e - GG 3 3 1 * P 1 * Ui * Ui - GG 3 3 1 * P 2 * P 4 * Ui * Ui * e - GG 3 3 3 * P 3 * Ui * Ui - GG 3 3 3 * P 4 * P 4 * Ui * Ui * e - GG 3 3 3 * P 5 * Ui * Ui) * c.he
  · fr_calc dfu using (0 : R) * c.he

@[frame_ein]
theorem dfu_v03 [c : CtU U Ui e] :
    dfu JJ AJ 0 3 0 0 = 0 ∧
    dfu JJ AJ 0 3 0 1 = 2 * G 0 2 * U1 * Ui * Ui * Ui * e + D 0 2 * Ui * Ui * al1 * e + P 2 * Ui * Ui * al2 * e - 2 * P 2 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 2 * Ui * Ui * e ∧
    dfu JJ AJ 0 3 0 2 = 2 * G 0 4 * U1 * Ui * Ui * Ui * e + D 0 4 * Ui * Ui * al1 * e + P 4 * Ui * Ui * al2 * e - 2 * P 4 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 4 * Ui * Ui * e ∧
    dfu JJ AJ 0 3 0 3 = 2 * G 0 5 * U1 * Ui * Ui * Ui * e + 2 * U1 * Ui * Ui * Ui * al1 + D 0 5 * Ui * Ui * al1 * e + P 5 * Ui * Ui * al2 * e - 2 * P 5 * U1 * Ui * Ui * Ui * al1 * e - GG 0 0 5 * Ui * Ui * e - Ui * Ui * al2 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (D 0 0 * G 0 2 * Ui * Ui + D 0 1 * G 0 4 * Ui * Ui + D 0 2 * G 0 5 * Ui * Ui + GG 0 0 2 * P 0 * Ui * Ui + GG 0 0 4 * P 1 * Ui * Ui + GG 0 0 5 * P 2 * Ui * Ui - 2 * G 0 2 * P 0 * U1 * Ui * Ui * Ui - 2 * G 0 4 * P 1 * U1 * Ui * Ui * Ui - 2 * G 0 5 * P 2 * U1 * Ui * Ui * Ui) * c.he
  · fr_calc dfu using (D 0 1 * G 0 2 * Ui * Ui + D 0 3 * G 0 4 * Ui * Ui + D 0 4 * G 0 5 * Ui * Ui + GG 0 0 2 * P 1 * Ui * Ui + GG 0 0 4 * P 3 * Ui * Ui + GG 0 0 5 * P 4 * Ui * Ui - 2 * G 0 2 * P 1 * U1 * Ui * Ui * Ui - 2 * G 0 4 * P 3 * U1 * Ui * Ui * Ui - 2 * G 0 5 * P 4 * U1 * Ui * Ui * Ui) * c.he
  · fr_calc dfu using (D 0 2 * G 0 2 * Ui * Ui + D 0 4 * G 0 4 * Ui * Ui + D 0 5 * G 0 5 * Ui * Ui + GG 0 0 2 * P 2 * Ui * Ui + GG 0 0 4 * P 4 * Ui * Ui + GG 0 0 5 * P 5 * Ui * Ui - 2 * G 0 2 * P 2 * U1 * Ui * Ui * Ui - 2 * G 0 4 * P 4 * U1 * Ui * Ui * Ui - 2 * G 0 5 * P 5 * U1 * Ui * Ui * Ui) * c.he

@[frame_ein]
theorem dfu_v13 [c : CtU U Ui e] :
    dfu JJ AJ 1 3 1 0 = GG 1 0 2 * Ui * Ui * e - D 1 2 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 1 3 1 1 = 0 ∧
    dfu JJ AJ 1 3 1 2 = 2 * G 1 5 * Ui * Ui * e + G 1 0 * Ui * Ui * al * e + G 1 3 * Ui * Ui * al * e + GG 1 1 4 * Ui * Ui * e - 2 * D 1 0 * Ui * Ui * al * e - 2 * D 1 3 * Ui * Ui * al * e - D 1 0 * Ui * Ui * al * al * e - D 1 3 * Ui * Ui * al * al * e - GG 1 2 2 * Ui * Ui * e ∧
    dfu JJ AJ 1 3 1 3 = G 1 4 * Ui * Ui * al * e + GG 1 1 5 * Ui * Ui * e - 2 * D 1 4 * Ui * Ui * al * e - 2 * G 1 4 * Ui * Ui * e - D 1 4 * Ui * Ui * al * al * e - GG 1 3 2 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 1 0 * G 0 2 * Ui * Ui - D 1 1 * G 0 4 * Ui * Ui - D 1 2 * G 0 5 * Ui * Ui - GG 1 0 2 * P 0 * Ui * Ui - GG 1 0 4 * P 1 * Ui * Ui - GG 1 0 5 * P 2 * Ui * Ui) * c.he
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (2 * D 1 0 * P 3 * Q 5 * Ui * Ui * e + 2 * D 1 0 * P 3 * Ui * Ui * al + 2 * D 1 1 * G 2 2 * P 1 * Ui * Ui * e + 2 * D 1 1 * P 2 * Q 4 * Ui * Ui * e + 2 * D 1 1 * P 4 * Q 2 * Ui * Ui * e + 2 * D 1 2 * P 1 * Q 4 * Ui * Ui * e + 2 * D 1 2 * Q 2 * Ui * Ui + 2 * D 1 3 * P 0 * Q 5 * Ui * Ui * e + 2 * D 1 3 * P 0 * Ui * Ui * al + 2 * D 1 4 * P 1 * Q 2 * Ui * Ui * e + 2 * D 1 4 * Q 4 * Ui * Ui + 2 * G 1 2 * P 1 * P 4 * Ui * Ui * e + 2 * G 1 2 * P 2 * Ui * Ui + 2 * G 1 4 * P 1 * P 2 * Ui * Ui * e + 2 * G 1 4 * P 4 * Ui * Ui + 2 * G 1 5 * P 0 * P 3 * Ui * Ui * e + D 1 0 * G 1 4 * P 3 * Ui * Ui * e + D 1 0 * G 1 5 * P 4 * Ui * Ui * e + D 1 0 * G 2 2 * Ui * Ui + D 1 0 * P 3 * Q 0 * Ui * Ui * al * e + D 1 0 * P 3 * Q 3 * Ui * Ui * al * e + D 1 0 * P 3 * Ui * Ui * al * al + D 1 0 * P 4 * Q 4 * Ui * Ui * al * e + D 1 1 * G 2 5 * P 4 * Ui * Ui * e + D 1 1 * G 3 2 * P 2 * Ui * Ui * e + D 1 2 * G 2 5 * Ui * Ui + D 1 2 * G 3 2 * P 1 * Ui * Ui * e + D 1 2 * G 3 4 * P 3 * Ui * Ui * e + D 1 2 * P 3 * Q 2 * Ui * Ui * al * e + D 1 3 * G 1 4 * P 0 * Ui * Ui * e + D 1 3 * G 2 2 * Ui * Ui + D 1 3 * G 3 4 * P 2 * Ui * Ui * e + D 1 3 * P 0 * Q 0 * Ui * Ui * al * e + D 1 3 * P 0 * Q 3 * Ui * Ui * al * e + D 1 3 * P 0 * Ui * Ui * al * al + D 1 3 * P 2 * Q 2 * Ui * Ui * al * e + D 1 4 * G 1 5 * P 0 * Ui * Ui * e + D 1 4 * G 2 5 * P 1 * Ui * Ui * e + D 1 4 * G 3 2 * Ui * Ui + D 1 4 * P 0 * Q 4 * Ui * Ui * al * e + G 1 0 * P 0 * P 3 * Ui * Ui * al * e + G 1 2 * P 2 * P 3 * Ui * Ui * al * e + G 1 3 * P 0 * P 3 * Ui * Ui * al * e + G 1 4 * P 0 * P 4 * Ui * Ui * al * e + GG 1 1 4 * P 0 * P 3 * Ui * Ui * e + GG 1 1 5 * P 0 * P 4 * Ui * Ui * e + GG 1 2 2 * P 0 * Ui * Ui + GG 1 2 2 * P 1 * P 1 * Ui * Ui * e + GG 1 2 2 * P 3 * Ui * Ui + GG 1 2 5 * P 1 * P 4 * Ui * Ui * e + GG 1 2 5 * P 2 * Ui * Ui + GG 1 3 2 * P 1 * P 2 * Ui * Ui * e + GG 1 3 2 * P 4 * Ui * Ui + GG 1 3 4 * P 2 * P 3 * Ui * Ui * e - 2 * D 1 0 * P 4 * Q 4 * Ui * Ui * e - 2 * D 1 0 * Q 5 * Ui * Ui - 2 * D 1 1 * G 1 4 * P 1 * Ui * Ui * e - 2 * D 1 1 * P 1 * Q 0 * Ui * Ui * al * e - 2 * D 1 1 * P 1 * Q 3 * Ui * Ui * al * e - 2 * D 1 1 * P 1 * Ui * Ui * al * al - 2 * D 1 2 * P 3 * Q 2 * Ui * Ui * e - 2 * D 1 3 * P 2 * Q 2 * Ui * Ui * e - 2 * D 1 3 * Q 5 * Ui * Ui - 2 * D 1 4 * P 0 * Q 4 * Ui * Ui * e - 2 * G 1 2 * P 2 * P 3 * Ui * Ui * e - 2 * G 1 4 * P 0 * P 4 * Ui * Ui * e - 2 * G 1 5 * P 0 * Ui * Ui - 2 * G 1 5 * P 1 * P 1 * Ui * Ui * e - 2 * G 1 5 * P 3 * Ui * Ui - 4 * D 1 1 * P 1 * Q 5 * Ui * Ui * e - 4 * D 1 1 * P 1 * Ui * Ui * al - D 1 0 * G 1 4 * Ui * Ui - D 1 0 * G 2 2 * P 3 * Ui * Ui * e - D 1 0 * G 3 2 * P 4 * Ui * Ui * e - D 1 0 * Q 0 * Ui * Ui * al - D 1 0 * Q 3 * Ui * Ui * al - D 1 1 * G 1 5 * P 2 * Ui * Ui * e - D 1 1 * G 3 4 * P 4 * Ui * Ui * e - D 1 1 * P 2 * Q 4 * Ui * Ui * al * e - D 1 1 * P 4 * Q 2 * Ui * Ui * al * e - D 1 2 * G 1 5 * P 1 * Ui * Ui * e - D 1 2 * G 2 5 * P 3 * Ui * Ui * e - D 1 2 * G 3 4 * Ui * Ui - D 1 2 * P 1 * Q 4 * Ui * Ui * al * e - D 1 2 * Q 2 * Ui * Ui * al - D 1 3 * G 1 4 * Ui * Ui - D 1 3 * G 2 2 * P 0 * Ui * Ui * e - D 1 3 * G 2 5 * P 2 * Ui * Ui * e - D 1 3 * Q 0 * Ui * Ui * al - D 1 3 * Q 3 * Ui * Ui * al - D 1 4 * G 1 5 * Ui * Ui - D 1 4 * G 3 2 * P 0 * Ui * Ui * e - D 1 4 * G 3 4 * P 1 * Ui * Ui * e - D 1 4 * P 1 * Q 2 * Ui * Ui * al * e - D 1 4 * Q 4 * Ui * Ui * al - G 1 0 * P 0 * Ui * Ui * al - G 1 0 * P 1 * P 1 * Ui * Ui * al * e - G 1 0 * P 3 * Ui * Ui * al - G 1 2 * P 1 * P 4 * Ui * Ui * al * e - G 1 2 * P 2 * Ui * Ui * al - G 1 3 * P 0 * Ui * Ui * al - G 1 3 * P 1 * P 1 * Ui * Ui * al * e - G 1 3 * P 3 * Ui * Ui * al - G 1 4 * P 1 * P 2 * Ui * Ui * al * e - G 1 4 * P 4 * Ui * Ui * al - GG 1 1 4 * P 0 * Ui * Ui - GG 1 1 4 * P 1 * P 1 * Ui * Ui * e - GG 1 1 4 * P 3 * Ui * Ui - GG 1 1 5 * P 1 * P 2 * Ui * Ui * e - GG 1 1 5 * P 4 * Ui * Ui - GG 1 2 2 * P 0 * P 3 * Ui * Ui * e - GG 1 2 5 * P 2 * P 3 * Ui * Ui * e - GG 1 3 2 * P 0 * P 4 * Ui * Ui * e - GG 1 3 4 * P 1 * P 4 * Ui * Ui * e - GG 1 3 4 * P 2 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 1 0 * P 4 * Q 5 * Ui * Ui * e + 2 * D 1 0 * P 4 * Ui * Ui * al + 2 * D 1 0 * Q 4 * Ui * Ui + 2 * D 1 1 * P 5 * Q 2 * Ui * Ui * e + 2 * D 1 2 * G 3 2 * P 2 * Ui * Ui * e + 2 * D 1 4 * P 0 * Q 5 * Ui * Ui * e + 2 * D 1 4 * P 0 * Ui * Ui * al + 2 * D 1 5 * P 1 * Q 2 * Ui * Ui * e + 2 * D 1 5 * Q 4 * Ui * Ui + 2 * G 1 2 * P 1 * P 5 * Ui * Ui * e + 2 * G 1 4 * P 0 * Ui * Ui + 2 * G 1 4 * P 2 * P 2 * Ui * Ui * e + 2 * G 1 4 * P 5 * Ui * Ui + 2 * G 1 5 * P 0 * P 4 * Ui * Ui * e + 4 * D 1 2 * P 2 * Q 4 * Ui * Ui * e + D 1 0 * G 1 4 * P 4 * Ui * Ui * e + D 1 0 * G 1 5 * P 5 * Ui * Ui * e + D 1 0 * G 3 2 * Ui * Ui + D 1 0 * P 4 * Q 0 * Ui * Ui * al * e + D 1 0 * P 4 * Q 3 * Ui * Ui * al * e + D 1 0 * P 4 * Ui * Ui * al * al + D 1 0 * P 5 * Q 4 * Ui * Ui * al * e + D 1 1 * G 2 2 * P 2 * Ui * Ui * e + D 1 1 * G 2 5 * P 5 * Ui * Ui * e + D 1 1 * G 3 4 * Ui * Ui + D 1 1 * Q 2 * Ui * Ui * al + D 1 2 * G 2 2 * P 1 * Ui * Ui * e + D 1 2 * G 3 4 * P 4 * Ui * Ui * e + D 1 2 * P 4 * Q 2 * Ui * Ui * al * e + D 1 4 * G 1 4 * P 0 * Ui * Ui * e + D 1 4 * G 2 2 * Ui * Ui + D 1 4 * G 3 4 * P 2 * Ui * Ui * e + D 1 4 * P 0 * Q 0 * Ui * Ui * al * e + D 1 4 * P 0 * Q 3 * Ui * Ui * al * e + D 1 4 * P 0 * Ui * Ui * al * al + D 1 4 * P 2 * Q 2 * Ui * Ui * al * e + D 1 5 * G 1 5 * P 0 * Ui * Ui * e + D 1 5 * G 2 5 * P 1 * Ui * Ui * e + D 1 5 * G 3 2 * Ui * Ui + D 1 5 * P 0 * Q 4 * Ui * Ui * al * e + G 1 0 * P 0 * P 4 * Ui * Ui * al * e + G 1 2 * P 1 * Ui * Ui * al + G 1 2 * P 2 * P 4 * Ui * Ui * al * e + G 1 3 * P 0 * P 4 * Ui * Ui * al * e + G 1 4 * P 0 * P 5 * Ui * Ui * al * e + GG 1 1 4 * P 0 * P 4 * Ui * Ui * e + GG 1 1 5 * P 0 * P 5 * Ui * Ui * e + GG 1 2 2 * P 1 * P 2 * Ui * Ui * e + GG 1 2 2 * P 4 * Ui * Ui + GG 1 2 5 * P 1 * P 5 * Ui * Ui * e + GG 1 3 2 * P 0 * Ui * Ui + GG 1 3 2 * P 2 * P 2 * Ui * Ui * e + GG 1 3 2 * P 5 * Ui * Ui + GG 1 3 4 * P 1 * Ui * Ui + GG 1 3 4 * P 2 * P 4 * Ui * Ui * e - 2 * D 1 0 * P 5 * Q 4 * Ui * Ui * e - 2 * D 1 1 * P 2 * Q 5 * Ui * Ui * e - 2 * D 1 1 * P 2 * Ui * Ui * al - 2 * D 1 1 * Q 2 * Ui * Ui - 2 * D 1 2 * G 1 5 * P 2 * Ui * Ui * e - 2 * D 1 2 * P 1 * Q 5 * Ui * Ui * e - 2 * D 1 2 * P 1 * Ui * Ui * al - 2 * D 1 2 * P 2 * Q 4 * Ui * Ui * al * e - 2 * D 1 2 * P 4 * Q 2 * Ui * Ui * e - 2 * D 1 4 * P 2 * Q 2 * Ui * Ui * e - 2 * D 1 4 * Q 5 * Ui * Ui - 2 * D 1 5 * P 0 * Q 4 * Ui * Ui * e - 2 * G 1 2 * P 1 * Ui * Ui - 2 * G 1 2 * P 2 * P 4 * Ui * Ui * e - 2 * G 1 4 * P 0 * P 5 * Ui * Ui * e - 2 * G 1 5 * P 1 * P 2 * Ui * Ui * e - 2 * G 1 5 * P 4 * Ui * Ui - D 1 0 * G 1 5 * Ui * Ui - D 1 0 * G 2 2 * P 4 * Ui * Ui * e - D 1 0 * G 3 2 * P 5 * Ui * Ui * e - D 1 0 * Q 4 * Ui * Ui * al - D 1 1 * G 1 4 * P 2 * Ui * Ui * e - D 1 1 * G 2 5 * Ui * Ui - D 1 1 * G 3 4 * P 5 * Ui * Ui * e - D 1 1 * P 2 * Q 0 * Ui * Ui * al * e - D 1 1 * P 2 * Q 3 * Ui * Ui * al * e - D 1 1 * P 2 * Ui * Ui * al * al - D 1 1 * P 5 * Q 2 * Ui * Ui * al * e - D 1 2 * G 1 4 * P 1 * Ui * Ui * e - D 1 2 * G 2 5 * P 4 * Ui * Ui * e - D 1 2 * P 1 * Q 0 * Ui * Ui * al * e - D 1 2 * P 1 * Q 3 * Ui * Ui * al * e - D 1 2 * P 1 * Ui * Ui * al * al - D 1 4 * G 1 4 * Ui * Ui - D 1 4 * G 2 2 * P 0 * Ui * Ui * e - D 1 4 * G 2 5 * P 2 * Ui * Ui * e - D 1 4 * Q 0 * Ui * Ui * al - D 1 4 * Q 3 * Ui * Ui * al - D 1 5 * G 1 5 * Ui * Ui - D 1 5 * G 3 2 * P 0 * Ui * Ui * e - D 1 5 * G 3 4 * P 1 * Ui * Ui * e - D 1 5 * P 1 * Q 2 * Ui * Ui * al * e - D 1 5 * Q 4 * Ui * Ui * al - G 1 0 * P 1 * P 2 * Ui * Ui * al * e - G 1 0 * P 4 * Ui * Ui * al - G 1 2 * P 1 * P 5 * Ui * Ui * al * e - G 1 3 * P 1 * P 2 * Ui * Ui * al * e - G 1 3 * P 4 * Ui * Ui * al - G 1 4 * P 0 * Ui * Ui * al - G 1 4 * P 2 * P 2 * Ui * Ui * al * e - G 1 4 * P 5 * Ui * Ui * al - GG 1 1 4 * P 1 * P 2 * Ui * Ui * e - GG 1 1 4 * P 4 * Ui * Ui - GG 1 1 5 * P 0 * Ui * Ui - GG 1 1 5 * P 2 * P 2 * Ui * Ui * e - GG 1 1 5 * P 5 * Ui * Ui - GG 1 2 2 * P 0 * P 4 * Ui * Ui * e - GG 1 2 5 * P 1 * Ui * Ui - GG 1 2 5 * P 2 * P 4 * Ui * Ui * e - GG 1 3 2 * P 0 * P 5 * Ui * Ui * e - GG 1 3 4 * P 1 * P 5 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dfu_v23 [c : CtU U Ui e] :
    dfu JJ AJ 2 3 2 0 = GG 2 0 4 * Ui * Ui * e - D 2 4 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 2 3 2 1 = 2 * D 2 0 * Ui * Ui * al * e + 2 * D 2 3 * Ui * Ui * al * e + D 2 0 * Ui * Ui * al * al * e + D 2 3 * Ui * Ui * al * al * e + GG 2 2 2 * Ui * Ui * e - 2 * G 2 5 * Ui * Ui * e - G 2 0 * Ui * Ui * al * e - G 2 3 * Ui * Ui * al * e - GG 2 1 4 * Ui * Ui * e ∧
    dfu JJ AJ 2 3 2 2 = 0 ∧
    dfu JJ AJ 2 3 2 3 = 2 * D 2 2 * Ui * Ui * al * e + 2 * G 2 2 * Ui * Ui * e + D 2 2 * Ui * Ui * al * al * e + GG 2 2 5 * Ui * Ui * e - G 2 2 * Ui * Ui * al * e - GG 2 3 4 * Ui * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 2 1 * G 0 2 * Ui * Ui - D 2 3 * G 0 4 * Ui * Ui - D 2 4 * G 0 5 * Ui * Ui - GG 2 0 2 * P 1 * Ui * Ui - GG 2 0 4 * P 3 * Ui * Ui - GG 2 0 5 * P 4 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 2 0 * P 4 * Q 4 * Ui * Ui * e + 2 * D 2 0 * Q 5 * Ui * Ui + 2 * D 2 1 * G 1 4 * P 1 * Ui * Ui * e + 2 * D 2 1 * P 1 * Q 0 * Ui * Ui * al * e + 2 * D 2 1 * P 1 * Q 3 * Ui * Ui * al * e + 2 * D 2 1 * P 1 * Ui * Ui * al * al + 2 * D 2 2 * P 3 * Q 2 * Ui * Ui * e + 2 * D 2 3 * P 2 * Q 2 * Ui * Ui * e + 2 * D 2 3 * Q 5 * Ui * Ui + 2 * D 2 4 * P 0 * Q 4 * Ui * Ui * e + 2 * G 2 2 * P 2 * P 3 * Ui * Ui * e + 2 * G 2 4 * P 0 * P 4 * Ui * Ui * e + 2 * G 2 5 * P 0 * Ui * Ui + 2 * G 2 5 * P 1 * P 1 * Ui * Ui * e + 2 * G 2 5 * P 3 * Ui * Ui + 4 * D 2 1 * P 1 * Q 5 * Ui * Ui * e + 4 * D 2 1 * P 1 * Ui * Ui * al + D 2 0 * G 1 4 * Ui * Ui + D 2 0 * G 2 2 * P 3 * Ui * Ui * e + D 2 0 * G 3 2 * P 4 * Ui * Ui * e + D 2 0 * Q 0 * Ui * Ui * al + D 2 0 * Q 3 * Ui * Ui * al + D 2 1 * G 1 5 * P 2 * Ui * Ui * e + D 2 1 * G 3 4 * P 4 * Ui * Ui * e + D 2 1 * P 2 * Q 4 * Ui * Ui * al * e + D 2 1 * P 4 * Q 2 * Ui * Ui * al * e + D 2 2 * G 1 5 * P 1 * Ui * Ui * e + D 2 2 * G 2 5 * P 3 * Ui * Ui * e + D 2 2 * G 3 4 * Ui * Ui + D 2 2 * P 1 * Q 4 * Ui * Ui * al * e + D 2 2 * Q 2 * Ui * Ui * al + D 2 3 * G 1 4 * Ui * Ui + D 2 3 * G 2 2 * P 0 * Ui * Ui * e + D 2 3 * G 2 5 * P 2 * Ui * Ui * e + D 2 3 * Q 0 * Ui * Ui * al + D 2 3 * Q 3 * Ui * Ui * al + D 2 4 * G 1 5 * Ui * Ui + D 2 4 * G 3 2 * P 0 * Ui * Ui * e + D 2 4 * G 3 4 * P 1 * Ui * Ui * e + D 2 4 * P 1 * Q 2 * Ui * Ui * al * e + D 2 4 * Q 4 * Ui * Ui * al + G 2 0 * P 0 * Ui * Ui * al + G 2 0 * P 1 * P 1 * Ui * Ui * al * e + G 2 0 * P 3 * Ui * Ui * al + G 2 2 * P 1 * P 4 * Ui * Ui * al * e + G 2 2 * P 2 * Ui * Ui * al + G 2 3 * P 0 * Ui * Ui * al + G 2 3 * P 1 * P 1 * Ui * Ui * al * e + G 2 3 * P 3 * Ui * Ui * al + G 2 4 * P 1 * P 2 * Ui * Ui * al * e + G 2 4 * P 4 * Ui * Ui * al + GG 2 1 4 * P 0 * Ui * Ui + GG 2 1 4 * P 1 * P 1 * Ui * Ui * e + GG 2 1 4 * P 3 * Ui * Ui + GG 2 1 5 * P 1 * P 2 * Ui * Ui * e + GG 2 1 5 * P 4 * Ui * Ui + GG 2 2 2 * P 0 * P 3 * Ui * Ui * e + GG 2 2 5 * P 2 * P 3 * Ui * Ui * e + GG 2 3 2 * P 0 * P 4 * Ui * Ui * e + GG 2 3 4 * P 1 * P 4 * Ui * Ui * e + GG 2 3 4 * P 2 * Ui * Ui - 2 * D 2 0 * P 3 * Q 5 * Ui * Ui * e - 2 * D 2 0 * P 3 * Ui * Ui * al - 2 * D 2 1 * G 2 2 * P 1 * Ui * Ui * e - 2 * D 2 1 * P 2 * Q 4 * Ui * Ui * e - 2 * D 2 1 * P 4 * Q 2 * Ui * Ui * e - 2 * D 2 2 * P 1 * Q 4 * Ui * Ui * e - 2 * D 2 2 * Q 2 * Ui * Ui - 2 * D 2 3 * P 0 * Q 5 * Ui * Ui * e - 2 * D 2 3 * P 0 * Ui * Ui * al - 2 * D 2 4 * P 1 * Q 2 * Ui * Ui * e - 2 * D 2 4 * Q 4 * Ui * Ui - 2 * G 2 2 * P 1 * P 4 * Ui * Ui * e - 2 * G 2 2 * P 2 * Ui * Ui - 2 * G 2 4 * P 1 * P 2 * Ui * Ui * e - 2 * G 2 4 * P 4 * Ui * Ui - 2 * G 2 5 * P 0 * P 3 * Ui * Ui * e - D 2 0 * G 1 4 * P 3 * Ui * Ui * e - D 2 0 * G 1 5 * P 4 * Ui * Ui * e - D 2 0 * G 2 2 * Ui * Ui - D 2 0 * P 3 * Q 0 * Ui * Ui * al * e - D 2 0 * P 3 * Q 3 * Ui * Ui * al * e - D 2 0 * P 3 * Ui * Ui * al * al - D 2 0 * P 4 * Q 4 * Ui * Ui * al * e - D 2 1 * G 2 5 * P 4 * Ui * Ui * e - D 2 1 * G 3 2 * P 2 * Ui * Ui * e - D 2 2 * G 2 5 * Ui * Ui - D 2 2 * G 3 2 * P 1 * Ui * Ui * e - D 2 2 * G 3 4 * P 3 * Ui * Ui * e - D 2 2 * P 3 * Q 2 * Ui * Ui * al * e - D 2 3 * G 1 4 * P 0 * Ui * Ui * e - D 2 3 * G 2 2 * Ui * Ui - D 2 3 * G 3 4 * P 2 * Ui * Ui * e - D 2 3 * P 0 * Q 0 * Ui * Ui * al * e - D 2 3 * P 0 * Q 3 * Ui * Ui * al * e - D 2 3 * P 0 * Ui * Ui * al * al - D 2 3 * P 2 * Q 2 * Ui * Ui * al * e - D 2 4 * G 1 5 * P 0 * Ui * Ui * e - D 2 4 * G 2 5 * P 1 * Ui * Ui * e - D 2 4 * G 3 2 * Ui * Ui - D 2 4 * P 0 * Q 4 * Ui * Ui * al * e - G 2 0 * P 0 * P 3 * Ui * Ui * al * e - G 2 2 * P 2 * P 3 * Ui * Ui * al * e - G 2 3 * P 0 * P 3 * Ui * Ui * al * e - G 2 4 * P 0 * P 4 * Ui * Ui * al * e - GG 2 1 4 * P 0 * P 3 * Ui * Ui * e - GG 2 1 5 * P 0 * P 4 * Ui * Ui * e - GG 2 2 2 * P 0 * Ui * Ui - GG 2 2 2 * P 1 * P 1 * Ui * Ui * e - GG 2 2 2 * P 3 * Ui * Ui - GG 2 2 5 * P 1 * P 4 * Ui * Ui * e - GG 2 2 5 * P 2 * Ui * Ui - GG 2 3 2 * P 1 * P 2 * Ui * Ui * e - GG 2 3 2 * P 4 * Ui * Ui - GG 2 3 4 * P 2 * P 3 * Ui * Ui * e) * c.he
  · fr_calc dfu using (0 : R) * c.he
  · fr_calc dfu using (2 * D 2 1 * P 4 * Q 5 * Ui * Ui * e + 2 * D 2 1 * P 4 * Ui * Ui * al + 2 * D 2 1 * Q 4 * Ui * Ui + 2 * D 2 2 * P 4 * Q 4 * Ui * Ui * e + 2 * D 2 2 * Q 5 * Ui * Ui + 2 * D 2 3 * P 5 * Q 2 * Ui * Ui * e + 2 * D 2 4 * G 3 4 * P 4 * Ui * Ui * e + 2 * D 2 4 * P 1 * Q 5 * Ui * Ui * e + 2 * D 2 4 * P 1 * Ui * Ui * al + 2 * D 2 4 * P 2 * Q 4 * Ui * Ui * e + 2 * D 2 4 * P 4 * Q 2 * Ui * Ui * al * e + 2 * D 2 5 * P 3 * Q 2 * Ui * Ui * e + 2 * G 2 2 * P 3 * P 5 * Ui * Ui * e + 2 * G 2 4 * P 1 * Ui * Ui + 2 * G 2 4 * P 2 * P 4 * Ui * Ui * e + 2 * G 2 5 * P 1 * P 4 * Ui * Ui * e + 2 * G 2 5 * P 2 * Ui * Ui + D 2 1 * G 1 4 * P 4 * Ui * Ui * e + D 2 1 * G 1 5 * P 5 * Ui * Ui * e + D 2 1 * G 3 2 * Ui * Ui + D 2 1 * P 4 * Q 0 * Ui * Ui * al * e + D 2 1 * P 4 * Q 3 * Ui * Ui * al * e + D 2 1 * P 4 * Ui * Ui * al * al + D 2 1 * P 5 * Q 4 * Ui * Ui * al * e + D 2 2 * G 1 4 * Ui * Ui + D 2 2 * G 2 2 * P 3 * Ui * Ui * e + D 2 2 * G 3 2 * P 4 * Ui * Ui * e + D 2 2 * Q 0 * Ui * Ui * al + D 2 2 * Q 3 * Ui * Ui * al + D 2 3 * G 2 2 * P 2 * Ui * Ui * e + D 2 3 * G 2 5 * P 5 * Ui * Ui * e + D 2 3 * G 3 4 * Ui * Ui + D 2 3 * Q 2 * Ui * Ui * al + D 2 4 * G 1 4 * P 1 * Ui * Ui * e + D 2 4 * G 3 2 * P 2 * Ui * Ui * e + D 2 4 * P 1 * Q 0 * Ui * Ui * al * e + D 2 4 * P 1 * Q 3 * Ui * Ui * al * e + D 2 4 * P 1 * Ui * Ui * al * al + D 2 5 * G 1 5 * P 1 * Ui * Ui * e + D 2 5 * G 2 5 * P 3 * Ui * Ui * e + D 2 5 * G 3 4 * Ui * Ui + D 2 5 * P 1 * Q 4 * Ui * Ui * al * e + D 2 5 * Q 2 * Ui * Ui * al + G 2 0 * P 1 * P 4 * Ui * Ui * al * e + G 2 0 * P 2 * Ui * Ui * al + G 2 2 * P 3 * Ui * Ui * al + G 2 2 * P 4 * P 4 * Ui * Ui * al * e + G 2 2 * P 5 * Ui * Ui * al + G 2 3 * P 1 * P 4 * Ui * Ui * al * e + G 2 3 * P 2 * Ui * Ui * al + G 2 4 * P 1 * P 5 * Ui * Ui * al * e + GG 2 1 4 * P 1 * P 4 * Ui * Ui * e + GG 2 1 4 * P 2 * Ui * Ui + GG 2 1 5 * P 1 * P 5 * Ui * Ui * e + GG 2 2 2 * P 2 * P 3 * Ui * Ui * e + GG 2 2 5 * P 3 * P 5 * Ui * Ui * e + GG 2 3 2 * P 1 * Ui * Ui + GG 2 3 2 * P 2 * P 4 * Ui * Ui * e + GG 2 3 4 * P 3 * Ui * Ui + GG 2 3 4 * P 4 * P 4 * Ui * Ui * e + GG 2 3 4 * P 5 * Ui * Ui - 2 * D 2 1 * P 5 * Q 4 * Ui * Ui * e - 2 * D 2 2 * P 3 * Q 5 * Ui * Ui * e - 2 * D 2 2 * P 3 * Ui * Ui * al - 2 * D 2 3 * P 2 * Q 5 * Ui * Ui * e - 2 * D 2 3 * P 2 * Ui * Ui * al - 2 * D 2 3 * Q 2 * Ui * Ui - 2 * D 2 4 * G 2 5 * P 4 * Ui * Ui * e - 2 * D 2 5 * P 1 * Q 4 * Ui * Ui * e - 2 * D 2 5 * Q 2 * Ui * Ui - 2 * G 2 2 * P 3 * Ui * Ui - 2 * G 2 2 * P 4 * P 4 * Ui * Ui * e - 2 * G 2 2 * P 5 * Ui * Ui - 2 * G 2 4 * P 1 * P 5 * Ui * Ui * e - 2 * G 2 5 * P 2 * P 3 * Ui * Ui * e - 4 * D 2 4 * P 4 * Q 2 * Ui * Ui * e - D 2 1 * G 1 5 * Ui * Ui - D 2 1 * G 2 2 * P 4 * Ui * Ui * e - D 2 1 * G 3 2 * P 5 * Ui * Ui * e - D 2 1 * Q 4 * Ui * Ui * al - D 2 2 * G 1 4 * P 3 * Ui * Ui * e - D 2 2 * G 1 5 * P 4 * Ui * Ui * e - D 2 2 * G 2 2 * Ui * Ui - D 2 2 * P 3 * Q 0 * Ui * Ui * al * e - D 2 2 * P 3 * Q 3 * Ui * Ui * al * e - D 2 2 * P 3 * Ui * Ui * al * al - D 2 2 * P 4 * Q 4 * Ui * Ui * al * e - D 2 3 * G 1 4 * P 2 * Ui * Ui * e - D 2 3 * G 2 5 * Ui * Ui - D 2 3 * G 3 4 * P 5 * Ui * Ui * e - D 2 3 * P 2 * Q 0 * Ui * Ui * al * e - D 2 3 * P 2 * Q 3 * Ui * Ui * al * e - D 2 3 * P 2 * Ui * Ui * al * al - D 2 3 * P 5 * Q 2 * Ui * Ui * al * e - D 2 4 * G 1 5 * P 2 * Ui * Ui * e - D 2 4 * G 2 2 * P 1 * Ui * Ui * e - D 2 4 * P 2 * Q 4 * Ui * Ui * al * e - D 2 5 * G 2 5 * Ui * Ui - D 2 5 * G 3 2 * P 1 * Ui * Ui * e - D 2 5 * G 3 4 * P 3 * Ui * Ui * e - D 2 5 * P 3 * Q 2 * Ui * Ui * al * e - G 2 0 * P 2 * P 3 * Ui * Ui * al * e - G 2 2 * P 3 * P 5 * Ui * Ui * al * e - G 2 3 * P 2 * P 3 * Ui * Ui * al * e - G 2 4 * P 1 * Ui * Ui * al - G 2 4 * P 2 * P 4 * Ui * Ui * al * e - GG 2 1 4 * P 2 * P 3 * Ui * Ui * e - GG 2 1 5 * P 1 * Ui * Ui - GG 2 1 5 * P 2 * P 4 * Ui * Ui * e - GG 2 2 2 * P 1 * P 4 * Ui * Ui * e - GG 2 2 2 * P 2 * Ui * Ui - GG 2 2 5 * P 3 * Ui * Ui - GG 2 2 5 * P 4 * P 4 * Ui * Ui * e - GG 2 2 5 * P 5 * Ui * Ui - GG 2 3 2 * P 1 * P 5 * Ui * Ui * e - GG 2 3 4 * P 3 * P 5 * Ui * Ui * e) * c.he

@[frame_ein]
theorem dfu_v33 [c : CtU U Ui e] :
    dfu JJ AJ 3 3 3 0 = GG 3 0 5 * Ui * Ui * e - D 3 5 * Ui * Ui * al1 * e ∧
    dfu JJ AJ 3 3 3 1 = 2 * D 3 4 * Ui * Ui * al * e + 2 * G 3 4 * Ui * Ui * e + D 3 4 * Ui * Ui * al * al * e + GG 3 3 2 * Ui * Ui * e - G 3 4 * Ui * Ui * al * e - GG 3 1 5 * Ui * Ui * e ∧
    dfu JJ AJ 3 3 3 2 = G 3 2 * Ui * Ui * al * e + GG 3 3 4 * Ui * Ui * e - 2 * D 3 2 * Ui * Ui * al * e - 2 * G 3 2 * Ui * Ui * e - D 3 2 * Ui * Ui * al * al * e - GG 3 2 5 * Ui * Ui * e ∧
    dfu JJ AJ 3 3 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc dfu using (-D 3 2 * G 0 2 * Ui * Ui - D 3 4 * G 0 4 * Ui * Ui - D 3 5 * G 0 5 * Ui * Ui - GG 3 0 2 * P 2 * Ui * Ui - GG 3 0 4 * P 4 * Ui * Ui - GG 3 0 5 * P 5 * Ui * Ui) * c.he
  · fr_calc dfu using (2 * D 3 0 * P 5 * Q 4 * Ui * Ui * e + 2 * D 3 1 * P 2 * Q 5 * Ui * Ui * e + 2 * D 3 1 * P 2 * Ui * Ui * al + 2 * D 3 1 * Q 2 * Ui * Ui + 2 * D 3 2 * G 1 5 * P 2 * Ui * Ui * e + 2 * D 3 2 * P 1 * Q 5 * Ui * Ui * e + 2 * D 3 2 * P 1 * Ui * Ui * al + 2 * D 3 2 * P 2 * Q 4 * Ui * Ui * al * e + 2 * D 3 2 * P 4 * Q 2 * Ui * Ui * e + 2 * D 3 4 * P 2 * Q 2 * Ui * Ui * e + 2 * D 3 4 * Q 5 * Ui * Ui + 2 * D 3 5 * P 0 * Q 4 * Ui * Ui * e + 2 * G 3 2 * P 1 * Ui * Ui + 2 * G 3 2 * P 2 * P 4 * Ui * Ui * e + 2 * G 3 4 * P 0 * P 5 * Ui * Ui * e + 2 * G 3 5 * P 1 * P 2 * Ui * Ui * e + 2 * G 3 5 * P 4 * Ui * Ui + D 3 0 * G 1 5 * Ui * Ui + D 3 0 * G 2 2 * P 4 * Ui * Ui * e + D 3 0 * G 3 2 * P 5 * Ui * Ui * e + D 3 0 * Q 4 * Ui * Ui * al + D 3 1 * G 1 4 * P 2 * Ui * Ui * e + D 3 1 * G 2 5 * Ui * Ui + D 3 1 * G 3 4 * P 5 * Ui * Ui * e + D 3 1 * P 2 * Q 0 * Ui * Ui * al * e + D 3 1 * P 2 * Q 3 * Ui * Ui * al * e + D 3 1 * P 2 * Ui * Ui * al * al + D 3 1 * P 5 * Q 2 * Ui * Ui * al * e + D 3 2 * G 1 4 * P 1 * Ui * Ui * e + D 3 2 * G 2 5 * P 4 * Ui * Ui * e + D 3 2 * P 1 * Q 0 * Ui * Ui * al * e + D 3 2 * P 1 * Q 3 * Ui * Ui * al * e + D 3 2 * P 1 * Ui * Ui * al * al + D 3 4 * G 1 4 * Ui * Ui + D 3 4 * G 2 2 * P 0 * Ui * Ui * e + D 3 4 * G 2 5 * P 2 * Ui * Ui * e + D 3 4 * Q 0 * Ui * Ui * al + D 3 4 * Q 3 * Ui * Ui * al + D 3 5 * G 1 5 * Ui * Ui + D 3 5 * G 3 2 * P 0 * Ui * Ui * e + D 3 5 * G 3 4 * P 1 * Ui * Ui * e + D 3 5 * P 1 * Q 2 * Ui * Ui * al * e + D 3 5 * Q 4 * Ui * Ui * al + G 3 0 * P 1 * P 2 * Ui * Ui * al * e + G 3 0 * P 4 * Ui * Ui * al + G 3 2 * P 1 * P 5 * Ui * Ui * al * e + G 3 3 * P 1 * P 2 * Ui * Ui * al * e + G 3 3 * P 4 * Ui * Ui * al + G 3 4 * P 0 * Ui * Ui * al + G 3 4 * P 2 * P 2 * Ui * Ui * al * e + G 3 4 * P 5 * Ui * Ui * al + GG 3 1 4 * P 1 * P 2 * Ui * Ui * e + GG 3 1 4 * P 4 * Ui * Ui + GG 3 1 5 * P 0 * Ui * Ui + GG 3 1 5 * P 2 * P 2 * Ui * Ui * e + GG 3 1 5 * P 5 * Ui * Ui + GG 3 2 2 * P 0 * P 4 * Ui * Ui * e + GG 3 2 5 * P 1 * Ui * Ui + GG 3 2 5 * P 2 * P 4 * Ui * Ui * e + GG 3 3 2 * P 0 * P 5 * Ui * Ui * e + GG 3 3 4 * P 1 * P 5 * Ui * Ui * e - 2 * D 3 0 * P 4 * Q 5 * Ui * Ui * e - 2 * D 3 0 * P 4 * Ui * Ui * al - 2 * D 3 0 * Q 4 * Ui * Ui - 2 * D 3 1 * P 5 * Q 2 * Ui * Ui * e - 2 * D 3 2 * G 3 2 * P 2 * Ui * Ui * e - 2 * D 3 4 * P 0 * Q 5 * Ui * Ui * e - 2 * D 3 4 * P 0 * Ui * Ui * al - 2 * D 3 5 * P 1 * Q 2 * Ui * Ui * e - 2 * D 3 5 * Q 4 * Ui * Ui - 2 * G 3 2 * P 1 * P 5 * Ui * Ui * e - 2 * G 3 4 * P 0 * Ui * Ui - 2 * G 3 4 * P 2 * P 2 * Ui * Ui * e - 2 * G 3 4 * P 5 * Ui * Ui - 2 * G 3 5 * P 0 * P 4 * Ui * Ui * e - 4 * D 3 2 * P 2 * Q 4 * Ui * Ui * e - D 3 0 * G 1 4 * P 4 * Ui * Ui * e - D 3 0 * G 1 5 * P 5 * Ui * Ui * e - D 3 0 * G 3 2 * Ui * Ui - D 3 0 * P 4 * Q 0 * Ui * Ui * al * e - D 3 0 * P 4 * Q 3 * Ui * Ui * al * e - D 3 0 * P 4 * Ui * Ui * al * al - D 3 0 * P 5 * Q 4 * Ui * Ui * al * e - D 3 1 * G 2 2 * P 2 * Ui * Ui * e - D 3 1 * G 2 5 * P 5 * Ui * Ui * e - D 3 1 * G 3 4 * Ui * Ui - D 3 1 * Q 2 * Ui * Ui * al - D 3 2 * G 2 2 * P 1 * Ui * Ui * e - D 3 2 * G 3 4 * P 4 * Ui * Ui * e - D 3 2 * P 4 * Q 2 * Ui * Ui * al * e - D 3 4 * G 1 4 * P 0 * Ui * Ui * e - D 3 4 * G 2 2 * Ui * Ui - D 3 4 * G 3 4 * P 2 * Ui * Ui * e - D 3 4 * P 0 * Q 0 * Ui * Ui * al * e - D 3 4 * P 0 * Q 3 * Ui * Ui * al * e - D 3 4 * P 0 * Ui * Ui * al * al - D 3 4 * P 2 * Q 2 * Ui * Ui * al * e - D 3 5 * G 1 5 * P 0 * Ui * Ui * e - D 3 5 * G 2 5 * P 1 * Ui * Ui * e - D 3 5 * G 3 2 * Ui * Ui - D 3 5 * P 0 * Q 4 * Ui * Ui * al * e - G 3 0 * P 0 * P 4 * Ui * Ui * al * e - G 3 2 * P 1 * Ui * Ui * al - G 3 2 * P 2 * P 4 * Ui * Ui * al * e - G 3 3 * P 0 * P 4 * Ui * Ui * al * e - G 3 4 * P 0 * P 5 * Ui * Ui * al * e - GG 3 1 4 * P 0 * P 4 * Ui * Ui * e - GG 3 1 5 * P 0 * P 5 * Ui * Ui * e - GG 3 2 2 * P 1 * P 2 * Ui * Ui * e - GG 3 2 2 * P 4 * Ui * Ui - GG 3 2 5 * P 1 * P 5 * Ui * Ui * e - GG 3 3 2 * P 0 * Ui * Ui - GG 3 3 2 * P 2 * P 2 * Ui * Ui * e - GG 3 3 2 * P 5 * Ui * Ui - GG 3 3 4 * P 1 * Ui * Ui - GG 3 3 4 * P 2 * P 4 * Ui * Ui * e) * c.he
  · fr_calc dfu using (2 * D 3 1 * P 5 * Q 4 * Ui * Ui * e + 2 * D 3 2 * P 3 * Q 5 * Ui * Ui * e + 2 * D 3 2 * P 3 * Ui * Ui * al + 2 * D 3 3 * P 2 * Q 5 * Ui * Ui * e + 2 * D 3 3 * P 2 * Ui * Ui * al + 2 * D 3 3 * Q 2 * Ui * Ui + 2 * D 3 4 * G 2 5 * P 4 * Ui * Ui * e + 2 * D 3 5 * P 1 * Q 4 * Ui * Ui * e + 2 * D 3 5 * Q 2 * Ui * Ui + 2 * G 3 2 * P 3 * Ui * Ui + 2 * G 3 2 * P 4 * P 4 * Ui * Ui * e + 2 * G 3 2 * P 5 * Ui * Ui + 2 * G 3 4 * P 1 * P 5 * Ui * Ui * e + 2 * G 3 5 * P 2 * P 3 * Ui * Ui * e + 4 * D 3 4 * P 4 * Q 2 * Ui * Ui * e + D 3 1 * G 1 5 * Ui * Ui + D 3 1 * G 2 2 * P 4 * Ui * Ui * e + D 3 1 * G 3 2 * P 5 * Ui * Ui * e + D 3 1 * Q 4 * Ui * Ui * al + D 3 2 * G 1 4 * P 3 * Ui * Ui * e + D 3 2 * G 1 5 * P 4 * Ui * Ui * e + D 3 2 * G 2 2 * Ui * Ui + D 3 2 * P 3 * Q 0 * Ui * Ui * al * e + D 3 2 * P 3 * Q 3 * Ui * Ui * al * e + D 3 2 * P 3 * Ui * Ui * al * al + D 3 2 * P 4 * Q 4 * Ui * Ui * al * e + D 3 3 * G 1 4 * P 2 * Ui * Ui * e + D 3 3 * G 2 5 * Ui * Ui + D 3 3 * G 3 4 * P 5 * Ui * Ui * e + D 3 3 * P 2 * Q 0 * Ui * Ui * al * e + D 3 3 * P 2 * Q 3 * Ui * Ui * al * e + D 3 3 * P 2 * Ui * Ui * al * al + D 3 3 * P 5 * Q 2 * Ui * Ui * al * e + D 3 4 * G 1 5 * P 2 * Ui * Ui * e + D 3 4 * G 2 2 * P 1 * Ui * Ui * e + D 3 4 * P 2 * Q 4 * Ui * Ui * al * e + D 3 5 * G 2 5 * Ui * Ui + D 3 5 * G 3 2 * P 1 * Ui * Ui * e + D 3 5 * G 3 4 * P 3 * Ui * Ui * e + D 3 5 * P 3 * Q 2 * Ui * Ui * al * e + G 3 0 * P 2 * P 3 * Ui * Ui * al * e + G 3 2 * P 3 * P 5 * Ui * Ui * al * e + G 3 3 * P 2 * P 3 * Ui * Ui * al * e + G 3 4 * P 1 * Ui * Ui * al + G 3 4 * P 2 * P 4 * Ui * Ui * al * e + GG 3 1 4 * P 2 * P 3 * Ui * Ui * e + GG 3 1 5 * P 1 * Ui * Ui + GG 3 1 5 * P 2 * P 4 * Ui * Ui * e + GG 3 2 2 * P 1 * P 4 * Ui * Ui * e + GG 3 2 2 * P 2 * Ui * Ui + GG 3 2 5 * P 3 * Ui * Ui + GG 3 2 5 * P 4 * P 4 * Ui * Ui * e + GG 3 2 5 * P 5 * Ui * Ui + GG 3 3 2 * P 1 * P 5 * Ui * Ui * e + GG 3 3 4 * P 3 * P 5 * Ui * Ui * e - 2 * D 3 1 * P 4 * Q 5 * Ui * Ui * e - 2 * D 3 1 * P 4 * Ui * Ui * al - 2 * D 3 1 * Q 4 * Ui * Ui - 2 * D 3 2 * P 4 * Q 4 * Ui * Ui * e - 2 * D 3 2 * Q 5 * Ui * Ui - 2 * D 3 3 * P 5 * Q 2 * Ui * Ui * e - 2 * D 3 4 * G 3 4 * P 4 * Ui * Ui * e - 2 * D 3 4 * P 1 * Q 5 * Ui * Ui * e - 2 * D 3 4 * P 1 * Ui * Ui * al - 2 * D 3 4 * P 2 * Q 4 * Ui * Ui * e - 2 * D 3 4 * P 4 * Q 2 * Ui * Ui * al * e - 2 * D 3 5 * P 3 * Q 2 * Ui * Ui * e - 2 * G 3 2 * P 3 * P 5 * Ui * Ui * e - 2 * G 3 4 * P 1 * Ui * Ui - 2 * G 3 4 * P 2 * P 4 * Ui * Ui * e - 2 * G 3 5 * P 1 * P 4 * Ui * Ui * e - 2 * G 3 5 * P 2 * Ui * Ui - D 3 1 * G 1 4 * P 4 * Ui * Ui * e - D 3 1 * G 1 5 * P 5 * Ui * Ui * e - D 3 1 * G 3 2 * Ui * Ui - D 3 1 * P 4 * Q 0 * Ui * Ui * al * e - D 3 1 * P 4 * Q 3 * Ui * Ui * al * e - D 3 1 * P 4 * Ui * Ui * al * al - D 3 1 * P 5 * Q 4 * Ui * Ui * al * e - D 3 2 * G 1 4 * Ui * Ui - D 3 2 * G 2 2 * P 3 * Ui * Ui * e - D 3 2 * G 3 2 * P 4 * Ui * Ui * e - D 3 2 * Q 0 * Ui * Ui * al - D 3 2 * Q 3 * Ui * Ui * al - D 3 3 * G 2 2 * P 2 * Ui * Ui * e - D 3 3 * G 2 5 * P 5 * Ui * Ui * e - D 3 3 * G 3 4 * Ui * Ui - D 3 3 * Q 2 * Ui * Ui * al - D 3 4 * G 1 4 * P 1 * Ui * Ui * e - D 3 4 * G 3 2 * P 2 * Ui * Ui * e - D 3 4 * P 1 * Q 0 * Ui * Ui * al * e - D 3 4 * P 1 * Q 3 * Ui * Ui * al * e - D 3 4 * P 1 * Ui * Ui * al * al - D 3 5 * G 1 5 * P 1 * Ui * Ui * e - D 3 5 * G 2 5 * P 3 * Ui * Ui * e - D 3 5 * G 3 4 * Ui * Ui - D 3 5 * P 1 * Q 4 * Ui * Ui * al * e - D 3 5 * Q 2 * Ui * Ui * al - G 3 0 * P 1 * P 4 * Ui * Ui * al * e - G 3 0 * P 2 * Ui * Ui * al - G 3 2 * P 3 * Ui * Ui * al - G 3 2 * P 4 * P 4 * Ui * Ui * al * e - G 3 2 * P 5 * Ui * Ui * al - G 3 3 * P 1 * P 4 * Ui * Ui * al * e - G 3 3 * P 2 * Ui * Ui * al - G 3 4 * P 1 * P 5 * Ui * Ui * al * e - GG 3 1 4 * P 1 * P 4 * Ui * Ui * e - GG 3 1 4 * P 2 * Ui * Ui - GG 3 1 5 * P 1 * P 5 * Ui * Ui * e - GG 3 2 2 * P 2 * P 3 * Ui * Ui * e - GG 3 2 5 * P 3 * P 5 * Ui * Ui * e - GG 3 3 2 * P 1 * Ui * Ui - GG 3 3 2 * P 2 * P 4 * Ui * Ui * e - GG 3 3 4 * P 3 * Ui * Ui - GG 3 3 4 * P 4 * P 4 * Ui * Ui * e - GG 3 3 4 * P 5 * Ui * Ui) * c.he
  · fr_calc dfu using (0 : R) * c.he

end tables

theorem ym10 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 1 0 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (-Ui * Ui * al1 * e) * r.dv1 + (Ui * Ui * al1 * e * hf) * r.dt 1 + (-Ui * Ui * e) * s.c0 1 0 + (-Ui * Ui * e) * s.c0 2 1 + (-Ui * Ui * e) * s.c0 3 2 + (Ui * Ui * e) * s.ddv1 0 + (D 1 0 * G 0 0 * Ui * Ui * hf + D 1 3 * G 0 0 * Ui * Ui * hf + D 1 5 * G 0 0 * Ui * Ui * hf + D 2 0 * G 0 1 * Ui * Ui * hf + D 2 3 * G 0 1 * Ui * Ui * hf + D 2 5 * G 0 1 * Ui * Ui * hf + D 3 0 * G 0 2 * Ui * Ui * hf + D 3 3 * G 0 2 * Ui * Ui * hf + D 3 5 * G 0 2 * Ui * Ui * hf + G 0 2 * Q 1 * Ui * Ui + G 0 4 * Q 3 * Ui * Ui + G 0 5 * Q 4 * Ui * Ui + P 1 * Q 2 * Ui * Ui * al1 + P 3 * Q 4 * Ui * Ui * al1 + P 4 * Q 5 * Ui * Ui * al1 - D 1 0 * P 0 * Ui * Ui * al1 * hf - D 1 3 * P 0 * Ui * Ui * al1 * hf - D 1 5 * P 0 * Ui * Ui * al1 * hf - D 2 0 * P 1 * Ui * Ui * al1 * hf - D 2 3 * P 1 * Ui * Ui * al1 * hf - D 2 5 * P 1 * Ui * Ui * al1 * hf - D 3 0 * P 2 * Ui * Ui * al1 * hf - D 3 3 * P 2 * Ui * Ui * al1 * hf - D 3 5 * P 2 * Ui * Ui * al1 * hf - G 0 1 * Q 2 * Ui * Ui - G 0 3 * Q 4 * Ui * Ui - G 0 4 * Q 5 * Ui * Ui - P 2 * Q 1 * Ui * Ui * al1 - P 4 * Q 3 * Ui * Ui * al1 - P 5 * Q 4 * Ui * Ui * al1) * c.he

theorem ym11 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 1 1 = Ui * Ui * ymb al al2 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 0) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (4 * Ui * Ui * al * al * e + 4 * Ui * Ui * al * e + Ui * Ui * al * al * al * e) * r.tr + (-2 * Ui * Ui * al * al * e - 6 * Ui * Ui * al * e) * s.tr + (-Ui * Ui * al1 * e * hf) * r.dt 0 + (Ui * Ui * e) * s.c12 1 + (-Ui * Ui * e) * s.c31 2 + (-Ui * Ui * e) * s.ddv1 1 + (2 * P 0 * Q 3 * Ui * Ui * al + 2 * P 0 * Q 5 * Ui * Ui * al + 2 * P 3 * Q 3 * Ui * Ui * al + 2 * P 4 * Q 4 * Ui * Ui * al * al + 2 * P 5 * Q 5 * Ui * Ui * al + 4 * P 4 * Q 4 * Ui * Ui * al + 4 * Q 4 * Q 4 * Ui * Ui + D 0 0 * P 0 * Ui * Ui * al1 * hf + D 0 3 * P 0 * Ui * Ui * al1 * hf + D 0 5 * P 0 * Ui * Ui * al1 * hf + D 2 0 * G 2 0 * Ui * Ui * hf + D 2 0 * Q 2 * Ui * Ui * al * hf + D 2 3 * G 2 0 * Ui * Ui * hf + D 2 3 * Q 2 * Ui * Ui * al * hf + D 2 5 * G 2 0 * Ui * Ui * hf + D 2 5 * Q 2 * Ui * Ui * al * hf + D 3 0 * G 3 0 * Ui * Ui * hf + D 3 0 * P 1 * Ui * Ui * al + D 3 0 * P 1 * Ui * Ui * al * al * hf + D 3 0 * Q 1 * Ui * Ui + D 3 3 * G 3 0 * Ui * Ui * hf + D 3 3 * P 1 * Ui * Ui * al + D 3 3 * P 1 * Ui * Ui * al * al * hf + D 3 3 * Q 1 * Ui * Ui + D 3 5 * G 3 0 * Ui * Ui * hf + D 3 5 * P 1 * Ui * Ui * al + D 3 5 * P 1 * Ui * Ui * al * al * hf + D 3 5 * Q 1 * Ui * Ui + G 1 3 * Q 4 * Ui * Ui + G 1 4 * Q 5 * Ui * Ui + G 2 2 * Q 3 * Ui * Ui + G 3 2 * Q 4 * Ui * Ui + P 0 * Q 3 * Ui * Ui * al * al + P 0 * Q 5 * Ui * Ui * al * al + P 3 * Q 3 * Ui * Ui * al * al + P 5 * Q 5 * Ui * Ui * al * al - 2 * Q 4 * Q 4 * Ui * Ui * al - 4 * Q 3 * Q 5 * Ui * Ui - D 0 0 * G 0 0 * Ui * Ui * hf - D 0 3 * G 0 0 * Ui * Ui * hf - D 0 5 * G 0 0 * Ui * Ui * hf - D 2 0 * G 1 1 * Ui * Ui * hf - D 2 0 * P 2 * Ui * Ui * al - D 2 0 * P 2 * Ui * Ui * al * al * hf - D 2 0 * Q 2 * Ui * Ui - D 2 3 * G 1 1 * Ui * Ui * hf - D 2 3 * P 2 * Ui * Ui * al - D 2 3 * P 2 * Ui * Ui * al * al * hf - D 2 3 * Q 2 * Ui * Ui - D 2 5 * G 1 1 * Ui * Ui * hf - D 2 5 * P 2 * Ui * Ui * al - D 2 5 * P 2 * Ui * Ui * al * al * hf - D 2 5 * Q 2 * Ui * Ui - D 3 0 * G 1 2 * Ui * Ui * hf - D 3 0 * Q 1 * Ui * Ui * al * hf - D 3 3 * G 1 2 * Ui * Ui * hf - D 3 3 * Q 1 * Ui * Ui * al * hf - D 3 5 * G 1 2 * Ui * Ui * hf - D 3 5 * Q 1 * Ui * Ui * al * hf - G 1 4 * Q 3 * Ui * Ui - G 1 5 * Q 4 * Ui * Ui - G 2 1 * Q 4 * Ui * Ui - G 3 1 * Q 5 * Ui * Ui - Q 0 * Q 3 * Ui * Ui * al - Q 0 * Q 5 * Ui * Ui * al - Q 3 * Q 3 * Ui * Ui * al - Q 5 * Q 5 * Ui * Ui * al) * c.he + (2 * P 0 * U1 * Ui * Ui * Ui * al1 * e + D 3 0 * P 1 * Ui * Ui * al * e * e + D 3 0 * Q 1 * Ui * Ui * e * e + D 3 3 * P 1 * Ui * Ui * al * e * e + D 3 3 * Q 1 * Ui * Ui * e * e + D 3 5 * P 1 * Ui * Ui * al * e * e + D 3 5 * Q 1 * Ui * Ui * e * e - 2 * G 0 0 * U1 * Ui * Ui * Ui * e - 2 * U1 * Ui * Ui * Ui * al1 - D 2 0 * P 2 * Ui * Ui * al * e * e - D 2 0 * Q 2 * Ui * Ui * e * e - D 2 3 * P 2 * Ui * Ui * al * e * e - D 2 3 * Q 2 * Ui * Ui * e * e - D 2 5 * P 2 * Ui * Ui * al * e * e - D 2 5 * Q 2 * Ui * Ui * e * e) * c.hh

theorem ym12 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 1 2 = 0 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 1) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.c12 0 + (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.c12 3 + (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.c12 5 + (2 * Ui * Ui * al * e + Ui * Ui * al * al * e) * r.dv3 + (Ui * Ui * al * al * e * hf * hf + Ui * Ui * al * e * hf) * r.ddt 1 2 + (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.ddt 2 1 + (2 * Ui * Ui * e - Ui * Ui * al * e) * s.dv3 + (-2 * Ui * Ui * e) * s.c12 0 + (Ui * Ui * e) * s.c23 2 + (-Ui * Ui * e) * s.c12 3 + (-Ui * Ui * e) * s.c12 5 + (-Ui * Ui * e) * s.ddv1 2 + (Ui * Ui * e) * s.ddt 1 2 + (-Ui * Ui * e) * s.ddt 2 1 + (2 * P 1 * Q 5 * Ui * Ui * al + 2 * Q 2 * Q 4 * Ui * Ui * al + 4 * Q 1 * Q 5 * Ui * Ui + D 0 0 * P 1 * Ui * Ui * al1 * hf + D 0 3 * P 1 * Ui * Ui * al1 * hf + D 0 5 * P 1 * Ui * Ui * al1 * hf + D 1 0 * G 1 1 * Ui * Ui * hf + D 1 0 * P 2 * Ui * Ui * al + D 1 0 * P 2 * Ui * Ui * al * al * hf + D 1 0 * Q 2 * Ui * Ui + D 1 3 * G 1 1 * Ui * Ui * hf + D 1 3 * P 2 * Ui * Ui * al + D 1 3 * P 2 * Ui * Ui * al * al * hf + D 1 3 * Q 2 * Ui * Ui + D 1 5 * G 1 1 * Ui * Ui * hf + D 1 5 * P 2 * Ui * Ui * al + D 1 5 * P 2 * Ui * Ui * al * al * hf + D 1 5 * Q 2 * Ui * Ui + D 3 0 * G 3 1 * Ui * Ui * hf + D 3 0 * P 3 * Ui * Ui * al + D 3 0 * P 3 * Ui * Ui * al * al * hf + D 3 0 * P 5 * Ui * Ui * al + D 3 0 * P 5 * Ui * Ui * al * al * hf + D 3 3 * G 3 1 * Ui * Ui * hf + D 3 3 * P 3 * Ui * Ui * al + D 3 3 * P 3 * Ui * Ui * al * al * hf + D 3 3 * P 5 * Ui * Ui * al + D 3 3 * P 5 * Ui * Ui * al * al * hf + D 3 5 * G 3 1 * Ui * Ui * hf + D 3 5 * P 3 * Ui * Ui * al + D 3 5 * P 3 * Ui * Ui * al * al * hf + D 3 5 * P 5 * Ui * Ui * al + D 3 5 * P 5 * Ui * Ui * al * al * hf + G 1 4 * Q 1 * Ui * Ui + G 2 1 * Q 2 * Ui * Ui + G 2 4 * Q 5 * Ui * Ui + G 3 4 * Q 4 * Ui * Ui + P 1 * Q 5 * Ui * Ui * al * al + Q 0 * Q 1 * Ui * Ui * al + Q 1 * Q 3 * Ui * Ui * al - 2 * P 0 * Q 1 * Ui * Ui * al - 2 * P 2 * Q 4 * Ui * Ui * al - 2 * P 3 * Q 1 * Ui * Ui * al - 2 * P 4 * Q 2 * Ui * Ui * al - 4 * Q 2 * Q 4 * Ui * Ui - D 0 0 * G 0 1 * Ui * Ui * hf - D 0 3 * G 0 1 * Ui * Ui * hf - D 0 5 * G 0 1 * Ui * Ui * hf - D 1 0 * G 2 0 * Ui * Ui * hf - D 1 0 * Q 2 * Ui * Ui * al * hf - D 1 3 * G 2 0 * Ui * Ui * hf - D 1 3 * Q 2 * Ui * Ui * al * hf - D 1 5 * G 2 0 * Ui * Ui * hf - D 1 5 * Q 2 * Ui * Ui * al * hf - D 3 0 * G 2 2 * Ui * Ui * hf - D 3 0 * Q 0 * Ui * Ui - D 3 0 * Q 3 * Ui * Ui * al * hf - D 3 0 * Q 5 * Ui * Ui * al * hf - D 3 3 * G 2 2 * Ui * Ui * hf - D 3 3 * Q 0 * Ui * Ui - D 3 3 * Q 3 * Ui * Ui * al * hf - D 3 3 * Q 5 * Ui * Ui * al * hf - D 3 5 * G 2 2 * Ui * Ui * hf - D 3 5 * Q 0 * Ui * Ui - D 3 5 * Q 3 * Ui * Ui * al * hf - D 3 5 * Q 5 * Ui * Ui * al * hf - G 1 3 * Q 2 * Ui * Ui - G 2 2 * Q 1 * Ui * Ui - G 2 5 * Q 4 * Ui * Ui - G 3 3 * Q 5 * Ui * Ui - P 0 * Q 1 * Ui * Ui * al * al - P 2 * Q 4 * Ui * Ui * al * al - P 3 * Q 1 * Ui * Ui * al * al - P 4 * Q 2 * Ui * Ui * al * al - Q 1 * Q 5 * Ui * Ui * al) * c.he + (2 * P 1 * U1 * Ui * Ui * Ui * al1 * e + D 1 0 * P 2 * Ui * Ui * al * e * e + D 1 0 * Q 2 * Ui * Ui * e * e + D 1 3 * P 2 * Ui * Ui * al * e * e + D 1 3 * Q 2 * Ui * Ui * e * e + D 1 5 * P 2 * Ui * Ui * al * e * e + D 1 5 * Q 2 * Ui * Ui * e * e + D 3 0 * P 3 * Ui * Ui * al * e * e + D 3 0 * P 5 * Ui * Ui * al * e * e + D 3 0 * Ui * Ui * al * al * e * hf + D 3 3 * P 3 * Ui * Ui * al * e * e + D 3 3 * P 5 * Ui * Ui * al * e * e + D 3 3 * Ui * Ui * al * al * e * hf + D 3 5 * P 3 * Ui * Ui * al * e * e + D 3 5 * P 5 * Ui * Ui * al * e * e + D 3 5 * Ui * Ui * al * al * e * hf - 2 * G 0 1 * U1 * Ui * Ui * Ui * e - D 3 0 * Q 0 * Ui * Ui * e * e - D 3 3 * Q 0 * Ui * Ui * e * e - D 3 5 * Q 0 * Ui * Ui * e * e) * c.hh

theorem ym13 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 1 3 = 0 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 2) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (-2 * Ui * Ui * al * e - Ui * Ui * al * al * e) * r.dv2 + (Ui * Ui * al * al * e * hf + Ui * Ui * al * e) * r.dt 2 + (Ui * Ui * al * e - 2 * Ui * Ui * e) * s.dv2 + (Ui * Ui * e) * s.c31 0 + (-Ui * Ui * e) * s.c23 1 + (-Ui * Ui * e) * s.ddv1 3 + (2 * Ui * Ui * e) * s.dt 2 + (2 * P 2 * Q 3 * Ui * Ui * al + 2 * Q 1 * Q 4 * Ui * Ui * al + 4 * Q 2 * Q 3 * Ui * Ui + D 0 0 * P 2 * Ui * Ui * al1 * hf + D 0 3 * P 2 * Ui * Ui * al1 * hf + D 0 5 * P 2 * Ui * Ui * al1 * hf + D 1 0 * G 1 2 * Ui * Ui * hf + D 1 0 * Q 1 * Ui * Ui * al * hf + D 1 3 * G 1 2 * Ui * Ui * hf + D 1 3 * Q 1 * Ui * Ui * al * hf + D 1 5 * G 1 2 * Ui * Ui * hf + D 1 5 * Q 1 * Ui * Ui * al * hf + D 2 0 * G 2 2 * Ui * Ui * hf + D 2 0 * Q 0 * Ui * Ui + D 2 0 * Q 3 * Ui * Ui * al * hf + D 2 0 * Q 5 * Ui * Ui * al * hf + D 2 3 * G 2 2 * Ui * Ui * hf + D 2 3 * Q 0 * Ui * Ui + D 2 3 * Q 3 * Ui * Ui * al * hf + D 2 3 * Q 5 * Ui * Ui * al * hf + D 2 5 * G 2 2 * Ui * Ui * hf + D 2 5 * Q 0 * Ui * Ui + D 2 5 * Q 3 * Ui * Ui * al * hf + D 2 5 * Q 5 * Ui * Ui * al * hf + G 1 5 * Q 1 * Ui * Ui + G 2 5 * Q 3 * Ui * Ui + G 3 1 * Q 2 * Ui * Ui + G 3 3 * Q 4 * Ui * Ui + P 2 * Q 3 * Ui * Ui * al * al + Q 0 * Q 2 * Ui * Ui * al + Q 2 * Q 5 * Ui * Ui * al - 2 * P 0 * Q 2 * Ui * Ui * al - 2 * P 1 * Q 4 * Ui * Ui * al - 2 * P 4 * Q 1 * Ui * Ui * al - 2 * P 5 * Q 2 * Ui * Ui * al - 4 * Q 1 * Q 4 * Ui * Ui - D 0 0 * G 0 2 * Ui * Ui * hf - D 0 3 * G 0 2 * Ui * Ui * hf - D 0 5 * G 0 2 * Ui * Ui * hf - D 1 0 * G 3 0 * Ui * Ui * hf - D 1 0 * P 1 * Ui * Ui * al - D 1 0 * P 1 * Ui * Ui * al * al * hf - D 1 0 * Q 1 * Ui * Ui - D 1 3 * G 3 0 * Ui * Ui * hf - D 1 3 * P 1 * Ui * Ui * al - D 1 3 * P 1 * Ui * Ui * al * al * hf - D 1 3 * Q 1 * Ui * Ui - D 1 5 * G 3 0 * Ui * Ui * hf - D 1 5 * P 1 * Ui * Ui * al - D 1 5 * P 1 * Ui * Ui * al * al * hf - D 1 5 * Q 1 * Ui * Ui - D 2 0 * G 3 1 * Ui * Ui * hf - D 2 0 * P 3 * Ui * Ui * al - D 2 0 * P 3 * Ui * Ui * al * al * hf - D 2 0 * P 5 * Ui * Ui * al - D 2 0 * P 5 * Ui * Ui * al * al * hf - D 2 3 * G 3 1 * Ui * Ui * hf - D 2 3 * P 3 * Ui * Ui * al - D 2 3 * P 3 * Ui * Ui * al * al * hf - D 2 3 * P 5 * Ui * Ui * al - D 2 3 * P 5 * Ui * Ui * al * al * hf - D 2 5 * G 3 1 * Ui * Ui * hf - D 2 5 * P 3 * Ui * Ui * al - D 2 5 * P 3 * Ui * Ui * al * al * hf - D 2 5 * P 5 * Ui * Ui * al - D 2 5 * P 5 * Ui * Ui * al * al * hf - G 1 4 * Q 2 * Ui * Ui - G 2 4 * Q 4 * Ui * Ui - G 3 2 * Q 1 * Ui * Ui - G 3 4 * Q 3 * Ui * Ui - P 0 * Q 2 * Ui * Ui * al * al - P 1 * Q 4 * Ui * Ui * al * al - P 4 * Q 1 * Ui * Ui * al * al - P 5 * Q 2 * Ui * Ui * al * al - Q 2 * Q 3 * Ui * Ui * al) * c.he + (2 * P 2 * U1 * Ui * Ui * Ui * al1 * e + D 2 0 * Q 0 * Ui * Ui * e * e + D 2 0 * Ui * Ui * al * e + D 2 3 * Q 0 * Ui * Ui * e * e + D 2 3 * Ui * Ui * al * e + D 2 5 * Q 0 * Ui * Ui * e * e + D 2 5 * Ui * Ui * al * e - 2 * G 0 2 * U1 * Ui * Ui * Ui * e - D 1 0 * P 1 * Ui * Ui * al * e * e - D 1 0 * Q 1 * Ui * Ui * e * e - D 1 3 * P 1 * Ui * Ui * al * e * e - D 1 3 * Q 1 * Ui * Ui * e * e - D 1 5 * P 1 * Ui * Ui * al * e * e - D 1 5 * Q 1 * Ui * Ui * e * e - D 2 0 * P 3 * Ui * Ui * al * e * e - D 2 0 * P 5 * Ui * Ui * al * e * e - D 2 3 * P 3 * Ui * Ui * al * e * e - D 2 3 * P 5 * Ui * Ui * al * e * e - D 2 5 * P 3 * Ui * Ui * al * e * e - D 2 5 * P 5 * Ui * Ui * al * e * e) * c.hh

theorem ym20 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 2 0 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (-Ui * Ui * al1 * e) * r.dv2 + (Ui * Ui * al1 * e * hf) * r.dt 2 + (-Ui * Ui * e) * s.c0 1 1 + (-Ui * Ui * e) * s.c0 2 3 + (-Ui * Ui * e) * s.c0 3 4 + (Ui * Ui * e) * s.ddv2 0 + (D 1 0 * G 0 1 * Ui * Ui * hf + D 1 3 * G 0 1 * Ui * Ui * hf + D 1 5 * G 0 1 * Ui * Ui * hf + D 2 0 * G 0 3 * Ui * Ui * hf + D 2 3 * G 0 3 * Ui * Ui * hf + D 2 5 * G 0 3 * Ui * Ui * hf + D 3 0 * G 0 4 * Ui * Ui * hf + D 3 3 * G 0 4 * Ui * Ui * hf + D 3 5 * G 0 4 * Ui * Ui * hf + G 0 0 * Q 2 * Ui * Ui + G 0 1 * Q 4 * Ui * Ui + G 0 2 * Q 5 * Ui * Ui + P 2 * Q 0 * Ui * Ui * al1 + P 4 * Q 1 * Ui * Ui * al1 + P 5 * Q 2 * Ui * Ui * al1 - D 1 0 * P 1 * Ui * Ui * al1 * hf - D 1 3 * P 1 * Ui * Ui * al1 * hf - D 1 5 * P 1 * Ui * Ui * al1 * hf - D 2 0 * P 3 * Ui * Ui * al1 * hf - D 2 3 * P 3 * Ui * Ui * al1 * hf - D 2 5 * P 3 * Ui * Ui * al1 * hf - D 3 0 * P 4 * Ui * Ui * al1 * hf - D 3 3 * P 4 * Ui * Ui * al1 * hf - D 3 5 * P 4 * Ui * Ui * al1 * hf - G 0 2 * Q 0 * Ui * Ui - G 0 4 * Q 1 * Ui * Ui - G 0 5 * Q 2 * Ui * Ui - P 0 * Q 2 * Ui * Ui * al1 - P 1 * Q 4 * Ui * Ui * al1 - P 2 * Q 5 * Ui * Ui * al1) * c.he

theorem ym21 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 2 1 = 0 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 1) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.c12 0 + (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.c12 3 + (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.c12 5 + (Ui * Ui * al * al * e * hf * hf + Ui * Ui * al * e * hf) * r.ddt 1 2 + (-Ui * Ui * al * al * e * hf * hf - Ui * Ui * al * e * hf) * r.ddt 2 1 + (Ui * Ui * al * e) * s.c12 0 + (Ui * Ui * al * e + Ui * Ui * e) * s.c12 3 + (Ui * Ui * al * e) * s.c12 5 + (-Ui * Ui * al * e) * s.dv3 + (-Ui * Ui * al * e) * s.ddt 1 2 + (Ui * Ui * al * e) * s.ddt 2 1 + (-Ui * Ui * e) * s.c31 4 + (-Ui * Ui * e) * s.ddv2 1 + (2 * P 1 * Q 5 * Ui * Ui * al + 2 * Q 2 * Q 4 * Ui * Ui * al + 4 * Q 1 * Q 5 * Ui * Ui + D 0 0 * P 1 * Ui * Ui * al1 * hf + D 0 3 * P 1 * Ui * Ui * al1 * hf + D 0 5 * P 1 * Ui * Ui * al1 * hf + D 2 0 * G 2 1 * Ui * Ui * hf + D 2 0 * Q 4 * Ui * Ui * al * hf + D 2 3 * G 2 1 * Ui * Ui * hf + D 2 3 * Q 4 * Ui * Ui * al * hf + D 2 5 * G 2 1 * Ui * Ui * hf + D 2 5 * Q 4 * Ui * Ui * al * hf + D 3 0 * G 3 1 * Ui * Ui * hf + D 3 0 * Q 0 * Ui * Ui * al * hf + D 3 0 * Q 3 * Ui * Ui + D 3 0 * Q 5 * Ui * Ui * al * hf + D 3 3 * G 3 1 * Ui * Ui * hf + D 3 3 * Q 0 * Ui * Ui * al * hf + D 3 3 * Q 3 * Ui * Ui + D 3 3 * Q 5 * Ui * Ui * al * hf + D 3 5 * G 3 1 * Ui * Ui * hf + D 3 5 * Q 0 * Ui * Ui * al * hf + D 3 5 * Q 3 * Ui * Ui + D 3 5 * Q 5 * Ui * Ui * al * hf + G 1 4 * Q 1 * Ui * Ui + G 1 5 * Q 2 * Ui * Ui + G 2 0 * Q 4 * Ui * Ui + G 3 0 * Q 5 * Ui * Ui + P 1 * Q 5 * Ui * Ui * al * al + Q 0 * Q 1 * Ui * Ui * al + Q 1 * Q 3 * Ui * Ui * al - 2 * P 0 * Q 1 * Ui * Ui * al - 2 * P 2 * Q 4 * Ui * Ui * al - 2 * P 3 * Q 1 * Ui * Ui * al - 2 * P 4 * Q 2 * Ui * Ui * al - 4 * Q 2 * Q 4 * Ui * Ui - D 0 0 * G 0 1 * Ui * Ui * hf - D 0 3 * G 0 1 * Ui * Ui * hf - D 0 5 * G 0 1 * Ui * Ui * hf - D 2 0 * G 1 3 * Ui * Ui * hf - D 2 0 * P 4 * Ui * Ui * al - D 2 0 * P 4 * Ui * Ui * al * al * hf - D 2 0 * Q 4 * Ui * Ui - D 2 3 * G 1 3 * Ui * Ui * hf - D 2 3 * P 4 * Ui * Ui * al - D 2 3 * P 4 * Ui * Ui * al * al * hf - D 2 3 * Q 4 * Ui * Ui - D 2 5 * G 1 3 * Ui * Ui * hf - D 2 5 * P 4 * Ui * Ui * al - D 2 5 * P 4 * Ui * Ui * al * al * hf - D 2 5 * Q 4 * Ui * Ui - D 3 0 * G 1 4 * Ui * Ui * hf - D 3 0 * P 0 * Ui * Ui * al - D 3 0 * P 0 * Ui * Ui * al * al * hf - D 3 0 * P 5 * Ui * Ui * al - D 3 0 * P 5 * Ui * Ui * al * al * hf - D 3 3 * G 1 4 * Ui * Ui * hf - D 3 3 * P 0 * Ui * Ui * al - D 3 3 * P 0 * Ui * Ui * al * al * hf - D 3 3 * P 5 * Ui * Ui * al - D 3 3 * P 5 * Ui * Ui * al * al * hf - D 3 5 * G 1 4 * Ui * Ui * hf - D 3 5 * P 0 * Ui * Ui * al - D 3 5 * P 0 * Ui * Ui * al * al * hf - D 3 5 * P 5 * Ui * Ui * al - D 3 5 * P 5 * Ui * Ui * al * al * hf - G 1 1 * Q 4 * Ui * Ui - G 1 2 * Q 5 * Ui * Ui - G 2 2 * Q 1 * Ui * Ui - G 3 2 * Q 2 * Ui * Ui - P 0 * Q 1 * Ui * Ui * al * al - P 2 * Q 4 * Ui * Ui * al * al - P 3 * Q 1 * Ui * Ui * al * al - P 4 * Q 2 * Ui * Ui * al * al - Q 1 * Q 5 * Ui * Ui * al) * c.he + (2 * D 3 0 * Ui * Ui * al * e + 2 * D 3 3 * Ui * Ui * al * e + 2 * D 3 5 * Ui * Ui * al * e + 2 * P 1 * U1 * Ui * Ui * Ui * al1 * e + D 3 0 * Q 3 * Ui * Ui * e * e + D 3 0 * Ui * Ui * al * al * e + D 3 0 * Ui * Ui * al * al * e * hf + D 3 3 * Q 3 * Ui * Ui * e * e + D 3 3 * Ui * Ui * al * al * e + D 3 3 * Ui * Ui * al * al * e * hf + D 3 5 * Q 3 * Ui * Ui * e * e + D 3 5 * Ui * Ui * al * al * e + D 3 5 * Ui * Ui * al * al * e * hf - 2 * G 0 1 * U1 * Ui * Ui * Ui * e - D 2 0 * P 4 * Ui * Ui * al * e * e - D 2 0 * Q 4 * Ui * Ui * e * e - D 2 3 * P 4 * Ui * Ui * al * e * e - D 2 3 * Q 4 * Ui * Ui * e * e - D 2 5 * P 4 * Ui * Ui * al * e * e - D 2 5 * Q 4 * Ui * Ui * e * e - D 3 0 * P 0 * Ui * Ui * al * e * e - D 3 0 * P 5 * Ui * Ui * al * e * e - D 3 3 * P 0 * Ui * Ui * al * e * e - D 3 3 * P 5 * Ui * Ui * al * e * e - D 3 5 * P 0 * Ui * Ui * al * e * e - D 3 5 * P 5 * Ui * Ui * al * e * e) * c.hh

theorem ym22 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 2 2 = Ui * Ui * ymb al al2 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 3) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (4 * Ui * Ui * al * al * e + 4 * Ui * Ui * al * e + Ui * Ui * al * al * al * e) * r.tr + (-2 * Ui * Ui * al * al * e - 6 * Ui * Ui * al * e) * s.tr + (-Ui * Ui * al1 * e * hf) * r.dt 0 + (-Ui * Ui * e) * s.c12 1 + (Ui * Ui * e) * s.c23 4 + (-Ui * Ui * e) * s.ddv2 2 + (2 * P 0 * Q 0 * Ui * Ui * al + 2 * P 2 * Q 2 * Ui * Ui * al * al + 2 * P 3 * Q 0 * Ui * Ui * al + 2 * P 3 * Q 5 * Ui * Ui * al + 2 * P 5 * Q 5 * Ui * Ui * al + 4 * P 2 * Q 2 * Ui * Ui * al + 4 * Q 2 * Q 2 * Ui * Ui + D 0 0 * P 3 * Ui * Ui * al1 * hf + D 0 3 * P 3 * Ui * Ui * al1 * hf + D 0 5 * P 3 * Ui * Ui * al1 * hf + D 1 0 * G 1 3 * Ui * Ui * hf + D 1 0 * P 4 * Ui * Ui * al + D 1 0 * P 4 * Ui * Ui * al * al * hf + D 1 0 * Q 4 * Ui * Ui + D 1 3 * G 1 3 * Ui * Ui * hf + D 1 3 * P 4 * Ui * Ui * al + D 1 3 * P 4 * Ui * Ui * al * al * hf + D 1 3 * Q 4 * Ui * Ui + D 1 5 * G 1 3 * Ui * Ui * hf + D 1 5 * P 4 * Ui * Ui * al + D 1 5 * P 4 * Ui * Ui * al * al * hf + D 1 5 * Q 4 * Ui * Ui + D 3 0 * G 3 3 * Ui * Ui * hf + D 3 0 * Q 1 * Ui * Ui * al * hf + D 3 3 * G 3 3 * Ui * Ui * hf + D 3 3 * Q 1 * Ui * Ui * al * hf + D 3 5 * G 3 3 * Ui * Ui * hf + D 3 5 * Q 1 * Ui * Ui * al * hf + G 1 1 * Q 2 * Ui * Ui + G 2 2 * Q 0 * Ui * Ui + G 2 5 * Q 2 * Ui * Ui + G 3 1 * Q 5 * Ui * Ui + P 0 * Q 0 * Ui * Ui * al * al + P 3 * Q 0 * Ui * Ui * al * al + P 3 * Q 5 * Ui * Ui * al * al + P 5 * Q 5 * Ui * Ui * al * al - 2 * Q 2 * Q 2 * Ui * Ui * al - 4 * Q 0 * Q 5 * Ui * Ui - D 0 0 * G 0 3 * Ui * Ui * hf - D 0 3 * G 0 3 * Ui * Ui * hf - D 0 5 * G 0 3 * Ui * Ui * hf - D 1 0 * G 2 1 * Ui * Ui * hf - D 1 0 * Q 4 * Ui * Ui * al * hf - D 1 3 * G 2 1 * Ui * Ui * hf - D 1 3 * Q 4 * Ui * Ui * al * hf - D 1 5 * G 2 1 * Ui * Ui * hf - D 1 5 * Q 4 * Ui * Ui * al * hf - D 3 0 * G 2 4 * Ui * Ui * hf - D 3 0 * P 1 * Ui * Ui * al - D 3 0 * P 1 * Ui * Ui * al * al * hf - D 3 0 * Q 1 * Ui * Ui - D 3 3 * G 2 4 * Ui * Ui * hf - D 3 3 * P 1 * Ui * Ui * al - D 3 3 * P 1 * Ui * Ui * al * al * hf - D 3 3 * Q 1 * Ui * Ui - D 3 5 * G 2 4 * Ui * Ui * hf - D 3 5 * P 1 * Ui * Ui * al - D 3 5 * P 1 * Ui * Ui * al * al * hf - D 3 5 * Q 1 * Ui * Ui - G 1 4 * Q 0 * Ui * Ui - G 2 0 * Q 2 * Ui * Ui - G 2 2 * Q 5 * Ui * Ui - G 3 4 * Q 2 * Ui * Ui - Q 0 * Q 0 * Ui * Ui * al - Q 0 * Q 3 * Ui * Ui * al - Q 3 * Q 5 * Ui * Ui * al - Q 5 * Q 5 * Ui * Ui * al) * c.he + (2 * P 3 * U1 * Ui * Ui * Ui * al1 * e + D 1 0 * P 4 * Ui * Ui * al * e * e + D 1 0 * Q 4 * Ui * Ui * e * e + D 1 3 * P 4 * Ui * Ui * al * e * e + D 1 3 * Q 4 * Ui * Ui * e * e + D 1 5 * P 4 * Ui * Ui * al * e * e + D 1 5 * Q 4 * Ui * Ui * e * e - 2 * G 0 3 * U1 * Ui * Ui * Ui * e - 2 * U1 * Ui * Ui * Ui * al1 - D 3 0 * P 1 * Ui * Ui * al * e * e - D 3 0 * Q 1 * Ui * Ui * e * e - D 3 3 * P 1 * Ui * Ui * al * e * e - D 3 3 * Q 1 * Ui * Ui * e * e - D 3 5 * P 1 * Ui * Ui * al * e * e - D 3 5 * Q 1 * Ui * Ui * e * e) * c.hh

theorem ym23 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 2 3 = 0 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 4) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (2 * Ui * Ui * al * e + Ui * Ui * al * al * e) * r.dv1 + (-Ui * Ui * al * al * e * hf - Ui * Ui * al * e) * r.dt 1 + (2 * Ui * Ui * e - Ui * Ui * al * e) * s.dv1 + (Ui * Ui * e) * s.c31 1 + (-Ui * Ui * e) * s.c23 3 + (-Ui * Ui * e) * s.ddv2 3 + (-2 * Ui * Ui * e) * s.dt 1 + (2 * P 4 * Q 0 * Ui * Ui * al + 2 * Q 1 * Q 2 * Ui * Ui * al + 4 * Q 0 * Q 4 * Ui * Ui + D 0 0 * P 4 * Ui * Ui * al1 * hf + D 0 3 * P 4 * Ui * Ui * al1 * hf + D 0 5 * P 4 * Ui * Ui * al1 * hf + D 1 0 * G 1 4 * Ui * Ui * hf + D 1 0 * P 0 * Ui * Ui * al + D 1 0 * P 0 * Ui * Ui * al * al * hf + D 1 0 * P 5 * Ui * Ui * al + D 1 0 * P 5 * Ui * Ui * al * al * hf + D 1 3 * G 1 4 * Ui * Ui * hf + D 1 3 * P 0 * Ui * Ui * al + D 1 3 * P 0 * Ui * Ui * al * al * hf + D 1 3 * P 5 * Ui * Ui * al + D 1 3 * P 5 * Ui * Ui * al * al * hf + D 1 5 * G 1 4 * Ui * Ui * hf + D 1 5 * P 0 * Ui * Ui * al + D 1 5 * P 0 * Ui * Ui * al * al * hf + D 1 5 * P 5 * Ui * Ui * al + D 1 5 * P 5 * Ui * Ui * al * al * hf + D 2 0 * G 2 4 * Ui * Ui * hf + D 2 0 * P 1 * Ui * Ui * al + D 2 0 * P 1 * Ui * Ui * al * al * hf + D 2 0 * Q 1 * Ui * Ui + D 2 3 * G 2 4 * Ui * Ui * hf + D 2 3 * P 1 * Ui * Ui * al + D 2 3 * P 1 * Ui * Ui * al * al * hf + D 2 3 * Q 1 * Ui * Ui + D 2 5 * G 2 4 * Ui * Ui * hf + D 2 5 * P 1 * Ui * Ui * al + D 2 5 * P 1 * Ui * Ui * al * al * hf + D 2 5 * Q 1 * Ui * Ui + G 1 2 * Q 2 * Ui * Ui + G 2 2 * Q 4 * Ui * Ui + G 3 2 * Q 0 * Ui * Ui + G 3 4 * Q 1 * Ui * Ui + P 4 * Q 0 * Ui * Ui * al * al + Q 3 * Q 4 * Ui * Ui * al + Q 4 * Q 5 * Ui * Ui * al - 2 * P 1 * Q 2 * Ui * Ui * al - 2 * P 2 * Q 1 * Ui * Ui * al - 2 * P 3 * Q 4 * Ui * Ui * al - 2 * P 5 * Q 4 * Ui * Ui * al - 4 * Q 1 * Q 2 * Ui * Ui - D 0 0 * G 0 4 * Ui * Ui * hf - D 0 3 * G 0 4 * Ui * Ui * hf - D 0 5 * G 0 4 * Ui * Ui * hf - D 1 0 * G 3 1 * Ui * Ui * hf - D 1 0 * Q 0 * Ui * Ui * al * hf - D 1 0 * Q 3 * Ui * Ui - D 1 0 * Q 5 * Ui * Ui * al * hf - D 1 3 * G 3 1 * Ui * Ui * hf - D 1 3 * Q 0 * Ui * Ui * al * hf - D 1 3 * Q 3 * Ui * Ui - D 1 3 * Q 5 * Ui * Ui * al * hf - D 1 5 * G 3 1 * Ui * Ui * hf - D 1 5 * Q 0 * Ui * Ui * al * hf - D 1 5 * Q 3 * Ui * Ui - D 1 5 * Q 5 * Ui * Ui * al * hf - D 2 0 * G 3 3 * Ui * Ui * hf - D 2 0 * Q 1 * Ui * Ui * al * hf - D 2 3 * G 3 3 * Ui * Ui * hf - D 2 3 * Q 1 * Ui * Ui * al * hf - D 2 5 * G 3 3 * Ui * Ui * hf - D 2 5 * Q 1 * Ui * Ui * al * hf - G 1 5 * Q 0 * Ui * Ui - G 2 5 * Q 1 * Ui * Ui - G 3 0 * Q 2 * Ui * Ui - G 3 1 * Q 4 * Ui * Ui - P 1 * Q 2 * Ui * Ui * al * al - P 2 * Q 1 * Ui * Ui * al * al - P 3 * Q 4 * Ui * Ui * al * al - P 5 * Q 4 * Ui * Ui * al * al - Q 0 * Q 4 * Ui * Ui * al) * c.he + (2 * P 4 * U1 * Ui * Ui * Ui * al1 * e + D 1 0 * P 0 * Ui * Ui * al * e * e + D 1 0 * P 5 * Ui * Ui * al * e * e + D 1 3 * P 0 * Ui * Ui * al * e * e + D 1 3 * P 5 * Ui * Ui * al * e * e + D 1 5 * P 0 * Ui * Ui * al * e * e + D 1 5 * P 5 * Ui * Ui * al * e * e + D 2 0 * P 1 * Ui * Ui * al * e * e + D 2 0 * Q 1 * Ui * Ui * e * e + D 2 3 * P 1 * Ui * Ui * al * e * e + D 2 3 * Q 1 * Ui * Ui * e * e + D 2 5 * P 1 * Ui * Ui * al * e * e + D 2 5 * Q 1 * Ui * Ui * e * e - 2 * G 0 4 * U1 * Ui * Ui * Ui * e - D 1 0 * Q 3 * Ui * Ui * e * e - D 1 0 * Ui * Ui * al * e - D 1 3 * Q 3 * Ui * Ui * e * e - D 1 3 * Ui * Ui * al * e - D 1 5 * Q 3 * Ui * Ui * e * e - D 1 5 * Ui * Ui * al * e) * c.hh

theorem ym30 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 3 0 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (Ui * Ui * al1 * e * hf * hf) * r.c12 0 + (Ui * Ui * al1 * e * hf * hf) * r.c12 3 + (Ui * Ui * al1 * e * hf * hf) * r.c12 5 + (-Ui * Ui * al1 * e) * r.dv3 + (-Ui * Ui * al1 * e * hf * hf) * r.ddt 1 2 + (Ui * Ui * al1 * e * hf * hf) * r.ddt 2 1 + (-Ui * Ui * e) * s.c0 1 2 + (-Ui * Ui * e) * s.c0 2 4 + (-Ui * Ui * e) * s.c0 3 5 + (Ui * Ui * e) * s.ddv3 0 + (D 1 0 * G 0 2 * Ui * Ui * hf + D 1 3 * G 0 2 * Ui * Ui * hf + D 1 5 * G 0 2 * Ui * Ui * hf + D 2 0 * G 0 4 * Ui * Ui * hf + D 2 3 * G 0 4 * Ui * Ui * hf + D 2 5 * G 0 4 * Ui * Ui * hf + D 3 0 * G 0 5 * Ui * Ui * hf + D 3 3 * G 0 5 * Ui * Ui * hf + D 3 5 * G 0 5 * Ui * Ui * hf + G 0 1 * Q 0 * Ui * Ui + G 0 3 * Q 1 * Ui * Ui + G 0 4 * Q 2 * Ui * Ui + P 0 * Q 1 * Ui * Ui * al1 + P 1 * Q 3 * Ui * Ui * al1 + P 2 * Q 4 * Ui * Ui * al1 - D 1 0 * P 2 * Ui * Ui * al1 * hf - D 1 3 * P 2 * Ui * Ui * al1 * hf - D 1 5 * P 2 * Ui * Ui * al1 * hf - D 2 0 * P 4 * Ui * Ui * al1 * hf - D 2 3 * P 4 * Ui * Ui * al1 * hf - D 2 5 * P 4 * Ui * Ui * al1 * hf - D 3 0 * P 5 * Ui * Ui * al1 * hf - D 3 3 * P 5 * Ui * Ui * al1 * hf - D 3 5 * P 5 * Ui * Ui * al1 * hf - G 0 0 * Q 1 * Ui * Ui - G 0 1 * Q 3 * Ui * Ui - G 0 2 * Q 4 * Ui * Ui - P 1 * Q 0 * Ui * Ui * al1 - P 3 * Q 1 * Ui * Ui * al1 - P 4 * Q 2 * Ui * Ui * al1) * c.he + (-D 3 0 * Ui * Ui * al1 * e * hf - D 3 3 * Ui * Ui * al1 * e * hf - D 3 5 * Ui * Ui * al1 * e * hf) * c.hh

theorem ym31 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 3 1 = 0 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 2) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (Ui * Ui * al * al * e * hf + Ui * Ui * al * e) * r.dt 2 + (Ui * Ui * al * e) * s.dv2 + (-2 * Ui * Ui * al * e) * s.dt 2 + (Ui * Ui * e) * s.c12 4 + (-Ui * Ui * e) * s.c31 5 + (-Ui * Ui * e) * s.ddv3 1 + (2 * P 2 * Q 3 * Ui * Ui * al + 2 * Q 1 * Q 4 * Ui * Ui * al + 4 * Q 2 * Q 3 * Ui * Ui + D 0 0 * P 2 * Ui * Ui * al1 * hf + D 0 3 * P 2 * Ui * Ui * al1 * hf + D 0 5 * P 2 * Ui * Ui * al1 * hf + D 2 0 * G 2 2 * Ui * Ui * hf + D 2 0 * P 0 * Ui * Ui * al + D 2 0 * P 0 * Ui * Ui * al * al * hf + D 2 0 * P 3 * Ui * Ui * al + D 2 0 * P 3 * Ui * Ui * al * al * hf + D 2 3 * G 2 2 * Ui * Ui * hf + D 2 3 * P 0 * Ui * Ui * al + D 2 3 * P 0 * Ui * Ui * al * al * hf + D 2 3 * P 3 * Ui * Ui * al + D 2 3 * P 3 * Ui * Ui * al * al * hf + D 2 5 * G 2 2 * Ui * Ui * hf + D 2 5 * P 0 * Ui * Ui * al + D 2 5 * P 0 * Ui * Ui * al * al * hf + D 2 5 * P 3 * Ui * Ui * al + D 2 5 * P 3 * Ui * Ui * al * al * hf + D 3 0 * G 3 2 * Ui * Ui * hf + D 3 0 * P 4 * Ui * Ui * al + D 3 0 * P 4 * Ui * Ui * al * al * hf + D 3 0 * Q 4 * Ui * Ui + D 3 3 * G 3 2 * Ui * Ui * hf + D 3 3 * P 4 * Ui * Ui * al + D 3 3 * P 4 * Ui * Ui * al * al * hf + D 3 3 * Q 4 * Ui * Ui + D 3 5 * G 3 2 * Ui * Ui * hf + D 3 5 * P 4 * Ui * Ui * al + D 3 5 * P 4 * Ui * Ui * al * al * hf + D 3 5 * Q 4 * Ui * Ui + G 1 1 * Q 3 * Ui * Ui + G 1 2 * Q 4 * Ui * Ui + G 2 1 * Q 1 * Ui * Ui + G 3 1 * Q 2 * Ui * Ui + P 2 * Q 3 * Ui * Ui * al * al + Q 0 * Q 2 * Ui * Ui * al + Q 2 * Q 5 * Ui * Ui * al - 2 * P 0 * Q 2 * Ui * Ui * al - 2 * P 1 * Q 4 * Ui * Ui * al - 2 * P 4 * Q 1 * Ui * Ui * al - 2 * P 5 * Q 2 * Ui * Ui * al - 4 * Q 1 * Q 4 * Ui * Ui - D 0 0 * G 0 2 * Ui * Ui * hf - D 0 3 * G 0 2 * Ui * Ui * hf - D 0 5 * G 0 2 * Ui * Ui * hf - D 2 0 * G 1 4 * Ui * Ui * hf - D 2 0 * Q 0 * Ui * Ui * al * hf - D 2 0 * Q 3 * Ui * Ui * al * hf - D 2 0 * Q 5 * Ui * Ui - D 2 3 * G 1 4 * Ui * Ui * hf - D 2 3 * Q 0 * Ui * Ui * al * hf - D 2 3 * Q 3 * Ui * Ui * al * hf - D 2 3 * Q 5 * Ui * Ui - D 2 5 * G 1 4 * Ui * Ui * hf - D 2 5 * Q 0 * Ui * Ui * al * hf - D 2 5 * Q 3 * Ui * Ui * al * hf - D 2 5 * Q 5 * Ui * Ui - D 3 0 * G 1 5 * Ui * Ui * hf - D 3 0 * Q 4 * Ui * Ui * al * hf - D 3 3 * G 1 5 * Ui * Ui * hf - D 3 3 * Q 4 * Ui * Ui * al * hf - D 3 5 * G 1 5 * Ui * Ui * hf - D 3 5 * Q 4 * Ui * Ui * al * hf - G 1 3 * Q 1 * Ui * Ui - G 1 4 * Q 2 * Ui * Ui - G 2 0 * Q 3 * Ui * Ui - G 3 0 * Q 4 * Ui * Ui - P 0 * Q 2 * Ui * Ui * al * al - P 1 * Q 4 * Ui * Ui * al * al - P 4 * Q 1 * Ui * Ui * al * al - P 5 * Q 2 * Ui * Ui * al * al - Q 2 * Q 3 * Ui * Ui * al) * c.he + (2 * P 2 * U1 * Ui * Ui * Ui * al1 * e + D 2 0 * P 0 * Ui * Ui * al * e * e + D 2 0 * P 3 * Ui * Ui * al * e * e + D 2 3 * P 0 * Ui * Ui * al * e * e + D 2 3 * P 3 * Ui * Ui * al * e * e + D 2 5 * P 0 * Ui * Ui * al * e * e + D 2 5 * P 3 * Ui * Ui * al * e * e + D 3 0 * P 4 * Ui * Ui * al * e * e + D 3 0 * Q 4 * Ui * Ui * e * e + D 3 3 * P 4 * Ui * Ui * al * e * e + D 3 3 * Q 4 * Ui * Ui * e * e + D 3 5 * P 4 * Ui * Ui * al * e * e + D 3 5 * Q 4 * Ui * Ui * e * e - 2 * G 0 2 * U1 * Ui * Ui * Ui * e - D 2 0 * Q 5 * Ui * Ui * e * e - D 2 0 * Ui * Ui * al * al * e - D 2 0 * Ui * Ui * al * e - D 2 3 * Q 5 * Ui * Ui * e * e - D 2 3 * Ui * Ui * al * al * e - D 2 3 * Ui * Ui * al * e - D 2 5 * Q 5 * Ui * Ui * e * e - D 2 5 * Ui * Ui * al * al * e - D 2 5 * Ui * Ui * al * e) * c.hh

theorem ym32 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 3 2 = 0 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 4) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (-Ui * Ui * al * al * e * hf - Ui * Ui * al * e) * r.dt 1 + (-Ui * Ui * al * e) * s.dv1 + (2 * Ui * Ui * al * e) * s.dt 1 + (-Ui * Ui * e) * s.c12 2 + (Ui * Ui * e) * s.c23 5 + (-Ui * Ui * e) * s.ddv3 2 + (2 * P 4 * Q 0 * Ui * Ui * al + 2 * Q 1 * Q 2 * Ui * Ui * al + 4 * Q 0 * Q 4 * Ui * Ui + D 0 0 * P 4 * Ui * Ui * al1 * hf + D 0 3 * P 4 * Ui * Ui * al1 * hf + D 0 5 * P 4 * Ui * Ui * al1 * hf + D 1 0 * G 1 4 * Ui * Ui * hf + D 1 0 * Q 0 * Ui * Ui * al * hf + D 1 0 * Q 3 * Ui * Ui * al * hf + D 1 0 * Q 5 * Ui * Ui + D 1 3 * G 1 4 * Ui * Ui * hf + D 1 3 * Q 0 * Ui * Ui * al * hf + D 1 3 * Q 3 * Ui * Ui * al * hf + D 1 3 * Q 5 * Ui * Ui + D 1 5 * G 1 4 * Ui * Ui * hf + D 1 5 * Q 0 * Ui * Ui * al * hf + D 1 5 * Q 3 * Ui * Ui * al * hf + D 1 5 * Q 5 * Ui * Ui + D 3 0 * G 3 4 * Ui * Ui * hf + D 3 0 * Q 2 * Ui * Ui * al * hf + D 3 3 * G 3 4 * Ui * Ui * hf + D 3 3 * Q 2 * Ui * Ui * al * hf + D 3 5 * G 3 4 * Ui * Ui * hf + D 3 5 * Q 2 * Ui * Ui * al * hf + G 1 3 * Q 0 * Ui * Ui + G 2 0 * Q 1 * Ui * Ui + G 2 2 * Q 4 * Ui * Ui + G 3 3 * Q 2 * Ui * Ui + P 4 * Q 0 * Ui * Ui * al * al + Q 3 * Q 4 * Ui * Ui * al + Q 4 * Q 5 * Ui * Ui * al - 2 * P 1 * Q 2 * Ui * Ui * al - 2 * P 2 * Q 1 * Ui * Ui * al - 2 * P 3 * Q 4 * Ui * Ui * al - 2 * P 5 * Q 4 * Ui * Ui * al - 4 * Q 1 * Q 2 * Ui * Ui - D 0 0 * G 0 4 * Ui * Ui * hf - D 0 3 * G 0 4 * Ui * Ui * hf - D 0 5 * G 0 4 * Ui * Ui * hf - D 1 0 * G 2 2 * Ui * Ui * hf - D 1 0 * P 0 * Ui * Ui * al - D 1 0 * P 0 * Ui * Ui * al * al * hf - D 1 0 * P 3 * Ui * Ui * al - D 1 0 * P 3 * Ui * Ui * al * al * hf - D 1 3 * G 2 2 * Ui * Ui * hf - D 1 3 * P 0 * Ui * Ui * al - D 1 3 * P 0 * Ui * Ui * al * al * hf - D 1 3 * P 3 * Ui * Ui * al - D 1 3 * P 3 * Ui * Ui * al * al * hf - D 1 5 * G 2 2 * Ui * Ui * hf - D 1 5 * P 0 * Ui * Ui * al - D 1 5 * P 0 * Ui * Ui * al * al * hf - D 1 5 * P 3 * Ui * Ui * al - D 1 5 * P 3 * Ui * Ui * al * al * hf - D 3 0 * G 2 5 * Ui * Ui * hf - D 3 0 * P 2 * Ui * Ui * al - D 3 0 * P 2 * Ui * Ui * al * al * hf - D 3 0 * Q 2 * Ui * Ui - D 3 3 * G 2 5 * Ui * Ui * hf - D 3 3 * P 2 * Ui * Ui * al - D 3 3 * P 2 * Ui * Ui * al * al * hf - D 3 3 * Q 2 * Ui * Ui - D 3 5 * G 2 5 * Ui * Ui * hf - D 3 5 * P 2 * Ui * Ui * al - D 3 5 * P 2 * Ui * Ui * al * al * hf - D 3 5 * Q 2 * Ui * Ui - G 1 1 * Q 1 * Ui * Ui - G 2 1 * Q 0 * Ui * Ui - G 2 4 * Q 2 * Ui * Ui - G 3 1 * Q 4 * Ui * Ui - P 1 * Q 2 * Ui * Ui * al * al - P 2 * Q 1 * Ui * Ui * al * al - P 3 * Q 4 * Ui * Ui * al * al - P 5 * Q 4 * Ui * Ui * al * al - Q 0 * Q 4 * Ui * Ui * al) * c.he + (2 * P 4 * U1 * Ui * Ui * Ui * al1 * e + D 1 0 * Q 5 * Ui * Ui * e * e + D 1 0 * Ui * Ui * al * al * e + D 1 0 * Ui * Ui * al * e + D 1 3 * Q 5 * Ui * Ui * e * e + D 1 3 * Ui * Ui * al * al * e + D 1 3 * Ui * Ui * al * e + D 1 5 * Q 5 * Ui * Ui * e * e + D 1 5 * Ui * Ui * al * al * e + D 1 5 * Ui * Ui * al * e - 2 * G 0 4 * U1 * Ui * Ui * Ui * e - D 1 0 * P 0 * Ui * Ui * al * e * e - D 1 0 * P 3 * Ui * Ui * al * e * e - D 1 3 * P 0 * Ui * Ui * al * e * e - D 1 3 * P 3 * Ui * Ui * al * e * e - D 1 5 * P 0 * Ui * Ui * al * e * e - D 1 5 * P 3 * Ui * Ui * al * e * e - D 3 0 * P 2 * Ui * Ui * al * e * e - D 3 0 * Q 2 * Ui * Ui * e * e - D 3 3 * P 2 * Ui * Ui * al * e * e - D 3 3 * Q 2 * Ui * Ui * e * e - D 3 5 * P 2 * Ui * Ui * al * e * e - D 3 5 * Q 2 * Ui * Ui * e * e) * c.hh

theorem ym33 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    ymR hf JJ AJ 3 3 = Ui * Ui * ymb al al2 - e * (Ui * Ui * yml al al1 al2 P D Q G GG 5) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  fr_calc ymR using (4 * Ui * Ui * al * al * e + 4 * Ui * Ui * al * e + Ui * Ui * al * al * al * e) * r.tr + (-2 * Ui * Ui * al * al * e - 6 * Ui * Ui * al * e) * s.tr + (-Ui * Ui * al1 * e * hf) * r.dt 0 + (Ui * Ui * e) * s.c31 2 + (-Ui * Ui * e) * s.c23 4 + (-Ui * Ui * e) * s.ddv3 3 + (2 * P 0 * Q 0 * Ui * Ui * al + 2 * P 1 * Q 1 * Ui * Ui * al * al + 2 * P 3 * Q 3 * Ui * Ui * al + 2 * P 5 * Q 0 * Ui * Ui * al + 2 * P 5 * Q 3 * Ui * Ui * al + 4 * P 1 * Q 1 * Ui * Ui * al + 4 * Q 1 * Q 1 * Ui * Ui + D 0 0 * P 5 * Ui * Ui * al1 * hf + D 0 3 * P 5 * Ui * Ui * al1 * hf + D 0 5 * P 5 * Ui * Ui * al1 * hf + D 1 0 * G 1 5 * Ui * Ui * hf + D 1 0 * Q 4 * Ui * Ui * al * hf + D 1 3 * G 1 5 * Ui * Ui * hf + D 1 3 * Q 4 * Ui * Ui * al * hf + D 1 5 * G 1 5 * Ui * Ui * hf + D 1 5 * Q 4 * Ui * Ui * al * hf + D 2 0 * G 2 5 * Ui * Ui * hf + D 2 0 * P 2 * Ui * Ui * al + D 2 0 * P 2 * Ui * Ui * al * al * hf + D 2 0 * Q 2 * Ui * Ui + D 2 3 * G 2 5 * Ui * Ui * hf + D 2 3 * P 2 * Ui * Ui * al + D 2 3 * P 2 * Ui * Ui * al * al * hf + D 2 3 * Q 2 * Ui * Ui + D 2 5 * G 2 5 * Ui * Ui * hf + D 2 5 * P 2 * Ui * Ui * al + D 2 5 * P 2 * Ui * Ui * al * al * hf + D 2 5 * Q 2 * Ui * Ui + G 1 4 * Q 0 * Ui * Ui + G 2 4 * Q 1 * Ui * Ui + G 3 0 * Q 1 * Ui * Ui + G 3 1 * Q 3 * Ui * Ui + P 0 * Q 0 * Ui * Ui * al * al + P 3 * Q 3 * Ui * Ui * al * al + P 5 * Q 0 * Ui * Ui * al * al + P 5 * Q 3 * Ui * Ui * al * al - 2 * Q 1 * Q 1 * Ui * Ui * al - 4 * Q 0 * Q 3 * Ui * Ui - D 0 0 * G 0 5 * Ui * Ui * hf - D 0 3 * G 0 5 * Ui * Ui * hf - D 0 5 * G 0 5 * Ui * Ui * hf - D 1 0 * G 3 2 * Ui * Ui * hf - D 1 0 * P 4 * Ui * Ui * al - D 1 0 * P 4 * Ui * Ui * al * al * hf - D 1 0 * Q 4 * Ui * Ui - D 1 3 * G 3 2 * Ui * Ui * hf - D 1 3 * P 4 * Ui * Ui * al - D 1 3 * P 4 * Ui * Ui * al * al * hf - D 1 3 * Q 4 * Ui * Ui - D 1 5 * G 3 2 * Ui * Ui * hf - D 1 5 * P 4 * Ui * Ui * al - D 1 5 * P 4 * Ui * Ui * al * al * hf - D 1 5 * Q 4 * Ui * Ui - D 2 0 * G 3 4 * Ui * Ui * hf - D 2 0 * Q 2 * Ui * Ui * al * hf - D 2 3 * G 3 4 * Ui * Ui * hf - D 2 3 * Q 2 * Ui * Ui * al * hf - D 2 5 * G 3 4 * Ui * Ui * hf - D 2 5 * Q 2 * Ui * Ui * al * hf - G 1 2 * Q 1 * Ui * Ui - G 2 2 * Q 3 * Ui * Ui - G 3 1 * Q 0 * Ui * Ui - G 3 3 * Q 1 * Ui * Ui - Q 0 * Q 0 * Ui * Ui * al - Q 0 * Q 5 * Ui * Ui * al - Q 3 * Q 3 * Ui * Ui * al - Q 3 * Q 5 * Ui * Ui * al) * c.he + (2 * P 5 * U1 * Ui * Ui * Ui * al1 * e + D 2 0 * P 2 * Ui * Ui * al * e * e + D 2 0 * Q 2 * Ui * Ui * e * e + D 2 3 * P 2 * Ui * Ui * al * e * e + D 2 3 * Q 2 * Ui * Ui * e * e + D 2 5 * P 2 * Ui * Ui * al * e * e + D 2 5 * Q 2 * Ui * Ui * e * e - 2 * G 0 5 * U1 * Ui * Ui * Ui * e - 2 * U1 * Ui * Ui * Ui * al1 - D 1 0 * P 4 * Ui * Ui * al * e * e - D 1 0 * Q 4 * Ui * Ui * e * e - D 1 3 * P 4 * Ui * Ui * al * e * e - D 1 3 * Q 4 * Ui * Ui * e * e - D 1 5 * P 4 * Ui * Ui * al * e * e - D 1 5 * Q 4 * Ui * Ui * e * e) * c.hh

/-- 種類：定理（重）。Yang–Mills 方程式の全成分（1 次まで）、i = 1, 2, 3：
    D_μF^{iμν} = U⁻²(f″ − 2f(1 − f²))δ^iν − e U⁻²(yml)_iν。ν = 0（Gauss の拘束）の 1 次の項は 0 -/
theorem ym_all [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) (i ν : Fin 4) (hi : i ≠ 0) :
    ymR hf JJ AJ i ν = Ui * Ui * ymb al al2 * (de i ν : R) - e * (Ui * Ui * sy (yml al al1 al2 P D Q G GG) i ν) := by
  rcases fin4 i with rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · rcases fin4 ν with rfl | rfl | rfl | rfl
    · rw [ym10 r s]; simp only [frame_ein]
    · rw [ym11 r s]; simp only [frame_ein]
    · rw [ym12 r s]; simp only [frame_ein]
    · rw [ym13 r s]; simp only [frame_ein]
  · rcases fin4 ν with rfl | rfl | rfl | rfl
    · rw [ym20 r s]; simp only [frame_ein]
    · rw [ym21 r s]; simp only [frame_ein]
    · rw [ym22 r s]; simp only [frame_ein]
    · rw [ym23 r s]; simp only [frame_ein]
  · rcases fin4 ν with rfl | rfl | rfl | rfl
    · rw [ym30 r s]; simp only [frame_ein]
    · rw [ym31 r s]; simp only [frame_ein]
    · rw [ym32 r s]; simp only [frame_ein]
    · rw [ym33 r s]; simp only [frame_ein]

end calcs

end CFT.FrameEin

