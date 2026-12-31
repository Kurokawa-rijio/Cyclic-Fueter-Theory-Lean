/-
  II.5（10 の続き）：1 段目の式を微分した式と、2 階の条件 `SecondStage` の (a)〜(c) の関係。

  F は任意の枠（C2 は仮定しない）で、固有値の差は単元、φ : R → K は点（環準同型）。v は (λ₀, λ₁, λ₂, α, β, γ, η)。
  点 φ で Γ の式と e_m v = X_m v が成り立つとき（`FirstAt`。B = 0 は仮定しない）：
  1. `prolong_iff`：e_m v − X_m v の 1 階微分と B の 2 階微分 e_k(e_m B) が φ で 0（`FirstDeriv`）
        ⇔ 本当の 2 階微分の値 s_{kmv} = φ(e_k(e_m v)) が `SecondStage`（微分の式・交換子・Rw = 0）をみたす。
     交換子の式 (b) は、枠の捩れが 0 なので自動的に成り立つ（`comm_pt`）。
  2. `prolong_full`：1 段目の式（Γ の式、e_m v = X_m v、B = 0）の 1 階微分すべてと e_k(e_m B) が φ で 0（`AllDeriv`）
        ⇔ φ(e_k Γ_ijl) = `DGm`（Γ の 1 階微分の値）、`SecondStage`、φ(e_k B) = `Lw` k = 0。
     `DGm` は (x, f) だけの式なので、Γ の式の微分は e_k Γ の値を決めるだけで、E = e_k f と s は現れない。`Lw` も (x, f) だけの式。
  3. `RicP_off`・`Ric_pt`：e₀, e₁, e₂ が一次独立な枠では、e_k Γ の値どうしは枠のヤコビ律で結ばれ、3 次元ではこれは Ricci テンソルの対称性と
     同じことになる（この言いかえは説明で、Lean では証明していない。`Frame` の定義は一次独立を含まない）。`DGm` の値から作った Ricci テンソル `RicP` の
     非対角成分は、p = q − r と逆数の式のもとで (x, f) の恒等式として 0 なので、ヤコビ律からも新しい条件は出ない。
-/
import CFT.Cartan.SecondStageExhaust
import CFT.Cartan.SecondStageChainRule

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : Type*} [Field K] [CharZero K] {F : Frame R} {lam : Fin 3 → R} {φ : R →+* K}

/-- 点 φ での 1 段目の式のうち、Γ の式と e_m v = X_m v（定義）。B = 0 は含めない -/
def FirstAt (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Prop :=
  (∀ i j k, φ (F.Γ i j k) = φ (Gm (ptF F lam) i j k)) ∧ ∀ m v, φ (F.e m (co F lam v)) = X (mapPt φ (ptF F lam)) m v

/-- 残り e_m v − X_m v の 1 階微分と、B の 2 階微分が φ で 0（定義）。Γ の式の微分と e_k B = 0 は `AllDeriv` で加える -/
def FirstDeriv (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Prop :=
  (∀ k m v, φ (F.e k (F.e m (co F lam v) - X (ptF F lam) m v)) = 0) ∧ ∀ k m, φ (F.e k (F.e m (BB (ptF F lam)))) = 0

/-- Γ の式 `Gm` の微分の式（定義）。d v は v の微分。f の微分は現れない -/
def DGm (P : Pt R) (d : Fin 7 → R) : Fin 3 → Fin 3 → Fin 3 → R
  | 0, 1, 0 => P.r^2*d 4 + 2*P.be*P.r*(d 1 - d 2)
  | 0, 1, 1 => -(P.q^2*d 3 + 2*P.al*P.q*(d 0 - d 2))
  | 0, 1, 2 => P.q*P.r*d 6 + P.et*((d 0 - d 2)*P.r + P.q*(d 1 - d 2))
  | 0, 2, 0 => -(P.r^2*d 5 + 2*P.ga*P.r*(d 1 - d 2))
  | 0, 2, 1 => P.p*P.r*d 6 + P.et*((d 0 - d 1)*P.r + P.p*(d 1 - d 2))
  | 0, 2, 2 => P.p^2*d 3 + 2*P.al*P.p*(d 0 - d 1)
  | 1, 2, 0 => P.p*P.q*d 6 + P.et*((d 0 - d 1)*P.q + P.p*(d 0 - d 2))
  | 1, 2, 1 => P.q^2*d 5 + 2*P.ga*P.q*(d 0 - d 2)
  | 1, 2, 2 => P.p^2*d 4 + 2*P.be*P.p*(d 0 - d 1)
  | 1, 0, 0 => -(P.r^2*d 4 + 2*P.be*P.r*(d 1 - d 2))
  | 1, 0, 1 => P.q^2*d 3 + 2*P.al*P.q*(d 0 - d 2)
  | 1, 0, 2 => -(P.q*P.r*d 6 + P.et*((d 0 - d 2)*P.r + P.q*(d 1 - d 2)))
  | 2, 0, 0 => P.r^2*d 5 + 2*P.ga*P.r*(d 1 - d 2)
  | 2, 0, 1 => -(P.p*P.r*d 6 + P.et*((d 0 - d 1)*P.r + P.p*(d 1 - d 2)))
  | 2, 0, 2 => -(P.p^2*d 3 + 2*P.al*P.p*(d 0 - d 1))
  | 2, 1, 0 => -(P.p*P.q*d 6 + P.et*((d 0 - d 1)*P.q + P.p*(d 0 - d 2)))
  | 2, 1, 1 => -(P.q^2*d 5 + 2*P.ga*P.q*(d 0 - d 2))
  | 2, 1, 2 => -(P.p^2*d 4 + 2*P.be*P.p*(d 0 - d 1))
  | _, _, _ => 0

/-- 1 段目の式の微分のすべて（定義）：Γ の式・e_m v = X_m v・B = 0 の 1 階微分と、B の 2 階微分が φ で 0 -/
def AllDeriv (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Prop :=
  (∀ k i j l, φ (F.e k (F.Γ i j l - Gm (ptF F lam) i j l)) = 0) ∧ FirstDeriv F lam φ ∧ ∀ k, φ (F.e k (BB (ptF F lam))) = 0

/-- 種類：定理（中）。Γ の式の連鎖律：D(Gm) = `DGm` -/
theorem chain_Gm (D : Derivation ℚ R R) (c : Fin 7 → R) {i01 i02 i12 : R} (f : Fin 4 → R) (i j l : Fin 3) :
    D (Gm (pg c i01 i02 i12 f) i j l) = DGm (pg c i01 i02 i12 f) (fun v => D (c v)) i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Gm, DGm, pg, map_sub D, map_neg D, map_zero D, d_mul D, d_p2 D] <;> ring

/-- 補題（中）：`DGm` は環準同型と可換 -/
theorem DGm_map (φ : R →+* K) (P : Pt R) (d : Fin 7 → R) (i j l : Fin 3) :
    φ (DGm P d i j l) = DGm (mapPt φ P) (fun v => φ (d v)) i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [DGm, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_zero]

/-- 補題（中）：点 φ での `Gm` の微分の値は (x, f) だけの式 -/
theorem Gm_deriv_pt (h : FirstAt F lam φ) (k i j l : Fin 3) :
    φ (F.e k (Gm (ptF F lam) i j l)) = DGm (mapPt φ (ptF F lam)) (X (mapPt φ (ptF F lam)) k) i j l := by
  have c : F.e k (Gm (ptF F lam) i j l) = DGm (ptF F lam) (fun v => F.e k (co F lam v)) i j l :=
    chain_Gm (F.e k) (co F lam) (i01 := inv01 lam) (i02 := inv02 lam) (i12 := inv12 lam) (fF F lam) i j l
  have e : (fun v => φ (F.e k (co F lam v))) = X (mapPt φ (ptF F lam)) k := funext fun v => h.2 k v
  rw [c, DGm_map, e]

/-- 補題（中）：交換子の係数は `brw` -/
theorem br_pt (h : FirstAt F lam φ) {k m : Fin 3} (hkm : k < m) (y : Fin 3) :
    φ (F.Γ y m k - F.Γ y k m) = brw (mapPt φ (ptF F lam)) k m y := by
  rw [map_sub, h.1, h.1]
  fin_cases k <;> fin_cases m <;> first
    | exact absurd hkm (by decide)
    | (fin_cases y <;> simp only [Gm, brw, mapPt, ptF, map_neg, map_mul, map_pow, map_sub, map_zero] <;> ring)

/-- 補題（中）：枠の捩れが 0 なので、交換子の式 (b) は自動的に成り立つ -/
theorem comm_pt (h : FirstAt F lam φ) {k m : Fin 3} (hkm : k < m) (v : Fin 7) :
    φ (F.e k (F.e m (co F lam v))) - φ (F.e m (F.e k (co F lam v))) = ∑ y, brw (mapPt φ (ptF F lam)) k m y * X (mapPt φ (ptF F lam)) y v := by
  rw [← map_sub, F.torsion k m, map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_mul, br_pt h hkm, h.2]

section

variable (u01 : IsUnit (lam 0 - lam 1)) (u02 : IsUnit (lam 0 - lam 2)) (u12 : IsUnit (lam 1 - lam 2))
include u01 u02 u12

/-- 補題（中）：X_m v の微分の値 -/
theorem X_deriv_pt (h : FirstAt F lam φ) (k m : Fin 3) (v : Fin 7) :
    φ (F.e k (X (ptF F lam) m v)) = DX (mapPt φ (ptF F lam)) (X (mapPt φ (ptF F lam)) k) (fun j => φ (F.e k (fF F lam j))) m v := by
  have c := chain_X (F.e k) (co F lam) (fF F lam) (Ring.mul_inverse_cancel _ u01) (Ring.mul_inverse_cancel _ u02) (Ring.mul_inverse_cancel _ u12) m v
  have e : (fun i => φ (F.e k (co F lam i))) = X (mapPt φ (ptF F lam)) k := funext fun i => h.2 k i
  refine (congrArg φ c).trans ?_
  rw [DX_map, e]
  rfl

omit u01 u02 u12 in
/-- 種類：定理（中）。B の 1 階微分の値は `Lw`（f だけの条件） -/
theorem prolong_B (h : FirstAt F lam φ) (k : Fin 3) : φ (F.e k (BB (ptF F lam))) = Lw (mapPt φ (ptF F lam)) k := by
  have c : F.e k (BB (ptF F lam)) = ∑ v, GB (ptF F lam) v * F.e k (co F lam v) :=
    chain_B (F.e k) (co F lam) (i01 := inv01 lam) (i02 := inv02 lam) (i12 := inv12 lam) (fF F lam)
  rw [c, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [map_mul, GB_map, h.2]

omit u01 u02 u12 in
/-- 補題（中）：B の 2 階微分の値 -/
theorem BB_deriv2 (h : FirstAt F lam φ) (k m : Fin 3) : φ (F.e k (F.e m (BB (ptF F lam))))
    = ∑ v, (dGB (mapPt φ (ptF F lam)) (X (mapPt φ (ptF F lam)) k) v * X (mapPt φ (ptF F lam)) m v
        + GB (mapPt φ (ptF F lam)) v * φ (F.e k (F.e m (co F lam v)))) := by
  have c : F.e m (BB (ptF F lam)) = ∑ v, GB (ptF F lam) v * F.e m (co F lam v) :=
    chain_B (F.e m) (co F lam) (i01 := inv01 lam) (i02 := inv02 lam) (i12 := inv12 lam) (fF F lam)
  have e : (fun i => φ (F.e k (co F lam i))) = X (mapPt φ (ptF F lam)) k := funext fun i => h.2 k i
  rw [c, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have g : F.e k (GB (ptF F lam) v) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) v :=
    chain_GB (F.e k) (co F lam) (i01 := inv01 lam) (i02 := inv02 lam) (i12 := inv12 lam) (fF F lam) v
  rw [d_mul, g, map_add, map_mul, map_mul, GB_map, dGB_map, e, h.2]
  ring

/-- 種類：定理（重・主、II.5）。点 φ で `FirstAt` が成り立つとき、`FirstDeriv` ⇔ 本当の 2 階微分の値が 2 階の条件 `SecondStage` をみたす。(b) は自動的に成り立つ（`comm_pt`） -/
theorem prolong_iff (h : FirstAt F lam φ) : FirstDeriv F lam φ ↔
    SecondStage (mapPt φ (ptF F lam)) (fun k j => φ (F.e k (fF F lam j))) (fun k m v => φ (F.e k (F.e m (co F lam v)))) := by
  constructor
  · rintro ⟨a, b⟩
    have a' : ∀ k m v, φ (F.e k (F.e m (co F lam v))) = DX (mapPt φ (ptF F lam)) (X (mapPt φ (ptF F lam)) k) (fun j => φ (F.e k (fF F lam j))) m v := fun k m v => by
      have e := a k m v
      rw [map_sub, map_sub, X_deriv_pt u01 u02 u12 h] at e
      exact sub_eq_zero.1 e
    refine ⟨a', fun k m hkm v => comm_pt h hkm v, fun k m => ?_⟩
    have e := b k m
    rw [BB_deriv2 h] at e
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl fun v _ => by rw [a' k m v]
  · rintro ⟨a, -, c⟩
    refine ⟨fun k m v => ?_, fun k m => ?_⟩
    · rw [map_sub, map_sub, X_deriv_pt u01 u02 u12 h]
      exact sub_eq_zero.2 (a k m v)
    · rw [BB_deriv2 h]
      refine Eq.trans ?_ (c k m)
      exact Finset.sum_congr rfl fun v _ => by rw [← a k m v]

/-- 種類：定理（重・主、II.5）。点 φ で `FirstAt` が成り立つとき、1 段目の式の微分のすべてが φ で 0
    ⇔ e_k Γ の値が `DGm`（(x, f) だけの式）、2 階の条件 `SecondStage`、`Lw` = 0（(x, f) だけの式） -/
theorem prolong_full (h : FirstAt F lam φ) : AllDeriv F lam φ ↔
    (∀ k i j l, φ (F.e k (F.Γ i j l)) = DGm (mapPt φ (ptF F lam)) (X (mapPt φ (ptF F lam)) k) i j l) ∧
    SecondStage (mapPt φ (ptF F lam)) (fun k j => φ (F.e k (fF F lam j))) (fun k m v => φ (F.e k (F.e m (co F lam v)))) ∧
    ∀ k, Lw (mapPt φ (ptF F lam)) k = 0 := by
  refine and_congr ?_ (and_congr (prolong_iff u01 u02 u12 h) (forall_congr' fun k => by rw [prolong_B h]))
  refine forall_congr' fun k => forall_congr' fun i => forall_congr' fun j => forall_congr' fun l => ?_
  rw [map_sub, map_sub, Gm_deriv_pt h, sub_eq_zero]

end

/-! ### Γ の式の微分からは、新しい条件が出ない -/

/-- `Gm` と `DGm`（Γ とその 1 階微分の値）から作った Ricci テンソル（定義）。(x, f) だけの式 -/
def RicP (P : Pt R) (j m : Fin 3) : R :=
  ∑ n, (DGm P (X P n) n j m - DGm P (X P m) n j n
    + ∑ x, (Gm P x j m * Gm P n x n - Gm P x j n * Gm P n x m)
    - ∑ x, (Gm P x m n - Gm P x n m) * Gm P n j x)

/-- 補題（中）：`Gm` は環準同型と可換 -/
theorem Gm_map (φ : R →+* K) (P : Pt R) (i j l : Fin 3) : φ (Gm P i j l) = Gm (mapPt φ P) i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp only [Gm, mapPt, map_neg, map_mul, map_pow, map_zero]

/-- 種類：定理（中）。点 φ で Γ とその 1 階微分の値が `Gm`・`DGm` なら、枠の Ricci テンソルの値は `RicP` -/
theorem Ric_pt (h : FirstAt F lam φ)
    (g : ∀ k i j l, φ (F.e k (F.Γ i j l)) = DGm (mapPt φ (ptF F lam)) (X (mapPt φ (ptF F lam)) k) i j l) (j m : Fin 3) :
    φ (F.Ric j m) = RicP (mapPt φ (ptF F lam)) j m := by
  simp only [Frame.Ric, Frame.Riem, Frame.br, RicP, map_sum, map_add, map_sub, map_mul, h.1, Gm_map, g]

section

variable (P : Pt K) (hp : P.p = P.q - P.r) (h1 : P.p * P.ip = 1) (h2 : P.q * P.iq = 1) (h3 : P.r * P.ir = 1)

theorem uP {P : Pt K} (h1 : P.p * P.ip = 1) (h2 : P.q * P.iq = 1) (h3 : P.r * P.ir = 1) : 2*P.p^2*P.q*P.r^2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one h1))) (left_ne_zero_of_mul_eq_one h2)) (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one h3))

/-- λ の微分と e₂ の式（定義の展開） -/
theorem Xl (P : Pt K) : (X P 0 0 = -(P.al*P.p*P.q*P.r) ∧ X P 0 1 = P.al*P.p*P.q^2 ∧ X P 0 2 = -(P.al*P.p^2*P.q)) ∧
    (X P 1 0 = -(P.be*P.p*P.r^2) ∧ X P 1 1 = P.be*P.p*P.q*P.r ∧ X P 1 2 = -(P.be*P.p^2*P.r)) ∧
    (X P 2 0 = P.ga*P.q*P.r^2 ∧ X P 2 1 = -(P.ga*P.q^2*P.r) ∧ X P 2 2 = P.ga*P.p*P.q*P.r) ∧
    (X P 2 3 = P.f0 ∧ X P 2 4 = P.f1 ∧ X P 2 5 = P.f2 ∧ X P 2 6 = P.f3) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

include hp h1 h2 h3

theorem RicP_01 : RicP P 0 1 = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, s0, s1, s2, s3⟩ := Xl P
  have y13 := nX13 P h1
  refine (mul_eq_zero.1 (?_ : 2*P.p^2*P.q*P.r^2 * RicP P 0 1 = 0)).resolve_left (uP h1 h2 h3)
  simp only [RicP, Fin.sum_univ_three, Gm, DGm, a0, b0, c0, a1, b1, c1, a2, b2, c2, s0, s1, s2, s3]
  simp only [hp] at y13 ⊢
  linear_combination (2*P.q*P.r^2*(P.q - P.r)^2) * y13

theorem RicP_02 : RicP P 0 2 = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, s0, s1, s2, s3⟩ := Xl P
  have y16 := nX16 P h2 h3
  refine (mul_eq_zero.1 (?_ : 2*P.p^2*P.q*P.r^2 * RicP P 0 2 = 0)).resolve_left (uP h1 h2 h3)
  simp only [RicP, Fin.sum_univ_three, Gm, DGm, a0, b0, c0, a1, b1, c1, a2, b2, c2, s0, s1, s2, s3]
  simp only [hp] at y16 ⊢
  linear_combination (-2*P.q*P.r^2*(P.q - P.r)^2) * y16

theorem RicP_10 : RicP P 1 0 = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, s0, s1, s2, s3⟩ := Xl P
  have y04 := nX04 P h1
  refine (mul_eq_zero.1 (?_ : 2*P.p^2*P.q*P.r^2 * RicP P 1 0 = 0)).resolve_left (uP h1 h2 h3)
  simp only [RicP, Fin.sum_univ_three, Gm, DGm, a0, b0, c0, a1, b1, c1, a2, b2, c2, s0, s1, s2, s3]
  simp only [hp] at y04 ⊢
  linear_combination (2*P.q*P.r^2*(P.q - P.r)^2) * y04

theorem RicP_12 : RicP P 1 2 = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, s0, s1, s2, s3⟩ := Xl P
  have y06 := nX06 P h2 h3
  refine (mul_eq_zero.1 (?_ : 2*P.p^2*P.q*P.r^2 * RicP P 1 2 = 0)).resolve_left (uP h1 h2 h3)
  simp only [RicP, Fin.sum_univ_three, Gm, DGm, a0, b0, c0, a1, b1, c1, a2, b2, c2, s0, s1, s2, s3]
  simp only [hp] at y06 ⊢
  linear_combination (2*P.q*P.r^2*(P.q - P.r)^2) * y06

theorem RicP_20 : RicP P 2 0 = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, s0, s1, s2, s3⟩ := Xl P
  have y05 := nX05 P h3
  have y16 := nX16 P h2 h3
  refine (mul_eq_zero.1 (?_ : 2*P.p^2*P.q*P.r^2 * RicP P 2 0 = 0)).resolve_left (uP h1 h2 h3)
  simp only [RicP, Fin.sum_univ_three, Gm, DGm, a0, b0, c0, a1, b1, c1, a2, b2, c2, s0, s1, s2, s3]
  simp only [hp] at y05 y16 ⊢
  linear_combination (-2*P.q^3*P.r*(P.q - P.r)^2) * y05 + (2*P.q*P.r*(P.q - P.r)^3) * y16

theorem RicP_21 : RicP P 2 1 = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, s0, s1, s2, s3⟩ := Xl P
  have y06 := nX06 P h2 h3
  have y15 := nX15 P h2
  refine (mul_eq_zero.1 (?_ : 2*P.p^2*P.q*P.r^2 * RicP P 2 1 = 0)).resolve_left (uP h1 h2 h3)
  simp only [RicP, Fin.sum_univ_three, Gm, DGm, a0, b0, c0, a1, b1, c1, a2, b2, c2, s0, s1, s2, s3]
  simp only [hp] at y06 y15 ⊢
  linear_combination (2*P.r^2*(P.q - P.r)^3) * y06 + (2*P.r^4*(P.q - P.r)^2) * y15

/-- 種類：定理（重）。`RicP` の非対角成分は恒等的に 0（B = 0 は使わない）。だから Ricci テンソルの対称性は (x, f) に条件を課さない -/
theorem RicP_off (j m : Fin 3) (h : j ≠ m) : RicP P j m = 0 := by
  fin_cases j <;> fin_cases m
  · exact absurd rfl h
  · exact RicP_01 P hp h1 h2 h3
  · exact RicP_02 P hp h1 h2 h3
  · exact RicP_10 P hp h1 h2 h3
  · exact absurd rfl h
  · exact RicP_12 P hp h1 h2 h3
  · exact RicP_20 P hp h1 h2 h3
  · exact RicP_21 P hp h1 h2 h3
  · exact absurd rfl h

end

/-- C2 枠では、どの点でも `FirstAt` と `FirstDeriv` が成り立つ -/
theorem firstAt_frame (H : C2 F lam) (φ : R →+* K) : FirstAt F lam φ ∧ FirstDeriv F lam φ :=
  ⟨⟨fun i j k => by rw [Gm_frame H], fun m v => by rw [← X_map]; exact congrArg φ (congrFun (X_frame H m) v)⟩,
    fun k m v => by rw [show F.e m (co F lam v) = X (ptF F lam) m v from congrFun (X_frame H m) v, sub_self, map_zero, map_zero],
    fun k m => by rw [BB_frame H, map_zero, map_zero, map_zero]⟩

/-- C2 枠では、どの点でも 1 段目の式の微分のすべてが 0 -/
theorem allDeriv_frame (H : C2 F lam) (φ : R →+* K) : AllDeriv F lam φ :=
  ⟨fun k i j l => by rw [Gm_frame H, sub_self, map_zero, map_zero], (firstAt_frame H φ).2,
    fun k => by rw [BB_frame H, map_zero, map_zero]⟩

end CFT.Cartan.Jet
