/-
  II.5（10 の続き）：1 段目の式を微分して出る 2 階の条件は、`SecondStage` の (a)〜(c) と同じ。

  F は任意の枠（C2 は仮定しない）で、固有値の差は単元、φ : R → K は点（環準同型）。v は (λ₀, λ₁, λ₂, α, β, γ, η)。
  点 φ で 1 段目の式（Γ の式と e_m v = X_m v）が成り立つとき、
      1 段目の式の残り e_m v − X_m v の微分と、B の 2 階微分 e_k(e_m B) が φ で 0
        ⇔ 本当の 2 階微分の値 s_{kmv} = φ(e_k(e_m v)) が `SecondStage`（微分の式・交換子・Rw = 0）をみたす（`prolong_iff`）。
  B の 1 階微分は φ(e_k B) = `Lw` k で、f だけの条件（`prolong_B`）。
  Γ の式の微分は φ(e_k Γ) の値を決めるだけで、(E, s) には条件を課さない。
-/
import CFT.Cartan.SecondStageExhaust
import CFT.Cartan.SecondStageChainRule

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : Type*} [Field K] [CharZero K] {F : Frame R} {lam : Fin 3 → R} {φ : R →+* K}

/-- 点 φ での 1 段目の式（定義）：Γ の式と e_m v = X_m v -/
def FirstAt (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Prop :=
  (∀ i j k, φ (F.Γ i j k) = φ (Gm (ptF F lam) i j k)) ∧ ∀ m v, φ (F.e m (co F lam v)) = X (mapPt φ (ptF F lam)) m v

/-- 1 段目の式の微分（定義）：残り e_m v − X_m v の微分と、B の 2 階微分が φ で 0 -/
def FirstDeriv (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Prop :=
  (∀ k m v, φ (F.e k (F.e m (co F lam v) - X (ptF F lam) m v)) = 0) ∧ ∀ k m, φ (F.e k (F.e m (BB (ptF F lam)))) = 0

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

/-- 種類：定理（重・主、II.5）。点 φ で 1 段目の式が成り立つとき、その微分が φ で 0 ⇔ 本当の 2 階微分の値が 2 階の条件 `SecondStage` をみたす -/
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

end

/-- C2 枠では、どの点でも 1 段目の式とその微分が成り立つ -/
theorem firstAt_frame (H : C2 F lam) (φ : R →+* K) : FirstAt F lam φ ∧ FirstDeriv F lam φ :=
  ⟨⟨fun i j k => by rw [Gm_frame H], fun m v => by rw [← X_map]; exact congrArg φ (congrFun (X_frame H m) v)⟩,
    fun k m v => by rw [show F.e m (co F lam v) = X (ptF F lam) m v from congrFun (X_frame H m) v, sub_self, map_zero, map_zero],
    fun k m => by rw [BB_frame H, map_zero, map_zero, map_zero]⟩

end CFT.Cartan.Jet
