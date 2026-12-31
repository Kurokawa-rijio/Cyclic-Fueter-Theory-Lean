/-
  XV.13 の部品（C）：U についての形式的べき級数の解。何が足りれば全部の次数で解があるか。

  𝔤 を Lie 環、M をその加群（U = 0 の拘束 H₀[ξ] の作用）とし、U : 𝔤 → End M が
    (g¹) [H₀ξ, Uη] − [H₀η, Uξ] = U[ξ, η]、 (g²) UξUη = UηUξ
  をみたすとする（`ShiftMatter` の `gpp`・`gmm`・`gpm` と `ShiftRep` の `uu` の形）。
  「1 次のコホモロジーが 0」（`H1`：閉じた 1 次の式 ω はいつも ωξ = H₀ξ m と書ける）なら、U = 0 の解 ψ₀ はどれも、
  すべての次数で解 ψ₀ + gψ₁ + g²ψ₂ + … に延びる（`all_orders`）。0 でない ψ₀ があれば、解は 0 でない。
  ψₙ に H₀ の解を足す自由度は残る。
  具体例：𝔤 の作用が積分できて、初期値から一意に決まる場合に `H1` が成り立つことは、ここでは示していない。
  範囲：g の形式的べき級数だけ。収束は扱わない。`H1` は十分条件で、必要なのは各 −Uψₙ が完全であることだけ（1 次では `first_iff`）。
  手計算では、`ShiftMatter` の U = 0 の解の上で e^{2ρ} は発散するので、実際の U と解がこの枠に入ることは示せていない。
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic

namespace CFT.FormalSol

variable {𝔤 M : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [AddCommGroup M] [Module ℂ M] [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]

/-- 閉じた 1 次の式は、いつも完全（1 次のコホモロジーが 0） -/
def H1 (𝔤 M : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [AddCommGroup M] [Module ℂ M] [LieRingModule 𝔤 M] : Prop :=
  ∀ ω : 𝔤 →ₗ[ℂ] M, (∀ x y : 𝔤, ⁅x, ω y⁆ - ⁅y, ω x⁆ = ω ⁅x, y⁆) → ∃ m : M, ∀ x, ω x = ⁅x, m⁆

/-- 拘束の g¹ と g² の式 -/
structure Closed (U : 𝔤 →ₗ[ℂ] Module.End ℂ M) : Prop where
  g1 : ∀ (x y : 𝔤) (m : M), (⁅x, U y m⁆ - U y ⁅x, m⁆) - (⁅y, U x m⁆ - U x ⁅y, m⁆) = U ⁅x, y⁆ m
  g2 : ∀ (x y : 𝔤) (m : M), U x (U y m) = U y (U x m)

/-- 逆に、H₀ + gU が Lie 環の表現であること（すべての g で）は、`Closed` と同じ -/
theorem closed_iff (U : 𝔤 →ₗ[ℂ] Module.End ℂ M) :
    Closed U ↔ ∀ (g : ℂ) (x y : 𝔤) (m : M), (⁅x, ⁅y, m⁆ + g • U y m⁆ + g • U x (⁅y, m⁆ + g • U y m))
      - (⁅y, ⁅x, m⁆ + g • U x m⁆ + g • U y (⁅x, m⁆ + g • U x m)) = ⁅⁅x, y⁆, m⁆ + g • U ⁅x, y⁆ m := by
  have key : ∀ (g : ℂ) (x y : 𝔤) (m : M), (⁅x, ⁅y, m⁆ + g • U y m⁆ + g • U x (⁅y, m⁆ + g • U y m))
      - (⁅y, ⁅x, m⁆ + g • U x m⁆ + g • U y (⁅x, m⁆ + g • U x m)) - (⁅⁅x, y⁆, m⁆ + g • U ⁅x, y⁆ m)
      = g • ((⁅x, U y m⁆ - U y ⁅x, m⁆) - (⁅y, U x m⁆ - U x ⁅y, m⁆) - U ⁅x, y⁆ m) + (g * g) • (U x (U y m) - U y (U x m)) := fun g x y m => by
    rw [lie_lie x y m]
    simp only [lie_add, lie_smul, map_add, map_smul, smul_add, smul_sub, smul_smul]
    abel
  constructor
  · intro h g x y m
    rw [← sub_eq_zero, key, h.g1, h.g2 x y, sub_self, sub_self, smul_zero, smul_zero, add_zero]
  · intro h
    have k1 := fun x y m => (key 1 x y m).symm.trans (sub_eq_zero.mpr (h 1 x y m))
    have k2 := fun x y m => (key (-1) x y m).symm.trans (sub_eq_zero.mpr (h (-1) x y m))
    have two : (2 : ℂ) ≠ 0 := two_ne_zero
    constructor
    · intro x y m
      have a := k1 x y m
      have b := k2 x y m
      rw [one_smul, one_mul, one_smul] at a
      rw [neg_smul, one_smul, neg_mul_neg, one_mul, one_smul] at b
      have c : (2 : ℂ) • ((⁅x, U y m⁆ - U y ⁅x, m⁆) - (⁅y, U x m⁆ - U x ⁅y, m⁆) - U ⁅x, y⁆ m) = 0 := by
        rw [two_smul]
        have := congrArg₂ (· - ·) a b
        simp only [sub_zero] at this
        rw [← this]
        abel
      exact sub_eq_zero.mp ((smul_eq_zero.mp c).resolve_left two)
    · intro x y m
      have a := k1 x y m
      have b := k2 x y m
      rw [one_smul, one_mul, one_smul] at a
      rw [neg_smul, one_smul, neg_mul_neg, one_mul, one_smul] at b
      have c : (2 : ℂ) • (U x (U y m) - U y (U x m)) = 0 := by
        rw [two_smul]
        have := congrArg₂ (· + ·) a b
        simp only [add_zero] at this
        rw [← this]
        abel
      exact sub_eq_zero.mp ((smul_eq_zero.mp c).resolve_left two)

/-- 一つ前の次数まで解けていれば、次の次数の右辺は閉じている -/
theorem next_closed {U : 𝔤 →ₗ[ℂ] Module.End ℂ M} (h : Closed U) {p q : M} (hp : ∀ x, ⁅x, q⁆ = -U x p) (x y : 𝔤) :
    ⁅x, -U y q⁆ - ⁅y, -U x q⁆ = -U ⁅x, y⁆ q := by
  have e := h.g1 x y q
  rw [hp x, hp y, map_neg, map_neg, h.g2 x y p] at e
  rw [lie_neg, lie_neg, ← e]
  abel

/-- 解の 1 次の部分：U = 0 の解 ψ₀ に対して、右辺は閉じている -/
theorem first_closed {U : 𝔤 →ₗ[ℂ] Module.End ℂ M} (h : Closed U) {q : M} (hq : ∀ x : 𝔤, ⁅x, q⁆ = 0) (x y : 𝔤) :
    ⁅x, -U y q⁆ - ⁅y, -U x q⁆ = -U ⁅x, y⁆ q := by
  have e := h.g1 x y q
  rw [hq x, hq y, map_zero, map_zero] at e
  rw [lie_neg, lie_neg, ← e]
  abel

/-- XV.13 の部品：`H1` が成り立てば、U = 0 の解はすべての次数で延びる -/
theorem all_orders (hH : H1 𝔤 M) {U : 𝔤 →ₗ[ℂ] Module.End ℂ M} (h : Closed U) {ψ₀ : M} (h0 : ∀ x : 𝔤, ⁅x, ψ₀⁆ = 0) :
    ∃ ψ : ℕ → M, ψ 0 = ψ₀ ∧ (∀ x : 𝔤, ⁅x, ψ 0⁆ = 0) ∧ ∀ n (x : 𝔤), ⁅x, ψ (n + 1)⁆ + U x (ψ n) = 0 := by
  have step : ∀ q : M, (∀ x y : 𝔤, ⁅x, -U y q⁆ - ⁅y, -U x q⁆ = -U ⁅x, y⁆ q) → ∃ r : M, ∀ x, ⁅x, r⁆ = -U x q := fun q hq => by
    let ω : 𝔤 →ₗ[ℂ] M := -((LinearMap.applyₗ q).comp U)
    have hω : ∀ x, ω x = -U x q := fun x => rfl
    obtain ⟨r, hr⟩ := hH ω (fun x y => by
      rw [hω, hω, hω]
      exact hq x y)
    exact ⟨r, fun x => by rw [← hr x, hω]⟩
  let S := {q : M // ∀ x y : 𝔤, ⁅x, -U y q⁆ - ⁅y, -U x q⁆ = -U ⁅x, y⁆ q}
  choose r hr using fun q : S => step q.1 q.2
  let nx : S → S := fun q => ⟨r q, next_closed h (hr q)⟩
  let σ : ℕ → S := fun n => Nat.rec ⟨ψ₀, first_closed h h0⟩ (fun _ q => nx q) n
  refine ⟨fun n => (σ n).1, rfl, h0, fun n x => ?_⟩
  have e : ⁅x, (σ (n + 1)).1⁆ = -U x (σ n).1 := hr (σ n) x
  rw [e]
  abel

/-- 足りない条件は本当に要る：1 次の項があることと、−U ψ₀ が完全であることは同じ -/
theorem first_iff (U : 𝔤 →ₗ[ℂ] Module.End ℂ M) (ψ₀ : M) :
    (∃ ψ₁ : M, ∀ x : 𝔤, ⁅x, ψ₁⁆ + U x ψ₀ = 0) ↔ ∃ m : M, ∀ x : 𝔤, -U x ψ₀ = ⁅x, m⁆ :=
  exists_congr fun _ => forall_congr' fun _ => by rw [add_eq_zero_iff_eq_neg, eq_comm]

end CFT.FormalSol
