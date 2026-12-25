/-
  鍵 K3（XV.9 の土台）：sl(2) の表現の次元の数え上げ（線形代数だけ）。

  有限次元の複素線形空間 V の上の E, F, H が [H, E] = 2E、[H, F] = −2F、[E, F] = H をみたし、Casimir が
  4FE + H² + 2H = d(d + 2)（d は自然数）という定数で、さらに「F^m E^m v = 0 なら E^m v = 0」（内積で F = E* なら成り立つ）とする。
  このとき dim V = (d + 1)·dim ker E（`finrank_eq_mul`）。ker E の上で H = d（`weight_of_ker`）。
  既約分解の定理（Weyl）や分類は使わない。
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace CFT.Sl2Mult

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 補題（中）：有限次元で [H, E] = cE（c ≠ 0）なら E は冪零。E^n が 0 でなければ、ad H の無限個の固有値 nc ができるから -/
theorem nilpotent_of_comm [FiniteDimensional ℂ V] {E H : End ℂ V} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ v, H (E v) = E (H v) + c • E v) : ∃ n : ℕ, E ^ n = 0 := by
  by_contra hn
  push_neg at hn
  let ad : End ℂ (End ℂ V) := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H
  have had : ∀ T : End ℂ V, ad T = H * T - T * H := fun T => rfl
  have h1 : H * E = E * H + c • E := LinearMap.ext h
  have pw : ∀ n : ℕ, H * E ^ n = E ^ n * H + ((n : ℂ) * c) • E ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one, one_mul, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h1, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
        add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
  have ev : ∀ n : ℕ, End.HasEigenvalue ad ((n : ℂ) * c) := fun n =>
    End.hasEigenvalue_of_hasEigenvector (x := E ^ n) ⟨End.mem_eigenspace_iff.mpr (by rw [had, pw]; abel), hn n⟩
  have inj : Function.Injective fun n : ℕ => (n : ℂ) * c := fun a b hab =>
    Nat.cast_injective (mul_right_cancel₀ hc hab)
  exact (Set.infinite_of_injective_forall_mem inj ev) (End.finite_hasEigenvalue ad)

/-- sl(2) の関係と Casimir（定義） -/
structure Triple (E F H : End ℂ V) (d : ℕ) : Prop where
  he : ∀ v, H (E v) = E (H v) + (2 : ℂ) • E v
  hf : ∀ v, H (F v) = F (H v) + (-2 : ℂ) • F v
  ef : ∀ v, E (F v) = F (E v) + H v
  cas : ∀ v, (4 : ℂ) • F (E v) + H (H v) + (2 : ℂ) • H v = ((d : ℂ) * ((d : ℂ) + 2)) • v

variable {E F H : End ℂ V} {d : ℕ}

/-- E u = 0、H u = μu のとき H F^k u = (μ − 2k)F^k u、E F^(k+1) u = (k + 1)(μ − k)F^k u -/
theorem Triple.ladder (h : Triple E F H d) {u : V} {μ : ℂ} (he : E u = 0) (hu : H u = μ • u) (k : ℕ) :
    H ((F ^ k) u) = (μ - 2 * k) • (F ^ k) u ∧ E ((F ^ (k + 1)) u) = (((k : ℂ) + 1) * (μ - k)) • (F ^ k) u := by
  have sf : ∀ n : ℕ, (F ^ (n + 1)) u = F ((F ^ n) u) := fun n => by rw [pow_succ', LinearMap.mul_apply]
  have h1 : ∀ n : ℕ, H ((F ^ n) u) = (μ - 2 * n) • (F ^ n) u := by
    intro n
    induction n with
    | zero => rw [pow_zero, LinearMap.one_apply, hu, Nat.cast_zero, mul_zero, sub_zero]
    | succ n ih =>
      rw [sf, h.hf, ih, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  refine ⟨h1 k, ?_⟩
  induction k with
  | zero =>
    rw [sf, pow_zero, LinearMap.one_apply, h.ef, he, map_zero, zero_add, hu]
    congr 1
    push_cast
    ring
  | succ n ih =>
    rw [sf (n + 1), h.ef, ih, map_smul, ← sf n, h1, ← add_smul]
    congr 1
    push_cast
    ring

/-- 種類：定理。ker E の上で H = d -/
theorem Triple.weight_of_ker [FiniteDimensional ℂ V] (h : Triple E F H d) {w : V} (hw : E w = 0) :
    H w = (d : ℂ) • w := by
  have c := h.cas w
  rw [hw, map_zero, smul_zero, zero_add] at c
  have eH : E (H w) = 0 := by
    have k := h.he w
    rw [hw, map_zero, smul_zero, add_zero] at k
    exact k.symm
  have eu : E (H w - (d : ℂ) • w) = 0 := by rw [map_sub, map_smul, eH, hw, smul_zero, sub_zero]
  have hu : H (H w - (d : ℂ) • w) = (-((d : ℂ) + 2)) • (H w - (d : ℂ) • w) := by
    have c1 : H (H w) = ((d : ℂ) * ((d : ℂ) + 2)) • w - (2 : ℂ) • H w := eq_sub_of_add_eq c
    rw [map_sub, map_smul, c1]
    module
  obtain ⟨n, hn⟩ := nilpotent_of_comm (E := F) (H := H) (c := -2) (by norm_num) h.hf
  have down : ∀ k : ℕ, (F ^ k) (H w - (d : ℂ) • w) = 0 → H w - (d : ℂ) • w = 0 := by
    intro k
    induction k with
    | zero => exact fun z => by rwa [pow_zero, LinearMap.one_apply] at z
    | succ k ih =>
      intro z
      have l := (h.ladder eu hu k).2
      rw [z, map_zero] at l
      refine ih ((smul_eq_zero.mp l.symm).resolve_left (mul_ne_zero (Nat.cast_add_one_ne_zero k) ?_))
      have e : (-((d : ℂ) + 2) - k) = -((d + k + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [e]
      exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  exact sub_eq_zero.mp (down n (by rw [hn, LinearMap.zero_apply]))

/-- 補題（中）：w ∈ ker E なら F^(d+1) w = 0 -/
theorem Triple.pow_f_zero [FiniteDimensional ℂ V] (h : Triple E F H d) {w : V} (hw : E w = 0) {m : ℕ} (hm : d + 1 ≤ m) :
    (F ^ m) w = 0 := by
  have hd := h.weight_of_ker hw
  have x1 : E ((F ^ (d + 1)) w) = 0 := by rw [(h.ladder hw hd d).2, sub_self, mul_zero, zero_smul]
  have x2 := h.weight_of_ker x1
  rw [(h.ladder hw hd (d + 1)).1] at x2
  have x3 : (-(2 * ((d : ℂ) + 1))) • (F ^ (d + 1)) w = 0 := by
    have k := sub_eq_zero.mpr x2
    rw [← sub_smul] at k
    rw [← k]
    congr 1
    push_cast
    ring
  have x4 : (F ^ (d + 1)) w = 0 :=
    (smul_eq_zero.mp x3).resolve_left (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero d)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, LinearMap.mul_apply, x4, map_zero]

/-- 補題（中）：m ≤ d、w ∈ ker E なら E^m F^m w = c w、c ≠ 0 -/
theorem Triple.up_down [FiniteDimensional ℂ V] (h : Triple E F H d) {w : V} (hw : E w = 0) :
    ∀ m : ℕ, m ≤ d → ∃ c : ℂ, c ≠ 0 ∧ (E ^ m) ((F ^ m) w) = c • w := by
  have hd := h.weight_of_ker hw
  intro m
  induction m with
  | zero => exact fun _ => ⟨1, one_ne_zero, by rw [pow_zero, pow_zero, LinearMap.one_apply, LinearMap.one_apply, one_smul]⟩
  | succ m ih =>
    intro hm
    obtain ⟨c, hc, e⟩ := ih (by omega)
    refine ⟨((m : ℂ) + 1) * ((d : ℂ) - m) * c, mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero m) ?_) hc, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      have e2 : (((m + 1 + j : ℕ) : ℂ) - m) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [e2]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    · rw [pow_succ E m, LinearMap.mul_apply, (h.ladder hw hd m).2, map_smul, e, smul_smul]

/-- 補題（中）：ker E^(m+1) の次元の段 -/
theorem Triple.step [FiniteDimensional ℂ V] (h : Triple E F H d) {m : ℕ} (hm : m ≤ d) :
    finrank ℂ (LinearMap.ker (E ^ (m + 1))) = finrank ℂ (LinearMap.ker E) + finrank ℂ (LinearMap.ker (E ^ m)) := by
  have hle : LinearMap.ker (E ^ m) ≤ LinearMap.ker (E ^ (m + 1)) := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', LinearMap.mul_apply, hv, map_zero]
  have pow_app : ∀ (n : ℕ) (x : V), (E ^ (n + 1)) x = E ((E ^ n) x) := fun n x => by
    rw [pow_succ', LinearMap.mul_apply]
  let φ : LinearMap.ker (E ^ (m + 1)) →ₗ[ℂ] V := (E ^ m).comp (LinearMap.ker (E ^ (m + 1))).subtype
  have r := φ.finrank_range_add_finrank_ker
  have hr : LinearMap.range φ = LinearMap.ker E := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      have hv : (E ^ (m + 1)) (v : V) = 0 := LinearMap.mem_ker.mp v.2
      have e1 : (E ^ (m + 1)) (v : V) = E ((E ^ m) (v : V)) := pow_app m v
      exact LinearMap.mem_ker.mpr (e1.symm.trans hv)
    · intro hw
      have hw0 := LinearMap.mem_ker.mp hw
      obtain ⟨c, hc, e⟩ := h.up_down hw0 m hm
      have mem : c⁻¹ • (F ^ m) w ∈ LinearMap.ker (E ^ (m + 1)) := by
        rw [LinearMap.mem_ker, map_smul, pow_succ', LinearMap.mul_apply, e, map_smul, hw0, smul_zero, smul_zero]
      refine ⟨⟨c⁻¹ • (F ^ m) w, mem⟩, ?_⟩
      show (E ^ m) (c⁻¹ • (F ^ m) w) = w
      rw [map_smul, e, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hk : LinearMap.ker φ = (LinearMap.ker (E ^ m)).comap (LinearMap.ker (E ^ (m + 1))).subtype := by
    ext v
    exact Iff.rfl
  rw [hr, hk, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at r
  exact r.symm

/-- 種類：定理（重）。dim V = (d + 1)·dim ker E。
    仮定：V は有限次元、sl(2) の関係、Casimir は d(d + 2)、F^m E^m v = 0 なら E^m v = 0 -/
theorem Triple.finrank_eq_mul [FiniteDimensional ℂ V] (h : Triple E F H d)
    (hpos : ∀ (m : ℕ) (v : V), (F ^ m) ((E ^ m) v) = 0 → (E ^ m) v = 0) :
    finrank ℂ V = (d + 1) * finrank ℂ (LinearMap.ker E) := by
  have low : ∀ m : ℕ, m ≤ d + 1 → finrank ℂ (LinearMap.ker (E ^ m)) = m * finrank ℂ (LinearMap.ker E) := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : LinearMap.ker (E ^ 0) = ⊥ := by
        rw [pow_zero]
        exact LinearMap.ker_id
      rw [e, finrank_bot, zero_mul]
    | succ m ih =>
      intro hm
      rw [h.step (by omega), ih (by omega)]
      ring
  have high : ∀ j : ℕ, LinearMap.ker (E ^ (d + 1 + j)) = LinearMap.ker (E ^ (d + 1)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      ext v
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      constructor
      · intro hv
        have hv1 : E ((E ^ (d + 1 + j)) v) = 0 := by
          rw [← LinearMap.mul_apply, ← pow_succ']
          exact hv
        exact hpos _ v (h.pow_f_zero hv1 (Nat.le_add_right _ _))
      · intro hv
        show (E ^ (d + 1 + j + 1)) v = 0
        rw [pow_succ', LinearMap.mul_apply, hv, map_zero]
  obtain ⟨n, hn⟩ := nilpotent_of_comm (E := E) (H := H) (c := 2) two_ne_zero h.he
  have top : LinearMap.ker (E ^ (d + 1)) = ⊤ := by
    rw [← high n, pow_add, hn, mul_zero]
    exact LinearMap.ker_zero
  rw [← low (d + 1) le_rfl, top, finrank_top]

end CFT.Sl2Mult
