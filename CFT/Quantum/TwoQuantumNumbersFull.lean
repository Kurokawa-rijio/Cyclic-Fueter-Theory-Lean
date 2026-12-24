/-
  XIV.7 の仕上げ：二つの n は別物。

  * 量子の n：Ω の振動子の準位（`OscillatorSl2`・`OscillatorHilbert`）
  * 古典の n：首の静的な W の摂動は時間並進で消え、伸縮 D の重さが Δ = ½ ± i√3/2
  * Casimir −1 のユニタリな表現の重さのベクトルは、主系列 ν = √3/2 の表現をつくる（分類定理は使わない）
  * 静的な W の方程式 □W = W(W² − 1) は、4 次元の SU(2) 接続の Yang–Mills の全成分から出る
-/
import CFT.Quantum.OscillatorHilbert
import CFT.Quantum.DyonYangMills

set_option maxHeartbeats 3000000

open Complex (I)

namespace CFT.TwoN

/-! ### 1. Casimir −1 の表現は主系列 -/

section Principal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ip : V → V → ℂ} {H E F : V →ₗ[ℂ] V}

/-- 主系列の係数 √((n + k + ½)² + ν²)（定義） -/
noncomputable def pa (k ν : ℝ) (n : ℤ) : ℝ := √(((n : ℝ) + k + 1 / 2) ^ 2 + ν ^ 2)

/-- 主系列（定義）：重さは n + k、n は整数 -/
noncomputable def pH (k : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := sh (fun n : ℤ => (n : ℝ) + k) id
noncomputable def pE (k ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := sh (pa k ν) (fun n => n + 1)
noncomputable def pF (k ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := sh (fun n => pa k ν (n - 1)) (fun n => n - 1)

/-- 定理（中）：主系列はユニタリ -/
theorem principal_shift_unitary (k ν : ℝ) : UnitaryRep fip (pH k) (pE k ν) (pF k ν) := by
  refine model_unitary _ _ _ _ _ (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n _ => ?_) (fun n => ?_)
  · push_cast
    ring
  · show n + 1 - 1 = n
    ring
  · show pa k ν (n + 1 - 1) = pa k ν n
    rw [add_sub_cancel_right]
  · show n - 1 + 1 = n
    ring
  · unfold pa
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    push_cast
    ring

/-- 重さ j で Casimir −1 のベクトル（定義）：H w = j w、EF w = (j² − j + 1) w -/
def Wt (H E F : V →ₗ[ℂ] V) (j : ℝ) (w : V) : Prop :=
  H w = (j : ℂ) • w ∧ E (F w) = ((j ^ 2 - j + 1 : ℝ) : ℂ) • w

theorem Wt.fe (h : UnitaryRep ip H E F) {j : ℝ} {w : V} (hw : Wt H E F j w) :
    F (E w) = ((j ^ 2 + j + 1 : ℝ) : ℂ) • w := by
  rw [h.FE, hw.1, hw.2]
  push_cast
  module

theorem Wt.smul {j : ℝ} {w : V} (hw : Wt H E F j w) (c : ℂ) : Wt H E F j (c • w) := by
  constructor
  · rw [map_smul, hw.1, smul_comm]
  · rw [map_smul, map_smul, hw.2, smul_comm]

theorem Wt.up (h : UnitaryRep ip H E F) {j : ℝ} {w : V} (hw : Wt H E F j w) : Wt H E F (j + 1) (E w) := by
  constructor
  · rw [h.HE, hw.1, map_smul]
    push_cast
    module
  · rw [hw.fe h, map_smul]
    congr 2
    ring

theorem Wt.down (h : UnitaryRep ip H E F) {j : ℝ} {w : V} (hw : Wt H E F j w) : Wt H E F (j - 1) (F w) := by
  have h1 : H (F w) = ((j - 1 : ℝ) : ℂ) • F w := by
    rw [h.HF, hw.1, map_smul]
    push_cast
    module
  refine ⟨h1, ?_⟩
  have h2 := h.FE (F w)
  rw [hw.2, map_smul, h1] at h2
  have h3 : E (F (F w)) = ((j ^ 2 - j + 1 : ℝ) : ℂ) • F w - (2 : ℂ) • ((j - 1 : ℝ) : ℂ) • F w :=
    eq_sub_of_add_eq h2.symm
  rw [h3]
  push_cast
  module

/-- 計算（中）：‖Ew‖² = ((j + ½)² + ¾)‖w‖²、‖Fw‖² = ((j − ½)² + ¾)‖w‖² -/
theorem Wt.norms (h : UnitaryRep ip H E F) {j : ℝ} {w : V} (hw : Wt H E F j w) :
    ip (E w) (E w) = (((j + 1 / 2) ^ 2 + 3 / 4 : ℝ) : ℂ) * ip w w ∧
    ip (F w) (F w) = (((j - 1 / 2) ^ 2 + 3 / 4 : ℝ) : ℂ) * ip w w := by
  constructor
  · rw [h.adjE, hw.fe h, h.smul_right]
    congr 2
    ring
  · rw [adjF h, hw.2, h.smul_right]
    congr 2
    ring

theorem pa_om (k : ℝ) (n : ℤ) : 0 < pa k om n ∧
    ((pa k om n : ℝ) : ℂ) * pa k om n = ((((n : ℝ) + k) ^ 2 + (n + k) + 1 : ℝ) : ℂ) := by
  have h : 0 < ((n : ℝ) + k + 1 / 2) ^ 2 + om ^ 2 := by
    rw [om_sq]
    positivity
  refine ⟨Real.sqrt_pos.2 h, ?_⟩
  rw [← Complex.ofReal_mul, pa, Real.mul_self_sqrt h.le, om_sq]
  congr 1
  ring

/-- 上げる列と下げる列（定義） -/
noncomputable def upSeq (E : V →ₗ[ℂ] V) (k : ℝ) (v : V) : ℕ → V
  | 0 => v
  | n + 1 => ((pa k om n : ℝ) : ℂ)⁻¹ • E (upSeq E k v n)
noncomputable def dnSeq (F : V →ₗ[ℂ] V) (k : ℝ) (v : V) : ℕ → V
  | 0 => v
  | n + 1 => ((pa k om (-(n : ℤ) - 1) : ℝ) : ℂ)⁻¹ • F (dnSeq F k v n)

theorem upSeq_wt (h : UnitaryRep ip H E F) {k : ℝ} {v : V} (hv : Wt H E F k v) (n : ℕ) :
    Wt H E F (k + n) (upSeq E k v n) := by
  induction n with
  | zero => simpa [upSeq] using hv
  | succ n ih =>
    have h1 := (ih.up h).smul ((pa k om n : ℝ) : ℂ)⁻¹
    rw [Nat.cast_succ, ← add_assoc]
    exact h1

theorem dnSeq_wt (h : UnitaryRep ip H E F) {k : ℝ} {v : V} (hv : Wt H E F k v) (n : ℕ) :
    Wt H E F (k - n) (dnSeq F k v n) := by
  induction n with
  | zero => simpa [dnSeq] using hv
  | succ n ih =>
    have h1 := (ih.down h).smul ((pa k om (-(n : ℤ) - 1) : ℝ) : ℂ)⁻¹
    rw [Nat.cast_succ, ← sub_sub]
    exact h1

/-- 整数で番号をつけた列（定義） -/
noncomputable def seqZ (E F : V →ₗ[ℂ] V) (k : ℝ) (v : V) (n : ℤ) : V :=
  if 0 ≤ n then upSeq E k v n.toNat else dnSeq F k v (-n).toNat

theorem seqZ_nat (k : ℝ) (v : V) (n : ℕ) : seqZ E F k v (n : ℤ) = upSeq E k v n := by
  unfold seqZ
  rw [if_pos (Int.ofNat_nonneg n), Int.toNat_ofNat]

theorem seqZ_neg (k : ℝ) (v : V) (n : ℕ) : seqZ E F k v (-(n : ℤ)) = dnSeq F k v n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold seqZ
    rw [if_neg (by push_cast; omega), neg_neg, Int.toNat_ofNat]

/-- 定理（重）：列の上での H, E, F の作用は主系列 ν = √3/2 の式 -/
theorem seqZ_action (h : UnitaryRep ip H E F) {k : ℝ} {v : V} (hv : Wt H E F k v) (n : ℤ) :
    H (seqZ E F k v n) = (((n : ℝ) + k : ℝ) : ℂ) • seqZ E F k v n ∧
    E (seqZ E F k v n) = ((pa k om n : ℝ) : ℂ) • seqZ E F k v (n + 1) ∧
    F (seqZ E F k v n) = ((pa k om (n - 1) : ℝ) : ℂ) • seqZ E F k v (n - 1) := by
  have h0 : ∀ m, ((pa k om m : ℝ) : ℂ) ≠ 0 := fun m => Complex.ofReal_ne_zero.2 (pa_om k m).1.ne'
  have eU : ∀ m : ℕ, E (upSeq E k v m) = ((pa k om m : ℝ) : ℂ) • upSeq E k v (m + 1) := fun m => by
    show _ = _ • (_ • E (upSeq E k v m))
    rw [smul_smul, mul_inv_cancel₀ (h0 _), one_smul]
  have fD : ∀ m : ℕ, F (dnSeq F k v m) = ((pa k om (-(m : ℤ) - 1) : ℝ) : ℂ) • dnSeq F k v (m + 1) := fun m => by
    show _ = _ • (_ • F (dnSeq F k v m))
    rw [smul_smul, mul_inv_cancel₀ (h0 _), one_smul]
  have fU : ∀ m : ℕ, F (upSeq E k v (m + 1)) = ((pa k om m : ℝ) : ℂ) • upSeq E k v m := fun m => by
    show F (_ • E (upSeq E k v m)) = _
    rw [map_smul, (upSeq_wt h hv m).fe h, smul_smul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ (h0 _), (pa_om k m).2]
    push_cast
    ring
  have eD : ∀ m : ℕ, E (dnSeq F k v (m + 1)) = ((pa k om (-(m : ℤ) - 1) : ℝ) : ℂ) • dnSeq F k v m := fun m => by
    show E (_ • F (dnSeq F k v m)) = _
    rw [map_smul, (dnSeq_wt h hv m).2, smul_smul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ (h0 _), (pa_om k _).2]
    push_cast
    ring
  have hpos : ∀ m : ℕ, H (seqZ E F k v (m : ℤ)) = ((((m : ℤ) : ℝ) + k : ℝ) : ℂ) • seqZ E F k v (m : ℤ) ∧
      E (seqZ E F k v (m : ℤ)) = ((pa k om (m : ℤ) : ℝ) : ℂ) • seqZ E F k v ((m : ℤ) + 1) ∧
      F (seqZ E F k v (m : ℤ)) = ((pa k om ((m : ℤ) - 1) : ℝ) : ℂ) • seqZ E F k v ((m : ℤ) - 1) := by
    intro m
    have e1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [seqZ_nat, (upSeq_wt h hv m).1, Int.cast_natCast, add_comm k]
    · rw [e1, seqZ_nat, seqZ_nat, eU]
    · cases m with
      | zero =>
        have e2 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
        have e3 := fD 0
        have e4 : -((0 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) - 1 := by norm_num
        rw [e4] at e3
        rw [seqZ_nat]
        refine e3.trans ?_
        rw [e2, seqZ_neg]
      | succ m =>
        have e2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        rw [e2, seqZ_nat, seqZ_nat, fU]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos m
  · cases m with
    | zero => exact hpos 0
    | succ m =>
      have e1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      have e2 : -((m + 1 : ℕ) : ℤ) - 1 = -((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      have e3 : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [seqZ_neg, (dnSeq_wt h hv (m + 1)).1]
        congr 2
        push_cast
        ring
      · rw [e1, seqZ_neg, seqZ_neg, eD, e3]
      · rw [seqZ_neg, fD, e2, seqZ_neg]

/-- 定理（重）：列の内積は ⟨u_a, u_b⟩ = δ_ab ⟨v, v⟩ -/
theorem seqZ_ip (h : UnitaryRep ip H E F) {k : ℝ} {v : V} (hv : Wt H E F k v) (a b : ℤ) :
    ip (seqZ E F k v a) (seqZ E F k v b) = if a = b then ip v v else 0 := by
  have hz : ∀ (q : ℝ) (x : V), 0 < q → ip (((q : ℝ) : ℂ)⁻¹ • x) (((q : ℝ) : ℂ)⁻¹ • x)
      = (((q : ℝ) : ℂ) * q)⁻¹ * ip x x := by
    intro q x hq
    rw [h.smul_right, ip_smul_left h, map_inv₀, Complex.conj_ofReal, mul_inv]
    ring
  have hU : ∀ m : ℕ, ip (upSeq E k v m) (upSeq E k v m) = ip v v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show ip (_ • E (upSeq E k v m)) (_ • E (upSeq E k v m)) = _
      rw [hz _ _ (pa_om k m).1, ((upSeq_wt h hv m).norms h).1, ih, ← mul_assoc]
      have h1 := (pa_om k m).2
      have h2 : (((pa k om m : ℝ) : ℂ) * pa k om m) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (pa_om k m).1.ne') (Complex.ofReal_ne_zero.2 (pa_om k m).1.ne')
      have h3 : (((k + m + 1 / 2) ^ 2 + 3 / 4 : ℝ) : ℂ) = ((pa k om m : ℝ) : ℂ) * pa k om m := by
        rw [h1]
        push_cast
        ring
      rw [h3, inv_mul_cancel₀ h2, one_mul]
  have hD : ∀ m : ℕ, ip (dnSeq F k v m) (dnSeq F k v m) = ip v v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show ip (_ • F (dnSeq F k v m)) (_ • F (dnSeq F k v m)) = _
      rw [hz _ _ (pa_om k _).1, ((dnSeq_wt h hv m).norms h).2, ih, ← mul_assoc]
      have h1 := (pa_om k (-(m : ℤ) - 1)).2
      have h2 : (((pa k om (-(m : ℤ) - 1) : ℝ) : ℂ) * pa k om (-(m : ℤ) - 1)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (pa_om k _).1.ne') (Complex.ofReal_ne_zero.2 (pa_om k _).1.ne')
      have h3 : (((k - m - 1 / 2) ^ 2 + 3 / 4 : ℝ) : ℂ)
          = ((pa k om (-(m : ℤ) - 1) : ℝ) : ℂ) * pa k om (-(m : ℤ) - 1) := by
        rw [h1]
        push_cast
        ring
      rw [h3, inv_mul_cancel₀ h2, one_mul]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    obtain ⟨m, rfl | rfl⟩ := a.eq_nat_or_neg
    · rw [seqZ_nat, hU]
    · rw [seqZ_neg, hD]
  · rw [if_neg hab]
    have h1 := h.adjH (seqZ E F k v a) (seqZ E F k v b)
    rw [(seqZ_action h hv a).1, (seqZ_action h hv b).1, ip_smul_left h, h.smul_right, Complex.conj_ofReal] at h1
    have h2 : (((a : ℝ) + k : ℝ) : ℂ) - (((b : ℝ) + k : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      refine Complex.ofReal_ne_zero.2 fun h3 => hab ?_
      have h4 : (a : ℝ) = b := by linarith
      exact_mod_cast h4
    exact (mul_eq_zero.1 (show _ * _ = (0 : ℂ) by rw [sub_mul, h1, sub_self])).resolve_left h2

/-- Casimir −1 の表現は主系列（定理・重）：ユニタリな表現の、重さ k、Casimir −1 の 0 でないベクトル v について、
    (1) ‖Ev‖² = ((k + ½)² + ¾)‖v‖²、‖Fv‖² = ((k − ½)² + ¾)‖v‖²。
    (2) 主系列（重さ n + k、ν = √3/2）から V への線形写像 T があり、T e₀ = v、H, E, F と可換、
        内積を ⟨v, v⟩ 倍に保ち、単射。 -/
theorem minusOne_principal (h : UnitaryRep ip H E F) {v : V} (hv : v ≠ 0) {k : ℝ} (hH : H v = (k : ℂ) • v)
    (hC : cas (gP H E F) (gD E F) (gK H E F) v = -v) :
    (ip (E v) (E v) = (((k + 1 / 2) ^ 2 + 3 / 4 : ℝ) : ℂ) * ip v v ∧
      ip (F v) (F v) = (((k - 1 / 2) ^ 2 + 3 / 4 : ℝ) : ℂ) * ip v v) ∧
    ∃ T : (ℤ →₀ ℂ) →ₗ[ℂ] V, T (Finsupp.single 0 1) = v ∧
      (∀ x, T (pH k x) = H (T x) ∧ T (pE k om x) = E (T x) ∧ T (pF k om x) = F (T x)) ∧
      (∀ x y, ip (T x) (T y) = ip v v * fip x y) ∧ Function.Injective T := by
  rw [(real_generators h).2, hH, map_smul, hH] at hC
  have hw : Wt H E F k v := by
    refine ⟨hH, ?_⟩
    have h1 : E (F v) = (k : ℂ) • (k : ℂ) • v - (k : ℂ) • v + v := by
      have h2 := sub_eq_iff_eq_add.1 hC
      rw [h2]
      abel
    rw [h1]
    push_cast
    module
  refine ⟨hw.norms h, Finsupp.linearCombination ℂ (seqZ E F k v), ?_, ?_, ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    rfl
  · intro x
    refine @Finsupp.induction_linear _ _ _ (fun x =>
      Finsupp.linearCombination ℂ (seqZ E F k v) (pH k x) = H (Finsupp.linearCombination ℂ (seqZ E F k v) x) ∧
      Finsupp.linearCombination ℂ (seqZ E F k v) (pE k om x) = E (Finsupp.linearCombination ℂ (seqZ E F k v) x) ∧
      Finsupp.linearCombination ℂ (seqZ E F k v) (pF k om x) = F (Finsupp.linearCombination ℂ (seqZ E F k v) x))
      x ?_ ?_ ?_
    · simp
    · rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
      simp only [map_add, f1, f2, f3, g1, g2, g3, and_self]
    · intro n a
      obtain ⟨a1, a2, a3⟩ := seqZ_action h hw n
      unfold pH pE pF
      simp only [sh_single, Finsupp.linearCombination_single, map_smul, a1, a2, a3, smul_smul, id]
      refine ⟨?_, ?_, ?_⟩ <;> rw [mul_comm]
  · have hiso : ∀ x y, ip (Finsupp.linearCombination ℂ (seqZ E F k v) x)
        (Finsupp.linearCombination ℂ (seqZ E F k v) y) = ip v v * fip x y := by
      have r0 : ∀ z, ip z 0 = 0 := fun z => by
        have := h.smul_right 0 z 0
        rwa [zero_smul, zero_mul] at this
      have l0 : ∀ z, ip 0 z = 0 := fun z => by rw [← h.symm, r0, map_zero]
      intro x y
      refine @Finsupp.induction_linear _ _ _ (fun x => ip (Finsupp.linearCombination ℂ (seqZ E F k v) x)
        (Finsupp.linearCombination ℂ (seqZ E F k v) y) = ip v v * fip x y) x ?_ ?_ ?_
      · beta_reduce
        rw [map_zero, l0, fip_zero_left, mul_zero]
      · intro f g hf hg
        rw [map_add, ip_add_left h, hf, hg, fip_add_left, mul_add]
      · intro a c
        refine @Finsupp.induction_linear _ _ _ (fun y => ip (Finsupp.linearCombination ℂ (seqZ E F k v)
          (Finsupp.single a c)) (Finsupp.linearCombination ℂ (seqZ E F k v) y)
            = ip v v * fip (Finsupp.single a c) y) y ?_ ?_ ?_
        · beta_reduce
          rw [map_zero, r0, fip_zero_right, mul_zero]
        · intro f g hf hg
          rw [map_add, h.add_right, hf, hg, fip_add_right, mul_add]
        · intro b d
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, h.smul_right, ip_smul_left h,
            seqZ_ip h hw, fip_single]
          split_ifs <;> ring
    refine ⟨hiso, fun x y hxy => ?_⟩
    by_contra hne
    have h1 : x - y ≠ 0 := sub_ne_zero.2 hne
    have h2 := hiso (x - y) (x - y)
    rw [map_sub, hxy, sub_self] at h2
    have h3 : ip (0 : V) 0 = 0 := by
      have := h.smul_right 0 0 0
      rwa [zero_smul, zero_mul] at this
    rw [h3] at h2
    have h4 := fip_pos (x - y) h1
    have h5 := h.pos v hv
    rcases mul_eq_zero.1 h2.symm with h6 | h6
    · rw [h6] at h5
      exact lt_irrefl _ h5
    · rw [h6] at h4
      exact lt_irrefl _ h4

end Principal

/-! ### 2. 静的な W の摂動の重さ -/

/-- u₁ = e^{−s/2} cos ωs、u₂ = e^{−s/2} sin ωs（定義、ω = √3/2） -/
noncomputable def u1 (s : ℝ) : ℝ := Real.exp (-(s / 2)) * Real.cos (om * s)
noncomputable def u2 (s : ℝ) : ℝ := Real.exp (-(s / 2)) * Real.sin (om * s)

theorem u_smooth (k : ℕ) : ContDiff ℝ k u1 ∧ ContDiff ℝ k u2 := by
  have h1 : ContDiff ℝ k fun s : ℝ => Real.exp (-(s / 2)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const 2).neg
  have h2 : ContDiff ℝ k fun s : ℝ => om * s := contDiff_const.mul contDiff_id
  exact ⟨h1.mul (Real.contDiff_cos.comp h2), h1.mul (Real.contDiff_sin.comp h2)⟩

theorem u_deriv (s : ℝ) : HasDerivAt u1 (-(1 / 2) * u1 s - om * u2 s) s ∧
    HasDerivAt u2 (-(1 / 2) * u2 s + om * u1 s) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2))) (Real.exp (-(s / 2)) * -(1 / 2)) s :=
    (((hasDerivAt_id' s).div_const 2).neg).exp
  have h2 : HasDerivAt (fun s : ℝ => om * s) (om * 1) s := (hasDerivAt_id' s).const_mul om
  constructor
  · refine (h1.mul h2.cos).congr_deriv ?_
    unfold u1 u2
    ring
  · refine (h1.mul h2.sin).congr_deriv ?_
    unfold u1 u2
    ring

/-- 補題（中）：静的な関数の上で P は 0、D は −∂_s -/
theorem static_PD (φ ψ : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ) (h1 : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hd : ∀ s, HasDerivAt φ (ψ s) s) : eP (lift1 φ h0) = 0 ∧ eD (lift1 φ h0) = -lift1 ψ h1 := by
  constructor
  · show kP (lift1 φ h0) = 0
    rw [kP_apply, lift1_t]
  · show kD (lift1 φ h0) = _
    rw [kD_apply, lift1_t, mul_zero, zero_sub, lift1_s φ ψ h0 h1 hd]

/-- 静的な W の重さ（定理・重）：(1) 静的な関数は時間並進 P で 0。
    (2) 伸縮 D は u₁, u₂ を (½u₁ + ωu₂, ½u₂ − ωu₁) に送る。つまり複素数で書いた u₁ ∓ iu₂ = e^{−Δs}、
        Δ = ½ ± iω は D の固有関数で、固有値は Δ。
    (3) 静的な φ で C φ = −φ ⇔ φ = a u₁ + b u₂。 -/
theorem static_weight :
    (∀ (φ : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ), eP (lift1 φ h0) = 0) ∧
    (∀ x : Fin 2 → ℝ,
      (eD (lift1 u1 fun k => (u_smooth k).1)).1 x = 1 / 2 * u1 (x 1) + om * u2 (x 1) ∧
      (eD (lift1 u2 fun k => (u_smooth k).2)).1 x = 1 / 2 * u2 (x 1) - om * u1 (x 1)) ∧
    (∀ s : ℝ, ((u1 s : ℝ) : ℂ) - I * u2 s = Complex.exp (-((1 / 2 + om * I) * s)) ∧
      ∀ x : Fin 2 → ℝ, (((eD (lift1 u1 fun k => (u_smooth k).1)).1 x : ℝ) : ℂ)
          - I * ((eD (lift1 u2 fun k => (u_smooth k).2)).1 x : ℝ)
        = (1 / 2 + om * I) * (((u1 (x 1) : ℝ) : ℂ) - I * u2 (x 1))) ∧
    (∀ (φ : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ), cas eP eD eK (lift1 φ h0) = -lift1 φ h0 ↔
      ∃ a b : ℝ, ∀ s, φ s = a * u1 s + b * u2 s) := by
  have c1 : ∀ k : ℕ, ContDiff ℝ k fun s => -(1 / 2) * u1 s - om * u2 s := fun k =>
    (contDiff_const.mul (u_smooth k).1).sub (contDiff_const.mul (u_smooth k).2)
  have c2 : ∀ k : ℕ, ContDiff ℝ k fun s => -(1 / 2) * u2 s + om * u1 s := fun k =>
    (contDiff_const.mul (u_smooth k).2).add (contDiff_const.mul (u_smooth k).1)
  have hD : ∀ x : Fin 2 → ℝ,
      (eD (lift1 u1 fun k => (u_smooth k).1)).1 x = 1 / 2 * u1 (x 1) + om * u2 (x 1) ∧
      (eD (lift1 u2 fun k => (u_smooth k).2)).1 x = 1 / 2 * u2 (x 1) - om * u1 (x 1) := by
    intro x
    rw [(static_PD u1 _ (fun k => (u_smooth k).1) c1 fun s => (u_deriv s).1).2,
      (static_PD u2 _ (fun k => (u_smooth k).2) c2 fun s => (u_deriv s).2).2]
    constructor
    · show -(-(1 / 2) * u1 (x 1) - om * u2 (x 1)) = _
      ring
    · show -(-(1 / 2) * u2 (x 1) + om * u1 (x 1)) = _
      ring
  refine ⟨fun φ h0 => ?_, hD, fun s => ⟨?_, fun x => ?_⟩, fun φ h0 => ?_⟩
  · show kP (lift1 φ h0) = 0
    rw [kP_apply, lift1_t]
  · have e : -((1 / 2 + (om : ℂ) * I) * (s : ℂ)) = ((-(s / 2) : ℝ) : ℂ) + ((-(om * s) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    unfold u1 u2
    push_cast
    ring
  · rw [(hD x).1, (hD x).2]
    push_cast
    linear_combination ((om : ℂ) * u2 (x 1)) * Complex.I_sq
  · have hd : ∀ g : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k g) →
        (∀ k : ℕ, ContDiff ℝ k (deriv g)) ∧ ∀ s, HasDerivAt g (deriv g s) s := by
      intro g hg
      refine ⟨fun k => ?_, fun s => ((hg 1).differentiable (by norm_num) s).hasDerivAt⟩
      have := hg (k + 1)
      push_cast at this
      exact (contDiff_succ_iff_deriv.1 this).2.2
    obtain ⟨d1, d1'⟩ := hd φ h0
    obtain ⟨_, d2'⟩ := hd (deriv φ) d1
    rw [static_iff φ (deriv φ) (deriv (deriv φ)) h0 d1' d2']
    constructor
    · intro h
      obtain ⟨a, b, hab⟩ := static_solution φ (deriv φ) (deriv (deriv φ)) d1' d2' h
      refine ⟨a, b, fun s => ?_⟩
      rw [hab]
      unfold u1 u2
      ring
    · rintro ⟨a, b, hab⟩ s
      have hφ : φ = fun s => a * u1 s + b * u2 s := funext hab
      have e1 : ∀ s, HasDerivAt φ (a * (-(1 / 2) * u1 s - om * u2 s) + b * (-(1 / 2) * u2 s + om * u1 s)) s := by
        intro s
        rw [hφ]
        exact ((u_deriv s).1.const_mul a).add ((u_deriv s).2.const_mul b)
      have e2 : deriv φ = fun s => a * (-(1 / 2) * u1 s - om * u2 s) + b * (-(1 / 2) * u2 s + om * u1 s) :=
        funext fun s => (e1 s).deriv
      have e3 := (((((u_deriv s).1.const_mul (-(1 / 2))).sub ((u_deriv s).2.const_mul om)).const_mul a).add
        ((((u_deriv s).2.const_mul (-(1 / 2))).add ((u_deriv s).1.const_mul om)).const_mul b))
      have e4 : deriv (deriv φ) s
          = a * (-(1 / 2) * (-(1 / 2) * u1 s - om * u2 s) - om * (-(1 / 2) * u2 s + om * u1 s))
            + b * (-(1 / 2) * (-(1 / 2) * u2 s + om * u1 s) + om * (-(1 / 2) * u1 s - om * u2 s)) := by
        rw [e2]
        exact e3.deriv
      rw [e4, e2, hab]
      have hsq := om_sq
      linear_combination (-(a * u1 s) - b * u2 s) * hsq

/-! ### 3. 首の W の方程式を 4 次元の Yang–Mills から -/

/-- 定理（重）：首の計量（ℓ = 1、−e^{2s}dt² + ds² + dΩ²）と磁気的な静的な W の、4 次元の SU(2) の
    Yang–Mills の方程式の 12 成分 ⇔ 首の上の □W = W(W² − 1) -/
theorem neck_ym_from_4d (W : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k W) :
    (∀ (s θ : ℝ) (a : Fin 3) (j : Fin 4), Real.sin θ ≠ 0 →
      CFT.DyonNeck.ymRes Real.exp (fun _ => 1) (fun _ => 1) W (fun _ => 0) (fun _ => 0) s θ a j = 0) ↔
    ymRes (lift1 W h0) = 0 := by
  have hd : ∀ g : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k g) →
      (∀ k : ℕ, ContDiff ℝ k (deriv g)) ∧ ∀ s, HasDerivAt g (deriv g s) s := by
    intro g hg
    refine ⟨fun k => ?_, fun s => ((hg 1).differentiable (by norm_num) s).hasDerivAt⟩
    have := hg (k + 1)
    push_cast at this
    exact (contDiff_succ_iff_deriv.1 this).2.2
  obtain ⟨d1, d1'⟩ := hd W h0
  obtain ⟨d2, d2'⟩ := hd (deriv W) d1
  have hW : ∀ s, CFT.DyonNeck.resW Real.exp (fun _ => 1) (fun _ => 1) W (fun _ => 0) (fun _ => 0) s
      = Real.exp s * (deriv (deriv W) s + deriv W s - W s * (W s * W s - 1)) := by
    intro s
    have e : CFT.DyonNeck.pW Real.exp (fun _ => 1) W (fun _ => 0) = fun y => Real.exp y * deriv W y := by
      funext y
      unfold CFT.DyonNeck.pW
      simp
    unfold CFT.DyonNeck.resW
    rw [e, ((Real.hasDerivAt_exp s).mul (d2' s)).deriv]
    simp
    ring
  have hU : ∀ s, CFT.DyonNeck.resU Real.exp (fun _ => 1) (fun _ => 1) W (fun _ => 0) (fun _ => 0) s = 0 := by
    intro s
    have e : CFT.DyonNeck.pU Real.exp (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
      funext y
      unfold CFT.DyonNeck.pU
      simp
    unfold CFT.DyonNeck.resU
    rw [e]
    simp
  have hbox : ∀ x : Fin 2 → ℝ, (ymRes (lift1 W h0)).1 x
      = deriv (deriv W) (x 1) + deriv W (x 1) - W (x 1) * (W (x 1) * W (x 1) - 1) := by
    intro x
    unfold ymRes
    rw [neck_sl2.2.2, lift1_t, map_zero, mul_zero, sub_zero, lift1_s W (deriv W) h0 d1 d1',
      lift1_s (deriv W) (deriv (deriv W)) d1 d2 d2']
    rfl
  have ht := fun (s θ : ℝ) (hθ : Real.sin θ ≠ 0) (a : Fin 3) (j : Fin 4) =>
    CFT.DyonNeck.ymRes_table (S := Set.univ) isOpen_univ (N := Real.exp) (A := fun _ => 1) (R := fun _ => 1) W
      (fun _ => 0) (fun _ => 0) (fun y _ => (Real.exp_pos y).ne') (fun _ _ => one_ne_zero)
      (fun _ _ => one_ne_zero) (Set.mem_univ s) hθ a j
  constructor
  · intro h
    refine Subtype.ext (funext fun x => ?_)
    have hs : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
    have h1 := h (x 1) (Real.pi / 2) 1 3 hs
    rw [ht (x 1) (Real.pi / 2) hs 1 3] at h1
    have h2 : CFT.DyonNeck.resW Real.exp (fun _ => 1) (fun _ => 1) W (fun _ => 0) (fun _ => 0) (x 1) = 0 := h1
    rw [hW] at h2
    rw [hbox]
    exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
  · intro h s θ a j hθ
    have h1 := hbox fun _ => s
    rw [h] at h1
    have h2 : CFT.DyonNeck.resW Real.exp (fun _ => 1) (fun _ => 1) W (fun _ => 0) (fun _ => 0) s = 0 := by
      rw [hW, ← h1]
      exact mul_zero _
    rw [ht s θ hθ a j, h2, hU]
    fin_cases a <;> fin_cases j <;> simp

/-! ### 4. 見出し -/

/-- XIV.7 の見出し（組立て・重）：二つの n は別物。`xiv7_headline`（最低の重さをもつユニタリな表現の Casimir は
    h(h − 1) ≥ −1/4 で −1 でない、首の Killing ベクトル場の Casimir = □、静的な摂動の節の間隔 2π/√3）に加えて
    (1) 量子の n は Ω の振動子の準位 n + ½：`Osc.quantum_n`。φ_n は L²(ℝ) の直交系。
    (2) 古典の n の側：静的な W の摂動は P で消え、e^{−Δs} は D の固有関数で固有値は Δ = ½ + i√3/2（複素共役が ½ − i√3/2、`delta_both`）。
    (3) Casimir −1 のユニタリな表現の重さのベクトルは、主系列 ν = √3/2 の表現をつくる。
    (4) 首の W の方程式は 4 次元の Yang–Mills の 12 成分と同値（静的な W）。
    「離散系列」は普遍被覆の意味で、最低の重さ h > 0 の全体を指す。 -/
theorem xiv7_full {M : ℝ} (hM : 0 < M) :
    ((∀ n, Osc.phi M n ≠ 0 ∧ Osc.ham (M : ℂ) (Osc.phi M n) = ((n : ℂ) + 1 / 2) • Osc.phi M n) ∧
      (∀ a b, Osc.l2 (Osc.phi M a) (Osc.phi M b) = if a = b then ((√(Real.pi / M) : ℝ) : ℂ) else 0) ∧
      (∀ n : ℕ, Osc.oH (M : ℂ) (Osc.phi M n) = (((n : ℂ) + 1 / 2) / 2) • Osc.phi M n) ∧
      Osc.oF (M : ℂ) (Osc.phi M 0) = 0 ∧ Osc.oF (M : ℂ) (Osc.phi M 1) = 0 ∧
      (∀ n k : ℕ, ∃ c : ℂ, c ≠ 0 ∧ (Osc.oE (M : ℂ) ^ k) (Osc.phi M n) = c • Osc.phi M (n + 2 * k)) ∧
      (UnitaryRep fip Osc.lH Osc.lE Osc.lF ∧ Function.Injective (Osc.toFun M) ∧
        (∀ n, Osc.toFun M (Finsupp.single n 1) = Osc.phi M n) ∧
        ∀ x, Osc.toFun M (Osc.lH x) = Osc.oH (M : ℂ) (Osc.toFun M x) ∧
          Osc.toFun M (Osc.lE x) = Osc.oE (M : ℂ) (Osc.toFun M x) ∧
          Osc.toFun M (Osc.lF x) = Osc.oF (M : ℂ) (Osc.toFun M x)) ∧
      ∀ f, cas (gP (Osc.oH (M : ℂ)) (Osc.oE (M : ℂ)) (Osc.oF (M : ℂ))) (gD (Osc.oE (M : ℂ)) (Osc.oF (M : ℂ)))
        (gK (Osc.oH (M : ℂ)) (Osc.oE (M : ℂ)) (Osc.oF (M : ℂ))) f = (-3 / 16 : ℂ) • f) ∧
    ((∀ (φ : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ), eP (lift1 φ h0) = 0) ∧
      (∀ s : ℝ, ((u1 s : ℝ) : ℂ) - I * u2 s = Complex.exp (-((1 / 2 + om * I) * s)) ∧
        ∀ x : Fin 2 → ℝ, (((eD (lift1 u1 fun k => (u_smooth k).1)).1 x : ℝ) : ℂ)
            - I * ((eD (lift1 u2 fun k => (u_smooth k).2)).1 x : ℝ)
          = (1 / 2 + om * I) * (((u1 (x 1) : ℝ) : ℂ) - I * u2 (x 1))) ∧
      (∀ (φ : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ), cas eP eD eK (lift1 φ h0) = -lift1 φ h0 ↔
        ∃ a b : ℝ, ∀ s, φ s = a * u1 s + b * u2 s) ∧
      (1 / 2 + (om : ℂ) * I) * ((1 / 2 + (om : ℂ) * I) - 1) = -1) ∧
    (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) (H E F : V →ₗ[ℂ] V), UnitaryRep ip H E F →
      ∀ (v : V) (k : ℝ), v ≠ 0 → H v = (k : ℂ) • v → cas (gP H E F) (gD E F) (gK H E F) v = -v →
        ∃ T : (ℤ →₀ ℂ) →ₗ[ℂ] V, T (Finsupp.single 0 1) = v ∧
          (∀ x, T (pH k x) = H (T x) ∧ T (pE k om x) = E (T x) ∧ T (pF k om x) = F (T x)) ∧
          (∀ x y, ip (T x) (T y) = ip v v * fip x y) ∧ Function.Injective T) ∧
    (∀ (W : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k W),
      (∀ (s θ : ℝ) (a : Fin 3) (j : Fin 4), Real.sin θ ≠ 0 →
        CFT.DyonNeck.ymRes Real.exp (fun _ => 1) (fun _ => 1) W (fun _ => 0) (fun _ => 0) s θ a j = 0) ↔
      ymRes (lift1 W h0) = 0) := by
  obtain ⟨q1, _, ⟨g1, g2, g3, _, q3⟩, q4, ⟨q5, q6, q7, q8⟩, _, _⟩ := Osc.quantum_n hM
  obtain ⟨s1, _, s3, s4⟩ := static_weight
  refine ⟨⟨q1, Osc.phi_orthogonal hM, q5, q6, q7, q8, q4, fun f => ?_⟩, ⟨s1, s3, s4, ?_⟩,
    fun ip H E F h v k hv hH hC => (minusOne_principal h hv hH hC).2, neck_ym_from_4d⟩
  · rw [g1, g2, g3]
    exact q3 f
  · have h := congrArg (fun r : ℝ => (r : ℂ)) om_sq
    push_cast at h
    linear_combination (om : ℂ) ^ 2 * Complex.I_sq - h

/-! ### 5. 一般の重さの主系列の Casimir と、Δ の 3 乗 -/

/-- 定理（中）：重さ n + k（k は任意の実数）の主系列の Casimir は −1/4 − ν² -/
theorem principal_shift_casimir (k ν : ℝ) (x : ℤ →₀ ℂ) :
    cas (gP (pH k) (pE k ν) (pF k ν)) (gD (pE k ν) (pF k ν)) (gK (pH k) (pE k ν) (pF k ν)) x
      = ((-1 / 4 - ν ^ 2 : ℝ) : ℂ) • x := by
  rw [(real_generators (principal_shift_unitary k ν)).2]
  refine @Finsupp.induction_linear _ _ _ (fun x => pH k (pH k x) - pH k x - pE k ν (pF k ν x)
    = ((-1 / 4 - ν ^ 2 : ℝ) : ℂ) • x) x ?_ ?_ ?_
  · simp
  · intro f g hf hg
    beta_reduce at hf hg ⊢
    simp only [map_add, smul_add, ← hf, ← hg]
    abel
  · intro n a
    beta_reduce
    unfold pH pE pF
    have h : ((pa k ν (n - 1) : ℝ) : ℂ) * pa k ν (n - 1)
        = ((((n : ℝ) + k - 1 / 2) ^ 2 + ν ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, pa, Real.mul_self_sqrt (by positivity)]
      push_cast
      ring
    simp only [sh_single, id, sub_add_cancel, ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
    congr 1
    rw [← mul_assoc ((pa k ν (n - 1) : ℝ) : ℂ), h]
    push_cast
    ring

/-- 定理（中）：ν = √3/2 の主系列の Casimir は、どの重さ k でも −1。`minusOne_principal` の仮定はどの k でもみたされる -/
theorem principal_shift_minusOne (k : ℝ) (x : ℤ →₀ ℂ) :
    cas (gP (pH k) (pE k om) (pF k om)) (gD (pE k om) (pF k om)) (gK (pH k) (pE k om) (pF k om)) x = -x := by
  rw [principal_shift_casimir, om_sq, show (-1 / 4 - 3 / 4 : ℝ) = -1 by norm_num]
  simp

/-- 計算（中）：Δ = ½ ± i√3/2 は Δ² − Δ + 1 = 0 の二つの根で、Δ³ = −1（1 の原始 6 乗根）。
    (Δ + 1)(Δ² − Δ + 1) = Δ³ + 1、k² + k + 1 = (k + Δ)(k + Δ̄) -/
theorem delta_both :
    (∀ Δ : ℂ, Δ * (Δ - 1) = -1 ↔ Δ = 1 / 2 + om * I ∨ Δ = 1 / 2 - om * I) ∧
    (1 / 2 + (om : ℂ) * I) ^ 3 = -1 ∧ (1 / 2 - (om : ℂ) * I) ^ 3 = -1 ∧
    (∀ Δ : ℂ, (Δ + 1) * (Δ ^ 2 - Δ + 1) = Δ ^ 3 + 1) ∧
    ∀ k : ℂ, k ^ 2 + k + 1 = (k + (1 / 2 + om * I)) * (k + (1 / 2 - om * I)) := by
  have h : (om : ℂ) ^ 2 = 3 / 4 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) om_sq
    push_cast at h
    exact h
  have hq : ((om : ℂ) * I) ^ 2 = -(3 / 4) := by
    rw [mul_pow, h, Complex.I_sq]
    ring
  refine ⟨fun Δ => ?_, ?_, ?_, fun Δ => by ring, fun k => ?_⟩
  · have hf : (Δ - (1 / 2 + om * I)) * (Δ - (1 / 2 - om * I)) = Δ * (Δ - 1) + 1 := by
      linear_combination -hq
    rw [← sub_eq_zero (b := (1 / 2 + (om : ℂ) * I)), ← sub_eq_zero (b := (1 / 2 - (om : ℂ) * I)), ← mul_eq_zero, hf]
    exact eq_neg_iff_add_eq_zero
  · linear_combination (3 / 2 + (om : ℂ) * I) * hq
  · linear_combination (3 / 2 - (om : ℂ) * I) * hq
  · linear_combination hq

/-- 定理（中）：静的な W の摂動は φ‴ = φ をみたす（Δ³ = −1 の現れ。∂³ − 1 = (∂ − 1)(∂² + ∂ + 1)） -/
theorem static_third_deriv (a b : ℝ) :
    deriv (deriv (deriv fun s => a * u1 s + b * u2 s)) = fun s => a * u1 s + b * u2 s := by
  have h : ∀ p q : ℝ, deriv (fun s => p * u1 s + q * u2 s)
      = fun s => (-(1 / 2) * p + om * q) * u1 s + (-om * p - 1 / 2 * q) * u2 s := by
    intro p q
    funext s
    refine (((u_deriv s).1.const_mul p).add ((u_deriv s).2.const_mul q)).deriv.trans ?_
    ring
  rw [h, h, h]
  funext s
  have hq := om_sq
  linear_combination ((3 / 2 * a - om * b) * u1 s + (3 / 2 * b + om * a) * u2 s) * hq

end CFT.TwoN
