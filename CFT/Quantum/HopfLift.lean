/-
  IX.34 の 1 段目:四元数の回転 R(y', y) と、S² の中の動きの S³ への持ち上げ

  S² = {y ∈ ℍ : y² = −1}(純虚の単位四元数)、S³ = {q ∈ ℍ : |q| = 1}。q は y を q y q⁻¹ に移す。
  y' ≠ −y のとき
    R(y', y) = (1 − y'y)/|1 − y'y|
  は単位四元数で、R(y', y) y = y' R(y', y)、R(y, y) = 1(`rot_norm`、`rot_mul`、`rot_self`)。

  定理:
    * sphere_iff:y² = −1 ⇔ y の実部が 0 で |y| = 1
    * exists_lift:X をコンパクトな距離空間、G : [0,1] × X → S² を連続とすると、連続な Q : [0,1] × X → S³ で
        Q(0, x) = 1、Q(t, x) G(0, x) = G(t, x) Q(t, x)
      となるものがある。G(·, x) が t によらない x では Q(t, x) = 1。

  Q は、各 t について [0,t] を n 等分し、となりどうしの回転 R を順に掛けて作る
  (被覆空間やファイバー束の一般論は使わない)。
  G(0, x) = i なら Q i Q⁻¹ = G(t, x)、つまりホップ写像 h(q) = q i q⁻¹ に沿った普通の意味の持ち上げである。
  一般には、出発点 G(0, x) を G(t, x) へ運ぶ回転の連続な族を与えるだけである。
  Q が一つに決まることは主張しない。
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace CFT.HopfDeg

open Quaternion Set

/-- S² = {y : y² = −1} -/
def IsS2 (y : ℍ[ℝ]) : Prop := y * y = -1

theorem IsS2.norm {y : ℍ[ℝ]} (h : IsS2 y) : ‖y‖ = 1 := by
  have h1 : ‖y‖ * ‖y‖ = 1 := by rw [← norm_mul, h, norm_neg, norm_one]
  nlinarith [norm_nonneg y]

/-- y² = −1 ⇔ 純虚で長さ 1 -/
theorem sphere_iff (y : ℍ[ℝ]) : IsS2 y ↔ y.re = 0 ∧ ‖y‖ = 1 := by
  constructor
  · intro h
    refine ⟨?_, h.norm⟩
    have hn : y.re * y.re + y.imI * y.imI + y.imJ * y.imJ + y.imK * y.imK = 1 := by
      have := Quaternion.normSq_eq_norm_mul_self y
      rw [h.norm, Quaternion.normSq_def'] at this
      linear_combination this
    have hr : y.re * y.re - y.imI * y.imI - y.imJ * y.imJ - y.imK * y.imK = -1 := by
      have := congrArg QuaternionAlgebra.re h
      simpa using this
    nlinarith
  · rintro ⟨h0, h1⟩
    have hn := Quaternion.normSq_eq_norm_mul_self y
    rw [h1, Quaternion.normSq_def', h0] at hn
    unfold IsS2
    ext
    · simp [h0]; linear_combination -hn
    · simp [h0]; ring
    · simp [h0]; ring
    · simp [h0]; ring

/-- 近い 2 点を結ぶ回転 -/
noncomputable def rot (y' y : ℍ[ℝ]) : ℍ[ℝ] := (‖1 - y' * y‖⁻¹ : ℝ) • (1 - y' * y)

/-- 真裏の点でなければ 1 − y'y ≠ 0 -/
theorem one_sub_ne {y' y : ℍ[ℝ]} (hy : IsS2 y) (h : ‖y' - y‖ < 2) : 1 - y' * y ≠ 0 := by
  intro h0
  have h1 : y' * y = 1 := (sub_eq_zero.mp h0).symm
  have h2 : y' = -y := by
    have h3 : y' * (y * y) = y := by rw [← mul_assoc, h1, one_mul]
    rw [show y * y = -1 from hy] at h3
    rw [← h3]; simp
  have h4 : ‖y' - y‖ = 2 := by
    have : y' - y = (-2 : ℝ) • y := by rw [h2, neg_smul, two_smul]; abel
    rw [this, norm_smul, hy.norm]; norm_num
  linarith

theorem rot_norm {y' y : ℍ[ℝ]} (hy : IsS2 y) (h : ‖y' - y‖ < 2) : ‖rot y' y‖ = 1 := by
  have h0 : ‖1 - y' * y‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_ne hy h)
  rw [rot, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]

/-- R(y', y) は y を y' に移す(真裏 y' = −y では R = 0 で、式は 0 = 0) -/
theorem rot_mul {y' y : ℍ[ℝ]} (hy : IsS2 y) (hy' : IsS2 y') : rot y' y * y = y' * rot y' y := by
  have h : (1 - y' * y) * y = y' * (1 - y' * y) := by
    rw [sub_mul, mul_sub, mul_assoc, show y * y = -1 from hy, ← mul_assoc,
      show y' * y' = -1 from hy']
    simp [add_comm]
  rw [rot, smul_mul_assoc, mul_smul_comm, h]

theorem rot_self {y : ℍ[ℝ]} (hy : IsS2 y) : rot y y = 1 := by
  have h : (1 : ℍ[ℝ]) - y * y = (2 : ℝ) • 1 := by
    rw [show y * y = -1 from hy, two_smul]; abel
  rw [rot, h, norm_smul, norm_one, smul_smul]
  norm_num

/-- R(a, b) は、b ∈ S² で |a − b| < 2 の範囲で連続 -/
theorem continuousOn_rot {Z : Type*} [TopologicalSpace Z] {s : Set Z} {a b : Z → ℍ[ℝ]}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (h2 : ∀ z ∈ s, IsS2 (b z))
    (hd : ∀ z ∈ s, ‖a z - b z‖ < 2) : ContinuousOn (fun z => rot (a z) (b z)) s := by
  have h1 : ContinuousOn (fun z => 1 - a z * b z) s := continuousOn_const.sub (ha.mul hb)
  exact (h1.norm.inv₀ fun z hz => norm_ne_zero_iff.mpr (one_sub_ne (h2 z hz) (hd z hz))).smul h1

section lift

variable {X : Type*}

/-- となりどうしの回転を順に掛けたもの -/
noncomputable def liftN (G : ℝ → X → ℍ[ℝ]) (n : ℕ) : ℕ → ℝ → X → ℍ[ℝ]
  | 0, _, _ => 1
  | k + 1, t, x => rot (G ((k + 1 : ℕ) / n * t) x) (G ((k : ℕ) / n * t) x) * liftN G n k t x

theorem frac_mem {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (k : ℝ) / n * t ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (k : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
  have h0 : (0 : ℝ) ≤ k / n := by positivity
  exact ⟨mul_nonneg h0 ht.1, mul_le_one₀ h1 ht.1 ht.2⟩

variable [PseudoMetricSpace X] [CompactSpace X]

/-- **S² の中の動きの持ち上げ**(G(0, x) = i ならホップ写像に沿った持ち上げ) -/
theorem exists_lift {G : ℝ → X → ℍ[ℝ]}
    (hG : ContinuousOn (fun z : ℝ × X => G z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsS2 (G t x)) :
    ∃ Q : ℝ → X → ℍ[ℝ], ContinuousOn (fun z : ℝ × X => Q z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖Q t x‖ = 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Q t x * G 0 x = G t x * Q t x)
      ∧ (∀ x, Q 0 x = 1)
      ∧ ∀ x, (∀ t ∈ Icc (0 : ℝ) 1, G t x = G 0 x) → ∀ t ∈ Icc (0 : ℝ) 1, Q t x = 1 := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  have hu := hK.uniformContinuousOn_of_continuous hG
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hu 2 two_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hstep : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖G ((k + 1 : ℕ) / n * t) x - G ((k : ℕ) / n * t) x‖ < 2 := by
    intro k hk t ht x
    have h := hu ((k + 1 : ℕ) / n * t, x) ⟨frac_mem hn1 hk ht, mem_univ _⟩
      ((k : ℕ) / n * t, x) ⟨frac_mem hn1 hk.le ht, mem_univ _⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have e : ((k + 1 : ℕ) : ℝ) / n * t - (k : ℕ) / n * t = t / n := by
          push_cast; field_simp; ring
        rw [e, abs_of_nonneg (div_nonneg ht.1 hn0.le)]
        calc t / n ≤ 1 / n := by gcongr; exact ht.2
          _ < δ := by
            rw [div_lt_iff₀ hδ] at hn
            rw [div_lt_iff₀ hn0]; linarith)
    rwa [dist_eq_norm] at h
  have hsub : ∀ k ≤ n, ContinuousOn (fun z : ℝ × X => G ((k : ℕ) / n * z.1) z.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro k hk
    have h1 : ContinuousOn (fun z : ℝ × X => ((k : ℝ) / n * z.1, z.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
      fun_prop
    exact hG.comp h1 fun z hz => ⟨frac_mem hn1 hk hz.1, mem_univ _⟩
  -- k 段目までの性質
  have key : ∀ k ≤ n, ContinuousOn (fun z : ℝ × X => liftN G n k z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖liftN G n k t x‖ = 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, liftN G n k t x * G 0 x = G ((k : ℕ) / n * t) x * liftN G n k t x)
      ∧ ∀ x, (∀ t ∈ Icc (0 : ℝ) 1, G t x = G 0 x) → ∀ t ∈ Icc (0 : ℝ) 1, liftN G n k t x = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨continuousOn_const, fun t _ x => norm_one, fun t _ x => ?_, fun x _ t _ => rfl⟩
      simp [liftN]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2, i3, i4⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k < n := hk
      have s1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsS2 (G ((k + 1 : ℕ) / n * t) x) :=
        fun t ht x => hS _ (frac_mem hn1 hk ht) x
      have s0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsS2 (G ((k : ℕ) / n * t) x) :=
        fun t ht x => hS _ (frac_mem hn1 hk'.le ht) x
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (continuousOn_rot (hsub (k + 1) hk) (hsub k hk'.le) (fun z hz => s0 _ hz.1 _)
          (fun z hz => hstep k hk' _ hz.1 _)).mul i1
      · intro t ht x
        rw [liftN, norm_mul, rot_norm (s0 t ht x) (hstep k hk' t ht x), i2 t ht x, one_mul]
      · intro t ht x
        rw [liftN, mul_assoc, i3 t ht x, ← mul_assoc, rot_mul (s0 t ht x) (s1 t ht x), mul_assoc]
      · intro x hx t ht
        have e1 := hx _ (frac_mem hn1 hk ht)
        have e0 := hx _ (frac_mem hn1 hk'.le ht)
        rw [liftN, i4 x hx t ht, mul_one, e1, e0,
          rot_self (hS 0 ⟨le_rfl, zero_le_one⟩ x)]
  obtain ⟨k1, k2, k3, k4⟩ := key n le_rfl
  refine ⟨liftN G n n, k1, k2, ?_, ?_, k4⟩
  · intro t ht x
    have h := k3 t ht x
    rwa [div_self hn0.ne', one_mul] at h
  · intro x
    have h0 : ∀ k, liftN G n k 0 x = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [liftN, ih, mul_one, mul_zero, mul_zero, rot_self (hS 0 ⟨le_rfl, zero_le_one⟩ x)]
    exact h0 n

end lift

end CFT.HopfDeg
