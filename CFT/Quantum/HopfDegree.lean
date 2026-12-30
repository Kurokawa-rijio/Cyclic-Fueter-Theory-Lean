/-
  IX.34 の 3 段目(前半):縁で一定値 i をとる正方形 g : ℝ² → S² の次数 k

  `IsSq g`:g は ℝ² の上で連続で S² に値をとり、開いた正方形 0 < x < 1、0 < y < 1 の外では g = i。
  `Deg g k`:連続な Q : ℝ² → S³ と θ : ℝ → ℝ で
    Q i = g Q、x ≤ 0・y ≤ 0・y ≥ 1 では Q = 1、Q(1, y) = e^{−iθ(y)}、θ(0) = 0、θ(1) = 2πk
  となるものがある。符号は、普通の写像度 (1/4π)∫ g·(∂_x g × ∂_y g) dx dy と合うように選んだ
  (C² 級のときに合うことは HopfDegreeIntegral.lean)。

  定理:
    * exists_angle:G(0, x) = 1 から始まる長さ 1 の複素数値の族(X はコンパクト)の偏角を、θ(0, x) = 0 となるように
      連続に選べる
    * exists_deg:IsSq g なら、Deg g k となる整数 k がある
    * deg_homotopy:g₀ と g₁ が IsSq のまま連続につながるなら、次数は等しい
    * deg_unique:次数は一つに決まる(Q と θ の選び方によらない)

  Deg は IsSq をみたす g に使う。0 でない次数の例と、次数 0 なら定数に変形できることは
  HopfDegreeAlgebra.lean、次数が等しければ変形でつながることは PiTwoSphere.lean で示す。
-/
import CFT.Quantum.HopfSquareNull
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

namespace CFT.HopfDeg

open Quaternion Set

/-! ### 偏角の連続な選択 -/

section angle

variable {X : Type*}

/-- となりどうしの偏角の差を足したもの -/
noncomputable def angN (G : ℝ → X → ℂ) (n : ℕ) : ℕ → ℝ → X → ℝ
  | 0, _, _ => 0
  | k + 1, t, x => Complex.arg (G ((k + 1 : ℕ) / n * t) x / G ((k : ℕ) / n * t) x) + angN G n k t x

variable [PseudoMetricSpace X] [CompactSpace X]

/-- 偏角の連続な選択 -/
theorem exists_angle {G : ℝ → X → ℂ}
    (hG : ContinuousOn (fun z : ℝ × X => G z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖G t x‖ = 1) (h0 : ∀ x, G 0 x = 1) :
    ∃ θ : ℝ → X → ℝ, ContinuousOn (fun z : ℝ × X => θ z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x = Complex.exp (θ t x * Complex.I))
      ∧ (∀ x, θ 0 x = 0)
      ∧ ∀ x, (∀ t ∈ Icc (0 : ℝ) 1, G t x = 1) → ∀ t ∈ Icc (0 : ℝ) 1, θ t x = 0 := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  have hu := hK.uniformContinuousOn_of_continuous hG
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hu 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x ≠ 0 := fun t ht x h => by
    have := hS t ht x; rw [h, norm_zero] at this; exact zero_ne_one this
  have hstep : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖G ((k + 1 : ℕ) / n * t) x - G ((k : ℕ) / n * t) x‖ < 1 := by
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
  have hslit : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      G ((k + 1 : ℕ) / n * t) x / G ((k : ℕ) / n * t) x ∈ Complex.slitPlane := by
    intro k hk t ht x
    have h1 := hS _ (frac_mem hn1 hk.le ht) x
    have h2 := hne _ (frac_mem hn1 hk.le ht) x
    have h3 : ‖G ((k + 1 : ℕ) / n * t) x / G ((k : ℕ) / n * t) x - 1‖ < 1 := by
      rw [div_sub_one h2, norm_div, h1, div_one]; exact hstep k hk t ht x
    refine Or.inl ?_
    have h4 := (Complex.abs_re_le_abs (G ((k + 1 : ℕ) / n * t) x / G ((k : ℕ) / n * t) x - 1)).trans_lt h3
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h4
    linarith [h4.1]
  have hsub : ∀ k ≤ n, ContinuousOn (fun z : ℝ × X => G ((k : ℕ) / n * z.1) z.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro k hk
    have h1 : ContinuousOn (fun z : ℝ × X => ((k : ℝ) / n * z.1, z.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
      fun_prop
    exact hG.comp h1 fun z hz => ⟨frac_mem hn1 hk hz.1, mem_univ _⟩
  have key : ∀ k ≤ n, ContinuousOn (fun z : ℝ × X => angN G n k z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G ((k : ℕ) / n * t) x = Complex.exp (angN G n k t x * Complex.I))
      ∧ ∀ x, (∀ t ∈ Icc (0 : ℝ) 1, G t x = 1) → ∀ t ∈ Icc (0 : ℝ) 1, angN G n k t x = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨continuousOn_const, fun t _ x => ?_, fun x _ t _ => rfl⟩
      simp [angN, h0]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2, i3⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k < n := hk
      refine ⟨?_, ?_, ?_⟩
      · have hq : ContinuousOn (fun z : ℝ × X =>
            G ((k + 1 : ℕ) / n * z.1) z.2 / G ((k : ℕ) / n * z.1) z.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
          (hsub (k + 1) hk).div (hsub k hk'.le) fun z hz => hne _ (frac_mem hn1 hk'.le hz.1) _
        refine ContinuousOn.add (fun z hz => ?_) i1
        exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
          (f := fun z : ℝ × X => G ((k + 1 : ℕ) / n * z.1) z.2 / G ((k : ℕ) / n * z.1) z.2) (x := z)
          (Complex.continuousAt_arg (hslit k hk' z.1 hz.1 z.2)) (hq z hz)
      · intro t ht x
        have h1 := hS _ (frac_mem hn1 hk ht) x
        have h2 := hS _ (frac_mem hn1 hk'.le ht) x
        have h3 := hne _ (frac_mem hn1 hk'.le ht) x
        have h4 : ‖G ((k + 1 : ℕ) / n * t) x / G ((k : ℕ) / n * t) x‖ = 1 := by
          rw [norm_div, h1, h2, div_one]
        have h5 := Complex.abs_mul_exp_arg_mul_I (G ((k + 1 : ℕ) / n * t) x / G ((k : ℕ) / n * t) x)
        rw [← Complex.norm_eq_abs, h4, Complex.ofReal_one, one_mul] at h5
        rw [angN, Complex.ofReal_add, add_mul, Complex.exp_add, h5, ← i2 t ht x,
          div_mul_cancel₀ _ h3]
      · intro x hx t ht
        rw [angN, i3 x hx t ht, hx _ (frac_mem hn1 hk ht), hx _ (frac_mem hn1 hk'.le ht)]
        simp
  obtain ⟨k1, k2, k3⟩ := key n le_rfl
  refine ⟨angN G n n, k1, fun t ht x => ?_, fun x => ?_, k3⟩
  · have h := k2 t ht x
    rwa [div_self hn0.ne', one_mul] at h
  · have h : ∀ k, angN G n k 0 x = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [angN, ih, mul_zero, mul_zero, h0, div_one, Complex.arg_one, add_zero]
    exact h n

/-- 2π の整数倍だけをとる連続関数は、両端の値が等しい -/
theorem int_valued_const {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, f t = 2 * Real.pi * n) : f 1 = f 0 := by
  obtain ⟨n0, h0⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨n1, h1⟩ := h 1 ⟨zero_le_one, le_rfl⟩
  have hp := Real.pi_pos
  have hiv := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := f)
    (by rwa [uIcc_of_le zero_le_one])
  rw [uIcc_of_le zero_le_one] at hiv
  by_contra hne
  have hn : n0 ≠ n1 := by rintro rfl; exact hne (h1.trans h0.symm)
  have hmid : ∃ m : ℤ, 2 * Real.pi * (m + 1 / 2) ∈ uIcc (f 0) (f 1) := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · refine ⟨n0, ?_⟩
      have h2 : (n0 : ℝ) + 1 ≤ n1 := by exact_mod_cast hl
      rw [h0, h1, mem_uIcc]
      left; constructor <;> nlinarith
    · refine ⟨n1, ?_⟩
      have h2 : (n1 : ℝ) + 1 ≤ n0 := by exact_mod_cast hl
      rw [h0, h1, mem_uIcc]
      right; constructor <;> nlinarith
  obtain ⟨m, hm⟩ := hmid
  obtain ⟨t, ht, e⟩ := hiv hm
  obtain ⟨n, hn'⟩ := h t ht
  rw [hn'] at e
  have e2 : (n : ℝ) = m + 1 / 2 := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) e
  have e3 : ((2 * n : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have e4 : 2 * n = 2 * m + 1 := by exact_mod_cast e3
  omega

end angle

/-! ### i と可換な単位四元数 -/

/-- 四元数の i -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem qi_sphere : IsS2 qi := by unfold IsS2 qi; ext <;> simp

/-- e^{−iθ} -/
noncomputable def em (θ : ℝ) : ℍ[ℝ] := ⟨Real.cos θ, -Real.sin θ, 0, 0⟩

theorem em_zero : em 0 = 1 := by unfold em; ext <;> simp

theorem em_add (a b : ℝ) : em (a + b) = em a * em b := by
  unfold em; ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem em_comm (a : ℝ) : em a * qi = qi * em a := by unfold em qi; ext <;> simp

theorem em_norm (a : ℝ) : ‖em a‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (em a)
  have h2 : Quaternion.normSq (em a) = 1 := by
    rw [Quaternion.normSq_def']; simp [em]
  rw [h2] at h
  nlinarith [norm_nonneg (em a)]

theorem continuous_em : Continuous em := by
  have h : em = fun θ => Real.cos θ • (1 : ℍ[ℝ]) + (-Real.sin θ) • qi := by
    funext θ; unfold em qi; ext <;> simp
  rw [h]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.neg.smul continuous_const)

theorem em_eq_one {a : ℝ} (h : em a = 1) : ∃ n : ℤ, a = 2 * Real.pi * n := by
  have h1 : Real.cos a = 1 := by simpa [em] using congrArg QuaternionAlgebra.re h
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff a).mp h1
  exact ⟨n, by rw [← hn]; ring⟩

/-- i と可換なら、j・k の成分は 0 -/
theorem comm_qi {q : ℍ[ℝ]} (h : q * qi = qi * q) : q.imJ = 0 ∧ q.imK = 0 := by
  have h1 := congrArg QuaternionAlgebra.imJ h
  have h2 := congrArg QuaternionAlgebra.imK h
  simp [qi] at h1 h2
  constructor <;> linarith

/-- 四元数の 1, −i 成分を複素数と見たもの -/
def toC (q : ℍ[ℝ]) : ℂ := ⟨q.re, -q.imI⟩

theorem continuous_toC : Continuous toC := by
  have h : toC = fun q : ℍ[ℝ] => (q.re : ℂ) + ((-q.imI : ℝ) : ℂ) * Complex.I := by
    funext q; apply Complex.ext <;> simp [toC]
  rw [h]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imI.neg).mul continuous_const)

theorem toC_norm {q : ℍ[ℝ]} (h : q * qi = qi * q) (h1 : ‖q‖ = 1) : ‖toC q‖ = 1 := by
  obtain ⟨hj, hk⟩ := comm_qi h
  have h2 := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', hj, hk, h1] at h2
  have h3 : ‖toC q‖ ^ 2 = 1 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    simp only [toC]; linear_combination h2
  nlinarith [norm_nonneg (toC q)]

theorem eq_em_of_toC {q : ℍ[ℝ]} (h : q * qi = qi * q) {θ : ℝ}
    (hθ : toC q = Complex.exp (θ * Complex.I)) : q = em θ := by
  obtain ⟨hj, hk⟩ := comm_qi h
  have hr := congrArg Complex.re hθ
  have hi := congrArg Complex.im hθ
  rw [Complex.exp_ofReal_mul_I_re] at hr
  rw [Complex.exp_ofReal_mul_I_im] at hi
  simp only [toC] at hr hi
  unfold em
  ext
  · exact hr
  · show q.imI = -Real.sin θ; linarith
  · exact hj
  · exact hk

/-! ### 射影 -/

/-- [0, 1] への射影 -/
noncomputable def pj (x : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one x

theorem continuous_pj : Continuous pj := continuous_projIcc (h := zero_le_one)

theorem pj_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : (pj x : ℝ) = x := by
  rw [pj, projIcc_of_mem _ h]

theorem pj_le {x : ℝ} (h : x ≤ 0) : (pj x : ℝ) = 0 := by rw [pj, projIcc_of_le_left _ h]

theorem pj_ge {x : ℝ} (h : 1 ≤ x) : (pj x : ℝ) = 1 := by rw [pj, projIcc_of_right_le _ h]

/-! ### 次数 -/

/-- 開いた正方形の外 -/
def Out (x y : ℝ) : Prop := x ≤ 0 ∨ 1 ≤ x ∨ y ≤ 0 ∨ 1 ≤ y

/-- 縁とその外で i をとる正方形 -/
structure IsSq (g : ℝ → ℝ → ℍ[ℝ]) : Prop where
  cont : Continuous fun z : ℝ × ℝ => g z.1 z.2
  sph : ∀ x y, IsS2 (g x y)
  out : ∀ x y, Out x y → g x y = qi

/-- 次数が k である -/
def Deg (g : ℝ → ℝ → ℍ[ℝ]) (k : ℤ) : Prop :=
  ∃ (Q : ℝ → ℝ → ℍ[ℝ]) (θ : ℝ → ℝ), Continuous (fun z : ℝ × ℝ => Q z.1 z.2) ∧ Continuous θ
    ∧ (∀ x y, ‖Q x y‖ = 1) ∧ (∀ x y, Q x y * qi = g x y * Q x y)
    ∧ (∀ x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → Q x y = 1)
    ∧ (∀ y, Q 1 y = em (θ y)) ∧ θ 0 = 0 ∧ θ 1 = 2 * Real.pi * k

/-- 正方形の外の値は、射影した点の値と同じ -/
theorem sq_pj {g : ℝ → ℝ → ℍ[ℝ]} (h : ∀ x y, Out x y → g x y = qi) (x y : ℝ) :
    g (pj x) (pj y) = g x y := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [pj_of_mem hx, pj_of_mem hy]
    · rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hy | hy
      · rw [h x y (by unfold Out; right; right; left; exact hy.le),
          h _ _ (by unfold Out; right; right; left; exact (pj_le hy.le).le)]
      · rw [h x y (by unfold Out; right; right; right; exact hy.le),
          h _ _ (by unfold Out; right; right; right; exact (pj_ge hy.le).ge)]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [h x y (by unfold Out; left; exact hx.le), h _ _ (by unfold Out; left; exact (pj_le hx.le).le)]
    · rw [h x y (by unfold Out; right; left; exact hx.le),
        h _ _ (by unfold Out; right; left; exact (pj_ge hx.le).ge)]

/-- 正方形の族の持ち上げと、x = 1 の辺での偏角 -/
theorem family {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] {G : Z → ℝ → ℝ → ℍ[ℝ]}
    (hc : Continuous fun w : Z × ℝ × ℝ => G w.1 w.2.1 w.2.2)
    (hS : ∀ z x y, IsS2 (G z x y)) (ho : ∀ z x y, Out x y → G z x y = qi) :
    ∃ (Q : Z → ℝ → ℝ → ℍ[ℝ]) (θ : Z → ℝ → ℝ),
      Continuous (fun w : Z × ℝ × ℝ => Q w.1 w.2.1 w.2.2)
      ∧ Continuous (fun w : Z × ℝ => θ w.1 w.2)
      ∧ (∀ z x y, ‖Q z x y‖ = 1) ∧ (∀ z x y, Q z x y * qi = G z x y * Q z x y)
      ∧ (∀ z x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → Q z x y = 1)
      ∧ (∀ z y, Q z 1 y = em (θ z y)) ∧ ∀ z, θ z 0 = 0 := by
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨Q0, q1, q2, q3, q4, q5⟩ := exists_lift (X := Z × Icc (0 : ℝ) 1)
    (G := fun t w => G w.1 t w.2)
    (hc.comp (by fun_prop : Continuous fun z : ℝ × (Z × Icc (0 : ℝ) 1) =>
      (z.2.1, z.1, (z.2.2 : ℝ)))).continuousOn (fun t _ w => hS _ _ _)
  have hG0 : ∀ z (y : Icc (0 : ℝ) 1), G z 0 y = qi := fun z y => ho _ _ _ (Or.inl le_rfl)
  let Q : Z → ℝ → ℝ → ℍ[ℝ] := fun z x y => Q0 (pj x) (z, pj y)
  have hQc : Continuous fun w : Z × ℝ × ℝ => Q w.1 w.2.1 w.2.2 := by
    refine q1.comp_continuous (f := fun w : Z × ℝ × ℝ => ((pj w.2.1 : ℝ), (w.1, pj w.2.2))) ?_
      fun w => ⟨(pj w.2.1).2, mem_univ _⟩
    have := continuous_pj
    fun_prop
  have hQn : ∀ z x y, ‖Q z x y‖ = 1 := fun z x y => q2 _ (pj x).2 _
  have hQe : ∀ z x y, Q z x y * qi = G z x y * Q z x y := by
    intro z x y
    have h := q3 _ (pj x).2 (z, pj y)
    simp only [hG0] at h
    rw [← sq_pj (ho z) x y]
    exact h
  have hQ1 : ∀ z x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → Q z x y = 1 := by
    intro z x y h
    rcases h with h | h
    · show Q0 (pj x) (z, pj y) = 1
      rw [pj_le h]; exact q4 _
    · refine q5 (z, pj y) (fun t _ => ?_) _ (pj x).2
      have hy : (pj y : ℝ) ≤ 0 ∨ 1 ≤ (pj y : ℝ) :=
        h.imp (fun h => (pj_le h).le) fun h => (pj_ge h).ge
      show G z t (pj y) = G z 0 (pj y)
      rw [ho _ _ _ (Or.inr (Or.inr hy)), ho _ _ _ (Or.inr (Or.inr hy))]
  have hcm : ∀ z y, Q z 1 y * qi = qi * Q z 1 y := by
    intro z y
    rw [hQe, ho _ _ _ (Or.inr (Or.inl le_rfl))]
  obtain ⟨θ0, t1, t2, t3, -⟩ := exists_angle (X := Z) (G := fun y z => toC (Q z 1 y))
    (continuous_toC.comp (hQc.comp (by fun_prop : Continuous fun w : ℝ × Z =>
      (w.2, (1 : ℝ), w.1)))).continuousOn
    (fun y _ z => toC_norm (hcm z y) (hQn z 1 y))
    (fun z => by
      show toC (Q z 1 0) = 1
      rw [hQ1 z 1 0 (Or.inr (Or.inl le_rfl))]
      apply Complex.ext <;> simp [toC])
  have hQp : ∀ z y, Q z 1 y = Q z 1 (pj y) := by
    intro z y
    show Q0 (pj 1) (z, pj y) = Q0 (pj 1) (z, pj (pj y))
    rw [show pj (pj y : ℝ) = pj y from projIcc_val _ _]
  refine ⟨Q, fun z y => θ0 (pj y) z, hQc, ?_, hQn, hQe, hQ1, fun z y => ?_, fun z => ?_⟩
  · refine t1.comp_continuous (f := fun w : Z × ℝ => ((pj w.2 : ℝ), w.1)) ?_
      fun w => ⟨(pj w.2).2, mem_univ _⟩
    have := continuous_pj
    fun_prop
  · rw [hQp]
    exact eq_em_of_toC (hcm z _) (t2 _ (pj y).2 z)
  · show θ0 (pj 0) z = 0
    rw [pj_le le_rfl]; exact t3 z

/-- 同じ g の二つの持ち上げは、同じ巻き数をもつ -/
theorem angle_unique {g : ℝ → ℝ → ℍ[ℝ]} (ho : ∀ x y, Out x y → g x y = qi)
    {Q Q' : ℝ → ℝ → ℍ[ℝ]} {θ θ' : ℝ → ℝ}
    (c : Continuous fun z : ℝ × ℝ => Q z.1 z.2) (c' : Continuous fun z : ℝ × ℝ => Q' z.1 z.2)
    (d : Continuous θ) (d' : Continuous θ')
    (n : ∀ x y, ‖Q x y‖ = 1) (n' : ∀ x y, ‖Q' x y‖ = 1)
    (e : ∀ x y, Q x y * qi = g x y * Q x y) (e' : ∀ x y, Q' x y * qi = g x y * Q' x y)
    (o : ∀ x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → Q x y = 1)
    (o' : ∀ x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → Q' x y = 1)
    (a : ∀ y, Q 1 y = em (θ y)) (a' : ∀ y, Q' 1 y = em (θ' y)) (z : θ 0 = 0) (z' : θ' 0 = 0) :
    θ 1 = θ' 1 := by
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hne : ∀ x y, Q x y ≠ 0 := fun x y h => by
    have := n x y; rw [h, norm_zero] at this; exact zero_ne_one this
  let u : ℝ → ℝ → ℍ[ℝ] := fun x y => (Q x y)⁻¹ * Q' x y
  have hu : Continuous fun w : ℝ × ℝ => u w.1 w.2 := (c.inv₀ fun w => hne _ _).mul c'
  have hun : ∀ x y, ‖u x y‖ = 1 := fun x y => by
    show ‖(Q x y)⁻¹ * Q' x y‖ = 1
    rw [norm_mul, norm_inv, n, n', inv_one, one_mul]
  have hinv : ∀ x y, (Q x y)⁻¹ * g x y = qi * (Q x y)⁻¹ := by
    intro x y
    have h : g x y = Q x y * qi * (Q x y)⁻¹ := by
      rw [e, mul_assoc, mul_inv_cancel₀ (hne x y), mul_one]
    rw [h, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hne x y), one_mul]
  have huc : ∀ x y, u x y * qi = qi * u x y := by
    intro x y
    show (Q x y)⁻¹ * Q' x y * qi = qi * ((Q x y)⁻¹ * Q' x y)
    rw [mul_assoc, e', ← mul_assoc, hinv, mul_assoc]
  have hu1 : ∀ x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → u x y = 1 := by
    intro x y h
    show (Q x y)⁻¹ * Q' x y = 1
    rw [o x y h, o' x y h, inv_one, one_mul]
  have hC1 : toC 1 = 1 := by apply Complex.ext <;> simp [toC]
  obtain ⟨ψ, p1, p2, p3, p4⟩ := exists_angle (X := Icc (0 : ℝ) 1) (G := fun y x => toC (u x y))
    (continuous_toC.comp (hu.comp (by fun_prop : Continuous fun w : ℝ × Icc (0 : ℝ) 1 =>
      ((w.2 : ℝ), w.1)))).continuousOn
    (fun y _ x => toC_norm (huc x y) (hun x y))
    (fun x => by show toC (u x 0) = 1; rw [hu1 x 0 (Or.inr (Or.inl le_rfl)), hC1])
  have hψ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x : Icc (0 : ℝ) 1, u x y = em (ψ y x) :=
    fun y hy x => eq_em_of_toC (huc x y) (p2 y hy x)
  -- y = 1 での偏角は x によらず 0
  have h1 : ψ 1 ⟨1, hI1⟩ = 0 := by
    have h2 := int_valued_const (f := fun x => ψ 1 (pj x)) ?_ ?_
    · have e1 : pj 1 = ⟨1, hI1⟩ := Subtype.ext (pj_ge le_rfl)
      have e0 : pj 0 = ⟨0, hI0⟩ := Subtype.ext (pj_le le_rfl)
      simp only [e1, e0] at h2
      rw [h2]
      refine p4 _ (fun t _ => ?_) 1 hI1
      show toC (u 0 t) = 1
      rw [hu1 0 t (Or.inl le_rfl), hC1]
    · refine (p1.comp_continuous (f := fun x : ℝ => ((1 : ℝ), pj x)) ?_
        fun x => ⟨hI1, mem_univ _⟩).continuousOn
      have := continuous_pj
      fun_prop
    · intro x _
      refine em_eq_one ?_
      rw [← hψ 1 hI1 (pj x), hu1 _ 1 (Or.inr (Or.inr le_rfl))]
  -- x = 1 の辺で比べる
  have h3 := int_valued_const (f := fun y => θ y + ψ y ⟨1, hI1⟩ - θ' y) ?_ ?_
  · have h4 := p3 ⟨1, hI1⟩
    simp only [h1, h4, z, z'] at h3
    linarith
  · have hp : ContinuousOn (fun y : ℝ => ψ y ⟨1, hI1⟩) (Icc 0 1) :=
      p1.comp (f := fun y : ℝ => (y, (⟨1, hI1⟩ : Icc (0 : ℝ) 1))) (by fun_prop)
        fun y hy => ⟨hy, mem_univ _⟩
    exact (d.continuousOn.add hp).sub d'.continuousOn
  · intro y hy
    refine em_eq_one ?_
    have h5 : em (θ y) * em (ψ y ⟨1, hI1⟩) = em (θ' y) := by
      rw [← a, ← a', ← hψ y hy]
      show Q 1 y * ((Q 1 y)⁻¹ * Q' 1 y) = Q' 1 y
      rw [← mul_assoc, mul_inv_cancel₀ (hne 1 y), one_mul]
    show em (θ y + ψ y ⟨1, hI1⟩ - θ' y) = 1
    rw [sub_eq_add_neg, em_add, em_add, h5, ← em_add, add_neg_cancel, em_zero]

/-- 族の偏角の終点は、2π の整数倍 -/
theorem end_int {Q : ℝ → ℝ → ℍ[ℝ]} {θ : ℝ → ℝ} (o : ∀ x y, x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y → Q x y = 1)
    (a : ∀ y, Q 1 y = em (θ y)) : ∃ k : ℤ, θ 1 = 2 * Real.pi * k :=
  em_eq_one (by rw [← a, o 1 1 (Or.inr (Or.inr le_rfl))])

/-- **次数がある** -/
theorem exists_deg {g : ℝ → ℝ → ℍ[ℝ]} (h : IsSq g) : ∃ k : ℤ, Deg g k := by
  obtain ⟨Q, θ, h1, h2, h3, h4, h5, h6, h7⟩ := family (Z := Unit) (G := fun _ => g)
    (h.cont.comp continuous_snd) (fun _ => h.sph) (fun _ => h.out)
  obtain ⟨k, hk⟩ := end_int (h5 ()) (h6 ())
  exact ⟨k, Q (), θ (), h1.comp (by fun_prop : Continuous fun z : ℝ × ℝ => ((), z)),
    h2.comp (by fun_prop : Continuous fun y : ℝ => ((), y)), h3 (), h4 (), h5 (), h6 (), h7 (), hk⟩

/-- **次数は、IsSq のままの連続な変形で変わらない** -/
theorem deg_homotopy {G : ℝ → ℝ → ℝ → ℍ[ℝ]}
    (hc : Continuous fun w : ℝ × ℝ × ℝ => G w.1 w.2.1 w.2.2)
    (hS : ∀ s x y, IsS2 (G s x y)) (ho : ∀ s x y, Out x y → G s x y = qi)
    {k k' : ℤ} (hk : Deg (G 0) k) (hk' : Deg (G 1) k') : k = k' := by
  obtain ⟨Q, θ, h1, h2, h3, h4, h5, h6, h7⟩ := family (Z := Icc (0 : ℝ) 1) (G := fun s => G s)
    (hc.comp (by fun_prop : Continuous fun w : Icc (0 : ℝ) 1 × ℝ × ℝ => ((w.1 : ℝ), w.2)))
    (fun s => hS s) (fun s => ho s)
  have hend := int_valued_const (f := fun s => θ (pj s) 1)
    (h2.comp (by have := continuous_pj; fun_prop : Continuous fun s : ℝ => (pj s, (1 : ℝ)))).continuousOn
    (fun s _ => end_int (h5 (pj s)) (h6 (pj s)))
  have cQ : ∀ s : Icc (0 : ℝ) 1, Continuous fun z : ℝ × ℝ => Q s z.1 z.2 := fun s =>
    h1.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (s, z))
  have cθ : ∀ s : Icc (0 : ℝ) 1, Continuous (θ s) := fun s =>
    h2.comp (by fun_prop : Continuous fun y : ℝ => (s, y))
  have e0 : (pj 0 : ℝ) = 0 := pj_le le_rfl
  have e1 : (pj 1 : ℝ) = 1 := pj_ge le_rfl
  obtain ⟨Q0, θ0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hk
  obtain ⟨Q1, θ1, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hk'
  have u0 := angle_unique (ho 0) (cQ (pj 0)) a1 (cθ (pj 0)) a2 (h3 (pj 0)) a3
    (fun x y => by have := h4 (pj 0) x y; rwa [e0] at this) a4 (h5 (pj 0)) a5 (h6 (pj 0)) a6 (h7 (pj 0)) a7
  have u1 := angle_unique (ho 1) (cQ (pj 1)) b1 (cθ (pj 1)) b2 (h3 (pj 1)) b3
    (fun x y => by have := h4 (pj 1) x y; rwa [e1] at this) b4 (h5 (pj 1)) b5 (h6 (pj 1)) b6 (h7 (pj 1)) b7
  have h : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * k' := by
    rw [← a8, ← b8, ← u0, ← u1]; exact hend.symm
  have h' : (k : ℝ) = k' := mul_left_cancel₀ (by have := Real.pi_pos; positivity) h
  exact_mod_cast h'

/-- **次数は一つに決まる** -/
theorem deg_unique {g : ℝ → ℝ → ℍ[ℝ]} (h : IsSq g) {k k' : ℤ} (hk : Deg g k) (hk' : Deg g k') :
    k = k' :=
  deg_homotopy (G := fun _ => g) (h.cont.comp continuous_snd) (fun _ => h.sph) (fun _ => h.out) hk hk'

end CFT.HopfDeg -- IX.34
