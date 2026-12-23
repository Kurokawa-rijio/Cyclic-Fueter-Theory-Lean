/-
  鍵 K2（XV.20 の完全性）：S³ の枠の Laplacian の固有値は −n(n + 2) に限る。Peter–Weyl や球面調和関数の完全性は引用しない。

  線形関数 ℓ_u(p) = ⟨u, p⟩ について X_aℓ_u = ℓ_{u e_a}（`Xd_ln`）なので、S³ の上で
    ΣX_a² ℓ_u^(n+2) = −(n + 2)(n + 4) ℓ_u^(n+2) + (n + 2)(n + 1)|u|² ℓ_u^n（`lap_ln_pow`）
  ΣX_a²ψ = −κψ のとき、部分積分から (κ − n(n + 2)) mean(ℓ_u^n ψ) は mean(ℓ_u^(n−2) ψ) の倍数になり、κ がどの n(n + 2) とも違えば、
  帰納法ですべてのモーメント mean(ℓ_u^n ψ) が 0（`moments_zero`）。
  exp(ℓ_u) の張る代数は C(S³) で稠密（Stone–Weierstrass、Mathlib）なので ψ = 0（`eq_zero_of_moments`）。
  κ = 0 のときは定数に限る（`const_of_lap_zero`）。
-/
import CFT.Quantum.S3HaarMean
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace CFT.S3Op -- S³ の Laplacian の固有値の完全性（K2）

open Quaternion CFT.S3Dirac

/-- 線形関数 ℓ_u(p) = ⟨u, p⟩（定義、複素数値） -/
noncomputable def lnL (u : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ u)

/-- S³ の上の線形関数 ℓ_u（定義） -/
noncomputable def ln (u : ℍ[ℝ]) (p : S3) : ℂ := lnL u (p : ℍ[ℝ])

/-- 計算（軽）：ℍ の内積の成分 -/
theorem inner_comp (u q : ℍ[ℝ]) :
    innerSL ℝ u q = u.re * q.re + u.imI * q.imI + u.imJ * q.imJ + u.imK * q.imK := by
  show (u * star q).re = _
  rw [Quaternion.mul_re, Quaternion.star_re, Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK]
  ring1

/-- 補題（軽）：ℓ_u の値 -/
theorem ln_eq (u : ℍ[ℝ]) (p : S3) : ln u p = ((innerSL ℝ u (p : ℍ[ℝ]) : ℝ) : ℂ) := rfl

/-- 補題（軽）：ℓ_u はなめらか -/
theorem ln_sm (u : ℍ[ℝ]) : Sm (ln u) := Sm.lin (lnL u)

/-- 計算（中）：⟨u, −q e_a⟩ = ⟨u e_a, q⟩ -/
theorem inner_fld (u q : ℍ[ℝ]) (a : Fin 3) : innerSL ℝ u (fld a q) = innerSL ℝ (u * e a) q := by
  rw [inner_comp, inner_comp, fld_apply]
  fin_cases a <;> simp [e] <;> ring

/-- 補題（中）：X_aℓ_u = ℓ_{u e_a} -/
theorem Xd_ln (u : ℍ[ℝ]) (a : Fin 3) : Xd a (ln u) = ln (u * e a) := by
  funext p
  have h := Xd_lin (lnL u) a p
  refine h.trans ?_
  show ((innerSL ℝ u (fld a (p : ℍ[ℝ])) : ℝ) : ℂ) = ((innerSL ℝ (u * e a) (p : ℍ[ℝ]) : ℝ) : ℂ)
  rw [inner_fld]

/-- 補題（中）：X_aℓ_{u e_a} = −ℓ_u -/
theorem Xd_ln2 (u : ℍ[ℝ]) (a : Fin 3) (p : S3) : Xd a (ln (u * e a)) p = -ln u p := by
  rw [Xd_ln, mul_assoc, e_sq, ln_eq, ln_eq, inner_comp, inner_comp]
  simp only [mul_neg, mul_one, Quaternion.neg_re, Quaternion.neg_imI, Quaternion.neg_imJ, Quaternion.neg_imK]
  push_cast
  ring1

/-- |u|²（定義、成分で） -/
def nq (u : ℍ[ℝ]) : ℝ := u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2

/-- 計算（中）：Σ_a ⟨u e_a, q⟩² + ⟨u, q⟩² = |u|²|q|² -/
theorem inner_parseval (u q : ℍ[ℝ]) :
    innerSL ℝ (u * e 0) q ^ 2 + innerSL ℝ (u * e 1) q ^ 2 + innerSL ℝ (u * e 2) q ^ 2 + innerSL ℝ u q ^ 2
      = nq u * nq q := by
  rw [inner_comp, inner_comp, inner_comp, inner_comp]
  unfold nq
  simp [e]
  ring

/-- 補題（中）：S³ の上で Σ_a ℓ_{u e_a}² = |u|² − ℓ_u² -/
theorem ln_parseval (u : ℍ[ℝ]) (p : S3) :
    ln (u * e 0) p ^ 2 + ln (u * e 1) p ^ 2 + ln (u * e 2) p ^ 2 + ln u p ^ 2 = (nq u : ℂ) := by
  have h := inner_parseval u (p : ℍ[ℝ])
  have h1 : nq (p : ℍ[ℝ]) = 1 := S3_sq p
  rw [h1, mul_one] at h
  rw [ln_eq, ln_eq, ln_eq, ln_eq, ← h]
  push_cast
  ring1

/-- 定理（重）：ΣX_a² ℓ_u^(n+2) = −(n + 2)(n + 4) ℓ_u^(n+2) + (n + 2)(n + 1)|u|² ℓ_u^n -/
theorem lap_ln_pow (u : ℍ[ℝ]) (n : ℕ) (p : S3) :
    lap (fun p => ln u p ^ (n + 2)) p
      = -(((n : ℂ) + 2) * ((n : ℂ) + 4)) * ln u p ^ (n + 2)
        + (((n : ℂ) + 2) * ((n : ℂ) + 1) * (nq u : ℂ)) * ln u p ^ n := by
  have hs := ln_sm u
  have h1 : ∀ a, Xd a (fun p => ln u p ^ (n + 2)) = fun p => ((n : ℂ) + 2) * (ln u p ^ (n + 1) * ln (u * e a) p) := by
    intro a
    funext p
    have t := Xd_pow_succ hs (n + 1) a p
    refine t.trans ?_
    rw [Xd_ln u a]
    push_cast
    ring1
  have h2 : ∀ a, Xd a (Xd a (fun p => ln u p ^ (n + 2))) p
      = ((n : ℂ) + 2) * (((n : ℂ) + 1) * ln u p ^ n * ln (u * e a) p * ln (u * e a) p + ln u p ^ (n + 1) * -ln u p) := by
    intro a
    rw [h1 a, Xd_cmul _ ((hs.pow (n + 1)).mul (ln_sm (u * e a))), Xd_mul (hs.pow (n + 1)) (ln_sm (u * e a)),
      Xd_pow_succ hs n, Xd_ln2, Xd_ln u a]
  unfold lap
  rw [Fin.sum_univ_three, h2 0, h2 1, h2 2, ← ln_parseval u p]
  ring1

/-- 補題（軽）：ΣX_a² ℓ_u = −3ℓ_u -/
theorem lap_ln (u : ℍ[ℝ]) (p : S3) : lap (ln u) p = -3 * ln u p := by
  have h : ∀ a, Xd a (Xd a (ln u)) p = -ln u p := by
    intro a
    rw [Xd_ln u a, Xd_ln2]
  unfold lap
  rw [Fin.sum_univ_three, h 0, h 1, h 2]
  ring1

/-- 補題（軽）：ΣX_a² 1 = 0 -/
theorem lap_const (c : ℂ) (p : S3) : lap (fun _ => c) p = 0 := by
  have h : ∀ a, Xd a (Xd a (fun _ : S3 => c)) p = 0 := by
    intro a
    have k : Xd a (fun _ : S3 => c) = fun _ => 0 := funext fun q => Xd_const c a q
    rw [k, Xd_const]
  unfold lap
  rw [Fin.sum_univ_three, h 0, h 1, h 2, add_zero, add_zero]

/-- 定理（重）：ΣX_a²ψ = −κψ で、κ = n(n + 2) となるのが n = 0 かつ mean ψ = 0 のときだけなら、モーメント mean(ℓ_u^nψ) はすべて 0 -/
theorem moments_zero {ψ : S3 → ℂ} (hψ : Sm ψ) (κ : ℂ) (hl : ∀ p, lap ψ p = -κ * ψ p)
    (h0 : ∀ n : ℕ, κ = (n : ℂ) * ((n : ℂ) + 2) → n = 0 ∧ mean ψ = 0) (u : ℍ[ℝ]) :
    ∀ n : ℕ, mean (fun p => ln u p ^ n * ψ p) = 0 := by
  have hs := ln_sm u
  -- 部分積分
  have ib : ∀ f : S3 → ℂ, Sm f → mean (fun p => lap f p * ψ p) = -κ * mean (fun p => f p * ψ p) := by
    intro f hf
    rw [mean_lap hf hψ, ← mean_cmul]
    congr 1
    funext p
    rw [hl p]
    ring1
  have step0 : mean (fun p => ln u p ^ 0 * ψ p) = 0 := by
    have e0 : (fun p => ln u p ^ 0 * ψ p) = ψ := funext fun p => by rw [pow_zero, one_mul]
    rw [e0]
    by_cases hk : κ = 0
    · exact (h0 0 (by rw [hk, Nat.cast_zero, zero_mul])).2
    · have t := ib (fun _ => 1) (Sm.const 1)
      have e1 : (fun p : S3 => lap (fun _ => 1) p * ψ p) = fun p => 0 * ψ p :=
        funext fun p => by rw [lap_const]
      have e2 : (fun p : S3 => (1 : ℂ) * ψ p) = ψ := funext fun p => one_mul _
      rw [e1, mean_cmul, zero_mul, e2] at t
      exact (mul_eq_zero.mp t.symm).resolve_left (neg_ne_zero.mpr hk)
  have step1 : mean (fun p => ln u p ^ 1 * ψ p) = 0 := by
    have e0 : (fun p => ln u p ^ 1 * ψ p) = fun p => ln u p * ψ p := funext fun p => by rw [pow_one]
    rw [e0]
    have t := ib (ln u) hs
    have e1 : (fun p : S3 => lap (ln u) p * ψ p) = fun p => -3 * (ln u p * ψ p) :=
      funext fun p => by rw [lap_ln, mul_assoc]
    rw [e1, mean_cmul] at t
    have t1 : (κ - 3) * mean (fun p => ln u p * ψ p) = 0 := by linear_combination t
    rcases mul_eq_zero.mp t1 with k | k
    · have k2 := (h0 1 (by rw [Nat.cast_one]; linear_combination k)).1
      exact absurd k2 one_ne_zero
    · exact k
  have step : ∀ n : ℕ, mean (fun p => ln u p ^ n * ψ p) = 0 → mean (fun p => ln u p ^ (n + 2) * ψ p) = 0 := by
    intro n hn
    have t := ib (fun p => ln u p ^ (n + 2)) (hs.pow (n + 2))
    have e1 : (fun p : S3 => lap (fun p => ln u p ^ (n + 2)) p * ψ p)
        = fun p => -(((n : ℂ) + 2) * ((n : ℂ) + 4)) * (ln u p ^ (n + 2) * ψ p)
          + (((n : ℂ) + 2) * ((n : ℂ) + 1) * (nq u : ℂ)) * (ln u p ^ n * ψ p) := by
      funext p
      rw [lap_ln_pow]
      ring1
    rw [e1, mean_add (Sm.cmul _ ((hs.pow (n + 2)).mul hψ)).continuous (Sm.cmul _ ((hs.pow n).mul hψ)).continuous,
      mean_cmul, mean_cmul, hn, mul_zero, add_zero] at t
    have t1 : (κ - ((n : ℂ) + 2) * ((n : ℂ) + 4)) * mean (fun p => ln u p ^ (n + 2) * ψ p) = 0 := by
      linear_combination t
    rcases mul_eq_zero.mp t1 with k | k
    · have k2 := (h0 (n + 2) (by push_cast; linear_combination k)).1
      exact absurd k2 (Nat.succ_ne_zero _)
    · exact k
  have both : ∀ n : ℕ, mean (fun p => ln u p ^ n * ψ p) = 0 ∧ mean (fun p => ln u p ^ (n + 1) * ψ p) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨step0, step1⟩
    | succ n ih => exact ⟨ih.2, step n ih.1⟩
  exact fun n => (both n).1

/-! ### モーメントが 0 なら 0（Stone–Weierstrass） -/

/-- 線形関数 ⟨u, ·⟩ を C(S³, ℝ) の元とみたもの（定義） -/
noncomputable def cl (u : ℍ[ℝ]) : C(S3, ℝ) :=
  ⟨fun p => innerSL ℝ u (p : ℍ[ℝ]), (innerSL ℝ u).continuous.comp continuous_subtype_val⟩

/-- 点での値をとる環準同型（定義） -/
def evR (p : S3) : C(S3, ℝ) →+* ℝ where
  toFun f := f p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- 補題（中）：C(S³, ℝ) の指数関数の値は、値の指数関数 -/
theorem exp_eval (f : C(S3, ℝ)) (p : S3) : NormedSpace.exp ℝ f p = Real.exp (f p) := by
  have hc : Continuous (evR p) := (continuous_eval_const p : Continuous fun f : C(S3, ℝ) => f p)
  have h := NormedSpace.map_exp ℝ (evR p) hc f
  have h2 : NormedSpace.exp ℝ (f p) = Real.exp (f p) := (congrFun Real.exp_eq_exp_ℝ (f p)).symm
  exact h.trans h2

/-- exp⟨u, ·⟩ の全体は積で閉じている（定義） -/
noncomputable def expM : Submonoid C(S3, ℝ) where
  carrier := Set.range fun u : ℍ[ℝ] => NormedSpace.exp ℝ (cl u)
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    show NormedSpace.exp ℝ (cl (u + v)) = NormedSpace.exp ℝ (cl u) * NormedSpace.exp ℝ (cl v)
    have h : cl (u + v) = cl u + cl v := by
      ext p
      show innerSL ℝ (u + v) (p : ℍ[ℝ]) = innerSL ℝ u (p : ℍ[ℝ]) + innerSL ℝ v (p : ℍ[ℝ])
      rw [map_add, ContinuousLinearMap.add_apply]
    rw [h, NormedSpace.exp_add]
  one_mem' := by
    refine ⟨0, ?_⟩
    show NormedSpace.exp ℝ (cl 0) = 1
    have h : cl 0 = 0 := by
      ext p
      show innerSL ℝ (0 : ℍ[ℝ]) (p : ℍ[ℝ]) = 0
      rw [map_zero, ContinuousLinearMap.zero_apply]
    rw [h, NormedSpace.exp_zero]

/-- 補題（軽）：exp⟨u, ·⟩ は `expM` の元 -/
theorem mem_expM (u : ℍ[ℝ]) : NormedSpace.exp ℝ (cl u) ∈ (expM : Set C(S3, ℝ)) :=
  Set.mem_range_self (f := fun u : ℍ[ℝ] => NormedSpace.exp ℝ (cl u)) u

/-- 補題（中）：exp⟨u, ·⟩ の張る代数は S³ の点を分ける -/
theorem expA_separates : (Algebra.adjoin ℝ (expM : Set C(S3, ℝ))).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨NormedSpace.exp ℝ (cl ((x : ℍ[ℝ]) - (y : ℍ[ℝ]))), Algebra.subset_adjoin (mem_expM _), rfl⟩, ?_⟩
  show NormedSpace.exp ℝ (cl ((x : ℍ[ℝ]) - (y : ℍ[ℝ]))) x ≠ NormedSpace.exp ℝ (cl ((x : ℍ[ℝ]) - (y : ℍ[ℝ]))) y
  rw [exp_eval, exp_eval]
  intro h
  have h1 : innerSL ℝ ((x : ℍ[ℝ]) - (y : ℍ[ℝ])) (x : ℍ[ℝ]) = innerSL ℝ ((x : ℍ[ℝ]) - (y : ℍ[ℝ])) (y : ℍ[ℝ]) :=
    Real.exp_injective h
  have h2 : innerSL ℝ ((x : ℍ[ℝ]) - (y : ℍ[ℝ])) ((x : ℍ[ℝ]) - (y : ℍ[ℝ])) = 0 := by
    rw [map_sub (innerSL ℝ ((x : ℍ[ℝ]) - (y : ℍ[ℝ]))), h1, sub_self]
  have h3 : (x : ℍ[ℝ]) - (y : ℍ[ℝ]) = 0 := inner_self_eq_zero.mp h2
  exact hxy (Subtype.ext (sub_eq_zero.mp h3))

/-- 補題（軽）：f ψ は連続 -/
theorem pair_cont {ψ : S3 → ℂ} (hc : Continuous ψ) (f : C(S3, ℝ)) : Continuous fun p => ((f p : ℝ) : ℂ) * ψ p :=
  (Complex.continuous_ofReal.comp f.continuous).mul hc

/-- 汎関数 f ↦ mean(fψ)（定義、ψ は連続） -/
noncomputable def pairing {ψ : S3 → ℂ} (hc : Continuous ψ) : C(S3, ℝ) →ₗ[ℝ] ℂ where
  toFun f := mean fun p => ((f p : ℝ) : ℂ) * ψ p
  map_add' f g := by
    show mean (fun p => ((f p + g p : ℝ) : ℂ) * ψ p)
      = mean (fun p => ((f p : ℝ) : ℂ) * ψ p) + mean (fun p => ((g p : ℝ) : ℂ) * ψ p)
    rw [← mean_add (pair_cont hc f) (pair_cont hc g)]
    congr 1
    funext p
    rw [Complex.ofReal_add, add_mul]
  map_smul' c f := by
    show mean (fun p => ((c * f p : ℝ) : ℂ) * ψ p) = (c : ℝ) • mean (fun p => ((f p : ℝ) : ℂ) * ψ p)
    rw [Complex.real_smul, ← mean_cmul]
    congr 1
    funext p
    rw [Complex.ofReal_mul, mul_assoc]

/-- 補題（中）：汎関数は連続 -/
theorem pairing_continuous {ψ : S3 → ℂ} (hc : Continuous ψ) : Continuous (pairing hc) := by
  obtain ⟨M, hM⟩ := mean_bound
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine AddMonoidHomClass.continuous_of_bound (pairing hc) (C * M) fun f => ?_
  have h := hM (fun p => (f p : ℂ) * ψ p) (‖f‖ * C) fun p => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (f.norm_coe_le_norm p) (hC p (Set.mem_univ p)) (norm_nonneg _) (norm_nonneg _)
  refine h.trans (le_of_eq ?_)
  ring1

/-- 定理（重）：連続関数 ψ のモーメント mean(ℓ_u^nψ) がすべて 0 なら ψ = 0 -/
theorem eq_zero_of_moments {ψ : S3 → ℂ} (hc : Continuous ψ)
    (h : ∀ (u : ℍ[ℝ]) (n : ℕ), mean (fun p => ln u p ^ n * ψ p) = 0) (p : S3) : ψ p = 0 := by
  have hT := pairing_continuous hc
  -- 冪で 0
  have k1 : ∀ (u : ℍ[ℝ]) (n : ℕ), pairing hc (cl u ^ n) = 0 := by
    intro u n
    rw [← h u n]
    show mean (fun p => (((cl u ^ n) p : ℝ) : ℂ) * ψ p) = _
    congr 1
    funext p
    rw [ContinuousMap.pow_apply, Complex.ofReal_pow]
    rfl
  -- 指数関数で 0
  have k2 : ∀ u : ℍ[ℝ], pairing hc (NormedSpace.exp ℝ (cl u)) = 0 := by
    intro u
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (cl u)).map (pairing hc) hT
    have hz : (⇑(pairing hc) ∘ fun n : ℕ => ((n.factorial : ℝ)⁻¹) • cl u ^ n) = fun _ => 0 := by
      funext n
      show pairing hc (((n.factorial : ℝ)⁻¹) • cl u ^ n) = 0
      rw [map_smul, k1, smul_zero]
    rw [hz] at hs
    exact hs.unique hasSum_zero
  -- 代数で 0
  have k3 : ∀ f ∈ Algebra.adjoin ℝ (expM : Set C(S3, ℝ)), pairing hc f = 0 := by
    intro f hf
    have hf1 : f ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (expM : Set C(S3, ℝ))) := hf
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf1
    have hle : Submodule.span ℝ (expM : Set C(S3, ℝ)) ≤ LinearMap.ker (pairing hc) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, rfl⟩
      exact LinearMap.mem_ker.mpr (k2 u)
    exact LinearMap.mem_ker.mp (hle hf1)
  -- 稠密性
  have k4 : ∀ f : C(S3, ℝ), pairing hc f = 0 := by
    intro f
    have hf : f ∈ closure ((Algebra.adjoin ℝ (expM : Set C(S3, ℝ)) : Subalgebra ℝ C(S3, ℝ)) : Set C(S3, ℝ)) :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ expA_separates f
    have hcl : IsClosed {f : C(S3, ℝ) | pairing hc f = 0} := isClosed_eq hT continuous_const
    exact closure_minimal (fun f hf => k3 f hf) hcl hf
  -- ψ の実部と虚部
  have r1 := k4 ⟨fun p => (ψ p).re, Complex.continuous_re.comp hc⟩
  have r2 := k4 ⟨fun p => (ψ p).im, Complex.continuous_im.comp hc⟩
  have r1' : mean (fun p => ((ψ p).re : ℂ) * ψ p) = 0 := r1
  have r2' : mean (fun p => ((ψ p).im : ℂ) * ψ p) = 0 := r2
  have cr : Continuous fun p => ((ψ p).re : ℂ) * ψ p :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc)).mul hc
  have ci : Continuous fun p => -Complex.I * (((ψ p).im : ℂ) * ψ p) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hc)).mul hc)
  have r3 : mean (fun p => ((Complex.normSq (ψ p) : ℝ) : ℂ)) = 0 := by
    have e1 : (fun p => ((Complex.normSq (ψ p) : ℝ) : ℂ))
        = fun p => ((ψ p).re : ℂ) * ψ p + -Complex.I * (((ψ p).im : ℂ) * ψ p) := by
      funext p
      have h1 := Complex.re_add_im (ψ p)
      rw [Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (((ψ p).re : ℂ) - Complex.I * ((ψ p).im : ℂ)) * h1
        + (((ψ p).im : ℂ) * ((ψ p).im : ℂ)) * Complex.I_sq
    rw [e1, mean_add cr ci, mean_cmul, r1', r2', mul_zero, add_zero]
  exact Complex.normSq_eq_zero.mp
    (eq_zero_of_mean (Complex.continuous_normSq.comp hc) (fun p => Complex.normSq_nonneg _) r3 p)

/-! ### 固有値の完全性 -/

/-- 定理（重）：ΣX_a²ψ = −κψ（ψ は S³ の上のなめらかな関数）で、κ がどの n(n + 2) とも違えば ψ = 0。
    κ = 0 のときは mean ψ = 0 を足せばよい -/
theorem lap_eigen_zero {ψ : S3 → ℂ} (hψ : Sm ψ) (κ : ℂ) (hl : ∀ p, lap ψ p = -κ * ψ p)
    (h0 : ∀ n : ℕ, κ = (n : ℂ) * ((n : ℂ) + 2) → n = 0 ∧ mean ψ = 0) (p : S3) : ψ p = 0 :=
  eq_zero_of_moments hψ.continuous (fun u n => moments_zero hψ κ hl h0 u n) p

/-- 定理（中）：ΣX_a²ψ = 0 なら ψ は定数 -/
theorem const_of_lap_zero {ψ : S3 → ℂ} (hψ : Sm ψ) (hl : ∀ p, lap ψ p = 0) : ∃ c : ℂ, ∀ p, ψ p = c := by
  refine ⟨mean ψ / mean (fun _ => 1), fun p => ?_⟩
  have hs : Sm fun p => ψ p + -(mean ψ / mean (fun _ => 1)) := hψ.add (Sm.const _)
  have hx : ∀ a, Xd a (fun p => ψ p + -(mean ψ / mean (fun _ => 1))) = Xd a ψ := by
    intro a
    funext q
    rw [Xd_add hψ (Sm.const _), Xd_const, add_zero]
  have hl2 : ∀ q, lap (fun p => ψ p + -(mean ψ / mean (fun _ => 1))) q = -0 * (ψ q + -(mean ψ / mean (fun _ => 1))) := by
    intro q
    rw [neg_zero, zero_mul]
    refine Eq.trans ?_ (hl q)
    unfold lap
    exact Finset.sum_congr rfl fun a _ => by rw [hx a]
  have hm0 : mean (fun p => ψ p + -(mean ψ / mean (fun _ => 1))) = 0 := by
    have e1 : (fun _ : S3 => -(mean ψ / mean (fun _ => 1))) = fun _ => -(mean ψ / mean (fun _ => 1)) * 1 :=
      funext fun _ => (mul_one _).symm
    have e2 : mean ψ / mean (fun _ => 1) * mean (fun _ => 1) = mean ψ := div_mul_cancel₀ _ mean_one_ne
    rw [mean_add hψ.continuous continuous_const, e1, mean_cmul (-(mean ψ / mean (fun _ => 1))) (fun _ => 1), neg_mul,
      e2, add_neg_cancel]
  have hn0 : ∀ n : ℕ, (0 : ℂ) = (n : ℂ) * ((n : ℂ) + 2) → n = 0 := by
    intro n hn
    rcases mul_eq_zero.mp hn.symm with h2 | h2
    · exact Nat.cast_eq_zero.mp h2
    · have h3 : ((n + 2 : ℕ) : ℂ) = 0 := by
        rw [Nat.cast_add]
        exact h2
      exact absurd (Nat.cast_eq_zero.mp h3) (Nat.succ_ne_zero _)
  have k := lap_eigen_zero hs 0 hl2 (fun n hn => ⟨hn0 n hn, hm0⟩) p
  exact sub_eq_zero.mp ((sub_eq_add_neg _ _).trans k)

end CFT.S3Op
