/-
  鍵 K3（XV.9 の Fock 空間）：独立な振動子の組の量子化。

  モードの集合 σ（無限でもよい）と振動数 ω_i > 0 について、代数的な Fock 空間 ℂ[X_i : i ∈ σ]（`F1MultiModeFock` の
  a_i = ∂/∂X_i、a_i† = X_i 倍。単項式 = 占有数の状態、有限個の粒子の状態の全体）の上で次を証明する。
  * 内積（`bf`、⟨X^s, X^t⟩ = δ_st ∏ s_j!）：エルミートで正定値。a_i† は a_i の随伴（`bf_ann`・`bf_cre`）。
  * μ̂_i(η) = (2ω_i)^{−1/2}(e^{−iω_iη}a_i + e^{iω_iη}a_i†)、π̂_i(η) = −iω_i(2ω_i)^{−1/2}(e^{−iω_iη}a_i − e^{iω_iη}a_i†)：
    どちらもエルミート、同時刻の交換関係 [μ̂_i, π̂_j] = iδ_ij、[μ̂_i, μ̂_j] = [π̂_i, π̂_j] = 0、μ̂_i′ = π̂_i、π̂_i′ = −ω_i²μ̂_i（行列要素で）。
  * ハミルトニアン（零点のエネルギーを引いたもの）H X^s = (Σ s_iω_i)X^s：[H, a_i†] = ω_ia_i†、[H, a_i] = −ω_ia_i、
    i[H, μ̂_i] = π̂_i、i[H, π̂_i] = −ω_i²μ̂_i。1 モードの ½(π̂_i² + ω_i²μ̂_i²) = ω_i(a_i†a_i + ½)。
  * 真空は一つ：すべての a_i で消える状態は定数だけ。
  範囲：完備化（Hilbert 空間）と自己共役な拡大、零点のエネルギーの和の繰り込みは含まない。
-/
import CFT.Quantum.F1MultiModeFock

set_option maxHeartbeats 1000000

namespace CFT.GravFock

open MvPolynomial CFT.F1Multi

variable {σ : Type*}

/-- 有限個の粒子の状態の空間（定義） -/
abbrev Fock (σ : Type*) := MvPolynomial σ ℂ

/-! ### 線形性と交換関係 -/

theorem ann_add' (i : σ) (p q : Fock σ) : ann i (p + q) = ann i p + ann i q := map_add _ _ _
theorem ann_smul' (i : σ) (c : ℂ) (p : Fock σ) : ann i (c • p) = c • ann i p := (pderiv i).map_smul c p
theorem ann_sub' (i : σ) (p q : Fock σ) : ann i (p - q) = ann i p - ann i q := map_sub _ _ _
theorem cre_add' (i : σ) (p q : Fock σ) : cre i (p + q) = cre i p + cre i q := mul_add _ _ _
theorem cre_sub' (i : σ) (p q : Fock σ) : cre i (p - q) = cre i p - cre i q := mul_sub _ _ _
theorem cre_smul' (i : σ) (c : ℂ) (p : Fock σ) : cre i (c • p) = c • cre i p := mul_smul_comm _ _ _

theorem ann_cre_self (i : σ) (p : Fock σ) : ann i (cre i p) = cre i (ann i p) + p := by
  rw [← sub_eq_iff_eq_add']
  exact ccr_self i p

theorem ann_cre_ne {i j : σ} (h : i ≠ j) (p : Fock σ) : ann i (cre j p) = cre j (ann i p) := sub_eq_zero.mp (ccr_ne h p)

theorem ann_ann (i j : σ) (p : Fock σ) : ann i (ann j p) = ann j (ann i p) := ann_comm i j p

theorem cre_cre (i j : σ) (p : Fock σ) : cre i (cre j p) = cre j (cre i p) := mul_left_comm _ _ _

/-! ### 係数 -/

theorem coeff_ann (i : σ) (u : σ →₀ ℕ) (p : Fock σ) :
    coeff u (ann i p) = ((u i : ℂ) + 1) * coeff (u + Finsupp.single i 1) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | h1 s a =>
    show coeff u (pderiv i (monomial s a)) = _
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : s = u + Finsupp.single i 1
    · subst h
      rw [if_pos (add_tsub_cancel_right _ _), if_pos rfl, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [if_neg h, mul_zero]
      split_ifs with h'
      · have z : s i = 0 := by
          by_contra hz
          refine h ?_
          rw [← h', tsub_add_cancel_of_le]
          exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
        rw [z, Nat.cast_zero, mul_zero]
      · rfl
  | h2 p q hp hq => rw [ann_add', coeff_add, coeff_add, hp, hq, mul_add]

theorem coeff_cre_succ (i : σ) (t : σ →₀ ℕ) (p : Fock σ) : coeff (t + Finsupp.single i 1) (cre i p) = coeff t p := by
  classical
  show coeff _ (X i * p) = _
  rw [coeff_X_mul', if_pos (by rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; exact Nat.succ_ne_zero _),
    add_tsub_cancel_right]

theorem coeff_cre_zero {i : σ} {u : σ →₀ ℕ} (h : u i = 0) (p : Fock σ) : coeff u (cre i p) = 0 := by
  classical
  show coeff _ (X i * p) = _
  rw [coeff_X_mul', if_neg (by rw [Finsupp.mem_support_iff, not_not]; exact h)]

theorem exists_pred {i : σ} {u : σ →₀ ℕ} (h : u i ≠ 0) : ∃ t : σ →₀ ℕ, u = t + Finsupp.single i 1 :=
  ⟨u - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))).symm⟩

theorem succ_apply (t : σ →₀ ℕ) (i : σ) : (t + Finsupp.single i 1 : σ →₀ ℕ) i = t i + 1 := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same]

/-! ### 内積 -/

/-- 重み w(s) = ∏_j s_j!（定義） -/
noncomputable def wt (s : σ →₀ ℕ) : ℕ := s.prod fun _ n => n.factorial

theorem wt_pos (s : σ →₀ ℕ) : 0 < wt s := Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem wt_succ (t : σ →₀ ℕ) (i : σ) : wt (t + Finsupp.single i 1) = (t i + 1) * wt t := by
  classical
  have e : ∀ s : σ →₀ ℕ, wt s = (s i).factorial * wt (s.erase i) := fun s =>
    (Finsupp.mul_prod_erase' s i (fun _ n => n.factorial) (fun _ => rfl)).symm
  have k : (t + Finsupp.single i 1).erase i = t.erase i := by
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero]
  rw [e (t + Finsupp.single i 1), e t, k, succ_apply, Nat.factorial_succ, mul_assoc]

/-- Bargmann–Fock の内積（定義）：⟨p, q⟩ = Σ_s w(s) \bar p_s q_s。第 1 変数について共役線形 -/
noncomputable def bf (p q : Fock σ) : ℂ := ∑ s ∈ p.support, (wt s : ℂ) * (starRingEnd ℂ) (coeff s p) * coeff s q

theorem bf_eq (p q : Fock σ) {T : Finset (σ →₀ ℕ)} (h : p.support ⊆ T) :
    bf p q = ∑ s ∈ T, (wt s : ℂ) * (starRingEnd ℂ) (coeff s p) * coeff s q := by
  refine Finset.sum_subset h fun s _ hs => ?_
  rw [not_mem_support_iff.mp hs, map_zero, mul_zero, zero_mul]

theorem bf_add_left (p p' q : Fock σ) : bf (p + p') q = bf p q + bf p' q := by
  classical
  let T := p.support ∪ p'.support ∪ (p + p').support
  have h1 : p.support ⊆ T := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have h2 : p'.support ⊆ T := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have h3 : (p + p').support ⊆ T := fun x hx => Finset.mem_union_right _ hx
  rw [bf_eq _ q h1, bf_eq _ q h2, bf_eq _ q h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_add, map_add]
  ring

theorem bf_monomial (u : σ →₀ ℕ) (a : ℂ) (q : Fock σ) :
    bf (monomial u a) q = (wt u : ℂ) * (starRingEnd ℂ) a * coeff u q := by
  classical
  rw [bf_eq _ q support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem bf_add_right (p q q' : Fock σ) : bf p (q + q') = bf p q + bf p q' := by
  unfold bf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_add]
  ring

theorem bf_smul_right (c : ℂ) (p q : Fock σ) : bf p (c • q) = c * bf p q := by
  unfold bf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_smul, smul_eq_mul]
  ring

/-- 種類：定理。内積はエルミート -/
theorem bf_conj (p q : Fock σ) : (starRingEnd ℂ) (bf p q) = bf q p := by
  classical
  rw [bf_eq p q Finset.subset_union_left, bf_eq q p (T := p.support ∪ q.support) Finset.subset_union_right, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_natCast]
  ring

theorem bf_smul_left (c : ℂ) (p q : Fock σ) : bf (c • p) q = (starRingEnd ℂ) c * bf p q := by
  rw [← bf_conj q (c • p), bf_smul_right, map_mul, bf_conj]

/-- 種類：定理。内積は正定値：⟨p, p⟩ は 0 以上の実数で、0 になるのは p = 0 だけ -/
theorem bf_pos (p : Fock σ) : ∃ r : ℝ, bf p p = (r : ℂ) ∧ 0 ≤ r ∧ (r = 0 → p = 0) := by
  refine ⟨∑ s ∈ p.support, (wt s : ℝ) * Complex.normSq (coeff s p), ?_, ?_, ?_⟩
  · unfold bf
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_natCast]
    ring
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  · intro h
    ext s
    rw [coeff_zero]
    by_cases hs : s ∈ p.support
    · have k := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)).mp h s hs
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (Nat.cast_ne_zero.mpr (wt_pos s).ne'))
    · exact not_mem_support_iff.mp hs

/-- 種類：定理。⟨a_i p, q⟩ = ⟨p, a_i† q⟩ -/
theorem bf_ann (i : σ) (p q : Fock σ) : bf (ann i p) q = bf p (cre i q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | h1 u a =>
    have e : ann i (monomial u a : Fock σ) = monomial (u - Finsupp.single i 1) (a * (u i : ℂ)) := pderiv_monomial
    rw [e, bf_monomial, bf_monomial]
    by_cases h : u i = 0
    · rw [coeff_cre_zero h, h, Nat.cast_zero, mul_zero, map_zero, mul_zero, zero_mul, mul_zero]
    · obtain ⟨t, rfl⟩ := exists_pred h
      rw [coeff_cre_succ, add_tsub_cancel_right, wt_succ, succ_apply, map_mul, Complex.conj_natCast]
      push_cast
      ring
  | h2 p p' hp hp' => rw [ann_add', bf_add_left, bf_add_left, hp, hp']

/-- 種類：定理。⟨a_i† p, q⟩ = ⟨p, a_i q⟩ -/
theorem bf_cre (i : σ) (p q : Fock σ) : bf (cre i p) q = bf p (ann i q) := by
  rw [← bf_conj q (cre i p), ← bf_ann, bf_conj]

/-! ### 場 -/

section field

variable (ω : σ → ℝ)

/-- 規格化 (2ω_i)^{−1/2}（定義） -/
noncomputable def sn (i : σ) : ℂ := (((Real.sqrt (2 * ω i))⁻¹ : ℝ) : ℂ)

/-- 位相 e^{iω_iη}（定義） -/
noncomputable def ph (i : σ) (η : ℝ) : ℂ := Complex.exp (Complex.I * (ω i : ℂ) * (η : ℂ))

/-- 位相 e^{−iω_iη}（定義） -/
noncomputable def pc (i : σ) (η : ℝ) : ℂ := Complex.exp (-(Complex.I * (ω i : ℂ) * (η : ℂ)))

/-- 場の演算子 μ̂_i(η)（定義） -/
noncomputable def muOp (i : σ) (η : ℝ) (p : Fock σ) : Fock σ := sn ω i • (pc ω i η • ann i p + ph ω i η • cre i p)

/-- 共役な運動量 π̂_i(η)（定義） -/
noncomputable def piOp (i : σ) (η : ℝ) (p : Fock σ) : Fock σ :=
  (-(Complex.I * (ω i : ℂ)) * sn ω i) • (pc ω i η • ann i p - ph ω i η • cre i p)

variable {ω}

theorem pc_ph (i : σ) (η : ℝ) : pc ω i η * ph ω i η = 1 := by
  unfold pc ph
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem ph_conj (i : σ) (η : ℝ) : (starRingEnd ℂ) (ph ω i η) = pc ω i η := by
  unfold pc ph
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1
  ring

theorem pc_conj (i : σ) (η : ℝ) : (starRingEnd ℂ) (pc ω i η) = ph ω i η := by
  rw [← ph_conj, Complex.conj_conj]

theorem sn_conj (i : σ) : (starRingEnd ℂ) (sn ω i) = sn ω i := Complex.conj_ofReal _

theorem sn_sq {i : σ} (h : 0 < ω i) : 2 * (ω i : ℂ) * (sn ω i * sn ω i) = 1 := by
  have k : 2 * ω i * ((Real.sqrt (2 * ω i))⁻¹ * (Real.sqrt (2 * ω i))⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
    exact mul_inv_cancel₀ (by linarith)
  unfold sn
  exact_mod_cast k

/-- 種類：定理。同時刻の正準交換関係 [μ̂_i, π̂_i] = i -/
theorem ccr_same {i : σ} (h : 0 < ω i) (η : ℝ) (p : Fock σ) :
    muOp ω i η (piOp ω i η p) - piOp ω i η (muOp ω i η p) = Complex.I • p := by
  have e : muOp ω i η (piOp ω i η p) - piOp ω i η (muOp ω i η p)
      = (Complex.I * (2 * (ω i : ℂ) * (sn ω i * sn ω i)) * (pc ω i η * ph ω i η)) • p := by
    simp only [muOp, piOp, ann_add', ann_sub', ann_smul', cre_add', cre_sub', cre_smul', ann_cre_self]
    module
  rw [e, sn_sq h, pc_ph, mul_one, mul_one]

/-- 種類：定理。i ≠ j なら [μ̂_i, π̂_j] = 0 -/
theorem ccr_diff {i j : σ} (h : i ≠ j) (η : ℝ) (p : Fock σ) :
    muOp ω i η (piOp ω j η p) - piOp ω j η (muOp ω i η p) = 0 := by
  simp only [muOp, piOp, ann_add', ann_sub', ann_smul', cre_add', cre_sub', cre_smul', ann_cre_ne h, ann_cre_ne h.symm,
    ann_ann j i, cre_cre j i]
  module

/-- 種類：定理。[μ̂_i, μ̂_j] = 0 -/
theorem mu_comm (i j : σ) (η : ℝ) (p : Fock σ) : muOp ω i η (muOp ω j η p) - muOp ω j η (muOp ω i η p) = 0 := by
  by_cases h : i = j
  · subst h
    exact sub_self _
  · simp only [muOp, ann_add', ann_smul', cre_add', cre_smul', ann_cre_ne h, ann_cre_ne (Ne.symm h), ann_ann j i, cre_cre j i]
    module

/-- 種類：定理。[π̂_i, π̂_j] = 0 -/
theorem pi_comm (i j : σ) (η : ℝ) (p : Fock σ) : piOp ω i η (piOp ω j η p) - piOp ω j η (piOp ω i η p) = 0 := by
  by_cases h : i = j
  · subst h
    exact sub_self _
  · simp only [piOp, ann_sub', ann_smul', cre_sub', cre_smul', ann_cre_ne h, ann_cre_ne (Ne.symm h), ann_ann j i, cre_cre j i]
    module

/-- 種類：定理。μ̂_i(η) はエルミート -/
theorem mu_herm (i : σ) (η : ℝ) (p q : Fock σ) : bf (muOp ω i η p) q = bf p (muOp ω i η q) := by
  unfold muOp
  rw [bf_smul_left, bf_add_left, bf_smul_left, bf_smul_left, bf_smul_right, bf_add_right, bf_smul_right, bf_smul_right,
    bf_ann, bf_cre, sn_conj, pc_conj, ph_conj, add_comm]

/-- 種類：定理。π̂_i(η) はエルミート -/
theorem pi_herm (i : σ) (η : ℝ) (p q : Fock σ) : bf (piOp ω i η p) q = bf p (piOp ω i η q) := by
  have s : ∀ x : Fock σ, piOp ω i η x = (-(Complex.I * (ω i : ℂ)) * sn ω i) • (pc ω i η • ann i x + (-ph ω i η) • cre i x) :=
    fun x => by
      unfold piOp
      rw [neg_smul, sub_eq_add_neg]
  rw [s, s, bf_smul_left, bf_add_left, bf_smul_left, bf_smul_left, bf_smul_right, bf_add_right, bf_smul_right, bf_smul_right,
    bf_ann, bf_cre, map_mul, sn_conj, pc_conj, map_neg, map_neg, ph_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem coeff_mu (i : σ) (η : ℝ) (p : Fock σ) (s : σ →₀ ℕ) :
    coeff s (muOp ω i η p) = sn ω i * (pc ω i η * coeff s (ann i p) + ph ω i η * coeff s (cre i p)) := by
  unfold muOp
  rw [coeff_smul, coeff_add, coeff_smul, coeff_smul]
  rfl

theorem coeff_pi (i : σ) (η : ℝ) (p : Fock σ) (s : σ →₀ ℕ) :
    coeff s (piOp ω i η p)
      = -(Complex.I * (ω i : ℂ)) * sn ω i * (pc ω i η * coeff s (ann i p) - ph ω i η * coeff s (cre i p)) := by
  unfold piOp
  rw [coeff_smul, coeff_sub, coeff_smul, coeff_smul]
  rfl

theorem ph_deriv (i : σ) (η : ℝ) : HasDerivAt (ph ω i) (Complex.I * (ω i : ℂ) * ph ω i η) η := by
  have k := ((Complex.ofRealCLM.hasDerivAt (x := η)).const_mul (Complex.I * (ω i : ℂ))).cexp
  refine k.congr_deriv ?_
  show Complex.exp (Complex.I * (ω i : ℂ) * (η : ℂ)) * (Complex.I * (ω i : ℂ) * ((1 : ℝ) : ℂ)) = _
  rw [Complex.ofReal_one, mul_one, mul_comm]
  rfl

theorem pc_deriv (i : σ) (η : ℝ) : HasDerivAt (pc ω i) (-(Complex.I * (ω i : ℂ)) * pc ω i η) η := by
  have k := ((Complex.ofRealCLM.hasDerivAt (x := η)).const_mul (Complex.I * (ω i : ℂ))).neg.cexp
  refine k.congr_deriv ?_
  show Complex.exp (-(Complex.I * (ω i : ℂ) * (η : ℂ))) * -(Complex.I * (ω i : ℂ) * ((1 : ℝ) : ℂ)) = _
  rw [Complex.ofReal_one, mul_one, mul_comm]
  rfl

/-- 種類：定理。μ̂_i′ = π̂_i（すべての行列要素で） -/
theorem mu_deriv (i : σ) (p : Fock σ) (s : σ →₀ ℕ) (η : ℝ) :
    HasDerivAt (fun η => coeff s (muOp ω i η p)) (coeff s (piOp ω i η p)) η := by
  have e : (fun η => coeff s (muOp ω i η p)) = fun η => sn ω i * (pc ω i η * coeff s (ann i p) + ph ω i η * coeff s (cre i p)) :=
    funext fun η => coeff_mu i η p s
  rw [e, coeff_pi]
  exact (((pc_deriv i η).mul_const _).add ((ph_deriv i η).mul_const _)).const_mul (sn ω i) |>.congr_deriv (by ring)

/-- 種類：定理。π̂_i′ = −ω_i² μ̂_i（すべての行列要素で）。μ̂_i″ = −ω_i²μ̂_i -/
theorem pi_deriv (i : σ) (p : Fock σ) (s : σ →₀ ℕ) (η : ℝ) :
    HasDerivAt (fun η => coeff s (piOp ω i η p)) (-(ω i : ℂ) ^ 2 * coeff s (muOp ω i η p)) η := by
  have e : (fun η => coeff s (piOp ω i η p)) = fun η =>
      -(Complex.I * (ω i : ℂ)) * sn ω i * (pc ω i η * coeff s (ann i p) - ph ω i η * coeff s (cre i p)) :=
    funext fun η => coeff_pi i η p s
  rw [e, coeff_mu]
  refine ((((pc_deriv i η).mul_const _).sub ((ph_deriv i η).mul_const _)).const_mul
    (-(Complex.I * (ω i : ℂ)) * sn ω i)).congr_deriv ?_
  linear_combination (ω i : ℂ) ^ 2 * sn ω i * (pc ω i η * coeff s (ann i p) + ph ω i η * coeff s (cre i p)) * Complex.I_mul_I

/-- 種類：定理。1 モードのエネルギー ½(π̂_i² + ω_i²μ̂_i²) = ω_i(a_i†a_i + ½) -/
theorem mode_energy {i : σ} (h : 0 < ω i) (η : ℝ) (p : Fock σ) :
    (1 / 2 : ℂ) • (piOp ω i η (piOp ω i η p) + ((ω i : ℂ) ^ 2) • muOp ω i η (muOp ω i η p))
      = (ω i : ℂ) • (numOp i p + (1 / 2 : ℂ) • p) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have e : (1 / 2 : ℂ) • (piOp ω i η (piOp ω i η p) + ((ω i : ℂ) ^ 2) • muOp ω i η (muOp ω i η p))
      = ((1 / 2) * (ω i : ℂ) ^ 2 * (sn ω i * sn ω i) * (Complex.I ^ 2 + 1) * (pc ω i η * pc ω i η)) • ann i (ann i p)
        + ((1 / 2) * (ω i : ℂ) ^ 2 * (sn ω i * sn ω i) * (Complex.I ^ 2 + 1) * (ph ω i η * ph ω i η)) • cre i (cre i p)
        + ((1 / 2) * (ω i : ℂ) ^ 2 * (sn ω i * sn ω i) * (1 - Complex.I ^ 2) * (pc ω i η * ph ω i η))
          • ((2 : ℂ) • cre i (ann i p) + p) := by
    simp only [muOp, piOp, ann_add', ann_sub', ann_smul', cre_add', cre_sub', cre_smul', ann_cre_self]
    module
  have c : (1 / 2) * (ω i : ℂ) ^ 2 * (sn ω i * sn ω i) * (1 - -1) * 1 = (1 / 2) * (ω i : ℂ) := by
    linear_combination (1 / 2) * (ω i : ℂ) * sn_sq h
  rw [e, I2, pc_ph, c, neg_add_cancel, mul_zero, zero_mul, zero_mul, zero_smul, zero_smul, zero_add, zero_add]
  show _ = (ω i : ℂ) • (cre i (ann i p) + (1 / 2 : ℂ) • p)
  module

/-! ### ハミルトニアンと真空 -/

variable (ω)

/-- 占有数 s の状態のエネルギー Σ_i s_i ω_i（定義、零点のエネルギーを引いたもの） -/
noncomputable def en (s : σ →₀ ℕ) : ℂ := s.sum fun i n => (n : ℂ) * (ω i : ℂ)

/-- ハミルトニアン（定義）：H X^s = (Σ_i s_iω_i) X^s を線形に延ばしたもの -/
noncomputable def ham (p : Fock σ) : Fock σ := ∑ s ∈ p.support, monomial s (en ω s * coeff s p)

variable {ω}

theorem coeff_ham (p : Fock σ) (s : σ →₀ ℕ) : coeff s (ham ω p) = en ω s * coeff s p := by
  classical
  unfold ham
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [not_mem_support_iff.mp h, mul_zero]

theorem en_succ (t : σ →₀ ℕ) (i : σ) : en ω (t + Finsupp.single i 1) = en ω t + (ω i : ℂ) := by
  classical
  unfold en
  rw [Finsupp.sum_add_index' (fun j => by rw [Nat.cast_zero, zero_mul]) (fun j a b => by rw [Nat.cast_add, add_mul]),
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]

/-- 種類：定理。占有数 s の状態はエネルギー Σ_i s_iω_i の固有状態 -/
theorem ham_monomial (s : σ →₀ ℕ) (a : ℂ) : ham ω (monomial s a) = en ω s • monomial s a := by
  classical
  ext u
  rw [coeff_ham, coeff_smul, smul_eq_mul, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- 種類：定理。H は個数演算子の和：占有数 s の状態の上で、s の台を含む有限個のモードの和 Σ_i ω_i a_i†a_i に等しい -/
theorem ham_number (s : σ →₀ ℕ) {T : Finset σ} (hT : s.support ⊆ T) :
    ham ω (monomial s 1) = ∑ i ∈ T, (ω i : ℂ) • numOp i (monomial s (1 : ℂ)) := by
  have e : ∀ i, (ω i : ℂ) • numOp i (monomial s (1 : ℂ)) = ((s i : ℂ) * (ω i : ℂ)) • monomial s (1 : ℂ) := fun i => by
    rw [numOp_monomial, smul_monomial, smul_monomial, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  rw [ham_monomial, Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul]
  congr 1
  exact Finsupp.sum_of_support_subset s hT _ (fun i _ => by rw [Nat.cast_zero, zero_mul])

/-- 種類：定理。[H, a_i†] = ω_i a_i† -/
theorem ham_cre (i : σ) (p : Fock σ) : ham ω (cre i p) - cre i (ham ω p) = (ω i : ℂ) • cre i p := by
  ext u
  rw [coeff_sub, coeff_smul, coeff_ham, smul_eq_mul]
  by_cases h : u i = 0
  · rw [coeff_cre_zero h, coeff_cre_zero h, mul_zero, mul_zero, sub_zero]
  · obtain ⟨t, rfl⟩ := exists_pred h
    rw [coeff_cre_succ, coeff_cre_succ, coeff_ham, en_succ]
    ring

/-- 種類：定理。[H, a_i] = −ω_i a_i -/
theorem ham_ann (i : σ) (p : Fock σ) : ham ω (ann i p) - ann i (ham ω p) = (-(ω i : ℂ)) • ann i p := by
  ext u
  rw [coeff_sub, coeff_smul, coeff_ham, coeff_ann, coeff_ann, coeff_ham, en_succ, smul_eq_mul]
  ring

theorem ham_add (p q : Fock σ) : ham ω (p + q) = ham ω p + ham ω q := by
  ext u
  rw [coeff_add, coeff_ham, coeff_ham, coeff_ham, coeff_add, mul_add]

theorem ham_smul (c : ℂ) (p : Fock σ) : ham ω (c • p) = c • ham ω p := by
  ext u
  rw [coeff_smul, coeff_ham, coeff_ham, coeff_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- 種類：定理。Heisenberg の運動方程式 i[H, μ̂_i] = π̂_i -/
theorem heisenberg (i : σ) (η : ℝ) (p : Fock σ) :
    Complex.I • (ham ω (muOp ω i η p) - muOp ω i η (ham ω p)) = piOp ω i η p := by
  have a := sub_eq_iff_eq_add.mp (ham_ann (ω := ω) i p)
  have b := sub_eq_iff_eq_add.mp (ham_cre (ω := ω) i p)
  unfold muOp piOp
  rw [ham_smul, ham_add, ham_smul, ham_smul, a, b]
  module

/-- 種類：定理。Heisenberg の運動方程式 i[H, π̂_i] = −ω_i² μ̂_i -/
theorem heisenberg_pi (i : σ) (η : ℝ) (p : Fock σ) :
    Complex.I • (ham ω (piOp ω i η p) - piOp ω i η (ham ω p)) = (-(ω i : ℂ) ^ 2) • muOp ω i η p := by
  have a := sub_eq_iff_eq_add.mp (ham_ann (ω := ω) i p)
  have b := sub_eq_iff_eq_add.mp (ham_cre (ω := ω) i p)
  have s : ∀ x : Fock σ, piOp ω i η x = (-(Complex.I * (ω i : ℂ)) * sn ω i) • (pc ω i η • ann i x + (-ph ω i η) • cre i x) :=
    fun x => by
      unfold piOp
      rw [neg_smul, sub_eq_add_neg]
  have e : Complex.I • (ham ω (piOp ω i η p) - piOp ω i η (ham ω p))
      = (Complex.I * Complex.I * (ω i : ℂ) ^ 2 * sn ω i) • (pc ω i η • ann i p + ph ω i η • cre i p) := by
    rw [s, s, ham_smul, ham_add, ham_smul, ham_smul, a, b]
    module
  rw [e, Complex.I_mul_I]
  unfold muOp
  module

/-- 種類：定理。すべての消滅演算子で消える状態は、真空の定数倍だけ（真空のエネルギーが 0 であることは `ham_vacuum`） -/
theorem vacuum_iff (p : Fock σ) : (∀ i, ann i p = 0) ↔ ∃ c : ℂ, p = C c := by
  classical
  constructor
  · intro h
    refine ⟨coeff 0 p, ?_⟩
    ext u
    rw [coeff_C]
    split_ifs with hu
    · rw [hu]
    · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hu (Finsupp.ext fun i => (hc i).symm)
      obtain ⟨t, rfl⟩ := exists_pred hi
      have k := coeff_ann i t p
      rw [h i, coeff_zero] at k
      have ne : ((t i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t i)
      exact (mul_eq_zero.mp k.symm).resolve_left ne
  · rintro ⟨c, rfl⟩ i
    exact pderiv_C

theorem ham_vacuum (c : ℂ) : ham ω (C c : Fock σ) = 0 := by
  show ham ω (monomial 0 c) = 0
  rw [ham_monomial]
  unfold en
  rw [Finsupp.sum_zero_index, zero_smul]

/-- 種類：定理。1 粒子状態 a_i†|0⟩ のエネルギーは ω_i -/
theorem ham_one (i : σ) : ham ω (cre i 1) = (ω i : ℂ) • cre i 1 := by
  have k := ham_cre (ω := ω) i 1
  have z : ham ω (1 : Fock σ) = 0 := ham_vacuum 1
  have c0 : cre i (0 : Fock σ) = 0 := mul_zero _
  rwa [z, c0, sub_zero] at k

end field

end CFT.GravFock
