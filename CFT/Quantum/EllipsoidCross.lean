/-
  固有値 λ と −λ の近似の固有スピノルの直交と、ほぼ直交の評価（VII.4 の道具）。

  u = s + tW s は偶関数、法線は奇関数なので ∫w⟨u, ν_tu'⟩ = 0（`cross_zero`）。
  χ が u・ν_tu'（すべての s、s'）に ∫w⟨·,·⟩ で直交するなら、丸い球の E = {s + νs'} に O(t) で直交する（`almost_orth`）。
-/
import CFT.Quantum.EllipsoidNear
import CFT.Quantum.EllipsoidEnergyIntegral
import Mathlib.Analysis.Normed.Group.BallSphere

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

theorem ex_neg {f : SV N S} (h : ∀ w, f.at' (-w) = f.at' w) (x : Eu N) : ex f.at' (-x) = ex f.at' x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · unfold ex
    rw [dif_neg hx, dif_neg (neg_ne_zero.mpr hx), ← h]
    congr 1
    ext1
    show -(‖-x‖⁻¹ • -x) = ‖x‖⁻¹ • x
    rw [norm_neg, smul_neg, neg_neg]

theorem ex_zero (f : SV N S) : ex f.at' 0 = 0 := dif_pos rfl

/-- 補題（中）：偶関数 f、g について ∫a⟨f, γ(n)g⟩ = 0（a は偶、n は奇） -/
theorem odd_zero {f g : SV N S} (hf : ∀ w, f.at' (-w) = f.at' w) (hg : ∀ w, g.at' (-w) = g.at' w) {a : Eu N → ℝ} (ha : Sm a)
    (ha' : ∀ x, a (-x) = a x) {n : Eu N → Eu N} (hn : Sm n) (hn' : ∀ x, n (-x) = -n x) :
    ∫ w, a (w : Eu N) * ⟪f.at' w, γ (n w) (g.at' w)⟫ ∂sg N = 0 := by
  have hs : Sm (fun x : Eu N => a x * ⟪ex f.at' x, γ (n x) (ex g.at' x)⟫) := ha.mul (Sm.bil (innerSL ℝ) f.sm (Sm.bil γ hn g.sm))
  have := int_odd hs fun x => by
    show a (-x) * ⟪ex f.at' (-x), γ (n (-x)) (ex g.at' (-x))⟫ = _
    rw [ex_neg hf, ex_neg hg, ha', hn', map_neg, ContinuousLinearMap.neg_apply, inner_neg_right, mul_neg]
  simpa only [ex_apply] using this

theorem qF_neg (b : Fin N → ℝ) (x : Eu N) : qF b (-x) = qF b x := by
  unfold qF
  simp only [u_neg, neg_mul_neg]

theorem bv_neg (b : Fin N → ℝ) (x : Eu N) : bv b (-x) = -bv b x := by
  unfold bv
  simp only [u_neg, mul_neg, neg_smul, sum_neg_distrib]

theorem Tt_even (t : ℝ) (s : S) (w : sphere (0 : Eu N) 1) : (Tt γ b t s).at' (-w) = (Tt γ b t s).at' w := by
  rw [Tt_apply, add_at, add_at, smul_at, smul_at, Ws_at, Ws_at, coe_neg_sphere, qF_neg, bv_neg, map_neg, map_neg,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, map_neg, neg_neg]
  rfl

/-- 定理（中）：∫w⟨u, ν_tu'⟩ = 0 -/
theorem cross_zero {t : ℝ} (hm : ∀ j, 0 < mt b t j) (s s' : S) :
    ⟪mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s), nuE γ (mt b t) hm (Tt γ b t s')⟫ = 0 := by
  refine Eq.trans ?_ (odd_zero (γ := γ) (Tt_even (γ := γ) (b := b) t s) (Tt_even (γ := γ) (b := b) t s') (wF_sm hm) (wF_neg _) (nd_sm hm) (nd_neg _))
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ⟪(mulF (wF (mt b t)) (wF_sm hm) (Tt γ b t s)).at' w, (nuE γ (mt b t) hm (Tt γ b t s')).at' w⟫ = _
  rw [mulF_at, nuE_at, real_inner_smul_left]

theorem inner_co (s s' : S) : ⟪(co s : SV N S), co s'⟫ = vol0 N * ⟪s, s'⟫ := by
  rw [mul_comm, ← int_const]
  rfl

theorem co_cu (s s' : S) : ⟪(co s : SV N S), cu γ (co s')⟫ = 0 := by
  have hun : Sm (fun x : Eu N => ‖x‖⁻¹ • x) :=
    ⟨fun x hx n => ((norm_smooth hx n).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id, fun r hr x => by
      rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv]
      congr 1
      have := hr.ne'
      rw [mul_assoc, mul_comm ‖x‖⁻¹ r, ← mul_assoc, inv_mul_cancel₀ this, one_mul]⟩
  refine Eq.trans ?_ (odd_zero (γ := γ) (f := (co s : SV N S)) (g := co s') (fun _ => rfl) (fun _ => rfl) (Sm.const (1 : ℝ)) (fun _ => rfl) hun
    fun x => by rw [norm_neg, smul_neg])
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ⟪(co s : SV N S).at' w, (cu γ (co s')).at' w⟫ = 1 * ⟪(co s : SV N S).at' w, γ (‖(w : Eu N)‖⁻¹ • (w : Eu N)) ((co s' : SV N S).at' w)⟫
  rw [cu_at, sph_norm, inv_one, one_smul, one_mul]

theorem norm_E0 (hγ : IsCliff γ) (s s' : S) : ‖(co s : SV N S) + cu γ (co s')‖ ^ 2 = vol0 N * (‖s‖ ^ 2 + ‖s'‖ ^ 2) := by
  have h : ⟪cu γ (co s' : SV N S), cu γ (co s')⟫ = ⟪(co s' : SV N S), co s'⟫ := by
    have := ip_cu hγ (co s' : SV N S) (cu γ (co s'))
    rw [cu_cu hγ] at this
    exact this
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, co_cu, real_inner_comm (co s) (cu γ (co s')), co_cu, h, inner_co, inner_co,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- 定理（中・主）：u・ν_tu' に直交する χ は、E に O(t) で直交する -/
theorem almost_orth (hγ : IsCliff γ) (hb : ∑ j, b j = 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ χ : SV N S,
    (∀ s, ⟪χ, mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)⟫ = 0) →
    (∀ s, ⟪χ, mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (nuE γ (mt b t) (mt_pos b t) (Tt γ b t s))⟫ = 0) →
    ∀ e ∈ E0 γ, |⟪χ, e⟫| ≤ C * |t| * ‖χ‖ * ‖e‖ := by
  obtain ⟨c1, τ1, k1, l1, h1⟩ := near1 hγ hb
  obtain ⟨c2, τ2, k2, l2, h2⟩ := near2 hγ hb
  have hV := vol0_pos (N := N)
  have hsV : 0 < √(vol0 N) := Real.sqrt_pos.mpr hV
  refine ⟨(c1 + c2) / √(vol0 N), min τ1 τ2, by positivity, lt_min l1 l2, fun t ht χ o1 o2 e he => ?_⟩
  obtain ⟨s, s', rfl⟩ := mem_E0.mp he
  set E := ‖(co s : SV N S) + cu γ (co s')‖
  have hE := norm_E0 (N := N) hγ s s'
  have n1 : ‖s‖ ≤ E / √(vol0 N) := by
    rw [le_div_iff₀ hsV]
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [hE, mul_pow, Real.sq_sqrt hV.le]
    nlinarith [sq_nonneg ‖s'‖]
  have n2 : ‖s'‖ ≤ E / √(vol0 N) := by
    rw [le_div_iff₀ hsV]
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [hE, mul_pow, Real.sq_sqrt hV.le]
    nlinarith [sq_nonneg ‖s‖]
  have a1 := h1 t (ht.trans (min_le_left _ _)) s
  have a2 := h2 t (ht.trans (min_le_right _ _)) s'
  have e1 : ⟪χ, (co s : SV N S) + cu γ (co s')⟫ = ⟪χ, co s - mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (Tt γ b t s)⟫
      + ⟪χ, cu γ (co s') - mulF (wF (mt b t)) (wF_sm (mt_pos b t)) (nuE γ (mt b t) (mt_pos b t) (Tt γ b t s'))⟫ := by
    rw [inner_add_right, inner_sub_right, inner_sub_right, o1, o2, sub_zero, sub_zero]
  rw [e1]
  have b1 := (abs_real_inner_le_norm χ _).trans (mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left n1 (by positivity))) (norm_nonneg χ))
  have b2 := (abs_real_inner_le_norm χ _).trans (mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left n2 (by positivity))) (norm_nonneg χ))
  refine (abs_add _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

end CFT.EllipsoidSphere
