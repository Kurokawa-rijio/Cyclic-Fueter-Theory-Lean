/-
  IX.34 の 3 段目(後半):次数の足し算、次数 0 なら自明、次数 1 の例

  記号は HopfDegree.lean のとおり(`IsSq`、`Deg`)。
    * deg_cat:y の向きに g₁、g₂ の順につなぐと、次数は k₁ + k₂
    * deg_zero_null:IsSq g で Deg g 0 なら、g は S² の中で、縁と外で i のまま、連続に定数 i へ変形できる
    * gen:g = q i q⁻¹、q = (cos πx − sin πx (i cos πy + j sin πy)) e^{iπx cos πy}(0 ≤ x, y ≤ 1)は次数 1
      (正方形の外へは [0,1] への射影で延ばす。値は i)

  次数は `Deg` の意味。積分 (1/4π)∫ との一致(C² 級のとき)は HopfDegreeIntegral.lean。
-/
import CFT.Quantum.HopfDegree

namespace CFT.HopfDeg

open Quaternion Set Module

theorem em_int (k : ℤ) (a : ℝ) : em (2 * Real.pi * k + a) = em a := by
  have h1 : Real.cos (2 * Real.pi * k + a) = Real.cos a := by
    rw [show 2 * Real.pi * k + a = a + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  have h2 : Real.sin (2 * Real.pi * k + a) = Real.sin a := by
    rw [show 2 * Real.pi * k + a = a + k * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  unfold em
  rw [h1, h2]

/-- y の向きにつなぐ -/
noncomputable def cat {α : Type*} (g₁ g₂ : ℝ → ℝ → α) (x y : ℝ) : α :=
  if y ≤ 1 / 2 then g₁ x (2 * y) else g₂ x (2 * y - 1)

theorem continuous_cat {α : Type*} [TopologicalSpace α] {g₁ g₂ : ℝ → ℝ → α}
    (h₁ : Continuous fun z : ℝ × ℝ => g₁ z.1 z.2) (h₂ : Continuous fun z : ℝ × ℝ => g₂ z.1 z.2)
    (h : ∀ x, g₁ x 1 = g₂ x 0) : Continuous fun z : ℝ × ℝ => cat g₁ g₂ z.1 z.2 := by
  refine Continuous.if_le (f := fun z : ℝ × ℝ => z.2) (g := fun _ => 1 / 2)
    (h₁.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, 2 * z.2)))
    (h₂.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, 2 * z.2 - 1)))
    continuous_snd continuous_const fun z hz => ?_
  show g₁ z.1 (2 * z.2) = g₂ z.1 (2 * z.2 - 1)
  rw [show z.2 = 1 / 2 from hz]; norm_num [h]

/-- **つなぐと次数は足し算** -/
theorem deg_cat {g₁ g₂ : ℝ → ℝ → ℍ[ℝ]} {k₁ k₂ : ℤ} (h₁ : Deg g₁ k₁) (h₂ : Deg g₂ k₂) :
    Deg (cat g₁ g₂) (k₁ + k₂) := by
  obtain ⟨Q, θ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h₁
  obtain ⟨Q', θ', b1, b2, b3, b4, b5, b6, b7, b8⟩ := h₂
  refine ⟨cat Q Q', fun y => if y ≤ 1 / 2 then θ (2 * y) else 2 * Real.pi * k₁ + θ' (2 * y - 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_cat a1 b1 fun x => ?_
    rw [a5 x 1 (Or.inr (Or.inr le_rfl)), b5 x 0 (Or.inr (Or.inl le_rfl))]
  · refine Continuous.if_le (f := fun y : ℝ => y) (g := fun _ => 1 / 2)
      (a2.comp (by fun_prop : Continuous fun y : ℝ => 2 * y))
      (continuous_const.add (b2.comp (by fun_prop : Continuous fun y : ℝ => 2 * y - 1)))
      continuous_id continuous_const fun y hy => ?_
    show θ (2 * y) = 2 * Real.pi * k₁ + θ' (2 * y - 1)
    rw [show y = 1 / 2 from hy]; norm_num [a8, b7]
  · intro x y; unfold cat; split_ifs
    · exact a3 _ _
    · exact b3 _ _
  · intro x y; unfold cat; split_ifs
    · exact a4 _ _
    · exact b4 _ _
  · intro x y h; unfold cat; split_ifs with hy
    · refine a5 _ _ ?_
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
      · exfalso; linarith
    · refine b5 _ _ ?_
      rcases h with h | h | h
      · exact Or.inl h
      · exfalso; linarith
      · exact Or.inr (Or.inr (by linarith))
  · intro y; unfold cat
    show (if y ≤ 1 / 2 then Q 1 (2 * y) else Q' 1 (2 * y - 1)) = em (if y ≤ 1 / 2 then _ else _)
    split_ifs
    · exact a6 _
    · rw [em_int]; exact b6 _
  · show (if (0 : ℝ) ≤ 1 / 2 then θ (2 * 0) else _) = 0
    rw [if_pos (by norm_num), mul_zero, a7]
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else 2 * Real.pi * k₁ + θ' (2 * 1 - 1)) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, b8]; push_cast; ring

/-- q i q⁻¹ は S² の点 -/
theorem conj_sphere {q : ℍ[ℝ]} (h : ‖q‖ = 1) : IsS2 (q * qi * q⁻¹) := by
  have h0 : q ≠ 0 := by rintro rfl; rw [norm_zero] at h; exact zero_ne_one h
  unfold IsS2
  calc q * qi * q⁻¹ * (q * qi * q⁻¹) = q * qi * (q⁻¹ * q) * qi * q⁻¹ := by simp only [mul_assoc]
    _ = q * (qi * qi) * q⁻¹ := by rw [inv_mul_cancel₀ h0]; simp only [mul_assoc, mul_one, one_mul]
    _ = -1 := by
      rw [show qi * qi = -1 from qi_sphere, mul_neg, mul_one, neg_mul, mul_inv_cancel₀ h0]

theorem ne_zero_of_norm {q : ℍ[ℝ]} (h : ‖q‖ = 1) : q ≠ 0 := by
  rintro rfl; rw [norm_zero] at h; exact zero_ne_one h

/-- **次数 0 なら、縁を止めて定数 i に変形できる** -/
theorem deg_zero_null {g : ℝ → ℝ → ℍ[ℝ]} (hg : IsSq g) (h : Deg g 0) :
    ∃ K : ℝ → ℝ → ℝ → ℍ[ℝ], Continuous (fun w : ℝ × ℝ × ℝ => K w.1 w.2.1 w.2.2)
      ∧ (∀ s x y, IsS2 (K s x y)) ∧ (∀ s x y, Out x y → K s x y = qi)
      ∧ (∀ x y, K 0 x y = g x y) ∧ ∀ x y, K 1 x y = qi := by
  obtain ⟨Q, θ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  let q : ℝ × ℝ → ℍ[ℝ] := fun z => Q (pj z.1) (pj z.2) * em (-((pj z.1 : ℝ) * θ (pj z.2)))
  have hp := continuous_pj
  have hq : Continuous q := by
    refine (a1.comp (by fun_prop : Continuous fun z : ℝ × ℝ => ((pj z.1 : ℝ), (pj z.2 : ℝ)))).mul
      (continuous_em.comp ?_)
    have : Continuous fun z : ℝ × ℝ => θ (pj z.2) := a2.comp (by fun_prop)
    fun_prop
  have hqn : ∀ z, ‖q z‖ = 1 := fun z => by
    show ‖Q _ _ * em _‖ = 1
    rw [norm_mul, a3, em_norm, one_mul]
  have hqo : ∀ x y, Out x y → q (x, y) = 1 := by
    intro x y h
    show Q (pj x) (pj y) * em (-((pj x : ℝ) * θ (pj y))) = 1
    rcases h with h | h | h | h
    · rw [pj_le h, a5 _ _ (Or.inl le_rfl), zero_mul, neg_zero, em_zero, one_mul]
    · rw [pj_ge h, a6, one_mul, ← em_add, add_neg_cancel, em_zero]
    · rw [pj_le h, a5 _ _ (Or.inr (Or.inl le_rfl)), a7, mul_zero, neg_zero, em_zero, one_mul]
    · rw [pj_ge h, a5 _ _ (Or.inr (Or.inr le_rfl)), a8]
      simp [em_zero]
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := null_rel (E := ℝ × ℝ) (by simp) hq hqn
  refine ⟨fun s x y => H (s, (x, y)) * qi * (H (s, (x, y)))⁻¹, ?_, fun s x y => conj_sphere (h2 _),
    fun s x y ho => ?_, fun x y => ?_, fun x y => ?_⟩
  · have h6 : Continuous fun w : ℝ × ℝ × ℝ => H (w.1, (w.2.1, w.2.2)) := h1.comp (by fun_prop)
    exact (h6.mul continuous_const).mul (h6.inv₀ fun w => ne_zero_of_norm (h2 _))
  · show H (s, (x, y)) * qi * (H (s, (x, y)))⁻¹ = qi
    rw [h5 _ (hqo x y ho), one_mul, inv_one, mul_one]
  · show H (0, (x, y)) * qi * (H (0, (x, y)))⁻¹ = g x y
    rw [h3]
    have h7 : q (x, y) * qi = g x y * q (x, y) := by
      show Q (pj x) (pj y) * em _ * qi = g x y * (Q (pj x) (pj y) * em _)
      rw [mul_assoc, em_comm, ← mul_assoc, a4, sq_pj hg.out, mul_assoc]
    rw [h7, mul_assoc, mul_inv_cancel₀ (ne_zero_of_norm (hqn _)), mul_one]
  · show H (1, (x, y)) * qi * (H (1, (x, y)))⁻¹ = qi
    rw [h4, one_mul, inv_one, mul_one]

/-! ### 次数 1 の例 -/

/-- 四元数の j -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- 回転 cos πx − sin πx (i cos πy + j sin πy) -/
noncomputable def gp (x y : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos (Real.pi * x), -(Real.sin (Real.pi * x) * Real.cos (Real.pi * y)),
    -(Real.sin (Real.pi * x) * Real.sin (Real.pi * y)), 0⟩

/-- q = (cos πx − sin πx (i cos πy + j sin πy)) e^{iπx cos πy} -/
noncomputable def gq (x y : ℝ) : ℍ[ℝ] :=
  gp (pj x) (pj y) * em (-(Real.pi * pj x * Real.cos (Real.pi * pj y)))

/-- 次数 1 の正方形 -/
noncomputable def gen (x y : ℝ) : ℍ[ℝ] := gq x y * qi * (gq x y)⁻¹

theorem gp_norm (x y : ℝ) : ‖gp x y‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (gp x y)
  have h2 : Quaternion.normSq (gp x y) = 1 := by
    rw [Quaternion.normSq_def']
    simp only [gp]
    linear_combination Real.sin_sq_add_cos_sq (Real.pi * x)
      + Real.sin (Real.pi * x) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * y)
  rw [h2] at h
  nlinarith [norm_nonneg (gp x y)]

theorem continuous_gp : Continuous fun z : ℝ × ℝ => gp z.1 z.2 := by
  have h : (fun z : ℝ × ℝ => gp z.1 z.2) = fun z => Real.cos (Real.pi * z.1) • (1 : ℍ[ℝ])
      + (-(Real.sin (Real.pi * z.1) * Real.cos (Real.pi * z.2))) • qi
      + (-(Real.sin (Real.pi * z.1) * Real.sin (Real.pi * z.2))) • qj := by
    funext z; unfold gp qi qj; ext <;> simp
  rw [h]
  fun_prop

theorem gq_norm (x y : ℝ) : ‖gq x y‖ = 1 := by rw [gq, norm_mul, gp_norm, em_norm, one_mul]

theorem continuous_gq : Continuous fun z : ℝ × ℝ => gq z.1 z.2 := by
  have hp := continuous_pj
  refine (continuous_gp.comp (by fun_prop : Continuous fun z : ℝ × ℝ =>
    ((pj z.1 : ℝ), (pj z.2 : ℝ)))).mul (continuous_em.comp ?_)
  fun_prop

theorem gq_side {x y : ℝ} (h : x ≤ 0 ∨ y ≤ 0 ∨ 1 ≤ y) : gq x y = 1 := by
  rcases h with h | h | h
  · have e : gp 0 (pj y) = 1 := by unfold gp; ext <;> simp
    rw [gq, pj_le h, e]; simp [em_zero]
  · have e : gp (pj x) 0 = em (Real.pi * pj x) := by unfold gp em; ext <;> simp
    rw [gq, pj_le h, e, ← em_add]; simp [em_zero]
  · have e : gp (pj x) 1 = em (-(Real.pi * pj x)) := by unfold gp em; ext <;> simp
    rw [gq, pj_ge h, e, ← em_add]; simp [em_zero]

theorem gq_end {x : ℝ} (hx : 1 ≤ x) (y : ℝ) :
    gq x y = em (Real.pi * (1 - Real.cos (Real.pi * pj y))) := by
  have e : gp 1 (pj y) = em Real.pi := by unfold gp em; ext <;> simp
  rw [gq, pj_ge hx, e, ← em_add]
  congr 1; ring

/-- 例は正方形の条件をみたす -/
theorem gen_isSq : IsSq gen where
  cont := (continuous_gq.mul continuous_const).mul
    (continuous_gq.inv₀ fun _ => ne_zero_of_norm (gq_norm _ _))
  sph x y := conj_sphere (gq_norm x y)
  out x y h := by
    have hc : gq x y * qi = qi * gq x y := by
      rcases h with h | h | h
      · rw [gq_side (Or.inl h), one_mul, mul_one]
      · rw [gq_end h]; exact em_comm _
      · rw [gq_side (Or.inr h), one_mul, mul_one]
    show gq x y * qi * (gq x y)⁻¹ = qi
    rw [hc, mul_assoc, mul_inv_cancel₀ (ne_zero_of_norm (gq_norm _ _)), mul_one]

/-- **例の次数は 1** -/
theorem gen_deg : Deg gen 1 := by
  have hp := continuous_pj
  refine ⟨gq, fun y => Real.pi * (1 - Real.cos (Real.pi * pj y)), continuous_gq, by fun_prop,
    gq_norm, fun x y => ?_, fun x y h => gq_side h, fun y => gq_end le_rfl y, ?_, ?_⟩
  · show gq x y * qi = gq x y * qi * (gq x y)⁻¹ * gq x y
    rw [mul_assoc, inv_mul_cancel₀ (ne_zero_of_norm (gq_norm _ _)), mul_one]
  · show Real.pi * (1 - Real.cos (Real.pi * pj 0)) = 0
    rw [pj_le le_rfl]; simp
  · show Real.pi * (1 - Real.cos (Real.pi * pj 1)) = _
    rw [pj_ge le_rfl]; simp; ring

end CFT.HopfDeg -- IX.34
