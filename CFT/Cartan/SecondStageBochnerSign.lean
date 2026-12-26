/-
  II.5 の段 1 の系：Bochner の恒等式 B = 0 から S(λ) ≤ 0（(α, β, γ, η) ≠ 0 なら < 0）。

  * `schur_nonpos`・`schur_neg`：λ が相異なり B = 0 なら S(λ) ≤ 0、(α, β, γ, η) ≠ 0 なら S(λ) < 0。
  * `schur_pos`：λ が相異なり 0 以上なら S(λ) > 0（Schur の不等式）。
  * `c2_not_nonneg`：C2 枠では、どの点でも Ricci の固有値の少なくとも一つは負。
    ここで「点」は環準同型 φ : R →+* ℝ のこと。
  断り：実の点 φ をもつ C2 枠が存在することは示していない（あるかどうかは、ここでは未解決）。
  実の例がなければ `c2_not_nonneg` は空虚に成り立つ。Ricci の符号は、丸い S³ で正になる約束。
-/
import CFT.Cartan.SecondStageJet
import CFT.Cartan.BjVanishesOnC2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CFT.Cartan.Jet

/-- 二次形式の係数は正 -/
theorem coef_pos {x y s : ℝ} (hx : x ≠ 0) (hs : s = 1 ∨ s = -1) : 0 < 2 * x ^ 2 + s * (x * y) + 2 * y ^ 2 := by
  have h : 0 < x ^ 2 := by positivity
  rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg y]

/-- B = Σ (正の係数)·(平方) + S(λ) -/
theorem Bj_pos_form {l0 l1 l2 : ℝ} (h01 : l0 ≠ l1) (h02 : l0 ≠ l2) (h12 : l1 ≠ l2) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ ∀ al be ga et : ℝ,
      Bj l0 l1 l2 al be ga et = a * al ^ 2 + b * be ^ 2 + c * ga ^ 2 + d * et ^ 2 + schur l0 l1 l2 := by
  have p := sub_ne_zero.mpr h01
  have q := sub_ne_zero.mpr h02
  have r := sub_ne_zero.mpr h12
  have p2 : 0 < (l0 - l1) ^ 2 := by positivity
  have q2 : 0 < (l0 - l2) ^ 2 := by positivity
  have r2 : 0 < (l1 - l2) ^ 2 := by positivity
  refine ⟨_, _, _, _, mul_pos (mul_pos (mul_pos two_pos p2) q2) (coef_pos (y := l0 - l2) p (Or.inr rfl)),
    mul_pos (mul_pos (mul_pos two_pos p2) r2) (coef_pos (y := l1 - l2) p (Or.inl rfl)),
    mul_pos (mul_pos (mul_pos two_pos q2) r2) (coef_pos (y := l1 - l2) q (Or.inr rfl)),
    mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) p2) q2) r2, fun al be ga et => ?_⟩
  rw [Bj_quad]
  ring

/-- 種類：定理。λ が相異なり B = 0 なら S(λ) ≤ 0 -/
theorem schur_nonpos {l0 l1 l2 al be ga et : ℝ} (h01 : l0 ≠ l1) (h02 : l0 ≠ l2) (h12 : l1 ≠ l2)
    (hB : Bj l0 l1 l2 al be ga et = 0) : schur l0 l1 l2 ≤ 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, e⟩ := Bj_pos_form h01 h02 h12
  rw [e] at hB
  have := mul_nonneg ha.le (sq_nonneg al)
  have := mul_nonneg hb.le (sq_nonneg be)
  have := mul_nonneg hc.le (sq_nonneg ga)
  have := mul_nonneg hd.le (sq_nonneg et)
  linarith

/-- 種類：定理。さらに (α, β, γ, η) ≠ 0 なら S(λ) < 0 -/
theorem schur_neg {l0 l1 l2 al be ga et : ℝ} (h01 : l0 ≠ l1) (h02 : l0 ≠ l2) (h12 : l1 ≠ l2)
    (hB : Bj l0 l1 l2 al be ga et = 0) (nz : al ≠ 0 ∨ be ≠ 0 ∨ ga ≠ 0 ∨ et ≠ 0) : schur l0 l1 l2 < 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, e⟩ := Bj_pos_form h01 h02 h12
  rw [e] at hB
  have h1 := mul_nonneg ha.le (sq_nonneg al)
  have h2 := mul_nonneg hb.le (sq_nonneg be)
  have h3 := mul_nonneg hc.le (sq_nonneg ga)
  have h4 := mul_nonneg hd.le (sq_nonneg et)
  rcases nz with h | h | h | h
  · have := mul_pos ha (sq_pos_of_ne_zero h)
    linarith
  · have := mul_pos hb (sq_pos_of_ne_zero h)
    linarith
  · have := mul_pos hc (sq_pos_of_ne_zero h)
    linarith
  · have := mul_pos hd (sq_pos_of_ne_zero h)
    linarith

theorem schur_pos_ord {x y z : ℝ} (hz : 0 ≤ z) (h1 : z < y) (h2 : y < x) : 0 < schur x y z := by
  have e : schur x y z = (x - y) ^ 2 * (x + y - z) + z * ((x - z) * (y - z)) := by
    unfold schur
    ring
  rw [e]
  have a : 0 < (x - y) ^ 2 := by
    have := sub_pos.mpr h2
    positivity
  have b := mul_pos a (by linarith : 0 < x + y - z)
  have c := mul_nonneg hz (mul_nonneg (by linarith : 0 ≤ x - z) (by linarith : 0 ≤ y - z))
  linarith

/-- 種類：定理（Schur の不等式）。相異なる 0 以上の数で S > 0 -/
theorem schur_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : 0 < schur x y z := by
  have s1 : ∀ a b c : ℝ, schur a b c = schur b a c := fun a b c => by
    unfold schur
    ring
  have s2 : ∀ a b c : ℝ, schur a b c = schur a c b := fun a b c => by
    unfold schur
    ring
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;> rcases lt_or_gt_of_ne h3 with c | c
  · rw [s2, s1, s2]
    exact schur_pos_ord hx a c
  · rw [s1, s2]
    exact schur_pos_ord hx b c
  · exact absurd (a.trans c) (not_lt.mpr (le_of_lt b))
  · rw [s1]
    exact schur_pos_ord hz b a
  · rw [s2, s1]
    exact schur_pos_ord hy a b
  · exact absurd (c.trans a) (not_lt.mpr (le_of_lt b))
  · rw [s2]
    exact schur_pos_ord hy c b
  · exact schur_pos_ord hz c a

section Frame

variable {R : Type*} [CommRing R] [Algebra ℚ R] {F : Frame R} {lam : Fin 3 → R}

/-- 点での値（環準同型 φ）でも B = 0 -/
theorem Bj_point {K : Type*} [CommRing K] [Algebra ℚ K] (H : C2 F lam) (φ : R →+* K) :
    Bj (φ (lam 0)) (φ (lam 1)) (φ (lam 2)) (φ (alpha F lam)) (φ (beta F lam)) (φ (gamma F lam)) (φ (eta F lam)) = 0 := by
  have h := congrArg φ H.Bj_frame
  rw [Bj_quad] at h ⊢
  simpa only [schur, map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat] using h

/-- 種類：定理。C2 枠では、どの点（環準同型 φ : R →+* ℝ）でも Ricci の固有値の少なくとも一つは負。
実の点をもつ C2 枠の存在は、仮定にも結論にも含まない -/
theorem c2_not_nonneg (H : C2 F lam) (φ : R →+* ℝ) : ∃ j, φ (lam j) < 0 := by
  by_contra k
  push_neg at k
  have ne : ∀ {a b : R}, IsUnit (a - b) → φ a ≠ φ b := fun {a b} u e => by
    have := (u.map φ).ne_zero
    rw [map_sub, e, sub_self] at this
    exact this rfl
  have a := schur_nonpos (ne H.u01) (ne H.u02) (ne H.u12) (Bj_point H φ)
  have b := schur_pos (k 0) (k 1) (k 2) (ne H.u01) (ne H.u02) (ne H.u12)
  linarith

end Frame

end CFT.Cartan.Jet
