/-
  丸い球面はすべての方向の計量の変分について停留点である（X.10-B）。

  作用の密度 (R − 2Λ)√det g、2Λ = (n−1)(n−2) について
  * 丸い球面の (g, ∂g, ∂∂g) は (δ, 0, −δδ)（`jet_round`）、R = n(n−1)、R_ab = (n−1)δ_ab（`jRic_round`）、
    したがって R_ab − ½R δ_ab + Λδ_ab = 0（`einstein_round`）
  * 変分 (k, D, H) の方向の微分は Σ(∂_a∂_b k_ab − ∂_a∂_a k_bb) − (n−1)Σk_aa（`fderiv_Fdens_round`）
  * これは球面の上のベクトル場の発散と Δ_S(tr k) の差で（`first_variation_eq_div`）、積分は 0
    （`round_stationary`、任意の C² の対称な双線形形式の場 K）
-/
import CFT.Unification.SphereFrameInvariance
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace CFT.SphereVar -- 丸い球面の停留性（X.10-B）。監査ずみの組。

open Finset Filter Topology

section algebra

variable {n : ℕ}

/-- Kronecker の記号（定義） -/
def kd (a b : Fin n) : ℝ := if a = b then 1 else 0

/-- 補題（軽）：対称 -/
theorem kd_comm (a b : Fin n) : kd a b = kd b a := by
  unfold kd
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

/-- 補題（軽）：縮約 -/
theorem sum_kd_left (a : Fin n) (f : Fin n → ℝ) : ∑ b, kd a b * f b = f a := by
  unfold kd
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ a)]

/-- 補題（軽）：縮約 -/
theorem sum_kd_right (a : Fin n) (f : Fin n → ℝ) : ∑ b, f b * kd a b = f a := by
  rw [← sum_kd_left a f]
  exact sum_congr rfl fun b _ => mul_comm _ _

/-- 補題（軽）：縮約 -/
theorem sum_kd_left' (a : Fin n) (f : Fin n → ℝ) : ∑ b, kd b a * f b = f a := by
  rw [← sum_kd_left a f]
  exact sum_congr rfl fun b _ => by rw [kd_comm]

/-- 補題（軽）：対角の値 -/
theorem kd_self (a : Fin n) : kd a a = 1 := if_pos rfl

/-- 補題（軽）：定数の和 -/
theorem sum_const_fin (c : ℝ) : ∑ _a : Fin n, c = n * c := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- 丸い球面の ∂∂g の値 −δ_xc δ_ab（定義、`jet_round`） -/
def H0 (x c a b : Fin n) : ℝ := -(kd x c * kd a b)

/-- 補題（軽）：1 の逆行列 -/
theorem mInv_kd : mInv (kd : Fin n → Fin n → ℝ) = kd := by
  funext a b
  have h : (Matrix.of (kd : Fin n → Fin n → ℝ)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  unfold mInv
  rw [h, inv_one, Matrix.one_apply]
  rfl

/-- 補題（軽）：1 の行列式 -/
theorem mDet_kd : mDet (kd : Fin n → Fin n → ℝ) = 1 := by
  have h : (Matrix.of (kd : Fin n → Fin n → ℝ)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  unfold mDet
  rw [h, Matrix.det_one]

/-- 補題（軽）：∂g = 0 のときの Christoffel 記号 -/
theorem chr1_zero (a b c : Fin n) : chr1 (fun _ _ _ => (0 : ℝ)) a b c = 0 := by
  unfold chr1
  ring

/-- 補題（軽）：丸い球面の ∂Γ -/
theorem chr1_H0 (x f b d : Fin n) :
    chr1 (H0 x) f b d = -(kd x b * kd f d + kd x d * kd f b - kd x f * kd b d) / 2 := by
  unfold chr1 H0
  ring

/-- 補題（中）：∂g = 0 のときの Ricci テンソル -/
theorem jRic_zeroD (I : Fin n → Fin n → ℝ) (H : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) :
    jRic I (fun _ _ _ => (0 : ℝ)) H b d = ∑ a, ∑ f, I a f * (chr1 (H a) f b d - chr1 (H d) f b a) := by
  have h1 : ∀ a b c, jG I (fun _ _ _ => (0 : ℝ)) a b c = 0 := fun a b c => by
    unfold jG
    exact sum_eq_zero fun f _ => by rw [chr1_zero, mul_zero]
  have h2 : ∀ x a b d, jdG I (fun _ _ _ => (0 : ℝ)) H x a b d = ∑ f, I a f * chr1 (H x) f b d := fun x a b d => by
    unfold jdG
    exact sum_congr rfl fun f _ => by rw [chr1_zero, mul_zero, zero_add]
  unfold jRic
  refine sum_congr rfl fun a _ => ?_
  simp only [h1, h2, mul_zero, sub_zero, sum_const_zero, add_zero]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun f _ => by ring

/-- 定理（中）：丸い球面の Ricci テンソルは (n − 1)g -/
theorem jRic_round (b d : Fin n) : jRic kd (fun _ _ _ => (0 : ℝ)) H0 b d = ((n : ℝ) - 1) * kd b d := by
  rw [jRic_zeroD]
  have h : ∀ a, ∑ f, kd a f * (chr1 (H0 a) f b d - chr1 (H0 d) f b a)
      = kd b d - kd a b * kd a d := by
    intro a
    rw [sum_kd_left, chr1_H0, chr1_H0, kd_self, kd_comm d b, kd_comm d a, kd_comm b a]
    ring
  rw [sum_congr rfl fun a _ => h a, sum_sub_distrib, sum_const_fin, sum_kd_left', kd_comm b d]
  ring

/-- 補題（軽）：トレース Σδ_aa = n -/
theorem sum_kd_self : ∑ a : Fin n, kd a a = n := by
  simp only [kd_self]
  rw [sum_const_fin, mul_one]

/-- 定理（中）：丸い球面のスカラー曲率は n(n − 1) -/
theorem jScal_round : jScal (kd : Fin n → Fin n → ℝ) (fun _ _ _ => (0 : ℝ)) H0 = (n : ℝ) * ((n : ℝ) - 1) := by
  unfold jScal
  simp only [jRic_round]
  have h : ∀ b : Fin n, ∑ d, kd b d * (((n : ℝ) - 1) * kd b d) = (n : ℝ) - 1 := fun b => by
    rw [sum_kd_left, kd_self, mul_one]
  rw [sum_congr rfl fun b _ => h b, sum_const_fin]

/-- 定理（中）：Einstein の式 R_ab − ½R g_ab + Λ g_ab = 0、2Λ = (n−1)(n−2) -/
theorem einstein_round (b d : Fin n) :
    jRic kd (fun _ _ _ => (0 : ℝ)) H0 b d - jScal (kd : Fin n → Fin n → ℝ) (fun _ _ _ => (0 : ℝ)) H0 / 2 * kd b d
      + ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * kd b d = 0 := by
  rw [jRic_round, jScal_round]
  ring

/-- 補題（中）：det(1 + tA) の t = 0 での微分は tr A -/
theorem hasDerivAt_mDet_kd (k : Fin n → Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => mDet fun a b => kd a b + t * k a b) (∑ a, k a a) 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t : ℝ,
      mDet (fun a b => kd a b + t * k a b) = 1 + (∑ a, k a a) * t + p.eval t * t ^ 2 := by
    refine ⟨(Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (Matrix.of k).map Polynomial.C)).divX.divX, fun t => ?_⟩
    have h := Matrix.det_one_add_smul t (Matrix.of k)
    have h1 : (Matrix.of fun a b => kd a b + t * k a b) = 1 + t • Matrix.of k := by
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rfl
    unfold mDet
    rw [h1, h]
    rfl
  have h2 : (fun t : ℝ => mDet fun a b => kd a b + t * k a b)
      = fun t => 1 + (∑ a, k a a) * t + p.eval t * t ^ 2 := funext hp
  rw [h2]
  have h3 := (((hasDerivAt_id (0 : ℝ)).const_mul (∑ a, k a a)).const_add 1).add
    ((p.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℝ)).pow 2))
  refine h3.congr_deriv ?_
  simp

/-- 補題（重、計算）：変分の式の縮約 -/
theorem first_variation_sum (k : Fin n → Fin n → ℝ) {H : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hH : ∀ x c a b, H x c a b = H x c b a) :
    ∑ b, ∑ d, (-k b d * (((n : ℝ) - 1) * kd b d)
        + kd b d * ∑ a, ∑ f, (-k a f * (chr1 (H0 a) f b d - chr1 (H0 d) f b a)
          + kd a f * (chr1 (H a) f b d - chr1 (H d) f b a)))
      = ∑ a, ∑ b, (H a b a b - H a a b b) - 2 * ((n : ℝ) - 1) * ∑ a, k a a := by
  have h1 : ∀ b, ∑ d, (-k b d * (((n : ℝ) - 1) * kd b d)
        + kd b d * ∑ a, ∑ f, (-k a f * (chr1 (H0 a) f b d - chr1 (H0 d) f b a)
          + kd a f * (chr1 (H a) f b d - chr1 (H d) f b a)))
      = -((n : ℝ) - 1) * k b b + ∑ a, (∑ f, -k a f * (kd a f - kd a b * kd f b)
          + (H a b a b - H a a b b / 2 - H b b a a / 2 - H b a a b / 2 + H b a b a / 2)) := by
    intro b
    rw [sum_add_distrib, sum_kd_left]
    congr 1
    · have : ∀ d, -k b d * (((n : ℝ) - 1) * kd b d) = -((n : ℝ) - 1) * k b d * kd b d := fun d => by ring
      rw [sum_congr rfl fun d _ => this d, sum_kd_right]
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_add_distrib, sum_kd_left]
      congr 1
      · refine sum_congr rfl fun f _ => ?_
        rw [chr1_H0, chr1_H0, kd_self, kd_comm b a, kd_comm b f, kd_comm f a]
        ring
      · unfold chr1
        ring
  rw [sum_congr rfl fun b _ => h1 b, sum_add_distrib, ← mul_sum]
  have h2 : ∀ b, ∑ a, (∑ f, -k a f * (kd a f - kd a b * kd f b)
        + (H a b a b - H a a b b / 2 - H b b a a / 2 - H b a a b / 2 + H b a b a / 2))
      = -(∑ a, k a a) + k b b + ∑ a, (H a b a b - H a a b b / 2 - H b b a a / 2) := by
    intro b
    rw [sum_add_distrib]
    congr 1
    · have h3 : ∀ a, ∑ f, -k a f * (kd a f - kd a b * kd f b) = -k a a + kd a b * k a b := by
        intro a
        have h4 : ∀ f, -k a f * (kd a f - kd a b * kd f b) = -k a f * kd a f + kd b f * (kd a b * k a f) := fun f => by
          rw [kd_comm f b]
          ring
        rw [sum_congr rfl fun f _ => h4 f, sum_add_distrib, sum_kd_left]
        congr 1
        exact sum_kd_right a fun f => -k a f
      rw [sum_congr rfl fun a _ => h3 a, sum_add_distrib, sum_kd_left' b fun a => k a b, sum_neg_distrib]
    · refine sum_congr rfl fun a _ => ?_
      rw [hH b a a b]
      ring
  rw [sum_congr rfl fun b _ => h2 b, sum_add_distrib, sum_add_distrib, sum_const_fin]
  have h5 : ∑ b, ∑ a, (H a b a b - H a a b b / 2 - H b b a a / 2) = ∑ a, ∑ b, (H a b a b - H a a b b) := by
    simp only [sum_sub_distrib]
    have h6 : ∑ b, ∑ a, H a b a b = ∑ a, ∑ b, H a b a b := sum_comm
    have h7 : ∑ b, ∑ a, H a a b b / 2 = ∑ a, ∑ b, H a a b b / 2 := sum_comm
    have h8 : ∑ a, ∑ b, H a a b b = ∑ a, ∑ b, H a a b b / 2 + ∑ a, ∑ b, H a a b b / 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [h6, h7, h8]
    ring
  rw [h5]
  ring

/-- 丸い球面の (g, ∂g, ∂∂g)（定義、`jet_round`） -/
def j0 (n : ℕ) : JetE n := (kd, fun _ _ _ => 0, H0)

/-- 定理（重）：作用の密度の、丸い球面での一次の変分 -/
theorem fderiv_Fdens_round (k : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    {H : Fin n → Fin n → Fin n → Fin n → ℝ} (hH : ∀ x c a b, H x c a b = H x c b a) :
    fderiv ℝ (Fdens (n := n) (((n : ℝ) - 1) * ((n : ℝ) - 2))) (j0 n) (k, D, H)
      = ∑ a, ∑ b, (H a b a b - H a a b b) - ((n : ℝ) - 1) * ∑ a, k a a := by
  set c0 := ((n : ℝ) - 1) * ((n : ℝ) - 2) with hc0
  have hpos : 0 < mDet (j0 n).1 := by
    show 0 < mDet (kd : Fin n → Fin n → ℝ)
    rw [mDet_kd]
    exact one_pos
  have hl : HasDerivAt (fun t : ℝ => j0 n + t • ((k, D, H) : JetE n)) (k, D, H) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((k, D, H) : JetE n)).const_add (j0 n)
    rwa [one_smul] at h
  have hf : HasFDerivAt (Fdens (n := n) c0) (fderiv ℝ (Fdens (n := n) c0) (j0 n))
      (j0 n + (0 : ℝ) • ((k, D, H) : JetE n)) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_Fdens (m := 1) c0 hpos).differentiableAt le_rfl).hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt (l := Fdens (n := n) c0) (0 : ℝ) hf hl
  -- 直接の計算
  let M : ℝ → Fin n → Fin n → ℝ := fun t a b => kd a b + t * k a b
  let Dt : ℝ → Fin n → Fin n → Fin n → ℝ := fun t x a b => t * D x a b
  let Ht : ℝ → Fin n → Fin n → Fin n → Fin n → ℝ := fun t y x a b => H0 y x a b + t * H y x a b
  have hj : ∀ t : ℝ, j0 n + t • ((k, D, H) : JetE n) = (M t, Dt t, Ht t) := by
    intro t
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · funext x a b
      show (0 : ℝ) + t * D x a b = t * D x a b
      rw [zero_add]
    · rfl
  have hM0 : M 0 = kd := by
    funext a b
    show kd a b + 0 * k a b = kd a b
    ring
  have hD0 : Dt 0 = fun _ _ _ => 0 := by
    funext x a b
    show 0 * D x a b = 0
    ring
  have hH0 : Ht 0 = H0 := by
    funext y x a b
    show H0 y x a b + 0 * H y x a b = H0 y x a b
    ring
  have lin : ∀ p q : ℝ, HasDerivAt (fun t : ℝ => p + t * q) q 0 := fun p q => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
  have dI : ∀ a b, HasDerivAt (fun t => mInv (M t) a b) (-k a b) 0 := by
    intro a b
    have h := hasDerivAt_mInv (M := M) (M' := k) (s := 0) (fun a b => lin _ _) (by rw [hM0, mDet_kd]; exact one_ne_zero) a b
    refine h.congr_deriv ?_
    rw [hM0, mInv_kd]
    congr 1
    have h2 : ∀ p, ∑ q, kd a p * k p q * kd q b = kd a p * k p b := fun p => by
      rw [sum_congr rfl fun q _ => mul_comm (kd a p * k p q) (kd q b), sum_kd_left' b fun q => kd a p * k p q]
    rw [sum_congr rfl fun p _ => h2 p, sum_kd_left a fun p => k p b]
  have dC : ∀ a b d, HasDerivAt (fun t => chr1 (Dt t) a b d) (chr1 D a b d) 0 := by
    intro a b d
    have h : (fun t => chr1 (Dt t) a b d) = fun t => 0 + t * chr1 D a b d := by
      funext t
      show (t * D b a d + t * D d a b - t * D a b d) / 2 = _
      unfold chr1
      ring
    rw [h]
    exact lin _ _
  have dC' : ∀ x a b d, HasDerivAt (fun t => chr1 (Ht t x) a b d) (chr1 (H x) a b d) 0 := by
    intro x a b d
    have h : (fun t => chr1 (Ht t x) a b d) = fun t => chr1 (H0 x) a b d + t * chr1 (H x) a b d := by
      funext t
      show ((H0 x b a d + t * H x b a d) + (H0 x d a b + t * H x d a b) - (H0 x a b d + t * H x a b d)) / 2 = _
      unfold chr1
      ring
    rw [h]
    exact lin _ _
  have dG : ∀ a b d, HasDerivAt (fun t => jG (mInv (M t)) (Dt t) a b d) (jG kd D a b d) 0 := by
    intro a b d
    have h : HasDerivAt (fun t => jG (mInv (M t)) (Dt t) a b d)
        (∑ f, (-k a f * chr1 (Dt 0) f b d + mInv (M 0) a f * chr1 D f b d)) 0 :=
      HasDerivAt.sum fun f _ => (dI a f).mul (dC f b d)
    refine h.congr_deriv ?_
    rw [hM0, mInv_kd, hD0]
    exact sum_congr rfl fun f _ => by rw [chr1_zero, mul_zero, zero_add]
  have G0 : ∀ a b d, jG (mInv (M 0)) (Dt 0) a b d = 0 := by
    intro a b d
    rw [hD0]
    exact sum_eq_zero fun f _ => by rw [chr1_zero, mul_zero]
  have ddI : ∀ x a b, ∃ y, HasDerivAt (fun t => jdI (mInv (M t)) (Dt t) x a b) y 0 := by
    intro x a b
    have h : HasDerivAt (fun t => ∑ p, ∑ q, mInv (M t) a p * Dt t x p q * mInv (M t) q b) _ 0 :=
      HasDerivAt.sum fun p _ => HasDerivAt.sum fun q _ =>
        ((dI a p).mul (show HasDerivAt (fun t => Dt t x p q) (D x p q) 0 by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (D x p q))).mul (dI q b)
    exact ⟨_, h.neg⟩
  have ddG : ∀ x a b d, HasDerivAt (fun t => jdG (mInv (M t)) (Dt t) (Ht t) x a b d)
      (∑ f, (-k a f * chr1 (H0 x) f b d + kd a f * chr1 (H x) f b d)) 0 := by
    intro x a b d
    refine HasDerivAt.sum fun f _ => ?_
    obtain ⟨y, hy⟩ := ddI x a f
    have h := (hy.mul (dC f b d)).add ((dI a f).mul (dC' x f b d))
    refine h.congr_deriv ?_
    have z : jdI (mInv (M 0)) (Dt 0) x a f = 0 := by
      rw [hD0]
      unfold jdI
      simp
    rw [z, hM0, hD0, hH0, mInv_kd, chr1_zero]
    ring
  have dR : ∀ b d, HasDerivAt (fun t => jRic (mInv (M t)) (Dt t) (Ht t) b d)
      (∑ a, ∑ f, (-k a f * (chr1 (H0 a) f b d - chr1 (H0 d) f b a)
        + kd a f * (chr1 (H a) f b d - chr1 (H d) f b a))) 0 := by
    intro b d
    refine HasDerivAt.sum fun a _ => ?_
    have h3 : HasDerivAt (fun t => ∑ f, (jG (mInv (M t)) (Dt t) a a f * jG (mInv (M t)) (Dt t) f b d
        - jG (mInv (M t)) (Dt t) a d f * jG (mInv (M t)) (Dt t) f b a)) (∑ _f : Fin n, (0 : ℝ)) 0 := by
      refine HasDerivAt.sum fun f _ => ?_
      refine (((dG a a f).mul (dG f b d)).sub ((dG a d f).mul (dG f b a))).congr_deriv ?_
      rw [G0, G0, G0, G0]
      ring
    refine (((ddG a a b d).sub (ddG d a b a)).add h3).congr_deriv ?_
    rw [sum_const_zero, add_zero, ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => by ring
  have dS : HasDerivAt (fun t => jScal (mInv (M t)) (Dt t) (Ht t))
      (∑ a, ∑ b, (H a b a b - H a a b b) - 2 * ((n : ℝ) - 1) * ∑ a, k a a) 0 := by
    have h : HasDerivAt (fun t => jScal (mInv (M t)) (Dt t) (Ht t))
        (∑ b, ∑ d, (-k b d * jRic (mInv (M 0)) (Dt 0) (Ht 0) b d
          + mInv (M 0) b d * ∑ a, ∑ f, (-k a f * (chr1 (H0 a) f b d - chr1 (H0 d) f b a)
            + kd a f * (chr1 (H a) f b d - chr1 (H d) f b a)))) 0 :=
      HasDerivAt.sum fun b _ => HasDerivAt.sum fun d _ => (dI b d).mul (dR b d)
    refine h.congr_deriv ?_
    rw [hM0, hD0, hH0, mInv_kd]
    simp only [jRic_round]
    exact first_variation_sum k hH
  have hdet := hasDerivAt_mDet_kd k
  have hsq : HasDerivAt (fun t => Real.sqrt (mDet (M t))) ((∑ a, k a a) / 2) 0 := by
    have h := HasDerivAt.sqrt (f := fun t => mDet (M t)) hdet (by
      show mDet (M 0) ≠ 0
      rw [hM0, mDet_kd]
      exact one_ne_zero)
    refine h.congr_deriv ?_
    show (∑ a, k a a) / (2 * Real.sqrt (mDet (M 0))) = _
    rw [hM0, mDet_kd, Real.sqrt_one, mul_one]
  have h2 : HasDerivAt (fun t => Fdens c0 (M t, Dt t, Ht t))
      ((∑ a, ∑ b, (H a b a b - H a a b b) - 2 * ((n : ℝ) - 1) * ∑ a, k a a) * Real.sqrt (mDet (M 0))
        + (jScal (mInv (M 0)) (Dt 0) (Ht 0) - c0) * ((∑ a, k a a) / 2)) 0 := (dS.sub_const c0).mul hsq
  have h3 : (Fdens (n := n) c0 ∘ fun t : ℝ => j0 n + t • ((k, D, H) : JetE n))
      = fun t => Fdens c0 (M t, Dt t, Ht t) := by
    funext t
    show Fdens c0 (j0 n + t • ((k, D, H) : JetE n)) = _
    rw [hj]
  rw [h3] at h1
  rw [h1.unique h2, hM0, hD0, hH0, mInv_kd, mDet_kd, Real.sqrt_one, jScal_round, hc0]
  ring

end algebra

set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 3

section stationary

variable {n : ℕ}

/-- 丸い計量 K₀(x)(u,v) = ⟨u,v⟩（定義） -/
noncomputable def ipB (N : ℕ) : BF N := bil (1 : Matrix (Fin N) (Fin N) ℝ)

/-- 補題（軽）：その値 -/
theorem ipB_apply {N : ℕ} (u v : V N) : ipB N u v = ip u v := by
  unfold ipB
  rw [bil_apply, ip_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ i)]

/-- 補題（軽）：定数の微分 -/
theorem fderiv_const_line {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : V N) :
    fderiv ℝ (fun _ : V N => c) x = 0 := (hasFDerivAt_const c x).fderiv

/-- 補題（軽）：定数の二階微分 -/
theorem fderiv2_const_line {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x w : V N) :
    fderiv ℝ (fderiv ℝ (fun _ : V N => c)) x w = 0 := by
  have h : fderiv ℝ (fun _ : V N => c) = fun _ => 0 := funext fun y => fderiv_const_line c y
  rw [h, fderiv_const_line]
  rfl

/-- 定理（中）：丸い球面の (g, ∂g, ∂∂g) は (δ, 0, −δδ) -/
theorem jet_round {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    jet (fun _ => ipB (n + 1)) ω b = j0 n := by
  have d1 : fderiv ℝ (fun _ : V (n + 1) => ipB (n + 1)) ω = 0 := fderiv_const_line (ipB (n + 1)) ω
  have d2 : ∀ x : V (n + 1), fderiv ℝ (fderiv ℝ (fun _ : V (n + 1) => ipB (n + 1))) ω x = 0 :=
    fderiv2_const_line (ipB (n + 1)) ω
  have h0 : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have h1 : ∀ i, ip (b i) ω = 0 := fun i => by rw [ip_comm, hb.orth]
  have hkd : ∀ i j, ip (b i) (b j) = kd i j := hb.ortho
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    show ipB (n + 1) (b i) (b j) = kd i j
    rw [ipB_apply, hkd]
  · funext c i j
    show tau1 (fun _ => ipB (n + 1)) ω (b c) (b i) (b j) = 0
    unfold tau1
    rw [d1]
    simp only [ContinuousLinearMap.zero_apply, ipB_apply]
    unfold q2
    rw [ip_smul_left, ip_smul_r, hb.orth, h1]
    ring
  · funext x c i j
    show tau2 (fun _ => ipB (n + 1)) ω (b x) (b c) (b i) (b j) = -(kd x c * kd i j)
    unfold tau2
    rw [d2 (b x), d1]
    simp only [ContinuousLinearMap.zero_apply, ipB_apply]
    unfold q2 q3
    simp only [ip_smul_left, ip_smul_r, ip_add_left, ip_add_r, h0, hkd]
    rw [kd_comm i x, kd_comm i c]
    ring

/-- 一次の変分に現れるベクトル場の成分
    Y_b(x) = Σ_a D_aK(e_a,e_b) − D_xK(x,e_b) − (n+1)K(x,e_b)（定義） -/
noncomputable def divY (K : V (n + 1) → BF (n + 1)) (b : Fin (n + 1)) (x : V (n + 1)) : ℝ :=
  ∑ a, fderiv ℝ K x (e a) (e a) (e b) - fderiv ℝ K x x x (e b) - ((n : ℝ) + 1) * K x x (e b)

/-- 球面の上のトレース tr K = Σ_a K(e_a,e_a) − K(x,x)（定義） -/
noncomputable def trS (K : V (n + 1) → BF (n + 1)) (x : V (n + 1)) : ℝ := ∑ a, K x (e a) (e a) - K x x x

variable {K : V (n + 1) → BF (n + 1)}

/-- 補題（中）：DK は C¹ -/
theorem contDiff_DK (hK : ContDiff ℝ 2 K) : ContDiff ℝ 1 (fderiv ℝ K) := hK.fderiv_right (m := 1) (by norm_num)

/-- 補題（軽）：K の微分 -/
theorem hasFDerivAt_K (hK : ContDiff ℝ 2 K) (x : V (n + 1)) : HasFDerivAt K (fderiv ℝ K x) x :=
  (hK.differentiable (by norm_num) x).hasFDerivAt

/-- 補題（軽）：DK の微分 -/
theorem hasFDerivAt_DK (hK : ContDiff ℝ 2 K) (x : V (n + 1)) :
    HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) x) x :=
  ((contDiff_DK hK).differentiable le_rfl x).hasFDerivAt

/-- 補題（中）：Y は C¹ -/
theorem contDiff_divY (hK : ContDiff ℝ 2 K) (b : Fin (n + 1)) : ContDiff ℝ 1 (divY K b) := by
  have h1 := contDiff_DK hK
  have h2 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  exact ((ContDiff.sum fun a _ => ((h1.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply contDiff_const).sub
    (((h1.clm_apply contDiff_id).clm_apply contDiff_id).clm_apply contDiff_const)).sub
    (contDiff_const.mul ((h2.clm_apply contDiff_id).clm_apply contDiff_const))

/-- 補題（中）：直線に沿う微分と全微分 -/
theorem fderiv_line {F : V (n + 1) → ℝ} {x w : V (n + 1)} {d : ℝ} (hF : DifferentiableAt ℝ F x)
    (h : HasDerivAt (fun s : ℝ => F (x + s • w)) d 0) : fderiv ℝ F x w = d := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    rwa [one_smul] at this
  have h1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) hl).unique h

/-- 補題（軽）：直線 -/
theorem hasDerivAt_line (x w : V (n + 1)) : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  rwa [one_smul] at this

/-- 補題（中）：Y の微分 -/
theorem fderiv_divY (hK : ContDiff ℝ 2 K) (b : Fin (n + 1)) (x w : V (n + 1)) :
    fderiv ℝ (divY K b) x w = ∑ a, fderiv ℝ (fderiv ℝ K) x w (e a) (e a) (e b)
      - (fderiv ℝ (fderiv ℝ K) x w x x (e b) + fderiv ℝ K x w x (e b) + fderiv ℝ K x x w (e b))
      - ((n : ℝ) + 1) * (fderiv ℝ K x w x (e b) + K x w (e b)) := by
  have z : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have k1 : HasFDerivAt K (fderiv ℝ K x) (x + (0 : ℝ) • w) := by rw [z]; exact hasFDerivAt_K hK x
  have k2 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) x) (x + (0 : ℝ) • w) := by
    rw [z]; exact hasFDerivAt_DK hK x
  refine fderiv_line ((contDiff_divY hK b).differentiable le_rfl x) ?_
  have hl := hasDerivAt_line x w
  have hc : ∀ v : V (n + 1), HasDerivAt (fun _ : ℝ => v) 0 0 := fun v => hasDerivAt_const _ _
  have s1 : HasDerivAt (fun s : ℝ => ∑ a, fderiv ℝ K (x + s • w) (e a) (e a) (e b)) _ 0 :=
    HasDerivAt.sum fun a _ => chain3 (p := fun s : ℝ => x + s • w) k2 hl (hc (e a)) (hc (e a)) (hc (e b))
  have s2 := chain3 (p := fun s : ℝ => x + s • w) k2 hl hl hl (hc (e b))
  have s3 := chain2 (p := fun s : ℝ => x + s • w) k1 hl hl (hc (e b))
  refine ((s1.sub s2).sub (s3.const_mul ((n : ℝ) + 1))).congr_deriv ?_
  simp only [z, map_zero, ContinuousLinearMap.zero_apply, add_zero]

/-- 補題（中）：tr K は C² -/
theorem contDiff_trS (hK : ContDiff ℝ 2 K) : ContDiff ℝ 2 (trS K) :=
  (ContDiff.sum fun a _ => (hK.clm_apply contDiff_const).clm_apply contDiff_const).sub
    ((hK.clm_apply contDiff_id).clm_apply contDiff_id)

/-- 補題（中）：tr K の一階微分 -/
theorem fderiv_trS (hK : ContDiff ℝ 2 K) (x w : V (n + 1)) :
    fderiv ℝ (trS K) x w = ∑ a, fderiv ℝ K x w (e a) (e a) - (fderiv ℝ K x w x x + K x w x + K x x w) := by
  have z : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have k1 : HasFDerivAt K (fderiv ℝ K x) (x + (0 : ℝ) • w) := by rw [z]; exact hasFDerivAt_K hK x
  refine fderiv_line ((contDiff_trS hK).differentiable (by norm_num) x) ?_
  have hl := hasDerivAt_line x w
  have hc : ∀ v : V (n + 1), HasDerivAt (fun _ : ℝ => v) 0 0 := fun v => hasDerivAt_const _ _
  have s1 : HasDerivAt (fun s : ℝ => ∑ a, K (x + s • w) (e a) (e a)) _ 0 :=
    HasDerivAt.sum fun a _ => chain2 (p := fun s : ℝ => x + s • w) k1 hl (hc (e a)) (hc (e a))
  have s2 := chain2 (p := fun s : ℝ => x + s • w) k1 hl hl hl
  refine (s1.sub s2).congr_deriv ?_
  simp only [z, map_zero, ContinuousLinearMap.zero_apply, add_zero]

/-- 補題（中）：tr K の二階微分（同じ方向） -/
theorem D2_trS (hK : ContDiff ℝ 2 K) (x w : V (n + 1)) :
    D2 (trS K) x w w = ∑ a, fderiv ℝ (fderiv ℝ K) x w w (e a) (e a)
      - (fderiv ℝ (fderiv ℝ K) x w w x x + 2 * (fderiv ℝ K x w w x + fderiv ℝ K x w x w) + 2 * K x w w) := by
  have z : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have k1 : HasFDerivAt K (fderiv ℝ K x) (x + (0 : ℝ) • w) := by rw [z]; exact hasFDerivAt_K hK x
  have k2 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) x) (x + (0 : ℝ) • w) := by
    rw [z]; exact hasFDerivAt_DK hK x
  rw [← fderiv_partial (contDiff_trS hK) w x w]
  refine fderiv_line ((contDiff_partial (contDiff_trS hK) w).differentiable le_rfl x) ?_
  have hl := hasDerivAt_line x w
  have hc : ∀ v : V (n + 1), HasDerivAt (fun _ : ℝ => v) 0 0 := fun v => hasDerivAt_const _ _
  have h : (fun s : ℝ => fderiv ℝ (trS K) (x + s • w) w) = fun s : ℝ =>
      ∑ a, fderiv ℝ K (x + s • w) w (e a) (e a) - (fderiv ℝ K (x + s • w) w (x + s • w) (x + s • w)
        + K (x + s • w) w (x + s • w) + K (x + s • w) (x + s • w) w) := funext fun s => fderiv_trS hK _ _
  rw [h]
  have s1 : HasDerivAt (fun s : ℝ => ∑ a, fderiv ℝ K (x + s • w) w (e a) (e a)) _ 0 :=
    HasDerivAt.sum fun a _ => chain3 (p := fun s : ℝ => x + s • w) k2 hl (hc w) (hc (e a)) (hc (e a))
  have s2 := chain3 (p := fun s : ℝ => x + s • w) k2 hl (hc w) hl hl
  have s3 := chain2 (p := fun s : ℝ => x + s • w) k1 hl (hc w) hl
  have s4 := chain2 (p := fun s : ℝ => x + s • w) k1 hl hl (hc w)
  refine (s1.sub ((s2.add s3).add s4)).congr_deriv ?_
  simp only [z, map_zero, ContinuousLinearMap.zero_apply, add_zero]
  ring

/-- 対称な双線形形式の場（定義） -/
def SymB (K : V (n + 1) → BF (n + 1)) : Prop := ∀ x u v, K x u v = K x v u

/-- 補題（中）：微分も対称 -/
theorem SymB.d1 (hs : SymB K) (hK : ContDiff ℝ 2 K) (x w u v : V (n + 1)) :
    fderiv ℝ K x w u v = fderiv ℝ K x w v u := by
  have z : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have k1 : HasFDerivAt K (fderiv ℝ K x) (x + (0 : ℝ) • w) := by rw [z]; exact hasFDerivAt_K hK x
  have hl := hasDerivAt_line x w
  have h1 := chain2 (p := fun s : ℝ => x + s • w) k1 hl (hasDerivAt_const (0 : ℝ) u) (hasDerivAt_const (0 : ℝ) v)
  have h2 := chain2 (p := fun s : ℝ => x + s • w) k1 hl (hasDerivAt_const (0 : ℝ) v) (hasDerivAt_const (0 : ℝ) u)
  simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero] at h1 h2
  have h3 : (fun s : ℝ => K (x + s • w) u v) = fun s => K (x + s • w) v u := funext fun s => hs _ _ _
  rw [h3] at h1
  exact h1.unique h2

/-- 補題（中）：二階微分も対称 -/
theorem SymB.d2 (hs : SymB K) (hK : ContDiff ℝ 2 K) (x y w u v : V (n + 1)) :
    fderiv ℝ (fderiv ℝ K) x y w u v = fderiv ℝ (fderiv ℝ K) x y w v u := by
  have z : x + (0 : ℝ) • y = x := by rw [zero_smul, add_zero]
  have k2 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) x) (x + (0 : ℝ) • y) := by
    rw [z]; exact hasFDerivAt_DK hK x
  have hl := hasDerivAt_line x y
  have h1 := chain3 (p := fun s : ℝ => x + s • y) k2 hl (hasDerivAt_const (0 : ℝ) w) (hasDerivAt_const (0 : ℝ) u)
    (hasDerivAt_const (0 : ℝ) v)
  have h2 := chain3 (p := fun s : ℝ => x + s • y) k2 hl (hasDerivAt_const (0 : ℝ) w) (hasDerivAt_const (0 : ℝ) v)
    (hasDerivAt_const (0 : ℝ) u)
  simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero] at h1 h2
  have h3 : (fun s : ℝ => fderiv ℝ K (x + s • y) w u v) = fun s => fderiv ℝ K (x + s • y) w v u :=
    funext fun s => hs.d1 hK _ _ _ _
  rw [h3] at h1
  exact h1.unique h2

/-- 補題（軽）：対称な K の `jet` も対称 -/
theorem SymB.jet (hs : SymB K) (hK : ContDiff ℝ 2 K) (ω : V (n + 1)) (b : Fin n → V (n + 1)) (x c i j : Fin n) :
    (jet K ω b).2.2 x c i j = (jet K ω b).2.2 x c j i := by
  show tau2 K ω (b x) (b c) (b i) (b j) = tau2 K ω (b x) (b c) (b j) (b i)
  unfold tau2
  rw [hs.d2 hK, hs.d1 hK _ (q2 ω (b x) (b c)), hs.d1 hK _ (b c) (q2 ω (b x) (b i)), hs.d1 hK _ (b c) (b i),
    hs.d1 hK _ (b x) (q2 ω (b c) (b i)), hs.d1 hK _ (b x) (b i), hs _ (q3 (b x) (b c) (b i)),
    hs _ (q2 ω (b c) (b i)), hs _ (q2 ω (b x) (b i)), hs _ (b i)]
  ring

end stationary

end CFT.SphereVar
