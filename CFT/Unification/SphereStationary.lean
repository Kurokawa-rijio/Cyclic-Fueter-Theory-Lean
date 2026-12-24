/-
  丸い球面はすべての方向の計量の変分について停留点である（X.10-B、積分の段）。

  * 作用の密度の一次の変分は、球面の上のベクトル場 Y の発散と Δ_S(tr K) の差（`first_variation_eq_div`）
  * 発散定理から、その積分は 0（`round_stationary`。K は任意の C² の対称な双線形形式の場）
-/
import CFT.Unification.SphereFirstVariation

namespace CFT.SphereVar -- 丸い球面の停留性の積分の段（X.10-B、積分）。監査ずみの組。

open Finset

set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 3

variable {n : ℕ}

/-- 三重線形な写像の線形性（補助の構文） -/
local macro "clm_lin" : tactic => `(tactic|
  exact ⟨fun _ _ => by simp only [map_add, ContinuousLinearMap.add_apply],
    fun _ _ => by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]⟩)

/-- 補題（中）：T(e_a,e_a) の形の和を ω と枠に分ける（2 つの引数が線形な場合） -/
theorem clm_trace {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (B : BF (n + 1)) :
    ∑ k, B (e k) (e k) = B ω ω + ∑ i, B (b i) (b i) :=
  trace_split hb (β := fun u v => B u v) (fun v => lin_clm (B.flip v)) (fun u => lin_clm (B u))

section terms

variable {K : V (n + 1) → BF (n + 1)} {ω : V (n + 1)} {b : Fin n → V (n + 1)}

/-- 補題（中）：∂_a∂_c g_ac の値 -/
theorem tau2_ac (hb : IsFr ω b) (hs : SymB K) (hK : ContDiff ℝ 2 K) (a c : Fin n) :
    tau2 K ω (b a) (b c) (b a) (b c) = fderiv ℝ (fderiv ℝ K) ω (b a) (b c) (b a) (b c)
      + kd a c * (-fderiv ℝ K ω ω (b a) (b c) - fderiv ℝ K ω (b c) ω (b a) - fderiv ℝ K ω (b a) ω (b c)
        - 2 * K ω (b a) (b c) + K ω ω ω)
      + (-fderiv ℝ K ω (b c) ω (b c) - fderiv ℝ K ω (b a) ω (b a) - K ω (b c) (b c) / 2 - K ω (b a) (b a) / 2
        + K ω ω ω) := by
  have hkd : ∀ i j, ip (b i) (b j) = kd i j := hb.ortho
  have h2 : kd a c * kd a c = kd a c := by
    unfold kd
    split_ifs <;> ring
  unfold tau2 q2 q3
  simp only [hkd, kd_self, kd_comm c a, map_smul, map_add, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  rw [hs.d1 hK ω (b c) (b a) ω, hs.d1 hK ω (b a) (b a) ω]
  linear_combination K ω ω ω * h2

/-- 補題（中）：∂_a∂_a g_cc の値 -/
theorem tau2_aa (hb : IsFr ω b) (hs : SymB K) (hK : ContDiff ℝ 2 K) (a c : Fin n) :
    tau2 K ω (b a) (b a) (b c) (b c) = fderiv ℝ (fderiv ℝ K) ω (b a) (b a) (b c) (b c)
      + kd a c * (-4 * fderiv ℝ K ω (b a) ω (b c) - 2 * K ω (b a) (b c) + 2 * K ω ω ω)
      + (-fderiv ℝ K ω ω (b c) (b c) - K ω (b c) (b c)) := by
  have hkd : ∀ i j, ip (b i) (b j) = kd i j := hb.ortho
  have h2 : kd a c * kd a c = kd a c := by
    unfold kd
    split_ifs <;> ring
  unfold tau2 q2 q3
  simp only [hkd, kd_self, map_smul, map_add, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  rw [hs.d1 hK ω (b a) (b c) ω, hs ω (b c) (b a)]
  linear_combination 2 * K ω ω ω * h2

/-- 補題（重）：一次の変分の左辺を枠の上の和で書く -/
theorem first_variation_frame (hb : IsFr ω b) (hs : SymB K) (hK : ContDiff ℝ 2 K) :
    ∑ a, ∑ c, (tau2 K ω (b a) (b c) (b a) (b c) - tau2 K ω (b a) (b a) (b c) (b c))
        - ((n : ℝ) - 1) * ∑ a, K ω (b a) (b a)
      = ∑ i, ∑ j, fderiv ℝ (fderiv ℝ K) ω (b i) (b j) (b i) (b j)
        - ∑ i, ∑ j, fderiv ℝ (fderiv ℝ K) ω (b i) (b i) (b j) (b j)
        + ((n : ℝ) - 1) * ∑ j, fderiv ℝ K ω ω (b j) (b j)
        - 2 * ((n : ℝ) - 1) * ∑ j, fderiv ℝ K ω (b j) ω (b j)
        + (n : ℝ) * ((n : ℝ) - 1) * K ω ω ω - ((n : ℝ) - 1) * ∑ a, K ω (b a) (b a) := by
  have h1 : ∀ a, ∑ c, (tau2 K ω (b a) (b c) (b a) (b c) - tau2 K ω (b a) (b a) (b c) (b c))
      = ∑ j, fderiv ℝ (fderiv ℝ K) ω (b a) (b j) (b a) (b j)
        - ∑ j, fderiv ℝ (fderiv ℝ K) ω (b a) (b a) (b j) (b j)
        + (-fderiv ℝ K ω ω (b a) (b a) + 2 * fderiv ℝ K ω (b a) ω (b a) - K ω ω ω)
        + (-∑ j, fderiv ℝ K ω (b j) ω (b j) - (n : ℝ) * fderiv ℝ K ω (b a) ω (b a)
          + (∑ j, K ω (b j) (b j)) / 2 - (n : ℝ) * (K ω (b a) (b a) / 2) + (n : ℝ) * K ω ω ω
          + ∑ j, fderiv ℝ K ω ω (b j) (b j)) := by
    intro a
    have h2 : ∀ c, tau2 K ω (b a) (b c) (b a) (b c) - tau2 K ω (b a) (b a) (b c) (b c)
        = fderiv ℝ (fderiv ℝ K) ω (b a) (b c) (b a) (b c) - fderiv ℝ (fderiv ℝ K) ω (b a) (b a) (b c) (b c)
          + kd a c * (-fderiv ℝ K ω ω (b a) (b c) - fderiv ℝ K ω (b c) ω (b a) + 3 * fderiv ℝ K ω (b a) ω (b c)
            - K ω ω ω)
          + (-fderiv ℝ K ω (b c) ω (b c) - fderiv ℝ K ω (b a) ω (b a) + K ω (b c) (b c) / 2 - K ω (b a) (b a) / 2
            + K ω ω ω + fderiv ℝ K ω ω (b c) (b c)) := by
      intro c
      rw [tau2_ac hb hs hK, tau2_aa hb hs hK]
      ring
    rw [sum_congr rfl fun c _ => h2 c]
    simp only [sum_add_distrib, sum_sub_distrib, sum_kd_left, sum_neg_distrib, sum_const_fin, ← sum_div]
    ring
  rw [sum_congr rfl fun a _ => h1 a]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_const_fin, ← sum_div, ← mul_sum]
  ring

end terms

set_option maxHeartbeats 3200000 in
/-- 定理（重）：一次の変分は発散の形 -/
theorem first_variation_eq_div {K : V (n + 1) → BF (n + 1)} {ω : V (n + 1)} {b : Fin n → V (n + 1)}
    (hb : IsFr ω b) (hs : SymB K) (hK : ContDiff ℝ 2 K) :
    ∑ a, ∑ c, ((jet K ω b).2.2 a c a c - (jet K ω b).2.2 a a c c) - ((n : ℝ) - 1) * ∑ a, (jet K ω b).1 a a
      = ∑ k, (fderiv ℝ (divY K k) ω (e k) - (((n + 1 : ℕ) : ℝ) - 1) * (ω k * divY K k ω)
          - ω k * fderiv ℝ (divY K k) ω ω) - sphLap (trS K) ω := by
  have h0 : ∑ a, ∑ c, ((jet K ω b).2.2 a c a c - (jet K ω b).2.2 a a c c) - ((n : ℝ) - 1) * ∑ a, (jet K ω b).1 a a
      = ∑ a, ∑ c, (tau2 K ω (b a) (b c) (b a) (b c) - tau2 K ω (b a) (b a) (b c) (b c))
        - ((n : ℝ) - 1) * ∑ a, K ω (b a) (b a) := rfl
  rw [h0, first_variation_frame hb hs hK]
  -- 記号
  generalize hT : fderiv ℝ (fderiv ℝ K) ω = T
  generalize hL : fderiv ℝ K ω = L
  have sL : ∀ w u v, L w u v = L w v u := fun w u v => by rw [← hL]; exact hs.d1 hK ω w u v
  have sT : ∀ y w u v, T y w u v = T y w v u := fun y w u v => by rw [← hT]; exact hs.d2 hK ω y w u v
  have sK : ∀ u v, K ω u v = K ω v u := hs ω
  have T1 : ∀ w u v, Lin fun y => T y w u v := fun w u v => by clm_lin
  have T2 : ∀ y u v, Lin fun w => T y w u v := fun y u v => by clm_lin
  have T3 : ∀ y w v, Lin fun u => T y w u v := fun y w v => by clm_lin
  have T4 : ∀ y w u, Lin fun v => T y w u v := fun y w u => by clm_lin
  have L1 : ∀ u v, Lin fun w => L w u v := fun u v => by clm_lin
  have L2 : ∀ w v, Lin fun u => L w u v := fun w v => by clm_lin
  have L3 : ∀ w u, Lin fun v => L w u v := fun w u => by clm_lin
  -- 全空間の基底の和を枠の和に直す
  have tK := clm_trace hb (K ω)
  have tLω := clm_trace hb (L ω)
  have tA := trace_split hb (β := fun p q => L p ω q) (fun q => L1 _ _) (fun p => L3 _ _)
  have tT1 := trace_split hb (β := fun p q => ∑ a, T p (e a) (e a) q) (fun q => Lin.sum _ fun a => T1 _ _ _)
    (fun p => Lin.sum _ fun a => T4 _ _ _)
  have tT1' : ∀ p q, ∑ a, T p (e a) (e a) q = T p ω ω q + ∑ j, T p (b j) (b j) q := fun p q =>
    trace_split hb (β := fun u v => T p u v q) (fun v => T2 _ _ _) (fun u => T3 _ _ _)
  have tT2 := trace_split hb (β := fun p q => T p ω ω q) (fun q => T1 _ _ _) (fun p => T4 _ _ _)
  have tT3 := trace_split hb (β := fun p q => ∑ a, T p q (e a) (e a)) (fun q => Lin.sum _ fun a => T1 _ _ _)
    (fun p => Lin.sum _ fun a => T2 _ _ _)
  have tT3' : ∀ p q, ∑ a, T p q (e a) (e a) = T p q ω ω + ∑ j, T p q (b j) (b j) := fun p q =>
    trace_split hb (β := fun u v => T p q u v) (fun v => T3 _ _ _) (fun u => T4 _ _ _)
  have tT4 := trace_split hb (β := fun p q => T p q ω ω) (fun q => T1 _ _ _) (fun p => T2 _ _ _)
  beta_reduce at tA tT1 tT2 tT3 tT4
  simp only [tT1', sum_add_distrib] at tT1
  simp only [tT3', sum_add_distrib] at tT3
  have eA : ∑ a, L (e a) (e a) ω = L ω ω ω + ∑ j, L (b j) ω (b j) := by
    rw [← tA]
    exact sum_congr rfl fun a _ => sL _ _ _
  have cX : ∑ i, ∑ j, T (b i) (b j) (b j) (b i) = ∑ i, ∑ j, T (b i) (b j) (b i) (b j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sT _ _ _ _
  -- 発散の各部分
  have fY : ∀ k w, fderiv ℝ (divY K k) ω w = ∑ a, T w (e a) (e a) (e k)
      - (T w ω ω (e k) + L w ω (e k) + L ω w (e k)) - ((n : ℝ) + 1) * (L w ω (e k) + K ω w (e k)) := by
    intro k w
    rw [fderiv_divY hK, hT, hL]
  have vY : ∀ k, divY K k ω = ∑ a, L (e a) (e a) (e k) - L ω ω (e k) - ((n : ℝ) + 1) * K ω ω (e k) := by
    intro k
    unfold divY
    rw [hL]
  have R1 : ∑ k, fderiv ℝ (divY K k) ω (e k)
      = (T ω ω ω ω + ∑ j, T ω (b j) (b j) ω + ∑ i, (T (b i) ω ω (b i) + ∑ j, T (b i) (b j) (b j) (b i)))
        - ((T ω ω ω ω + ∑ i, T (b i) ω ω (b i)) + (L ω ω ω + ∑ j, L (b j) ω (b j))
          + (L ω ω ω + ∑ j, L ω (b j) (b j)))
        - ((n : ℝ) + 1) * ((L ω ω ω + ∑ j, L (b j) ω (b j)) + (K ω ω ω + ∑ j, K ω (b j) (b j))) := by
    simp only [fY, tT1', sum_add_distrib, sum_sub_distrib, ← mul_sum]
    linear_combination tT1 - tT2 - tA - tLω - ((n : ℝ) + 1) * (tA + tK)
  have R2 : ∑ k, ω k * divY K k ω = (L ω ω ω + ∑ j, L (b j) ω (b j)) - L ω ω ω - ((n : ℝ) + 1) * K ω ω ω := by
    have h1 : ∀ k, ω k * divY K k ω = ω k * (∑ a, L (e a) (e a) (e k)) - ω k * L ω ω (e k)
        - ((n : ℝ) + 1) * (ω k * K ω ω (e k)) := fun k => by
      rw [vY]
      ring
    rw [sum_congr rfl fun k _ => h1 k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, clm_sum, clm_sum, ← eA]
    congr 2
    have h2 := (Lin.sum univ fun a : Fin (n + 1) => L3 (e a) (e a)).expand ω
    exact h2.symm
  have R3 : ∑ k, ω k * fderiv ℝ (divY K k) ω ω = (T ω ω ω ω + ∑ j, T ω (b j) (b j) ω)
      - (T ω ω ω ω + L ω ω ω + L ω ω ω) - ((n : ℝ) + 1) * (L ω ω ω + K ω ω ω) := by
    have h1 : Lin fun v => ∑ a, T ω (e a) (e a) v - (T ω ω ω v + L ω ω v + L ω ω v)
        - ((n : ℝ) + 1) * (L ω ω v + K ω ω v) :=
      ((Lin.sum _ fun a => T4 _ _ _).sub (((T4 _ _ _).add (L3 _ _)).add (L3 _ _))).sub
        (((L3 _ _).add (lin_clm (K ω ω))).const_mul _)
    have h2 := h1.expand ω
    beta_reduce at h2
    rw [tT1'] at h2
    rw [h2]
    exact sum_congr rfl fun k _ => by rw [fY]
  -- Δ_S tr K
  have fD : ∀ w, D2 (trS K) ω w w = ∑ a, T w w (e a) (e a)
      - (T w w ω ω + 2 * (L w w ω + L w ω w) + 2 * K ω w w) := by
    intro w
    rw [D2_trS hK, hT, hL]
  have R4 : sphLap (trS K) ω = ∑ i, ∑ j, T (b i) (b i) (b j) (b j) + (n : ℝ) * (2 * K ω ω ω)
      - (n : ℝ) * (∑ j, L ω (b j) (b j)) - 4 * (∑ j, L (b j) ω (b j)) - 2 * ∑ j, K ω (b j) (b j) := by
    have h1 : lapE (trS K) ω = (T ω ω ω ω + ∑ j, T ω ω (b j) (b j)
          + ∑ i, (T (b i) (b i) ω ω + ∑ j, T (b i) (b i) (b j) (b j)))
        - ((T ω ω ω ω + ∑ i, T (b i) (b i) ω ω) + 2 * ((L ω ω ω + ∑ j, L (b j) ω (b j))
          + (L ω ω ω + ∑ j, L (b j) ω (b j))) + 2 * (K ω ω ω + ∑ j, K ω (b j) (b j))) := by
      unfold lapE
      simp only [fD, tT3', sum_add_distrib, sum_sub_distrib, ← mul_sum]
      linear_combination tT3 - tT4 - 2 * eA - 2 * tA - 2 * tK
    unfold sphLap
    rw [h1, fD, fderiv_trS hK, hL, tLω, tT3']
    rw [sum_add_distrib]
    push_cast
    ring
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, R1, R2, R3, R4, sum_add_distrib, cX]
  push_cast
  ring

/-- 定理（重）：丸い球面は、すべての C² の対称な双線形形式の場 K の方向の変分について停留点である。
    作用の密度の一次の変分は枠によらない関数 G で、その積分は 0。 -/
theorem round_stationary {K : V (n + 1) → BF (n + 1)} (hs : SymB K) (hK : ContDiff ℝ 2 K) {G : V (n + 1) → ℝ}
    (hG : ∀ (ω : V (n + 1)) (b : Fin n → V (n + 1)), IsFr ω b →
      G ω = fderiv ℝ (Fdens (n := n) (((n : ℝ) - 1) * ((n : ℝ) - 2))) (jet (fun _ => ipB (n + 1)) ω b) (jet K ω b)) :
    sint G = 0 := by
  have h1 : sint G = sint fun x => ∑ k, (fderiv ℝ (divY K k) x (e k)
      - (((n + 1 : ℕ) : ℝ) - 1) * (x k * divY K k x) - x k * fderiv ℝ (divY K k) x x) - sphLap (trS K) x := by
    refine sint_congr fun ω hω => ?_
    obtain ⟨b, hb⟩ := exists_frame hω
    rw [hG ω b hb, jet_round hb, ← first_variation_eq_div hb hs hK]
    exact fderiv_Fdens_round (jet K ω b).1 (jet K ω b).2.1 (H := (jet K ω b).2.2) (hs.jet hK ω b)
  have cY : ∀ k, Continuous (fderiv ℝ (divY K k)) := fun k => (contDiff_divY hK k).continuous_fderiv le_rfl
  have c1 : CS fun x : V (n + 1) => ∑ k, (fderiv ℝ (divY K k) x (e k)
      - (((n + 1 : ℕ) : ℝ) - 1) * (x k * divY K k x) - x k * fderiv ℝ (divY K k) x x) :=
    CS.of (continuous_finset_sum _ fun k _ => (((cY k).clm_apply continuous_const).sub
      (continuous_const.mul ((cont_coord k).mul (contDiff_divY hK k).continuous))).sub
      ((cont_coord k).mul ((cY k).clm_apply continuous_id)))
  rw [h1, sint_sub c1 (CS.of (continuous_sphLap (contDiff_trS hK))), sint_div fun k => contDiff_divY hK k,
    sint_sphLap (contDiff_trS hK), sub_zero]

end CFT.SphereVar
