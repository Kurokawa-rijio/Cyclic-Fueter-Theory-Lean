/-
  X.10-C（4）：楕円体（k 本の軸の長さが等しく、残りの軸の長さも等しい）の、体積で規格化した全スカラー曲率の増減。

  t = (b/a)²、w = 1 + (t − 1)q。∫√g ∝ V(t) = ∫w^{1/2}、∫R√g ∝ S(t) = ∫(E₂ + E₁t/w)w^{−1/2}（E_j は t, …, t, 1, …, 1 の基本対称式）、
    F(t) = t^{−k/n} S(t) V(t)^{−(n−2)/n}。
  部分積分から F′/F = −((n − 2)/2t)(Q₃/W₃ − Q₁/W₁)（`F_deriv`）。Q₃/W₃ と Q₁/W₁ は、主曲率の 3 次と 1 次の基本対称式で重みをつけた q の平均。
  重みの比は q の単調な関数なので、(1 − t)(Q₃W₁ − Q₁W₃) > 0（`cheb`）。したがって F の停留点は t = 1（丸い球面）だけ。
-/
import CFT.Unification.EllipsoidMoments

namespace CFT.SphereVar

open Finset MeasureTheory Metric Filter Topology

set_option maxHeartbeats 1000000

variable {N : ℕ}

/-- 基本対称式（定義）。t が k − 1 個、1 が n − k 個 -/
noncomputable def eE1 (κ n t : ℝ) : ℝ := (κ - 1) * t + (n - κ)
noncomputable def eE2 (κ n t : ℝ) : ℝ := (κ - 1) * (κ - 2) / 2 * t ^ 2 + (κ - 1) * (n - κ) * t + (n - κ) * (n - κ - 1) / 2
noncomputable def eE3 (κ n t : ℝ) : ℝ :=
  (κ - 1) * (κ - 2) * (κ - 3) / 6 * t ^ 3 + (κ - 1) * (κ - 2) / 2 * (n - κ) * t ^ 2 + (κ - 1) * t * ((n - κ) * (n - κ - 1) / 2)
    + (n - κ) * (n - κ - 1) * (n - κ - 2) / 6

theorem nat_desc (m : ℕ) : 0 ≤ (m : ℝ) ∧ 0 ≤ (m : ℝ) * (m - 1) ∧ 0 ≤ (m : ℝ) * (m - 1) * (m - 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨by positivity, ?_, ?_⟩
    · have e : ((m : ℝ) + 1 + 1) * (m + 1 + 1 - 1) = (m + 2) * (m + 1) := by ring
      rw [e]; positivity
    · have e : ((m : ℝ) + 1 + 1) * (m + 1 + 1 - 1) * (m + 1 + 1 - 2) = (m + 2) * (m + 1) * m := by ring
      rw [e]; positivity

/-- 補題（中）：対称式の符号。仮定：1 ≤ k ≤ n、n ≥ 3、t > 0 -/
theorem eE_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 ≤ eE1 k n t ∧ 0 < eE2 k n t ∧ 0 ≤ eE3 k n t := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = p + 1 + m := ⟨n - (p + 1), by omega⟩
  obtain ⟨p1, p2, p3⟩ := nat_desc p
  obtain ⟨m1, m2, m3⟩ := nat_desc m
  have a1 : (((p + 1 : ℕ) : ℝ) - 1) = p := by push_cast; ring
  have a2 : (((p + 1 : ℕ) : ℝ) - 2) = p - 1 := by push_cast; ring
  have a3 : (((p + 1 : ℕ) : ℝ) - 3) = p - 2 := by push_cast; ring
  have a4 : (((p + 1 + m : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ)) = m := by push_cast; ring
  unfold eE1 eE2 eE3
  rw [a1, a2, a3, a4]
  refine ⟨by positivity, ?_, by positivity⟩
  have t2 : 0 < t ^ 2 := by positivity
  have h1 : 0 ≤ (p : ℝ) * (p - 1) / 2 * t ^ 2 := by positivity
  have h2 : 0 ≤ (p : ℝ) * m * t := by positivity
  have h3 : 0 ≤ (m : ℝ) * (m - 1) / 2 := by positivity
  rcases Nat.lt_or_ge 1 p with h | h
  · have : (2 : ℝ) ≤ p := by exact_mod_cast h
    have : 0 < (p : ℝ) * (p - 1) := by nlinarith
    have : 0 < (p : ℝ) * (p - 1) / 2 * t ^ 2 := by positivity
    linarith
  · rcases Nat.lt_or_ge 1 m with h' | h'
    · have : (2 : ℝ) ≤ m := by exact_mod_cast h'
      have : 0 < (m : ℝ) * (m - 1) := by nlinarith
      have : 0 < (m : ℝ) * (m - 1) / 2 := by positivity
      linarith
    · have hp : p = 1 := by omega
      have hm : m = 1 := by omega
      subst hp
      subst hm
      push_cast
      linarith

section integrals

variable {c : Fin N → ℝ} {t : ℝ}

theorem sint_mono {F G : V N → ℝ} (hF : CS F) (hG : CS G) (h : ∀ x : V N, ‖x‖ = 1 → F x ≤ G x) : sint F ≤ sint G :=
  integral_mono hF.int hG.int fun ω => h ω (norm_sph ω)

theorem sint_pos (hN : 1 ≤ N) {F : V N → ℝ} (hF : CS F) (h : ∀ x : V N, ‖x‖ = 1 → 0 < F x) : 0 < sint F := by
  unfold sint
  rw [integral_pos_iff_support_of_nonneg (f := fun ω : Sph N => F ω) (fun ω => (h ω (norm_sph ω)).le) hF.int]
  have e : Function.support (fun ω : Sph N => F ω) = Set.univ := Set.eq_univ_of_forall fun ω => (h ω (norm_sph ω)).ne'
  rw [e]
  have hv := vol_pos hN
  have e2 : vol N = ((sig N) Set.univ).toReal := by
    unfold vol sint
    rw [integral_const, smul_eq_mul, mul_one]
  rw [e2] at hv
  exact (ENNReal.toReal_pos_iff.1 hv).1

theorem J0_pos (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) (hN : 1 ≤ N) (s : ℝ) : 0 < JJ c 0 s t :=
  sint_pos hN (JJ_cs hc ht 0 s) fun x hx => by
    rw [pow_zero, one_mul]
    exact Real.rpow_pos_of_pos (w_pos hc ht hx) s

/-- 補題（中）：四つの項の一次結合 -/
theorem comb4 {f1 f2 f3 f4 : V N → ℝ} (h1 : CS f1) (h2 : CS f2) (h3 : CS f3) (h4 : CS f4) (a1 a2 a3 a4 : ℝ) :
    sint (fun x => a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x) = a1 * sint f1 + a2 * sint f2 + a3 * sint f3 + a4 * sint f4 := by
  rw [sint_add (((h1.cmul a1).plus (h2.cmul a2)).plus (h3.cmul a3)) (h4.cmul a4),
    sint_add ((h1.cmul a1).plus (h2.cmul a2)) (h3.cmul a3), sint_add (h1.cmul a1) (h2.cmul a2), sint_cmul, sint_cmul, sint_cmul, sint_cmul]

/-- 補題（中）：w^{s+1} = w^s·w -/
theorem J_rec (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) (j : ℕ) (s : ℝ) : JJ c j (s + 1) t = JJ c j s t + (t - 1) * JJ c (j + 1) s t := by
  have h := comb4 (JJ_cs hc ht j s) (JJ_cs hc ht (j + 1) s) (JJ_cs hc ht j s) (JJ_cs hc ht j s) 1 (t - 1) 0 0
  have e : JJ c j (s + 1) t = sint fun x => 1 * (qq c x ^ j * (1 + (t - 1) * qq c x) ^ s) + (t - 1) * (qq c x ^ (j + 1) * (1 + (t - 1) * qq c x) ^ s)
      + 0 * (qq c x ^ j * (1 + (t - 1) * qq c x) ^ s) + 0 * (qq c x ^ j * (1 + (t - 1) * qq c x) ^ s) :=
    sint_congr fun x hx => by
      rw [Real.rpow_add_one (w_pos hc ht hx).ne', pow_succ]
      ring
  rw [e, h]
  unfold JJ
  ring

/-- 定理（中）：部分積分を J で書いたもの -/
theorem ibp_J (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) (s : ℝ) :
    2 * s * t * JJ c 1 (s - 1) t + (∑ i, c i) * JJ c 0 s t - (2 * s + N) * JJ c 1 s t = 0 := by
  have h := comb4 (JJ_cs hc ht 1 (s - 1)) (JJ_cs hc ht 0 s) (JJ_cs hc ht 1 s) (JJ_cs hc ht 0 s) (2 * s * t) (∑ i, c i) (-(2 * s + N)) 0
  have e := ibp_w hc ht s
  have e2 : sint (fun x : V N => 2 * s * t * (qq c x * (1 + (t - 1) * qq c x) ^ (s - 1))
      + ((∑ i, c i) - (2 * s + N) * qq c x) * (1 + (t - 1) * qq c x) ^ s)
      = sint fun x => 2 * s * t * (qq c x ^ 1 * (1 + (t - 1) * qq c x) ^ (s - 1)) + (∑ i, c i) * (qq c x ^ 0 * (1 + (t - 1) * qq c x) ^ s)
        + -(2 * s + N) * (qq c x ^ 1 * (1 + (t - 1) * qq c x) ^ s) + 0 * (qq c x ^ 0 * (1 + (t - 1) * qq c x) ^ s) :=
    sint_congr fun x _ => by ring
  rw [e2, h] at e
  unfold JJ
  linarith

/-- W₁, Q₁, W₃, Q₃（定義） -/
noncomputable def W1 (c : Fin N → ℝ) (κ n t : ℝ) (j : ℕ) : ℝ := eE1 κ n t * JJ c j (-(1 / 2)) t + t * JJ c j (-(3 / 2)) t
noncomputable def W3 (c : Fin N → ℝ) (κ n t : ℝ) (j : ℕ) : ℝ := eE3 κ n t * JJ c j (-(3 / 2)) t + eE2 κ n t * t * JJ c j (-(5 / 2)) t

/-- S(t)（定義、∫R√g の半分に比例） -/
noncomputable def SS (c : Fin N → ℝ) (κ n t : ℝ) : ℝ :=
  eE2 κ n t * JJ c 0 (-(1 / 2)) t + eE1 κ n t * t * JJ c 0 (-(3 / 2)) t

/-- S の微分の値（定義） -/
noncomputable def SS' (c : Fin N → ℝ) (κ n t : ℝ) : ℝ :=
  ((κ - 1) * (κ - 2) * t + (κ - 1) * (n - κ)) * JJ c 0 (-(1 / 2)) t - 1 / 2 * eE2 κ n t * JJ c 1 (-(3 / 2)) t
    + (eE1 κ n t + t * (κ - 1)) * JJ c 0 (-(3 / 2)) t - 3 / 2 * eE1 κ n t * t * JJ c 1 (-(5 / 2)) t

/-- 定理（重）：四つの関係（Minkowski の積分公式と、第一変分の式） -/
theorem four_rel (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) {κ n : ℝ} (hκ : ∑ i, c i = κ) (hN : (N : ℝ) = n + 1) :
    n * JJ c 0 (1 / 2) t = W1 c κ n t 0 ∧ (n - 2) * SS c κ n t = 3 * W3 c κ n t 0 ∧
    κ * JJ c 0 (1 / 2) t - t * JJ c 1 (-(1 / 2)) t = W1 c κ n t 1 ∧ κ * SS c κ n t - 2 * t * SS' c κ n t = 3 * W3 c κ n t 1 := by
  have rA := J_rec hc ht 0 (-(1 / 2))
  have rB := J_rec hc ht 0 (-(3 / 2))
  have rC := J_rec hc ht 0 (-(5 / 2))
  have i1 := ibp_J hc ht (-(1 / 2))
  have i3 := ibp_J hc ht (-(3 / 2))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at rA
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num] at rB
  rw [show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num] at rC
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, hκ, hN] at i1
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num, hκ, hN] at i3
  simp only [zero_add] at rA rB rC
  unfold W1 W3 SS SS' eE1 eE2 eE3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination n * rA + t * rB + (1 - t) * i1
  · linear_combination (n - 2) * ((κ - 1) * (κ - 2) / 2 * t ^ 2 + (κ - 1) * (n - κ) * t + (n - κ) * (n - κ - 1) / 2) * rB + 3 * ((κ - 1) * (κ - 2) / 2 * t ^ 2 + (κ - 1) * (n - κ) * t + (n - κ) * (n - κ - 1) / 2) * t * rC + (1 - t) * ((κ - 1) * (κ - 2) / 2 * t ^ 2 + (κ - 1) * (n - κ) * t + (n - κ) * (n - κ - 1) / 2) * i3
  · linear_combination κ * rA + i1
  · linear_combination (κ * ((κ - 1) * (κ - 2) / 2 * t ^ 2 + (κ - 1) * (n - κ) * t + (n - κ) * (n - κ - 1) / 2) - 2 * t * ((κ - 1) * (κ - 2) * t + (κ - 1) * (n - κ))) * rB + (((κ - 1) * (κ - 2) / 2 * t ^ 2 + (κ - 1) * (n - κ) * t + (n - κ) * (n - κ - 1) / 2) - t * ((κ - 1) * t + (n - κ))) * i3

/-- 定理（重）：重みの比の単調性（Chebyshev の不等式）。仮定：1 ≤ k ≤ n、n ≥ 3、t ≠ 1 -/
theorem cheb (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) (ht1 : t ≠ 1) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 3 ≤ n)
    (hκ : ∑ i, c i = k) (hN : N = n + 1) :
    0 < W1 c k n t 0 ∧ 0 < W3 c k n t 0 ∧ 0 < (1 - t) * (W3 c k n t 1 / W3 c k n t 0 - W1 c k n t 1 / W1 c k n t 0) := by
  obtain ⟨p1, p2, p3⟩ := eE_pos hk hkn hn ht
  have hN1 : 1 ≤ N := by omega
  have hNr : (N : ℝ) = n + 1 := by rw [hN]; push_cast; ring
  have q1 : 0 < W1 c k n t 0 := by
    have a := J0_pos hc ht hN1 (-(1 / 2))
    have b := J0_pos hc ht hN1 (-(3 / 2))
    unfold W1
    have := mul_nonneg p1 a.le
    have := mul_pos ht b
    linarith
  have q3 : 0 < W3 c k n t 0 := by
    have a := J0_pos hc ht hN1 (-(3 / 2))
    have b := J0_pos hc ht hN1 (-(5 / 2))
    unfold W3
    have := mul_nonneg p3 a.le
    have := mul_pos (mul_pos p2 ht) b
    linarith
  refine ⟨q1, q3, ?_⟩
  set E1 := eE1 k n t with hE1
  set E2 := eE2 k n t with hE2
  set E3 := eE3 k n t with hE3
  -- q₀ = Q₁/W₁ は 0 と 1 の間
  have cs := fun j s => JJ_cs hc ht j s
  have Jn : ∀ s, 0 ≤ JJ c 1 s t := fun s => by
    have h := sint_mono (F := fun _ => (0 : ℝ)) continuous_const (cs 1 s) fun x hx =>
      mul_nonneg (pow_nonneg (qq_nonneg hc x) 1) (Real.rpow_nonneg (w_pos hc ht hx).le s)
    have z : sint (fun _ : V N => (0 : ℝ)) = 0 := by unfold sint; simp
    rwa [z] at h
  have Jl : ∀ s, JJ c 1 s t ≤ JJ c 0 s t := fun s => sint_mono (cs 1 s) (cs 0 s) fun x hx => by
    have h1 := qq_le hc x
    rw [hx, one_pow] at h1
    rw [pow_one, pow_zero]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (w_pos hc ht hx).le s)
  set q0 := W1 c k n t 1 / W1 c k n t 0 with hq0
  have hq : W1 c k n t 1 = q0 * W1 c k n t 0 := (div_mul_cancel₀ _ q1.ne').symm
  have q0n : 0 ≤ q0 := div_nonneg (add_nonneg (mul_nonneg p1 (Jn _)) (mul_nonneg ht.le (Jn _))) q1.le
  have q0l : q0 ≤ 1 := by
    rw [hq0, div_le_one q1]
    exact add_le_add (mul_le_mul_of_nonneg_left (Jl _) p1) (mul_le_mul_of_nonneg_left (Jl _) ht.le)
  have w0 : 0 < 1 + (t - 1) * q0 := by
    rcases le_total 1 t with h | h
    · linarith [mul_nonneg (sub_nonneg.2 h) q0n]
    · nlinarith [mul_le_mul_of_nonneg_left q0l (sub_nonneg.2 h)]
  set z := 1 + (t - 1) * q0 with hz
  -- 二乗の積分は正
  have m2 := moment_step hc 1
  have m1 := moment_step hc 0
  have hm0 : 0 < sint fun x : V N => qq c x ^ 0 := by
    have := vol_pos hN1
    unfold vol at this
    simpa only [pow_zero] using this
  rw [hκ, hNr] at m1 m2
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, zero_add, mul_one] at m1 m2
  have cq : ∀ j : ℕ, CS fun x : V N => qq c x ^ j := fun j => CS.of ((qq_smooth (m := 1) c).continuous.pow j)
  have hvar : 0 < sint fun x : V N => 1 * qq c x ^ 2 + -(2 * q0) * qq c x ^ 1 + q0 ^ 2 * qq c x ^ 0 + 0 * qq c x ^ 0 := by
    rw [comb4 (cq 2) (cq 1) (cq 0) (cq 0)]
    have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have nr : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have np : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    generalize sint (fun x : V N => qq c x ^ 0) = m at *
    have e1 : sint (fun x : V N => qq c x ^ 1) = k * m / (n + 1) := by
      rw [eq_div_iff np.ne']
      linarith
    have e2 : sint (fun x : V N => qq c x ^ (1 + 1)) = (k + 2) * (k * m / (n + 1)) / (n + 1 + 2) := by
      rw [← e1, eq_div_iff (by linarith)]
      linarith
    rw [show (2 : ℕ) = 1 + 1 from rfl, e2, e1]
    have e3 : 1 * ((k + 2) * (k * m / (n + 1)) / ((n : ℝ) + 1 + 2)) + -(2 * q0) * (k * m / (n + 1)) + q0 ^ 2 * m + 0 * m
        = m * ((q0 - k / (n + 1)) ^ 2 + 2 * k * (n + 1 - k) / ((n + 1) ^ 2 * (n + 1 + 2))) := by
      have : (n : ℝ) + 1 + 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [e3]
    have : 0 < (n : ℝ) + 1 - k := by linarith
    positivity
  -- 重みの比の差
  have key : (1 - t) * (((E1 * z + t) * z) * (W3 c k n t 1 - q0 * W3 c k n t 0) - (E3 * z + E2 * t) * (W1 c k n t 1 - q0 * W1 c k n t 0))
      = sint fun x : V N => (1 - t) ^ 2 * (E1 * E3 * z * (1 + (t - 1) * qq c x) + E1 * E2 * t * (z + (1 + (t - 1) * qq c x)) + E2 * t ^ 2)
          * (qq c x - q0) ^ 2 * (1 + (t - 1) * qq c x) ^ (-(5 / 2) : ℝ) := by
    have h3 := comb4 (cs 1 (-(3 / 2))) (cs 1 (-(5 / 2))) (cs 0 (-(3 / 2))) (cs 0 (-(5 / 2)))
      E3 (E2 * t) (-(q0 * E3)) (-(q0 * (E2 * t)))
    have h1 := comb4 (cs 1 (-(1 / 2))) (cs 1 (-(3 / 2))) (cs 0 (-(1 / 2))) (cs 0 (-(3 / 2))) E1 t (-(q0 * E1)) (-(q0 * t))
    have g3 : W3 c k n t 1 - q0 * W3 c k n t 0 = E3 * JJ c 1 (-(3 / 2)) t + E2 * t * JJ c 1 (-(5 / 2)) t
        + -(q0 * E3) * JJ c 0 (-(3 / 2)) t + -(q0 * (E2 * t)) * JJ c 0 (-(5 / 2)) t := by
      unfold W3
      ring
    have g1 : W1 c k n t 1 - q0 * W1 c k n t 0 = E1 * JJ c 1 (-(1 / 2)) t + t * JJ c 1 (-(3 / 2)) t
        + -(q0 * E1) * JJ c 0 (-(1 / 2)) t + -(q0 * t) * JJ c 0 (-(3 / 2)) t := by
      unfold W1
      ring
    rw [g3, g1]
    unfold JJ
    rw [← h3, ← h1, ← sint_cmul, ← sint_cmul]
    have a4 : ∀ {f1 f2 f3 f4 : V N → ℝ} (a1 a2 a3 a4 : ℝ), CS f1 → CS f2 → CS f3 → CS f4 →
        CS fun x => a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x := fun a1 a2 a3 a4 h1 h2 h3 h4 =>
      (((h1.cmul a1).plus (h2.cmul a2)).plus (h3.cmul a3)).plus (h4.cmul a4)
    rw [← sint_sub ((a4 _ _ _ _ (cs 1 _) (cs 1 _) (cs 0 _) (cs 0 _)).cmul _) ((a4 _ _ _ _ (cs 1 _) (cs 1 _) (cs 0 _) (cs 0 _)).cmul _),
      ← sint_cmul]
    refine sint_congr fun x hx => ?_
    have hw := w_pos hc ht hx
    have r3 : (1 + (t - 1) * qq c x) ^ (-(3 / 2) : ℝ) = (1 + (t - 1) * qq c x) ^ (-(5 / 2) : ℝ) * (1 + (t - 1) * qq c x) := by
      rw [← Real.rpow_add_one hw.ne']
      norm_num
    have r1 : (1 + (t - 1) * qq c x) ^ (-(1 / 2) : ℝ)
        = (1 + (t - 1) * qq c x) ^ (-(5 / 2) : ℝ) * (1 + (t - 1) * qq c x) * (1 + (t - 1) * qq c x) := by
      rw [← r3, ← Real.rpow_add_one hw.ne']
      norm_num
    rw [r1, r3, hz]
    ring
  have hpos : 0 < sint fun x : V N => (1 - t) ^ 2 * (E1 * E3 * z * (1 + (t - 1) * qq c x) + E1 * E2 * t * (z + (1 + (t - 1) * qq c x)) + E2 * t ^ 2)
          * (qq c x - q0) ^ 2 * (1 + (t - 1) * qq c x) ^ (-(5 / 2) : ℝ) := by
    have cc : 0 < (1 - t) ^ 2 * (E2 * t ^ 2) * (1 + t) ^ (-(5 / 2) : ℝ) :=
      mul_pos (mul_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 ht1.symm)).symm) (by positivity)) (Real.rpow_pos_of_pos (by linarith) _)
    refine (mul_pos cc hvar).trans_le ?_
    rw [← sint_cmul]
    have cqq : CS fun x : V N => qq c x := CS.of (qq_smooth (m := 1) c).continuous
    have cw : CS fun x : V N => 1 + (t - 1) * qq c x := continuous_const.add (continuous_const.mul cqq)
    have cr : CS fun x : V N => (1 + (t - 1) * qq c x) ^ (-(5 / 2) : ℝ) := by
      have h := cs 0 (-(5 / 2))
      simpa only [pow_zero, one_mul] using h
    refine sint_mono ?_ ?_ fun x hx => ?_
    · exact ((((cq 2).cmul _).plus ((cq 1).cmul _)).plus ((cq 0).cmul _) |>.plus ((cq 0).cmul _)).cmul _
    · exact ((continuous_const.mul (((continuous_const.mul cw).add (continuous_const.mul (continuous_const.add cw))).add
        continuous_const)).mul ((cqq.sub continuous_const).pow 2)).mul cr
    · have hw := w_pos hc ht hx
      have b1 := qq_nonneg hc x
      have b2 := qq_le hc x
      rw [hx, one_pow] at b2
      have hw2 : 1 + (t - 1) * qq c x ≤ 1 + t := by nlinarith
      have hr : (1 + t) ^ (-(5 / 2) : ℝ) ≤ (1 + (t - 1) * qq c x) ^ (-(5 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_nonpos hw hw2 (by norm_num)
      have hr0 : 0 ≤ (1 + t) ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
      have e : 1 * qq c x ^ 2 + -(2 * q0) * qq c x ^ 1 + q0 ^ 2 * qq c x ^ 0 + 0 * qq c x ^ 0 = (qq c x - q0) ^ 2 := by ring
      rw [e]
      have hK : E2 * t ^ 2 ≤ E1 * E3 * z * (1 + (t - 1) * qq c x) + E1 * E2 * t * (z + (1 + (t - 1) * qq c x)) + E2 * t ^ 2 := by
        have := mul_nonneg (mul_nonneg (mul_nonneg p1 p3) w0.le) hw.le
        have := mul_nonneg (mul_nonneg (mul_nonneg p1 p2.le) ht.le) (add_pos w0 hw).le
        linarith
      have s1 : 0 ≤ (1 - t) ^ 2 * (qq c x - q0) ^ 2 := by positivity
      have s2 := mul_le_mul hK hr hr0 ((by positivity : 0 ≤ E2 * t ^ 2).trans hK)
      calc _ = ((1 - t) ^ 2 * (qq c x - q0) ^ 2) * (E2 * t ^ 2 * (1 + t) ^ (-(5 / 2) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left s2 s1
        _ = _ := by ring
  rw [← key, hq, sub_self, mul_zero, sub_zero] at hpos
  have r0 : 0 < (E1 * z + t) * z := mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg p1 w0.le) ht) w0
  have e : (1 - t) * (W3 c k n t 1 / W3 c k n t 0 - q0)
      = (1 - t) * (((E1 * z + t) * z) * (W3 c k n t 1 - q0 * W3 c k n t 0)) / (((E1 * z + t) * z) * W3 c k n t 0) := by
    have := q3.ne'
    have := r0.ne'
    field_simp
    ring
  rw [e]
  exact div_pos hpos (mul_pos r0 q3)

/-- 規格化した全スカラー曲率（定義、定数倍を除く） -/
noncomputable def FF (c : Fin N → ℝ) (κ n t : ℝ) : ℝ := t ^ (-(κ / n)) * SS c κ n t * JJ c 0 (1 / 2) t ^ (-((n - 2) / n))

theorem SS_deriv (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) (κ n : ℝ) : HasDerivAt (SS c κ n) (SS' c κ n t) t := by
  have d1 := JJ_deriv hc 0 (-(1 / 2)) ht
  have d3 := JJ_deriv hc 0 (-(3 / 2)) ht
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num] at d1
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num] at d3
  have it := hasDerivAt_id' t
  have a1 : HasDerivAt (eE1 κ n) (κ - 1) t := ((it.const_mul (κ - 1)).add_const (n - κ)).congr_deriv (mul_one _)
  have a2 : HasDerivAt (eE2 κ n) ((κ - 1) * (κ - 2) * t + (κ - 1) * (n - κ)) t := by
    refine ((((it.pow 2).const_mul ((κ - 1) * (κ - 2) / 2)).add (it.const_mul ((κ - 1) * (n - κ)))).add_const
      ((n - κ) * (n - κ - 1) / 2)).congr_deriv ?_
    push_cast
    ring
  refine ((a2.mul d1).add ((a1.mul it).mul d3)).congr_deriv ?_
  unfold SS'
  simp only [zero_add]
  ring

/-- 定理（重）：F の微分 -/
theorem F_deriv (hc : ∀ i, c i = 0 ∨ c i = 1) (ht : 0 < t) {κ n : ℝ} (hn : 2 < n) (hκ : ∑ i, c i = κ) (hN : (N : ℝ) = n + 1)
    (hS : SS c κ n t ≠ 0) (hV : 0 < JJ c 0 (1 / 2) t) :
    HasDerivAt (FF c κ n) (-(FF c κ n t * ((n - 2) / (2 * t)) * (W3 c κ n t 1 / W3 c κ n t 0 - W1 c κ n t 1 / W1 c κ n t 0))) t := by
  obtain ⟨r1, r2, r3, r4⟩ := four_rel hc ht hκ hN
  have dV := JJ_deriv hc 0 (1 / 2) ht
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, zero_add] at dV
  have h := (((hasDerivAt_id' t).rpow_const (p := -(κ / n)) (Or.inl ht.ne')).mul (SS_deriv hc ht κ n)).mul
    (dV.rpow_const (p := -((n - 2) / n)) (Or.inl hV.ne'))
  refine h.congr_deriv ?_
  beta_reduce
  rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one hV.ne']
  have w1 : W1 c κ n t 0 = n * JJ c 0 (1 / 2) t := r1.symm
  have w3 : W3 c κ n t 0 = (n - 2) * SS c κ n t / 3 := by linarith
  have s' : SS' c κ n t = (κ * SS c κ n t - 3 * W3 c κ n t 1) / (2 * t) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have v' : JJ c 1 (-(1 / 2)) t = (κ * JJ c 0 (1 / 2) t - W1 c κ n t 1) / t := by
    rw [eq_div_iff ht.ne']
    linarith
  unfold FF
  rw [w1, w3, s', v']
  generalize JJ c 0 (1 / 2) t ^ (-((n - 2) / n)) = B
  generalize t ^ (-(κ / n)) = A
  generalize SS c κ n t = S at hS ⊢
  generalize JJ c 0 (1 / 2) t = v at hV ⊢
  have h1 := hV.ne'
  have h2 : n ≠ 0 := by linarith
  have h3 : n - 2 ≠ 0 := by linarith
  have h4 := ht.ne'
  field_simp
  ring

end integrals

end CFT.SphereVar

