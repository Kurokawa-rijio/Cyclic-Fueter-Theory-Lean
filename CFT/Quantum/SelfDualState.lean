/-
  XV.13 の部品（C）：ゲージ場を全部動かしたときの、0 でない厳密な状態（自己双対の状態）。

  出発点は因数分解 E² + B² = (E − iB)(E + iB)。応力の全成分は F⁺ = E + iB と F⁻ = E − iB の積になる（`stress_factor`）。
  だから F⁺ を消す状態では、F⁺ を右に置く順序で、ゲージ場のエネルギー・運動量の密度が 0 になる。
  球対称な SU(2) の場 (w = u + iv, a) では
    S[u, v, a] = ∫(a(1 − |w|²) + Im(w̄ w′)) dx、 Ψ = exp(kS)、 k = ℓ²/ħ
  がその状態で、次が成り立つ：
  * (Π[h] + iℓ²·B[h])Ψ = 0（`self_dual`）。h は u, v, a の任意の変化、Π = −iħδ、B[h] は磁場の側（2 Im Dw, −2 Re Dw, 1 − |w|²）。
  * 2 階の式：a の方向と、共変的に一定の向き（θ′ = a）の u, v の方向では、点をならした形で (Π[h]² + ℓ⁴B[h]²)Ψ = 0
    （`energy_a`・`energy_w`）。ならした形では δ(0) の項は出ない。ならす幅を 0 にする極限は、ここでは示していない。
  * Gauss の拘束と、座標の取りかえの拘束（`gauss`・`diffeo`）。
  重力の側は、質量 m の真空の解（`MassAct.wave` の q = 0）を掛ける（`total_state`）。
  範囲：
  * 重力の側は、質量 m を止めた一階の形の式の解。元の 2 階の拘束を自然な順序で掛けると δ(0) の項が残る。`MassAct.Dom` の中だけ。
  * 規格化できず、ゲージ場の基底状態ではない（ゲージ場だけの場合は既知：E. Witten, gr-qc/0306083）。大きなゲージ変換では不変でない。
  * 応力が 0 なので、帽子や首（応力が 0 でない）を表す状態ではない。F⁺ で消える状態は、どれもそうである。
-/
import CFT.Quantum.MassActionSolve

set_option maxHeartbeats 1000000

namespace CFT.SelfDual

open Filter Topology MeasureTheory Set

/-! ### 応力は F⁺ と F⁻ の積 -/

/-- 一つの色の電場と磁場について、エネルギー、運動量、応力の全成分は F⁺ = E + iB と F⁻ = E − iB の積 -/
theorem stress_factor (E B : Fin 3 → ℂ) :
    let P : Fin 3 → ℂ := fun i => E i + Complex.I * B i
    let M : Fin 3 → ℂ := fun i => E i - Complex.I * B i
    (∑ i, (E i ^ 2 + B i ^ 2) = ∑ i, P i * M i) ∧
    (E 1 * B 2 - E 2 * B 1 = Complex.I / 2 * (P 1 * M 2 - P 2 * M 1) ∧ E 2 * B 0 - E 0 * B 2 = Complex.I / 2 * (P 2 * M 0 - P 0 * M 2) ∧
      E 0 * B 1 - E 1 * B 0 = Complex.I / 2 * (P 0 * M 1 - P 1 * M 0)) ∧
    ∀ i j, E i * E j + B i * B j = (P i * M j + P j * M i) / 2 := by
  intro P M
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, ⟨?_, ?_, ?_⟩, fun i j => ?_⟩
  · linear_combination (B i ^ 2) * Complex.I_mul_I
  · linear_combination (E 1 * B 2 - E 2 * B 1) * Complex.I_mul_I
  · linear_combination (E 2 * B 0 - E 0 * B 2) * Complex.I_mul_I
  · linear_combination (E 0 * B 1 - E 1 * B 0) * Complex.I_mul_I
  · linear_combination (B i * B j) * Complex.I_mul_I

/-! ### 球対称な場 -/

/-- 球対称なゲージ場 w = u + iv、a（と u, v の微分） -/
structure Fd where
  u : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  u1 : ℝ → ℝ
  v1 : ℝ → ℝ
  hu : ∀ x, HasDerivAt u (u1 x) x
  hv : ∀ x, HasDerivAt v (v1 x) x
  cu : Continuous u1
  cv : Continuous v1
  ca : Continuous a

theorem Fd.c0 (z : Fd) : Continuous z.u := continuous_iff_continuousAt.mpr fun x => (z.hu x).continuousAt
theorem Fd.c1 (z : Fd) : Continuous z.v := continuous_iff_continuousAt.mpr fun x => (z.hv x).continuousAt

/-- z + e·h -/
def Fd.add (z h : Fd) (e : ℝ) : Fd where
  u := fun x => z.u x + e * h.u x
  v := fun x => z.v x + e * h.v x
  a := fun x => z.a x + e * h.a x
  u1 := fun x => z.u1 x + e * h.u1 x
  v1 := fun x => z.v1 x + e * h.v1 x
  hu := fun x => (z.hu x).add ((h.hu x).const_mul e)
  hv := fun x => (z.hv x).add ((h.hv x).const_mul e)
  cu := z.cu.add (continuous_const.mul h.cu)
  cv := z.cv.add (continuous_const.mul h.cv)
  ca := z.ca.add (continuous_const.mul h.ca)

/-- S = ∫(a(1 − |w|²) + Im(w̄ w′))（定義） -/
noncomputable def S (p q : ℝ) (z : Fd) : ℝ := ∫ x in p..q, (z.a x * (1 - z.u x ^ 2 - z.v x ^ 2) + (z.u x * z.v1 x - z.v x * z.u1 x))

/-- 磁場の側 B[h] = ∫(2h_u·Im Dw − 2h_v·Re Dw + h_a(1 − |w|²))、Dw = w′ − iaw（定義） -/
noncomputable def Bm (p q : ℝ) (z h : Fd) : ℝ :=
  ∫ x in p..q, (2 * h.u x * (z.v1 x - z.a x * z.u x) - 2 * h.v x * (z.u1 x + z.a x * z.v x) + h.a x * (1 - z.u x ^ 2 - z.v x ^ 2))

/-- 端で変化が 0 -/
def End0 (p q : ℝ) (h : Fd) : Prop := h.u p = 0 ∧ h.v p = 0 ∧ h.u q = 0 ∧ h.v q = 0

/-- S の、e についての厳密な展開 -/
theorem S_expand (p q : ℝ) (z h : Fd) (h0 : End0 p q h) (e : ℝ) :
    S p q (z.add h e) = S p q z + e * Bm p q z h
      + e ^ 2 * (∫ x in p..q, (h.u x * h.v1 x - h.v x * h.u1 x - z.a x * (h.u x ^ 2 + h.v x ^ 2) - 2 * h.a x * (z.u x * h.u x + z.v x * h.v x)))
      - e ^ 3 * ∫ x in p..q, h.a x * (h.u x ^ 2 + h.v x ^ 2) := by
  have a0 := z.c0
  have a1 := z.c1
  have a2 := z.cu
  have a3 := z.cv
  have a4 := z.ca
  have b0 := h.c0
  have b1 := h.c1
  have b2 := h.cu
  have b3 := h.cv
  have b4 := h.ca
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume p q := fun hf => hf.intervalIntegrable _ _
  -- 部分積分：∫(u h_v′ − v h_u′) を h の微分を含まない形に
  have T : ∫ x in p..q, (z.u x * h.v1 x + z.u1 x * h.v x - (z.v x * h.u1 x + z.v1 x * h.u x)) = 0 := by
    have F : ∀ x ∈ uIcc p q, HasDerivAt (fun x => z.u x * h.v x - z.v x * h.u x) (z.u x * h.v1 x + z.u1 x * h.v x - (z.v x * h.u1 x + z.v1 x * h.u x)) x :=
      fun x _ => (((z.hu x).mul (h.hv x)).sub ((z.hv x).mul (h.hu x))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt F (ii (by fun_prop)), h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    ring
  unfold S Bm Fd.add
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), ← sub_eq_zero, ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
  rw [← mul_zero e, ← T, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce
  ring

/-- Ψ = exp(kS)（定義） -/
noncomputable def Psi (k p q : ℝ) (z : Fd) : ℂ := ((Real.exp (k * S p q z) : ℝ) : ℂ)

theorem psi_ne (k p q : ℝ) (z : Fd) : Psi k p q z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem poly_deriv (A B C D : ℝ) : HasDerivAt (fun e : ℝ => A + e * B + e ^ 2 * C - e ^ 3 * D) B 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const C)).sub (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const D)
  refine h.congr_deriv ?_
  simp

/-- 汎関数微分：Ψ の h 方向の微分は k·B[h]·Ψ -/
theorem psi_deriv (k p q : ℝ) (z h : Fd) (h0 : End0 p q h) :
    HasDerivAt (fun e : ℝ => Psi k p q (z.add h e)) ((k * Bm p q z h : ℝ) * Psi k p q z) 0 := by
  have h1 := (poly_deriv (S p q z) (Bm p q z h)
    (∫ x in p..q, (h.u x * h.v1 x - h.v x * h.u1 x - z.a x * (h.u x ^ 2 + h.v x ^ 2) - 2 * h.a x * (z.u x * h.u x + z.v x * h.v x)))
    (∫ x in p..q, h.a x * (h.u x ^ 2 + h.v x ^ 2)))
  have h2 := ((h1.const_mul k).exp).ofReal_comp
  have e1 : (fun e : ℝ => Psi k p q (z.add h e)) = _ := funext fun e => by
    unfold Psi
    rw [S_expand p q z h h0 e]
  rw [e1]
  refine h2.congr_deriv ?_
  unfold Psi
  push_cast
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, sub_zero]
  ring

/-- 自己双対の式：(Π[h] + iℓ²B[h])Ψ = 0（k = ℓ²/ħ、Π[h] = −iħ·(h 方向の微分)） -/
theorem self_dual {hb : ℝ} (hh : hb ≠ 0) (l p q : ℝ) (z h : Fd) (h0 : End0 p q h) :
    -Complex.I * hb * deriv (fun e : ℝ => Psi (l ^ 2 / hb) p q (z.add h e)) 0 + Complex.I * l ^ 2 * (Bm p q z h : ℝ) * Psi (l ^ 2 / hb) p q z = 0 := by
  rw [(psi_deriv _ p q z h h0).deriv]
  have : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast
  field_simp
  ring

/-- S が e について 1 次なら、2 階の拘束が厳密に成り立つ -/
theorem second {hb : ℝ} (hh : hb ≠ 0) (l p q : ℝ) (z h : Fd) (L : ∀ e, S p q (z.add h e) = S p q z + e * Bm p q z h) :
    (-Complex.I * hb) ^ 2 * iteratedDeriv 2 (fun e : ℝ => Psi (l ^ 2 / hb) p q (z.add h e)) 0
      + l ^ 4 * (Bm p q z h : ℝ) ^ 2 * Psi (l ^ 2 / hb) p q z = 0 := by
  set k := l ^ 2 / hb with hk
  have d1 : ∀ e : ℝ, HasDerivAt (fun e : ℝ => Psi k p q (z.add h e)) ((k * Bm p q z h : ℝ) * Psi k p q (z.add h e)) e := fun e => by
    have g : HasDerivAt (fun e : ℝ => S p q z + e * Bm p q z h) (Bm p q z h) e := by
      simpa using ((hasDerivAt_id e).mul_const (Bm p q z h)).const_add (S p q z)
    have g2 := ((g.const_mul k).exp).ofReal_comp
    have e1 : (fun e : ℝ => Psi k p q (z.add h e)) = _ := funext fun e => by
      unfold Psi
      rw [L e]
    rw [e1]
    refine g2.congr_deriv ?_
    unfold Psi
    rw [L e]
    push_cast
    ring
  have e2 : deriv (fun e : ℝ => Psi k p q (z.add h e)) = fun e : ℝ => ((k * Bm p q z h : ℝ) : ℂ) * Psi k p q (z.add h e) := funext fun e => (d1 e).deriv
  have z0 : Psi k p q (z.add h 0) = Psi k p q z := by
    unfold Psi
    rw [L 0, zero_mul, add_zero]
  rw [iteratedDeriv_succ, iteratedDeriv_one, e2, ((d1 0).const_mul _).deriv, z0]
  have hc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have kc : (hb : ℂ) * k = l ^ 2 := by
    rw [hk]
    push_cast
    field_simp
  push_cast
  linear_combination (-(((Bm p q z h : ℝ) : ℂ) ^ 2 * Psi k p q z * (hb * k + l ^ 2))) * kc + (hb : ℂ) ^ 2 * k ^ 2 * ((Bm p q z h : ℝ) : ℂ) ^ 2 * Psi k p q z * Complex.I_mul_I

/-- 電場の向き（a の変化）：(E[h]² + ℓ⁴B[h]²)Ψ = 0 -/
theorem energy_a {hb : ℝ} (hh : hb ≠ 0) (l p q : ℝ) (z h : Fd) (hu : h.u = fun _ => 0) (hv : h.v = fun _ => 0) :
    (-Complex.I * hb) ^ 2 * iteratedDeriv 2 (fun e : ℝ => Psi (l ^ 2 / hb) p q (z.add h e)) 0
      + l ^ 4 * (Bm p q z h : ℝ) ^ 2 * Psi (l ^ 2 / hb) p q z = 0 := by
  refine second hh l p q z h fun e => ?_
  have u1 : h.u1 = fun _ => 0 := funext fun x => (h.hu x).unique (by rw [hu]; exact hasDerivAt_const x 0)
  have v1 : h.v1 = fun _ => 0 := funext fun x => (h.hv x).unique (by rw [hv]; exact hasDerivAt_const x 0)
  rw [S_expand p q z h ⟨by rw [hu], by rw [hv], by rw [hu], by rw [hv]⟩ e, hu, hv, u1, v1]
  simp

/-- 共変的に一定の向き（θ′ = a）の w の変化（定義） -/
noncomputable def cov (z : Fd) (f f1 θ : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f1 x) x) (cf : Continuous f1) (hθ : ∀ x, HasDerivAt θ (z.a x) x) : Fd where
  u := fun x => f x * Real.cos (θ x)
  v := fun x => f x * Real.sin (θ x)
  a := fun _ => 0
  u1 := fun x => f1 x * Real.cos (θ x) + f x * (-Real.sin (θ x) * z.a x)
  v1 := fun x => f1 x * Real.sin (θ x) + f x * (Real.cos (θ x) * z.a x)
  hu := fun x => (hf x).mul ((hθ x).cos)
  hv := fun x => (hf x).mul ((hθ x).sin)
  cu := by
    have h1 : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have h2 : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
    have h3 := z.ca
    fun_prop
  cv := by
    have h1 : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have h2 : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
    have h3 := z.ca
    fun_prop
  ca := continuous_const

/-- w の向き：共変的に一定の向きでは (Π[h]² + ℓ⁴B[h]²)Ψ = 0。同じ点での 2 階微分の余りは出ない -/
theorem energy_w {hb : ℝ} (hh : hb ≠ 0) (l p q : ℝ) (z : Fd) (f f1 θ : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f1 x) x) (cf : Continuous f1)
    (hθ : ∀ x, HasDerivAt θ (z.a x) x) (hp : f p = 0) (hq : f q = 0) :
    (-Complex.I * hb) ^ 2 * iteratedDeriv 2 (fun e : ℝ => Psi (l ^ 2 / hb) p q (z.add (cov z f f1 θ hf cf hθ) e)) 0
      + l ^ 4 * (Bm p q z (cov z f f1 θ hf cf hθ) : ℝ) ^ 2 * Psi (l ^ 2 / hb) p q z = 0 := by
  refine second hh l p q z _ fun e => ?_
  have e0 : End0 p q (cov z f f1 θ hf cf hθ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cov, hp, hq]
  rw [S_expand p q z _ e0 e]
  have q0 : ∀ x, (cov z f f1 θ hf cf hθ).u x * (cov z f f1 θ hf cf hθ).v1 x - (cov z f f1 θ hf cf hθ).v x * (cov z f f1 θ hf cf hθ).u1 x
      - z.a x * ((cov z f f1 θ hf cf hθ).u x ^ 2 + (cov z f f1 θ hf cf hθ).v x ^ 2)
      - 2 * (cov z f f1 θ hf cf hθ).a x * (z.u x * (cov z f f1 θ hf cf hθ).u x + z.v x * (cov z f f1 θ hf cf hθ).v x) = 0 := fun x => by
    simp only [cov]
    ring
  have q1 : ∀ x, (cov z f f1 θ hf cf hθ).a x * ((cov z f f1 θ hf cf hθ).u x ^ 2 + (cov z f f1 θ hf cf hθ).v x ^ 2) = 0 := fun x => by
    simp only [cov]
    ring
  simp only [q0, q1, intervalIntegral.integral_zero, mul_zero, add_zero, sub_zero]

/-- Gauss の拘束：w → e^{iφ}w、a → a + φ′ の方向の微分は 0 -/
theorem gauss (k p q : ℝ) (z h : Fd) (φ φ1 : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ1 x) x) (cφ : Continuous φ1) (hp : φ p = 0) (hq : φ q = 0)
    (hu : h.u = fun x => -(φ x * z.v x)) (hv : h.v = fun x => φ x * z.u x) (ha : h.a = φ1) :
    HasDerivAt (fun e : ℝ => Psi k p q (z.add h e)) 0 0 := by
  have e0 : End0 p q h := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hu, hv, hp, hq]
  have c0 := z.c0
  have c1 := z.c1
  have c2 := z.cu
  have c3 := z.cv
  have c4 := z.ca
  have cp : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have B0 : Bm p q z h = 0 := by
    unfold Bm
    rw [hu, hv, ha]
    have F : ∀ x ∈ uIcc p q, HasDerivAt (fun x => φ x * (1 - z.u x ^ 2 - z.v x ^ 2))
        (2 * -(φ x * z.v x) * (z.v1 x - z.a x * z.u x) - 2 * (φ x * z.u x) * (z.u1 x + z.a x * z.v x) + φ1 x * (1 - z.u x ^ 2 - z.v x ^ 2)) x := fun x _ => by
      refine ((hφ x).mul ((((z.hu x).pow 2).const_sub 1).sub ((z.hv x).pow 2))).congr_deriv ?_
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt F (Continuous.intervalIntegrable (by fun_prop) _ _), hp, hq]
    ring
  have := psi_deriv k p q z h e0
  rwa [B0, mul_zero, Complex.ofReal_zero, zero_mul] at this

/-- 座標の取りかえの拘束：w → w + eξw′、a → a + e(ξa)′ の方向の微分は 0 -/
theorem diffeo (k p q : ℝ) (z h : Fd) (ξ ξ1 a1 : ℝ → ℝ) (hξ : ∀ x, HasDerivAt ξ (ξ1 x) x) (cξ : Continuous ξ1) (h1 : ∀ x, HasDerivAt z.a (a1 x) x) (ca : Continuous a1)
    (hp : ξ p = 0) (hq : ξ q = 0) (hu : h.u = fun x => ξ x * z.u1 x) (hv : h.v = fun x => ξ x * z.v1 x) (ha : h.a = fun x => ξ1 x * z.a x + ξ x * a1 x) :
    HasDerivAt (fun e : ℝ => Psi k p q (z.add h e)) 0 0 := by
  have e0 : End0 p q h := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hu, hv, hp, hq]
  have c0 := z.c0
  have c1 := z.c1
  have c2 := z.cu
  have c3 := z.cv
  have c4 := z.ca
  have cp : Continuous ξ := continuous_iff_continuousAt.mpr fun x => (hξ x).continuousAt
  have B0 : Bm p q z h = 0 := by
    unfold Bm
    rw [hu, hv, ha]
    have F : ∀ x ∈ uIcc p q, HasDerivAt (fun x => ξ x * z.a x * (1 - z.u x ^ 2 - z.v x ^ 2))
        (2 * (ξ x * z.u1 x) * (z.v1 x - z.a x * z.u x) - 2 * (ξ x * z.v1 x) * (z.u1 x + z.a x * z.v x) + (ξ1 x * z.a x + ξ x * a1 x) * (1 - z.u x ^ 2 - z.v x ^ 2)) x := fun x _ => by
      refine (((hξ x).mul (h1 x)).mul ((((z.hu x).pow 2).const_sub 1).sub ((z.hv x).pow 2))).congr_deriv ?_
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt F (Continuous.intervalIntegrable (by fun_prop) _ _), hp, hq]
    ring
  have := psi_deriv k p q z h e0
  rwa [B0, mul_zero, Complex.ofReal_zero, zero_mul] at this

/-- XV.13 の部品：重力の真空の解（質量 m、q = 0）と自己双対の状態の積。重力の側は一階の形の式、ゲージ場の側は自己双対の式をみたす。0 でない。
    2 階の拘束、Gauss、座標の取りかえについては、積としては述べていない。`Fld` の W の成分は使わない（w は `Fd` の側） -/
theorem total_state {hb : ℝ} (hh : hb ≠ 0) (m l : ℝ) {p q : ℝ} (h01 : p ≤ q) :
    let Φ : CFT.Canon.Fld → Fd → ℂ := fun y z => MassAct.wave m 0 hb p q y * Psi (l ^ 2 / hb) p q z
    (∀ z, MassAct.FirstOrder m 0 hb p q fun y => Φ y z) ∧
    (∀ y z h, End0 p q h → -Complex.I * hb * deriv (fun e : ℝ => Φ y (z.add h e)) 0 + Complex.I * l ^ 2 * (Bm p q z h : ℝ) * Φ y z = 0) ∧
    ∀ y z, Φ y z ≠ 0 := by
  intro Φ
  refine ⟨fun z y D δ hδ => ?_, fun y z h h0 => ?_, fun y z => ?_⟩
  · have k := (MassAct.quantum_solution h01 hb (m := m) (q := 0) y D δ hδ).mul_const (Psi (l ^ 2 / hb) p q z)
    refine k.congr_deriv ?_
    show _ = _ * (MassAct.wave m 0 hb p q y * Psi (l ^ 2 / hb) p q z)
    ring
  · have s := self_dual hh l p q z h h0
    have d := (psi_deriv (l ^ 2 / hb) p q z h h0)
    rw [d.deriv] at s
    rw [show (fun e : ℝ => Φ y (z.add h e)) = fun e : ℝ => MassAct.wave m 0 hb p q y * Psi (l ^ 2 / hb) p q (z.add h e) from rfl,
      (d.const_mul (MassAct.wave m 0 hb p q y)).deriv]
    show _ + _ * (MassAct.wave m 0 hb p q y * Psi (l ^ 2 / hb) p q z) = 0
    linear_combination MassAct.wave m 0 hb p q y * s
  · refine mul_ne_zero ?_ (psi_ne _ _ _ _)
    unfold MassAct.wave
    exact Complex.exp_ne_zero _

end CFT.SelfDual
