/-
  土台①の 8 段目：スカラー場（Higgs・ディラトン）と宇宙項の、四元数の積の形。球対称の重力の接続が捩れ 0 であること。

  スカラー場の共変微分を枠で見た成分を v_a（色ごと）とし、X = Σ_a η_a v_a B_a とおく。
    1. `scalar_stress`：X B̄_d X = −2 Σ_c η_c T_dc B_c、T_dc = v_d v_c − (1/2) η_dc Σ η v²（ゲージ場の 𝔉 B_d 𝔉† と同じ形）
    2. `einstein_matter_iff`：第 1 Bianchi のもとで、G + Λη = κ(Σ T^YM + Σ T^Φ) ⇔
         ⋆(F∧E)_d = −(I/4) η_d (κ(Σ 𝔉 B_d 𝔉† + Σ X B̄_d X) + 2Λ B_d)
    3. `scalar_dirac`：Σ_x η_x B̄_x ∇_x X のスカラー部分は −Σ_x η_x (∇_x v)_x。`dv` に共変微分の値を入れると −□Φ になり、
       源のない □Φ = 0 はこれが 0 と同じ（∇ の構成と場の方程式は定理にしていない）
    4. `spherical_torsion_free`：`SphericalConnection` の重力の接続（U = R_r/A、V = R_t/N、a₀ = N_r/(2A)、a₁ = A_t/(2N)）は、
       枠 diag(N, A, R, R sin θ) について捩れ 0（実際の偏微分）
    5. `ymA_color`：ゲージ場の接続 `YMAnsatz.ymA` は、q の接続の成分 `cp W` の色の成分

  断り：1〜3 は 1 点の値についての代数。作用、ポテンシャル、κ、Λ の値は入力。ポテンシャル V(Φ) は、Λ の項に κV を足した形で入る（定理にはしていない）
-/
import CFT.Foundations.SphericalFieldEquations

set_option maxHeartbeats 2000000

namespace CFT.QSphere

open Real Quaternion CFT.QEinstein CFT.EYMD

/-- X = Σ_a η_a v_a B_a -/
def Xq (v : Fin 4 → ℝ) : ℍ[ℂ] := vec fun a => eta a * v a

/-- スカラー場の応力 v_d v_c − (1/2) η_dc Σ_i η_i v_i² -/
noncomputable def TS (v : Fin 4 → ℝ) (d c : Fin 4) : ℝ := v d * v c - (if d = c then eta d else 0) / 2 * ∑ i, eta i * v i ^ 2

theorem scalar_stress (v : Fin 4 → ℝ) (d : Fin 4) : Xq v * star (B d) * Xq v = vec fun c => -2 * eta c * TS v d c := by
  fin_cases d <;> ext <;> apply Complex.ext <;> simp [Xq, B, vec, TS, eta, Fin.sum_univ_four] <;> ring

theorem einstein_matter_iff {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p q : Fin 4 → Fin 4 → Fin 3 → ℝ} (hp : ∀ a b n, p a b n = -p b a n)
    (hq : ∀ a b n, q a b n = -q b a n) (hB : ∀ d, dual (FE p q) d = dual (EF p q) d) (κ Λ : ℝ) (e b : ι → Fin 3 → ℝ) (v : ι' → Fin 4 → ℝ) :
    (∀ d c, G p q d c + Λ * (if d = c then eta d else 0) = κ * (∑ i, T (e i) (b i) d c + ∑ i, TS (v i) d c)) ↔
      ∀ d, dual (FE p q) d = (-(Complex.I / 4) * (eta d : ℝ)) •
        ((κ : ℂ) • (∑ i, CFT.QEinstein.im (e i) (b i) * B d * dag (CFT.QEinstein.im (e i) (b i)) + ∑ i, Xq (v i) * star (B d) * Xq (v i))
          + ((2 * Λ : ℝ) : ℂ) • B d) := by
  have e0 : ∀ d, eta d ≠ 0 := by intro d; fin_cases d <;> simp [eta]
  have I0 : (Complex.I / 2) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  have bd : ∀ d, B d = vec fun c => if d = c then 1 else 0 := by
    intro d; fin_cases d <;> ext <;> apply Complex.ext <;> simp [B, vec]
  have R : ∀ d, (-(Complex.I / 4) * (eta d : ℝ)) •
        ((κ : ℂ) • (∑ i, CFT.QEinstein.im (e i) (b i) * B d * dag (CFT.QEinstein.im (e i) (b i)) + ∑ i, Xq (v i) * star (B d) * Xq (v i))
          + ((2 * Λ : ℝ) : ℂ) • B d)
      = (Complex.I / 2) • vec (fun c => eta d * eta c * (κ * (∑ i, T (e i) (b i) d c + ∑ i, TS (v i) d c) - Λ * (if d = c then eta d else 0))) := by
    intro d
    have e2 : ∀ c, eta c * eta c = 1 := by intro c; fin_cases c <;> simp [eta]
    simp only [stress_product, scalar_stress]
    rw [vec_sum, vec_sum, vec_add, bd d, vec_smul, vec_smul, vec_add]
    have k : (-(Complex.I / 4) * (eta d : ℝ)) = (Complex.I / 2) * ((-(1 / 2) * eta d : ℝ) : ℂ) := by push_cast; ring
    rw [k, ← smul_smul, vec_smul]
    congr 2
    funext c
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    by_cases h : d = c
    · subst h
      simp only [if_true]
      linear_combination (Λ * eta d) * e2 d
    · simp only [if_neg h]
      ring
  constructor
  · intro h d
    rw [R, einstein_of_bianchi hp hq hB]
    congr 2
    funext c
    linear_combination (eta d * eta c) * h d c
  · intro h d c
    have h1 := h d
    rw [R, einstein_of_bianchi hp hq hB] at h1
    have h2 := congrArg (fun x => (Complex.I / 2)⁻¹ • x) h1
    simp only [smul_smul, inv_mul_cancel₀ I0, one_smul] at h2
    have h3 := mul_left_cancel₀ (mul_ne_zero (e0 d) (e0 c)) (congrFun (vec_inj h2) c)
    linear_combination h3

/-- Σ_x η_x B̄_x ∇_x X のスカラー部分。dv x c は (∇_x v)_c -/
theorem scalar_dirac (dv : Fin 4 → Fin 4 → ℝ) :
    (∑ x, ((eta x : ℝ) : ℂ) • (star (B x) * Xq (dv x))).re = ((-∑ x, eta x * dv x x : ℝ) : ℂ) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  apply Complex.ext <;> simp [Xq, B, vec, eta] <;> ring

/-- ゲージ場の接続 A^a_m は、q ∈ S³ の接続 `cp W` の色の成分 -/
theorem ymA_color (W : ℝ × ℝ → ℝ) (x : X4) (a : Fin 3) (m : Fin 4) :
    CFT.YMAnsatz.ymA (W (uv x)) (sin (x 2)) (cos (x 2)) a m = color a (cp W x m) := by
  fin_cases a <;> fin_cases m <;> simp [CFT.YMAnsatz.ymA, color, cp, sep, hP, kP, k1] <;> ring

/-! ### 捩れ 0 -/

/-- 枠 e^a_n = δ_an (N, A, R, R sin θ) の (t, r) の部分と θ の部分 -/
noncomputable def hF (N A R : ℝ × ℝ → ℝ) : Fin 4 → Fin 4 → ℝ × ℝ → ℝ :=
  ![![N, fun _ => 0, fun _ => 0, fun _ => 0], ![fun _ => 0, A, fun _ => 0, fun _ => 0], ![fun _ => 0, fun _ => 0, R, fun _ => 0],
    ![fun _ => 0, fun _ => 0, fun _ => 0, R]]
noncomputable def kF : Fin 4 → Fin 4 → ℝ → ℝ := ![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, sin]]
noncomputable def fr4 (N A R : ℝ × ℝ → ℝ) (x : X4) (a n : Fin 4) : ℝ := sep (hF N A R a n) (kF a n) x

/-- `fr4` は対角の枠 `ex` -/
theorem fr4_eq (N A R : ℝ × ℝ → ℝ) (x : X4) (a n : Fin 4) : fr4 N A R x a n = if a = n then ex N A R x a else 0 := by
  fin_cases a <;> fin_cases n <;> simp [fr4, sep, hF, kF, ex, ev, k1]

/-- 重力の接続は捩れ 0：∂_m e^a_n − ∂_n e^a_m + (Ω_m e)^a_n − (Ω_n e)^a_m = 0 -/
theorem spherical_torsion_free {N A R : ℝ × ℝ → ℝ} {x : X4} {Nt Nr At Ar Rt Rr : ℝ} (hN : D1 N (uv x) Nt Nr) (hA : D1 A (uv x) At Ar)
    (hR : D1 R (uv x) Rt Rr) (N0 : N (uv x) ≠ 0) (A0 : A (uv x) ≠ 0) (a m n : Fin 4) :
    pd m (fun y => fr4 N A R y a n) x - pd n (fun y => fr4 N A R y a m) x
      + (∑ b, CFT.QEinstein.Om (cp (gU A R) x m) (cq (gV N R) (ga0 N A) (ga1 N A) x m) a b * fr4 N A R x b n
        - ∑ b, CFT.QEinstein.Om (cp (gU A R) x n) (cq (gV N R) (ga0 N A) (ga1 N A) x n) a b * fr4 N A R x b m) = 0 := by
  have H : ∀ a n, D1 (hF N A R a n) (uv x)
      ((![![Nt, 0, 0, 0], ![0, At, 0, 0], ![0, 0, Rt, 0], ![0, 0, 0, Rt]] : Fin 4 → Fin 4 → ℝ) a n)
      ((![![Nr, 0, 0, 0], ![0, Ar, 0, 0], ![0, 0, Rr, 0], ![0, 0, 0, Rr]] : Fin 4 → Fin 4 → ℝ) a n) := by
    intro a n
    fin_cases a <;> fin_cases n
    exacts [hN, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, hA, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, hR,
      D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, hR]
  have Kk : ∀ a n, HasDerivAt (kF a n) ((![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, cos (x 2)]] : Fin 4 → Fin 4 → ℝ) a n) (x 2) := by
    intro a n
    fin_cases a <;> fin_cases n
    exacts [k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _,
      k1_has _, k1_has _, hasDerivAt_sin _]
  have P : ∀ m a n, pd m (fun y => fr4 N A R y a n) x = _ := fun m a n => pd_of_sep (Filter.EventuallyEq.refl _ _) (H a n) (Kk a n) m
  rw [P, P]
  have e3 : dv R (uv x) = Rr := hR.2.2
  have e4 : du R (uv x) = Rt := hR.2.1
  have e5 : dv N (uv x) = Nr := hN.2.2
  have e6 : du A (uv x) = At := hA.2.1
  simp only [Fin.sum_univ_four]
  fin_cases a <;> fin_cases m <;> fin_cases n <;>
    simp [CFT.QEinstein.Om, fr4, sep, hF, kF, cp, cq, hP, kP, hQ, kQ, k1, gU, gV, ga0, ga1, e3, e4, e5, e6] <;> (try field_simp) <;> (try ring)

end CFT.QSphere
