/-
  Q3 第10段（2026-11-25、計画の段9）：水素原子の Fock 射影の解析部分

  運動量空間のシュレディンガー方程式（原子単位、E = −p₀²/2）
      (p² + p₀²) φ(p) = (1/π²) ∫ φ(p′) / |p − p′|² d³p′
  を、Fock の立体射影 p ↦ ξ ∈ S³
      ξ₀ = (|p|² − p₀²)/S、 ξ_i = 2p₀ p_i/S、 S = p₀² + |p|²
  で S³ 上の積分方程式に書き換え、核 1/|ξ − ξ′|² の固有値から p₀ = 1/(k+1) を出す。

  (A) 射影の幾何
      * ξ は単位球面の上：Σ ξ_μ² = 1（`stereo_unit`）
      * 弦の距離：|ξ − ξ′|² = 4p₀²|p − p′|²/(S S′)（`chordal`）
      * 共形性：方向 v の微分 J v について |J v|² = (2p₀/S)²|v|²（`stereo_conformal`、
        J v が本当に微分であることは `stereo_hasDerivAt_*`）。したがって体積は
        dΩ = (2p₀/S)³ d³p、すなわち d³p = (S/(2p₀))³ dΩ。
  (B) 被積分関数の書き換え：φ = S⁻²Ψ と置くと
      S′⁻² · (1/|p − p′|²) · (S′/(2p₀))³ = (1/(2p₀ S)) · 1/|ξ − ξ′|²（`integrand_transform`）
      方程式は Ψ(ξ) = (1/(2π² p₀)) ∫ Ψ(ξ′)/|ξ − ξ′|² dΩ′ になる（`fock_equation`）。
  (C) 核の展開：チェビシェフ多項式 U_k（U₀ = 1、U₁ = 2z、U_{k+2} = 2zU_{k+1} − U_k）は
      U_k(cos γ) sin γ = sin((k+1)γ)（`U_sin`）、母関数の有限形
      (1 − 2tz + t²) Σ_{k≤N} U_k t^k = 1 − U_{N+1} t^{N+1} + U_N t^{N+2}（`U_gen_finite`）。
      |ξ − ξ′|² = 2(1 − ξ·ξ′) なので 1/|ξ − tξ′|² の展開の係数が U_k(ξ·ξ′)。
  (D) 核の固有値。帯状関数の S³ 上の積分は Funk–Hecke により
          ∫_{S³} K(ξ·η) Y_k(η) dΩ(η) = λ_k Y_k(ξ)、 λ_k = (4π/(k+1)) ∫₀^π K(cos γ) U_k(cos γ) sin²γ dγ
      （U_k(1) = k + 1。正規化は K = 1, k = 0 で体積 2π²：`funk_hecke_normalization`）。
      K(z) = 1/(2(1 − z)) について、ディリクレ核の恒等式
          sin((k+1)γ) cos(γ/2) = sin(γ/2)·D_k(γ)、 D_k = 1 + cos γ + Σ（cos の和）
      と ∫₀^π D_k = π から ∫₀^π K U_k sin² = π/2（`kernel_integral`）、
      λ_k = 2π²/(k+1)（`kernel_eigenvalue`）。
  (E) 固有値の条件：Ψ ≠ 0 なら 1 = λ_k/(2π² p₀)、すなわち p₀ = 1/(k+1)、
      E = −p₀²/2 = −1/(2n²)、n = k + 1（`fock_energy`）。

  Funk–Hecke の帯状化（S³ の測度を極角 γ で書くこと）は入力として明記する。
  それ以外の積分（ディリクレ核、sin²）は Mathlib の区間積分で計算する。
-/
import Mathlib

namespace CFT.Q3Kernel

open Real

/-! ### (A) 立体射影 -/

/-- |p|² -/
def nsq (a1 a2 a3 : ℝ) : ℝ := a1 ^ 2 + a2 ^ 2 + a3 ^ 2

/-- S = p₀² + |p|² -/
def Sden (p0 a1 a2 a3 : ℝ) : ℝ := p0 ^ 2 + nsq a1 a2 a3

theorem Sden_pos (p0 a1 a2 a3 : ℝ) (hp : p0 ≠ 0) : 0 < Sden p0 a1 a2 a3 := by
  have h1 : 0 < p0 ^ 2 := lt_of_le_of_ne (sq_nonneg p0) (Ne.symm (pow_ne_zero 2 hp))
  unfold Sden nsq
  linarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]

/-- ξ₀ -/
noncomputable def xi0 (p0 a1 a2 a3 : ℝ) : ℝ := (nsq a1 a2 a3 - p0 ^ 2) / Sden p0 a1 a2 a3
/-- ξ_i = 2p₀ a_i / S -/
noncomputable def xiI (p0 ai a1 a2 a3 : ℝ) : ℝ := 2 * p0 * ai / Sden p0 a1 a2 a3

/-- 【Q3K-1】ξ は単位球面 S³ の上にある -/
theorem stereo_unit (p0 a1 a2 a3 : ℝ) (hp : p0 ≠ 0) :
    xi0 p0 a1 a2 a3 ^ 2 + xiI p0 a1 a1 a2 a3 ^ 2 + xiI p0 a2 a1 a2 a3 ^ 2
      + xiI p0 a3 a1 a2 a3 ^ 2 = 1 := by
  have hS := (Sden_pos p0 a1 a2 a3 hp).ne'
  unfold xi0 xiI
  unfold Sden nsq at *
  field_simp
  ring

/-- 【Q3K-2】弦の距離：|ξ − ξ′|²·S·S′ = 4p₀²|p − p′|² -/
theorem chordal (p0 a1 a2 a3 b1 b2 b3 : ℝ) (hp : p0 ≠ 0) :
    ((xi0 p0 a1 a2 a3 - xi0 p0 b1 b2 b3) ^ 2
      + (xiI p0 a1 a1 a2 a3 - xiI p0 b1 b1 b2 b3) ^ 2
      + (xiI p0 a2 a1 a2 a3 - xiI p0 b2 b1 b2 b3) ^ 2
      + (xiI p0 a3 a1 a2 a3 - xiI p0 b3 b1 b2 b3) ^ 2)
      * (Sden p0 a1 a2 a3 * Sden p0 b1 b2 b3)
      = 4 * p0 ^ 2 * ((a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2) := by
  have hS := (Sden_pos p0 a1 a2 a3 hp).ne'
  have hS' := (Sden_pos p0 b1 b2 b3 hp).ne'
  unfold xi0 xiI
  unfold Sden nsq at *
  field_simp
  ring

/-- 方向 v の微分の成分 (J v)₀ = 4p₀²(a·v)/S² -/
noncomputable def J0 (p0 a1 a2 a3 v1 v2 v3 : ℝ) : ℝ :=
  4 * p0 ^ 2 * (a1 * v1 + a2 * v2 + a3 * v3) / Sden p0 a1 a2 a3 ^ 2

/-- (J v)_i = 2p₀(v_i S − 2a_i(a·v))/S² -/
noncomputable def JI (p0 ai vi a1 a2 a3 v1 v2 v3 : ℝ) : ℝ :=
  2 * p0 * (vi * Sden p0 a1 a2 a3 - 2 * ai * (a1 * v1 + a2 * v2 + a3 * v3))
    / Sden p0 a1 a2 a3 ^ 2

/-- 【Q3K-3】共形性：|J v|² = (2p₀/S)²|v|² -/
theorem stereo_conformal (p0 a1 a2 a3 v1 v2 v3 : ℝ) (hp : p0 ≠ 0) :
    J0 p0 a1 a2 a3 v1 v2 v3 ^ 2 + JI p0 a1 v1 a1 a2 a3 v1 v2 v3 ^ 2
      + JI p0 a2 v2 a1 a2 a3 v1 v2 v3 ^ 2 + JI p0 a3 v3 a1 a2 a3 v1 v2 v3 ^ 2
      = (2 * p0 / Sden p0 a1 a2 a3) ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
  have hS := (Sden_pos p0 a1 a2 a3 hp).ne'
  unfold J0 JI
  unfold Sden nsq at *
  field_simp
  ring

/-- 直線 a + t v の上の |p|² の微分（t = 0） -/
theorem nsq_line_hasDerivAt (a1 a2 a3 v1 v2 v3 : ℝ) :
    HasDerivAt (fun t : ℝ => nsq (a1 + t * v1) (a2 + t * v2) (a3 + t * v3))
      (2 * (a1 * v1 + a2 * v2 + a3 * v3)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a1 + t * v1) v1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v1).const_add a1
  have h2 : HasDerivAt (fun t : ℝ => a2 + t * v2) v2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v2).const_add a2
  have h3 : HasDerivAt (fun t : ℝ => a3 + t * v3) v3 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v3).const_add a3
  have h := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
  unfold nsq
  convert h using 1
  simp
  ring

/-- 【Q3K-4】(J v)₀ は ξ₀ の方向 v の微分 -/
theorem stereo_hasDerivAt_0 (p0 a1 a2 a3 v1 v2 v3 : ℝ) (hp : p0 ≠ 0) :
    HasDerivAt (fun t : ℝ => xi0 p0 (a1 + t * v1) (a2 + t * v2) (a3 + t * v3))
      (J0 p0 a1 a2 a3 v1 v2 v3) 0 := by
  have hN := nsq_line_hasDerivAt a1 a2 a3 v1 v2 v3
  have hS0 : (fun t : ℝ => p0 ^ 2 + nsq (a1 + t * v1) (a2 + t * v2) (a3 + t * v3)) 0 ≠ 0 := by
    simp only [zero_mul, add_zero]
    exact (Sden_pos p0 a1 a2 a3 hp).ne'
  have h := (hN.sub_const (p0 ^ 2)).div (hN.const_add (p0 ^ 2)) hS0
  have hS := (Sden_pos p0 a1 a2 a3 hp).ne'
  unfold xi0 Sden
  convert h using 1
  unfold J0 Sden
  simp only [zero_mul, add_zero]
  unfold nsq at *
  field_simp
  ring

/-- 【Q3K-5】(J v)_1 は ξ_1 の方向 v の微分（ξ_2, ξ_3 も同じ形） -/
theorem stereo_hasDerivAt_1 (p0 a1 a2 a3 v1 v2 v3 : ℝ) (hp : p0 ≠ 0) :
    HasDerivAt (fun t : ℝ => xiI p0 (a1 + t * v1) (a1 + t * v1) (a2 + t * v2) (a3 + t * v3))
      (JI p0 a1 v1 a1 a2 a3 v1 v2 v3) 0 := by
  have hN := nsq_line_hasDerivAt a1 a2 a3 v1 v2 v3
  have h1 : HasDerivAt (fun t : ℝ => 2 * p0 * (a1 + t * v1)) (2 * p0 * v1) 0 := by
    have : HasDerivAt (fun t : ℝ => a1 + t * v1) v1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v1).const_add a1
    exact this.const_mul (2 * p0)
  have hS0 : (fun t : ℝ => p0 ^ 2 + nsq (a1 + t * v1) (a2 + t * v2) (a3 + t * v3)) 0 ≠ 0 := by
    simp only [zero_mul, add_zero]
    exact (Sden_pos p0 a1 a2 a3 hp).ne'
  have h := h1.div (hN.const_add (p0 ^ 2)) hS0
  have hS := (Sden_pos p0 a1 a2 a3 hp).ne'
  unfold xiI Sden
  convert h using 1
  unfold JI Sden
  simp only [zero_mul, add_zero]
  unfold nsq at *
  field_simp
  ring

/-! ### (B) 被積分関数の書き換え -/

/-- 【Q3K-6】φ = S⁻²Ψ のとき：S′⁻²·(1/|p − p′|²)·(S′/(2p₀))³ = (1/(2p₀S))·(1/|ξ − ξ′|²)。
    ここで 1/|p − p′|² = 4p₀²/(S S′ c)（c = |ξ − ξ′|²、弦の距離から） -/
theorem integrand_transform (S S' p0 c : ℝ) (hS : S ≠ 0) (hS' : S' ≠ 0) (hp : p0 ≠ 0)
    (hc : c ≠ 0) :
    (1 / S' ^ 2) * (4 * p0 ^ 2 / (S * S' * c)) * (S' / (2 * p0)) ^ 3
      = (1 / (2 * p0 * S)) * (1 / c) := by
  field_simp
  ring

/-- 【Q3K-7】方程式の書き換え：左辺 S·φ = Ψ/S、右辺 (1/π²)·(1/(2p₀S))·I（I = ∫Ψ′/c dΩ′）。
    両辺が等しいことは Ψ = (1/(2π²p₀))·I と同値 -/
theorem fock_equation (S p0 Ψ I : ℝ) (hS : S ≠ 0) (hp : p0 ≠ 0) :
    Ψ / S = (1 / π ^ 2) * (1 / (2 * p0 * S)) * I ↔ Ψ = (1 / (2 * π ^ 2 * p0)) * I := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : (1 / π ^ 2) * (1 / (2 * p0 * S)) * I = ((1 / (2 * π ^ 2 * p0)) * I) / S := by
    rw [eq_div_iff hS]
    field_simp
    ring
  rw [e]
  exact div_left_inj' hS

/-! ### (C) チェビシェフ多項式 U_k -/

/-- 第2種チェビシェフ多項式 -/
def U : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => 2 * z
  | (n + 2), z => 2 * z * U (n + 1) z - U n z

/-- 【Q3K-8】U_k(cos γ)·sin γ = sin((k+1)γ) -/
theorem U_sin : ∀ (k : ℕ) (θ : ℝ), U k (cos θ) * sin θ = sin (((k : ℝ) + 1) * θ)
  | 0, θ => by simp [U]
  | 1, θ => by
    simp only [U, Nat.cast_one]
    rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, sin_two_mul]
    ring
  | (n + 2), θ => by
    have h1 := U_sin (n + 1) θ
    have h0 := U_sin n θ
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 ⊢
    have e : U (n + 2) (cos θ) * sin θ
        = 2 * cos θ * (U (n + 1) (cos θ) * sin θ) - U n (cos θ) * sin θ := by
      simp only [U]; ring
    rw [e, h1, h0]
    have ex : ((n : ℝ) + 2 + 1) * θ = ((n : ℝ) + 2) * θ + θ := by ring
    have e1 : ((n : ℝ) + 1 + 1) * θ = ((n : ℝ) + 2) * θ := by ring
    have e0 : ((n : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ - θ := by ring
    rw [ex, e1, e0, sin_add, sin_sub]
    ring

/-- 【Q3K-9】U_k(1) = k + 1（帯状調和関数の規格化） -/
theorem U_one : ∀ k : ℕ, U k 1 = (k : ℝ) + 1
  | 0 => by simp [U]
  | 1 => by norm_num [U]
  | (n + 2) => by
    have h1 := U_one (n + 1)
    have h0 := U_one n
    simp only [U, h1, h0]
    push_cast
    ring

/-- 【Q3K-10】母関数の有限形：(1 − 2tz + t²)Σ_{k≤N} U_k t^k = 1 − U_{N+1}t^{N+1} + U_N t^{N+2} -/
theorem U_gen_finite (z t : ℝ) : ∀ N : ℕ,
    (1 - 2 * t * z + t ^ 2) * (∑ k ∈ Finset.range (N + 1), U k z * t ^ k)
      = 1 - U (N + 1) z * t ^ (N + 1) + U N z * t ^ (N + 2)
  | 0 => by
    show (1 - 2 * t * z + t ^ 2) * (∑ k ∈ Finset.range 1, U k z * t ^ k)
        = 1 - U 1 z * t ^ 1 + U 0 z * t ^ 2
    rw [Finset.sum_range_one]
    simp only [U, pow_one, pow_zero, mul_one]
    ring
  | (N + 1) => by
    rw [Finset.sum_range_succ, mul_add, U_gen_finite z t N,
      show U (N + 1 + 1) z = 2 * z * U (N + 1) z - U N z from rfl]
    ring

/-! ### (D) ディリクレ核と核の固有値 -/

/-- ディリクレ型の和 D_j(γ) = 1 + cos γ + Σ_{i=1}^{j} (cos(iγ) + cos((i+1)γ)) -/
noncomputable def Dir : ℕ → ℝ → ℝ
  | 0, γ => 1 + cos γ
  | (j + 1), γ => Dir j γ + cos (((j : ℝ) + 1) * γ) + cos (((j : ℝ) + 2) * γ)

/-- 【Q3K-11】sin((j+1)·2y)·cos y = sin y·D_j(2y) -/
theorem dir_identity : ∀ (j : ℕ) (y : ℝ),
    sin (((j : ℝ) + 1) * (2 * y)) * cos y = sin y * Dir j (2 * y)
  | 0, y => by
    simp only [Dir, Nat.cast_zero]
    rw [show ((0 : ℝ) + 1) * (2 * y) = 2 * y by ring, sin_two_mul, cos_two_mul]
    ring
  | (j + 1), y => by
    have ih := dir_identity j y
    simp only [Dir, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_add, ← ih]
    have ex : ((j : ℝ) + 1 + 1) * (2 * y) = (2 * (j : ℝ) + 3) * y + y := by ring
    have e1 : ((j : ℝ) + 1) * (2 * y) = (2 * (j : ℝ) + 3) * y - y := by ring
    have e2 : ((j : ℝ) + 2) * (2 * y) = (2 * (j : ℝ) + 3) * y + y := by ring
    rw [ex, e1, e2, sin_add, sin_sub, cos_add, cos_sub]
    ring

/-- D_j は連続 -/
theorem dir_continuous : ∀ j : ℕ, Continuous (Dir j)
  | 0 => by
    show Continuous (fun γ => Dir 0 γ)
    simp only [Dir]
    fun_prop
  | (j + 1) => by
    have hDj := dir_continuous j
    show Continuous (fun γ => Dir (j + 1) γ)
    simp only [Dir]
    fun_prop

/-- ∫₀^π cos(mγ) dγ = 0（m ≥ 1） -/
theorem integral_cos_nat_mul (m : ℕ) (hm : m ≠ 0) :
    ∫ γ in (0 : ℝ)..π, cos ((m : ℝ) * γ) = 0 := by
  have hc : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (f := fun x => Real.cos x) hc, integral_cos]
  simp [Real.sin_nat_mul_pi]

/-- 【Q3K-12】∫₀^π D_j = π -/
theorem integral_dir : ∀ j : ℕ, ∫ γ in (0 : ℝ)..π, Dir j γ = π
  | 0 => by
    simp only [Dir]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable 0 π), integral_cos]
    simp
  | (j + 1) => by
    simp only [Dir]
    have hDj := dir_continuous j
    have hi1 : IntervalIntegrable (fun γ : ℝ => Dir j γ + cos (((j : ℝ) + 1) * γ))
        MeasureTheory.volume 0 π :=
      (by fun_prop : Continuous (fun γ : ℝ => Dir j γ + cos (((j : ℝ) + 1) * γ))).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable (fun γ : ℝ => cos (((j : ℝ) + 2) * γ)) MeasureTheory.volume 0 π :=
      (by fun_prop : Continuous (fun γ : ℝ => cos (((j : ℝ) + 2) * γ))).intervalIntegrable 0 π
    have hi3 : IntervalIntegrable (fun γ : ℝ => Dir j γ) MeasureTheory.volume 0 π :=
      hDj.intervalIntegrable 0 π
    have hi4 : IntervalIntegrable (fun γ : ℝ => cos (((j : ℝ) + 1) * γ)) MeasureTheory.volume 0 π :=
      (by fun_prop : Continuous (fun γ : ℝ => cos (((j : ℝ) + 1) * γ))).intervalIntegrable 0 π
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi3 hi4,
      integral_dir j]
    have i1 := integral_cos_nat_mul (j + 1) (by omega)
    have i2 := integral_cos_nat_mul (j + 2) (by omega)
    push_cast at i1 i2
    rw [i1, i2]
    ring

/-- 【Q3K-13】各点の書き換え：0 < γ ≤ π で U_k(cos γ) sin²γ/(2(1 − cos γ)) = D_k(γ)/2 -/
theorem kernel_pointwise (k : ℕ) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ π) :
    U k (cos γ) * sin γ ^ 2 / (2 * (1 - cos γ)) = Dir k γ / 2 := by
  have hD := dir_identity k (γ / 2)
  rw [show 2 * (γ / 2) = γ by ring] at hD
  have hs : 0 < sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin : sin γ = 2 * sin (γ / 2) * cos (γ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hcos : 1 - cos γ = 2 * sin (γ / 2) ^ 2 := by
    have : cos γ = 2 * cos (γ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    rw [this]
    linear_combination (-2) * Real.sin_sq_add_cos_sq (γ / 2)
  have hne : 2 * (1 - cos γ) ≠ 0 := by
    rw [hcos]
    exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs.ne'))
  rw [div_eq_div_iff hne (by norm_num)]
  have hU : U k (cos γ) * sin γ ^ 2 = sin (((k : ℝ) + 1) * γ) * sin γ := by
    rw [← U_sin k γ]; ring
  rw [hU, hcos, hsin]
  linear_combination (4 * sin (γ / 2)) * hD

/-- 【Q3K-14】核の積分：∫₀^π U_k(cos γ)·sin²γ/(2(1 − cos γ)) dγ = π/2 -/
theorem kernel_integral (k : ℕ) :
    ∫ γ in (0 : ℝ)..π, U k (cos γ) * sin γ ^ 2 / (2 * (1 - cos γ)) = π / 2 := by
  have h : ∫ γ in (0 : ℝ)..π, U k (cos γ) * sin γ ^ 2 / (2 * (1 - cos γ))
      = ∫ γ in (0 : ℝ)..π, Dir k γ / 2 := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun γ hγ => ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hγ
    exact kernel_pointwise k hγ.1 hγ.2
  rw [h, intervalIntegral.integral_div, integral_dir]

/-- Funk–Hecke の固有値 λ_k = (4π/U_k(1)) ∫₀^π K(cos γ) U_k(cos γ) sin²γ dγ、K(z) = 1/(2(1 − z)) -/
noncomputable def lam (k : ℕ) : ℝ :=
  4 * π / U k 1 * ∫ γ in (0 : ℝ)..π, U k (cos γ) * sin γ ^ 2 / (2 * (1 - cos γ))

/-- 【Q3K-15】核 1/|ξ − ξ′|² の固有値：λ_k = 2π²/(k+1) -/
theorem kernel_eigenvalue (k : ℕ) : lam k = 2 * π ^ 2 / ((k : ℝ) + 1) := by
  unfold lam
  rw [kernel_integral, U_one]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- 【Q3K-16】Funk–Hecke の正規化：K = 1、k = 0 で 4π∫₀^π sin²γ dγ = 2π² = Vol(S³) -/
theorem funk_hecke_normalization : 4 * π * ∫ γ in (0 : ℝ)..π, sin γ ^ 2 = 2 * π ^ 2 := by
  rw [integral_sin_sq]
  simp
  ring

/-! ### (E) 固有値の条件からエネルギー準位 -/

/-- 【Q3K-17】Ψ = (1/(2π²p₀))·λ_k·Ψ、Ψ ≠ 0 なら p₀ = 1/(k+1) -/
theorem fock_p0 (k : ℕ) (p0 Ψ : ℝ) (hp : 0 < p0) (hΨ : Ψ ≠ 0)
    (h : Ψ = (1 / (2 * π ^ 2 * p0)) * (lam k * Ψ)) : p0 = 1 / ((k : ℝ) + 1) := by
  rw [kernel_eigenvalue] at h
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (1 / (2 * π ^ 2 * p0)) * (2 * π ^ 2 / ((k : ℝ) + 1)) = 1 := by
    have h' : Ψ * 1 = Ψ * ((1 / (2 * π ^ 2 * p0)) * (2 * π ^ 2 / ((k : ℝ) + 1))) := by
      rw [mul_one]; nth_rewrite 1 [h]; ring
    exact (mul_left_cancel₀ hΨ h').symm
  have hp0 : p0 ≠ 0 := hp.ne'
  rw [show (1 / (2 * π ^ 2 * p0)) * (2 * π ^ 2 / ((k : ℝ) + 1)) = 1 / (p0 * ((k : ℝ) + 1)) by
    field_simp
    ring] at h1
  rw [div_eq_one_iff_eq (mul_ne_zero hp0 hk)] at h1
  rw [eq_div_iff hk]
  linarith

/-- 【Q3K-18】エネルギー準位：E = −p₀²/2 = −1/(2n²)、n = k + 1 -/
theorem fock_energy (k : ℕ) (p0 Ψ : ℝ) (hp : 0 < p0) (hΨ : Ψ ≠ 0)
    (h : Ψ = (1 / (2 * π ^ 2 * p0)) * (lam k * Ψ)) :
    -p0 ^ 2 / 2 = -1 / (2 * ((k : ℝ) + 1) ^ 2) := by
  rw [fock_p0 k p0 Ψ hp hΨ h]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

end CFT.Q3Kernel
