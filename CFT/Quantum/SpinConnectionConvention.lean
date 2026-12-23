/-
  スピン接続の符号の約束（K2 の土台の補足、2026-12-23 の独立の検証の指摘による）。

  `FrameDirac.dirac` の約束：γ^aγ^b + γ^bγ^a = +2δ_ab、ω_abk = ⟨∇_{e_a}e_b, e_k⟩、スピン接続 S_a = −¼ Σ_bk ω_abk γ^bγ^k。
  1. 符号の根拠（`clifford_compat`）：S_a は Clifford 積と両立する。
       S_a γ^c − γ^c S_a = Σ_k ω_ack γ^k（= ∇_{e_a} e_c の Clifford 作用）
     +¼ にするとこの式は成り立たない（右辺の符号が逆になる）。
  2. S³ の左不変な枠。[X_a, X_b] = −2 Σ_c ε_abc X_c となる向き（X_a(q) = −q e_a、e = (i, j, k)）では ω_abk = −ε_abk で、
       S_a = −¼ Σ ω_abk σ_bσ_k = (i/2)σ_a、 Σ_a σ_a S_a = (3i/2)·1
       曲率 [S_a, S_b] + Σ_c 2ε_abc S_c = −¼ Σ_cd R_abcd σ_cσ_d（係数は ∓3 でなく −1）
       A(X_a) = iλσ_a の曲率は 2iλ(1 − λ) Σ_c ε_abc σ_c で、平坦なのは λ = 0 と λ = 1
     したがって `S3DiracReduction` の還元 D = 3/2 + λ Σσ⊗τ（準位 3/2 − 3λ、3/2 + λ）は、この向きの枠の式として正しい。
     `S3DiracReduction`・`SpinCurvatureS3` の説明にある [X_a, X_b] = +2ε_abc X_c と +¼ω の組は、
     スピン接続の約束としては合わない（`SpinCurvatureS3.spin_curvature_riemann` の係数 3 はそのために出る）。
     行列の恒等式としてはどちらも正しい。
-/
import CFT.Quantum.ConformalDiracFrame
import CFT.Quantum.SpinCurvatureS3

namespace CFT.FrameDirac -- スピン接続の約束

open Finset

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]

/-- 補題（軽）：Σ_b δ_ab g(b) = g(a) -/
theorem sum_dl_one (a : ι) (g : ι → V) : ∑ b, dl a b • g b = g a := by
  have h := sum_dl a 1 g
  rw [one_smul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => by rw [one_mul]

/-- 定理（重）：スピン接続 S = −¼ Σ_bk ω_bk γ^bγ^k は Clifford 積と両立する：Sγ^c − γ^cS = Σ_k ω_ck γ^k。
    仮定：Clifford の関係、ω_bk = −ω_kb -/
theorem clifford_compat {γ : ι → V →ₗ[ℝ] V} (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v)
    (w : ι → ι → ℝ) (hw : ∀ b k, w b k = -w k b) (c : ι) (v : V) :
    (-(1 / 4) : ℝ) • ∑ b, ∑ k, w b k • γ b (γ k (γ c v)) - γ c ((-(1 / 4) : ℝ) • ∑ b, ∑ k, w b k • γ b (γ k v))
      = ∑ k, w c k • γ k v := by
  have t : ∀ b k, w b k • γ b (γ k (γ c v)) = w b k • γ c (γ b (γ k v))
      + (dl c k • ((2 * w b k) • γ b v) - dl c b • ((2 * w b k) • γ k v)) := by
    intro b k
    have h1 : γ k (γ c v) = (2 * dl c k) • v - γ c (γ k v) := by
      rw [← dl_comm k c]
      exact eq_sub_of_add_eq (hγ k c v)
    have h2 : γ b (γ c (γ k v)) = (2 * dl c b) • γ k v - γ c (γ b (γ k v)) := by
      rw [← dl_comm b c]
      exact eq_sub_of_add_eq (hγ b c (γ k v))
    rw [h1, map_sub, map_smul, h2]
    module
  have s1 : ∑ b, ∑ k, dl c k • ((2 * w b k) • γ b v) = ∑ b, (2 * w b c) • γ b v :=
    Finset.sum_congr rfl fun b _ => sum_dl_one c fun k => (2 * w b k) • γ b v
  have s2 : ∑ b, ∑ k, dl c b • ((2 * w b k) • γ k v) = ∑ k, (2 * w c k) • γ k v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_dl_one c fun b => (2 * w b k) • γ k v
  have s3 : ∑ b, (2 * w b c) • γ b v = (-2 : ℝ) • ∑ k, w c k • γ k v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hw b c]
    module
  have s4 : ∑ k, (2 * w c k) • γ k v = (2 : ℝ) • ∑ k, w c k • γ k v := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
  have s5 : γ c (∑ b, ∑ k, w b k • γ b (γ k v)) = ∑ b, ∑ k, w b k • γ c (γ b (γ k v)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have s6 : ∑ b, ∑ k, w b k • γ b (γ k (γ c v)) = ∑ b, ∑ k, w b k • γ c (γ b (γ k v))
      + (∑ b, ∑ k, dl c k • ((2 * w b k) • γ b v) - ∑ b, ∑ k, dl c b • ((2 * w b k) • γ k v)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => t b k
  rw [map_smul, s5, s6, s1, s2, s3, s4]
  module

/-- 定理（中）：枠の Levi-Civita 接続について、S_a = −¼ Σ_bk ω_abk γ^bγ^k は S_aγ^c − γ^cS_a = Σ_k ω_ack γ^k をみたす -/
theorem conn_clifford_compat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {γ : ι → V →ₗ[ℝ] V}
    (hγ : ∀ a b v, γ a (γ b v) + γ b (γ a v) = (2 * dl a b) • v) (e : ι → X → X) (θ : ι → X → X →L[ℝ] ℝ) (x : X)
    (a c : ι) (v : V) :
    (-(1 / 4) : ℝ) • ∑ b, ∑ k, conn e θ a b k x • γ b (γ k (γ c v))
        - γ c ((-(1 / 4) : ℝ) • ∑ b, ∑ k, conn e θ a b k x • γ b (γ k v))
      = ∑ k, conn e θ a c k x • γ k v :=
  clifford_compat hγ (fun b k => conn e θ a b k x) (fun b k => conn_antisymm e θ a b k x) c v

end CFT.FrameDirac

namespace CFT.SpinCurvature

open Matrix Complex CFT.AlphaV CFT.S3Dirac

/-- 計算（軽）：[X_a, X_b] = −2ε_abc X_c の枠では ω_abc = ½(c_abc − c_bca + c_cab) = −ε_abc -/
theorem koszul_neg (a b c : Fin 3) : (-(2 * eps a b c) - -(2 * eps b c a) + -(2 * eps c a b)) / 2 = -eps a b c := by
  have h := koszul a b c
  linear_combination -h

/-- 計算（軽）：S_a = −¼ Σ_bc ω_abc σ_bσ_c（ω = −ε）は (i/2)σ_a -/
theorem spinConn_neg (a : Fin 3) :
    (-(1 / 4) : ℂ) • ∑ b, ∑ c, ((-eps a b c : ℝ) : ℂ) • (σ b * σ c) = (Complex.I / 2) • σ a := by
  rw [← spinConn_eq]
  unfold spinConn
  have e : ∑ b, ∑ c, ((-eps a b c : ℝ) : ℂ) • (σ b * σ c) = -∑ b, ∑ c, ((eps a b c : ℝ) : ℂ) • (σ b * σ c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.ofReal_neg, neg_smul]
  rw [e]
  module

/-- 定理（中）：[X_a, X_b] = −2ε_abc X_c の枠での曲率 F_ab = [S_a, S_b] + Σ_c 2ε_abc S_c は −¼ Σ_cd R_abcd σ_cσ_d（S³ の
    Riemann テンソルの Clifford 縮約、係数 −1） -/
theorem spin_curvature_neg (a b : Fin 3) :
    spinConn a * spinConn b - spinConn b * spinConn a + ∑ c, ((2 * eps a b c : ℝ) : ℂ) • spinConn c
      = -((1 / 4 : ℂ) • ∑ c, ∑ d, ((riemannS3 a b c d : ℝ) : ℂ) • (σ c * σ d)) := by
  have h : ∑ c, ((2 * eps a b c : ℝ) : ℂ) • spinConn c = Complex.I • ∑ c, ((eps a b c : ℝ) : ℂ) • σ c := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [spinConn_eq, smul_smul, smul_smul, Complex.ofReal_mul]
    congr 1
    push_cast
    ring1
  rw [riemann_clifford, spin_conn_commutator, h]
  module

/-- 補題（軽）：[σ_a, σ_b] = 2i Σ_c ε_abc σ_c -/
theorem sigma_commutator (a b : Fin 3) :
    σ a * σ b - σ b * σ a = (2 * Complex.I) • ∑ c, ((eps a b c : ℝ) : ℂ) • σ c := by
  have h := spin_conn_commutator a b
  rw [spinConn_eq, spinConn_eq, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub] at h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have k := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (-4 : ℂ) • M) h
  have k' : (-4 : ℂ) • ((Complex.I / 2 * (Complex.I / 2)) • (σ a * σ b - σ b * σ a))
      = (-4 : ℂ) • ((-Complex.I / 2) • ∑ c, ((eps a b c : ℝ) : ℂ) • σ c) := k
  rw [smul_smul, smul_smul, show (-4 : ℂ) * (Complex.I / 2 * (Complex.I / 2)) = 1 by linear_combination -hI, one_smul,
    show (-4 : ℂ) * (-Complex.I / 2) = 2 * Complex.I by ring1] at k'
  exact k'

/-- 定理（中）：[X_a, X_b] = −2ε_abc X_c の枠で、A(X_a) = iλσ_a の曲率は 2iλ(1 − λ) Σ_c ε_abc σ_c -/
theorem gauge_curvature_neg (lam : ℂ) (a b : Fin 3) :
    ((Complex.I * lam) • σ a) * ((Complex.I * lam) • σ b) - ((Complex.I * lam) • σ b) * ((Complex.I * lam) • σ a)
        + ∑ c, ((2 * eps a b c : ℝ) : ℂ) • ((Complex.I * lam) • σ c)
      = (2 * Complex.I * lam * (1 - lam)) • ∑ c, ((eps a b c : ℝ) : ℂ) • σ c := by
  have h : ∑ c, ((2 * eps a b c : ℝ) : ℂ) • ((Complex.I * lam) • σ c)
      = (2 * Complex.I * lam) • ∑ c, ((eps a b c : ℝ) : ℂ) • σ c := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    push_cast
    ring1
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, sigma_commutator, h, smul_smul, ← add_smul]
  congr 1
  linear_combination (2 * Complex.I * lam ^ 2) * Complex.I_mul_I

/-- 定理（中）：この枠で A(X_a) = iλσ_a が平坦 ⇔ λ = 0 または λ = 1（真空）。λ = 1/2 がメロン -/
theorem gauge_flat_iff (lam : ℂ) :
    (∀ a b : Fin 3, ((Complex.I * lam) • σ a) * ((Complex.I * lam) • σ b)
        - ((Complex.I * lam) • σ b) * ((Complex.I * lam) • σ a)
        + ∑ c, ((2 * eps a b c : ℝ) : ℂ) • ((Complex.I * lam) • σ c) = 0) ↔ lam = 0 ∨ lam = 1 := by
  constructor
  · intro h
    have k := h 0 1
    rw [gauge_curvature_neg] at k
    have e : (∑ c, ((eps 0 1 c : ℝ) : ℂ) • σ c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
      simp [eps, σ, σx, σy, σz, Fin.sum_univ_three]
    have k2 : (2 * Complex.I * lam * (1 - lam)) * (∑ c, ((eps 0 1 c : ℝ) : ℂ) • σ c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 :=
      congrFun (congrFun k 0) 0
    rw [e, mul_one] at k2
    rcases mul_eq_zero.mp k2 with k3 | k3
    · left
      exact (mul_eq_zero.mp k3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · right
      exact (sub_eq_zero.mp k3).symm
  · rintro (rfl | rfl) a b
    · rw [gauge_curvature_neg, mul_zero, zero_mul, zero_smul]
    · rw [gauge_curvature_neg, sub_self, mul_zero, zero_smul]

end CFT.SpinCurvature
