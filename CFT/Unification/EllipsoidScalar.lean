/-
  X.10-C（2）：楕円体 x_i = a_i ω_i（ω ∈ Sⁿ）のスカラー曲率と体積の密度。d_i = a_i² > 0 とする。

  誘導計量は、定数の双線形形式 K(u, v) = Σ d_i u_i v_i の球面への制限。U = Σ ω_i²/d_i とおくと、座標の Christoffel 記号から作った曲率は
    R = U⁻¹(T² − S)、 T = Σ (1/d_i − ω_i²/(d_i²U))、 S = Σ_ij Λ_ij²、 Λ_ij = δ_ij/d_i − ω_iω_j/(d_i d_j U)
  体積の密度は √g = √(Π d_i · U)（`ell_curvature`）。Gauss の式や行列式の公式は仮定しない。
-/
import CFT.Unification.EllipsoidRicci
import CFT.Unification.SphereConformalCurvature
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace CFT.SphereVar

open Finset

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 3

variable {n : ℕ}

/-- K(u, v) = Σ d_i u_i v_i（定義） -/
noncomputable def dg {N : ℕ} (d : Fin N → ℝ) (u v : V N) : ℝ := ∑ i, d i * (u i * v i)

theorem dg_comm {N : ℕ} (d : Fin N → ℝ) (u v : V N) : dg d u v = dg d v u := sum_congr rfl fun i _ => by ring

theorem dg_lin {N : ℕ} (d : Fin N → ℝ) (u : V N) : Lin (dg d u) := by
  constructor
  · intro a b
    unfold dg
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [PiLp.add_apply]
    ring
  · intro c a
    unfold dg
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    ring

theorem dg_lin' {N : ℕ} (d : Fin N → ℝ) (v : V N) : Lin fun u => dg d u v := by
  have h : (fun u => dg d u v) = dg d v := funext fun u => dg_comm d u v
  rw [h]
  exact dg_lin d v

theorem dg_e {N : ℕ} (d : Fin N → ℝ) (u : V N) (k : Fin N) : dg d u (e k) = d k * u k := by
  unfold dg
  simp only [e_apply, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ k, if_pos (mem_univ k)]

/-- 補題（中）：枠についての完全性 -/
theorem frame_sum {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) {φ ψ : V (n + 1) → ℝ} (h1 : Lin φ) (h2 : Lin ψ) :
    ∑ j, φ (b j) * ψ (b j) = ∑ k, φ (e k) * ψ (e k) - φ ω * ψ ω := by
  have h := trace_split hb (β := fun u v => φ u * ψ v) (fun v => h1.mul_const _) (fun u => h2.const_mul _)
  beta_reduce at h
  linarith

section inverse

variable {d : Fin (n + 1) → ℝ} {ω : V (n + 1)} {b : Fin n → V (n + 1)}

/-- U = Σ ω_i²/d_i（定義） -/
noncomputable def eU (d : Fin (n + 1) → ℝ) (ω : V (n + 1)) : ℝ := dg (fun i => (d i)⁻¹) ω ω

theorem eU_pos (hd : ∀ i, 0 < d i) (hω : ‖ω‖ = 1) : 0 < eU d ω := by
  have h0 : ∀ i ∈ univ, 0 ≤ (d i)⁻¹ * (ω i * ω i) := fun i _ => mul_nonneg (inv_nonneg.2 (hd i).le) (mul_self_nonneg _)
  refine lt_of_le_of_ne (sum_nonneg h0) fun h => ?_
  have h1 := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
  have h2 : ∑ i, ω i * ω i = 1 := by rw [sum_sq, hω, one_pow]
  have h3 : ∑ i, ω i * ω i = 0 := sum_eq_zero fun i hi => by
    exact (mul_eq_zero.1 (h1 i hi)).resolve_left (inv_ne_zero (hd i).ne')
  linarith

/-- 接ベクトルの上の逆行列にあたる双線形形式（定義）：C(u, v) − C(ω, u)C(ω, v)/U、C = K⁻¹ -/
noncomputable def eL (d : Fin (n + 1) → ℝ) (ω u v : V (n + 1)) : ℝ :=
  dg (fun i => (d i)⁻¹) u v - dg (fun i => (d i)⁻¹) ω u * dg (fun i => (d i)⁻¹) ω v / eU d ω

theorem eL_comm (u v : V (n + 1)) : eL d ω u v = eL d ω v u := by
  unfold eL
  rw [dg_comm _ u v]
  ring

theorem eL_lin (u : V (n + 1)) : Lin (eL d ω u) := (dg_lin _ u).sub (((dg_lin _ ω).const_mul _).div_const _)

theorem eL_om (hU : eU d ω ≠ 0) (u : V (n + 1)) : eL d ω u ω = 0 := by
  unfold eL
  rw [show dg (fun i => (d i)⁻¹) ω ω = eU d ω from rfl, mul_div_cancel_right₀ _ hU, dg_comm, sub_self]

/-- 補題（中）：C と K は逆 -/
theorem dg_inv (hd : ∀ i, d i ≠ 0) (u v : V (n + 1)) :
    ∑ k, dg (fun i => (d i)⁻¹) u (e k) * dg d (e k) v = ip u v := by
  rw [ip_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [dg_e, dg_comm, dg_e]
  field_simp [hd k]
  ring

/-- 定理（重）：枠での逆行列、z、γ、トレース、二乗の和 -/
theorem ell_algebra (hd : ∀ i, 0 < d i) (hb : IsFr ω b) :
    (∀ a c, ∑ f, eL d ω (b a) (b f) * dg d (b f) (b c) = kd a c) ∧
    (∀ a, -(dg (fun i => (d i)⁻¹) ω (b a)) / eU d ω = ∑ f, eL d ω (b a) (b f) * dg d ω (b f)) ∧
    dg d ω ω - (eU d ω)⁻¹ = ∑ f, dg d ω (b f) * (-(dg (fun i => (d i)⁻¹) ω (b f)) / eU d ω) ∧
    ∑ a, eL d ω (b a) (b a) = ∑ k, eL d ω (e k) (e k) ∧
    ∑ i, ∑ j, eL d ω (b i) (b j) ^ 2 = ∑ k, ∑ l, eL d ω (e k) (e l) ^ 2 := by
  have hU := (eU_pos hd hb.unit).ne'
  have hd0 : ∀ i, d i ≠ 0 := fun i => (hd i).ne'
  have uu : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have key : ∀ x v, ∑ f, eL d ω x (b f) * dg d (b f) v = ip x v - dg (fun i => (d i)⁻¹) ω x * ip ω v / eU d ω := fun x v => by
    rw [frame_sum hb (eL_lin x) (dg_lin' d v), eL_om hU, zero_mul, sub_zero]
    have e1 : ∀ k, eL d ω x (e k) * dg d (e k) v = dg (fun i => (d i)⁻¹) x (e k) * dg d (e k) v
        - dg (fun i => (d i)⁻¹) ω x / eU d ω * (dg (fun i => (d i)⁻¹) ω (e k) * dg d (e k) v) := fun k => by
      unfold eL
      ring
    simp only [e1]
    rw [sum_sub_distrib, ← mul_sum, dg_inv hd0, dg_inv hd0]
    ring
  refine ⟨fun a c => ?_, fun a => ?_, ?_, ?_, ?_⟩
  · rw [key, hb.orth, hb.ortho, mul_zero, zero_div, sub_zero]
    rfl
  · have h := key (b a) ω
    rw [uu, ip_comm, hb.orth] at h
    have e1 : ∑ f, eL d ω (b a) (b f) * dg d ω (b f) = ∑ f, eL d ω (b a) (b f) * dg d (b f) ω :=
      sum_congr rfl fun f _ => by rw [dg_comm d ω]
    rw [e1, h]
    ring
  · have h := frame_sum hb (dg_lin d ω) (dg_lin (fun i => (d i)⁻¹) ω)
    have h2 := dg_inv hd0 ω ω
    have e1 : ∑ k, dg d ω (e k) * dg (fun i => (d i)⁻¹) ω (e k) = 1 := by
      rw [← uu, ← h2]
      exact sum_congr rfl fun k _ => by rw [dg_comm d (e k)]; ring
    rw [e1, show dg (fun i => (d i)⁻¹) ω ω = eU d ω from rfl] at h
    have e2 : ∑ f, dg d ω (b f) * (-(dg (fun i => (d i)⁻¹) ω (b f)) / eU d ω)
        = -(eU d ω)⁻¹ * ∑ f, dg d ω (b f) * dg (fun i => (d i)⁻¹) ω (b f) := by
      rw [mul_sum]
      exact sum_congr rfl fun f _ => by ring
    rw [e2, h]
    field_simp
  · have h := trace_split hb (β := eL d ω) (fun v => by
      have : (fun u => eL d ω u v) = eL d ω v := funext fun u => eL_comm u v
      rw [this]
      exact eL_lin v) eL_lin
    rw [eL_om hU, zero_add] at h
    exact h.symm
  · have s1 : ∀ x, ∑ j, eL d ω x (b j) ^ 2 = ∑ l, eL d ω x (e l) ^ 2 := fun x => by
      have h := frame_sum hb (eL_lin (d := d) (ω := ω) x) (eL_lin (d := d) (ω := ω) x)
      rw [eL_om hU, mul_zero, sub_zero] at h
      calc _ = ∑ j, eL d ω x (b j) * eL d ω x (b j) := sum_congr rfl fun j _ => pow_two _
        _ = _ := h
        _ = _ := sum_congr rfl fun j _ => (pow_two _).symm
    simp only [s1]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [eL_comm _ (e l)]
    exact s1 (e l)

/-- 定理（重）：行列式。det K(b_i, b_j) = Π d_i · U -/
theorem ell_det (hd : ∀ i, 0 < d i) (hb : IsFr ω b) : mDet (fun i j => dg d (b i) (b j)) = (∏ i, d i) * eU d ω := by
  obtain ⟨hI, hz, hγ, -, -⟩ := ell_algebra hd hb
  have hU := (eU_pos hd hb.unit).ne'
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => dg d (b i) (b j)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => eL d ω (b i) (b j)
  have hJM : J * M = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hI a c
  let O : Matrix (Unit ⊕ Fin n) (Fin (n + 1)) ℝ := Matrix.of fun s k => Sum.elim (fun _ => ω k) (fun i => b i k) s
  have uu : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have hO : O * O.transpose = 1 := by
    ext s s'
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases s with s | i <;> rcases s' with s' | j
    · show ∑ k, ω k * ω k = _
      rw [← ip_eq, uu, if_pos rfl]
    · show ∑ k, ω k * b j k = _
      rw [← ip_eq, hb.orth, if_neg (by simp)]
    · show ∑ k, b i k * ω k = _
      rw [← ip_eq, ip_comm, hb.orth, if_neg (by simp)]
    · show ∑ k, b i k * b j k = _
      rw [← ip_eq, hb.ortho]
      by_cases h : i = j
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg fun k => h (Sum.inr_injective k)]
  have hO' : O.transpose * O = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
    show ∑ _s : Unit, ω k * ω l + ∑ i, b i k * b i l = _
    have h := frame_sum hb (lin_ip_right (e k)) (lin_ip_right (e l))
    simp only [ip_e, e_apply] at h
    rw [h, univ_unique, sum_singleton]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
    by_cases hkl : k = l
    · subst hkl
      simp
    · have hlk : ¬l = k := fun q => hkl q.symm
      simp [hkl, hlk]
  have hB : O * (Matrix.diagonal d * O.transpose)
      = Matrix.fromBlocks (Matrix.of fun _ _ => dg d ω ω) (Matrix.of fun _ j => dg d ω (b j))
          (Matrix.of fun i _ => dg d (b i) ω) M := by
    ext s s'
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_mul]
    rcases s with s | i <;> rcases s' with s' | j
    · exact sum_congr rfl fun k _ => (show ω k * (d k * ω k) = d k * (ω k * ω k) by ring)
    · exact sum_congr rfl fun k _ => (show ω k * (d k * b j k) = d k * (ω k * b j k) by ring)
    · exact sum_congr rfl fun k _ => (show b i k * (d k * ω k) = d k * (b i k * ω k) by ring)
    · exact sum_congr rfl fun k _ => (show b i k * (d k * b j k) = d k * (b i k * b j k) by ring)
  have h1 : (O * (Matrix.diagonal d * O.transpose)).det = ∏ i, d i := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, Matrix.det_comm' hO hO', Matrix.mul_assoc, hO', Matrix.mul_one, Matrix.det_diagonal]
  letI : Invertible M := Matrix.invertibleOfLeftInverse M J hJM
  have h2 := Matrix.det_fromBlocks₂₂ (Matrix.of fun _ _ => dg d ω ω : Matrix Unit Unit ℝ) (Matrix.of fun _ j => dg d ω (b j))
    (Matrix.of fun i _ => dg d (b i) ω) M
  rw [← hB, h1] at h2
  have h3 : ((Matrix.of fun _ _ => dg d ω ω : Matrix Unit Unit ℝ)
      - (Matrix.of fun _ j => dg d ω (b j)) * ⅟M * (Matrix.of fun i _ => dg d (b i) ω)).det = (eU d ω)⁻¹ := by
    have e0 : ⅟M = J := rfl
    rw [Matrix.det_unique, e0, Matrix.mul_assoc]
    show dg d ω ω - ∑ f, dg d ω (b f) * ∑ g, eL d ω (b f) (b g) * dg d (b g) ω = _
    have e1 : ∀ f, ∑ g, eL d ω (b f) (b g) * dg d (b g) ω = -(dg (fun i => (d i)⁻¹) ω (b f)) / eU d ω := fun f => by
      rw [hz]
      exact sum_congr rfl fun g _ => by rw [dg_comm d ω]
    simp only [e1]
    rw [← hγ]
    ring
  rw [h3] at h2
  show M.det = _
  rw [h2]
  field_simp

end inverse

/-- 楕円体の誘導計量（定義）：x_i = a_i ω_i の微分の内積、d_i = a_i² -/
noncomputable def ellG {N : ℕ} (a : Fin N → ℝ) (_x u v : V N) : ℝ := ∑ i, (a i * u i) * (a i * v i)

theorem ellG_eq {N : ℕ} (a : Fin N → ℝ) (x u v : V N) : ellG a x u v = dg (fun i => a i ^ 2) u v :=
  sum_congr rfl fun i _ => by ring

/-- 定理（重）：楕円体のスカラー曲率と体積の密度。仮定：a_i > 0 -/
theorem ell_curvature {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i) {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    scalFr (ellG a) ω b = (eU (fun i => a i ^ 2) ω)⁻¹ * ((∑ k, eL (fun i => a i ^ 2) ω (e k) (e k)) ^ 2
        - ∑ k, ∑ l, eL (fun i => a i ^ 2) ω (e k) (e l) ^ 2) ∧
    volFr (ellG a) ω b = Real.sqrt ((∏ i, a i ^ 2) * eU (fun i => a i ^ 2) ω) := by
  set d : Fin (n + 1) → ℝ := fun i => a i ^ 2 with hdd
  have hd : ∀ i, 0 < d i := fun i => pow_pos (ha i) 2
  obtain ⟨hI, hz, hγ, h4, h5⟩ := ell_algebra hd hb
  have hU := eU_pos hd hb.unit
  let B : BF (n + 1) := bil fun i j => dg d (e i) (e j)
  have hB : ∀ u v, B u v = dg d u v := bil_of_lin (dg_lin' d) (dg_lin d)
  have hR : Restr (ellG a) fun _ => B := fun x u v _ _ _ => by rw [ellG_eq, hB]
  have f1 : fderiv ℝ (fun _ : V (n + 1) => B) = fun _ => 0 := funext fun x => (hasFDerivAt_const (𝕜 := ℝ) B x).fderiv
  have f2 : fderiv ℝ (fderiv ℝ fun _ : V (n + 1) => B) ω = 0 := by rw [f1]; exact (hasFDerivAt_const (𝕜 := ℝ) (0 : V (n + 1) →L[ℝ] BF (n + 1)) ω).fderiv
  have f1' : fderiv ℝ (fun _ : V (n + 1) => B) ω = 0 := by rw [f1]
  have kk : ∀ i j, ip (b i) (b j) = kd i j := fun i j => hb.ortho i j
  have dl : ∀ (c : ℝ) (x v : V (n + 1)), dg d (c • x) v = c * dg d x v := fun c x v => (dg_lin' d v).2 c x
  have dr : ∀ (c : ℝ) (x v : V (n + 1)), dg d x (c • v) = c * dg d x v := fun c x v => (dg_lin d x).2 c v
  have al : ∀ x y v : V (n + 1), dg d (x + y) v = dg d x v + dg d y v := fun x y v => (dg_lin' d v).1 x y
  have ar : ∀ x v w : V (n + 1), dg d x (v + w) = dg d x v + dg d x w := fun x v w => (dg_lin d x).1 v w
  have hj : jet (fun _ => B) ω b = (fun i j => dg d (b i) (b j), Dc fun i => dg d ω (b i),
      Hc (fun i j => dg d (b i) (b j)) (dg d ω ω)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact funext fun i => funext fun j => hB _ _
    · funext c i j
      show tau1 (fun _ => B) ω (b c) (b i) (b j) = _
      unfold tau1 Dc q2
      rw [f1']
      simp only [ContinuousLinearMap.zero_apply, hB, dl, dr, kk]
      rw [dg_comm d (b i) ω]
      ring
    · funext x c i j
      show tau2 (fun _ => B) ω (b x) (b c) (b i) (b j) = _
      unfold tau2 Hc q2 q3
      rw [f1', f2]
      simp only [ContinuousLinearMap.zero_apply, hB, dl, dr, al, ar, kk]
      ring
  have hinv : mInv (fun i j => dg d (b i) (b j)) = fun i j => eL d ω (b i) (b j) := by
    have h : (Matrix.of fun i j => dg d (b i) (b j))⁻¹ = Matrix.of fun i j => eL d ω (b i) (b j) := by
      refine Matrix.inv_eq_left_inv ?_
      ext a c
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hI a c
    funext i j
    unfold mInv
    rw [h]
    rfl
  have hdet := ell_det hd hb
  have hp : 0 < mDet (jet (fun _ => B) ω b).1 := by
    rw [hj]
    show 0 < mDet fun i j => dg d (b i) (b j)
    rw [hdet]
    exact mul_pos (prod_pos fun i _ => hd i) hU
  obtain ⟨r1, r2⟩ := scalFr_eq hR contDiffAt_const hb hp
  rw [r1, r2, hj]
  constructor
  · show jScal (mInv fun i j => dg d (b i) (b j)) (Dc fun i => dg d ω (b i)) (Hc (fun i j => dg d (b i) (b j)) (dg d ω ω)) = _
    rw [hinv, jScal_const (fun i j => eL_comm _ _) (fun i j => dg_comm d _ _) hI hz hγ, h4, h5]
    ring
  · show Real.sqrt (mDet fun i j => dg d (b i) (b j)) = _
    rw [hdet]

end CFT.SphereVar

