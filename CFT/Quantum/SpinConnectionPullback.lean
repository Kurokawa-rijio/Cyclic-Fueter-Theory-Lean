/-
  鍵 K2（V.1 の「スピン接続」の節）：Berry 接続と Wigner 接続は、半球と質量殻の Levi-Civita のスピン接続である。

  計量 f²Σdx_i² の正規直交枠 e_a = f⁻¹∂_a のスピン接続の 1 形式を
    S_f(x)[v] = Σ_a θ^a(v) (−¼ Σ_bk ω_abk σ_bσ_k)（ω は `FrameDirac.conn`、Koszul の公式）
  で定義する。`FrameDirac.dirac` に入っている接続の項と同じもの（`dirac_spinForm`）。
  1. ω_abk = ∂_k(f⁻¹)δ_ab − ∂_b(f⁻¹)δ_ak（`conn_conformal_flat`）なので S_f(x)[v] = −(i/2) f σ·(v × ∇f⁻¹)。
  2. 半球 f_S = √2/(1 + |x|²) では iσ·(x × v)/(1 + |x|²)、質量殻 f_H = 2/(1 − |x|²) では −iσ·(x × v)/(1 − |x|²)。
  3. 運動量からの写像 x(p) = p/(E + m) は |x| < 1 に入り、x × dx[w] = (p × w)/(E + m)²、
     1 + |x|² = 2E/(E + m)、1 − |x|² = 2m/(E + m)。したがって引き戻しは
       半球：iσ·(p × w)/(2E(E + m)) = A_B、  質量殻：−iσ·(p × w)/(2m(E + m)) = A_W。
  dx[w] は実際の Fréchet 微分。A_B・A_W は `BerryFueterForms`（スピノルの枠と標準ブーストの実際の微分）。仮定は m > 0 だけ。
-/
import CFT.Quantum.ConformalDiracBall
import CFT.Quantum.BerryFueterGlobalGauge

namespace CFT.FrameDirac -- 引き戻したスピン接続

open Matrix CFT.Wigner CFT.BerryFueterForms
open CFT.AlphaI_AW (sd σ crossv)
open CFT.BerryWignerSmooth (s qc)
open CFT.BerryWignerDerivation (energy)

/-! ### 1. スピン接続の 1 形式 -/

/-- 枠 e_a の方向のスピン接続の行列 S_a = −¼ Σ_bk ω_abk σ_bσ_k（定義） -/
noncomputable def spinMat (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (a : Fin 3) : M2 :=
  ((-(1 / 4) : ℝ) : ℂ) • ∑ b, ∑ k, ((conn (fr f) (cofr f) a b k x : ℝ) : ℂ) • (σ b * σ k)

/-- スピン接続の 1 形式 S(x)[v] = Σ_a θ^a(v) S_a（定義） -/
noncomputable def spinForm (f : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) : M2 :=
  ∑ a, ((cofr f a x v : ℝ) : ℂ) • spinMat f x a

/-- 補題（中）：S(x)[e_a] = S_a。仮定：f(x) ≠ 0 -/
theorem spinForm_frame {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (h : f x ≠ 0) (a : Fin 3) :
    spinForm f x (fr f a x) = spinMat f x a := by
  unfold spinForm
  rw [Finset.sum_eq_single a]
  · rw [cofr_fr h]
    unfold dl
    rw [if_pos rfl, Complex.ofReal_one, one_smul]
  · intro b _ hb
    rw [cofr_fr h]
    unfold dl
    rw [if_neg hb, Complex.ofReal_zero, zero_smul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- 補題（中）：S_a のスピノルへの作用は −¼ Σ_bk ω_abk σ_bσ_k v -/
theorem spinMat_mulVec (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (a : Fin 3) (v : Fin 2 → ℂ) :
    (spinMat f x a).mulVec v
      = -((1 / 4 : ℝ) • ∑ b, ∑ k, conn (fr f) (cofr f) a b k x • pauliL b (pauliL k v)) := by
  have e : ∀ b k : Fin 3, (((conn (fr f) (cofr f) a b k x : ℝ) : ℂ) • (σ b * σ k)).mulVec v
      = conn (fr f) (cofr f) a b k x • pauliL b (pauliL k v) := by
    intro b k
    rw [Matrix.smul_mulVec_assoc, ← Matrix.mulVec_mulVec, Complex.coe_smul]
    rfl
  unfold spinMat
  rw [Matrix.smul_mulVec_assoc, Complex.coe_smul]
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, e]
  module

/-- 定理（中）：`dirac` に入っている接続は `spinForm`：Dψ = Σ_a σ_a(e_aψ + S[e_a]ψ)。仮定：f(x) ≠ 0 -/
theorem dirac_spinForm {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (h : f x ≠ 0) (ψ : (Fin 3 → ℝ) → Fin 2 → ℂ) :
    dirac (fr f) (cofr f) pauliL ψ x
      = ∑ a, pauliL a (fderiv ℝ ψ x (fr f a x) + (spinForm f x (fr f a x)).mulVec (ψ x)) := by
  unfold dirac
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spinForm_frame h, spinMat_mulVec, sub_eq_add_neg]

/-! ### 2. 共形平坦な計量のスピン接続 -/

/-- 定理（中）：計量 f²Σdx² では ω_abk = ∂_k(f⁻¹)δ_ab − ∂_b(f⁻¹)δ_ak。仮定：f(x) ≠ 0、f⁻¹ は x で微分可能 -/
theorem conn_conformal_flat {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (h : f x ≠ 0)
    (hd : DifferentiableAt ℝ (fun y => (f y)⁻¹) x) (a b k : Fin 3) :
    conn (fr f) (cofr f) a b k x
      = fderiv ℝ (fun y => (f y)⁻¹) x (Pi.single k 1) * dl a b - fderiv ℝ (fun y => (f y)⁻¹) x (Pi.single b 1) * dl a k := by
  have flat : conn (fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
      (fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c) a b k x = 0 := by
    have z : ∀ c d e : Fin 3, strc (fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
        (fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c) c d e x = 0 := by
      intro c d e
      unfold strc bracket
      rw [fderiv_const_apply, fderiv_const_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply,
        sub_zero, map_zero]
    unfold conn
    rw [z, z, z]
    ring1
  have k1 := conn_rescale (e := fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
    (θ := fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c)
    (Ω := f) (x := x) (fun k a => by
      show (Pi.single a (1 : ℝ) : Fin 3 → ℝ) k = dl k a
      rw [Pi.single_apply]
      rfl) (fun a => differentiableAt_const _) hd h a b k
  rw [flat, mul_zero, zero_add] at k1
  exact k1

/-- 補題（軽）：σ·(cv) = c σ·v -/
theorem sd_smulC (c : ℂ) (v : Fin 3 → ℂ) : sd (c • v) = c • sd v := by
  unfold sd
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _

/-- 計算（重）：Σ_a F v_a (−¼) Σ_bk (u_kδ_ab − u_bδ_ak)σ_bσ_k = −¼F[σ·v, σ·u] -/
theorem spin_sum (F : ℝ) (v u : Fin 3 → ℝ) :
    ∑ a, ((F * v a : ℝ) : ℂ) • (((-(1 / 4) : ℝ) : ℂ) • ∑ b, ∑ k, ((u k * dl a b - u b * dl a k : ℝ) : ℂ) • (σ b * σ k))
      = (-(F : ℂ) / 4) • (sd (qc v) * sd (qc u) - sd (qc u) * sd (qc v)) := by
  have d00 : dl (0 : Fin 3) 0 = 1 := if_pos rfl
  have d11 : dl (1 : Fin 3) 1 = 1 := if_pos rfl
  have d22 : dl (2 : Fin 3) 2 = 1 := if_pos rfl
  have d01 : dl (0 : Fin 3) 1 = 0 := if_neg (by decide)
  have d02 : dl (0 : Fin 3) 2 = 0 := if_neg (by decide)
  have d10 : dl (1 : Fin 3) 0 = 0 := if_neg (by decide)
  have d12 : dl (1 : Fin 3) 2 = 0 := if_neg (by decide)
  have d20 : dl (2 : Fin 3) 0 = 0 := if_neg (by decide)
  have d21 : dl (2 : Fin 3) 1 = 0 := if_neg (by decide)
  have e : ∀ y z : Fin 3 → ℝ, sd (qc y) * sd (qc z) = ∑ b, ∑ k, ((y b : ℂ) * (z k : ℂ)) • (σ b * σ k) := by
    intro y z
    unfold sd
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => smul_mul_smul_comm _ _ _ _
  rw [e, e]
  simp only [Fin.sum_univ_three, d00, d11, d22, d01, d02, d10, d12, d20, d21]
  push_cast
  module

/-- 定理（重）：∇(f⁻¹) = μx の点では、スピン接続は S(x)[v] = (fμ/2) iσ·(x × v)。
    仮定：f(x) ≠ 0、f⁻¹ は x で微分可能 -/
theorem spinForm_radial {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (h : f x ≠ 0)
    (hd : DifferentiableAt ℝ (fun y => (f y)⁻¹) x) {μ : ℝ}
    (hμ : ∀ k, fderiv ℝ (fun y => (f y)⁻¹) x (Pi.single k 1) = μ * x k) (v : Fin 3 → ℝ) :
    spinForm f x v = Av (qc x) (qc v) ((f x * μ / 2 : ℝ) : ℂ) 0 := by
  have h1 : spinForm f x v = ∑ a, ((f x * v a : ℝ) : ℂ) • (((-(1 / 4) : ℝ) : ℂ) • ∑ b, ∑ k,
      (((μ * x k) * dl a b - (μ * x b) * dl a k : ℝ) : ℂ) • (σ b * σ k)) := by
    unfold spinForm spinMat
    refine Finset.sum_congr rfl fun a _ => ?_
    have c : cofr f a x v = f x * v a := rfl
    rw [c]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_))
    rw [conn_conformal_flat h hd, hμ k, hμ b]
  have h2 := spin_sum (f x) v (fun k => μ * x k)
  have h3 : qc (fun k => μ * x k) = (μ : ℂ) • qc x := by
    funext k
    show ((μ * x k : ℝ) : ℂ) = (μ : ℂ) * (x k : ℂ)
    exact Complex.ofReal_mul _ _
  have h4 : crossv (qc v) (qc x) = (-1 : ℂ) • crossv (qc x) (qc v) := by
    funext k
    fin_cases k
    · show (v 1 : ℂ) * x 2 - v 2 * x 1 = -1 * ((x 1 : ℂ) * v 2 - x 2 * v 1)
      ring1
    · show (v 2 : ℂ) * x 0 - v 0 * x 2 = -1 * ((x 2 : ℂ) * v 0 - x 0 * v 2)
      ring1
    · show (v 0 : ℂ) * x 1 - v 1 * x 0 = -1 * ((x 0 : ℂ) * v 1 - x 1 * v 0)
      ring1
  have h5 : dotc (qc v) (qc x) = dotc (qc x) (qc v) := by
    unfold dotc
    ring1
  rw [h1]
  refine h2.trans ?_
  rw [h3, sd_smulC, mul_smul_comm, smul_mul_assoc, sd_mul_sd, sd_mul_sd, h4, sd_smulC, h5]
  unfold Av
  push_cast
  module

/-- 計算（軽）：d|x|²[w] = 2 x·w -/
theorem rr_fderiv (x w : Fin 3 → ℝ) : fderiv ℝ rr x w = 2 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) := by
  have a : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := fun i => hasFDerivAt_apply i x
  have h := (((a 0).mul (a 0)).add ((a 1).mul (a 1))).add ((a 2).mul (a 2))
  have e : rr = fun y : Fin 3 → ℝ => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    funext y
    unfold rr
    ring1
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring1

/-- 計算（軽）：d|x|²[∂_k] = 2x_k -/
theorem rr_partial (x : Fin 3 → ℝ) (k : Fin 3) : fderiv ℝ rr x (Pi.single k 1) = 2 * x k := by
  rw [rr_fderiv]
  fin_cases k <;> simp

/-- 定理（中）：半球 ½g_{S³} のスピン接続は iσ·(x × v)/(1 + |x|²) -/
theorem spinForm_hemisphere (x v : Fin 3 → ℝ) :
    spinForm fS x v = Av (qc x) (qc v) (((1 + rr x)⁻¹ : ℝ) : ℂ) 0 := by
  have h2 : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)
  have e : (fun y => (fS y)⁻¹) = fun y => (√2)⁻¹ * (1 + rr y) := by
    funext y
    unfold fS
    rw [mul_inv, inv_inv]
  have hD : HasFDerivAt (fun y => (fS y)⁻¹) ((√2)⁻¹ • fderiv ℝ rr x) x := by
    rw [e]
    exact ((rr_diff x).hasFDerivAt.const_add 1).const_mul (√2)⁻¹
  have hμ : ∀ k, fderiv ℝ (fun y => (fS y)⁻¹) x (Pi.single k 1) = (2 * (√2)⁻¹) * x k := by
    intro k
    rw [hD.fderiv, ContinuousLinearMap.smul_apply, rr_partial, smul_eq_mul]
    ring1
  rw [spinForm_radial (fS_pos x).ne' hD.differentiableAt hμ v]
  have c : fS x * (2 * (√2)⁻¹) / 2 = (1 + rr x)⁻¹ := by
    unfold fS
    linear_combination (1 + rr x)⁻¹ * h2
  rw [c]

/-- 定理（中）：質量殻 g_{H³} のスピン接続は −iσ·(x × v)/(1 − |x|²)。仮定：|x| < 1 -/
theorem spinForm_massshell {x : Fin 3 → ℝ} (hx : rr x < 1) (v : Fin 3 → ℝ) :
    spinForm fH x v = Av (qc x) (qc v) ((-(1 - rr x)⁻¹ : ℝ) : ℂ) 0 := by
  have h0 : fH x ≠ 0 := by
    rw [← Om_fS]
    exact mul_ne_zero (Om_pos hx).ne' (fS_pos x).ne'
  have e : (fun y => (fH y)⁻¹) = fun y => (2 : ℝ)⁻¹ * (1 - rr y) := by
    funext y
    unfold fH
    rw [mul_inv, inv_inv]
  have hD : HasFDerivAt (fun y => (fH y)⁻¹) ((2 : ℝ)⁻¹ • -fderiv ℝ rr x) x := by
    rw [e]
    exact ((rr_diff x).hasFDerivAt.const_sub 1).const_mul (2 : ℝ)⁻¹
  have hμ : ∀ k, fderiv ℝ (fun y => (fH y)⁻¹) x (Pi.single k 1) = (-1) * x k := by
    intro k
    rw [hD.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, rr_partial, smul_eq_mul]
    ring1
  rw [spinForm_radial h0 hD.differentiableAt hμ v]
  have c : fH x * (-1) / 2 = -(1 - rr x)⁻¹ := by
    unfold fH
    ring1
  rw [c]

/-! ### 3. 運動量空間への引き戻し -/

/-- 運動量から開球への写像 x(p) = p/(E + m)（定義） -/
noncomputable def ballMap (m : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => q k * (energy m q + m)⁻¹

/-- 計算（中）：1 + |x|² = 2E/(E + m)、1 − |x|² = 2m/(E + m)。仮定：m > 0 -/
theorem ballMap_rr {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    1 + rr (ballMap m q) = 2 * energy m q * (energy m q + m)⁻¹ ∧
    1 - rr (ballMap m q) = 2 * m * (energy m q + m)⁻¹ := by
  have hi : (energy m q + m) * (energy m q + m)⁻¹ = 1 := mul_inv_cancel₀ (add_pos (energy_pos hm q) hm).ne'
  have hE := energy_sq hm q
  have r : rr (ballMap m q) = s q * (energy m q + m)⁻¹ ^ 2 := by
    unfold rr ballMap s
    ring1
  have hs : s q = energy m q ^ 2 - m ^ 2 := by linarith
  rw [r, hs]
  constructor
  · linear_combination ((energy m q - m) * (energy m q + m)⁻¹ - 1) * hi
  · linear_combination (-(energy m q - m) * (energy m q + m)⁻¹ - 1) * hi

/-- 補題（軽）：x(p) は開球 |x| < 1 に入る。仮定：m > 0 -/
theorem ballMap_lt {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : rr (ballMap m q) < 1 := by
  have h := (ballMap_rr hm q).2
  have h1 : 0 < 2 * m * (energy m q + m)⁻¹ :=
    mul_pos (mul_pos two_pos hm) (inv_pos.mpr (add_pos (energy_pos hm q) hm))
  linarith

/-- 定理（中）：dx(p)[w] = w/(E + m) − p dE[w]/(E + m)²（実際の Fréchet 微分）。仮定：m > 0 -/
theorem ballMap_fderiv {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    fderiv ℝ (ballMap m) q w
      = fun k => w k * (energy m q + m)⁻¹ + q k * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) := by
  have hpos : energy m q + m ≠ 0 := (add_pos (energy_pos hm q) hm).ne'
  have dE : DifferentiableAt ℝ (energy m) q := ((sm_energy hm 1).differentiable (by norm_num)) q
  have dX : DifferentiableAt ℝ (ballMap m) q := by
    refine differentiableAt_pi.2 fun k => ?_
    exact (hasFDerivAt_apply k q).differentiableAt.mul (inv_diff (dE.add_const m) hpos)
  have line : HasDerivAt (fun τ : ℝ => q + τ • w) w 0 := line_hasDerivAt q w
  have z : q + (0 : ℝ) • w = q := by rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun τ : ℝ => ballMap m (q + τ • w)) (fderiv ℝ (ballMap m) q w) 0 := by
    have d' : HasFDerivAt (ballMap m) (fderiv ℝ (ballMap m) q) (q + (0 : ℝ) • w) := by
      rw [z]
      exact dX.hasFDerivAt
    exact d'.comp_hasDerivAt (0 : ℝ) line
  have hen : HasDerivAt (fun τ : ℝ => energy m (q + τ • w)) (dEn m q w) 0 := by
    have k := energy_path hm line
    rw [z] at k
    exact k
  have hinv : HasDerivAt (fun τ : ℝ => (energy m (q + τ • w) + m)⁻¹)
      (-dEn m q w / (energy m (q + (0 : ℝ) • w) + m) ^ 2) 0 := by
    refine (hen.add_const m).inv ?_
    rw [z]
    exact hpos
  rw [z] at hinv
  have h2 : HasDerivAt (fun τ : ℝ => ballMap m (q + τ • w))
      (fun k => w k * (energy m q + m)⁻¹ + q k * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2))) 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    have hk : HasDerivAt (fun τ : ℝ => (q + τ • w) k) (w k) 0 := hasDerivAt_pi.1 line k
    have p := hk.mul hinv
    rw [z] at p
    refine p.congr_deriv ?_
    rw [div_eq_mul_inv, ← inv_pow]
    ring1
  exact h1.unique h2

/-- 計算（中）：x × dx[w] = (p × w)/(E + m)² -/
theorem ballMap_cross {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    crossv (qc (ballMap m q)) (qc (fderiv ℝ (ballMap m) q w))
      = (((energy m q + m)⁻¹ ^ 2 : ℝ) : ℂ) • crossv (qc q) (qc w) := by
  rw [ballMap_fderiv hm]
  funext k
  fin_cases k
  · show ((q 1 * (energy m q + m)⁻¹ : ℝ) : ℂ) * ((w 2 * (energy m q + m)⁻¹ + q 2 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) : ℝ) : ℂ)
        - ((q 2 * (energy m q + m)⁻¹ : ℝ) : ℂ) * ((w 1 * (energy m q + m)⁻¹ + q 1 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) : ℝ) : ℂ)
      = (((energy m q + m)⁻¹ ^ 2 : ℝ) : ℂ) * ((q 1 : ℂ) * w 2 - q 2 * w 1)
    push_cast
    ring1
  · show ((q 2 * (energy m q + m)⁻¹ : ℝ) : ℂ) * ((w 0 * (energy m q + m)⁻¹ + q 0 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) : ℝ) : ℂ)
        - ((q 0 * (energy m q + m)⁻¹ : ℝ) : ℂ) * ((w 2 * (energy m q + m)⁻¹ + q 2 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) : ℝ) : ℂ)
      = (((energy m q + m)⁻¹ ^ 2 : ℝ) : ℂ) * ((q 2 : ℂ) * w 0 - q 0 * w 2)
    push_cast
    ring1
  · show ((q 0 * (energy m q + m)⁻¹ : ℝ) : ℂ) * ((w 1 * (energy m q + m)⁻¹ + q 1 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) : ℝ) : ℂ)
        - ((q 1 * (energy m q + m)⁻¹ : ℝ) : ℂ) * ((w 0 * (energy m q + m)⁻¹ + q 0 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)) : ℝ) : ℂ)
      = (((energy m q + m)⁻¹ ^ 2 : ℝ) : ℂ) * ((q 0 : ℂ) * w 1 - q 1 * w 0)
    push_cast
    ring1

/-- 定理（重）：半球のスピン接続の引き戻しは Berry 接続 A_B。仮定：m > 0 -/
theorem spin_pullback_berry {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    spinForm fS (ballMap m q) (fderiv ℝ (ballMap m) q w) = berryForm m q w := by
  have hi : (energy m q + m) * (energy m q + m)⁻¹ = 1 := mul_inv_cancel₀ (add_pos (energy_pos hm q) hm).ne'
  have c : (2 * energy m q * (energy m q + m)⁻¹)⁻¹ * (energy m q + m)⁻¹ ^ 2 = 1 / (2 * energy m q * (energy m q + m)) := by
    rw [mul_inv, inv_inv, one_div, mul_inv (2 * energy m q) (energy m q + m)]
    linear_combination ((2 * energy m q)⁻¹ * (energy m q + m)⁻¹) * hi
  have k : (1 / (2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ))))
      = (((2 * energy m q * (energy m q + m)⁻¹)⁻¹ : ℝ) : ℂ) * (((energy m q + m)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, c]
    push_cast
    rfl
  rw [spinForm_hemisphere, berryForm_eq hm, (ballMap_rr hm q).1, k]
  unfold Av
  rw [ballMap_cross hm, sd_smulC, zero_mul, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
  congr 1
  ring1

/-- 定理（重）：質量殻のスピン接続の引き戻しは Wigner 接続 A_W。仮定：m > 0 -/
theorem spin_pullback_wigner {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    spinForm fH (ballMap m q) (fderiv ℝ (ballMap m) q w) = wignerForm m q w := by
  have hi : (energy m q + m) * (energy m q + m)⁻¹ = 1 := mul_inv_cancel₀ (add_pos (energy_pos hm q) hm).ne'
  have c : -(2 * m * (energy m q + m)⁻¹)⁻¹ * (energy m q + m)⁻¹ ^ 2 = -1 / (2 * m * (energy m q + m)) := by
    rw [mul_inv, inv_inv, neg_div, one_div, mul_inv (2 * m) (energy m q + m)]
    linear_combination (-((2 * m)⁻¹ * (energy m q + m)⁻¹)) * hi
  have k : (-1 / (2 * (m : ℂ) * ((energy m q : ℂ) + (m : ℂ))))
      = ((-(2 * m * (energy m q + m)⁻¹)⁻¹ : ℝ) : ℂ) * (((energy m q + m)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, c]
    push_cast
    rfl
  rw [spinForm_massshell (ballMap_lt hm q), wignerForm_eq hm, (ballMap_rr hm q).2, k]
  unfold Av
  rw [ballMap_cross hm, sd_smulC, zero_mul, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
  congr 1
  ring1

/-- V.1（スピン接続）の見出し（組立て・重）。m > 0、x(p) = p/(E + m) とする。
    (1) x(p) は開球 |x| < 1 に入る。
    (2) S_f は計量 f²Σdx² の Dirac 作用素 `dirac` に入っているスピン接続：Dψ = Σ_a σ_a(e_aψ + S_f[e_a]ψ)。
        ω は計量を保ち、捩れがない（Levi-Civita）。
    (3) 半球 ½g_{S³} のスピン接続の引き戻しは Berry 接続 A_B、質量殻 g_{H³} のスピン接続の引き戻しは
        Wigner 接続 A_W（ℝ³ のすべての点 p と方向 w。dx は実際の Fréchet 微分） -/
theorem v1_spin_connection_headline {m : ℝ} (hm : 0 < m) :
    (∀ q, rr (ballMap m q) < 1) ∧
    (∀ (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ), f x ≠ 0 →
      (∀ ψ : (Fin 3 → ℝ) → Fin 2 → ℂ, dirac (fr f) (cofr f) pauliL ψ x
        = ∑ a, pauliL a (fderiv ℝ ψ x (fr f a x) + (spinForm f x (fr f a x)).mulVec (ψ x))) ∧
      ∀ a b k, conn (fr f) (cofr f) a b k x = -conn (fr f) (cofr f) a k b x ∧
        conn (fr f) (cofr f) a b k x - conn (fr f) (cofr f) b a k x = strc (fr f) (cofr f) a b k x) ∧
    ∀ q w, spinForm fS (ballMap m q) (fderiv ℝ (ballMap m) q w) = berryForm m q w ∧
      spinForm fH (ballMap m q) (fderiv ℝ (ballMap m) q w) = wignerForm m q w :=
  ⟨fun q => ballMap_lt hm q, fun f x h => ⟨fun ψ => dirac_spinForm h ψ, fun a b k =>
    ⟨conn_antisymm (fr f) (cofr f) a b k x, conn_torsion_free (fr f) (cofr f) a b k x⟩⟩,
    fun q w => ⟨spin_pullback_berry hm q w, spin_pullback_wigner hm q w⟩⟩

end CFT.FrameDirac
