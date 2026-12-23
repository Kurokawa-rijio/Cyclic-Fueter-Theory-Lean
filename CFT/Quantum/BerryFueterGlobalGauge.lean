/-
  Berry 接続、Fueter 接続、Wigner 接続を ℝ³ 全体の実際の関数の微分として同定する

  m > 0 とし、p ∈ ℝ³ の関数
    E(p) = √(m² + |p|²)、n(p) = 1/√(2E(E+m))、
    V(p) = n((E+m) − iσ·p)、U(p) = (m − iσ·p)/E、
    L(p) = ((E+m) + σ·p)/√(2m(E+m))
  を考える。行列値の関数 g の外微分 dg(p)[w] は、成分ごとの Fréchet 微分で定義する（`dForm`）。
  g が C^∞ なら、点 p(t) を方向 w で通る任意の微分可能な道に沿う微分は dg(p(t))[w] に等しい
  （`md_of_smooth`）。

  示すこと（仮定は m > 0 だけ）
  * V V† = 1、det V = 1、V² = U、U U† = 1、det U = 1。V、U、L は ℝ³ の上で C^∞。
  * A_F := ½U⁻¹dU = iσ·(p×w)/(2E²) − m iσ·w/(2E²)（`fueterForm_eq`）。
  * A_B := 上†d上 + 下†d下（正エネルギー Dirac スピノルの枠）= iσ·(p×w)/(2E(E+m))
    （`berryForm_eq`、任意の方向 w）。
  * A_B = V A_F V⁻¹ − dV V⁻¹ が ℝ³ のすべての点と方向で成り立つ（`berry_fueter_global_gauge`）。
    V は ℝ³ の上でなめらかな SU(2) 値の関数なので、これは大域的なゲージ同値である。
  * A_W := L⁻¹dL の反 Hermite 部分 = −iσ·(p×w)/(2m(E+m))（`wignerForm_eq`）。
  * 輸送方程式 `CFT.Wigner.transport` を実際の L(p(t)) に適用する（`wigner_transport_path`）。
    また、任意の微分可能な W について、g = L(p(t)) W L(p₀)⁻¹ が純粋なブーストの運動
    g′ = L Z L⁻¹ g（Z は L⁻¹L′ の Hermite 部分）をみたすことと W′ = −A_W(p′)W は同値
    （`wigner_transport_iff`）。
  * 例：円運動 p(τ) = ρ(cos τ, sin τ, 0) では W(τ) = diag(e^{iκτ}, e^{−iκτ})、
    κ = (E/m − 1)/2 が輸送方程式の解で、上の定理の仮定をすべてみたす（`circle_transport`、
    `circle_transport_data`）。
-/
import CFT.Quantum.BerryWignerLorentzAction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace CFT.BerryFueterForms -- 4

open Matrix CFT.Wigner
open CFT.AlphaI_AW (sd σ σ1 σ2 σ3 crossv)
open CFT.BerryWignerSmooth (s qc)
open CFT.BerryWignerDerivation (energy berryBeta berryAlpha berryUpper berryLower boostFrame
  boostFrameInv boostFrame_inv)
open CFT.BerryWignerLorentz (momentumMat restMat lorentzAction boostFrame_hermitian
  boostFrameInv_hermitian lorentzAction_boostFrame_rest)

/-! ### (1) 行列値の関数の外微分と、道に沿う微分 -/

/-- 行列値の関数の外微分 dg(q)[w]（成分ごとの Fréchet 微分） -/
noncomputable def dForm (g : (Fin 3 → ℝ) → M2) (q w : Fin 3 → ℝ) : M2 :=
  Matrix.of fun i j => fderiv ℝ (fun q' => g q' i j) q w

/-- 成分ごとに、すべての有限階で連続微分可能（C^∞） -/
def SmM (g : (Fin 3 → ℝ) → M2) : Prop :=
  ∀ (k : ℕ) (i j : Fin 2), ContDiff ℝ k (fun q => g q i j)

/-- なめらかな g と、点 P(t) を速度 w で通る任意の道について、g(P(τ)) の微分は dg(P(t))[w] -/
theorem md_of_smooth {g : (Fin 3 → ℝ) → M2} (hg : SmM g) (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ)
    (t : ℝ) (hP : HasDerivAt P w t) : MD (fun τ => g (P τ)) (dForm g (P t) w) t := by
  intro i j
  have h1 : HasFDerivAt (fun q' => g q' i j) (fderiv ℝ (fun q' => g q' i j) (P t)) (P t) :=
    (((hg 1 i j).differentiable (by norm_num)) (P t)).hasFDerivAt
  exact h1.comp_hasDerivAt t hP

theorem line_hasDerivAt (q w : Fin 3 → ℝ) : HasDerivAt (fun τ : ℝ => q + τ • w) w 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  exact h.congr_deriv (one_smul ℝ w)

/-- 任意の道に沿う微分が D(P(t), w) なら、外微分は D -/
theorem dForm_eq {g : (Fin 3 → ℝ) → M2} (D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → M2) (hg : SmM g)
    (h : ∀ (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ), HasDerivAt P w t →
      MD (fun τ => g (P τ)) (D (P t) w) t) (q w : Fin 3 → ℝ) : dForm g q w = D q w := by
  have h1 : MD (fun τ : ℝ => g (q + τ • w)) (dForm g (q + (0 : ℝ) • w) w) 0 :=
    md_of_smooth hg (fun τ => q + τ • w) w 0 (line_hasDerivAt q w)
  have h2 : MD (fun τ : ℝ => g (q + τ • w)) (D (q + (0 : ℝ) • w) w) 0 :=
    h (fun τ => q + τ • w) w 0 (line_hasDerivAt q w)
  have h3 := MD.unique h1 h2
  have e : q + (0 : ℝ) • w = q := by rw [zero_smul, add_zero]
  rwa [e] at h3

/-! 成分ごとの微分の規則 -/

theorem md_add {A B : ℝ → M2} {Ad Bd : M2} {t : ℝ} (hA : MD A Ad t) (hB : MD B Bd t) :
    MD (fun τ => A τ + B τ) (Ad + Bd) t :=
  fun i j => (hA i j).add (hB i j)

theorem md_sub {A B : ℝ → M2} {Ad Bd : M2} {t : ℝ} (hA : MD A Ad t) (hB : MD B Bd t) :
    MD (fun τ => A τ - B τ) (Ad - Bd) t :=
  fun i j => (hA i j).sub (hB i j)

theorem md_smul {c : ℝ → ℂ} {c' : ℂ} {A : ℝ → M2} {Ad : M2} {t : ℝ} (hc : HasDerivAt c c' t)
    (hA : MD A Ad t) : MD (fun τ => c τ • A τ) (c' • A t + c t • Ad) t :=
  fun i j => hc.mul (hA i j)

theorem md_const_smul (κ : ℂ) {A : ℝ → M2} {Ad : M2} {t : ℝ} (hA : MD A Ad t) :
    MD (fun τ => κ • A τ) (κ • Ad) t :=
  fun i j => (hA i j).const_mul κ

theorem md_scalar {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (hc : HasDerivAt c c' t) :
    MD (fun τ => c τ • (1 : M2)) (c' • (1 : M2)) t :=
  fun i j => hc.mul_const ((1 : M2) i j)

theorem sd_entry (q : Fin 3 → ℝ) (i j : Fin 2) :
    sd (qc q) i j = ((q 0 : ℝ) : ℂ) * σ 0 i j + ((q 1 : ℝ) : ℂ) * σ 1 i j
      + ((q 2 : ℝ) : ℂ) * σ 2 i j := by
  simp only [sd, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, qc]

/-- σ·P(τ) の微分は σ·w -/
theorem md_sd {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ} (hP : HasDerivAt P w t) :
    MD (fun τ => sd (qc (P τ))) (sd (qc w)) t := by
  intro i j
  have hc : ∀ k : Fin 3, HasDerivAt (fun τ => ((P τ k : ℝ) : ℂ)) ((w k : ℝ) : ℂ) t :=
    fun k => (hasDerivAt_pi.1 hP k).ofReal_comp
  have h := (((hc 0).mul_const (σ 0 i j)).add ((hc 1).mul_const (σ 1 i j))).add
    ((hc 2).mul_const (σ 2 i j))
  have e : (fun τ => sd (qc (P τ)) i j) = fun τ => ((P τ 0 : ℝ) : ℂ) * σ 0 i j
      + ((P τ 1 : ℝ) : ℂ) * σ 1 i j + ((P τ 2 : ℝ) : ℂ) * σ 2 i j :=
    funext fun τ => sd_entry (P τ) i j
  rw [e, sd_entry]
  exact h

/-! C^∞ の規則 -/

theorem sm_smul {c : (Fin 3 → ℝ) → ℂ} {A : (Fin 3 → ℝ) → M2} (hc : ∀ k : ℕ, ContDiff ℝ k c)
    (hA : SmM A) : SmM (fun q => c q • A q) :=
  fun k i j => (hc k).mul (hA k i j)

theorem sm_add {A B : (Fin 3 → ℝ) → M2} (hA : SmM A) (hB : SmM B) : SmM (fun q => A q + B q) :=
  fun k i j => (hA k i j).add (hB k i j)

theorem sm_sub {A B : (Fin 3 → ℝ) → M2} (hA : SmM A) (hB : SmM B) : SmM (fun q => A q - B q) :=
  fun k i j => (hA k i j).sub (hB k i j)

theorem sm_const (C : M2) : SmM (fun _ => C) := fun _ _ _ => contDiff_const

theorem sm_ofReal {f : (Fin 3 → ℝ) → ℝ} (hf : ∀ k : ℕ, ContDiff ℝ k f) (k : ℕ) :
    ContDiff ℝ k (fun q => ((f q : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (hf k)

theorem sm_sd : SmM (fun q => sd (qc q)) := by
  intro k i j
  have hc : ∀ l : Fin 3, ContDiff ℝ k (fun q : Fin 3 → ℝ => ((q l : ℝ) : ℂ)) :=
    fun l => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ l)
  have h0 : ContDiff ℝ k (fun q : Fin 3 → ℝ => ((q 0 : ℝ) : ℂ) * σ 0 i j) :=
    (hc 0).mul contDiff_const
  have h1 : ContDiff ℝ k (fun q : Fin 3 → ℝ => ((q 1 : ℝ) : ℂ) * σ 1 i j) :=
    (hc 1).mul contDiff_const
  have h2 : ContDiff ℝ k (fun q : Fin 3 → ℝ => ((q 2 : ℝ) : ℂ) * σ 2 i j) :=
    (hc 2).mul contDiff_const
  have e : (fun q : Fin 3 → ℝ => sd (qc q) i j) = fun q => ((q 0 : ℝ) : ℂ) * σ 0 i j
      + ((q 1 : ℝ) : ℂ) * σ 1 i j + ((q 2 : ℝ) : ℂ) * σ 2 i j :=
    funext fun q => sd_entry q i j
  show ContDiff ℝ k (fun q : Fin 3 → ℝ => sd (qc q) i j)
  rw [e]
  exact (h0.add h1).add h2

/-! ### (2) 関数の定義 -/

/-- 半回転 V(q) = n((E+m) − iσ·q)、n = 1/√(2E(E+m)) -/
noncomputable def fwHalf (m : ℝ) (q : Fin 3 → ℝ) : M2 :=
  ((berryBeta m q : ℝ) : ℂ) • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) - Complex.I • sd (qc q))

/-- n((E+m) + iσ·q)（V の逆行列であり、V の Hermite 共役でもある） -/
noncomputable def fwHalfInv (m : ℝ) (q : Fin 3 → ℝ) : M2 :=
  ((berryBeta m q : ℝ) : ℂ) • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) + Complex.I • sd (qc q))

/-- Fueter の写像 U(q) = (m − iσ·q)/E -/
noncomputable def fueterU (m : ℝ) (q : Fin 3 → ℝ) : M2 :=
  (1 / (energy m q : ℂ)) • ((m : ℂ) • (1 : M2) - Complex.I • sd (qc q))

/-- (m + iσ·q)/E -/
noncomputable def fueterUInv (m : ℝ) (q : Fin 3 → ℝ) : M2 :=
  (1 / (energy m q : ℂ)) • ((m : ℂ) • (1 : M2) + Complex.I • sd (qc q))

/-- 実の内積 q·w -/
def dotr (q w : Fin 3 → ℝ) : ℝ := q 0 * w 0 + q 1 * w 1 + q 2 * w 2

/-- dE(q)[w] = q·w/E -/
noncomputable def dEn (m : ℝ) (q w : Fin 3 → ℝ) : ℝ := dotr q w / energy m q

/-- dn(q)[w] = −n³ dE (2E+m) -/
noncomputable def dNn (m : ℝ) (q w : Fin 3 → ℝ) : ℝ :=
  -(berryBeta m q) ^ 3 * dEn m q w * (2 * energy m q + m)

/-- 標準ブーストの規格化 s = √(2m(E+m)) -/
noncomputable def sOf (m : ℝ) (q : Fin 3 → ℝ) : ℝ := Real.sqrt (2 * m * (energy m q + m))

/-- ds(q)[w] -/
noncomputable def dSn (m : ℝ) (q w : Fin 3 → ℝ) : ℝ := 2 * m * dEn m q w / (2 * sOf m q)

/-! ### (3) スカラーの関係 -/

theorem s_nonneg (q : Fin 3 → ℝ) : 0 ≤ s q := by
  unfold s
  positivity

theorem mass_shell_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < m ^ 2 + s q := by
  have h1 := s_nonneg q
  have h2 : 0 < m ^ 2 := pow_pos hm 2
  linarith

theorem energy_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < energy m q :=
  Real.sqrt_pos.2 (mass_shell_pos hm q)

theorem energy_sq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : energy m q ^ 2 = m ^ 2 + s q :=
  Real.sq_sqrt (mass_shell_pos hm q).le

theorem energy_dEn {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    energy m q * dEn m q w = dotr q w := by
  unfold dEn
  exact mul_div_cancel₀ (dotr q w) (energy_pos hm q).ne'

theorem beta_arg_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < 2 * energy m q * (energy m q + m) := by
  have hE := energy_pos hm q
  positivity

theorem sOf_arg_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < 2 * m * (energy m q + m) := by
  have hE := energy_pos hm q
  positivity

theorem beta_sq_mul {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    berryBeta m q ^ 2 * (2 * energy m q * (energy m q + m)) = 1 := by
  have h := beta_arg_pos hm q
  unfold berryBeta
  rw [inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem sOf_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < sOf m q :=
  Real.sqrt_pos.2 (sOf_arg_pos hm q)

theorem sOf_sq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    sOf m q ^ 2 = 2 * m * (energy m q + m) :=
  Real.sq_sqrt (sOf_arg_pos hm q).le

theorem dotc_qc (q w : Fin 3 → ℝ) : dotc (qc q) (qc w) = ((dotr q w : ℝ) : ℂ) := by
  simp only [dotc, qc, dotr, Complex.ofReal_add, Complex.ofReal_mul]

theorem dotr_self (q : Fin 3 → ℝ) : dotr q q = s q := by
  simp only [dotr, s]
  ring

/-! 複素数にした関係 -/

theorem energy_sqC {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (energy m q : ℂ) ^ 2 = (m : ℂ) ^ 2 + dotc (qc q) (qc q) := by
  rw [dotc_qc, dotr_self]
  exact_mod_cast energy_sq hm q

theorem energy_neC {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : (energy m q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (energy_pos hm q).ne'

theorem energy_add_neC {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (energy m q : ℂ) + (m : ℂ) ≠ 0 := by
  have h : energy m q + m ≠ 0 := (add_pos (energy_pos hm q) hm).ne'
  exact_mod_cast h

theorem beta_sqC {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    ((berryBeta m q : ℝ) : ℂ) ^ 2 * (2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ))) = 1 := by
  exact_mod_cast beta_sq_mul hm q

theorem beta_sqC' {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    ((berryBeta m q : ℝ) : ℂ) ^ 2 = 1 / (2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ))) := by
  have h : 2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (energy_neC hm q)) (energy_add_neC hm q)
  rw [eq_div_iff h]
  exact beta_sqC hm q

theorem energy_dEnC {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    (energy m q : ℂ) * ((dEn m q w : ℝ) : ℂ) = dotc (qc q) (qc w) := by
  rw [dotc_qc]
  exact_mod_cast energy_dEn hm q w

theorem dNnC (m : ℝ) (q w : Fin 3 → ℝ) :
    ((dNn m q w : ℝ) : ℂ) = -((berryBeta m q : ℝ) : ℂ) ^ 3 * ((dEn m q w : ℝ) : ℂ)
      * (2 * (energy m q : ℂ) + (m : ℂ)) := by
  unfold dNn
  push_cast
  ring

/-! ### (4) スカラーの、道に沿う実際の微分 -/

theorem s_path {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ} (hP : HasDerivAt P w t) :
    HasDerivAt (fun τ => s (P τ)) (2 * dotr (P t) w) t := by
  have hk := hasDerivAt_pi.1 hP
  have h := (((hk 0).mul (hk 0)).add ((hk 1).mul (hk 1))).add ((hk 2).mul (hk 2))
  have e : (fun τ => s (P τ)) = fun τ => P τ 0 * P τ 0 + P τ 1 * P τ 1 + P τ 2 * P τ 2 := by
    funext τ
    simp only [s]
    ring
  rw [e]
  exact h.congr_deriv (by simp only [dotr]; ring)

theorem energy_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) : HasDerivAt (fun τ => energy m (P τ)) (dEn m (P t) w) t := by
  have h := (E_deriv m (fun τ => s (P τ)) (2 * dotr (P t) w) t (s_path hP)
    (mass_shell_pos hm (P t))).1
  exact h.congr_deriv (mul_div_mul_left (dotr (P t) w) (energy m (P t)) two_ne_zero)

theorem beta_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) : HasDerivAt (fun τ => berryBeta m (P τ)) (dNn m (P t) w) t :=
  n_deriv m (fun τ => energy m (P τ)) (dEn m (P t) w) t (energy_path hm hP)
    (beta_arg_pos hm (P t))

theorem sOf_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) : HasDerivAt (fun τ => sOf m (P τ)) (dSn m (P t) w) t :=
  (s_deriv m (fun τ => energy m (P τ)) (dEn m (P t) w) t (energy_path hm hP)
    (sOf_arg_pos hm (P t))).1

theorem sOf_dSn {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    sOf m q * dSn m q w = m * dEn m q w := by
  have h : sOf m q ≠ 0 := (sOf_pos hm q).ne'
  unfold dSn
  field_simp <;> ring

/-! ### (5) ℝ³ 全体での C^∞ -/

theorem sm_s (k : ℕ) : ContDiff ℝ k s := by
  have h0 : ContDiff ℝ k (fun q : Fin 3 → ℝ => q 0 ^ 2) := (contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2
  have h1 : ContDiff ℝ k (fun q : Fin 3 → ℝ => q 1 ^ 2) := (contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2
  have h2 : ContDiff ℝ k (fun q : Fin 3 → ℝ => q 2 ^ 2) := (contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2
  exact (h0.add h1).add h2

theorem sm_energy {m : ℝ} (hm : 0 < m) (k : ℕ) : ContDiff ℝ k (energy m) := by
  have h : ContDiff ℝ k (fun q : Fin 3 → ℝ => m ^ 2 + s q) := contDiff_const.add (sm_s k)
  exact h.sqrt fun q => (mass_shell_pos hm q).ne'

theorem sm_beta {m : ℝ} (hm : 0 < m) (k : ℕ) : ContDiff ℝ k (berryBeta m) := by
  have hE := sm_energy hm k
  have h : ContDiff ℝ k (fun q : Fin 3 → ℝ => 2 * energy m q * (energy m q + m)) :=
    (contDiff_const.mul hE).mul (hE.add contDiff_const)
  have h2 : ContDiff ℝ k
      (fun q : Fin 3 → ℝ => Real.sqrt (2 * energy m q * (energy m q + m))) :=
    h.sqrt fun q => (beta_arg_pos hm q).ne'
  exact h2.inv fun q => (Real.sqrt_pos.2 (beta_arg_pos hm q)).ne'

theorem sm_sOf {m : ℝ} (hm : 0 < m) (k : ℕ) : ContDiff ℝ k (sOf m) := by
  have hE := sm_energy hm k
  have h : ContDiff ℝ k (fun q : Fin 3 → ℝ => 2 * m * (energy m q + m)) :=
    contDiff_const.mul (hE.add contDiff_const)
  exact h.sqrt fun q => (sOf_arg_pos hm q).ne'

theorem sm_energy_add {m : ℝ} (hm : 0 < m) (k : ℕ) :
    ContDiff ℝ k (fun q : Fin 3 → ℝ => (energy m q : ℂ) + (m : ℂ)) :=
  (sm_ofReal (sm_energy hm) k).add contDiff_const

/-- V は ℝ³ の上で C^∞ -/
theorem sm_fwHalf {m : ℝ} (hm : 0 < m) : SmM (fwHalf m) := by
  have h1 : SmM (fun q => ((energy m q : ℂ) + (m : ℂ)) • (1 : M2)) :=
    sm_smul (sm_energy_add hm) (sm_const 1)
  have h2 : SmM (fun q => Complex.I • sd (qc q)) :=
    sm_smul (c := fun _ => Complex.I) (fun _ => contDiff_const) sm_sd
  exact sm_smul (sm_ofReal (sm_beta hm)) (sm_sub h1 h2)

/-- U は ℝ³ の上で C^∞ -/
theorem sm_fueterU {m : ℝ} (hm : 0 < m) : SmM (fueterU m) := by
  have h1 : SmM (fun _ : Fin 3 → ℝ => (m : ℂ) • (1 : M2)) := sm_const _
  have h2 : SmM (fun q => Complex.I • sd (qc q)) :=
    sm_smul (c := fun _ => Complex.I) (fun _ => contDiff_const) sm_sd
  have h3 : ∀ k : ℕ, ContDiff ℝ k (fun q : Fin 3 → ℝ => 1 / (energy m q : ℂ)) := by
    intro k
    have hr : ∀ k : ℕ, ContDiff ℝ k (fun q : Fin 3 → ℝ => (energy m q)⁻¹) :=
      fun k => (sm_energy hm k).inv fun q => (energy_pos hm q).ne'
    have e : (fun q : Fin 3 → ℝ => 1 / (energy m q : ℂ))
        = fun q => (((energy m q)⁻¹ : ℝ) : ℂ) := by
      funext q
      rw [Complex.ofReal_inv, one_div]
    rw [e]
    exact sm_ofReal hr k
  exact sm_smul h3 (sm_sub h1 h2)

theorem boostFrame_eq (m : ℝ) (q : Fin 3 → ℝ) :
    boostFrame m q = (((sOf m q)⁻¹ : ℝ) : ℂ)
      • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) + sd (qc q)) := by
  rw [Complex.ofReal_inv]
  rfl

theorem boostFrameInv_eq (m : ℝ) (q : Fin 3 → ℝ) :
    boostFrameInv m q = (((sOf m q)⁻¹ : ℝ) : ℂ)
      • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) - sd (qc q)) := by
  rw [Complex.ofReal_inv]
  rfl

theorem sm_sOf_inv {m : ℝ} (hm : 0 < m) (k : ℕ) :
    ContDiff ℝ k (fun q : Fin 3 → ℝ => (((sOf m q)⁻¹ : ℝ) : ℂ)) := by
  have hr : ∀ k : ℕ, ContDiff ℝ k (fun q : Fin 3 → ℝ => (sOf m q)⁻¹) :=
    fun k => (sm_sOf hm k).inv fun q => (sOf_pos hm q).ne'
  exact sm_ofReal hr k

/-- 標準ブースト L は ℝ³ の上で C^∞ -/
theorem sm_boostFrame {m : ℝ} (hm : 0 < m) : SmM (boostFrame m) := by
  have h1 : SmM (fun q => ((energy m q : ℂ) + (m : ℂ)) • (1 : M2)) :=
    sm_smul (sm_energy_add hm) (sm_const 1)
  have e : boostFrame m = fun q => (((sOf m q)⁻¹ : ℝ) : ℂ)
      • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) + sd (qc q)) := funext (boostFrame_eq m)
  rw [e]
  exact sm_smul (sm_sOf_inv hm) (sm_add h1 sm_sd)

theorem sm_boostFrameInv {m : ℝ} (hm : 0 < m) : SmM (boostFrameInv m) := by
  have h1 : SmM (fun q => ((energy m q : ℂ) + (m : ℂ)) • (1 : M2)) :=
    sm_smul (sm_energy_add hm) (sm_const 1)
  have e : boostFrameInv m = fun q => (((sOf m q)⁻¹ : ℝ) : ℂ)
      • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) - sd (qc q)) := funext (boostFrameInv_eq m)
  rw [e]
  exact sm_smul (sm_sOf_inv hm) (sm_sub h1 sm_sd)

theorem sm_berryUpper {m : ℝ} (hm : 0 < m) : SmM (berryUpper m) := by
  have hr : ∀ k : ℕ, ContDiff ℝ k (berryAlpha m) :=
    fun k => ((sm_energy hm k).add contDiff_const).mul (sm_beta hm k)
  exact sm_smul (sm_ofReal hr) (sm_const 1)

theorem sm_berryLower {m : ℝ} (hm : 0 < m) : SmM (berryLower m) :=
  sm_smul (sm_ofReal (sm_beta hm)) sm_sd

/-! ### (6) V と U は SU(2) に値をとり、V² = U -/

section Algebra

variable (m E n : ℂ) (p : Fin 3 → ℂ)

theorem half_mul_inv (hE : E ^ 2 = m ^ 2 + dotc p p) (hn : n ^ 2 * (2 * E * (E + m)) = 1) :
    (n • ((E + m) • (1 : M2) - Complex.I • sd p)) * (n • ((E + m) • (1 : M2) + Complex.I • sd p))
      = 1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    sd_mul_sd, cross_self, sd_zero, smul_zero, add_zero]
  linear_combination (norm := module)
    (hn - n ^ 2 * hE - n ^ 2 * dotc p p * hI) • (1 : M2)

theorem fueter_inv_mul (e : ℂ) (hE : E ^ 2 = m ^ 2 + dotc p p) (he : E * e = 1) :
    (e • (m • (1 : M2) + Complex.I • sd p)) * (e • (m • (1 : M2) - Complex.I • sd p)) = 1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    sd_mul_sd, cross_self, sd_zero, smul_zero, add_zero]
  linear_combination (norm := module)
    ((E * e + 1) * he - e ^ 2 * hE - e ^ 2 * dotc p p * hI) • (1 : M2)

theorem sd_00 : sd p 0 0 = p 2 := by
  simp [sd, Fin.sum_univ_three, σ, σ1, σ2, σ3]

theorem sd_01 : sd p 0 1 = p 0 - Complex.I * p 1 := by
  simp [sd, Fin.sum_univ_three, σ, σ1, σ2, σ3] <;> ring

theorem sd_10 : sd p 1 0 = p 0 + Complex.I * p 1 := by
  simp [sd, Fin.sum_univ_three, σ, σ1, σ2, σ3] <;> ring

theorem sd_11 : sd p 1 1 = -p 2 := by
  simp [sd, Fin.sum_univ_three, σ, σ1, σ2, σ3]

theorem half_det (hE : E ^ 2 = m ^ 2 + dotc p p) (hn : n ^ 2 * (2 * E * (E + m)) = 1) :
    (n • ((E + m) • (1 : M2) - Complex.I • sd p)).det = 1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have o00 : (1 : M2) 0 0 = 1 := rfl
  have o01 : (1 : M2) 0 1 = 0 := rfl
  have o10 : (1 : M2) 1 0 = 0 := rfl
  have o11 : (1 : M2) 1 1 = 1 := rfl
  rw [Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, sd_00, sd_01, sd_10, sd_11,
    o00, o01, o10, o11]
  simp only [dotc] at hE
  linear_combination hn - n ^ 2 * hE
    + n ^ 2 * (-(p 0 ^ 2) - p 2 ^ 2 + (Complex.I ^ 2 - 1) * p 1 ^ 2) * hI

end Algebra

theorem star_ofReal (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x

theorem star_I' : star Complex.I = -Complex.I := Complex.conj_I

theorem star_energy_add (m : ℝ) (q : Fin 3 → ℝ) :
    star ((energy m q : ℂ) + (m : ℂ)) = (energy m q : ℂ) + (m : ℂ) := by
  rw [star_add, star_ofReal, star_ofReal]

theorem sd_qc_herm (q : Fin 3 → ℝ) : (sd (qc q))ᴴ = sd (qc q) := sd_herm q

/-- V† = n((E+m) + iσ·q) -/
theorem fwHalf_conjTranspose (m : ℝ) (q : Fin 3 → ℝ) : (fwHalf m q)ᴴ = fwHalfInv m q := by
  simp only [fwHalf, fwHalfInv, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    sd_qc_herm, star_ofReal, star_energy_add, star_I', neg_smul, sub_neg_eq_add]

theorem fwHalf_mul_inv {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    fwHalf m q * fwHalfInv m q = 1 :=
  half_mul_inv (m : ℂ) (energy m q : ℂ) ((berryBeta m q : ℝ) : ℂ) (qc q) (energy_sqC hm q)
    (beta_sqC hm q)

theorem fwHalf_unitary {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    fwHalf m q * (fwHalf m q)ᴴ = 1 := by
  rw [fwHalf_conjTranspose]
  exact fwHalf_mul_inv hm q

theorem fwHalf_det {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : (fwHalf m q).det = 1 :=
  half_det (m : ℂ) (energy m q : ℂ) ((berryBeta m q : ℝ) : ℂ) (qc q) (energy_sqC hm q)
    (beta_sqC hm q)

/-- V² = U -/
theorem fwHalf_sq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    fwHalf m q * fwHalf m q = fueterU m q :=
  half_rotation_sq (m : ℂ) (energy m q : ℂ) ((berryBeta m q : ℝ) : ℂ) (qc q) (energy_sqC hm q)
    (energy_neC hm q) (energy_add_neC hm q) (beta_sqC' hm q)

theorem fueterU_unitary {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    fueterU m q * (fueterU m q)ᴴ = 1 := by
  have h := fwHalf_unitary hm q
  rw [← fwHalf_sq hm q, conjTranspose_mul]
  calc fwHalf m q * fwHalf m q * ((fwHalf m q)ᴴ * (fwHalf m q)ᴴ)
      = fwHalf m q * (fwHalf m q * (fwHalf m q)ᴴ) * (fwHalf m q)ᴴ := by noncomm_ring
    _ = 1 := by rw [h, mul_one, h]

theorem fueterU_det {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : (fueterU m q).det = 1 := by
  rw [← fwHalf_sq hm q, Matrix.det_mul, fwHalf_det hm q, one_mul]

theorem fwHalf_inv_eq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (fwHalf m q)⁻¹ = fwHalfInv m q :=
  Matrix.inv_eq_right_inv (fwHalf_mul_inv hm q)

theorem energy_mul_one_div {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (energy m q : ℂ) * (1 / (energy m q : ℂ)) = 1 :=
  mul_one_div_cancel (energy_neC hm q)

theorem fueterU_inv_eq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (fueterU m q)⁻¹ = fueterUInv m q :=
  Matrix.inv_eq_left_inv (fueter_inv_mul (m : ℂ) (energy m q : ℂ) (qc q)
    (1 / (energy m q : ℂ)) (energy_sqC hm q) (energy_mul_one_div hm q))

theorem boostFrame_inv_eq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (boostFrame m q)⁻¹ = boostFrameInv m q :=
  Matrix.inv_eq_left_inv (boostFrame_inv hm q).1

/-! ### (7) V、U、L、Dirac スピノルの枠の実際の外微分 -/

/-- dV(q)[w] の明示式 -/
noncomputable def dHalf (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  ((dNn m q w : ℝ) : ℂ) • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) - Complex.I • sd (qc q))
    + ((berryBeta m q : ℝ) : ℂ) • (((dEn m q w : ℝ) : ℂ) • (1 : M2) - Complex.I • sd (qc w))

theorem energy_add_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) :
    HasDerivAt (fun τ => (energy m (P τ) : ℂ) + (m : ℂ)) ((dEn m (P t) w : ℝ) : ℂ) t :=
  (energy_path hm hP).ofReal_comp.add_const (m : ℂ)

theorem fwHalf_path {m : ℝ} (hm : 0 < m) (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ)
    (hP : HasDerivAt P w t) : MD (fun τ => fwHalf m (P τ)) (dHalf m (P t) w) t := by
  have h := md_smul (beta_path hm hP).ofReal_comp
    (md_sub (md_scalar (energy_add_path hm hP)) (md_const_smul Complex.I (md_sd hP)))
  exact h

theorem dForm_fwHalf {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    dForm (fwHalf m) q w = dHalf m q w :=
  dForm_eq (dHalf m) (sm_fwHalf hm) (fwHalf_path hm) q w

/-- dU(q)[w] の明示式 -/
noncomputable def dFueter (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  (-((dEn m q w : ℝ) : ℂ) * (1 / (energy m q : ℂ)) ^ 2)
      • ((m : ℂ) • (1 : M2) - Complex.I • sd (qc q))
    + (1 / (energy m q : ℂ)) • (0 - Complex.I • sd (qc w))

theorem one_div_energy_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) :
    HasDerivAt (fun τ => 1 / (energy m (P τ) : ℂ))
      (-((dEn m (P t) w : ℝ) : ℂ) * (1 / (energy m (P t) : ℂ)) ^ 2) t := by
  have h := ((energy_path hm hP).inv (energy_pos hm (P t)).ne').ofReal_comp
  have e : (fun τ => 1 / (energy m (P τ) : ℂ)) = fun τ => (((energy m (P τ))⁻¹ : ℝ) : ℂ) := by
    funext τ
    rw [Complex.ofReal_inv, one_div]
  rw [e]
  refine h.congr_deriv ?_
  rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, one_div, inv_pow, div_eq_mul_inv]

theorem fueterU_path {m : ℝ} (hm : 0 < m) (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ)
    (hP : HasDerivAt P w t) : MD (fun τ => fueterU m (P τ)) (dFueter m (P t) w) t := by
  have h := md_smul (one_div_energy_path hm hP)
    (md_sub (MD.const ((m : ℂ) • (1 : M2)) t) (md_const_smul Complex.I (md_sd hP)))
  exact h

theorem dForm_fueterU {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    dForm (fueterU m) q w = dFueter m q w :=
  dForm_eq (dFueter m) (sm_fueterU hm) (fueterU_path hm) q w

/-- dL(q)[w] の明示式（`CFT.Wigner.boostD` に実際の微分を入れたもの） -/
noncomputable def dBoost (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  boostD (m : ℂ) (energy m q : ℂ) (((sOf m q)⁻¹ : ℝ) : ℂ) ((dEn m q w : ℝ) : ℂ)
    ((dSn m q w : ℝ) : ℂ) (qc q) (qc w)

theorem sOf_inv_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) :
    HasDerivAt (fun τ => (((sOf m (P τ))⁻¹ : ℝ) : ℂ))
      (-(((dSn m (P t) w : ℝ) : ℂ) * (((sOf m (P t))⁻¹ : ℝ) : ℂ) ^ 2)) t := by
  have h := ((sOf_path hm hP).inv (sOf_pos hm (P t)).ne').ofReal_comp
  refine h.congr_deriv ?_
  rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow,
    neg_div, div_eq_mul_inv]

theorem boostFrame_path {m : ℝ} (hm : 0 < m) (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ)
    (hP : HasDerivAt P w t) : MD (fun τ => boostFrame m (P τ)) (dBoost m (P t) w) t := by
  have h := md_smul (sOf_inv_path hm hP)
    (md_add (md_scalar (energy_add_path hm hP)) (md_sd hP))
  have e : (fun τ => boostFrame m (P τ)) = fun τ => (((sOf m (P τ))⁻¹ : ℝ) : ℂ)
      • (((energy m (P τ) : ℂ) + (m : ℂ)) • (1 : M2) + sd (qc (P τ))) :=
    funext fun τ => boostFrame_eq m (P τ)
  have d : dBoost m (P t) w
      = (-(((dSn m (P t) w : ℝ) : ℂ) * (((sOf m (P t))⁻¹ : ℝ) : ℂ) ^ 2))
          • (((energy m (P t) : ℂ) + (m : ℂ)) • (1 : M2) + sd (qc (P t)))
        + (((sOf m (P t))⁻¹ : ℝ) : ℂ) • (((dEn m (P t) w : ℝ) : ℂ) • (1 : M2) + sd (qc w)) := by
    unfold dBoost boostD
    module
  rw [e, d]
  exact h

theorem dForm_boostFrame {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    dForm (boostFrame m) q w = dBoost m q w :=
  dForm_eq (dBoost m) (sm_boostFrame hm) (boostFrame_path hm) q w

/-- 上成分の微分 dα -/
noncomputable def dAlpha (m : ℝ) (q w : Fin 3 → ℝ) : ℝ :=
  dEn m q w * berryBeta m q + (energy m q + m) * dNn m q w

theorem berryUpper_path {m : ℝ} (hm : 0 < m) (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ)
    (hP : HasDerivAt P w t) :
    MD (fun τ => berryUpper m (P τ)) (((dAlpha m (P t) w : ℝ) : ℂ) • (1 : M2)) t := by
  have h : HasDerivAt (fun τ => berryAlpha m (P τ)) (dAlpha m (P t) w) t :=
    ((energy_path hm hP).add_const m).mul (beta_path hm hP)
  exact md_scalar h.ofReal_comp

theorem dForm_berryUpper {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    dForm (berryUpper m) q w = ((dAlpha m q w : ℝ) : ℂ) • (1 : M2) :=
  dForm_eq (fun q w => ((dAlpha m q w : ℝ) : ℂ) • (1 : M2)) (sm_berryUpper hm)
    (berryUpper_path hm) q w

theorem berryLower_path {m : ℝ} (hm : 0 < m) (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ)
    (hP : HasDerivAt P w t) :
    MD (fun τ => berryLower m (P τ)) (((dNn m (P t) w : ℝ) : ℂ) • sd (qc (P t))
      + ((berryBeta m (P t) : ℝ) : ℂ) • sd (qc w)) t := by
  have h := md_smul (beta_path hm hP).ofReal_comp (md_sd hP)
  exact h

theorem dForm_berryLower {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    dForm (berryLower m) q w = ((dNn m q w : ℝ) : ℂ) • sd (qc q)
      + ((berryBeta m q : ℝ) : ℂ) • sd (qc w) :=
  dForm_eq (fun q w => ((dNn m q w : ℝ) : ℂ) • sd (qc q)
    + ((berryBeta m q : ℝ) : ℂ) • sd (qc w)) (sm_berryLower hm) (berryLower_path hm) q w

/-! ### (8) 三つの接続の形 -/

/-- Fueter 接続 A_F = ½U⁻¹dU -/
noncomputable def fueterForm (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  (1 / 2 : ℂ) • ((fueterU m q)⁻¹ * dForm (fueterU m) q w)

/-- Berry 接続 A_B = 上†d上 + 下†d下（正エネルギー Dirac スピノルの枠） -/
noncomputable def berryForm (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  (berryUpper m q)ᴴ * dForm (berryUpper m) q w + (berryLower m q)ᴴ * dForm (berryLower m) q w

/-- Wigner 接続 A_W = (L⁻¹dL の反 Hermite 部分) -/
noncomputable def wignerForm (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  antiH ((boostFrame m q)⁻¹ * dForm (boostFrame m) q w)

/-- U⁻¹dU の代数の部分（e = 1/E） -/
theorem fueter_alg (m E e dE : ℂ) (p v : Fin 3 → ℂ) (hE : E ^ 2 = m ^ 2 + dotc p p)
    (he : E * e = 1) (hdE : E * dE = dotc p v) :
    (e • (m • (1 : M2) + Complex.I • sd p))
        * ((-dE * e ^ 2) • (m • (1 : M2) - Complex.I • sd p) + e • (0 - Complex.I • sd v))
      = Av p v (e ^ 2) (-m * e ^ 2) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [Av, zero_sub, mul_neg, smul_neg, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, sd_mul_sd, cross_self, sd_zero, smul_zero, add_zero]
  linear_combination (norm := module)
    ((dE * e ^ 3 * dotc p p - e ^ 2 * dotc p v) * hI + dE * e ^ 3 * hE - e ^ 2 * hdE
      - e ^ 2 * E * dE * he) • (1 : M2)
    + ((-(Complex.I * e ^ 2)) * hI) • sd (crossv p v)

/-- 【V.1】A_F = ½U⁻¹dU = iσ·(q×w)/(2E²) − m iσ·w/(2E²)。微分は実際の U の微分。 -/
theorem fueterForm_eq {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    fueterForm m q w = Av (qc q) (qc w) (1 / (2 * (energy m q : ℂ) ^ 2))
      (-(m : ℂ) / (2 * (energy m q : ℂ) ^ 2)) := by
  have h := fueter_alg (m : ℂ) (energy m q : ℂ) (1 / (energy m q : ℂ)) ((dEn m q w : ℝ) : ℂ)
    (qc q) (qc w) (energy_sqC hm q) (energy_mul_one_div hm q) (energy_dEnC hm q w)
  have h' : (fueterU m q)⁻¹ * dForm (fueterU m) q w
      = Av (qc q) (qc w) ((1 / (energy m q : ℂ)) ^ 2) (-(m : ℂ) * (1 / (energy m q : ℂ)) ^ 2) := by
    rw [fueterU_inv_eq hm q, dForm_fueterU hm q w]
    exact h
  have a1 : (1 / (2 * (energy m q : ℂ) ^ 2)) = (1 / 2 : ℂ) * (1 / (energy m q : ℂ)) ^ 2 := by
    ring
  have a2 : (-(m : ℂ) / (2 * (energy m q : ℂ) ^ 2))
      = (1 / 2 : ℂ) * (-(m : ℂ) * (1 / (energy m q : ℂ)) ^ 2) := by
    ring
  rw [fueterForm, h', a1, a2]
  simp only [Av]
  module

theorem berry_norm_deriv {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    berryAlpha m q * dAlpha m q w + berryBeta m q * dNn m q w * s q
      + berryBeta m q ^ 2 * dotr q w = 0 := by
  have hb := beta_sq_mul hm q
  have hE := energy_sq hm q
  have hd := energy_dEn hm q w
  unfold berryAlpha dAlpha dNn
  linear_combination
    (-(berryBeta m q ^ 2 * dEn m q w * (2 * energy m q + m))) * hb
    + berryBeta m q ^ 4 * dEn m q w * (2 * energy m q + m) * hE
    - berryBeta m q ^ 2 * hd

/-- 【V.1】A_B = iσ·(q×w)/(2E(E+m))。Dirac スピノルの枠の実際の微分から、任意の方向 w で。 -/
theorem berryForm_eq {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    berryForm m q w = Av (qc q) (qc w)
      (1 / (2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ)))) 0 := by
  have hn : ((berryAlpha m q : ℝ) : ℂ) * ((dAlpha m q w : ℝ) : ℂ)
      + ((berryBeta m q : ℝ) : ℂ) * ((dNn m q w : ℝ) : ℂ) * dotc (qc q) (qc q)
      + ((berryBeta m q : ℝ) : ℂ) ^ 2 * dotc (qc q) (qc w) = 0 := by
    rw [dotc_qc, dotc_qc, dotr_self]
    exact_mod_cast berry_norm_deriv hm q w
  have hU : (berryUpper m q)ᴴ = ((berryAlpha m q : ℝ) : ℂ) • (1 : M2) := by
    simp only [berryUpper, conjTranspose_smul, conjTranspose_one, star_ofReal]
  have hL : (berryLower m q)ᴴ = ((berryBeta m q : ℝ) : ℂ) • sd (qc q) := by
    simp only [berryLower, conjTranspose_smul, sd_qc_herm, star_ofReal]
  rw [berryForm, hU, hL, dForm_berryUpper hm, dForm_berryLower hm, ← beta_sqC' hm q]
  simp only [Av, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sd_mul_sd, cross_self,
    sd_zero, smul_zero, add_zero]
  linear_combination (norm := module) hn • (1 : M2)

/-- 【V.1】A_W = −iσ·(q×w)/(2m(E+m))。標準ブースト L の実際の微分から、任意の方向 w で。 -/
theorem wignerForm_eq {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    wignerForm m q w = Av (qc q) (qc w)
      (-1 / (2 * (m : ℂ) * ((energy m q : ℂ) + (m : ℂ)))) 0 := by
  have hs := sOf_sq hm q
  have hsi : sOf m q * (sOf m q)⁻¹ = 1 := mul_inv_cancel₀ (sOf_pos hm q).ne'
  have hE : energy m q ^ 2 = m ^ 2 + (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) := by
    rw [energy_sq hm q, ← dotr_self]
    rfl
  have h := wigner_AW m (energy m q) (sOf m q) (sOf m q)⁻¹ (dEn m q w) (dSn m q w) q w hE hs hsi
    (energy_dEn hm q w) (sOf_dSn hm q w)
  have hc := wigner_coeff (m : ℂ) (energy m q : ℂ) ((sOf m q : ℝ) : ℂ) (((sOf m q)⁻¹ : ℝ) : ℂ)
    (by exact_mod_cast hs) (by exact_mod_cast hsi) (Complex.ofReal_ne_zero.2 hm.ne')
    (energy_add_neC hm q)
  rw [hc] at h
  rw [wignerForm, boostFrame_inv_eq hm q, dForm_boostFrame hm q w, boostFrameInv_eq]
  exact h

/-! ### (9) 大域的なゲージ同値 -/

/-- 【V.1】A_B = V A_F V⁻¹ − dV V⁻¹（ℝ³ のすべての点 q と方向 w で）。
    種類：定理。強さ：三つの量はどれも実際の関数とその外微分から定義したもの。V は ℝ³ の上で
    C^∞ な SU(2) 値の関数（`sm_fwHalf`、`fwHalf_unitary`、`fwHalf_det`）なので大域的。
    仮定：`0 < m` だけ。 -/
theorem berry_fueter_global_gauge {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    berryForm m q w = fwHalf m q * fueterForm m q w * (fwHalf m q)⁻¹
      - dForm (fwHalf m) q w * (fwHalf m q)⁻¹ := by
  have h : fwHalf m q * Av (qc q) (qc w) (1 / (2 * (energy m q : ℂ) ^ 2))
        (-(m : ℂ) / (2 * (energy m q : ℂ) ^ 2))
      - (((berryBeta m q : ℝ) : ℂ) • (((dEn m q w : ℝ) : ℂ) • (1 : M2) - Complex.I • sd (qc w))
        + ((dNn m q w : ℝ) : ℂ)
          • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) - Complex.I • sd (qc q)))
      = Av (qc q) (qc w) (1 / (2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ)))) 0
        * fwHalf m q :=
    berry_fueter_gauge (m : ℂ) (energy m q : ℂ) ((berryBeta m q : ℝ) : ℂ)
      ((dNn m q w : ℝ) : ℂ) ((dEn m q w : ℝ) : ℂ) (qc q) (qc w) (energy_neC hm q)
      (energy_add_neC hm q) (energy_sqC hm q) (energy_dEnC hm q w) (beta_sqC' hm q) (dNnC m q w)
  have hd : dForm (fwHalf m) q w
      = ((berryBeta m q : ℝ) : ℂ) • (((dEn m q w : ℝ) : ℂ) • (1 : M2) - Complex.I • sd (qc w))
        + ((dNn m q w : ℝ) : ℂ)
          • (((energy m q : ℂ) + (m : ℂ)) • (1 : M2) - Complex.I • sd (qc q)) := by
    rw [dForm_fwHalf hm q w, dHalf]
    exact add_comm _ _
  rw [← hd, ← fueterForm_eq hm q w, ← berryForm_eq hm q w] at h
  have hV : fwHalf m q * (fwHalf m q)⁻¹ = 1 := by
    rw [fwHalf_inv_eq hm q]
    exact fwHalf_mul_inv hm q
  calc berryForm m q w = berryForm m q w * (fwHalf m q * (fwHalf m q)⁻¹) := by rw [hV, mul_one]
    _ = berryForm m q w * fwHalf m q * (fwHalf m q)⁻¹ := (mul_assoc _ _ _).symm
    _ = (fwHalf m q * fueterForm m q w - dForm (fwHalf m) q w) * (fwHalf m q)⁻¹ := by rw [h]
    _ = fwHalf m q * fueterForm m q w * (fwHalf m q)⁻¹
          - dForm (fwHalf m) q w * (fwHalf m q)⁻¹ := sub_mul _ _ _

/-! ### (10) 標準ブーストの輸送方程式 -/

theorem boost_mul_self {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (m : ℂ) • (boostFrame m q * boostFrame m q) = momentumMat m q := by
  have h := lorentzAction_boostFrame_rest hm q
  unfold lorentzAction restMat at h
  rw [boostFrame_hermitian hm q] at h
  rw [← h]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one]

/-- 【V.1】輸送方程式 `CFT.Wigner.transport` を実際の L(p(τ)) に適用したもの。
    p(τ) は時刻 t で微分可能な任意の道。g(τ) は p₀ を p(τ) に運ぶ SL(2,ℂ) の運動で、時刻 t で
    静止系の純粋なブースト Z（Hermite）を積み重ねる：g′ = L Z L⁻¹ g。
    結論：W = L(p(τ))⁻¹ g L(p₀) は W′W† = −A_W(p′)、A_W = −iσ·(p×p′)/(2m(E+m))。
    仮定をみたす例は `circle_transport_data`。 -/
theorem wigner_transport_path {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) (q0 : Fin 3 → ℝ) {g : ℝ → M2} {Z : M2} (hZ : Zᴴ = Z)
    (hshell : ∀ τ, lorentzAction (g τ) (momentumMat m q0) = momentumMat m (P τ))
    (hg : MD g (boostFrame m (P t) * Z * boostFrameInv m (P t) * g t) t) :
    ∃ Wd, MD (fun τ => boostFrameInv m (P τ) * g τ * boostFrame m q0) Wd t
      ∧ Wd * (boostFrameInv m (P t) * g t * boostFrame m q0)ᴴ
        = -Av (qc (P t)) (qc w) (-1 / (2 * (m : ℂ) * ((energy m (P t) : ℂ) + (m : ℂ)))) 0 := by
  have hsh : ∀ τ, g τ * (boostFrame m q0 * boostFrame m q0) * (g τ)ᴴ
      = boostFrame m (P τ) * boostFrame m (P τ) := by
    intro τ
    have h := hshell τ
    unfold lorentzAction at h
    rw [← boost_mul_self hm q0, ← boost_mul_self hm (P τ), mul_smul_comm, smul_mul_assoc] at h
    exact smul_right_injective M2 (Complex.ofReal_ne_zero.2 hm.ne') h
  obtain ⟨Wd, h1, h2⟩ := transport (L := fun τ => boostFrame m (P τ))
    (Li := fun τ => boostFrameInv m (P τ)) (g := g) (Ld := dForm (boostFrame m) (P t) w)
    (Lid := dForm (boostFrameInv m) (P t) w) (Z := Z) (L0 := boostFrame m q0) (t := t)
    (fun τ => (boostFrame_inv hm (P τ)).1) (fun τ => (boostFrame_inv hm (P τ)).2)
    (fun τ => boostFrameInv_hermitian m (P τ)) (boostFrame_hermitian hm q0) hsh
    (md_of_smooth (sm_boostFrame hm) P w t hP) (md_of_smooth (sm_boostFrameInv hm) P w t hP) hg hZ
  refine ⟨Wd, h1, ?_⟩
  rw [← wignerForm_eq hm (P t) w, wignerForm, boostFrame_inv_eq hm (P t)]
  exact h2

/-- L⁻¹dL の Hermite 部分：道 p(τ) を実現する静止系のブーストの速度 -/
noncomputable def boostZ (m : ℝ) (q w : Fin 3 → ℝ) : M2 :=
  (1 / 2 : ℂ) • ((boostFrame m q)⁻¹ * dForm (boostFrame m) q w
    + ((boostFrame m q)⁻¹ * dForm (boostFrame m) q w)ᴴ)

theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  have h := star_ofReal (1 / 2)
  push_cast at h
  exact h

theorem boostZ_herm (m : ℝ) (q w : Fin 3 → ℝ) : (boostZ m q w)ᴴ = boostZ m q w := by
  rw [boostZ, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, star_half,
    add_comm]

theorem boostZ_add_wigner (m : ℝ) (q w : Fin 3 → ℝ) :
    (boostFrame m q)⁻¹ * dForm (boostFrame m) q w = boostZ m q w + wignerForm m q w := by
  rw [boostZ, wignerForm, antiH]
  module

theorem transport_iff_alg (L Li Ld Li0 L0 Wt Wd Z A : M2) (h1 : Li * L = 1) (h1' : L * Li = 1)
    (h2 : Li0 * L0 = 1) (hY : Li * Ld = Z + A) :
    (Ld * Wt + L * Wd) * Li0 + L * Wt * 0 = L * Z * Li * (L * Wt * Li0) ↔ Wd = -A * Wt := by
  have k1 : L * Z * Li * (L * Wt * Li0) = L * Z * Wt * Li0 := by
    calc L * Z * Li * (L * Wt * Li0) = L * Z * (Li * L) * Wt * Li0 := by noncomm_ring
      _ = L * Z * Wt * Li0 := by rw [h1, mul_one]
  have k2 : Ld = L * Z + L * A := by
    calc Ld = L * Li * Ld := by rw [h1', one_mul]
      _ = L * (Li * Ld) := mul_assoc _ _ _
      _ = L * Z + L * A := by rw [hY, mul_add]
  rw [k1, k2, mul_zero, add_zero]
  constructor
  · intro h
    have h3 : L * (Wd + A * Wt) * Li0 = 0 := by
      have e : L * (Wd + A * Wt) * Li0
          = ((L * Z + L * A) * Wt + L * Wd) * Li0 - L * Z * Wt * Li0 := by noncomm_ring
      rw [e, h, sub_self]
    have h4 : Wd + A * Wt = 0 := by
      calc Wd + A * Wt = Li * L * (Wd + A * Wt) * (Li0 * L0) := by rw [h1, h2, one_mul, mul_one]
        _ = Li * (L * (Wd + A * Wt) * Li0) * L0 := by noncomm_ring
        _ = 0 := by rw [h3, mul_zero, zero_mul]
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h4
  · intro h
    rw [h]
    noncomm_ring

/-- 【V.1】任意の微分可能な道 p(τ) と任意の微分可能な W(τ) について、
    g = L(p(τ)) W L(p₀)⁻¹ が純粋なブーストの運動 g′ = L Z L⁻¹ g（Z = L⁻¹dL の Hermite 部分）を
    みたすことと、W が A_W の平行移動の方程式 W′ = −A_W(p′)W をみたすことは同値。
    仮定：`0 < m` と微分可能性だけ。 -/
theorem wigner_transport_iff {m : ℝ} (hm : 0 < m) {P : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {t : ℝ}
    (hP : HasDerivAt P w t) (q0 : Fin 3 → ℝ) {W : ℝ → M2} {Wd : M2} (hW : MD W Wd t) :
    MD (fun τ => boostFrame m (P τ) * W τ * boostFrameInv m q0)
        (boostFrame m (P t) * boostZ m (P t) w * boostFrameInv m (P t)
          * (boostFrame m (P t) * W t * boostFrameInv m q0)) t
      ↔ Wd = -wignerForm m (P t) w * W t := by
  have hD : MD (fun τ => boostFrame m (P τ) * W τ * boostFrameInv m q0)
      ((dForm (boostFrame m) (P t) w * W t + boostFrame m (P t) * Wd) * boostFrameInv m q0
        + boostFrame m (P t) * W t * 0) t :=
    ((md_of_smooth (sm_boostFrame hm) P w t hP).mul hW).mul (MD.const (boostFrameInv m q0) t)
  have hY : boostFrameInv m (P t) * dForm (boostFrame m) (P t) w
      = boostZ m (P t) w + wignerForm m (P t) w := by
    rw [← boostFrame_inv_eq hm (P t)]
    exact boostZ_add_wigner m (P t) w
  have halg := transport_iff_alg (boostFrame m (P t)) (boostFrameInv m (P t))
    (dForm (boostFrame m) (P t) w) (boostFrameInv m q0) (boostFrame m q0) (W t) Wd
    (boostZ m (P t) w) (wignerForm m (P t) w) (boostFrame_inv hm (P t)).1
    (boostFrame_inv hm (P t)).2 (boostFrame_inv hm q0).1 hY
  constructor
  · intro h
    exact halg.1 (MD.unique hD h)
  · intro h
    have e := halg.2 h
    rw [e] at hD
    exact hD

/-- W がユニタリなら、g = L(p(τ)) W L(p₀)⁻¹ は p₀ を p(τ) に運ぶ -/
theorem shell_of_unitary {m : ℝ} (hm : 0 < m) (q q0 : Fin 3 → ℝ) (W : M2) (hW : W * Wᴴ = 1) :
    lorentzAction (boostFrame m q * W * boostFrameInv m q0) (momentumMat m q0)
      = momentumMat m q := by
  have h0 := boostFrame_inv hm q0
  have k : boostFrame m q * W * boostFrameInv m q0 * (boostFrame m q0 * boostFrame m q0)
      * (boostFrameInv m q0 * (Wᴴ * boostFrame m q)) = boostFrame m q * boostFrame m q := by
    calc boostFrame m q * W * boostFrameInv m q0 * (boostFrame m q0 * boostFrame m q0)
          * (boostFrameInv m q0 * (Wᴴ * boostFrame m q))
        = boostFrame m q * W * (boostFrameInv m q0 * boostFrame m q0)
          * (boostFrame m q0 * boostFrameInv m q0) * Wᴴ * boostFrame m q := by noncomm_ring
      _ = boostFrame m q * (W * Wᴴ) * boostFrame m q := by
          rw [h0.1, h0.2, mul_one, mul_one, mul_assoc (boostFrame m q) W Wᴴ]
      _ = boostFrame m q * boostFrame m q := by rw [hW, mul_one]
  unfold lorentzAction
  rw [← boost_mul_self hm q0, ← boost_mul_self hm q, conjTranspose_mul, conjTranspose_mul,
    boostFrame_hermitian hm q, boostFrameInv_hermitian m q0, mul_smul_comm, smul_mul_assoc, k]

/-! ### (11) 例：円運動（Thomas 歳差） -/

/-- 円 p(τ) = ρ(cos τ, sin τ, 0) -/
noncomputable def circ (ρ τ : ℝ) : Fin 3 → ℝ := ![ρ * Real.cos τ, ρ * Real.sin τ, 0]

/-- その速度 -/
noncomputable def circV (ρ τ : ℝ) : Fin 3 → ℝ := ![ρ * -Real.sin τ, ρ * Real.cos τ, 0]

theorem circ_hasDerivAt (ρ τ : ℝ) : HasDerivAt (circ ρ) (circV ρ τ) τ := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · exact (Real.hasDerivAt_cos τ).const_mul ρ
  · exact (Real.hasDerivAt_sin τ).const_mul ρ
  · exact hasDerivAt_const τ (0 : ℝ)

theorem circ_s (ρ τ : ℝ) : s (circ ρ τ) = ρ ^ 2 := by
  show (ρ * Real.cos τ) ^ 2 + (ρ * Real.sin τ) ^ 2 + (0 : ℝ) ^ 2 = ρ ^ 2
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq τ

theorem circ_energy (m ρ τ : ℝ) : energy m (circ ρ τ) = Real.sqrt (m ^ 2 + ρ ^ 2) := by
  unfold energy
  rw [circ_s]

theorem circ_cross (ρ τ : ℝ) : crossr (circ ρ τ) (circV ρ τ) = ![0, 0, ρ ^ 2] := by
  funext k
  fin_cases k
  · show ρ * Real.sin τ * 0 - 0 * (ρ * Real.cos τ) = 0
    ring
  · show 0 * (ρ * -Real.sin τ) - ρ * Real.cos τ * 0 = 0
    ring
  · show ρ * Real.cos τ * (ρ * Real.cos τ) - ρ * Real.sin τ * (ρ * -Real.sin τ) = ρ ^ 2
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq τ

/-- 歳差の角速度の半分 κ = ρ²/(2m(E+m)) -/
noncomputable def kap (m ρ : ℝ) : ℝ := ρ ^ 2 / (2 * m * (Real.sqrt (m ^ 2 + ρ ^ 2) + m))

/-- κ = (E/m − 1)/2（Thomas 歳差の γ − 1） -/
theorem kap_eq {m : ℝ} (hm : 0 < m) (ρ : ℝ) :
    kap m ρ = (Real.sqrt (m ^ 2 + ρ ^ 2) / m - 1) / 2 := by
  have hp : 0 < m ^ 2 + ρ ^ 2 := by positivity
  have hE : 0 < Real.sqrt (m ^ 2 + ρ ^ 2) := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt (m ^ 2 + ρ ^ 2) ^ 2 = m ^ 2 + ρ ^ 2 := Real.sq_sqrt hp.le
  have hEm : Real.sqrt (m ^ 2 + ρ ^ 2) + m ≠ 0 := by positivity
  have hd : 2 * m * (Real.sqrt (m ^ 2 + ρ ^ 2) + m) ≠ 0 := by positivity
  have hr : (Real.sqrt (m ^ 2 + ρ ^ 2) / m - 1) / 2
      = (Real.sqrt (m ^ 2 + ρ ^ 2) - m) / (2 * m) := by
    rw [div_sub_one hm.ne', div_div, mul_comm m 2]
  rw [kap, hr, div_eq_div_iff hd (by positivity)]
  linear_combination (-(2 * m)) * hsq

theorem sd_axis (x : ℝ) : sd (ofR ![0, 0, x]) = (x : ℂ) • σ3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sd, ofR, Fin.sum_univ_three, σ, σ1, σ2, σ3]

theorem circ_wignerForm {m : ℝ} (hm : 0 < m) (ρ τ : ℝ) :
    wignerForm m (circ ρ τ) (circV ρ τ) = (-(Complex.I * ((kap m ρ : ℝ) : ℂ))) • σ3 := by
  have hx : crossv (qc (circ ρ τ)) (qc (circV ρ τ)) = ofR ![0, 0, ρ ^ 2] := by
    rw [← circ_cross ρ τ]
    exact cross_ofR (circ ρ τ) (circV ρ τ)
  rw [wignerForm_eq hm, Av, hx, sd_axis, circ_energy, zero_mul, zero_smul, add_zero, smul_smul]
  congr 1
  unfold kap
  push_cast
  ring

/-- 円に沿う Wigner 回転 W(τ) = diag(e^{iκτ}, e^{−iκτ}) -/
noncomputable def circW (m ρ τ : ℝ) : M2 :=
  !![Complex.exp (Complex.I * ((kap m ρ : ℝ) : ℂ) * (τ : ℂ)), 0;
    0, Complex.exp (-(Complex.I * ((kap m ρ : ℝ) : ℂ)) * (τ : ℂ))]

theorem exp_path (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => Complex.exp (c * (τ : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul c).cexp
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_one, mul_one, mul_comm]

theorem diag_alg (c x y : ℂ) :
    (!![c * x, 0; 0, -c * y] : M2) = -(-c • σ3) * !![x, 0; 0, y] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ3, Matrix.mul_apply, Fin.sum_univ_two]

theorem circW_path (m ρ t : ℝ) :
    MD (circW m ρ) (!![Complex.I * ((kap m ρ : ℝ) : ℂ)
        * Complex.exp (Complex.I * ((kap m ρ : ℝ) : ℂ) * (t : ℂ)), 0;
      0, -(Complex.I * ((kap m ρ : ℝ) : ℂ))
        * Complex.exp (-(Complex.I * ((kap m ρ : ℝ) : ℂ)) * (t : ℂ))]) t := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact exp_path (Complex.I * ((kap m ρ : ℝ) : ℂ)) t
  · exact hasDerivAt_const t (0 : ℂ)
  · exact hasDerivAt_const t (0 : ℂ)
  · exact exp_path (-(Complex.I * ((kap m ρ : ℝ) : ℂ))) t

theorem star_exp (κ τ : ℝ) :
    star (Complex.exp (Complex.I * (κ : ℂ) * (τ : ℂ)))
      = Complex.exp (-(Complex.I * (κ : ℂ)) * (τ : ℂ)) := by
  have h := (Complex.exp_conj (Complex.I * (κ : ℂ) * (τ : ℂ))).symm
  rw [_root_.map_mul, _root_.map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_mul] at h
  exact h

theorem circW_unitary (m ρ τ : ℝ) : circW m ρ τ * (circW m ρ τ)ᴴ = 1 := by
  have h1 := star_exp (kap m ρ) τ
  have h2 : star (Complex.exp (-(Complex.I * ((kap m ρ : ℝ) : ℂ)) * (τ : ℂ)))
      = Complex.exp (Complex.I * ((kap m ρ : ℝ) : ℂ) * (τ : ℂ)) := by
    rw [← h1, star_star]
  have h3 : Complex.exp (Complex.I * ((kap m ρ : ℝ) : ℂ) * (τ : ℂ))
      * Complex.exp (-(Complex.I * ((kap m ρ : ℝ) : ℂ)) * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have h4 : Complex.exp (-(Complex.I * ((kap m ρ : ℝ) : ℂ)) * (τ : ℂ))
      * Complex.exp (Complex.I * ((kap m ρ : ℝ) : ℂ) * (τ : ℂ)) = 1 := by
    rw [mul_comm]
    exact h3
  unfold circW
  generalize Complex.exp (Complex.I * ((kap m ρ : ℝ) : ℂ) * (τ : ℂ)) = x at h1 h2 h3 h4 ⊢
  generalize Complex.exp (-(Complex.I * ((kap m ρ : ℝ) : ℂ)) * (τ : ℂ)) = y at h1 h2 h3 h4 ⊢
  have hc : (!![x, 0; 0, y] : M2)ᴴ = !![y, 0; 0, x] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h1
    · exact star_zero ℂ
    · exact star_zero ℂ
    · exact h2
  rw [hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h3, h4]

/-- 【V.1 例】半径 ρ の円に沿って W(τ) = diag(e^{iκτ}, e^{−iκτ}) は A_W の平行移動の方程式の解で、
    W(0) = 1、κ = (E/m − 1)/2。一周のホロノミーは W(2π) = diag(e^{iπ(E/m−1)}, e^{−iπ(E/m−1)})。 -/
theorem circle_transport {m : ℝ} (hm : 0 < m) (ρ t : ℝ) :
    MD (circW m ρ) (-wignerForm m (circ ρ t) (circV ρ t) * circW m ρ t) t
      ∧ circW m ρ 0 = 1 ∧ kap m ρ = (Real.sqrt (m ^ 2 + ρ ^ 2) / m - 1) / 2 := by
  refine ⟨?_, ?_, kap_eq hm ρ⟩
  · have h := circW_path m ρ t
    rw [diag_alg, ← circ_wignerForm hm ρ t] at h
    exact h
  · unfold circW
    rw [Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero]
    exact Matrix.one_fin_two.symm

/-- `wigner_transport_path` の仮定をすべてみたす例：円運動。Z は `boostZ`、
    g = L(p(τ)) W(τ) L(p(0))⁻¹ -/
theorem circle_transport_data {m : ℝ} (hm : 0 < m) (ρ : ℝ) :
    ∃ g : ℝ → M2, (∀ τ, lorentzAction (g τ) (momentumMat m (circ ρ 0)) = momentumMat m (circ ρ τ))
      ∧ ∀ t, HasDerivAt (circ ρ) (circV ρ t) t
        ∧ (boostZ m (circ ρ t) (circV ρ t))ᴴ = boostZ m (circ ρ t) (circV ρ t)
        ∧ MD g (boostFrame m (circ ρ t) * boostZ m (circ ρ t) (circV ρ t)
            * boostFrameInv m (circ ρ t) * g t) t :=
  ⟨fun τ => boostFrame m (circ ρ τ) * circW m ρ τ * boostFrameInv m (circ ρ 0),
    fun τ => shell_of_unitary hm (circ ρ τ) (circ ρ 0) (circW m ρ τ) (circW_unitary m ρ τ),
    fun t => ⟨circ_hasDerivAt ρ t, boostZ_herm m (circ ρ t) (circV ρ t),
      (wigner_transport_iff hm (circ_hasDerivAt ρ t) (circ ρ 0) (circle_transport hm ρ t).1).2 rfl⟩⟩

/-! ### (12) 見出し -/

/-- 【V.1 見出し（接続の部分）】仮定は `0 < m` だけ。
    種類：組立て定理。強さ：E、n、V、U、L は ℝ³ 全体で定義した実際の関数、d は成分ごとの
    Fréchet 微分。
    結論：
    (1) V V† = 1、det V = 1、V² = U、U U† = 1、det U = 1。V、U、L は C^∞。
    (2) 任意の微分可能な道 p(τ) に沿う V、U、L の微分は、外微分の値 d(·)(p(t))[p′(t)]。
    (3) A_F = ½U⁻¹dU = iσ·(q×w)/(2E²) − m iσ·w/(2E²)。
    (4) A_B = 上†d上 + 下†d下 = iσ·(q×w)/(2E(E+m))。
    (5) A_B = V A_F V⁻¹ − dV V⁻¹（すべての点 q と方向 w）。
    (6) A_W = L⁻¹dL の反 Hermite 部分 = −iσ·(q×w)/(2m(E+m))。
    (7) 任意の微分可能な道と W について、g = L(p) W L(p₀)⁻¹ が純粋なブーストの運動であることと
        W′ = −A_W(p′)W は同値。
    Wigner 接続が Berry 接続とゲージ同値でないことは `CFT.BerryWignerHeadline` の定理。 -/
theorem v1_connection_headline {m : ℝ} (hm : 0 < m) :
    (∀ q, fwHalf m q * (fwHalf m q)ᴴ = 1 ∧ (fwHalf m q).det = 1
        ∧ fwHalf m q * fwHalf m q = fueterU m q
        ∧ fueterU m q * (fueterU m q)ᴴ = 1 ∧ (fueterU m q).det = 1)
    ∧ (∀ (k : ℕ) (i j : Fin 2), ContDiff ℝ k (fun q => fwHalf m q i j)
        ∧ ContDiff ℝ k (fun q => fueterU m q i j) ∧ ContDiff ℝ k (fun q => boostFrame m q i j))
    ∧ (∀ (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ), HasDerivAt P w t →
        MD (fun τ => fwHalf m (P τ)) (dForm (fwHalf m) (P t) w) t
        ∧ MD (fun τ => fueterU m (P τ)) (dForm (fueterU m) (P t) w) t
        ∧ MD (fun τ => boostFrame m (P τ)) (dForm (boostFrame m) (P t) w) t)
    ∧ (∀ q w, (1 / 2 : ℂ) • ((fueterU m q)⁻¹ * dForm (fueterU m) q w)
        = Av (qc q) (qc w) (1 / (2 * (energy m q : ℂ) ^ 2))
            (-(m : ℂ) / (2 * (energy m q : ℂ) ^ 2)))
    ∧ (∀ q w, (berryUpper m q)ᴴ * dForm (berryUpper m) q w
          + (berryLower m q)ᴴ * dForm (berryLower m) q w
        = Av (qc q) (qc w) (1 / (2 * (energy m q : ℂ) * ((energy m q : ℂ) + (m : ℂ)))) 0)
    ∧ (∀ q w, berryForm m q w = fwHalf m q * fueterForm m q w * (fwHalf m q)⁻¹
        - dForm (fwHalf m) q w * (fwHalf m q)⁻¹)
    ∧ (∀ q w, antiH ((boostFrame m q)⁻¹ * dForm (boostFrame m) q w)
        = Av (qc q) (qc w) (-1 / (2 * (m : ℂ) * ((energy m q : ℂ) + (m : ℂ)))) 0)
    ∧ (∀ (P : ℝ → Fin 3 → ℝ) (w : Fin 3 → ℝ) (t : ℝ) (q0 : Fin 3 → ℝ) (W : ℝ → M2) (Wd : M2),
        HasDerivAt P w t → MD W Wd t →
        (MD (fun τ => boostFrame m (P τ) * W τ * boostFrameInv m q0)
            (boostFrame m (P t) * boostZ m (P t) w * boostFrameInv m (P t)
              * (boostFrame m (P t) * W t * boostFrameInv m q0)) t
          ↔ Wd = -wignerForm m (P t) w * W t)) :=
  ⟨fun q => ⟨fwHalf_unitary hm q, fwHalf_det hm q, fwHalf_sq hm q, fueterU_unitary hm q,
      fueterU_det hm q⟩,
    fun k i j => ⟨sm_fwHalf hm k i j, sm_fueterU hm k i j, sm_boostFrame hm k i j⟩,
    fun P w t hP => ⟨md_of_smooth (sm_fwHalf hm) P w t hP, md_of_smooth (sm_fueterU hm) P w t hP,
      md_of_smooth (sm_boostFrame hm) P w t hP⟩,
    fun q w => fueterForm_eq hm q w, fun q w => berryForm_eq hm q w,
    fun q w => berry_fueter_global_gauge hm q w, fun q w => wignerForm_eq hm q w,
    fun _ _ _ q0 _ _ hP hW => wigner_transport_iff hm hP q0 hW⟩

end CFT.BerryFueterForms
