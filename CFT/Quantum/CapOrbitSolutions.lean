/-
  鍵 K1（XV.7）：帽子の軌道の配位を、直交する単位ベクトルの組 (m, n) で書く。

  首 AdS₂ の埋め込み座標 X = (cos η, sin η, cos χ)/sin χ は −X₀² − X₁² + X₂² = −1 をみたす。
  ℝ^(2,1)（符号 −, −, +）の組 (m, n) で m·m = −1、n·n = 1、m·n = 0 をみたすものに対して
    r = ℓ (m·X)/(1 + (n·X)²)、W = (n·X)/√(1 + (n·X)²)
  と置く。P = m₀cos η + m₁sin η + m₂cos χ、Q = n₀cos η + n₁sin η + n₂cos χ、E = sin²χ + Q² を使うと
    Ω = ℓP/E、W = Q/√E
  であり、帯の上で滑らかである。m = (1,0,0)、n = (0,0,1) のとき帽子 Ω = ℓ cos η、W = cos χ になる。

  このファイルでは、すべての (m, n) について、Ω, W が Einstein–Yang–Mills の方程式
  （Einstein の 16 成分と W の方程式 W_ηη − W_χχ = W(1 − W²)/sin²χ）をみたすことを示す（`orbit_eym`）。
  仮定：m, n の直交関係、Ω ≠ 0（計量が退化しない点）、sin θ ≠ 0。
  入力：応力の成分の形（`CFT.YMAnsatz` の定義）と、W の方程式の形。
-/
import CFT.Quantum.ConformalFrameTheorem
import CFT.Quantum.NeckKillingFields

namespace CFT.NeckIsometry -- 首 AdS₂ の等長変換

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein

/-! ### 商の微分の分子 -/

/-- P/E の 1 階微分の分子（定義） -/
def q1 (P p E e : ℝ) : ℝ := p * E - P * e

/-- P/E の 2 階微分の分子（定義） -/
def q2 (P pi pj pij E ei ej eij : ℝ) : ℝ :=
  pij * E ^ 2 - pi * ej * E - pj * ei * E - P * eij * E + 2 * P * ei * ej

/-- Q/√E の 1 階微分の分子（定義） -/
noncomputable def w1 (Q q E e : ℝ) : ℝ := q * E - Q * e / 2

/-- Q/√E の 2 階微分の分子（定義） -/
noncomputable def w2 (Q qi qj qij E ei ej eij : ℝ) : ℝ :=
  qij * E ^ 2 - qi * ej * E / 2 - qj * ei * E / 2 - Q * eij * E / 2 + 3 / 4 * Q * ei * ej

/-- 補題（軽）：lP/E の微分 -/
theorem quot1 {P E : ℝ → ℝ} {p e x : ℝ} (l : ℝ) (hP : HasDerivAt P p x) (hE : HasDerivAt E e x)
    (h0 : E x ≠ 0) :
    HasDerivAt (fun t => l * P t / E t) (l * q1 (P x) p (E x) e / (E x * E x)) x := by
  refine ((hP.const_mul l).div hE h0).congr_deriv ?_
  unfold q1
  ring1

/-- 補題（中）：lP/E の 2 階微分 -/
theorem quot2 {P Pi E Ei : ℝ → ℝ} {pj pij ej eij x : ℝ} (l : ℝ) (hP : HasDerivAt P pj x)
    (hPi : HasDerivAt Pi pij x) (hE : HasDerivAt E ej x) (hEi : HasDerivAt Ei eij x) (h0 : E x ≠ 0) :
    HasDerivAt (fun t => l * q1 (P t) (Pi t) (E t) (Ei t) / (E t * E t))
      (l * q2 (P x) (Pi x) pj pij (E x) (Ei x) ej eij / (E x * E x * E x)) x := by
  have num : HasDerivAt (fun t => l * (Pi t * E t - P t * Ei t))
      (l * ((pij * E x + Pi x * ej) - (pj * Ei x + P x * eij))) x :=
    ((hPi.mul hE).sub (hP.mul hEi)).const_mul l
  refine (num.div (hE.mul hE) (mul_ne_zero h0 h0)).congr_deriv ?_
  unfold q2
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (mul_ne_zero (mul_ne_zero h0 h0) h0)]
  ring1

/-- 補題（中）：Q/R（R² = E）の微分 -/
theorem wquot1 {Q R : ℝ → ℝ} {q r x E e : ℝ} (hQ : HasDerivAt Q q x) (hR : HasDerivAt R r x)
    (hE : E = R x * R x) (he : e = 2 * R x * r) (h0 : R x ≠ 0) :
    HasDerivAt (fun t => Q t / R t) (w1 (Q x) q E e / (E * R x)) x := by
  refine (hQ.div hR h0).congr_deriv ?_
  unfold w1
  rw [hE, he, div_eq_div_iff (pow_ne_zero 2 h0) (mul_ne_zero (mul_ne_zero h0 h0) h0)]
  ring1

/-- 補題（中）：Q/R（R² = E）の 2 階微分 -/
theorem wquot2 {Q Qi E Ei R : ℝ → ℝ} {qj qij ej eij r x : ℝ} (hQ : HasDerivAt Q qj x)
    (hQi : HasDerivAt Qi qij x) (hE : HasDerivAt E ej x) (hEi : HasDerivAt Ei eij x)
    (hR : HasDerivAt R r x) (hER : E x = R x * R x) (he : ej = 2 * R x * r) (h0 : R x ≠ 0) :
    HasDerivAt (fun t => w1 (Q t) (Qi t) (E t) (Ei t) / (E t * R t))
      (w2 (Q x) (Qi x) qj qij (E x) (Ei x) ej eij / (E x * E x * R x)) x := by
  have hE0 : E x ≠ 0 := by
    rw [hER]
    exact mul_ne_zero h0 h0
  have num : HasDerivAt (fun t => Qi t * E t - Q t * Ei t / 2)
      ((qij * E x + Qi x * ej) - (qj * Ei x + Q x * eij) / 2) x :=
    (hQi.mul hE).sub ((hQ.mul hEi).div_const 2)
  refine (num.div (hE.mul hR) (mul_ne_zero hE0 h0)).congr_deriv ?_
  unfold w2
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hE0 h0)) (mul_ne_zero (mul_ne_zero hE0 hE0) h0), hER, he]
  ring1

/-- 補題（中）：座標の直線に沿った微分から偏微分を読む。仮定：f は帯で C² 級 -/
theorem partials_of_lines {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f strip) {fE fC fEE fEC fCC : ℝ → ℝ → ℝ}
    (hE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => f (t, χ)) (fE η χ) η)
    (hC : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => f (η, t)) (fC η χ) χ)
    (hEE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => fE t χ) (fEE η χ) η)
    (hEC : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => fC t χ) (fEC η χ) η)
    (hCC : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => fC η t) (fCC η χ) χ)
    (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE f (η, χ) = fE η χ ∧ pC f (η, χ) = fC η χ ∧ pEE f (η, χ) = fEE η χ ∧
    pEC f (η, χ) = fEC η χ ∧ pCC f (η, χ) = fCC η χ := by
  have uE : ∀ a b : ℝ, 0 < b → b < π → pE f (a, b) = fE a b := fun a b k0 k1 =>
    HasDerivAt.unique (curve_deriv hf (fun s : ℝ => ((s, b) : ℝ × ℝ)) (1, 0) a (line_E b a) (mem_strip k0 k1))
      (hE a b k0 k1)
  have uC : ∀ a b : ℝ, 0 < b → b < π → pC f (a, b) = fC a b := fun a b k0 k1 =>
    HasDerivAt.unique (curve_deriv hf (fun s : ℝ => ((a, s) : ℝ × ℝ)) (0, 1) b (line_C a b) (mem_strip k0 k1))
      (hC a b k0 k1)
  have hp : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  refine ⟨uE η χ h0 h1, uC η χ h0 h1, ?_, ?_, ?_⟩
  · have b1 : HasDerivAt (fun s : ℝ => pE f (s, χ)) (pEE f (η, χ)) η :=
      curve_deriv2 hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η (line_E χ η) hp
    have e : (fun s : ℝ => pE f (s, χ)) = fun s => fE s χ := funext fun s => uE s χ h0 h1
    rw [e] at b1
    exact b1.unique (hEE η χ h0 h1)
  · have b1 : HasDerivAt (fun s : ℝ => pC f (s, χ)) (pEC f (η, χ)) η :=
      curve_deriv2 hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) η (line_E χ η) hp
    have e : (fun s : ℝ => pC f (s, χ)) = fun s => fC s χ := funext fun s => uC s χ h0 h1
    rw [e] at b1
    exact b1.unique (hEC η χ h0 h1)
  · have b1 : HasDerivAt (fun s : ℝ => pC f (η, s)) (pCC f (η, χ)) χ :=
      curve_deriv2 hf (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ (line_C η χ) hp
    have e : (fun s : ℝ => pC f (η, s)) =ᶠ[𝓝 χ] fun s => fC η s := by
      filter_upwards [Ioo_mem_nhds h0 h1] with s hs
      exact uC η s hs.1 hs.2
    exact b1.unique ((hCC η χ h0 h1).congr_of_eventuallyEq e)

/-! ### 配位 (m, n) -/

/-- v₀cos η + v₁sin η（定義） -/
noncomputable def al (v : Fin 3 → ℝ) (η : ℝ) : ℝ := v 0 * cos η + v 1 * sin η

/-- `al` の微分 −v₀sin η + v₁cos η（定義） -/
noncomputable def al1 (v : Fin 3 → ℝ) (η : ℝ) : ℝ := -(v 0 * sin η) + v 1 * cos η

/-- sin χ (v·X) = v₀cos η + v₁sin η + v₂cos χ（定義） -/
noncomputable def lin (v : Fin 3 → ℝ) (η χ : ℝ) : ℝ := al v η + v 2 * cos χ

/-- E = sin²χ + Q² = sin²χ (1 + (n·X)²)（定義） -/
noncomputable def Ef (n : Fin 3 → ℝ) (η χ : ℝ) : ℝ := sin χ * sin χ + lin n η χ * lin n η χ

/-- E_η（定義） -/
noncomputable def EfE (n : Fin 3 → ℝ) (η χ : ℝ) : ℝ := 2 * (lin n η χ * al1 n η)

/-- E_χ（定義） -/
noncomputable def EfC (n : Fin 3 → ℝ) (η χ : ℝ) : ℝ :=
  2 * (sin χ * cos χ) + 2 * (lin n η χ * -(n 2 * sin χ))

/-- E_ηη（定義） -/
noncomputable def EfEE (n : Fin 3 → ℝ) (η χ : ℝ) : ℝ := 2 * (al1 n η * al1 n η + lin n η χ * -(al n η))

/-- E_ηχ（定義） -/
noncomputable def EfEC (n : Fin 3 → ℝ) (η χ : ℝ) : ℝ := 2 * (al1 n η * -(n 2 * sin χ))

/-- E_χχ（定義） -/
noncomputable def EfCC (n : Fin 3 → ℝ) (η χ : ℝ) : ℝ :=
  2 * (cos χ * cos χ - sin χ * sin χ)
    + 2 * (-(n 2 * sin χ) * -(n 2 * sin χ) + lin n η χ * -(n 2 * cos χ))

/-- 倍率 Ω = ℓP/E（定義） -/
noncomputable def orbO (l : ℝ) (m n : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ := l * lin m p.1 p.2 / Ef n p.1 p.2

/-- プロファイル W = Q/√E（定義） -/
noncomputable def orbW (n : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ := lin n p.1 p.2 / √(Ef n p.1 p.2)

/-- 直交関係（定義）：m·m = −1、n·n = 1、m·n = 0（符号 −, −, +） -/
def Ortho (m n : Fin 3 → ℝ) : Prop :=
  -(m 0) ^ 2 - (m 1) ^ 2 + (m 2) ^ 2 = -1 ∧ -(n 0) ^ 2 - (n 1) ^ 2 + (n 2) ^ 2 = 1 ∧
  -(m 0 * n 0) - m 1 * n 1 + m 2 * n 2 = 0

/-- 補題（軽）：帯の上で E > 0 -/
theorem Ef_pos (n : Fin 3 → ℝ) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) : 0 < Ef n η χ := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  exact add_pos_of_pos_of_nonneg (mul_pos hs hs) (mul_self_nonneg _)

theorem d_al (v : Fin 3 → ℝ) (η : ℝ) : HasDerivAt (al v) (al1 v η) η := by
  have h : HasDerivAt (fun t : ℝ => v 0 * cos t + v 1 * sin t) (v 0 * -(sin η) + v 1 * cos η) η :=
    ((Real.hasDerivAt_cos η).const_mul (v 0)).add ((Real.hasDerivAt_sin η).const_mul (v 1))
  exact h.congr_deriv (by unfold al1; ring1)

theorem d_al1 (v : Fin 3 → ℝ) (η : ℝ) : HasDerivAt (al1 v) (-(al v η)) η := by
  have h : HasDerivAt (fun t : ℝ => -(v 0 * sin t) + v 1 * cos t) (-(v 0 * cos η) + v 1 * -(sin η)) η :=
    (((Real.hasDerivAt_sin η).const_mul (v 0)).neg).add ((Real.hasDerivAt_cos η).const_mul (v 1))
  exact h.congr_deriv (by unfold al; ring1)

theorem d_linE (v : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => lin v t χ) (al1 v η) η :=
  (d_al v η).add_const (v 2 * cos χ)

theorem d_linC (v : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => lin v η t) (-(v 2 * sin χ)) χ := by
  have h : HasDerivAt (fun t : ℝ => al v η + v 2 * cos t) (v 2 * -(sin χ)) χ :=
    ((Real.hasDerivAt_cos χ).const_mul (v 2)).const_add (al v η)
  exact h.congr_deriv (by ring1)

theorem d_sinC (v : Fin 3 → ℝ) (χ : ℝ) : HasDerivAt (fun t : ℝ => -(v 2 * sin t)) (-(v 2 * cos χ)) χ :=
  ((Real.hasDerivAt_sin χ).const_mul (v 2)).neg

theorem d_EfE (n : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => Ef n t χ) (EfE n η χ) η := by
  have h : HasDerivAt (fun t : ℝ => sin χ * sin χ + lin n t χ * lin n t χ)
      (al1 n η * lin n η χ + lin n η χ * al1 n η) η :=
    ((d_linE n η χ).mul (d_linE n η χ)).const_add (sin χ * sin χ)
  exact h.congr_deriv (by unfold EfE; ring1)

theorem d_EfC (n : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => Ef n η t) (EfC n η χ) χ := by
  have h : HasDerivAt (fun t : ℝ => sin t * sin t + lin n η t * lin n η t)
      ((cos χ * sin χ + sin χ * cos χ)
        + (-(n 2 * sin χ) * lin n η χ + lin n η χ * -(n 2 * sin χ))) χ :=
    ((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).add ((d_linC n η χ).mul (d_linC n η χ))
  exact h.congr_deriv (by unfold EfC; ring1)

theorem d_EfEE (n : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => EfE n t χ) (EfEE n η χ) η :=
  ((d_linE n η χ).mul (d_al1 n η)).const_mul 2

theorem d_EfEC (n : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => EfC n t χ) (EfEC n η χ) η :=
  (((d_linE n η χ).mul_const (-(n 2 * sin χ))).const_mul 2).const_add (2 * (sin χ * cos χ))

theorem d_EfCC (n : Fin 3 → ℝ) (η χ : ℝ) : HasDerivAt (fun t => EfC n η t) (EfCC n η χ) χ := by
  have h : HasDerivAt (fun t : ℝ => 2 * (sin t * cos t) + 2 * (lin n η t * -(n 2 * sin t)))
      (2 * (cos χ * cos χ + sin χ * -(sin χ))
        + 2 * (-(n 2 * sin χ) * -(n 2 * sin χ) + lin n η χ * -(n 2 * cos χ))) χ :=
    (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_cos χ)).const_mul 2).add
      (((d_linC n η χ).mul (d_sinC n χ)).const_mul 2)
  exact h.congr_deriv (by unfold EfCC; ring1)

/-- 補題（軽）：`lin` は滑らか -/
theorem lin_C2 (v : Fin 3 → ℝ) : ContDiff ℝ 2 (fun p : ℝ × ℝ => lin v p.1 p.2) := by
  show ContDiff ℝ 2 (fun p : ℝ × ℝ => v 0 * cos p.1 + v 1 * sin p.1 + v 2 * cos p.2)
  exact ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).add
    (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).add
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd))

/-- 補題（軽）：E は滑らか -/
theorem Ef_C2 (n : Fin 3 → ℝ) : ContDiff ℝ 2 (fun p : ℝ × ℝ => Ef n p.1 p.2) := by
  show ContDiff ℝ 2 (fun p : ℝ × ℝ => sin p.2 * sin p.2 + lin n p.1 p.2 * lin n p.1 p.2)
  exact ((Real.contDiff_sin.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_snd)).add
    ((lin_C2 n).mul (lin_C2 n))

/-- 補題（軽）：Ω は帯で C² 級 -/
theorem orbO_C2 (l : ℝ) (m n : Fin 3 → ℝ) : ContDiffOn ℝ 2 (orbO l m n) strip :=
  (contDiff_const.mul (lin_C2 m)).contDiffOn.div (Ef_C2 n).contDiffOn
    fun p hp => (Ef_pos n p.1 p.2 hp.1 hp.2).ne'

/-- 補題（軽）：W は帯で C² 級 -/
theorem orbW_C2 (n : Fin 3 → ℝ) : ContDiffOn ℝ 2 (orbW n) strip :=
  (lin_C2 n).contDiffOn.div ((Ef_C2 n).contDiffOn.sqrt fun p hp => (Ef_pos n p.1 p.2 hp.1 hp.2).ne')
    fun p hp => (Real.sqrt_pos.mpr (Ef_pos n p.1 p.2 hp.1 hp.2)).ne'

/-- 定理（中）：Ω = ℓP/E の偏微分 -/
theorem orbO_partials (l : ℝ) (m n : Fin 3 → ℝ) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE (orbO l m n) (η, χ) = l * q1 (lin m η χ) (al1 m η) (Ef n η χ) (EfE n η χ) / (Ef n η χ * Ef n η χ) ∧
    pC (orbO l m n) (η, χ) = l * q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ) / (Ef n η χ * Ef n η χ) ∧
    pEE (orbO l m n) (η, χ) = l * q2 (lin m η χ) (al1 m η) (al1 m η) (-(al m η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) / (Ef n η χ * Ef n η χ * Ef n η χ) ∧
    pEC (orbO l m n) (η, χ) = l * q2 (lin m η χ) (-(m 2 * sin χ)) (al1 m η) 0 (Ef n η χ) (EfC n η χ) (EfE n η χ) (EfEC n η χ) / (Ef n η χ * Ef n η χ * Ef n η χ) ∧
    pCC (orbO l m n) (η, χ) = l * q2 (lin m η χ) (-(m 2 * sin χ)) (-(m 2 * sin χ)) (-(m 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ) / (Ef n η χ * Ef n η χ * Ef n η χ) :=
  partials_of_lines (orbO_C2 l m n)
    (fE := fun η χ => l * q1 (lin m η χ) (al1 m η) (Ef n η χ) (EfE n η χ) / (Ef n η χ * Ef n η χ))
    (fC := fun η χ => l * q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ) / (Ef n η χ * Ef n η χ))
    (fEE := fun η χ => l * q2 (lin m η χ) (al1 m η) (al1 m η) (-(al m η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) / (Ef n η χ * Ef n η χ * Ef n η χ))
    (fEC := fun η χ => l * q2 (lin m η χ) (-(m 2 * sin χ)) (al1 m η) 0 (Ef n η χ) (EfC n η χ) (EfE n η χ) (EfEC n η χ) / (Ef n η χ * Ef n η χ * Ef n η χ))
    (fCC := fun η χ => l * q2 (lin m η χ) (-(m 2 * sin χ)) (-(m 2 * sin χ)) (-(m 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ) / (Ef n η χ * Ef n η χ * Ef n η χ))
    (fun η χ h0 h1 => quot1 l (d_linE m η χ) (d_EfE n η χ) (Ef_pos n η χ h0 h1).ne')
    (fun η χ h0 h1 => quot1 l (d_linC m η χ) (d_EfC n η χ) (Ef_pos n η χ h0 h1).ne')
    (fun η χ h0 h1 => quot2 l (d_linE m η χ) (d_al1 m η) (d_EfE n η χ) (d_EfEE n η χ) (Ef_pos n η χ h0 h1).ne')
    (fun η χ h0 h1 => quot2 l (d_linE m η χ) (hasDerivAt_const η (-(m 2 * sin χ))) (d_EfE n η χ)
      (d_EfEC n η χ) (Ef_pos n η χ h0 h1).ne')
    (fun η χ h0 h1 => quot2 l (d_linC m η χ) (d_sinC m χ) (d_EfC n η χ) (d_EfCC n η χ)
      (Ef_pos n η χ h0 h1).ne') η χ h0 h1

/-- 定理（中）：W = Q/√E の偏微分 -/
theorem orbW_partials (n : Fin 3 → ℝ) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE (orbW n) (η, χ) = w1 (lin n η χ) (al1 n η) (Ef n η χ) (EfE n η χ) / (Ef n η χ * √(Ef n η χ)) ∧
    pC (orbW n) (η, χ) = w1 (lin n η χ) (-(n 2 * sin χ)) (Ef n η χ) (EfC n η χ) / (Ef n η χ * √(Ef n η χ)) ∧
    pEE (orbW n) (η, χ) = w2 (lin n η χ) (al1 n η) (al1 n η) (-(al n η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) / (Ef n η χ * Ef n η χ * √(Ef n η χ)) ∧
    pEC (orbW n) (η, χ) = w2 (lin n η χ) (-(n 2 * sin χ)) (al1 n η) 0 (Ef n η χ) (EfC n η χ) (EfE n η χ) (EfEC n η χ) / (Ef n η χ * Ef n η χ * √(Ef n η χ)) ∧
    pCC (orbW n) (η, χ) = w2 (lin n η χ) (-(n 2 * sin χ)) (-(n 2 * sin χ)) (-(n 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ) / (Ef n η χ * Ef n η χ * √(Ef n η χ)) := by
  have hR0 : ∀ η χ : ℝ, 0 < χ → χ < π → √(Ef n η χ) ≠ 0 := fun η χ h0 h1 =>
    (Real.sqrt_pos.mpr (Ef_pos n η χ h0 h1)).ne'
  have hER : ∀ η χ : ℝ, 0 < χ → χ < π → Ef n η χ = √(Ef n η χ) * √(Ef n η χ) := fun η χ h0 h1 =>
    (Real.mul_self_sqrt (Ef_pos n η χ h0 h1).le).symm
  have he : ∀ (η χ e : ℝ), 0 < χ → χ < π → e = 2 * √(Ef n η χ) * (e / (2 * √(Ef n η χ))) :=
    fun η χ e h0 h1 => (mul_div_cancel₀ e (mul_ne_zero two_ne_zero (hR0 η χ h0 h1))).symm
  have dRE : ∀ η χ : ℝ, 0 < χ → χ < π →
      HasDerivAt (fun t => √(Ef n t χ)) (EfE n η χ / (2 * √(Ef n η χ))) η :=
    fun η χ h0 h1 => (d_EfE n η χ).sqrt (Ef_pos n η χ h0 h1).ne'
  have dRC : ∀ η χ : ℝ, 0 < χ → χ < π →
      HasDerivAt (fun t => √(Ef n η t)) (EfC n η χ / (2 * √(Ef n η χ))) χ :=
    fun η χ h0 h1 => (d_EfC n η χ).sqrt (Ef_pos n η χ h0 h1).ne'
  exact partials_of_lines (orbW_C2 n)
    (fE := fun η χ => w1 (lin n η χ) (al1 n η) (Ef n η χ) (EfE n η χ) / (Ef n η χ * √(Ef n η χ)))
    (fC := fun η χ => w1 (lin n η χ) (-(n 2 * sin χ)) (Ef n η χ) (EfC n η χ) / (Ef n η χ * √(Ef n η χ)))
    (fEE := fun η χ => w2 (lin n η χ) (al1 n η) (al1 n η) (-(al n η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) / (Ef n η χ * Ef n η χ * √(Ef n η χ)))
    (fEC := fun η χ => w2 (lin n η χ) (-(n 2 * sin χ)) (al1 n η) 0 (Ef n η χ) (EfC n η χ) (EfE n η χ) (EfEC n η χ) / (Ef n η χ * Ef n η χ * √(Ef n η χ)))
    (fCC := fun η χ => w2 (lin n η χ) (-(n 2 * sin χ)) (-(n 2 * sin χ)) (-(n 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ) / (Ef n η χ * Ef n η χ * √(Ef n η χ)))
    (fun η χ h0 h1 => wquot1 (d_linE n η χ) (dRE η χ h0 h1) (hER η χ h0 h1) (he η χ _ h0 h1) (hR0 η χ h0 h1))
    (fun η χ h0 h1 => wquot1 (d_linC n η χ) (dRC η χ h0 h1) (hER η χ h0 h1) (he η χ _ h0 h1) (hR0 η χ h0 h1))
    (fun η χ h0 h1 => wquot2 (d_linE n η χ) (d_al1 n η) (d_EfE n η χ) (d_EfEE n η χ) (dRE η χ h0 h1)
      (hER η χ h0 h1) (he η χ _ h0 h1) (hR0 η χ h0 h1))
    (fun η χ h0 h1 => wquot2 (d_linE n η χ) (hasDerivAt_const η (-(n 2 * sin χ))) (d_EfE n η χ)
      (d_EfEC n η χ) (dRE η χ h0 h1) (hER η χ h0 h1) (he η χ _ h0 h1) (hR0 η χ h0 h1))
    (fun η χ h0 h1 => wquot2 (d_linC n η χ) (d_sinC n χ) (d_EfC n η χ) (d_EfCC n η χ) (dRC η χ h0 h1)
      (hER η χ h0 h1) (he η χ _ h0 h1) (hR0 η χ h0 h1)) η χ h0 h1

/-! ### 方程式の代数 -/

/-- 計算（中）：二つの直交する組から出る隠れた関係。
    H：(m₂² + 1 − a²)(n₂² − 1 − b²) = (m₂n₂ − ab)²、K₁：(m₂² + 1 − a²)b₁ = (m₂n₂ − ab)a₁、
    K₂：(n₂² − 1 − b²)a₁ = (m₂n₂ − ab)b₁ -/
theorem hidden_relations (a a1 m2 b b1 n2 : ℝ) (hm : a ^ 2 + a1 ^ 2 = m2 ^ 2 + 1)
    (hn : b ^ 2 + b1 ^ 2 = n2 ^ 2 - 1) (hmn : a * b + a1 * b1 = m2 * n2) :
    (m2 ^ 2 + 1 - a ^ 2) * (n2 ^ 2 - 1 - b ^ 2) = (m2 * n2 - a * b) ^ 2 ∧
    (m2 ^ 2 + 1 - a ^ 2) * b1 = (m2 * n2 - a * b) * a1 ∧
    (n2 ^ 2 - 1 - b ^ 2) * a1 = (m2 * n2 - a * b) * b1 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-b1 ^ 2) * hm - (m2 ^ 2 + 1 - a ^ 2) * hn + (a1 * b1 + (m2 * n2 - a * b)) * hmn
  · linear_combination (-b1) * hm + a1 * hmn
  · linear_combination (-a1) * hn + b1 * hmn

set_option maxHeartbeats 1600000 in
/-- 計算（重）：トレースの方程式の分子 -/
theorem poly_trace (a a1 m2 b b1 n2 S C P Q E : ℝ)
    (hm : a ^ 2 + a1 ^ 2 = m2 ^ 2 + 1) (hn : b ^ 2 + b1 ^ 2 = n2 ^ 2 - 1) (hmn : a * b + a1 * b1 = m2 * n2)
    (ht : S ^ 2 + C ^ 2 = 1) (hP : P = a + m2 * C) (hQ : Q = b + n2 * C) (hE : E = S * S + Q * Q) :
    S * (q2 P a1 a1 (-a) E (2 * (Q * b1)) (2 * (Q * b1)) (2 * (b1 * b1 + Q * -b)) - q2 P (-(m2 * S)) (-(m2 * S)) (-(m2 * C)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (C * C - S * S) + 2 * (-(n2 * S) * -(n2 * S) + Q * -(n2 * C))))
      - 2 * C * q1 P (-(m2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) * E + S * P * E ^ 2 = 0 := by
  subst hE hQ hP
  unfold q1 q2
  linear_combination (2*S*(C*m2 + a)*(3*C^2*n2^2 + 6*C*b*n2 - S^2 + 3*b^2)) * hn
    + (-4*S*(C*n2 + b)*(C^2*n2^2 + 2*C*b*n2 + S^2 + b^2)) * hmn
    + (-2*S*(C^3*m2*n2^4 - 3*C^3*m2*n2^2 + 3*C^2*a*n2^4 - 3*C^2*a*n2^2 - 6*C^2*b*m2*n2 - 3*C*S^2*m2*n2^2
        + C*S^2*m2 + 6*C*a*b*n2^3 - 6*C*a*b*n2 - 3*C*b^2*m2*n2^2 - 3*C*b^2*m2 - S^2*a*n2^2 + S^2*a
        - 2*S^2*b*m2*n2 + 3*a*b^2*n2^2 - 3*a*b^2 - 2*b^3*m2*n2)) * ht

set_option maxHeartbeats 1600000 in
/-- 計算（重）：拘束 M の分子（トレースの方程式を引いた残り） -/
theorem poly_M (a a1 m2 b b1 n2 S C P Q E : ℝ)
    (hm : a ^ 2 + a1 ^ 2 = m2 ^ 2 + 1) (hn : b ^ 2 + b1 ^ 2 = n2 ^ 2 - 1) (hmn : a * b + a1 * b1 = m2 * n2)
    (ht : S ^ 2 + C ^ 2 = 1) (hP : P = a + m2 * C) (hQ : Q = b + n2 * C) (hE : E = S * S + Q * Q) :
    S * (P ^ 2 * E ^ 2 + (q1 P a1 E (2 * (Q * b1))) ^ 2 - (q1 P (-(m2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S)))) ^ 2)
      - 2 * C * P * E * q1 P (-(m2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) - S * E ^ 2 = 0 := by
  subst hE hQ hP
  unfold q1
  linear_combination (S*(C^2*n2^2 + 2*C*b*n2 + S^2 + b^2)^2) * hm + (4*S*(C*m2 + a)^2*(C*n2 + b)^2) * hn
    + (-4*S*(C*m2 + a)*(C*n2 + b)*(C^2*n2^2 + 2*C*b*n2 + S^2 + b^2)) * hmn
    + (-S*(C^2*m2*n2^2 - 2*C^2*m2*n2 + 2*C*a*n2^2 - 2*C*a*n2 - 2*C*b*m2 - S^2*m2 + 2*a*b*n2 - 2*a*b - b^2*m2)
        *(C^2*m2*n2^2 + 2*C^2*m2*n2 + 2*C*a*n2^2 + 2*C*a*n2 + 2*C*b*m2 - S^2*m2 + 2*a*b*n2 + 2*a*b - b^2*m2)) * ht

set_option maxHeartbeats 1600000 in
/-- 計算（重）：ヌル方向 ∂_η + ∂_χ の拘束の分子。a₁, b₁ を含む隠れた関係
    H（(a₁b₁)² = a₁²b₁²）、K₁、K₂ を先に作る -/
theorem poly_Nplus (a a1 m2 b b1 n2 S C P Q E : ℝ)
    (hm : a ^ 2 + a1 ^ 2 = m2 ^ 2 + 1) (hn : b ^ 2 + b1 ^ 2 = n2 ^ 2 - 1) (hmn : a * b + a1 * b1 = m2 * n2)
    (ht : S ^ 2 + C ^ 2 = 1) (hP : P = a + m2 * C) (hQ : Q = b + n2 * C) (hE : E = S * S + Q * Q) :
    P ^ 2 * E ^ 2 - P * (q2 P a1 a1 (-a) E (2 * (Q * b1)) (2 * (Q * b1)) (2 * (b1 * b1 + Q * -b)) + q2 P (-(m2 * S)) (-(m2 * S)) (-(m2 * C)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (C * C - S * S) + 2 * (-(n2 * S) * -(n2 * S) + Q * -(n2 * C)))
        + 2 * q2 P (-(m2 * S)) a1 0 E (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (Q * b1)) (2 * (b1 * -(n2 * S))))
      + 2 * (q1 P a1 E (2 * (Q * b1)) + q1 P (-(m2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S)))) ^ 2
      = 2 * E * ((b1 + -(n2 * S)) * S - Q * C) ^ 2 := by
  obtain ⟨hH, hK1, hK2⟩ := hidden_relations a a1 m2 b b1 n2 hm hn hmn
  subst hE hQ hP
  unfold q1 q2
  linear_combination (S * S + (b + n2 * C) * (b + n2 * C)) * (
    (2*(C^2*n2^2 + 2*C*b*n2 + S^2 + b^2)) * hm + (2*(C*m2 - S + a)*(C*m2 + S + a)) * hn
    + (-4*(C*m2 + a)*(C*n2 + b)) * hmn
    + (-2*(-C^2*m2^2 + C^2*n2^2 - 2*C*a*m2 + 2*C*b*n2 - S^2*m2^2 + S^2*n2^2 + 2*S*a1*m2 - 2*S*b1*n2
        + a^2*n2^2 - a^2 - 2*a*b*m2*n2 + b^2*m2^2 + b^2)) * ht
    + (-4*S^2) * hH + (4*S*(C*b + n2)) * hK1 + (4*S*(C*a + m2)) * hK2)

set_option maxHeartbeats 1600000 in
/-- 計算（重）：ヌル方向 ∂_η - ∂_χ の拘束の分子。a₁, b₁ を含む隠れた関係
    H（(a₁b₁)² = a₁²b₁²）、K₁、K₂ を先に作る -/
theorem poly_Nminus (a a1 m2 b b1 n2 S C P Q E : ℝ)
    (hm : a ^ 2 + a1 ^ 2 = m2 ^ 2 + 1) (hn : b ^ 2 + b1 ^ 2 = n2 ^ 2 - 1) (hmn : a * b + a1 * b1 = m2 * n2)
    (ht : S ^ 2 + C ^ 2 = 1) (hP : P = a + m2 * C) (hQ : Q = b + n2 * C) (hE : E = S * S + Q * Q) :
    P ^ 2 * E ^ 2 - P * (q2 P a1 a1 (-a) E (2 * (Q * b1)) (2 * (Q * b1)) (2 * (b1 * b1 + Q * -b)) + q2 P (-(m2 * S)) (-(m2 * S)) (-(m2 * C)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (C * C - S * S) + 2 * (-(n2 * S) * -(n2 * S) + Q * -(n2 * C)))
        - 2 * q2 P (-(m2 * S)) a1 0 E (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (Q * b1)) (2 * (b1 * -(n2 * S))))
      + 2 * (q1 P a1 E (2 * (Q * b1)) - q1 P (-(m2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S)))) ^ 2
      = 2 * E * ((b1 - -(n2 * S)) * S + Q * C) ^ 2 := by
  obtain ⟨hH, hK1, hK2⟩ := hidden_relations a a1 m2 b b1 n2 hm hn hmn
  subst hE hQ hP
  unfold q1 q2
  linear_combination (S * S + (b + n2 * C) * (b + n2 * C)) * (
    (2*(C^2*n2^2 + 2*C*b*n2 + S^2 + b^2)) * hm + (2*(C*m2 - S + a)*(C*m2 + S + a)) * hn
    + (-4*(C*m2 + a)*(C*n2 + b)) * hmn
    + (-2*(-C^2*m2^2 + C^2*n2^2 - 2*C*a*m2 + 2*C*b*n2 - S^2*m2^2 + S^2*n2^2 - 2*S*a1*m2 + 2*S*b1*n2
        + a^2*n2^2 - a^2 - 2*a*b*m2*n2 + b^2*m2^2 + b^2)) * ht
    + (-4*S^2) * hH + (-4*S*(C*b + n2)) * hK1 + (-4*S*(C*a + m2)) * hK2)

set_option maxHeartbeats 1600000 in
/-- 計算（中）：Yang–Mills の方程式の分子 -/
theorem poly_YM (b b1 n2 S C Q E : ℝ) (hn : b ^ 2 + b1 ^ 2 = n2 ^ 2 - 1) (ht : S ^ 2 + C ^ 2 = 1)
    (hQ : Q = b + n2 * C) (hE : E = S * S + Q * Q) :
    w2 Q b1 b1 (-b) E (2 * (Q * b1)) (2 * (Q * b1)) (2 * (b1 * b1 + Q * -b)) - w2 Q (-(n2 * S)) (-(n2 * S)) (-(n2 * C)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (S * C) + 2 * (Q * -(n2 * S))) (2 * (C * C - S * S) + 2 * (-(n2 * S) * -(n2 * S) + Q * -(n2 * C))) = Q * E := by
  subst hE hQ
  unfold w2
  linear_combination (-3*S^2*(b + n2*C)) * hn
    + ((b + n2*C)*(C^2*n2^2 + 2*C*b*n2 + 3*S^2*n2^2 - 2*S^2 + b^2)) * ht

/-- 計算（軽）：W の 1 階微分の分子の和と差 -/
theorem poly_w (b1 n2 S C Q E : ℝ) (hE : E = S * S + Q * Q) :
    w1 Q b1 E (2 * (Q * b1)) + w1 Q (-(n2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) = S * ((b1 + -(n2 * S)) * S - Q * C) ∧
    w1 Q b1 E (2 * (Q * b1)) - w1 Q (-(n2 * S)) E (2 * (S * C) + 2 * (Q * -(n2 * S))) = S * ((b1 - -(n2 * S)) * S + Q * C) := by
  subst hE
  unfold w1
  constructor <;> ring1

/-- 計算（中）：分子の式からトレースの方程式へ（i = 1/E、j = 1/S） -/
theorem alg_trace (l P E S C i j xee xcc xc : ℝ) (hi : E * i = 1) (hj : S * j = 1)
    (h : S * (xee - xcc) - 2 * C * xc * E + S * P * E ^ 2 = 0) :
    l * xee * i ^ 3 - l * xcc * i ^ 3 - 2 * (C * j) * (l * xc * i ^ 2) + l * P * i = 0 := by
  linear_combination (l * i ^ 3 * j) * h + (i*j*l*(2*C*i*xc - E*P*S*i - P*S)) * hi
    + (i*l*(-P + i^2*xcc - i^2*xee)) * hj

/-- 計算（中）：分子の式から拘束 M へ -/
theorem alg_M (l P E S C i j xe xc xee xcc : ℝ) (hi : E * i = 1) (hj : S * j = 1)
    (hT : l * xee * i ^ 3 - l * xcc * i ^ 3 - 2 * (C * j) * (l * xc * i ^ 2) + l * P * i = 0)
    (h : S * (P ^ 2 * E ^ 2 + xe ^ 2 - xc ^ 2) - 2 * C * P * E * xc - S * E ^ 2 = 0) :
    2 * (l * P * i) * (l * xee * i ^ 3 - l * xcc * i ^ 3) + 4 * (l * P * i) ^ 2
      - 8 * (C * j) * (l * P * i) * (l * xc * i ^ 2) + 2 * ((l * xe * i ^ 2) ^ 2 - (l * xc * i ^ 2) ^ 2)
      = 2 * l ^ 2 * (S ^ 2 * i) ^ 2 * j ^ 4 := by
  linear_combination (2 * (l * P * i)) * hT + (2 * l ^ 2 * i ^ 4 * j) * h
    + (2*i^2*j*l^2*(2*C*P*i*xc - E*P^2*S*i + E*S*i - P^2*S + S)) * hi
    + (2*i^2*l^2*(-P^2 - S^3*j^3 - S^2*j^2 - S*j + i^2*xc^2 - i^2*xe^2)) * hj

/-- 計算（中）：分子の式から拘束 N± へ（k = 1/√E） -/
theorem alg_N (l P E S i j k x1 X v : ℝ) (hi : E * i = 1) (hj : S * j = 1) (hk : k ^ 2 = i)
    (h : P ^ 2 * E ^ 2 - P * X + 2 * x1 ^ 2 = 2 * E * v ^ 2) :
    2 * (l * P * i) ^ 2 - 2 * (l * P * i) * (l * X * i ^ 3) + 4 * (l * x1 * i ^ 2) ^ 2
      = 4 * l ^ 2 * (S * v * i * k) ^ 2 * j ^ 2 := by
  linear_combination (2 * l ^ 2 * i ^ 4) * h + (2*i^2*l^2*(-E*P^2*i - P^2 + 2*i*v^2)) * hi
    + (-4*i^2*k^2*l^2*v^2*(S*j + 1)) * hj + (-4*i^2*l^2*v^2) * hk

/-- 補題（軽）：直交関係を a, a₁ の式に直す -/
theorem ortho_al {m n : Fin 3 → ℝ} (h : Ortho m n) (η : ℝ) :
    al m η ^ 2 + al1 m η ^ 2 = m 2 ^ 2 + 1 ∧ al n η ^ 2 + al1 n η ^ 2 = n 2 ^ 2 - 1 ∧
    al m η * al n η + al1 m η * al1 n η = m 2 * n 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have t := sin_sq_add_cos_sq η
  unfold al al1
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (m 0 ^ 2 + m 1 ^ 2) * t - h1
  · linear_combination (n 0 ^ 2 + n 1 ^ 2) * t - h2
  · linear_combination (m 0 * n 0 + m 1 * n 1) * t - h3

/-- XV.7（定理・重）：直交する組 (m, n) の配位 Ω = ℓP/E、W = Q/√E は、帯の上で
    Einstein–Yang–Mills の方程式（Einstein の 16 成分と W の方程式）をみたす。
    仮定：m·m = −1、n·n = 1、m·n = 0、その点で Ω ≠ 0、sin θ ≠ 0（Einstein の方だけに使う） -/
theorem orbit_eym (l : ℝ) (m n : Fin 3 → ℝ) (h : Ortho m n) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    (∀ θ : ℝ, sin θ ≠ 0 → orbO l m n (η, χ) ≠ 0 → EymFull l (orbO l m n) (orbW n) (η, χ) θ) ∧
    pEE (orbW n) (η, χ) - pCC (orbW n) (η, χ)
      = orbW n (η, χ) * (1 - orbW n (η, χ) ^ 2) / sin χ ^ 2 := by
  obtain ⟨hm, hn, hmn⟩ := ortho_al h η
  have ht := sin_sq_add_cos_sq χ
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hEp := Ef_pos n η χ h0 h1
  have hi : Ef n η χ * (Ef n η χ)⁻¹ = 1 := mul_inv_cancel₀ hEp.ne'
  have hj : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hk : (√(Ef n η χ))⁻¹ ^ 2 = (Ef n η χ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hEp.le]
  have hEd : Ef n η χ = sin χ * sin χ + lin n η χ * lin n η χ := rfl
  have hO : orbO l m n (η, χ) = l * lin m η χ / Ef n η χ := rfl
  have hW : orbW n (η, χ) = lin n η χ / √(Ef n η χ) := rfl
  have hW2 : 1 - orbW n (η, χ) ^ 2 = sin χ ^ 2 * (Ef n η χ)⁻¹ := by
    rw [hW, div_pow, Real.sq_sqrt hEp.le]
    linear_combination (-1 : ℝ) * hi + (Ef n η χ)⁻¹ * hEd
  obtain ⟨wE, wC, wEE, -, wCC⟩ := orbW_partials n η χ h0 h1
  constructor
  · intro θ hθ hne
    refine (eymFull_iff_eymAt l (orbO l m n) (orbW n) (orbO_C2 l m n) η χ θ h0 h1 hθ hne).mpr
      ((eym_strip_iff l (orbO l m n) (orbW n) (orbO_C2 l m n) η χ θ h0 h1 hθ hne).mpr ?_)
    obtain ⟨oE, oC, oEE, oEC, oCC⟩ := orbO_partials l m n η χ h0 h1
    have pT : sin χ * (q2 (lin m η χ) (al1 m η) (al1 m η) (-(al m η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) - q2 (lin m η χ) (-(m 2 * sin χ)) (-(m 2 * sin χ)) (-(m 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ))
        - 2 * cos χ * q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ) * Ef n η χ + sin χ * lin m η χ * Ef n η χ ^ 2 = 0 :=
      poly_trace (al m η) (al1 m η) (m 2) (al n η) (al1 n η) (n 2) (sin χ) (cos χ) (lin m η χ) (lin n η χ) (Ef n η χ) hm hn hmn ht rfl rfl rfl
    have pM : sin χ * (lin m η χ ^ 2 * Ef n η χ ^ 2 + (q1 (lin m η χ) (al1 m η) (Ef n η χ) (EfE n η χ)) ^ 2 - (q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ)) ^ 2)
        - 2 * cos χ * lin m η χ * Ef n η χ * q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ) - sin χ * Ef n η χ ^ 2 = 0 :=
      poly_M (al m η) (al1 m η) (m 2) (al n η) (al1 n η) (n 2) (sin χ) (cos χ) (lin m η χ) (lin n η χ) (Ef n η χ) hm hn hmn ht rfl rfl rfl
    have pP : lin m η χ ^ 2 * Ef n η χ ^ 2 - lin m η χ * (q2 (lin m η χ) (al1 m η) (al1 m η) (-(al m η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) + q2 (lin m η χ) (-(m 2 * sin χ)) (-(m 2 * sin χ)) (-(m 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ)
          + 2 * q2 (lin m η χ) (-(m 2 * sin χ)) (al1 m η) 0 (Ef n η χ) (EfC n η χ) (EfE n η χ) (EfEC n η χ))
        + 2 * (q1 (lin m η χ) (al1 m η) (Ef n η χ) (EfE n η χ) + q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ)) ^ 2
        = 2 * Ef n η χ * ((al1 n η + -(n 2 * sin χ)) * sin χ - lin n η χ * cos χ) ^ 2 :=
      poly_Nplus (al m η) (al1 m η) (m 2) (al n η) (al1 n η) (n 2) (sin χ) (cos χ) (lin m η χ) (lin n η χ) (Ef n η χ) hm hn hmn ht rfl rfl rfl
    have pN : lin m η χ ^ 2 * Ef n η χ ^ 2 - lin m η χ * (q2 (lin m η χ) (al1 m η) (al1 m η) (-(al m η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) + q2 (lin m η χ) (-(m 2 * sin χ)) (-(m 2 * sin χ)) (-(m 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ)
          - 2 * q2 (lin m η χ) (-(m 2 * sin χ)) (al1 m η) 0 (Ef n η χ) (EfC n η χ) (EfE n η χ) (EfEC n η χ))
        + 2 * (q1 (lin m η χ) (al1 m η) (Ef n η χ) (EfE n η χ) - q1 (lin m η χ) (-(m 2 * sin χ)) (Ef n η χ) (EfC n η χ)) ^ 2
        = 2 * Ef n η χ * ((al1 n η - -(n 2 * sin χ)) * sin χ + lin n η χ * cos χ) ^ 2 :=
      poly_Nminus (al m η) (al1 m η) (m 2) (al n η) (al1 n η) (n 2) (sin χ) (cos χ) (lin m η χ) (lin n η χ) (Ef n η χ) hm hn hmn ht rfl rfl rfl
    have pw : w1 (lin n η χ) (al1 n η) (Ef n η χ) (EfE n η χ) + w1 (lin n η χ) (-(n 2 * sin χ)) (Ef n η χ) (EfC n η χ)
          = sin χ * ((al1 n η + -(n 2 * sin χ)) * sin χ - lin n η χ * cos χ) ∧
        w1 (lin n η χ) (al1 n η) (Ef n η χ) (EfE n η χ) - w1 (lin n η χ) (-(n 2 * sin χ)) (Ef n η χ) (EfC n η χ)
          = sin χ * ((al1 n η - -(n 2 * sin χ)) * sin χ + lin n η χ * cos χ) :=
      poly_w (al1 n η) (n 2) (sin χ) (cos χ) (lin n η χ) (Ef n η χ) rfl
    have aT := alg_trace l _ _ _ _ _ _ _ _ _ hi hj pT
    have aM := alg_M l _ _ _ _ _ _ _ _ _ _ hi hj aT pM
    have aP := alg_N l _ _ _ _ _ _ _ _ _ hi hj hk pP
    have aN := alg_N l _ _ _ _ _ _ _ _ _ hi hj hk pN
    have sP : pE (orbW n) (η, χ) + pC (orbW n) (η, χ)
        = sin χ * ((al1 n η + -(n 2 * sin χ)) * sin χ - lin n η χ * cos χ) * (Ef n η χ)⁻¹ * (√(Ef n η χ))⁻¹ := by
      rw [wE, wC]
      linear_combination ((Ef n η χ)⁻¹ * (√(Ef n η χ))⁻¹) * pw.1
    have sN : pE (orbW n) (η, χ) - pC (orbW n) (η, χ)
        = sin χ * ((al1 n η - -(n 2 * sin χ)) * sin χ + lin n η χ * cos χ) * (Ef n η χ)⁻¹ * (√(Ef n η χ))⁻¹ := by
      rw [wE, wC]
      linear_combination ((Ef n η χ)⁻¹ * (√(Ef n η χ))⁻¹) * pw.2
    rw [sP, sN, hW2, oE, oC, oEE, oEC, oCC, hO]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination aT
    · linear_combination aM
    · linear_combination aP
    · linear_combination aN
  · have pY : w2 (lin n η χ) (al1 n η) (al1 n η) (-(al n η)) (Ef n η χ) (EfE n η χ) (EfE n η χ) (EfEE n η χ) - w2 (lin n η χ) (-(n 2 * sin χ)) (-(n 2 * sin χ)) (-(n 2 * cos χ)) (Ef n η χ) (EfC n η χ) (EfC n η χ) (EfCC n η χ)
        = lin n η χ * Ef n η χ :=
      poly_YM (al n η) (al1 n η) (n 2) (sin χ) (cos χ) (lin n η χ) (Ef n η χ) hn ht rfl rfl
    rw [hW2, wEE, wCC, hW]
    linear_combination ((Ef n η χ)⁻¹ ^ 2 * (√(Ef n η χ))⁻¹) * pY
      + (lin n η χ * (√(Ef n η χ))⁻¹ * (Ef n η χ)⁻¹) * hi
      - (lin n η χ * (√(Ef n η χ))⁻¹ * (Ef n η χ)⁻¹ * (sin χ * (sin χ)⁻¹ + 1)) * hj

end CFT.NeckIsometry
