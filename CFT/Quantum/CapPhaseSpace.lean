/-
  XV.8 (a)(b) の古典の部分：帽子のまわりの、共形平坦・球対称・磁気的な摂動。

  共形平坦な切り口のデータ（6 次元）A = (q₀, q₁, q₂, p₀, p₁, p₂)：
    δΩ/ℓ = q₀ + q₁cos χ、δΩ̇/ℓ = p₀ + p₁cos χ、δW = q₂sin²χ、δẆ = p₂sin²χ。
  * 拘束は、4 次元の作用から出た H、H_x（XV.12 の `CFT.Canon.Hd`・`Kd`）の、帽子での線形化そのもの。
  * 重み (N, N^χ) = (Ωξ^η, ξ^χ) で積分した拘束は、シンプレクティック形式 ω(A, δ_ξ) に等しい（計算の結果）。
  * すべての χ で拘束が 0 ⇔ 三つの C_ξ が 0 ⇔ A はゲージの方向。ゲージの方向は Lagrange 部分空間。
-/
import CFT.Quantum.ConstraintAlgebra
import CFT.Quantum.CapLinearizedEquations

set_option maxHeartbeats 3000000

open Real Set MeasureTheory
open CFT.DAlembert CFT.CapLinear CFT.Canon CFT.NeckIsometry

namespace CFT.CapPhase -- 再

/-- 切り口のデータ (q₀, q₁, q₂, p₀, p₁, p₂) の空間（定義） -/
abbrev V6 := Fin 6 → ℝ

/-- 切り口での Ω（定義） -/
noncomputable def Om (l η : ℝ) (A : V6) (e x : ℝ) : ℝ := l * (cos η + e * (A 0 + A 1 * cos x))
/-- 切り口での ∂_ηΩ（定義） -/
noncomputable def Od (l η : ℝ) (A : V6) (e x : ℝ) : ℝ := l * (-sin η + e * (A 3 + A 4 * cos x))

/-- 切り口の場の組 (Λ, r, W, P_Λ, P_r, P_W)（定義）。Λ = Ω、r = Ω sin χ。運動量は作用から出たもの（`capS_from_action`） -/
noncomputable def capS (l η : ℝ) (A : V6) (e : ℝ) : Fld := fun k x =>
  ![Om l η A e x, Om l η A e x * sin x, cos x + e * (A 2 * sin x ^ 2), -(Od l η A e x * sin x ^ 2),
    -(2 * Od l η A e x * sin x), 2 * l ^ 2 * (e * (A 5 * sin x ^ 2))] k

/-! ### 1. 運動量は 4 次元の作用から出たもの -/

/-- 切り口 η を通る摂動 δΩ/ℓ、δW（定義、時間について一次） -/
noncomputable def famf (η : ℝ) (A : V6) (p : ℝ × ℝ) : ℝ := (A 0 + A 3 * (p.1 - η)) + (A 1 + A 4 * (p.1 - η)) * cos p.2
noncomputable def famw (η : ℝ) (A : V6) (p : ℝ × ℝ) : ℝ := (A 2 + A 5 * (p.1 - η)) * sin p.2 ^ 2

/-- 補題（中）：一つの変数の微分から偏微分 -/
theorem pE_of {f : ℝ × ℝ → ℝ} {t x d : ℝ} (hf : DifferentiableAt ℝ f (t, x))
    (h : HasDerivAt (fun s => f (s, x)) d t) : pE f (t, x) = d := (CFT.ReducedAction.line_pE hf).unique h
theorem pC_of {f : ℝ × ℝ → ℝ} {t x d : ℝ} (hf : DifferentiableAt ℝ f (t, x))
    (h : HasDerivAt (fun s => f (t, s)) d x) : pC f (t, x) = d := (CFT.ReducedAction.line_pC hf).unique h

/-- 定理（中）：`capS` は、計量 Ω²(−dη² + dχ² + sin²χ dΩ₂²)、Ω = ℓcos η + εℓf、W = cos χ + εw の切り口の場の組。
    運動量は、4 次元の作用を縮約したもの（XV.12 の `slc`）から出る。仮定：Ω ≠ 0 -/
theorem capS_from_action (l η : ℝ) (A : V6) (e x : ℝ) (hO : Om l η A e x ≠ 0) (k : Fin 6) :
    slc l (famO l (famf η A) e) (famO l (famf η A) e) (fun _ => 0) (fun p => famO l (famf η A) e p * sin p.2)
      (famW (famw η A) e) η k x = capS l η A e k x := by
  have hOm : famO l (famf η A) e (η, x) = Om l η A e x := by
    show l * cos η + e * (l * ((A 0 + A 3 * (η - η)) + (A 1 + A 4 * (η - η)) * cos x)) = l * (cos η + e * (A 0 + A 1 * cos x))
    ring
  have s1 : Differentiable ℝ fun p : ℝ × ℝ => famO l (famf η A) e p := by
    unfold famO famf
    fun_prop
  have s2 : Differentiable ℝ fun p : ℝ × ℝ => famO l (famf η A) e p * sin p.2 := by
    unfold famO famf
    fun_prop
  have s3 : Differentiable ℝ fun p : ℝ × ℝ => famW (famw η A) e p := by
    unfold famW famw
    fun_prop
  have dt : HasDerivAt (fun s : ℝ => s - η) 1 η := (hasDerivAt_id' η).sub_const η
  have d1 : HasDerivAt (fun s => famO l (famf η A) e (s, x)) (Od l η A e x) η := by
    have h := ((hasDerivAt_cos η).const_mul l).add ((((((dt.const_mul (A 3)).const_add (A 0)).add
      (((dt.const_mul (A 4)).const_add (A 1)).mul_const (cos x))).const_mul l)).const_mul e)
    refine h.congr_deriv ?_
    unfold Od
    ring
  have d3 : HasDerivAt (fun s => famW (famw η A) e (s, x)) (e * (A 5 * sin x ^ 2)) η := by
    have h := ((((dt.const_mul (A 5)).const_add (A 2)).mul_const (sin x ^ 2)).const_mul e).const_add (cos x)
    refine h.congr_deriv ?_
    ring
  have e1 : pE (famO l (famf η A) e) (η, x) = Od l η A e x := pE_of (s1 _) d1
  have e2 : pE (fun p => famO l (famf η A) e p * sin p.2) (η, x) = Od l η A e x * sin x :=
    pE_of (s2 _) (d1.mul_const (sin x))
  have e3 : pE (famW (famw η A) e) (η, x) = e * (A 5 * sin x ^ 2) := pE_of (s3 _) d3
  have e4 : pC (fun _ : ℝ × ℝ => (0 : ℝ)) (η, x) = 0 := CFT.NeckIsometry.pC_const 0 _
  fin_cases k
  · exact hOm
  · show famO l (famf η A) e (η, x) * sin x = Om l η A e x * sin x
    rw [hOm]
  · show cos x + e * ((A 2 + A 5 * (η - η)) * sin x ^ 2) = cos x + e * (A 2 * sin x ^ 2)
    ring
  · show fA (famO l (famf η A) e) (fun _ => 0) (fun p => famO l (famf η A) e p * sin p.2) (η, x) = -(Od l η A e x * sin x ^ 2)
    unfold fA pA
    simp only [e2, hOm]
    field_simp
    ring
  · show fR (famO l (famf η A) e) (famO l (famf η A) e) (fun _ => 0) (fun p => famO l (famf η A) e p * sin p.2) (η, x) = -(2 * Od l η A e x * sin x)
    unfold fR pR
    simp only [e1, e2, e4, hOm]
    field_simp
    ring
  · show fW l (famO l (famf η A) e) (famO l (famf η A) e) (fun _ => 0) (famW (famw η A) e) (η, x) = 2 * l ^ 2 * (e * (A 5 * sin x ^ 2))
    unfold fW pW
    simp only [e3, hOm]
    field_simp

/-! ### 2. 拘束の線形化 -/

/-- 補題（軽）：εg(ε) の 0 での微分は g(0) -/
theorem deriv_eps {F g : ℝ → ℝ} (hg : ContinuousAt g 0) (h : ∀ᶠ e in nhds (0 : ℝ), F e = e * g e) :
    HasDerivAt F (g 0) 0 := by
  have h0 : F 0 = 0 := by
    rw [h.self_of_nhds, zero_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he hne
  rw [slope_def_field, h0, he, sub_zero, sub_zero, mul_div_cancel_left₀ _ hne]

/-- 計算（重）：拘束の密度 H を、共形平坦な形（r = Os、P_Λ = −Ds²、P_r = −2Ds）で書いた式 -/
theorem H_conformal {l O O1 D V W W1 T s r1 r2 : ℝ} (hl : l ≠ 0) (hO : O ≠ 0) (hs : s ≠ 0) (hT : 1 - W ^ 2 = s ^ 2 * T) :
    CFT.XV12CanonicalMass.gravHamiltonianJet (O * s) r1 r2 O O1 (-(D * s ^ 2)) (-(2 * D * s))
      + CFT.XV12CanonicalMass.matterHamiltonianJet (O * s) O (2 * l ^ 2 * V) W W1 l
    = (-(3 / 2) * D ^ 2 * s ^ 2 + s * r2 * O - s * r1 * O1 + r1 ^ 2 / 2 - O ^ 2 / 2 + l ^ 2 * V ^ 2 + l ^ 2 * W1 ^ 2
        + l ^ 2 * s ^ 2 * T ^ 2 / 2) / O := by
  unfold CFT.XV12CanonicalMass.gravHamiltonianJet CFT.XV12CanonicalMass.matterHamiltonianJet
  rw [hT]
  field_simp
  ring

/-- H の摂動を ε で割ったものの分子（定義、SymPy で求めた多項式） -/
noncomputable def BH (l C S s c q0 q1 q2 p0 p1 p2 e : ℝ) : ℝ :=
  6*C*c^3*l^2*q1 + 3*C*c^2*l^2*q0 - 6*C*c*l^2*q1 - 3*C*l^2*q0 - 3*S*c^3*l^2*p1 - 3*S*c^2*l^2*p0 + 3*S*c*l^2*p1 + 3*S*l^2*p0 - c^6*e^3*l^2*q2^4/2 + 2*c^5*e^2*l^2*q2^3 + 3*c^4*e^3*l^2*q2^4/2 + 3*c^4*e*l^2*p1^2/2 + c^4*e*l^2*p2^2 + 4*c^4*e*l^2*q1^2 - 7*c^4*e*l^2*q2^2 - 4*c^3*e^2*l^2*q2^3 + 3*c^3*e*l^2*p0*p1 + 6*c^3*e*l^2*q0*q1 + 6*c^3*l^2*q2 - 3*c^2*e^3*l^2*q2^4/2 + 3*c^2*e*l^2*p0^2/2 - 3*c^2*e*l^2*p1^2/2 - 2*c^2*e*l^2*p2^2 + 3*c^2*e*l^2*q0^2/2 - 7*c^2*e*l^2*q1^2/2 + 8*c^2*e*l^2*q2^2 + 2*c*e^2*l^2*q2^3 - 3*c*e*l^2*p0*p1 - 6*c*e*l^2*q0*q1 - 6*c*l^2*q2 + e^3*l^2*q2^4/2 - 3*e*l^2*p0^2/2 + e*l^2*p2^2 - 3*e*l^2*q0^2/2 - e*l^2*q1^2/2 - e*l^2*q2^2

theorem numer_H (l C S s c q0 q1 q2 p0 p1 p2 e : ℝ) (hη : C ^ 2 + S ^ 2 = 1) (hx : s ^ 2 + c ^ 2 = 1) :
    -(3 / 2) * (l * (-S + e * (p0 + p1 * c))) ^ 2 * s ^ 2
      + s * (-(l * e * q1 * c) * s + 2 * (-(l * e * q1 * s)) * c - l * (C + e * (q0 + q1 * c)) * s) * (l * (C + e * (q0 + q1 * c)))
      - s * (-(l * e * q1 * s) * s + l * (C + e * (q0 + q1 * c)) * c) * (-(l * e * q1 * s))
      + (-(l * e * q1 * s) * s + l * (C + e * (q0 + q1 * c)) * c) ^ 2 / 2 - (l * (C + e * (q0 + q1 * c))) ^ 2 / 2
      + l ^ 2 * (e * (p2 * s ^ 2)) ^ 2 + l ^ 2 * (-s + e * (q2 * (2 * s * c))) ^ 2
      + l ^ 2 * s ^ 2 * (1 - 2 * e * q2 * c - e ^ 2 * q2 ^ 2 * s ^ 2) ^ 2 / 2
      = e * BH l C S s c q0 q1 q2 p0 p1 p2 e := by
  unfold BH
  linear_combination (-3*l^2*s^2/2) * hη + (C^2*l^2/2 - 5*C*c*e*l^2*q1 - 2*C*e*l^2*q0 + 3*S*c*e*l^2*p1 + 3*S*e*l^2*p0 + c^4*e^4*l^2*q2^4/2 - 2*c^3*e^3*l^2*q2^3 - c^2*e^4*l^2*q2^4*s^2/2 - c^2*e^4*l^2*q2^4 - 3*c^2*e^2*l^2*p1^2/2 - c^2*e^2*l^2*p2^2 - 7*c^2*e^2*l^2*q1^2/2 + 7*c^2*e^2*l^2*q2^2 + 2*c*e^3*l^2*q2^3*s^2 + 2*c*e^3*l^2*q2^3 - 3*c*e^2*l^2*p0*p1 - 5*c*e^2*l^2*q0*q1 - 6*c*e*l^2*q2 + e^4*l^2*q2^4*s^4/2 + e^4*l^2*q2^4*s^2/2 + e^4*l^2*q2^4/2 - 3*e^2*l^2*p0^2/2 + e^2*l^2*p2^2*s^2 + e^2*l^2*p2^2 - e^2*l^2*q0^2 - e^2*l^2*q1^2*s^2/2 - e^2*l^2*q1^2/2 - e^2*l^2*q2^2*s^2 - e^2*l^2*q2^2) * hx

/-- 線形化した拘束の三つの組合せ（定義） -/
noncomputable def K0 (η : ℝ) (A : V6) : ℝ := cos η * A 0 - sin η * A 3
noncomputable def K1 (η : ℝ) (A : V6) : ℝ := 2 * cos η * A 1 - sin η * A 4 + 2 * A 2
noncomputable def K2 (η : ℝ) (A : V6) : ℝ := 2 * sin η * A 1 + cos η * A 4 + 2 * A 5

/-- 切り口の場の x についての微分 -/
theorem capS_derivs (l η : ℝ) (A : V6) (e : ℝ) :
    (∀ x, deriv (capS l η A e 0) x = -(l * e * A 1 * sin x)) ∧
    (∀ x, deriv (capS l η A e 1) x = -(l * e * A 1 * sin x) * sin x + Om l η A e x * cos x) ∧
    (∀ x, deriv (deriv (capS l η A e 1)) x = -(l * e * A 1 * cos x) * sin x + 2 * (-(l * e * A 1 * sin x)) * cos x
        - Om l η A e x * sin x) ∧
    (∀ x, deriv (capS l η A e 2) x = -sin x + e * (A 2 * (2 * sin x * cos x))) ∧
    (∀ x, deriv (capS l η A e 3) x = -(-(l * e * A 4 * sin x) * sin x ^ 2 + Od l η A e x * (2 * sin x * cos x))) := by
  have hOm : ∀ x, HasDerivAt (fun x => Om l η A e x) (-(l * e * A 1 * sin x)) x := fun x => by
    refine (((((hasDerivAt_cos x).const_mul (A 1)).const_add (A 0)).const_mul e).const_add (cos η) |>.const_mul l).congr_deriv ?_
    ring
  have hOd : ∀ x, HasDerivAt (fun x => Od l η A e x) (-(l * e * A 4 * sin x)) x := fun x => by
    refine (((((hasDerivAt_cos x).const_mul (A 4)).const_add (A 3)).const_mul e).const_add (-sin η) |>.const_mul l).congr_deriv ?_
    ring
  have hs2 : ∀ x, HasDerivAt (fun x => sin x ^ 2) (2 * sin x * cos x) x := fun x => by
    refine ((hasDerivAt_sin x).pow 2).congr_deriv ?_
    norm_num
  have d1 : ∀ x, HasDerivAt (capS l η A e 1) (-(l * e * A 1 * sin x) * sin x + Om l η A e x * cos x) x :=
    fun x => (hOm x).mul (hasDerivAt_sin x)
  refine ⟨fun x => (hOm x).deriv, fun x => (d1 x).deriv, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have e1 : deriv (capS l η A e 1) = fun x => -(l * e * A 1 * sin x) * sin x + Om l η A e x * cos x :=
      funext fun x => (d1 x).deriv
    rw [e1]
    refine HasDerivAt.deriv ((((((hasDerivAt_sin x).const_mul (l * e * A 1)).neg).mul (hasDerivAt_sin x)).add
      ((hOm x).mul (hasDerivAt_cos x))).congr_deriv ?_)
    ring
  · exact HasDerivAt.deriv ((hasDerivAt_cos x).add (((hs2 x).const_mul (A 2)).const_mul e))
  · exact HasDerivAt.deriv ((hOd x).mul (hs2 x)).neg

/-- 拘束の線形化（計算・重）：H、H_x の、帽子（時刻 η の切り口）での線形化。仮定：ℓ ≠ 0、cos η ≠ 0、sin χ ≠ 0 -/
theorem constraints_linearized {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (A : V6) {x : ℝ} (hs : sin x ≠ 0) :
    HasDerivAt (fun e => Hd l (capS l η A e) x) (-(3 * l * sin x ^ 2 / cos η) * (K0 η A + cos x * K1 η A)) 0 ∧
    HasDerivAt (fun e => Kd (capS l η A e) x) (-(l ^ 2 * sin x ^ 3) * K2 η A) 0 := by
  have hη := cos_sq_add_sin_sq η
  have hx := sin_sq_add_cos_sq x
  have cO : Continuous fun e => Om l η A e x := by
    unfold Om
    fun_prop
  have hO0 : Om l η A 0 x = l * cos η := by
    unfold Om
    ring
  constructor
  · have hB : Continuous fun e => BH l (cos η) (sin η) (sin x) (cos x) (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) e := by
      unfold BH
      fun_prop
    have h := deriv_eps (F := fun e => Hd l (capS l η A e) x)
      (g := fun e => BH l (cos η) (sin η) (sin x) (cos x) (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) e / Om l η A e x)
      (hB.continuousAt.div cO.continuousAt (by rw [hO0]; exact mul_ne_zero hl hc)) ?_
    · refine h.congr_deriv ?_
      show BH l (cos η) (sin η) (sin x) (cos x) (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) 0 / Om l η A 0 x = _
      have e1 : BH l (cos η) (sin η) (sin x) (cos x) (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) 0
          = -(3 * l ^ 2 * sin x ^ 2) * (K0 η A + cos x * K1 η A) := by
        unfold BH K0 K1
        linear_combination (3 * l ^ 2 * (cos η * A 0 - sin η * A 3 + cos x * (2 * cos η * A 1 - sin η * A 4 + 2 * A 2))) * hx
      rw [e1, hO0]
      field_simp
      ring
    · have hne : ∀ᶠ e in nhds (0 : ℝ), Om l η A e x ≠ 0 :=
        cO.continuousAt.eventually_ne (by rw [hO0]; exact mul_ne_zero hl hc)
      filter_upwards [hne] with e he
      obtain ⟨d0, d1, d2, d3, -⟩ := capS_derivs l η A e
      unfold Hd
      rw [d0, d1, d2, d3]
      have hT : 1 - (cos x + e * (A 2 * sin x ^ 2)) ^ 2
          = sin x ^ 2 * (1 - 2 * e * A 2 * cos x - e ^ 2 * A 2 ^ 2 * sin x ^ 2) := by
        linear_combination -hx
      refine (H_conformal (T := 1 - 2 * e * A 2 * cos x - e ^ 2 * A 2 ^ 2 * sin x ^ 2)
        (V := e * (A 5 * sin x ^ 2)) (W := cos x + e * (A 2 * sin x ^ 2)) hl he hs hT).trans ?_
      rw [mul_div_assoc']
      congr 1
      exact numer_H l (cos η) (sin η) (sin x) (cos x) (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) e hη hx
  · have h := deriv_eps (F := fun e => Kd (capS l η A e) x)
      (g := fun e => l ^ 2 * sin x ^ 3 * (-(cos η * A 4) - 2 * sin η * A 1 + cos x * e * A 4 * A 1 + 4 * cos x * e * A 5 * A 2
        + 2 * e * A 3 * A 1 - e * A 4 * A 0 - 2 * A 5)) (Continuous.continuousAt (by fun_prop)) ?_
    · refine h.congr_deriv ?_
      unfold K2
      ring
    · refine Filter.Eventually.of_forall fun e => ?_
      obtain ⟨-, d1, -, d3, d4⟩ := capS_derivs l η A e
      beta_reduce
      unfold Kd
      rw [d1, d3, d4]
      show CFT.XV12CanonicalMass.momentumConstraintJet _ (Om l η A e x) _ (-(2 * Od l η A e x * sin x))
        (2 * l ^ 2 * (e * (A 5 * sin x ^ 2))) _ = _
      unfold CFT.XV12CanonicalMass.momentumConstraintJet Om Od
      ring

/-! ### 3. シンプレクティック形式とゲージの方向 -/

/-- 場の変分 δz = d/dε capS（定義） -/
noncomputable def dZ (l : ℝ) (A : V6) : Fld := fun k x =>
  ![l * (A 0 + A 1 * cos x), l * (A 0 + A 1 * cos x) * sin x, A 2 * sin x ^ 2, -(l * (A 3 + A 4 * cos x) * sin x ^ 2),
    -(2 * (l * (A 3 + A 4 * cos x)) * sin x), 2 * l ^ 2 * (A 5 * sin x ^ 2)] k

theorem dZ_is_deriv (l η : ℝ) (A : V6) (k : Fin 6) (x : ℝ) : HasDerivAt (fun e => capS l η A e k x) (dZ l A k x) 0 := by
  have h : ∀ a b : ℝ, HasDerivAt (fun e : ℝ => a + e * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hO := (h (cos η) (A 0 + A 1 * cos x)).const_mul l
  have hD := (h (-sin η) (A 3 + A 4 * cos x)).const_mul l
  fin_cases k
  · exact hO
  · exact hO.mul_const (sin x)
  · exact h (cos x) (A 2 * sin x ^ 2)
  · exact (hD.mul_const (sin x ^ 2)).neg
  · exact ((hD.const_mul 2).mul_const (sin x)).neg
  · have h5 := (h 0 (A 5 * sin x ^ 2)).const_mul (2 * l ^ 2)
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)
    show 2 * l ^ 2 * (e * (A 5 * sin x ^ 2)) = 2 * l ^ 2 * (0 + e * (A 5 * sin x ^ 2))
    rw [zero_add]

/-- シンプレクティック形式 ω(A, B) = ∫₀^π Σ (δ_A P δ_B Q − δ_B P δ_A Q) dχ（定義） -/
noncomputable def om6 (l : ℝ) (A B : V6) : ℝ :=
  ∫ x in (0 : ℝ)..π, ((dZ l A 3 x * dZ l B 0 x - dZ l B 3 x * dZ l A 0 x) + (dZ l A 4 x * dZ l B 1 x - dZ l B 4 x * dZ l A 1 x)
    + (dZ l A 5 x * dZ l B 2 x - dZ l B 5 x * dZ l A 2 x))

/-- 補題（中）：∫ sin²(a + b cos + c cos²) + d sin⁴ の値 -/
theorem trig_integral (a b c d : ℝ) :
    ∫ x in (0 : ℝ)..π, (sin x ^ 2 * (a + b * cos x + c * cos x ^ 2) + d * sin x ^ 4)
      = a * (π / 2) + c * (π / 8) + d * (3 * π / 8) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) π, HasDerivAt (fun x => a * (x / 2 - sin x * cos x / 2) + b * (sin x ^ 3 / 3)
      + c * (x / 8 - sin x * cos x / 8 + sin x ^ 3 * cos x / 4)
      + d * (3 * x / 8 - 3 * (sin x * cos x) / 8 - sin x ^ 3 * cos x / 4))
      (sin x ^ 2 * (a + b * cos x + c * cos x ^ 2) + d * sin x ^ 4) x := by
    intro x _
    have hx := sin_sq_add_cos_sq x
    have h1 := (hasDerivAt_id' x)
    have h2 := (hasDerivAt_sin x).mul (hasDerivAt_cos x)
    have h3 := (hasDerivAt_sin x).pow 3
    have h4 := h3.mul (hasDerivAt_cos x)
    refine (((((h1.div_const 2).sub (h2.div_const 2)).const_mul a).add ((h3.div_const 3).const_mul b)).add
      (((((h1.div_const 8).sub (h2.div_const 8)).add (h4.div_const 4))).const_mul c) |>.add
      ((((h1.const_mul 3).div_const 8).sub ((h2.const_mul 3).div_const 8) |>.sub (h4.div_const 4)).const_mul d)).congr_deriv ?_
    norm_num
    linear_combination (-(a / 2) - c / 8 * (1 + 2 * sin x ^ 2) - d / 8 * (3 - 2 * sin x ^ 2)) * hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sin_pi, cos_pi, sin_zero, cos_zero]
  ring

/-- 計算（中）：ω の値 -/
theorem om6_eq (l : ℝ) (A B : V6) : om6 l A B = π * l ^ 2 * (-(3 / 2) * (A 3 * B 0 - B 3 * A 0)
    - 3 / 8 * (A 4 * B 1 - B 4 * A 1) + 3 / 4 * (A 5 * B 2 - B 5 * A 2)) := by
  have h := trig_integral (-(3 * l ^ 2) * (A 3 * B 0 - B 3 * A 0))
    (-(3 * l ^ 2) * (A 3 * B 1 + A 4 * B 0 - B 3 * A 1 - B 4 * A 0)) (-(3 * l ^ 2) * (A 4 * B 1 - B 4 * A 1))
    (2 * l ^ 2 * (A 5 * B 2 - B 5 * A 2))
  unfold om6
  rw [show (π * l ^ 2 * (-(3 / 2) * (A 3 * B 0 - B 3 * A 0) - 3 / 8 * (A 4 * B 1 - B 4 * A 1)
    + 3 / 4 * (A 5 * B 2 - B 5 * A 2))) = _ from (by ring : _ = -(3 * l ^ 2) * (A 3 * B 0 - B 3 * A 0) * (π / 2)
      + -(3 * l ^ 2) * (A 4 * B 1 - B 4 * A 1) * (π / 8) + 2 * l ^ 2 * (A 5 * B 2 - B 5 * A 2) * (3 * π / 8)), ← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  show ((-(l * (A 3 + A 4 * cos x) * sin x ^ 2)) * (l * (B 0 + B 1 * cos x))
      - (-(l * (B 3 + B 4 * cos x) * sin x ^ 2)) * (l * (A 0 + A 1 * cos x)))
    + ((-(2 * (l * (A 3 + A 4 * cos x)) * sin x)) * (l * (B 0 + B 1 * cos x) * sin x)
      - (-(2 * (l * (B 3 + B 4 * cos x)) * sin x)) * (l * (A 0 + A 1 * cos x) * sin x))
    + ((2 * l ^ 2 * (A 5 * sin x ^ 2)) * (B 2 * sin x ^ 2) - (2 * l ^ 2 * (B 5 * sin x ^ 2)) * (A 2 * sin x ^ 2)) = _
  ring

/-- ゲージの方向 aξ₀ + bξ₁ + gξ₂ の、時刻 η の切り口のデータ（定義） -/
noncomputable def gv (η a b g : ℝ) : V6 :=
  ![-a * sin η, b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η), -b * cos η + g * sin η,
    -a * cos η, -b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η)), b * sin η + g * cos η]

/-- 計算（中）：`gv` は、X.11 のゲージの方向 `modeF`・`modeW`（帽子を動かす三つの共形 Killing ベクトル場の作用）の切り口 -/
theorem gv_is_mode (η a b g x : ℝ) :
    modeF a b g (η, x) = gv η a b g 0 + gv η a b g 1 * cos x ∧ pE (modeF a b g) (η, x) = gv η a b g 3 + gv η a b g 4 * cos x ∧
    modeW b g (η, x) = gv η a b g 2 * sin x ^ 2 ∧ pE (modeW b g) (η, x) = gv η a b g 5 * sin x ^ 2 := by
  obtain ⟨-, -, h⟩ := mode_partials a b g
  obtain ⟨⟨h1, -⟩, h2, -⟩ := h η x
  refine ⟨?_, ?_, ?_, ?_⟩
  · show -a * sin η + b * (cos x * (cos η * cos η - sin η * sin η)) - g * (cos x * (2 * sin η * cos η))
      = -a * sin η + (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η)) * cos x
    ring
  · rw [h1]
    show _ = -a * cos η + (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * cos x
    ring
  · show -b * (cos η * (sin x * sin x)) + g * (sin η * (sin x * sin x)) = (-b * cos η + g * sin η) * sin x ^ 2
    ring
  · rw [h2]
    show _ = (b * sin η + g * cos η) * sin x ^ 2
    ring

/-- 線形化した拘束を重み (N, N^χ) = (Ωξ^η, ξ^χ)、ξ = aξ₀ + bξ₁ + gξ₂ で積分したもの（定義） -/
noncomputable def Cxi (l η a b g : ℝ) (A : V6) : ℝ :=
  ∫ x in (0 : ℝ)..π, (l * cos η * spanA a b g η x * deriv (fun e => Hd l (capS l η A e) x) 0
    + spanB b g η x * deriv (fun e => Kd (capS l η A e) x) 0)

/-- 定理（重）：積分した拘束はシンプレクティック形式に等しい：C_ξ[A] = ω(A, δ_ξ)。仮定：ℓ ≠ 0、cos η ≠ 0 -/
theorem Cxi_eq_om6 {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (a b g : ℝ) (A : V6) :
    Cxi l η a b g A = om6 l A (gv η a b g) := by
  have hη := cos_sq_add_sin_sq η
  have h := trig_integral (-(3 * l ^ 2) * a * K0 η A)
    (-(3 * l ^ 2) * (a * K1 η A + (b * sin η + g * cos η) * K0 η A)) (-(3 * l ^ 2) * (b * sin η + g * cos η) * K1 η A)
    (-(l ^ 2) * (b * cos η - g * sin η) * K2 η A)
  have e1 : Cxi l η a b g A = ∫ x in (0 : ℝ)..π, (sin x ^ 2 * (-(3 * l ^ 2) * a * K0 η A
      + -(3 * l ^ 2) * (a * K1 η A + (b * sin η + g * cos η) * K0 η A) * cos x
      + -(3 * l ^ 2) * (b * sin η + g * cos η) * K1 η A * cos x ^ 2) + -(l ^ 2) * (b * cos η - g * sin η) * K2 η A * sin x ^ 4) := by
    unfold Cxi
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ π := compl_mem_ae_iff.2 (measure_singleton π)
    filter_upwards [hne] with x hx hI
    rw [uIoc_of_le pi_pos.le] at hI
    have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hI.1 (lt_of_le_of_ne hI.2 hx)).ne'
    obtain ⟨h1, h2⟩ := constraints_linearized hl hc A hs
    rw [h1.deriv, h2.deriv]
    unfold spanA spanB
    field_simp
    ring
  rw [e1, h, om6_eq]
  show _ = π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
    - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
      - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
    + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2))
  unfold K0 K1 K2
  ring

/-- 定理（重）：拘束・三つの C_ξ・ゲージの方向の同値。仮定：ℓ ≠ 0、cos η ≠ 0。
    (1) すべての χ ∈ (0, π) で線形化した H、H_x が 0 (2) すべての ξ で C_ξ[A] = 0
    (3) ω についてゲージの方向と直交 (4) A はゲージの方向 -/
theorem constraint_iff_gauge {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (A : V6) :
    ((∀ x ∈ Ioo 0 π, HasDerivAt (fun e => Hd l (capS l η A e) x) 0 0 ∧ HasDerivAt (fun e => Kd (capS l η A e) x) 0 0)
      ↔ ∃ a b g, A = gv η a b g) ∧
    ((∀ a b g, Cxi l η a b g A = 0) ↔ ∃ a b g, A = gv η a b g) ∧
    ((∀ a b g, om6 l A (gv η a b g) = 0) ↔ ∃ a b g, A = gv η a b g) := by
  have hη := cos_sq_add_sin_sq η
  have hpl : π * l ^ 2 ≠ 0 := mul_ne_zero pi_ne_zero (pow_ne_zero 2 hl)
  have kg : (K0 η A = 0 ∧ K1 η A = 0 ∧ K2 η A = 0) → ∃ a b g, A = gv η a b g := by
    rintro ⟨k0, k1, k2⟩
    unfold K0 at k0
    unfold K1 at k1
    unfold K2 at k2
    refine ⟨-(sin η * A 0 + cos η * A 3), -cos η * A 2 + sin η * A 5, sin η * A 2 + cos η * A 5, ?_⟩
    funext i
    fin_cases i
    · show A 0 = -(-(sin η * A 0 + cos η * A 3)) * sin η
      linear_combination (cos η) * k0 - A 0 * hη
    · show A 1 = (-cos η * A 2 + sin η * A 5) * (cos η * cos η - sin η * sin η)
        - (sin η * A 2 + cos η * A 5) * (2 * sin η * cos η)
      linear_combination (cos η / 2) * k1 + (sin η / 2) * k2 + (-A 1 + cos η * A 2 + sin η * A 5) * hη
    · show A 2 = -(-cos η * A 2 + sin η * A 5) * cos η + (sin η * A 2 + cos η * A 5) * sin η
      linear_combination (-A 2) * hη
    · show A 3 = -(-(sin η * A 0 + cos η * A 3)) * cos η
      linear_combination (-sin η) * k0 - A 3 * hη
    · show A 4 = -(-cos η * A 2 + sin η * A 5) * (4 * (sin η * cos η))
        - (sin η * A 2 + cos η * A 5) * (2 * (cos η * cos η - sin η * sin η))
      linear_combination (-sin η) * k1 + (cos η) * k2 + (-A 4 - 2 * sin η * A 2 + 2 * cos η * A 5) * hη
    · show A 5 = (-cos η * A 2 + sin η * A 5) * sin η + (sin η * A 2 + cos η * A 5) * cos η
      linear_combination (-A 5) * hη
  have gk : (∃ a b g, A = gv η a b g) → K0 η A = 0 ∧ K1 η A = 0 ∧ K2 η A = 0 := by
    rintro ⟨a, b, g, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show cos η * (-a * sin η) - sin η * (-a * cos η) = 0
      ring
    · show 2 * cos η * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
        - sin η * (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) + 2 * (-b * cos η + g * sin η) = 0
      linear_combination (2 * b * cos η - 2 * g * sin η) * hη
    · show 2 * sin η * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
        + cos η * (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) + 2 * (b * sin η + g * cos η) = 0
      linear_combination (-2 * b * sin η - 2 * g * cos η) * hη
  have ok : (∀ a b g, om6 l A (gv η a b g) = 0) → K0 η A = 0 ∧ K1 η A = 0 ∧ K2 η A = 0 := by
    intro h
    have v : ∀ a b g, om6 l A (gv η a b g) = π * l ^ 2 * (-(3 / 2) * a * K0 η A
        - 3 / 8 * ((b * sin η + g * cos η) * K1 η A + (b * cos η - g * sin η) * K2 η A)) := by
      intro a b g
      rw [om6_eq]
      show π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
        - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
          - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
        + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2)) = _
      unfold K0 K1 K2
      ring
    have z : ∀ a b g, -(3 / 2) * a * K0 η A
        - 3 / 8 * ((b * sin η + g * cos η) * K1 η A + (b * cos η - g * sin η) * K2 η A) = 0 := fun a b g =>
      (mul_eq_zero.1 ((v a b g).symm.trans (h a b g))).resolve_left hpl
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(2 / 3)) * z 1 0 0
    · linear_combination (-(8 / 3)) * z 0 (sin η) (cos η) - K1 η A * hη
    · linear_combination (-(8 / 3)) * z 0 (cos η) (-sin η) - K2 η A * hη
  have go : (∃ a b g, A = gv η a b g) → ∀ a b g, om6 l A (gv η a b g) = 0 := by
    intro h a b g
    obtain ⟨k0, k1, k2⟩ := gk h
    unfold K0 at k0
    unfold K1 at k1
    unfold K2 at k2
    rw [om6_eq]
    show π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
      - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
        - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
      + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2)) = 0
    linear_combination (π * l ^ 2 * (-(3 / 2) * a)) * k0 + (π * l ^ 2 * (-(3 / 8)) * (b * sin η + g * cos η)) * k1
      + (π * l ^ 2 * (-(3 / 8)) * (b * cos η - g * sin η)) * k2
  refine ⟨⟨fun h => kg ?_, fun h x hx => ?_⟩, ⟨fun h => kg (ok fun a b g => ?_), fun h a b g => ?_⟩,
    ⟨fun h => kg (ok h), go⟩⟩
  · have key : ∀ x ∈ Ioo 0 π, K0 η A + cos x * K1 η A = 0 ∧ K2 η A = 0 := by
      intro x hx
      have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
      obtain ⟨h1, h2⟩ := constraints_linearized hl hc A hs
      have u1 := h1.unique (h x hx).1
      have u2 := h2.unique (h x hx).2
      refine ⟨(mul_eq_zero.1 u1).resolve_left (neg_ne_zero.2 (div_ne_zero ?_ hc)), (mul_eq_zero.1 u2).resolve_left
        (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 3 hs)))⟩
      exact mul_ne_zero (mul_ne_zero three_ne_zero hl) (pow_ne_zero 2 hs)
    have a1 := (key (π / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    have a2 := (key (π / 3) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).1
    rw [cos_pi_div_two, zero_mul, add_zero] at a1
    rw [cos_pi_div_three, a1.1, zero_add] at a2
    exact ⟨a1.1, (mul_eq_zero.1 a2).resolve_left (by norm_num), a1.2⟩
  · obtain ⟨k0, k1, k2⟩ := gk h
    obtain ⟨h1, h2⟩ := constraints_linearized hl hc A (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    rw [k0, k1, mul_zero, add_zero, mul_zero] at h1
    rw [k2, mul_zero] at h2
    exact ⟨h1, h2⟩
  · rw [← Cxi_eq_om6 hl hc]
    exact h a b g
  · rw [Cxi_eq_om6 hl hc]
    exact go h a b g

/-- ゲージの方向は 3 次元で、互いに ω で直交し、ω は 6 次元の上で非退化（定理・中）。
    だから拘束面をゲージで割った空間は 1 点 -/
theorem gauge_lagrangian {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) :
    (∀ a b g, gv η a b g = 0 → a = 0 ∧ b = 0 ∧ g = 0) ∧
    (∀ a b g a' b' g', om6 l (gv η a b g) (gv η a' b' g') = 0) ∧
    (∀ A : V6, (∀ B, om6 l A B = 0) → A = 0) := by
  have hη := cos_sq_add_sin_sq η
  have hpl : π * l ^ 2 ≠ 0 := mul_ne_zero pi_ne_zero (pow_ne_zero 2 hl)
  refine ⟨fun a b g h => ?_, fun a b g => ?_, fun A h => ?_⟩
  · have h0 : -a * sin η = 0 := congrFun h 0
    have h3 : -a * cos η = 0 := congrFun h 3
    have h2 : -b * cos η + g * sin η = 0 := congrFun h 2
    have h5 : b * sin η + g * cos η = 0 := congrFun h 5
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-sin η) * h0 - (cos η) * h3 - a * hη
    · linear_combination (-cos η) * h2 + (sin η) * h5 - b * hη
    · linear_combination (sin η) * h2 + (cos η) * h5 - g * hη
  · exact (constraint_iff_gauge hl hc (gv η a b g)).2.2.2 ⟨a, b, g, rfl⟩
  · have v : ∀ B, -(3 / 2) * (A 3 * B 0 - B 3 * A 0) - 3 / 8 * (A 4 * B 1 - B 4 * A 1)
        + 3 / 4 * (A 5 * B 2 - B 5 * A 2) = 0 := fun B =>
      (mul_eq_zero.1 ((om6_eq l A B).symm.trans (h B))).resolve_left hpl
    funext i
    fin_cases i
    · have k := v ![0, 0, 0, 1, 0, 0]
      show A 0 = 0
      simp [Matrix.cons_val_zero, Fin.isValue] at k
      linarith
    · have k := v ![0, 0, 0, 0, 1, 0]
      show A 1 = 0
      simp at k
      linarith
    · have k := v ![0, 0, 0, 0, 0, 1]
      show A 2 = 0
      simp at k
      linarith
    · have k := v ![1, 0, 0, 0, 0, 0]
      show A 3 = 0
      simp at k
      linarith
    · have k := v ![0, 1, 0, 0, 0, 0]
      show A 4 = 0
      simp at k
      linarith
    · have k := v ![0, 0, 1, 0, 0, 0]
      show A 5 = 0
      simp at k
      linarith

end CFT.CapPhase
