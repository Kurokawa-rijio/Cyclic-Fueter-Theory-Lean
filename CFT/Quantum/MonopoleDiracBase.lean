/-
  鍵 K2（VII.7）：S² の単極子の Dirac 方程式で使う関数（部品 1）。

  座標 x = (θ, φ) ∈ ℝ × ℝ、帯 0 < θ < π の上で
    em m t = e^{imt}、  prof a p θ = tan(θ/2)^a (sin θ)^{p − 1/2}
  を置き、成分の方程式の左辺
    opb ε B = ∂_θ g + ½cot θ g + εi (1/sin θ)(∂_φ g + iB g)、  opc ε q = opb ε (q cos θ)
  を定義する。ε = +1 は上の成分、ε = −1 は下の成分（`MonopoleDiracOperator` で Dirac 作用素から出す）。
  明示形 e^{imφ} prof a (εq)（a = εm）が opc ε q = 0 をみたすことを、実際の偏微分で示す（`sep_opc`）。
-/
import CFT.Quantum.MonopoleZeroModes

namespace CFT.MonopoleDirac -- 部品 1：基礎の関数

open Real Set

/-! ### 1. 位相 e^{imt} -/

/-- e^{imt}（定義） -/
noncomputable def em (m t : ℝ) : ℂ := Complex.exp (((m * t : ℝ) : ℂ) * Complex.I)

/-- 補題（軽）：e^{i(a+b)t} = e^{iat}e^{ibt} -/
theorem em_add_left (a b t : ℝ) : em (a + b) t = em a t * em b t := by
  unfold em
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring1

/-- 補題（軽）：e^{ia(t+s)} = e^{iat}e^{ias} -/
theorem em_add_right (a t s : ℝ) : em a (t + s) = em a t * em a s := by
  unfold em
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring1

/-- 補題（軽）：e^{i0t} = 1 -/
theorem em_zero_left (t : ℝ) : em 0 t = 1 := by
  unfold em
  rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- 補題（軽）：e^{im0} = 1 -/
theorem em_zero_right (m : ℝ) : em m 0 = 1 := by
  unfold em
  rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- 補題（軽）：e^{−imt}e^{imt} = 1 -/
theorem em_neg_mul (m t : ℝ) : em (-m) t * em m t = 1 := by
  rw [← em_add_left, neg_add_cancel, em_zero_left]

/-- 補題（軽）：|e^{imt}| = 1 -/
theorem em_norm (m t : ℝ) : ‖em m t‖ = 1 := by
  unfold em
  rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]

/-- 補題（軽）：e^{imt} ≠ 0 -/
theorem em_ne_zero (m t : ℝ) : em m t ≠ 0 := Complex.exp_ne_zero _

/-- 補題（軽）：k が整数なら e^{2πik} = 1 -/
theorem em_int (k : ℤ) : em (k : ℝ) (2 * π) = 1 := by
  unfold em
  refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_int_mul_two_pi_mul_I k)
  push_cast
  ring1

/-- 補題（中）：e^{2πim} = 1 ⇔ m は整数 -/
theorem em_eq_one_iff (m : ℝ) : em m (2 * π) = 1 ↔ ∃ k : ℤ, m = k := by
  constructor
  · intro h
    unfold em at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
    refine ⟨k, ?_⟩
    have h1 : (((m * (2 * π) : ℝ) : ℂ)) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
      push_cast
      ring1
    exact mul_right_cancel₀ two_pi_pos.ne' (Complex.ofReal_injective h1)
  · rintro ⟨k, rfl⟩
    exact em_int k

/-- 補題（軽）：d/dt e^{imt} = im e^{imt} -/
theorem em_hasDerivAt (m t : ℝ) : HasDerivAt (em m) (Complex.I * (m : ℂ) * em m t) t := by
  have h1 : HasDerivAt (fun s : ℝ => m * s) m t := by
    simpa using (hasDerivAt_id t).const_mul m
  have h3 := (h1.ofReal_comp.mul_const Complex.I).cexp
  refine HasDerivAt.congr_deriv (f := em m) h3 ?_
  unfold em
  ring1

/-- 補題（軽）：e^{imt} は連続 -/
theorem em_continuous (m : ℝ) : Continuous (em m) :=
  continuous_iff_continuousAt.2 fun t => (em_hasDerivAt m t).continuousAt

/-! ### 2. θ の関数 -/

/-- cos θ（複素数として、定義） -/
noncomputable def cC (θ : ℝ) : ℂ := ((cos θ : ℝ) : ℂ)

/-- 1/sin θ（複素数として、定義） -/
noncomputable def iS (θ : ℝ) : ℂ := (((sin θ)⁻¹ : ℝ) : ℂ)

/-- tan(θ/2)^a (sin θ)^{p − 1/2}（定義） -/
noncomputable def prof (a p θ : ℝ) : ℝ := tan (θ / 2) ^ a * sin θ ^ (p - 1 / 2)

/-- 補題（軽）：0 < θ < π で tan(θ/2) > 0 -/
theorem tan_half_pos {θ : ℝ} (h : θ ∈ Ioo 0 π) : 0 < tan (θ / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.1]) (by linarith [h.2])

/-- 補題（軽）：0 < θ < π で prof > 0 -/
theorem prof_pos (a p : ℝ) {θ : ℝ} (h : θ ∈ Ioo 0 π) : 0 < prof a p θ :=
  mul_pos (Real.rpow_pos_of_pos (tan_half_pos h) _) (Real.rpow_pos_of_pos (sin_pos_of_mem_Ioo h) _)

/-- 補題（軽）：prof a p · prof (−a) (1 − p) = 1 -/
theorem prof_mul_inv (a p : ℝ) {θ : ℝ} (h : θ ∈ Ioo 0 π) : prof a p θ * prof (-a) (1 - p) θ = 1 := by
  have h1 : tan (θ / 2) ^ a * tan (θ / 2) ^ (-a) = 1 := by
    rw [← Real.rpow_add (tan_half_pos h), add_neg_cancel, Real.rpow_zero]
  have h2 : sin θ ^ (p - 1 / 2) * sin θ ^ (1 - p - 1 / 2) = 1 := by
    have e : p - 1 / 2 + (1 - p - 1 / 2) = 0 := by ring1
    rw [← Real.rpow_add (sin_pos_of_mem_Ioo h), e, Real.rpow_zero]
  unfold prof
  linear_combination (sin θ ^ (p - 1 / 2) * sin θ ^ (1 - p - 1 / 2)) * h1 + h2

/-- 補題（中）：prof² sin θ = (tan(θ/2)^a (sin θ)^p)²（面積の重みとの積） -/
theorem prof_sq_sin (a p : ℝ) {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    prof a p θ ^ 2 * sin θ = (tan (θ / 2) ^ a * sin θ ^ p) ^ 2 := by
  have hs := sin_pos_of_mem_Ioo h
  have h1 : sin θ ^ (1 / 2 : ℝ) * sin θ ^ (1 / 2 : ℝ) = sin θ := by
    have e : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [← Real.rpow_add hs, e, Real.rpow_one]
  have h2 : sin θ ^ p = sin θ ^ (p - 1 / 2) * sin θ ^ (1 / 2 : ℝ) := by
    have e : p - 1 / 2 + 1 / 2 = p := by ring1
    rw [← Real.rpow_add hs, e]
  unfold prof
  rw [h2]
  linear_combination (-(tan (θ / 2) ^ a) ^ 2 * (sin θ ^ (p - 1 / 2)) ^ 2) * h1

/-- 補題（中）：prof' = ((a + (p − ½)cos θ)/sin θ) prof。仮定：0 < θ < π -/
theorem prof_hasDerivAt (a p : ℝ) {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    HasDerivAt (fun t => ((prof a p t : ℝ) : ℂ))
      (((a : ℂ) + ((p : ℂ) - 1 / 2) * cC θ) * iS θ * ((prof a p θ : ℝ) : ℂ)) θ := by
  have h1 := (CFT.AlphaCompleteD.zero_mode a (p - 1 / 2) θ h.1 h.2).ofReal_comp
  refine HasDerivAt.congr_deriv (f := fun t => ((prof a p t : ℝ) : ℂ)) h1 ?_
  have e : (a + (p - 1 / 2) * cos θ) / sin θ = (a + (p - 1 / 2) * cos θ) * (sin θ)⁻¹ := div_eq_mul_inv _ _
  show (((a + (p - 1 / 2) * cos θ) / sin θ * prof a p θ : ℝ) : ℂ) = _
  rw [e]
  unfold cC iS
  generalize prof a p θ = P
  generalize (sin θ)⁻¹ = s
  generalize cos θ = c
  push_cast
  ring1

/-! ### 3. 変数分離の形の偏微分 -/

/-- 補題（軽）：f(θ) の (θ, φ) での全微分 -/
theorem fst_comp_hasFDerivAt {f : ℝ → ℂ} {d : ℂ} {x : ℝ × ℝ} (h : HasDerivAt f d x.1) :
    HasFDerivAt (fun y : ℝ × ℝ => f y.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d) x :=
  (h.hasFDerivAt.comp x hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- 補題（軽）：f(φ) の (θ, φ) での全微分 -/
theorem snd_comp_hasFDerivAt {f : ℝ → ℂ} {d : ℂ} {x : ℝ × ℝ} (h : HasDerivAt f d x.2) :
    HasFDerivAt (fun y : ℝ × ℝ => f y.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight d) x :=
  (h.hasFDerivAt.comp x hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- e^{imφ} r(θ) の全微分（定義。d = r'(θ)） -/
noncomputable def sepL (m : ℝ) (r : ℝ → ℂ) (d : ℂ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  em m x.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d
    + r x.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * (m : ℂ) * em m x.2)

/-- 補題（中）：e^{imφ} r(θ) は微分可能で、全微分は `sepL` -/
theorem sep_hasFDerivAt (m : ℝ) {r : ℝ → ℂ} {d : ℂ} {x : ℝ × ℝ} (h : HasDerivAt r d x.1) :
    HasFDerivAt (fun y : ℝ × ℝ => em m y.2 * r y.1) (sepL m r d x) x :=
  (snd_comp_hasFDerivAt (em_hasDerivAt m x.2)).mul (fst_comp_hasFDerivAt h)

/-- 補題（軽）：∂_θ(e^{imφ} r) = e^{imφ} r' -/
theorem sepL_fst (m : ℝ) (r : ℝ → ℂ) (d : ℂ) (x : ℝ × ℝ) : sepL m r d x (1, 0) = em m x.2 * d := by
  show em m x.2 * ((1 : ℝ) • d) + r x.1 * ((0 : ℝ) • (Complex.I * (m : ℂ) * em m x.2)) = _
  rw [one_smul, zero_smul, mul_zero, add_zero]

/-- 補題（軽）：∂_φ(e^{imφ} r) = im e^{imφ} r -/
theorem sepL_snd (m : ℝ) (r : ℝ → ℂ) (d : ℂ) (x : ℝ × ℝ) :
    sepL m r d x (0, 1) = Complex.I * (m : ℂ) * (em m x.2 * r x.1) := by
  show em m x.2 * ((0 : ℝ) • d) + r x.1 * ((1 : ℝ) • (Complex.I * (m : ℂ) * em m x.2)) = _
  rw [one_smul, zero_smul, mul_zero, zero_add]
  ring1

/-! ### 4. 成分の方程式と明示形 -/

/-- 成分の作用素の値 g_θ + ½cot θ g + εi(1/sin θ)(g_φ + iB g)（定義） -/
noncomputable def opb (ε : ℝ) (B : ℂ) (x : ℝ × ℝ) (gt gp g : ℂ) : ℂ :=
  gt + cC x.1 * iS x.1 / 2 * g + (ε : ℂ) * Complex.I * iS x.1 * (gp + Complex.I * B * g)

/-- 単極子 B = q cos θ の成分の作用素の値（定義） -/
noncomputable def opc (ε q : ℝ) (x : ℝ × ℝ) (gt gp g : ℂ) : ℂ := opb ε ((q : ℂ) * cC x.1) x gt gp g

/-- 定理（重）：e^{imφ} tan(θ/2)^a (sin θ)^{εq − 1/2} は成分の方程式をみたす。仮定：0 < θ < π、εm = a -/
theorem sep_opc {ε q m a : ℝ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) (ha : ε * m = a) :
    opc ε q x (fderiv ℝ (fun y : ℝ × ℝ => em m y.2 * ((prof a (ε * q) y.1 : ℝ) : ℂ)) x (1, 0))
      (fderiv ℝ (fun y : ℝ × ℝ => em m y.2 * ((prof a (ε * q) y.1 : ℝ) : ℂ)) x (0, 1))
      (em m x.2 * ((prof a (ε * q) x.1 : ℝ) : ℂ)) = 0 := by
  have hc : (ε : ℂ) * (m : ℂ) = (a : ℂ) := by
    rw [← ha, Complex.ofReal_mul]
  rw [(sep_hasFDerivAt m (prof_hasDerivAt a (ε * q) hx)).fderiv, sepL_fst, sepL_snd]
  unfold opc opb
  rw [Complex.ofReal_mul]
  linear_combination (em m x.2 * ((prof a (ε * q) x.1 : ℝ) : ℂ) * iS x.1 * (ε : ℂ) * ((m : ℂ) + (q : ℂ) * cC x.1)) *
    Complex.I_mul_I - (em m x.2 * ((prof a (ε * q) x.1 : ℝ) : ℂ) * iS x.1) * hc

/-! ### 5. 数えるモード -/

/-- 成分の符号：上の成分 +1、下の成分 −1（定義） -/
noncomputable def sgn (i : Fin 2) : ℝ := ![1, -1] i

/-- 補題（軽）：符号の二乗は 1 -/
theorem sgn_sq (i : Fin 2) : sgn i * sgn i = 1 := by
  fin_cases i
  · show (1 : ℝ) * 1 = 1
    norm_num
  · show (-1 : ℝ) * -1 = 1
    norm_num

/-- tan(θ/2) の指数 a_j = −εq + 1/2 + j（定義） -/
noncomputable def aexp (i : Fin 2) (q : ℝ) (j : ℕ) : ℝ := -(sgn i * q) + 1 / 2 + (j : ℝ)

/-- 磁気量子数 m_j = ε a_j（定義） -/
noncomputable def mexp (i : Fin 2) (q : ℝ) (j : ℕ) : ℝ := sgn i * aexp i q j

/-- 補題（軽）：ε m_j = a_j -/
theorem sgn_mexp (i : Fin 2) (q : ℝ) (j : ℕ) : sgn i * mexp i q j = aexp i q j := by
  unfold mexp
  rw [← mul_assoc, sgn_sq, one_mul]

/-- ゼロモードの成分 e^{i m_j φ} tan(θ/2)^{a_j} (sin θ)^{εq − 1/2}（定義） -/
noncomputable def sol (i : Fin 2) (q : ℝ) (j : ℕ) (x : ℝ × ℝ) : ℂ :=
  em (mexp i q j) x.2 * ((prof (aexp i q j) (sgn i * q) x.1 : ℝ) : ℂ)

/-- j 番目のゼロモード：成分 i に `sol`、ほかの成分と帯 0 < θ < π の外は 0（定義） -/
noncomputable def mode (i : Fin 2) (q : ℝ) (j : ℕ) : ℝ × ℝ → Fin 2 → ℂ :=
  Set.indicator {x | x.1 ∈ Ioo 0 π} fun x => Pi.single i (sol i q j x)

/-- 補題（軽）：帯の上での成分 -/
theorem mode_same (i : Fin 2) (q : ℝ) (j : ℕ) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) : mode i q j x i = sol i q j x := by
  unfold mode
  rw [Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} from hx), Pi.single_eq_same]

/-- 補題（軽）：ほかの成分は 0 -/
theorem mode_other {i k : Fin 2} (hk : k ≠ i) (q : ℝ) (j : ℕ) (x : ℝ × ℝ) : mode i q j x k = 0 := by
  by_cases hx : x.1 ∈ Ioo 0 π
  · unfold mode
    rw [Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} from hx), Pi.single_eq_of_ne hk]
  · unfold mode
    exact congrFun (Set.indicator_of_not_mem (show x ∉ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} from hx) _) k

/-- 補題（軽）：帯の外では 0 -/
theorem mode_out (i : Fin 2) (q : ℝ) (j : ℕ) {x : ℝ × ℝ} (hx : x.1 ∉ Ioo 0 π) : mode i q j x = 0 := by
  unfold mode
  exact Set.indicator_of_not_mem (show x ∉ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} from hx) _

/-- 補題（軽）：帯 0 < θ < π は各点の近傍 -/
theorem strip_nhds {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) : {y : ℝ × ℝ | y.1 ∈ Ioo 0 π} ∈ nhds x :=
  (isOpen_Ioo.preimage continuous_fst).mem_nhds hx

end CFT.MonopoleDirac
