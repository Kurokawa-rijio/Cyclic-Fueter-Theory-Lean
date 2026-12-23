/-
  鍵 K2（VII.7）：単極子の束の大域的な切断、磁束、Dirac 作用素の二乗（部品 3）。

  1. 場の強さ F = dA = −q sin θ dθ∧dφ（実際の微分）と磁束 |∫F| = 4π|q| = 2π · 2|q|（`curl_monopole`・`flux_monopole`）。
  2. ゲージ変換：A − λdφ の作用素は e^{iλφ} を掛けたものに働く（`DA_gauge`）。北 λ = q では A の成分は θ = 0 で 0、
     南 λ = −q では θ = π で 0（極でなめらかなゲージ）。
  3. 枠の回転：S = diag(e^{−iφ/2}, e^{iφ/2}) は回る枠 (∂_θ, ∂_φ/sin θ) を極のまわりで止まった枠に直す（`spin_rotation`）。
  4. 極でなめらかなゲージと枠での成分は、北で (e^{i(q−1/2)φ}ψ₁, e^{i(q+1/2)φ}ψ₂)、南で (e^{−i(q−1/2)φ}ψ₁, e^{−i(q+1/2)φ}ψ₂)。
     2q が整数のとき、これらが φ について一価 ⇔ ψ(θ, φ + 2π) = e^{2πi(q+1/2)}ψ(θ, φ)（`triv_single_valued_iff`）。
     したがって e^{imφ} の m は q + 1/2 + ℤ に量子化される（`m_quantized`）。
  5. e^{imφ}(sin θ)^{−1/2} u(θ) の上で D は還元した作用素 ±∂_θ + V、D² は −(−∂_θ² + V² ± V')（`dirac_reduced`・`dirac_sq_reduced`）。
     V・ポテンシャルは既存の `CFT.DiracEigenId`。D は反自己共役なので D² の符号は負。
-/
import CFT.Quantum.MonopoleDiracOperator
import CFT.Quantum.DiracEigenvalueIdentification
import Mathlib.Tactic.DefEqTransformations

namespace CFT.MonopoleDirac -- 部品 3：束・磁束・二乗

open Real Set CFT.FrameDirac

/-! ### 1. 場の強さと磁束 -/

/-- 場の強さ F(∂_θ, ∂_φ) = ∂_θ A_φ − ∂_φ A_θ（1 形式の実際の微分、定義） -/
noncomputable def curl (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ A x (1, 0) (0, 1) - fderiv ℝ A x (0, 1) (1, 0)

/-- 定理（中）：単極子の場の強さは −q sin θ -/
theorem curl_monopole (q : ℝ) (x : ℝ × ℝ) : curl (AdP (monoB q)) x = -(q * sin x.1) := by
  have h1 : HasDerivAt (monoB q) (q * -sin x.1) x.1 := (Real.hasDerivAt_cos x.1).const_mul q
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => monoB q y.1) ((q * -sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    h1.comp_hasFDerivAt x hasFDerivAt_fst
  have h3 : HasFDerivAt (AdP (monoB q))
      (((q * -sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    h2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
  unfold curl
  rw [h3.fderiv]
  show (q * -sin x.1 * (1 : ℝ)) * (1 : ℝ) - (q * -sin x.1 * (0 : ℝ)) * (0 : ℝ) = _
  ring1

/-- 定理（中）：磁束 ∫₀^π∫₀^{2π} F = −4πq、したがって |∫F|/(2π) = 2|q| -/
theorem flux_monopole (q : ℝ) :
    (∫ t in (0 : ℝ)..π, ∫ p in (0 : ℝ)..(2 * π), curl (AdP (monoB q)) (t, p)) = -(4 * π * q) ∧
      |∫ t in (0 : ℝ)..π, ∫ p in (0 : ℝ)..(2 * π), curl (AdP (monoB q)) (t, p)| / (2 * π) = 2 * |q| := by
  have h : (∫ t in (0 : ℝ)..π, ∫ p in (0 : ℝ)..(2 * π), curl (AdP (monoB q)) (t, p)) = -(4 * π * q) := by
    have e : ∀ t : ℝ, (∫ p in (0 : ℝ)..(2 * π), curl (AdP (monoB q)) (t, p)) = (-(2 * π * q)) * sin t := by
      intro t
      rw [intervalIntegral.integral_congr (g := fun _ => -(q * sin t)) fun p _ => curl_monopole q (t, p),
        intervalIntegral.integral_const, smul_eq_mul]
      ring1
    rw [intervalIntegral.integral_congr (g := fun t => (-(2 * π * q)) * sin t) fun t _ => e t,
      intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring1
  refine ⟨h, ?_⟩
  rw [h, abs_neg, abs_mul, abs_of_pos (by linarith [pi_pos] : (0 : ℝ) < 4 * π), div_eq_iff two_pi_pos.ne']
  ring1

/-! ### 2. ゲージ変換と枠の回転 -/

/-- 定理（重）：D_{A − c dφ}(e^{icφ}ψ) = e^{icφ}D_Aψ。仮定：0 < θ < π、ψ は x で微分可能 -/
theorem DA_gauge {b : ℝ → ℝ} (c : ℝ) {ψ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π)
    (h : DifferentiableAt ℝ ψ x) :
    DA (fun t => b t - c) (fun y => em c y.2 • ψ y) x = em c x.2 • DA b ψ x := by
  have hE := snd_comp_hasFDerivAt (em_hasDerivAt c x.2)
  have hd : DifferentiableAt ℝ (fun y : ℝ × ℝ => em c y.2 • ψ y) x := hE.differentiableAt.smul h
  have hc : ∀ i : Fin 2, HasFDerivAt (fun y : ℝ × ℝ => (em c y.2 • ψ y) i)
      (em c x.2 • fderiv ℝ (fun y => ψ y i) x
        + ψ x i • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * (c : ℂ) * em c x.2)) x := by
    intro i
    have hi : HasFDerivAt (fun y => ψ y i) (fderiv ℝ (fun y => ψ y i) x) x :=
      (differentiableAt_pi.1 h i).hasFDerivAt
    exact hE.mul hi
  have ht : ∀ i : Fin 2, fderiv ℝ (fun y : ℝ × ℝ => (em c y.2 • ψ y) i) x (1, 0)
      = em c x.2 * fderiv ℝ (fun y => ψ y i) x (1, 0) := by
    intro i
    rw [(hc i).fderiv]
    show em c x.2 * fderiv ℝ (fun y => ψ y i) x (1, 0) + ψ x i * ((0 : ℝ) • (Complex.I * (c : ℂ) * em c x.2)) = _
    rw [zero_smul, mul_zero, add_zero]
  have hp : ∀ i : Fin 2, fderiv ℝ (fun y : ℝ × ℝ => (em c y.2 • ψ y) i) x (0, 1)
      = em c x.2 * (fderiv ℝ (fun y => ψ y i) x (0, 1) + Complex.I * (c : ℂ) * ψ x i) := by
    intro i
    rw [(hc i).fderiv]
    show em c x.2 * fderiv ℝ (fun y => ψ y i) x (0, 1) + ψ x i * ((1 : ℝ) • (Complex.I * (c : ℂ) * em c x.2)) = _
    rw [one_smul]
    ring1
  obtain ⟨a0, a1⟩ := DA_comp (b := fun t => b t - c) hx hd
  obtain ⟨b0, b1⟩ := DA_comp (b := b) hx h
  rw [ht, hp] at a0 a1
  beta_reduce at a0 a1
  have hb : ((b x.1 - c : ℝ) : ℂ) = ((b x.1 : ℝ) : ℂ) - (c : ℂ) := Complex.ofReal_sub _ _
  have v : ∀ i : Fin 2, (em c x.2 • ψ x) i = em c x.2 * ψ x i := fun _ => rfl
  funext j
  fin_cases j
  · refine a0.trans ?_
    show _ = em c x.2 * DA b ψ x 0
    rw [b0]
    unfold opb
    rw [v 1, hb]
    ring1
  · refine a1.trans ?_
    show _ = em c x.2 * DA b ψ x 1
    rw [b1]
    unfold opb
    rw [v 0, hb]
    ring1

/-- 補題（軽）：北のゲージ q(cos θ − 1) は θ = 0 で、南のゲージ q(cos θ + 1) は θ = π で 0 -/
theorem gauge_regular (q : ℝ) : monoB q 0 - q = 0 ∧ monoB q π - -q = 0 := by
  unfold monoB
  rw [Real.cos_zero, Real.cos_pi]
  constructor <;> ring1

/-- 枠の回転のスピノルへの作用 S = diag(e^{−iφ/2}, e^{iφ/2})（定義） -/
noncomputable def spinRot (p : ℝ) (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![em (-(1 / 2)) p * v 0, em (1 / 2) p * v 1]

/-- 補題（軽）：e^{±iφ} = cos φ ± i sin φ -/
theorem em_cos_sin (p : ℝ) : em 1 p = ((cos p : ℝ) : ℂ) + ((sin p : ℝ) : ℂ) * Complex.I ∧
    em (-1) p = ((cos p : ℝ) : ℂ) - ((sin p : ℝ) : ℂ) * Complex.I := by
  constructor
  · unfold em
    rw [one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · unfold em
    rw [neg_one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring1

/-- 定理（中）：S(γ₁v) = cos φ γ₁Sv + sin φ γ₂Sv、S(γ₂v) = −sin φ γ₁Sv + cos φ γ₂Sv。
    したがって S(γ₁e₁ + γ₂e₂)S⁻¹ = γ₁E₁ + γ₂E₂、E₁ = cos φ e₁ − sin φ e₂、E₂ = sin φ e₁ + cos φ e₂
    （極のまわりで回らない枠） -/
theorem spin_rotation (p : ℝ) (v : Fin 2 → ℂ) :
    spinRot p (gam 0 v) = ((cos p : ℝ) : ℂ) • gam 0 (spinRot p v) + ((sin p : ℝ) : ℂ) • gam 1 (spinRot p v) ∧
      spinRot p (gam 1 v) = (-((sin p : ℝ) : ℂ)) • gam 0 (spinRot p v) + ((cos p : ℝ) : ℂ) • gam 1 (spinRot p v) := by
  obtain ⟨h1, h2⟩ := em_cos_sin p
  have e1 : em (-(1 / 2)) p = (((cos p : ℝ) : ℂ) - ((sin p : ℝ) : ℂ) * Complex.I) * em (1 / 2) p := by
    rw [← h2, ← em_add_left]
    congr 1
    norm_num
  have e2 : em (1 / 2) p = (((cos p : ℝ) : ℂ) + ((sin p : ℝ) : ℂ) * Complex.I) * em (-(1 / 2)) p := by
    rw [← h1, ← em_add_left]
    congr 1
    norm_num
  constructor
  · rw [gam_0, gam_0, gam_1]
    funext j
    fin_cases j
    · show em (-(1 / 2)) p * v 1 = ((cos p : ℝ) : ℂ) * (em (1 / 2) p * v 1)
        + ((sin p : ℝ) : ℂ) * (-Complex.I * (em (1 / 2) p * v 1))
      linear_combination (v 1) * e1
    · show em (1 / 2) p * v 0 = ((cos p : ℝ) : ℂ) * (em (-(1 / 2)) p * v 0)
        + ((sin p : ℝ) : ℂ) * (Complex.I * (em (-(1 / 2)) p * v 0))
      linear_combination (v 0) * e2
  · rw [gam_1, gam_0, gam_1]
    funext j
    fin_cases j
    · show em (-(1 / 2)) p * (-Complex.I * v 1) = -((sin p : ℝ) : ℂ) * (em (1 / 2) p * v 1)
        + ((cos p : ℝ) : ℂ) * (-Complex.I * (em (1 / 2) p * v 1))
      linear_combination (-Complex.I * v 1) * e1 + (((sin p : ℝ) : ℂ) * em (1 / 2) p * v 1) * Complex.I_mul_I
    · show em (1 / 2) p * (Complex.I * v 0) = -((sin p : ℝ) : ℂ) * (em (-(1 / 2)) p * v 0)
        + ((cos p : ℝ) : ℂ) * (Complex.I * (em (-(1 / 2)) p * v 0))
      linear_combination (Complex.I * v 0) * e2 + (((sin p : ℝ) : ℂ) * em (-(1 / 2)) p * v 0) * Complex.I_mul_I

/-! ### 3. 大域的な切断の条件 -/

/-- 極でなめらかなゲージと枠での成分。s = 1 が北、s = −1 が南（定義）：
    e^{isqφ} diag(e^{−isφ/2}, e^{isφ/2}) ψ -/
noncomputable def triv (s q : ℝ) (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ) : Fin 2 → ℂ :=
  ![em (s * (q - 1 / 2)) x.2 * ψ x 0, em (s * (q + 1 / 2)) x.2 * ψ x 1]

/-- 補題（軽）：北の成分は、ゲージ変換 e^{iqφ} と枠の回転 S の合成 -/
theorem triv_north (q : ℝ) (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ) :
    triv 1 q ψ x = em q x.2 • spinRot x.2 (ψ x) := by
  have e1 : em (1 * (q - 1 / 2)) x.2 = em q x.2 * em (-(1 / 2)) x.2 := by
    rw [← em_add_left, one_mul, sub_eq_add_neg]
  have e2 : em (1 * (q + 1 / 2)) x.2 = em q x.2 * em (1 / 2) x.2 := by
    rw [← em_add_left, one_mul]
  unfold triv spinRot
  rw [e1, e2]
  funext j
  fin_cases j
  · exact mul_assoc _ _ _
  · exact mul_assoc _ _ _

/-- 補題（軽）：南の成分は、ゲージ変換 e^{−iqφ} と逆向きの枠の回転 S⁻¹ の合成 -/
theorem triv_south (q : ℝ) (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ) :
    triv (-1) q ψ x = em (-q) x.2 • spinRot (-x.2) (ψ x) := by
  have r : ∀ a : ℝ, em a (-x.2) = em (-a) x.2 := by
    intro a
    unfold em
    rw [mul_neg, neg_mul]
  have e1 : em (-1 * (q - 1 / 2)) x.2 = em (-q) x.2 * em (-(1 / 2)) (-x.2) := by
    rw [r, ← em_add_left]
    congr 1
    ring1
  have e2 : em (-1 * (q + 1 / 2)) x.2 = em (-q) x.2 * em (1 / 2) (-x.2) := by
    rw [r, ← em_add_left]
    congr 1
    ring1
  unfold triv spinRot
  rw [e1, e2]
  funext j
  fin_cases j
  · exact mul_assoc _ _ _
  · exact mul_assoc _ _ _

/-- 補題（中）：α + κ が整数なら、e^{iαφ}z が 2π で戻る ⇔ z は e^{2πiκ} 倍になる -/
theorem em_shift_iff {α κ : ℝ} {k : ℤ} (hk : α + κ = k) (p : ℝ) (z z' : ℂ) :
    em α (p + 2 * π) * z' = em α p * z ↔ z' = em κ (2 * π) * z := by
  have h1 : em α (2 * π) * em κ (2 * π) = 1 := by
    rw [← em_add_left, hk, em_int]
  rw [em_add_right, mul_assoc, mul_right_inj' (em_ne_zero α p)]
  constructor
  · intro h
    linear_combination (em κ (2 * π)) * h - z' * h1
  · intro h
    rw [h]
    linear_combination z * h1

/-- 定理（重）：2q が整数のとき、北（s = 1）でも南（s = −1）でも、極でなめらかな枠とゲージの成分が一価 ⇔
    ψ(θ, φ + 2π) = e^{2πi(q + 1/2)} ψ(θ, φ) -/
theorem triv_single_valued_iff {q s : ℝ} {n : ℤ} (hq : 2 * q = n) (hs : s = 1 ∨ s = -1) (ψ : ℝ × ℝ → Fin 2 → ℂ)
    (t p : ℝ) :
    triv s q ψ (t, p + 2 * π) = triv s q ψ (t, p) ↔ ψ (t, p + 2 * π) = em (q + 1 / 2) (2 * π) • ψ (t, p) := by
  have k0 : ∃ k : ℤ, s * (q - 1 / 2) + (q + 1 / 2) = k := by
    rcases hs with rfl | rfl
    · refine ⟨n, ?_⟩
      linarith
    · refine ⟨1, ?_⟩
      push_cast
      ring1
  have k1 : ∃ k : ℤ, s * (q + 1 / 2) + (q + 1 / 2) = k := by
    rcases hs with rfl | rfl
    · refine ⟨n + 1, ?_⟩
      push_cast
      linarith
    · refine ⟨0, ?_⟩
      push_cast
      ring1
  obtain ⟨k0, h0⟩ := k0
  obtain ⟨k1, h1⟩ := k1
  have a0 := em_shift_iff h0 p (ψ (t, p) 0) (ψ (t, p + 2 * π) 0)
  have a1 := em_shift_iff h1 p (ψ (t, p) 1) (ψ (t, p + 2 * π) 1)
  constructor
  · intro h
    funext j
    fin_cases j
    · exact a0.1 (congrFun h 0)
    · exact a1.1 (congrFun h 1)
  · intro h
    funext j
    fin_cases j
    · exact a0.2 (congrFun h 0)
    · exact a1.2 (congrFun h 1)

/-- 定理（中）：北と南の移行関数 e^{2iqφ} が一価 ⇔ 2q は整数（Dirac の量子化条件） -/
theorem transition_single_valued_iff (q : ℝ) : em (2 * q) (2 * π) = 1 ↔ ∃ n : ℤ, 2 * q = n := em_eq_one_iff (2 * q)

/-- 定理（中）：e^{imφ} が切断の条件をみたす ⇔ m ∈ q + 1/2 + ℤ（磁気量子数の量子化） -/
theorem m_quantized (q m : ℝ) :
    (∀ p, em m (p + 2 * π) = em (q + 1 / 2) (2 * π) * em m p) ↔ ∃ k : ℤ, m = q + 1 / 2 + k := by
  have key : em (m - (q + 1 / 2)) (2 * π) * em (q + 1 / 2) (2 * π) = em m (2 * π) := by
    rw [← em_add_left, sub_add_cancel]
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add, em_zero_right, mul_one, ← key] at h0
    have h1 : em (m - (q + 1 / 2)) (2 * π) = 1 := by
      refine mul_right_cancel₀ (em_ne_zero (q + 1 / 2) (2 * π)) ?_
      rw [h0, one_mul]
    obtain ⟨k, hk⟩ := (em_eq_one_iff _).1 h1
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩ p
    have h1 : em (m - (q + 1 / 2)) (2 * π) = 1 := (em_eq_one_iff _).2 ⟨k, by linarith⟩
    rw [h1, one_mul] at key
    rw [em_add_right, ← key, mul_comm]

/-! ### 4. 還元した作用素と二乗 -/

/-- e^{imφ}(sin θ)^{−1/2}(u₁(θ), u₂(θ))（定義） -/
noncomputable def red (m : ℝ) (u : Fin 2 → ℝ → ℂ) (y : ℝ × ℝ) : Fin 2 → ℂ :=
  fun i => em m y.2 * (((prof 0 0 y.1 : ℝ) : ℂ) * u i y.1)

/-- 還元した方程式の係数 V = (m + q cos θ)/sin θ（複素数として、定義。既存の `monopoleV`） -/
noncomputable def cV (m q t : ℝ) : ℂ := ((CFT.DiracEigenId.monopoleV m q t : ℝ) : ℂ)

/-- 補題（軽）：V = (m + q cos θ)·(1/sin θ) -/
theorem cV_eq (m q t : ℝ) : cV m q t = ((m : ℂ) + (q : ℂ) * cC t) * iS t := by
  unfold cV CFT.DiracEigenId.monopoleV cC iS
  push_cast
  ring1

/-- 定理（重）：D[e^{imφ}(sin θ)^{−1/2}(u₁, u₂)] = e^{imφ}(sin θ)^{−1/2}((∂_θ + V)u₂, (∂_θ − V)u₁)。
    仮定：0 < θ < π、u は θ で微分可能（微分の値が d） -/
theorem dirac_reduced {m q : ℝ} {u : Fin 2 → ℝ → ℂ} {d : Fin 2 → ℂ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π)
    (hu : ∀ i, HasDerivAt (u i) (d i) x.1) :
    diracMonopole q (red m u) x 0
        = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) * (d 1 + cV m q x.1 * u 1 x.1)) ∧
      diracMonopole q (red m u) x 1
        = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) * (d 0 - cV m q x.1 * u 0 x.1)) := by
  have hc := fun i => sep_hasFDerivAt m ((prof_hasDerivAt 0 0 hx).mul (hu i))
  have hd : DifferentiableAt ℝ (red m u) x := differentiableAt_pi.2 fun i => (hc i).differentiableAt
  have ft : ∀ i, fderiv ℝ (fun y => red m u y i) x (1, 0) = em m x.2 *
      ((((0 : ℝ) : ℂ) + (((0 : ℝ) : ℂ) - 1 / 2) * cC x.1) * iS x.1 * ((prof 0 0 x.1 : ℝ) : ℂ) * u i x.1
        + ((prof 0 0 x.1 : ℝ) : ℂ) * d i) := by
    intro i
    have e : fderiv ℝ (fun y => red m u y i) x = _ := (hc i).fderiv
    rw [e, sepL_fst]
  have fp : ∀ i, fderiv ℝ (fun y => red m u y i) x (0, 1)
      = Complex.I * (m : ℂ) * (em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) * u i x.1)) := by
    intro i
    have e : fderiv ℝ (fun y => red m u y i) x = _ := (hc i).fderiv
    rw [e, sepL_snd]
  obtain ⟨a0, a1⟩ := DA_comp (b := monoB q) hx hd
  have hb : ((monoB q x.1 : ℝ) : ℂ) = (q : ℂ) * cC x.1 := Complex.ofReal_mul _ _
  have s0 : ((sgn 0 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have s1 : ((sgn 1 : ℝ) : ℂ) = -1 := by
    show (((-1 : ℝ)) : ℂ) = -1
    rw [Complex.ofReal_neg, Complex.ofReal_one]
  have v : ∀ i, red m u x i = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) * u i x.1) := fun _ => rfl
  unfold opb at a0 a1
  rw [ft, fp, v, hb, s1, Complex.ofReal_zero] at a0
  rw [ft, fp, v, hb, s0, Complex.ofReal_zero] at a1
  rw [cV_eq]
  constructor
  · refine a0.trans ?_
    linear_combination (-(em m x.2 * ((prof 0 0 x.1 : ℝ) : ℂ) * iS x.1 * ((m : ℂ) + (q : ℂ) * cC x.1) * u 1 x.1)) *
      Complex.I_mul_I
  · refine a1.trans ?_
    linear_combination (em m x.2 * ((prof 0 0 x.1 : ℝ) : ℂ) * iS x.1 * ((m : ℂ) + (q : ℂ) * cC x.1) * u 0 x.1) *
      Complex.I_mul_I

/-- 定理（重）：D²[e^{imφ}(sin θ)^{−1/2}(u₁, u₂)] の成分は e^{imφ}(sin θ)^{−1/2}(u₁'' − (V² + V')u₁, u₂'' − (V² − V')u₂)。
    すなわち −D² は還元した二階の作用素 −∂² + V² ± V'（`monopolePotentialPlus`・`monopolePotentialMinus`）。
    仮定：0 < θ < π、u は (0, π) で微分可能（u' = d）、d は θ で微分可能（値 e） -/
theorem dirac_sq_reduced {m q : ℝ} {u d : Fin 2 → ℝ → ℂ} {e : Fin 2 → ℂ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π)
    (hu : ∀ i, ∀ t ∈ Ioo 0 π, HasDerivAt (u i) (d i t) t) (hd : ∀ i, HasDerivAt (d i) (e i) x.1) :
    diracMonopole q (diracMonopole q (red m u)) x 0 = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) *
        (e 0 - ((CFT.DiracEigenId.monopolePotentialPlus m q x.1 : ℝ) : ℂ) * u 0 x.1)) ∧
      diracMonopole q (diracMonopole q (red m u)) x 1 = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) *
        (e 1 - ((CFT.DiracEigenId.monopolePotentialMinus m q x.1 : ℝ) : ℂ) * u 1 x.1)) := by
  have hw : diracMonopole q (red m u) =ᶠ[nhds x]
      red m ![fun t => d 1 t + cV m q t * u 1 t, fun t => d 0 t - cV m q t * u 0 t] := by
    filter_upwards [strip_nhds hx] with y hy
    obtain ⟨r0, r1⟩ := dirac_reduced (m := m) (q := q) (u := u) (d := fun i => d i y.1) hy fun i => hu i y.1 hy
    funext j
    fin_cases j
    · exact r0
    · exact r1
  have hV : HasDerivAt (cV m q) ((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) x.1 :=
    (CFT.DiracEigenId.monopoleV_hasDerivAt m q x.1 hx.1 hx.2).ofReal_comp
  have hu0 := hu 0 x.1 hx
  have hu1 := hu 1 x.1 hx
  have h0 : HasDerivAt (fun t => d 1 t + cV m q t * u 1 t)
      (e 1 + (((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) * u 1 x.1 + cV m q x.1 * d 1 x.1)) x.1 :=
    (hd 1).add (hV.mul hu1)
  have h1 : HasDerivAt (fun t => d 0 t - cV m q t * u 0 t)
      (e 0 - (((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) * u 0 x.1 + cV m q x.1 * d 0 x.1)) x.1 :=
    (hd 0).sub (hV.mul hu0)
  have hall : ∀ i : Fin 2, HasDerivAt
      ((![fun t => d 1 t + cV m q t * u 1 t, fun t => d 0 t - cV m q t * u 0 t] : Fin 2 → ℝ → ℂ) i)
      ((![e 1 + (((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) * u 1 x.1 + cV m q x.1 * d 1 x.1),
        e 0 - (((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) * u 0 x.1 + cV m q x.1 * d 0 x.1)] : Fin 2 → ℂ) i) x.1 := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨r0, r1⟩ := dirac_reduced (q := q) (m := m) hx hall
  have hD : diracMonopole q (diracMonopole q (red m u)) x = diracMonopole q
      (red m ![fun t => d 1 t + cV m q t * u 1 t, fun t => d 0 t - cV m q t * u 0 t]) x := DA_congr hw
  have p1 : ((CFT.DiracEigenId.monopolePotentialPlus m q x.1 : ℝ) : ℂ)
      = cV m q x.1 ^ 2 + ((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) := by
    unfold cV
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add]
    refine congrArg Complex.ofReal ?_
    unfold CFT.DiracEigenId.monopolePotentialPlus
    ring1
  have p2 : ((CFT.DiracEigenId.monopolePotentialMinus m q x.1 : ℝ) : ℂ)
      = cV m q x.1 ^ 2 - ((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) := by
    unfold cV
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub]
    refine congrArg Complex.ofReal ?_
    unfold CFT.DiracEigenId.monopolePotentialMinus
    ring1
  rw [hD, p1, p2]
  constructor
  · refine r0.trans ?_
    show em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) *
      ((e 0 - (((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) * u 0 x.1 + cV m q x.1 * d 0 x.1))
        + cV m q x.1 * (d 0 x.1 - cV m q x.1 * u 0 x.1))) = _
    ring1
  · refine r1.trans ?_
    show em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) *
      ((e 1 + (((-(q + m * cos x.1) / sin x.1 ^ 2 : ℝ) : ℂ) * u 1 x.1 + cV m q x.1 * d 1 x.1))
        - cV m q x.1 * (d 1 x.1 + cV m q x.1 * u 1 x.1))) = _
    ring1

end CFT.MonopoleDirac
