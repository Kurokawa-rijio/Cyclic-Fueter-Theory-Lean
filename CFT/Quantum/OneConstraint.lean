/-
  XV.13 の部品（C1）：帽子と首を、同じ一つの拘束から出す。

  場 X = r²/2、ρ = lnΛ + ½ln r、W の拘束
    HF = −Ẋρ̇ − X′ρ′ + X″ + ℓ²Ẇ² + ℓ²W′² + U、  PF = −ρ̇X′ − Ẋρ′ + Ẋ′ + 2ℓ²ẆW′
  （`FreeField` の ΛH, H_x に P_ρ = −Ẋ, P_X = −ρ̇, P_W = 2ℓ²Ẇ を入れたもの）について次を示す。

  古典：
  * 首 X = ℓ²/2, e^ρ = ℓ^{3/2} sech t, W = 0 は、すべての点で HF = PF = 0（`neck_background`）。
  * 帽子 Λ = a(t), r = a sin x, W = cos x では、HF = (3/2)sin²x(ℓ² − a² − ȧ²)、PF = 0（`cap_reduction`）。
    a = ℓcos t なら、すべての点で 0（`cap_background`）。
  量子：同じ拘束を、首では (ρ, X) と W の有限個のモード、帽子では a と W の有限個のモードに制限して P → −iħ∂ とする。
  * S = ±(r − ℓ)√(ℓ³/r − Λ²) は Hamilton–Jacobi 方程式をみたし、首 r = ℓ でも滑らか（`hj`）。
  * Ψ = e^{iS/ħ} f⁻¹ ΠΨ_i（Ψ_i は `NeckGauss` の Gauss 状態、f = ∂_X S|_{r=ℓ}）は、首の線 r = ℓ の上で、
    量子の拘束を ħ について余りなしでみたす（`neck_exact`）。
  * 帽子では、Ψ = ψ(a)G(q) に対して拘束がちょうど分かれ、G は `CapModes` の Gauss 状態（`cap_exact`）。

  範囲：U は W の揺れの 2 次まで（`U_expand` の 4 次の項を落とす）。重力の揺れは、残した変数のほかは止める。
  `neck_exact` は線 r = ℓ の上だけの等式で、r ≠ ℓ では成り立たない。帽子と首の状態を一つの波動関数としてつなぐことは示していない。
-/
import CFT.Quantum.NeckGauss
import CFT.Quantum.CapModes
import CFT.Quantum.FreeFieldForm
import Mathlib.Analysis.SpecialFunctions.Arsinh

set_option maxHeartbeats 1000000

namespace CFT.OneC

open Filter Topology CFT.FreeField

/-! ### 古典の拘束 -/

/-- 拘束 ΛH（定義） -/
noncomputable def HF (l : ℝ) (X ρ W : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(deriv (fun s => X s x) t * deriv (fun s => ρ s x) t) - deriv (X t) x * deriv (ρ t) x + deriv (deriv (X t)) x
    + l ^ 2 * deriv (fun s => W s x) t ^ 2 + l ^ 2 * deriv (W t) x ^ 2 + Upot l (ρ t x) (X t x) (W t x)

/-- 拘束 H_x（定義） -/
noncomputable def PF (l : ℝ) (X ρ W : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(deriv (fun s => ρ s x) t * deriv (X t) x) - deriv (fun s => X s x) t * deriv (ρ t) x
    + deriv (fun y => deriv (fun s => X s y) t) x + 2 * l ^ 2 * deriv (fun s => W s x) t * deriv (W t) x

/-- 首の上では U の W によらない部分は 0 -/
theorem U_neck {l : ℝ} (hl : 0 < l) (ρ : ℝ) : Upot l ρ (l ^ 2 / 2) 0 = 0 := by
  unfold Upot
  have : l ≠ 0 := hl.ne'
  have e : -(1 / 2 : ℝ) + l ^ 2 * (1 - 0 ^ 2) ^ 2 / (4 * (l ^ 2 / 2)) = 0 := by
    field_simp
    ring
  rw [e, mul_zero]

theorem neck_background {l : ℝ} (hl : 0 < l) (t x : ℝ) :
    HF l (fun _ _ => l ^ 2 / 2) (fun t _ => 3 / 2 * Real.log l - Real.log (Real.cosh t)) (fun _ _ => 0) t x = 0 ∧
    PF l (fun _ _ => l ^ 2 / 2) (fun t _ => 3 / 2 * Real.log l - Real.log (Real.cosh t)) (fun _ _ => 0) t x = 0 := by
  unfold HF PF
  simp only [deriv_const, deriv_const', U_neck hl]
  constructor <;> ring

/-- 帽子の形の変数（定義） -/
noncomputable def cX (a : ℝ → ℝ) (t x : ℝ) : ℝ := (a t * Real.sin x) ^ 2 / 2
noncomputable def cR (a : ℝ → ℝ) (t x : ℝ) : ℝ := Real.log (a t) + Real.log (a t * Real.sin x) / 2

theorem cap_reduction {l : ℝ} {a : ℝ → ℝ} {a1 t x : ℝ} (ha : HasDerivAt a a1 t) (h0 : 0 < a t) (hx : x ∈ Set.Ioo 0 Real.pi) :
    HF l (cX a) (cR a) (fun _ x => Real.cos x) t x = 3 / 2 * Real.sin x ^ 2 * (l ^ 2 - a t ^ 2 - a1 ^ 2) ∧
    PF l (cX a) (cR a) (fun _ x => Real.cos x) t x = 0 := by
  have hs := Real.sin_pos_of_mem_Ioo hx
  have hsc := Real.sin_sq_add_cos_sq x
  have has : 0 < a t * Real.sin x := mul_pos h0 hs
  have dXt : ∀ y, HasDerivAt (fun s => cX a s y) (a t * a1 * Real.sin y ^ 2) t := fun y => by
    have := ((ha.mul_const (Real.sin y)).pow 2).div_const 2
    refine this.congr_deriv ?_
    push_cast
    ring
  have dRt : HasDerivAt (fun s => cR a s x) (3 / 2 * (a1 / a t)) t := by
    refine ((ha.log h0.ne').add (((ha.mul_const (Real.sin x)).log has.ne').div_const 2)).congr_deriv ?_
    field_simp
    ring
  have dXx : ∀ y, HasDerivAt (cX a t) (a t ^ 2 * (Real.sin y * Real.cos y)) y := fun y => by
    have := (((Real.hasDerivAt_sin y).const_mul (a t)).pow 2).div_const 2
    refine this.congr_deriv ?_
    push_cast
    ring
  have dRx : HasDerivAt (cR a t) (Real.cos x / Real.sin x / 2) x := by
    refine ((((Real.hasDerivAt_sin x).const_mul (a t)).log has.ne').div_const 2).const_add (Real.log (a t)) |>.congr_deriv ?_
    field_simp
    ring
  have dXxx : HasDerivAt (deriv (cX a t)) (a t ^ 2 * (Real.cos x ^ 2 - Real.sin x ^ 2)) x := by
    have e : deriv (cX a t) = fun y => a t ^ 2 * (Real.sin y * Real.cos y) := funext fun y => (dXx y).deriv
    rw [e]
    refine (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).const_mul (a t ^ 2)).congr_deriv ?_
    ring
  have dXtx : HasDerivAt (fun y => deriv (fun s => cX a s y) t) (a t * a1 * (2 * Real.sin x * Real.cos x)) x := by
    have e : (fun y => deriv (fun s => cX a s y) t) = fun y => a t * a1 * Real.sin y ^ 2 := funext fun y => (dXt y).deriv
    rw [e]
    refine (((Real.hasDerivAt_sin x).pow 2).const_mul (a t * a1)).congr_deriv ?_
    push_cast
    ring
  have dWx : HasDerivAt (fun y => Real.cos y) (-Real.sin x) x := Real.hasDerivAt_cos x
  have hU : Upot l (cR a t x) (cX a t x) (Real.cos x) = -(a t ^ 2 / 2) + l ^ 2 * Real.sin x ^ 2 / 2 := by
    have e1 : Real.exp (2 * cR a t x) = a t ^ 2 * (a t * Real.sin x) := by
      unfold cR; exact exp_rho h0 has
    have e2 : √(2 * cX a t x) = a t * Real.sin x := by
      unfold cX
      rw [show 2 * ((a t * Real.sin x) ^ 2 / 2) = (a t * Real.sin x) ^ 2 by ring, Real.sqrt_sq has.le]
    have e3 : (1 - Real.cos x ^ 2) = Real.sin x ^ 2 := by linarith
    unfold Upot
    rw [e1, e2, e3]
    unfold cX
    have := hs.ne'
    have := h0.ne'
    field_simp
    ring
  unfold HF PF
  rw [(dXt x).deriv, dRt.deriv, (dXx x).deriv, dRx.deriv, dXxx.deriv, dXtx.deriv]
  simp only [deriv_const]
  rw [dWx.deriv, hU]
  have := hs.ne'
  have := h0.ne'
  constructor
  · field_simp
    linear_combination (16 * a t ^ 3 * Real.sin x) * hsc
  · field_simp
    ring

theorem cap_background {l : ℝ} (hl : 0 < l) {t x : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hx : x ∈ Set.Ioo 0 Real.pi) :
    HF l (cX fun t => l * Real.cos t) (cR fun t => l * Real.cos t) (fun _ x => Real.cos x) t x = 0 ∧
    PF l (cX fun t => l * Real.cos t) (cR fun t => l * Real.cos t) (fun _ x => Real.cos x) t x = 0 := by
  have ha : HasDerivAt (fun t => l * Real.cos t) (l * -Real.sin t) t := (Real.hasDerivAt_cos t).const_mul l
  have h := cap_reduction (l := l) ha (mul_pos hl (Real.cos_pos_of_mem_Ioo ht)) hx
  refine ⟨?_, h.2⟩
  rw [h.1]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (-(3 / 2) * Real.sin x ^ 2 * l ^ 2) * this

/-! ### U の W についての展開 -/

/-- W の揺れの 2 次の係数（定義）。φ = √2ℓW -/
noncomputable def V2 (ρ X : ℝ) : ℝ := -(Real.exp (2 * ρ) / (√(2 * X) * (2 * X)))

theorem U_expand {l : ℝ} (hl : l ≠ 0) (ρ φ : ℝ) {X : ℝ} (hX : 0 < X) : Upot l ρ X (φ / (√2 * l))
    = Upot l ρ X 0 + V2 ρ X * φ ^ 2 / 2 + Real.exp (2 * ρ) / √(2 * X) * (φ ^ 4 / (16 * l ^ 2 * X)) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √(2 * X) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hW : (φ / (√2 * l)) ^ 2 = φ ^ 2 / (2 * l ^ 2) := by rw [div_pow, mul_pow, h2]
  unfold Upot V2
  rw [hW]
  generalize √(2 * X) = s at *
  field_simp
  ring

/-! ### 首を通る Hamilton–Jacobi の解 -/

/-- S = σ√(ℓ³ − e^{2ρ})·(r − ℓ)/√r、r = √(2X)（定義）。Λ²r = e^{2ρ} なので σ(r − ℓ)√(ℓ³/r − Λ²) に等しい -/
noncomputable def pX (l X : ℝ) : ℝ := (√(2 * X) - l) * (√(√(2 * X)))⁻¹
noncomputable def Sn (σ l ρ X : ℝ) : ℝ := σ * √(l ^ 3 - Real.exp (2 * ρ)) * pX l X

theorem pX_d (l : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (pX l) ((√(2 * X) + l) / (2 * √(2 * X) ^ 2 * √(√(2 * X)))) X := by
  have hr : 0 < √(2 * X) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < √(√(2 * X)) := Real.sqrt_pos.mpr hr
  have d1 : HasDerivAt (fun X => √(2 * X)) (1 / √(2 * X)) X := by
    refine (((hasDerivAt_id' X).const_mul 2).sqrt (by positivity)).congr_deriv ?_
    field_simp
  have d2 := (d1.sqrt hr.ne').inv hs.ne'
  refine ((d1.sub_const l).mul d2).congr_deriv ?_
  have h2 : √(√(2 * X)) ^ 2 = √(2 * X) := Real.sq_sqrt hr.le
  generalize √(√(2 * X)) = s at *
  rw [← h2]
  have := hs.ne'
  field_simp
  ring

theorem gS_d {l ρ : ℝ} (h : Real.exp (2 * ρ) < l ^ 3) :
    HasDerivAt (fun ρ => √(l ^ 3 - Real.exp (2 * ρ))) (-(Real.exp (2 * ρ) / √(l ^ 3 - Real.exp (2 * ρ)))) ρ := by
  have hp : 0 < l ^ 3 - Real.exp (2 * ρ) := by linarith
  have := ((((hasDerivAt_id' ρ).const_mul 2).exp).const_sub (l ^ 3)).sqrt hp.ne'
  refine this.congr_deriv ?_
  have := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  ring

/-- S は Hamilton–Jacobi 方程式 −S_ρS_X + U = 0 をみたす -/
theorem hj {σ l ρ X : ℝ} (hσ : σ * σ = 1) (h : Real.exp (2 * ρ) < l ^ 3) (hX : 0 < X) : ∃ Sρ SX : ℝ,
    HasDerivAt (fun ρ => Sn σ l ρ X) Sρ ρ ∧ HasDerivAt (fun X => Sn σ l ρ X) SX X ∧ -(Sρ * SX) + Upot l ρ X 0 = 0 := by
  refine ⟨_, _, ((gS_d h).const_mul σ).mul_const (pX l X), (pX_d l hX).const_mul (σ * √(l ^ 3 - Real.exp (2 * ρ))), ?_⟩
  have hg : √(l ^ 3 - Real.exp (2 * ρ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr : 0 < √(2 * X) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < √(√(2 * X)) := Real.sqrt_pos.mpr hr
  have h2 : √(√(2 * X)) ^ 2 = √(2 * X) := Real.sq_sqrt hr.le
  have h3 : X = √(2 * X) ^ 2 / 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have eU : Upot l ρ X 0 = Real.exp (2 * ρ) / √(2 * X) * (-(1 / 2) + l ^ 2 / (2 * √(2 * X) ^ 2)) := by
    unfold Upot
    have : 4 * X = 2 * √(2 * X) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [this]
    ring
  rw [eU]
  unfold pX
  generalize √(l ^ 3 - Real.exp (2 * ρ)) = g at *
  generalize √(√(2 * X)) = s at *
  rw [← h2]
  have := hs.ne'
  have e : -(σ * -(Real.exp (2 * ρ) / g) * ((s ^ 2 - l) * s⁻¹) * (σ * g * ((s ^ 2 + l) / (2 * (s ^ 2) ^ 2 * s))))
      = (σ * σ) * (Real.exp (2 * ρ) * (s ^ 2 - l) * (s ^ 2 + l) / (2 * s ^ 6)) := by
    field_simp
    ring
  rw [e, hσ]
  field_simp
  ring

/-! ### 首の線の上での量子の拘束 -/

/-- 量子の拘束（定義）：(ρ, X) と、W の N 個のモード q（波数 k_i） -/
noncomputable def WDW {N : ℕ} (hb l : ℝ) (k : Fin N → ℝ) (Ψ : ℝ → ℝ → (Fin N → ℝ) → ℂ) (ρ X : ℝ) (q : Fin N → ℝ) : ℂ :=
  hb ^ 2 * deriv (fun ρ' => deriv (fun X' => Ψ ρ' X' q) X) ρ + (Upot l ρ X 0 : ℂ) * Ψ ρ X q
    + ∑ i, (-(hb ^ 2 / 2) * deriv (deriv fun s => Ψ ρ X (Function.update q i s)) (q i)
      + ((k i ^ 2 + V2 ρ X : ℝ) : ℂ) * (q i : ℂ) ^ 2 / 2 * Ψ ρ X q)

/-- 首の時刻 η と f = ∂_X S（r = ℓ）（定義） -/
noncomputable def yy (l ρ : ℝ) : ℝ := √(l ^ 3 * Real.exp (-(2 * ρ)) - 1)
noncomputable def et (σ l ρ : ℝ) : ℝ := σ * Real.arsinh (yy l ρ)
noncomputable def ff (σ l ρ : ℝ) : ℝ := σ * √(l ^ 3 - Real.exp (2 * ρ)) * ((l + l) / (2 * l ^ 2 * √l))

theorem yy_pos {l ρ : ℝ} (h : Real.exp (2 * ρ) < l ^ 3) : 0 < l ^ 3 * Real.exp (-(2 * ρ)) - 1 := by
  have h1 := Real.exp_pos (-(2 * ρ))
  have h2 : Real.exp (2 * ρ) * Real.exp (-(2 * ρ)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_lt_mul_of_pos_right h h1]

/-- cosh η = ℓ^{3/2}e^{−ρ}：sech²η = e^{2ρ}/ℓ³ -/
theorem sech_et {σ l ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) (h : Real.exp (2 * ρ) < l ^ 3) :
    1 / Real.cosh (et σ l ρ) ^ 2 = Real.exp (2 * ρ) / l ^ 3 := by
  have hc : Real.cosh (et σ l ρ) = Real.cosh (Real.arsinh (yy l ρ)) := by
    unfold et
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cosh_neg]
  rw [hc, Real.cosh_sq, Real.sinh_arsinh]
  unfold yy
  rw [Real.sq_sqrt (yy_pos h).le, sub_add_cancel, Real.exp_neg]
  have := Real.exp_pos (2 * ρ)
  field_simp

theorem et_d {σ l ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) (h : Real.exp (2 * ρ) < l ^ 3) :
    ff σ l ρ ≠ 0 ∧ HasDerivAt (et σ l) (-(1 / ff σ l ρ)) ρ := by
  have hp := yy_pos h
  have hy : 0 < yy l ρ := Real.sqrt_pos.mpr hp
  have hs : 0 < √l := Real.sqrt_pos.mpr hl
  have hs2 : √l ^ 2 = l := Real.sq_sqrt hl.le
  have hE := Real.exp_pos ρ
  have e2 : Real.exp (2 * ρ) = Real.exp ρ ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e3 : Real.exp (-(2 * ρ)) = (Real.exp ρ ^ 2)⁻¹ := by rw [Real.exp_neg, e2]
  have hy2 : yy l ρ ^ 2 = l ^ 3 * Real.exp (-(2 * ρ)) - 1 := Real.sq_sqrt hp.le
  have eg : √(l ^ 3 - Real.exp (2 * ρ)) = Real.exp ρ * yy l ρ := by
    rw [show l ^ 3 - Real.exp (2 * ρ) = (Real.exp ρ * yy l ρ) ^ 2 by
      rw [mul_pow, hy2, e3, e2]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have ec : √(1 + yy l ρ ^ 2) = √l ^ 3 / Real.exp ρ := by
    rw [show 1 + yy l ρ ^ 2 = (√l ^ 3 / Real.exp ρ) ^ 2 by
      rw [hy2, e3, div_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, hs2]
      field_simp]
    exact Real.sqrt_sq (by positivity)
  have ef : ff σ l ρ = σ * (Real.exp ρ * yy l ρ / √l ^ 3) := by
    unfold ff
    rw [eg]
    have : (l + l) / (2 * l ^ 2 * √l) = 1 / √l ^ 3 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2 * l * √l) * hs2
    rw [this]
    ring
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hf : ff σ l ρ ≠ 0 := by
    rw [ef]
    exact mul_ne_zero hσ0 (by positivity)
  refine ⟨hf, ?_⟩
  have d1 : HasDerivAt (yy l) (-(l ^ 3 * Real.exp (-(2 * ρ)) / yy l ρ)) ρ := by
    have h1 := ((((((hasDerivAt_id' ρ).const_mul 2).neg).exp).const_mul (l ^ 3)).sub_const 1).sqrt hp.ne'
    refine h1.congr_deriv ?_
    show _ = -(l ^ 3 * Real.exp (-(2 * ρ)) / √(l ^ 3 * Real.exp (-(2 * ρ)) - 1))
    have : √(l ^ 3 * Real.exp (-(2 * ρ)) - 1) ≠ 0 := hy.ne'
    field_simp
    ring
  refine (d1.arsinh.const_mul σ).congr_deriv ?_
  rw [ec, ef, e3, smul_eq_mul]
  have h6 : l ^ 3 = √l ^ 6 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, hs2]
  rw [h6]
  have := hs.ne'
  have := hy.ne'
  have := hE.ne'
  rcases hσ with rfl | rfl <;> · field_simp; ring

/-- 首の状態（定義）：Ψ = e^{iS/ħ} f⁻¹ Π_i Ψ_i(η, q_i) -/
noncomputable def Psn {N : ℕ} (hb σ l : ℝ) (w w1 : Fin N → ℝ → ℂ) (ρ X : ℝ) (q : Fin N → ℝ) : ℂ :=
  Complex.exp (Complex.I * Sn σ l ρ X / hb) * ((1 / ff σ l ρ : ℝ) : ℂ) * ∏ i, NeckG.Psi hb (w i) (w1 i) (et σ l ρ) (q i)

theorem Sn_zero {σ l ρ : ℝ} (hl : 0 < l) : Sn σ l ρ (l ^ 2 / 2) = 0 := by
  unfold Sn pX
  rw [show 2 * (l ^ 2 / 2) = l ^ 2 by ring, Real.sqrt_sq hl.le, sub_self, zero_mul, mul_zero]

theorem Sn_X {σ l ρ : ℝ} (hl : 0 < l) : HasDerivAt (fun X => Sn σ l ρ X) (ff σ l ρ) (l ^ 2 / 2) := by
  have h := (pX_d l (X := l ^ 2 / 2) (by positivity)).const_mul (σ * √(l ^ 3 - Real.exp (2 * ρ)))
  rw [show 2 * (l ^ 2 / 2) = l ^ 2 by ring, Real.sqrt_sq hl.le] at h
  exact h

/-- XV.13 の部品（C1）：首の線 r = ℓ の上で、量子の拘束は ħ について余りなしで成り立つ -/
theorem neck_exact {N : ℕ} {hb σ l : ℝ} (hh : hb ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) (k : Fin N → ℝ)
    {w w1 : Fin N → ℝ → ℂ} (h0 : ∀ i η, w i η ≠ 0) (h1 : ∀ i η, HasDerivAt (w i) (w1 i η) η)
    (h2 : ∀ i η, HasDerivAt (w1 i) (-((k i ^ 2 - 1 / Real.cosh η ^ 2 : ℝ) : ℂ) * w i η) η)
    {ρ : ℝ} (hρ : Real.exp (2 * ρ) < l ^ 3) (q : Fin N → ℝ) :
    WDW hb l k (Psn hb σ l w w1) ρ (l ^ 2 / 2) q = 0 := by
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  obtain ⟨hf, hη⟩ := et_d hσ hl hρ
  have hfc : (ff σ l ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have G := fun i => NeckG.gauss_solves hh (Ω2 := fun η => k i ^ 2 - 1 / Real.cosh η ^ 2) (h0 i) (h1 i) (h2 i) (et σ l ρ) (q i)
  choose Pη Pq Pqq g1 g2 _ g4 g5 using G
  -- 線の上での X 微分
  have dX : ∀ ρ', Real.exp (2 * ρ') < l ^ 3 → deriv (fun X' => Psn hb σ l w w1 ρ' X' q) (l ^ 2 / 2)
      = Complex.I / hb * ∏ i, NeckG.Psi hb (w i) (w1 i) (et σ l ρ') (q i) := fun ρ' h' => by
    have hf' : (ff σ l ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (et_d hσ hl h').1
    have d := (((((Sn_X (σ := σ) (ρ := ρ') hl).ofReal_comp).const_mul Complex.I).div_const (hb : ℂ)).cexp.mul_const
      ((1 / ff σ l ρ' : ℝ) : ℂ)).mul_const (∏ i, NeckG.Psi hb (w i) (w1 i) (et σ l ρ') (q i))
    have e := d.deriv
    rw [Sn_zero hl] at e
    refine Eq.trans e ?_
    rw [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
    push_cast
    field_simp
    ring
  have op : ∀ᶠ ρ' in 𝓝 ρ, Real.exp (2 * ρ') < l ^ 3 :=
    (by fun_prop : Continuous fun ρ' : ℝ => Real.exp (2 * ρ')).continuousAt.eventually_lt continuousAt_const hρ
  have dP : HasDerivAt (fun ρ' => Complex.I / hb * ∏ i, NeckG.Psi hb (w i) (w1 i) (et σ l ρ') (q i))
      (Complex.I / hb * ((-(1 / ff σ l ρ) : ℝ) • ∑ i, (∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j)) • Pη i)) ρ := by
    have h3 := HasDerivAt.finset_prod (u := Finset.univ) (f := fun i s => NeckG.Psi hb (w i) (w1 i) s (q i)) (fun i _ => g1 i)
    exact (h3.scomp ρ hη).const_mul _
  have T1 : deriv (fun ρ' => deriv (fun X' => Psn hb σ l w w1 ρ' X' q) (l ^ 2 / 2)) ρ
      = Complex.I / hb * ((-(1 / ff σ l ρ) : ℝ) • ∑ i, (∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j)) • Pη i) := by
    rw [Filter.EventuallyEq.deriv_eq (op.mono fun ρ' h' => dX ρ' h')]
    exact dP.deriv
  have val : ∀ q' : Fin N → ℝ, Psn hb σ l w w1 ρ (l ^ 2 / 2) q'
      = ((1 / ff σ l ρ : ℝ) : ℂ) * ∏ i, NeckG.Psi hb (w i) (w1 i) (et σ l ρ) (q' i) := fun q' => by
    unfold Psn
    rw [Sn_zero hl, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
  have T2 : ∀ i, deriv (deriv fun s => Psn hb σ l w w1 ρ (l ^ 2 / 2) (Function.update q i s)) (q i)
      = ((1 / ff σ l ρ : ℝ) : ℂ) * (∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j)) * Pqq i := fun i => by
    have e : (fun s => Psn hb σ l w w1 ρ (l ^ 2 / 2) (Function.update q i s))
        = fun s => ((1 / ff σ l ρ : ℝ) : ℂ) * (∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j))
          * NeckG.Psi hb (w i) (w1 i) (et σ l ρ) s := funext fun s => by
      rw [val, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      have : ∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (Function.update q i s j)
          = ∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j) :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this]
      ring
    rw [e]
    have d1 := fun s => (g2 i s).const_mul (((1 / ff σ l ρ : ℝ) : ℂ) * (∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j)))
    rw [show deriv (fun s => ((1 / ff σ l ρ : ℝ) : ℂ) * (∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j))
      * NeckG.Psi hb (w i) (w1 i) (et σ l ρ) s) = _ from funext fun s => (d1 s).deriv]
    exact ((g4 i).const_mul _).deriv
  have hV : V2 ρ (l ^ 2 / 2) = -(1 / Real.cosh (et σ l ρ) ^ 2) := by
    rw [sech_et hσ hl hρ]
    unfold V2
    rw [show 2 * (l ^ 2 / 2) = l ^ 2 by ring, Real.sqrt_sq hl.le]
    congr 2
    ring
  unfold WDW
  rw [T1, U_neck hl, Complex.ofReal_zero, zero_mul, add_zero, Complex.real_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hg := g5 i
  rw [T2, val, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hV, ← sub_eq_add_neg, smul_eq_mul]
  generalize ∏ j ∈ Finset.univ.erase i, NeckG.Psi hb (w j) (w1 j) (et σ l ρ) (q j) = R
  have hhi : (hb : ℂ) * (hb : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hhc
  push_cast at hg ⊢
  linear_combination (-((ff σ l ρ : ℂ)⁻¹ * R)) * hg - (Complex.I * hb * (ff σ l ρ : ℂ)⁻¹ * R * Pη i) * hhi

/-- まとめ：任意の波数 k_i ≥ 0 について、首の線の上で量子の拘束をみたす、どのモードについても Gauss 型の状態がある -/
theorem neck_state {N : ℕ} {hb σ l : ℝ} (hh : hb ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) (k : Fin N → ℝ) (hk : ∀ i, 0 ≤ k i) :
    ∃ w w1 : Fin N → ℝ → ℂ, (∀ i η, w i η ≠ 0 ∧ 0 < (w1 i η / w i η).im) ∧
      ∀ ρ, Real.exp (2 * ρ) < l ^ 3 → ∀ q, WDW hb l k (Psn hb σ l w w1) ρ (l ^ 2 / 2) q = 0 := by
  choose w w1 a1 a2 a3 _ using fun i => NeckG.neck_gauss (hk i)
  exact ⟨w, w1, a3, fun ρ hρ q => neck_exact hh hσ hl k (fun i η => (a3 i η).1) a1 a2 hρ q⟩

/-! ### 帽子での量子の拘束 -/

/-- 帽子の量子の拘束（定義）：`cap_reduction` を x について積分したもの（∫sin²x = π/2、M = 3π/2）と、W の N 個のモード -/
noncomputable def WDWc {N : ℕ} (hb l M : ℝ) (m : Fin N → ℕ) (Ψ : ℝ → (Fin N → ℝ) → ℝ) (a : ℝ) (q : Fin N → ℝ) : ℝ :=
  hb ^ 2 / (2 * M) * deriv (deriv fun a => Ψ a q) a + M / 2 * (l ^ 2 - a ^ 2) * Ψ a q
    + ∑ i, (-(hb ^ 2 / 2) * deriv (deriv fun s => Ψ a (Function.update q i s)) (q i) + CapM.om2 (m i) * q i ^ 2 / 2 * Ψ a q)

theorem cap_mass : ∫ x in (0 : ℝ)..Real.pi, 3 / 2 * Real.sin x ^ 2 = 3 * Real.pi / 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp
  ring

/-- XV.13 の部品（C1）：帽子では、量子の拘束は a の部分と Gauss 状態にちょうど分かれる -/
theorem cap_exact {N : ℕ} {hb : ℝ} (hh : 0 < hb) (l M : ℝ) (m : Fin N → ℕ) (hm : ∀ i, 1 ≤ m i) (ψ : ℝ → ℝ) (a : ℝ) (q : Fin N → ℝ) :
    let ω : Fin N → ℝ := fun i => √(CapM.om2 (m i))
    WDWc hb l M m (fun a q => ψ a * CapM.G hb ω q) a q
      = (hb ^ 2 / (2 * M) * deriv (deriv ψ) a + (M / 2 * (l ^ 2 - a ^ 2) + hb / 2 * ∑ i, ω i) * ψ a) * CapM.G hb ω q := by
  intro ω
  have h := (CapM.gauss_state hh m hm q).2.2
  have e1 : deriv (deriv fun a => ψ a * CapM.G hb ω q) a = deriv (deriv ψ) a * CapM.G hb ω q := by
    have : (deriv fun a => ψ a * CapM.G hb ω q) = fun a => deriv ψ a * CapM.G hb ω q :=
      funext fun a => deriv_mul_const_field _
    rw [this, deriv_mul_const_field]
  have e2 : ∀ i, deriv (deriv fun s => ψ a * CapM.G hb ω (Function.update q i s)) (q i)
      = ψ a * deriv (deriv fun s => CapM.G hb ω (Function.update q i s)) (q i) := fun i => by
    have : (deriv fun s => ψ a * CapM.G hb ω (Function.update q i s))
        = fun s => ψ a * deriv (fun s => CapM.G hb ω (Function.update q i s)) s := funext fun s => deriv_const_mul_field _
    rw [this, deriv_const_mul_field]
  unfold WDWc
  beta_reduce
  rw [e1]
  have e3 : ∑ i, (-(hb ^ 2 / 2) * deriv (deriv fun s => ψ a * CapM.G hb ω (Function.update q i s)) (q i)
        + CapM.om2 (m i) * q i ^ 2 / 2 * (ψ a * CapM.G hb ω q))
      = ψ a * ∑ i, (-(hb ^ 2 / 2) * deriv (deriv fun s => CapM.G hb ω (Function.update q i s)) (q i)
        + CapM.om2 (m i) * q i ^ 2 / 2 * CapM.G hb ω q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [e2]; ring
  rw [e3, h]
  ring

/-- 帽子のまわりの U + ℓ²W′² の 2 次の係数は、`CapModes` の作用素 (3cos²x − 1)/sin²x と同じ（W = cos x + d、ℓ² を単位に） -/
theorem cap_expand {l a x : ℝ} (hx : Real.sin x ≠ 0) (d : ℝ) :
    a ^ 2 * (l ^ 2 * (1 - (Real.cos x + d) ^ 2) ^ 2) / (2 * (a * Real.sin x) ^ 2) * (if a = 0 then 0 else 1)
      = (l ^ 2 * Real.sin x ^ 2 / 2 - 2 * l ^ 2 * Real.cos x * d + l ^ 2 * ((3 * Real.cos x ^ 2 - 1) / Real.sin x ^ 2) * d ^ 2
        + l ^ 2 * (4 * Real.cos x * d ^ 3 + d ^ 4) / (2 * Real.sin x ^ 2)) * (if a = 0 then 0 else 1) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha, mul_one, mul_one]
    have e : 1 - (Real.cos x + d) ^ 2 = Real.sin x ^ 2 - 2 * Real.cos x * d - d ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq x)
    have e2 : 3 * Real.cos x ^ 2 - 1 = 2 * Real.cos x ^ 2 - Real.sin x ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq x
    rw [e, e2]
    field_simp
    ring

end CFT.OneC
