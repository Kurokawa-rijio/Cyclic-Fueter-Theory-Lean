/-
  鍵 B（XV.24）：ずれのない 2+2 の計量の uu 成分から、拘束（Raychaudhuri の式）を計算する。

  計量 ds² = −2e^f du dv + h_AB dx^A dx^B（f, h は (u, v, x¹, x²) の関数）では
    R_uu = −½ ∂_u tr(h⁻¹h_u) + ½ f_u tr(h⁻¹h_u) − ¼ tr((h⁻¹h_u)²)     （`ricci_uu`）。
  h = r²q、det q = det γ（γ = diag(1, m²) は u によらない）、q を楕円率 β と向き θ で書くと
    R_uu = −(2/r)(r_uu − f_u r_u) − 2(β_u² + sinh²(2β) θ_u²)            （`raychaudhuri`）。
  Yang–Mills の場の応力は T_uu = Σ_a h^{AB}F^a_uA F^a_uB ≥ 0。磁気の ansatz（A¹ = W dθ、A² = W sin θ dφ、
  A³ = cos θ dφ）では T_uu = 2cosh(2β) W_u²/r² で、G_uu = 2l² T_uu（l² = 4πG/g²）は
    r_uu − f_u r_u + r(β_u² + sinh²(2β)θ_u²) + 2l² cosh(2β) W_u²/r = 0      （`constraint_uu`）。
  形の変化とゲージ場の変化は同じ符号で入り、r_uu − f_u r_u ≤ 0。
  `gen_focusing` の拘束（W_u² の係数 2l²/r）は断面が丸い β = 0 の場合で、丸くない断面では cosh 2β が掛かる。
-/
import CFT.Quantum.NullSplitFieldJet
import CFT.Quantum.YangMillsAnsatzStress
import CFT.Spherical.XV24ShapePolarizationAssembly
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.NullSplit

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.YMAnsatz Real

/-- (u, v) のブロックに w、断面のブロックに [[P, M], [M, T]] をもつ対称行列（定義） -/
def blk (w P M T : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, w, 0, 0], ![w, 0, 0, 0], ![0, 0, P, M], ![0, 0, M, T]]

section
theorem blk_00 (w P M T : ℝ) : blk w P M T 0 0 = 0 := rfl
theorem blk_01 (w P M T : ℝ) : blk w P M T 0 1 = w := rfl
theorem blk_02 (w P M T : ℝ) : blk w P M T 0 2 = 0 := rfl
theorem blk_03 (w P M T : ℝ) : blk w P M T 0 3 = 0 := rfl
theorem blk_10 (w P M T : ℝ) : blk w P M T 1 0 = w := rfl
theorem blk_11 (w P M T : ℝ) : blk w P M T 1 1 = 0 := rfl
theorem blk_12 (w P M T : ℝ) : blk w P M T 1 2 = 0 := rfl
theorem blk_13 (w P M T : ℝ) : blk w P M T 1 3 = 0 := rfl
theorem blk_20 (w P M T : ℝ) : blk w P M T 2 0 = 0 := rfl
theorem blk_21 (w P M T : ℝ) : blk w P M T 2 1 = 0 := rfl
theorem blk_22 (w P M T : ℝ) : blk w P M T 2 2 = P := rfl
theorem blk_23 (w P M T : ℝ) : blk w P M T 2 3 = M := rfl
theorem blk_30 (w P M T : ℝ) : blk w P M T 3 0 = 0 := rfl
theorem blk_31 (w P M T : ℝ) : blk w P M T 3 1 = 0 := rfl
theorem blk_32 (w P M T : ℝ) : blk w P M T 3 2 = M := rfl
theorem blk_33 (w P M T : ℝ) : blk w P M T 3 3 = T := rfl
end

/-- 補題（軽）：`blk` は対称 -/
theorem blk_symm (w P M T : ℝ) (a b : Fin 4) : blk w P M T a b = blk w P M T b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- 補題（軽）：`blk` の場の偏微分は成分ごと -/
theorem pd_blk (c : Fin 4) (w P M T : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (a b : Fin 4) :
    pd c (fun y => blk (w y) (P y) (M y) (T y) a b) x
      = blk (pd c w x) (pd c P x) (pd c M x) (pd c T x) a b := by
  have z : pd c (fun _ => (0 : ℝ)) x = 0 := pd_const c 0 x
  fin_cases a <;> fin_cases b
  exacts [z, rfl, z, z, rfl, z, z, z, z, z, rfl, rfl, z, z, rfl, rfl]

/-- 計算（重）：`blk` の形の jet での R_uu。一点での値の恒等式。
    仮定：g⁻¹、∂g⁻¹、∂g、∂∂g がどれも `blk` の形 -/
theorem ricci_uu_jet (J : CFT.Classical.MetricJet 4) (w P M T : ℝ) (dw dP dM dT dE dp ds dt : Fin 4 → ℝ)
    (ddE ddp dds ddt : Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b, J.ginv a b = blk w P M T a b)
    (h2 : ∀ c a b, J.dginv c a b = blk (dw c) (dP c) (dM c) (dT c) a b)
    (h3 : ∀ c a b, J.dg c a b = blk (dE c) (dp c) (ds c) (dt c) a b)
    (h4 : ∀ e c a b, J.ddg e c a b = blk (ddE e c) (ddp e c) (dds e c) (ddt e c) a b) :
    ricciOf J.chr2 J.dchr2 0 0
      = -(1 / 2) * (dP 0 * dp 0 + 2 * (dM 0 * ds 0) + dT 0 * dt 0
          + (P * ddp 0 0 + 2 * (M * dds 0 0) + T * ddt 0 0))
        + 1 / 2 * (w * dE 0) * (P * dp 0 + 2 * (M * ds 0) + T * dt 0)
        - 1 / 4 * ((P * dp 0 + M * ds 0) ^ 2 + 2 * ((P * ds 0 + M * dt 0) * (M * dp 0 + T * ds 0))
          + (M * ds 0 + T * dt 0) ^ 2) := by
  simp only [ricciOf, CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.dchr2,
    CFT.Classical.MetricJet.chr1, CFT.Classical.MetricJet.dchr1, h1, h2, h3, h4, Fin.sum_univ_four,
    blk_00, blk_01, blk_02, blk_03, blk_10, blk_11, blk_12, blk_13, blk_20, blk_21, blk_22, blk_23, blk_30, blk_31, blk_32, blk_33,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
  ring1

/-- ずれのない 2+2 の計量の場 −2e^f du dv + p dx¹² + 2s dx¹dx² + t dx²²（定義） -/
noncomputable def nullG (f p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  blk (-exp (f y)) (p y) (s y) (t y)

/-- その逆行列の場（定義）。[[P, M], [M, T]] は断面の逆行列 -/
noncomputable def nullGi (f P M T : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  blk (-exp (-f y)) (P y) (M y) (T y)

/-- 補題（軽）：`nullG` は対称 -/
theorem nullG_symm (f p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) :
    nullG f p s t y a b = nullG f p s t y b a := blk_symm _ _ _ _ a b

/-- 補題（中）：断面のブロックどうしが逆行列なら、`nullGi` は `nullG` の逆行列 -/
theorem nullGi_inv (f p s t P M T : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ)
    (h1 : p y * P y + s y * M y = 1) (h2 : p y * M y + s y * T y = 0)
    (h3 : s y * P y + t y * M y = 0) (h4 : s y * M y + t y * T y = 1) (i j : Fin 4) :
    ∑ k, nullG f p s t y i k * nullGi f P M T y k j = if i = j then 1 else 0 := by
  have hE : exp (f y) * exp (-f y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [Fin.sum_univ_four]
  unfold nullG nullGi
  generalize exp (f y) = E at hE ⊢
  generalize exp (-f y) = w at hE ⊢
  have z : ∀ a b c d : ℝ, 0 * a + 0 * b + c * 0 + d * 0 = 0 := fun a b c d => by ring1
  have z' : ∀ a b c d : ℝ, a * 0 + b * 0 + 0 * c + 0 * d = 0 := fun a b c d => by ring1
  fin_cases i <;> fin_cases j
  · show 0 * 0 + -E * -w + 0 * 0 + 0 * 0 = (1 : ℝ); linear_combination hE
  · show 0 * -w + -E * 0 + 0 * 0 + 0 * 0 = (0 : ℝ); ring1
  · show 0 * 0 + -E * 0 + 0 * P y + 0 * M y = (0 : ℝ); ring1
  · show 0 * 0 + -E * 0 + 0 * M y + 0 * T y = (0 : ℝ); ring1
  · show -E * 0 + 0 * -w + 0 * 0 + 0 * 0 = (0 : ℝ); ring1
  · show -E * -w + 0 * 0 + 0 * 0 + 0 * 0 = (1 : ℝ); linear_combination hE
  · show -E * 0 + 0 * 0 + 0 * P y + 0 * M y = (0 : ℝ); ring1
  · show -E * 0 + 0 * 0 + 0 * M y + 0 * T y = (0 : ℝ); ring1
  · show 0 * 0 + 0 * -w + p y * 0 + s y * 0 = (0 : ℝ); ring1
  · show 0 * -w + 0 * 0 + p y * 0 + s y * 0 = (0 : ℝ); ring1
  · show 0 * 0 + 0 * 0 + p y * P y + s y * M y = (1 : ℝ); linear_combination h1
  · show 0 * 0 + 0 * 0 + p y * M y + s y * T y = (0 : ℝ); linear_combination h2
  · show 0 * 0 + 0 * -w + s y * 0 + t y * 0 = (0 : ℝ); ring1
  · show 0 * -w + 0 * 0 + s y * 0 + t y * 0 = (0 : ℝ); ring1
  · show 0 * 0 + 0 * 0 + s y * P y + t y * M y = (0 : ℝ); linear_combination h3
  · show 0 * 0 + 0 * 0 + s y * M y + t y * T y = (1 : ℝ); linear_combination h4

/-- tr(h⁻¹h_u)（定義） -/
noncomputable def trU (p s t P M T : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  P y * pd 0 p y + 2 * (M y * pd 0 s y) + T y * pd 0 t y

/-- tr((h⁻¹h_u)²)（定義） -/
noncomputable def trU2 (p s t P M T : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (P y * pd 0 p y + M y * pd 0 s y) ^ 2
    + 2 * ((P y * pd 0 s y + M y * pd 0 t y) * (M y * pd 0 p y + T y * pd 0 s y))
    + (M y * pd 0 s y + T y * pd 0 t y) ^ 2

/-- 補題（軽）：2 階連続微分可能な 1 変数関数の導関数は微分可能 -/
theorem diff_deriv {F : ℝ → ℝ} (h : ContDiff ℝ 2 F) : Differentiable ℝ (deriv F) := by
  have h' : ContDiff ℝ (1 + 1) F := by rw [one_add_one_eq_two]; exact h
  exact (contDiff_succ_iff_deriv.1 h').2.2.differentiable le_rfl

/-- Raychaudhuri の式の一般形（定理・重）：ずれのない計量 −2e^f du dv + h_AB dx^A dx^B で
    R_uu = −½ ∂_u tr(h⁻¹h_u) + ½ f_u tr(h⁻¹h_u) − ¼ tr((h⁻¹h_u)²)。偏微分は実際の微分。
    仮定：x を通る u の線の上で f, P, M, T は微分可能、h の成分は C² -/
theorem ricci_uu (f p s t P M T : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun τ => f (Function.update x 0 τ)) (x 0))
    (hP : DifferentiableAt ℝ (fun τ => P (Function.update x 0 τ)) (x 0))
    (hM : DifferentiableAt ℝ (fun τ => M (Function.update x 0 τ)) (x 0))
    (hT : DifferentiableAt ℝ (fun τ => T (Function.update x 0 τ)) (x 0))
    (hp : ContDiff ℝ 2 (fun τ => p (Function.update x 0 τ)))
    (hs : ContDiff ℝ 2 (fun τ => s (Function.update x 0 τ)))
    (ht : ContDiff ℝ 2 (fun τ => t (Function.update x 0 τ))) :
    ricF (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x 0 0
      = -(1 / 2) * pd 0 (trU p s t P M T) x + 1 / 2 * pd 0 f x * trU p s t P M T x
        - 1 / 4 * trU2 p s t P M T x := by
  have key := ricci_uu_jet (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x)
    (-exp (-f x)) (P x) (M x) (T x)
    (fun c => pd c (fun y => -exp (-f y)) x) (fun c => pd c P x) (fun c => pd c M x)
    (fun c => pd c T x)
    (fun c => pd c (fun y => -exp (f y)) x) (fun c => pd c p x) (fun c => pd c s x)
    (fun c => pd c t x)
    (fun e c => pd e (pd c (fun y => -exp (f y))) x) (fun e c => pd e (pd c p) x)
    (fun e c => pd e (pd c s) x) (fun e c => pd e (pd c t) x)
    (fun a b => rfl)
    (fun c a b => pd_blk c (fun y => -exp (-f y)) P M T x a b)
    (fun c a b => pd_blk c (fun y => -exp (f y)) p s t x a b)
    (fun e c a b => by
      have h : pd c (fun y => nullG f p s t y a b)
          = fun z => blk (pd c (fun y => -exp (f y)) z) (pd c p z) (pd c s z) (pd c t z) a b :=
        funext fun z => pd_blk c (fun y => -exp (f y)) p s t z a b
      show pd e (pd c (fun y => nullG f p s t y a b)) x = _
      rw [h]
      exact pd_blk e _ _ _ _ x a b)
  have hE : pd 0 (fun y => -exp (f y)) x = -(exp (f x) * pd 0 f x) := by
    have h := (hf.hasDerivAt.exp).neg.deriv
    rw [line_self] at h
    exact h
  have hEE : exp (-f x) * exp (f x) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hd : ∀ F : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 (fun τ => F (Function.update x 0 τ)) →
      HasDerivAt (fun τ => pd 0 F (Function.update x 0 τ)) (pd 0 (pd 0 F) x) (x 0) := by
    intro F hF
    have h : DifferentiableAt ℝ (fun τ => pd 0 F (Function.update x 0 τ)) (x 0) := by
      have e : (fun τ => pd 0 F (Function.update x 0 τ))
          = deriv (fun σ => F (Function.update x 0 σ)) := funext fun τ => pd_line 0 F x τ
      rw [e]
      exact diff_deriv hF (x 0)
    exact h.hasDerivAt
  have htr : pd 0 (trU p s t P M T) x
      = (pd 0 P x * pd 0 p x + P x * pd 0 (pd 0 p) x)
        + 2 * (pd 0 M x * pd 0 s x + M x * pd 0 (pd 0 s) x)
        + (pd 0 T x * pd 0 t x + T x * pd 0 (pd 0 t) x) := by
    have h := (((hP.hasDerivAt.mul (hd p hp)).add ((hM.hasDerivAt.mul (hd s hs)).const_mul 2)).add
      (hT.hasDerivAt.mul (hd t ht))).deriv
    simp only [line_self] at h
    exact h
  refine key.trans ?_
  beta_reduce
  rw [htr, hE]
  unfold trU trU2
  linear_combination (1 / 2 * pd 0 f x * (P x * pd 0 p x + 2 * (M x * pd 0 s x)
    + T x * pd 0 t x)) * hEE

/-! ### 半径 r と形 (β, θ) を入れる -/

/-- 断面の成分 h_11 = r²(cosh 2β + sinh 2β cos 2θ)（定義） -/
noncomputable def shP (r β θ : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  r y ^ 2 * (cosh (2 * β y) + sinh (2 * β y) * cos (2 * θ y))
/-- 断面の成分 h_12 = r² m sinh 2β sin 2θ（定義） -/
noncomputable def shS (r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  r y ^ 2 * (m y * (sinh (2 * β y) * sin (2 * θ y)))
/-- 断面の成分 h_22 = r² m²(cosh 2β − sinh 2β cos 2θ)（定義） -/
noncomputable def shT (r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  r y ^ 2 * (m y ^ 2 * (cosh (2 * β y) - sinh (2 * β y) * cos (2 * θ y)))
/-- 断面の逆行列の成分 h^11（定義） -/
noncomputable def shPi (r β θ : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (r y)⁻¹ ^ 2 * (cosh (2 * β y) - sinh (2 * β y) * cos (2 * θ y))
/-- 断面の逆行列の成分 h^12（定義） -/
noncomputable def shMi (r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  -((r y)⁻¹ ^ 2 * ((m y)⁻¹ * (sinh (2 * β y) * sin (2 * θ y))))
/-- 断面の逆行列の成分 h^22（定義） -/
noncomputable def shTi (r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (r y)⁻¹ ^ 2 * ((m y)⁻¹ ^ 2 * (cosh (2 * β y) + sinh (2 * β y) * cos (2 * θ y)))

/-- 計算（中）：断面の逆行列の 4 つの式。仮定：r, m ≠ 0 -/
theorem shape_inverse (r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (hr : r y ≠ 0) (hm : m y ≠ 0) :
    shP r β θ y * shPi r β θ y + shS r β θ m y * shMi r β θ m y = 1 ∧
    shP r β θ y * shMi r β θ m y + shS r β θ m y * shTi r β θ m y = 0 ∧
    shS r β θ m y * shPi r β θ y + shT r β θ m y * shMi r β θ m y = 0 ∧
    shS r β θ m y * shMi r β θ m y + shT r β θ m y * shTi r β θ m y = 1 := by
  have h1 : r y * (r y)⁻¹ = 1 := mul_inv_cancel₀ hr
  have h2 : m y * (m y)⁻¹ = 1 := mul_inv_cancel₀ hm
  have h3 : cosh (2 * β y) ^ 2 - sinh (2 * β y) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have h4 : sin (2 * θ y) ^ 2 + cos (2 * θ y) ^ 2 = 1 := sin_sq_add_cos_sq _
  unfold shP shS shT shPi shMi shTi
  generalize r y = a at h1 ⊢
  generalize a⁻¹ = b at h1 ⊢
  generalize m y = k at h2 ⊢
  generalize k⁻¹ = n at h2 ⊢
  generalize cosh (2 * β y) = C at h3 ⊢
  generalize sinh (2 * β y) = S at h3 ⊢
  generalize cos (2 * θ y) = c at h4 ⊢
  generalize sin (2 * θ y) = s at h4 ⊢
  have g1 : a ^ 2 * b ^ 2 = 1 := by linear_combination (a * b + 1) * h1
  have g2 : k ^ 2 * n ^ 2 = 1 := by linear_combination (k * n + 1) * h2
  have e : (C + S * c) * (C - S * c) - S ^ 2 * s ^ 2 = 1 := by
    linear_combination h3 - S ^ 2 * h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination g1 * ((C + S * c) * (C - S * c) - S ^ 2 * s ^ 2) + e
      - a ^ 2 * b ^ 2 * S ^ 2 * s ^ 2 * h2
  · linear_combination (a ^ 2 * b ^ 2 * n * S * s * (C + S * c)) * h2
  · linear_combination (-(a ^ 2 * b ^ 2 * k * S * s * (C - S * c))) * h2
  · linear_combination g1 * ((C + S * c) * (C - S * c) - S ^ 2 * s ^ 2) + e
      - a ^ 2 * b ^ 2 * S ^ 2 * s ^ 2 * h2 + a ^ 2 * b ^ 2 * (C + S * c) * (C - S * c) * g2

/-- 計算（重）：h = r²q の跡。tr(h⁻¹h_u) = 4r_u/r、tr((h⁻¹h_u)²) = 8r_u²/r² + 8(β_u² + S²θ_u²)。
    値の恒等式。a = r、b = 1/r、k = m、n = 1/m、(C, S) = (cosh 2β, sinh 2β)、(c, s) = (cos 2θ, sin 2θ) -/
theorem trace_values (a b k n C S c s ru bu tu : ℝ) (h1 : a * b = 1) (h2 : k * n = 1)
    (h3 : C ^ 2 - S ^ 2 = 1) (h4 : s ^ 2 + c ^ 2 = 1) :
    let P := b ^ 2 * (C - S * c)
    let M := -(b ^ 2 * (n * (S * s)))
    let T := b ^ 2 * (n ^ 2 * (C + S * c))
    let q0 := 2 * bu * (S + C * c) - 2 * tu * (S * s)
    let q1 := 2 * bu * (C * s) + 2 * tu * (S * c)
    let q2 := 2 * bu * (S - C * c) + 2 * tu * (S * s)
    let p' := 2 * a * ru * (C + S * c) + a ^ 2 * q0
    let s' := 2 * a * ru * (k * (S * s)) + a ^ 2 * (k * q1)
    let t' := 2 * a * ru * (k ^ 2 * (C - S * c)) + a ^ 2 * (k ^ 2 * q2)
    P * p' + 2 * (M * s') + T * t' = 4 * ru * b ∧
    (P * p' + M * s') ^ 2 + 2 * ((P * s' + M * t') * (M * p' + T * s')) + (M * s' + T * t') ^ 2
      = 8 * ru ^ 2 * b ^ 2 + 8 * (bu ^ 2 + S ^ 2 * tu ^ 2) := by
  intro P M T q0 q1 q2 p' s' t'
  have g1 : a ^ 2 * b ^ 2 = 1 := by linear_combination (a * b + 1) * h1
  have g1' : a * b ^ 2 = b := by linear_combination b * h1
  have g2 : k ^ 2 * n ^ 2 = 1 := by linear_combination (k * n + 1) * h2
  have g2' : k ^ 2 * n = k := by linear_combination k * h2
  have g2'' : k * n ^ 2 = n := by linear_combination n * h2
  have e : (C + S * c) * (C - S * c) - S ^ 2 * s ^ 2 = 1 := by
    linear_combination h3 - S ^ 2 * h4
  -- h⁻¹h_u の 4 成分
  have x00 : P * p' + M * s' = 2 * ru * b + ((C - S * c) * q0 - S * s * q1) := by
    show b ^ 2 * (C - S * c) * (2 * a * ru * (C + S * c) + a ^ 2 * q0)
      + -(b ^ 2 * (n * (S * s))) * (2 * a * ru * (k * (S * s)) + a ^ 2 * (k * q1)) = _
    linear_combination (2 * ru * (C + S * c) * (C - S * c) - 2 * ru * S ^ 2 * s ^ 2 * (k * n)) * g1'
      + ((C - S * c) * q0 - S * s * q1 * (k * n)) * g1 + 2 * ru * b * e
      - (2 * ru * b * S ^ 2 * s ^ 2 + S * s * q1) * h2
  have x01 : P * s' + M * t' = k * ((C - S * c) * q1 - S * s * q2) := by
    show b ^ 2 * (C - S * c) * (2 * a * ru * (k * (S * s)) + a ^ 2 * (k * q1))
      + -(b ^ 2 * (n * (S * s))) * (2 * a * ru * (k ^ 2 * (C - S * c)) + a ^ 2 * (k ^ 2 * q2)) = _
    linear_combination (-(2 * a * b ^ 2 * ru * (S * s) * (C - S * c) + a ^ 2 * b ^ 2 * S * s * q2)) * g2'
      + k * ((C - S * c) * q1 - S * s * q2) * g1
  have x10 : M * p' + T * s' = n * ((C + S * c) * q1 - S * s * q0) := by
    show -(b ^ 2 * (n * (S * s))) * (2 * a * ru * (C + S * c) + a ^ 2 * q0)
      + b ^ 2 * (n ^ 2 * (C + S * c)) * (2 * a * ru * (k * (S * s)) + a ^ 2 * (k * q1)) = _
    linear_combination (2 * a * b ^ 2 * ru * (S * s) * (C + S * c) + a ^ 2 * b ^ 2 * (C + S * c) * q1) * g2''
      + n * ((C + S * c) * q1 - S * s * q0) * g1
  have x11 : M * s' + T * t' = 2 * ru * b + ((C + S * c) * q2 - S * s * q1) := by
    show -(b ^ 2 * (n * (S * s))) * (2 * a * ru * (k * (S * s)) + a ^ 2 * (k * q1))
      + b ^ 2 * (n ^ 2 * (C + S * c)) * (2 * a * ru * (k ^ 2 * (C - S * c)) + a ^ 2 * (k ^ 2 * q2)) = _
    linear_combination (2 * ru * (C + S * c) * (C - S * c) * (k ^ 2 * n ^ 2)
        - 2 * ru * S ^ 2 * s ^ 2 * (k * n)) * g1'
      + ((C + S * c) * q2 * (k ^ 2 * n ^ 2) - S * s * q1 * (k * n)) * g1 + 2 * ru * b * e
      - (2 * ru * b * S ^ 2 * s ^ 2 + S * s * q1) * h2
      + (2 * ru * b * (C + S * c) * (C - S * c) + (C + S * c) * q2) * g2
  -- det q = 1 なので q⁻¹q_u の跡は 0、2 乗の跡は −2det(q_u)
  have tr0 : (C - S * c) * q0 + (C + S * c) * q2 - 2 * (S * s) * q1 = 0 := by
    have h := CFT.GEN.gen_trace_free C S c s bu tu (by linear_combination h4)
    show (C - S * c) * (2 * bu * (S + C * c) - 2 * tu * (S * s))
      + (C + S * c) * (2 * bu * (S - C * c) + 2 * tu * (S * s))
      - 2 * (S * s) * (2 * bu * (C * s) + 2 * tu * (S * c)) = 0
    linear_combination h
  have sh : -(q0 * q2 - q1 ^ 2) / 4 = bu ^ 2 + S ^ 2 * tu ^ 2 := by
    have h := CFT.GEN.gen_shear C S c s bu tu h3 (by linear_combination h4)
    show -((2 * bu * (S + C * c) - 2 * tu * (S * s)) * (2 * bu * (S - C * c) + 2 * tu * (S * s))
      - (2 * bu * (C * s) + 2 * tu * (S * c)) ^ 2) / 4 = _
    linear_combination h
  constructor
  · linear_combination x00 + x11 + tr0
  · rw [x00, x01, x10, x11]
    clear_value q0 q1 q2
    linear_combination (4 * ru * b + ((C - S * c) * q0 + (C + S * c) * q2 - 2 * (S * s) * q1)) * tr0
      + 8 * sh - 2 * (q0 * q2 - q1 ^ 2) * e
      + 2 * ((C - S * c) * q1 - S * s * q2) * ((C + S * c) * q1 - S * s * q0) * h2

/-- 補題（中）：断面の成分の u 微分。仮定：u の線の上で r, β, θ は微分可能、m は u によらない -/
theorem shape_derivs (r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ)
    (hr : DifferentiableAt ℝ (fun τ => r (Function.update y 0 τ)) (y 0))
    (hβ : DifferentiableAt ℝ (fun τ => β (Function.update y 0 τ)) (y 0))
    (hθ : DifferentiableAt ℝ (fun τ => θ (Function.update y 0 τ)) (y 0))
    (hm : ∀ τ, m (Function.update y 0 τ) = m y) :
    pd 0 (shP r β θ) y = 2 * r y * pd 0 r y * (cosh (2 * β y) + sinh (2 * β y) * cos (2 * θ y))
        + r y ^ 2 * (2 * pd 0 β y * (sinh (2 * β y) + cosh (2 * β y) * cos (2 * θ y))
          - 2 * pd 0 θ y * (sinh (2 * β y) * sin (2 * θ y))) ∧
    pd 0 (shS r β θ m) y = 2 * r y * pd 0 r y * (m y * (sinh (2 * β y) * sin (2 * θ y)))
        + r y ^ 2 * (m y * (2 * pd 0 β y * (cosh (2 * β y) * sin (2 * θ y))
          + 2 * pd 0 θ y * (sinh (2 * β y) * cos (2 * θ y)))) ∧
    pd 0 (shT r β θ m) y
      = 2 * r y * pd 0 r y * (m y ^ 2 * (cosh (2 * β y) - sinh (2 * β y) * cos (2 * θ y)))
        + r y ^ 2 * (m y ^ 2 * (2 * pd 0 β y * (sinh (2 * β y) - cosh (2 * β y) * cos (2 * θ y))
          + 2 * pd 0 θ y * (sinh (2 * β y) * sin (2 * θ y)))) := by
  have hR := hr.hasDerivAt.pow 2
  have hC := (hβ.hasDerivAt.const_mul 2).cosh
  have hS := (hβ.hasDerivAt.const_mul 2).sinh
  have hc := (hθ.hasDerivAt.const_mul 2).cos
  have hs := (hθ.hasDerivAt.const_mul 2).sin
  refine ⟨?_, ?_, ?_⟩
  · have h := (hR.mul (hC.add (hS.mul hc))).deriv
    simp only [line_self] at h
    refine h.trans ?_
    show _ = 2 * r y * deriv (fun τ => r (Function.update y 0 τ)) (y 0) * _ + r y ^ 2 *
      (2 * deriv (fun τ => β (Function.update y 0 τ)) (y 0) * _
        - 2 * deriv (fun τ => θ (Function.update y 0 τ)) (y 0) * _)
    push_cast
    ring1
  · have h := (hR.mul ((hS.mul hs).const_mul (m y))).deriv
    simp only [line_self] at h
    have e : pd 0 (shS r β θ m) y = deriv (fun τ => r (Function.update y 0 τ) ^ 2 * (m y *
        (sinh (2 * β (Function.update y 0 τ)) * sin (2 * θ (Function.update y 0 τ))))) (y 0) := by
      unfold pd shS
      simp only [hm]
    rw [e]
    refine h.trans ?_
    show _ = 2 * r y * deriv (fun τ => r (Function.update y 0 τ)) (y 0) * _ + r y ^ 2 *
      (m y * (2 * deriv (fun τ => β (Function.update y 0 τ)) (y 0) * _
        + 2 * deriv (fun τ => θ (Function.update y 0 τ)) (y 0) * _))
    push_cast
    ring1
  · have h := (hR.mul ((hC.sub (hS.mul hc)).const_mul (m y ^ 2))).deriv
    simp only [line_self] at h
    have e : pd 0 (shT r β θ m) y = deriv (fun τ => r (Function.update y 0 τ) ^ 2 * (m y ^ 2 *
        (cosh (2 * β (Function.update y 0 τ))
          - sinh (2 * β (Function.update y 0 τ)) * cos (2 * θ (Function.update y 0 τ))))) (y 0) := by
      unfold pd shT
      simp only [hm]
    rw [e]
    refine h.trans ?_
    show _ = 2 * r y * deriv (fun τ => r (Function.update y 0 τ)) (y 0) * _ + r y ^ 2 *
      (m y ^ 2 * (2 * deriv (fun τ => β (Function.update y 0 τ)) (y 0) * _
        + 2 * deriv (fun τ => θ (Function.update y 0 τ)) (y 0) * _))
    push_cast
    ring1

/-- 半径と形で書いた、ずれのない 2+2 の計量の場（定義）：
    −2e^f du dv + r² q_AB dx^A dx^B、q は (β, θ) の形、det q = m² -/
noncomputable def shapeG (f r β θ m : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  nullG f (shP r β θ) (shS r β θ m) (shT r β θ m)

/-- その逆行列の場（定義） -/
noncomputable def shapeGi (f r β θ m : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  nullGi f (shPi r β θ) (shMi r β θ m) (shTi r β θ m)

/-- 補題（軽）：`shapeG` は対称 -/
theorem shapeG_symm (f r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) :
    shapeG f r β θ m y a b = shapeG f r β θ m y b a := nullG_symm _ _ _ _ y a b

/-- 補題（軽）：`shapeGi` は `shapeG` の逆行列。仮定：r, m ≠ 0 -/
theorem shapeGi_inv (f r β θ m : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (hr : r y ≠ 0) (hm : m y ≠ 0)
    (i j : Fin 4) :
    ∑ k, shapeG f r β θ m y i k * shapeGi f r β θ m y k j = if i = j then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := shape_inverse r β θ m y hr hm
  exact nullGi_inv f _ _ _ _ _ _ y h1 h2 h3 h4 i j

/-- Raychaudhuri の式（定理・重）：R_uu = −(2/r)(r_uu − f_u r_u) − 2(β_u² + sinh²(2β) θ_u²)。
    偏微分は実際の微分。仮定：f, r, β, θ は u の線の上で C²、r > 0、m は u によらず、点 x で m ≠ 0
    （球面の基準 m = sin θ では極以外の点） -/
theorem raychaudhuri (f r β θ m : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : ContDiff ℝ 2 (fun τ => f (Function.update x 0 τ)))
    (hr : ContDiff ℝ 2 (fun τ => r (Function.update x 0 τ)))
    (hβ : ContDiff ℝ 2 (fun τ => β (Function.update x 0 τ)))
    (hθ : ContDiff ℝ 2 (fun τ => θ (Function.update x 0 τ)))
    (hpos : ∀ y, 0 < r y) (hm0 : m x ≠ 0) (hm : ∀ y τ, m (Function.update y 0 τ) = m y) :
    ricF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0
      = -(2 / r x) * (pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x)
        - 2 * (pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2) := by
  have hm0' : ∀ τ, m (Function.update x 0 τ) ≠ 0 := fun τ => by rw [hm x τ]; exact hm0
  have one : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hf1 := hf.differentiable one
  have hr1 := hr.differentiable one
  have hβ1 := hβ.differentiable one
  have hθ1 := hθ.differentiable one
  have c2 : ContDiff ℝ 2 (fun _ : ℝ => (2 : ℝ)) := contDiff_const
  have hC := (c2.mul hβ).cosh
  have hS := (c2.mul hβ).sinh
  have hc := (c2.mul hθ).cos
  have hs := (c2.mul hθ).sin
  have hR := hr.pow 2
  have h1p : (0 : ℕ) < 1 := one_pos
  -- 跡の値（線の上の各点）
  have tv : ∀ τ, trU (shP r β θ) (shS r β θ m) (shT r β θ m) (shPi r β θ) (shMi r β θ m)
        (shTi r β θ m) (Function.update x 0 τ)
        = 4 * pd 0 r (Function.update x 0 τ) * (r (Function.update x 0 τ))⁻¹ ∧
      trU2 (shP r β θ) (shS r β θ m) (shT r β θ m) (shPi r β θ) (shMi r β θ m)
        (shTi r β θ m) (Function.update x 0 τ)
        = 8 * pd 0 r (Function.update x 0 τ) ^ 2 * (r (Function.update x 0 τ))⁻¹ ^ 2
          + 8 * (pd 0 β (Function.update x 0 τ) ^ 2
            + sinh (2 * β (Function.update x 0 τ)) ^ 2 * pd 0 θ (Function.update x 0 τ) ^ 2) := by
    intro τ
    have hy : (Function.update x 0 τ) 0 = τ := Function.update_self _ _ _
    have dl : ∀ F : (Fin 4 → ℝ) → ℝ, Differentiable ℝ (fun σ => F (Function.update x 0 σ)) →
        DifferentiableAt ℝ (fun σ => F (Function.update (Function.update x 0 τ) 0 σ))
          ((Function.update x 0 τ) 0) := by
      intro F hF
      simp only [Function.update_idem]
      exact hF _
    obtain ⟨e1, e2, e3⟩ := shape_derivs r β θ m (Function.update x 0 τ) (dl r hr1) (dl β hβ1)
      (dl θ hθ1) (hm _)
    unfold trU trU2
    rw [e1, e2, e3]
    exact trace_values (r (Function.update x 0 τ)) (r (Function.update x 0 τ))⁻¹
      (m (Function.update x 0 τ)) (m (Function.update x 0 τ))⁻¹ _ _ _ _ _ _ _
      (mul_inv_cancel₀ (hpos _).ne') (mul_inv_cancel₀ (hm0' _)) (Real.cosh_sq_sub_sinh_sq _)
      (sin_sq_add_cos_sq _)
  have hri : DifferentiableAt ℝ (fun τ => (r (Function.update x 0 τ))⁻¹) (x 0) :=
    (hr1 _).inv (hpos _).ne'
  have hS' := hS.differentiable one
  have hC' := hC.differentiable one
  have hs' := hs.differentiable one
  have hc' := hc.differentiable one
  have main := ricci_uu f (shP r β θ) (shS r β θ m) (shT r β θ m) (shPi r β θ) (shMi r β θ m)
    (shTi r β θ m) x (hf1 _)
    ((hri.pow 2).mul ((hC' _).sub ((hS' _).mul (hc' _))))
    (by
      unfold shMi
      simp only [hm]
      exact ((hri.pow 2).mul (((hS' _).mul (hs' _)).const_mul _)).neg)
    (by
      unfold shTi
      simp only [hm]
      exact (hri.pow 2).mul (((hC' _).add ((hS' _).mul (hc' _))).const_mul _))
    (hR.mul (hC.add (hS.mul hc)))
    (by
      unfold shS
      simp only [hm]
      exact hR.mul (contDiff_const.mul (hS.mul hs)))
    (by
      unfold shT
      simp only [hm]
      exact hR.mul (contDiff_const.mul (hC.sub (hS.mul hc))))
  have t1 := (tv (x 0)).1
  have t2 := (tv (x 0)).2
  rw [line_self] at t1 t2
  have hr2 : HasDerivAt (fun τ => pd 0 r (Function.update x 0 τ)) (pd 0 (pd 0 r) x) (x 0) := by
    have h : DifferentiableAt ℝ (fun τ => pd 0 r (Function.update x 0 τ)) (x 0) := by
      have e : (fun τ => pd 0 r (Function.update x 0 τ))
          = deriv (fun σ => r (Function.update x 0 σ)) := funext fun τ => pd_line 0 r x τ
      rw [e]
      exact diff_deriv hr (x 0)
    exact h.hasDerivAt
  have t3 : pd 0 (trU (shP r β θ) (shS r β θ m) (shT r β θ m) (shPi r β θ) (shMi r β θ m)
      (shTi r β θ m)) x
      = 4 * pd 0 (pd 0 r) x * (r x)⁻¹ + 4 * pd 0 r x * (-pd 0 r x / r x ^ 2) := by
    have e := funext fun τ => (tv τ).1
    have h := ((hr2.const_mul 4).mul ((hr1 (x 0)).hasDerivAt.inv (hpos _).ne')).deriv
    simp only [line_self] at h
    unfold pd at h ⊢
    rw [e]
    exact h
  refine main.trans ?_
  rw [t1, t2, t3]
  have h0 := (hpos x).ne'
  field_simp
  ring1

/-! ### Yang–Mills の応力と拘束 -/

/-- 補題（中）：uu 成分の応力 T_uu = Σ_a h^{AB}F^a_uA F^a_uB。仮定：F^a_uu = 0（反対称） -/
theorem ymT_uu (f p s t P M T : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (F : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (hF : ∀ a, F a 0 0 = 0) :
    ymT (nullG f p s t x) (nullGi f P M T x) F 0 0
      = ∑ a, (P x * F a 0 2 ^ 2 + 2 * M x * F a 0 2 * F a 0 3 + T x * F a 0 3 ^ 2) := by
  have h0 : nullG f p s t x 0 0 = 0 := rfl
  unfold ymT
  rw [h0, mul_zero, zero_mul, sub_zero]
  unfold ymK
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [nullGi, Fin.sum_univ_four, hF, blk_00, blk_01, blk_02, blk_03, blk_10, blk_11, blk_12, blk_13, blk_20, blk_21, blk_22, blk_23, blk_30, blk_31, blk_32, blk_33]
  ring1

/-- 定理（中）：T_uu ≥ 0。断面の計量が正定値なら、どんな Yang–Mills の場でも uu 成分の応力は負にならない。
    仮定：F^a_uu = 0、r, m ≠ 0 -/
theorem ymT_uu_nonneg (f r β θ m : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (F : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (hF : ∀ a, F a 0 0 = 0) :
    0 ≤ ymT (shapeG f r β θ m x) (shapeGi f r β θ m x) F 0 0 := by
  unfold shapeG shapeGi
  rw [ymT_uu _ _ _ _ _ _ _ _ _ hF]
  refine Finset.sum_nonneg fun a _ => ?_
  have h3 : cosh (2 * β x) ^ 2 - sinh (2 * β x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have h4 : sin (2 * θ x) ^ 2 + cos (2 * θ x) ^ 2 = 1 := sin_sq_add_cos_sq _
  have hc : 0 < cosh (2 * β x) := Real.cosh_pos _
  unfold shPi shMi shTi
  generalize cosh (2 * β x) = C at *
  generalize sinh (2 * β x) = S at *
  generalize cos (2 * θ x) = c at *
  generalize sin (2 * θ x) = s at *
  generalize (m x)⁻¹ = n
  generalize F a 0 2 = y
  generalize F a 0 3 = z
  have key : 0 ≤ (C - S * c) * y ^ 2 - 2 * (S * s) * y * (n * z) + (C + S * c) * (n * z) ^ 2 := by
    generalize n * z = w
    have e : C * ((C - S * c) * y ^ 2 - 2 * (S * s) * y * w + (C + S * c) * w ^ 2)
        = 1 / 2 * (y ^ 2 + w ^ 2) + 1 / 2 * ((C * y - S * (c * y + s * w)) ^ 2
          + (C * w - S * (s * y - c * w)) ^ 2) := by
      linear_combination (1 / 2 * (y ^ 2 + w ^ 2)) * h3
        - (1 / 2 * S ^ 2 * (y ^ 2 + w ^ 2)) * h4
    have h5 : 0 ≤ C * ((C - S * c) * y ^ 2 - 2 * (S * s) * y * w + (C + S * c) * w ^ 2) := by
      rw [e]; positivity
    exact (mul_nonneg_iff_of_pos_left hc).1 h5
  have := mul_nonneg (sq_nonneg (r x)⁻¹) key
  linarith

/-- 磁気の ansatz の応力（定理・中）：W の場では、丸くない断面で T_uu = 2cosh(2β) W_u²/r²。
    sinθ の役の値は m（γ = diag(1, m²)）。仮定：m ≠ 0 -/
theorem ymT_uu_ansatz (f r β θ m : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (hm : m x ≠ 0)
    (W Wu Wv v : ℝ) :
    ymT (shapeG f r β θ m x) (shapeGi f r β θ m x) (ymF W Wu Wv (m x) v) 0 0
      = 2 * cosh (2 * β x) * Wu ^ 2 / r x ^ 2 := by
  have hE : ymF W Wu Wv (m x) v = ymFt W Wu Wv (m x) := by
    funext a i j
    exact ymF_eq W Wu Wv (m x) v a i j
  rw [hE]
  unfold shapeG shapeGi
  rw [ymT_uu _ _ _ _ _ _ _ _ _ (fun a => by fin_cases a <;> rfl), Fin.sum_univ_three]
  show (shPi r β θ x * Wu ^ 2 + 2 * shMi r β θ m x * Wu * 0 + shTi r β θ m x * 0 ^ 2)
    + (shPi r β θ x * 0 ^ 2 + 2 * shMi r β θ m x * 0 * (Wu * m x) + shTi r β θ m x * (Wu * m x) ^ 2)
    + (shPi r β θ x * 0 ^ 2 + 2 * shMi r β θ m x * 0 * 0 + shTi r β θ m x * 0 ^ 2) = _
  have h2 : m x * (m x)⁻¹ = 1 := mul_inv_cancel₀ hm
  unfold shPi shTi
  rw [div_eq_mul_inv, ← inv_pow]
  generalize (m x)⁻¹ = n at *
  generalize (r x)⁻¹ = b
  linear_combination (b ^ 2 * (cosh (2 * β x) + sinh (2 * β x) * cos (2 * θ x)) * Wu ^ 2
    * (m x * n + 1)) * h2

/-- 鍵 B（定理・重）：Einstein–Yang–Mills の uu 成分 G_uu = 2l² T_uu は、拘束
    r_uu − f_u r_u + r(β_u² + sinh²(2β)θ_u²) + l² r T_uu = 0 と同値。T_uu はどんな場でもよい。
    仮定：`raychaudhuri` と同じ -/
theorem constraint_uu_general (l : ℝ) (f r β θ m : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : ContDiff ℝ 2 (fun τ => f (Function.update x 0 τ)))
    (hr : ContDiff ℝ 2 (fun τ => r (Function.update x 0 τ)))
    (hβ : ContDiff ℝ 2 (fun τ => β (Function.update x 0 τ)))
    (hθ : ContDiff ℝ 2 (fun τ => θ (Function.update x 0 τ)))
    (hpos : ∀ y, 0 < r y) (hm0 : m x ≠ 0) (hm : ∀ y τ, m (Function.update y 0 τ) = m y)
    (Tuu : ℝ) :
    einF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0 = 2 * l ^ 2 * Tuu ↔
      pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x
        + r x * (pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2) + l ^ 2 * r x * Tuu = 0 := by
  have h0 : shapeG f r β θ m x 0 0 = 0 := rfl
  rw [einF_eq, h0, mul_zero, zero_mul, sub_zero, raychaudhuri f r β θ m x hf hr hβ hθ hpos hm0 hm]
  have hx := (hpos x).ne'
  generalize pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x = D
  generalize pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2 = σ
  have e : 2 / r x * r x = 2 := div_mul_cancel₀ _ hx
  constructor
  · intro h
    linear_combination (-(r x) / 2) * h + (-(D / 2)) * e
  · intro h
    refine mul_right_cancel₀ hx ?_
    linear_combination (-2) * h - D * e

/-- 鍵 B の結論（定理・重）：磁気の ansatz の場では、G_uu = 2l² T_uu は
      r_uu − f_u r_u + r(β_u² + sinh²(2β)θ_u²) + 2l² cosh(2β) W_u²/r = 0
    と同値で、このとき r_uu − f_u r_u ≤ 0。形の変化と W_u² は同じ符号で入る。
    W の値の微分は実際の偏微分。仮定：`raychaudhuri` と同じ -/
theorem constraint_uu (l : ℝ) (f r β θ m W : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (v : ℝ)
    (hf : ContDiff ℝ 2 (fun τ => f (Function.update x 0 τ)))
    (hr : ContDiff ℝ 2 (fun τ => r (Function.update x 0 τ)))
    (hβ : ContDiff ℝ 2 (fun τ => β (Function.update x 0 τ)))
    (hθ : ContDiff ℝ 2 (fun τ => θ (Function.update x 0 τ)))
    (hpos : ∀ y, 0 < r y) (hm0 : m x ≠ 0) (hm : ∀ y τ, m (Function.update y 0 τ) = m y) :
    (einF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0
        = 2 * l ^ 2 * ymT (shapeG f r β θ m x) (shapeGi f r β θ m x)
            (ymF (W x) (pd 0 W x) (pd 1 W x) (m x) v) 0 0 ↔
      pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x
        + (r x * (pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2)
          + 2 * l ^ 2 * cosh (2 * β x) * pd 0 W x ^ 2 / r x) = 0) ∧
    (einF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0
        = 2 * l ^ 2 * ymT (shapeG f r β θ m x) (shapeGi f r β θ m x)
            (ymF (W x) (pd 0 W x) (pd 1 W x) (m x) v) 0 0 →
      pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x ≤ 0) := by
  have hx := hpos x
  have hiff : einF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0
        = 2 * l ^ 2 * ymT (shapeG f r β θ m x) (shapeGi f r β θ m x)
            (ymF (W x) (pd 0 W x) (pd 1 W x) (m x) v) 0 0 ↔
      pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x
        + (r x * (pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2)
          + 2 * l ^ 2 * cosh (2 * β x) * pd 0 W x ^ 2 / r x) = 0 := by
    rw [constraint_uu_general l f r β θ m x hf hr hβ hθ hpos hm0 hm,
      ymT_uu_ansatz f r β θ m x hm0]
    have e : l ^ 2 * r x * (2 * cosh (2 * β x) * pd 0 W x ^ 2 / r x ^ 2)
        = 2 * l ^ 2 * cosh (2 * β x) * pd 0 W x ^ 2 / r x := by
      have := hx.ne'
      field_simp
      ring1
    rw [e, add_assoc]
  refine ⟨hiff, fun h => ?_⟩
  have h1 := hiff.1 h
  have h2 : 0 ≤ r x * (pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2)
      + 2 * l ^ 2 * cosh (2 * β x) * pd 0 W x ^ 2 / r x := by
    have := Real.cosh_pos (2 * β x)
    positivity
  linarith

end CFT.NullSplit
