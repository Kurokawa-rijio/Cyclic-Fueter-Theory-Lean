/-
  XV.27（7）：縮約した系の整合性。すべて実際の関数の微分についての主張。

  開集合 U の上で発展の方程式 `Evol2`（Dirac 場、W、r、ω）が成り立つとき、U の各点で
  1. フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0（`number_conserved`）。
  2. ∂_vτ = (μ_uB − μB_u)/4（`tau_v`）。
  3. 源 A = ℓ²Ω(1 − W²)²/(2r²) + μB/4、 B₀ = 2ℓ²W_u²/r + τ/r、 D = ℓ²Ω(1 − W²)²/r⁴ + μB/(2r²) は
     XV.23 の保存則 r ∂_vB₀ + B₀r_v + ∂_uA − ω_uA + rDr_u = 0 をみたす（`source_conservation`）。
  4. 拘束 C = r_uu − ω_ur_u + B₀ について ∂_v(rC) = 0（`constraint_transport`）。したがって v = v₀ で C = 0 なら
     v₀ から先の v の線分の上で C = 0（`constraint_preserved`）。
  5. u と v、a と b を入れ替えた同じ主張で、もう一つの拘束も保たれる（`constraint_preserved_vv`）。
  仮定：r は C³ 級、ω, W, a, b は C² 級、U で r ≠ 0、ℓ ≠ 0。
-/
import CFT.Spherical.EYMDReduction
import CFT.Spherical.SphericalDiracThermoClose
import Mathlib.Analysis.Calculus.MeanValue

namespace CFT.EYMD -- 縮約した系の整合性（XV.27、鍵 K2）

open Real Set Filter Topology

variable {U : Set (ℝ × ℝ)} {l : ℝ} {r w W : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℂ}

/-- 補題（軽）：実部の微分 -/
theorem D1.re {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {x y : ℂ} (h : D1 f p x y) : D1 (fun q => (f q).re) p x.re y.re :=
  h.clm Complex.reCLM

/-- 補題（軽）：虚部の微分 -/
theorem D1.im {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {x y : ℂ} (h : D1 f p x y) : D1 (fun q => (f q).im) p x.im y.im :=
  h.clm Complex.imCLM

/-- 補題（軽）：近くで等しい関数の偏微分は等しい -/
theorem du_dv_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × ℝ → E} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) :
    du f p = du g p ∧ dv f p = dv g p := by
  unfold du dv
  rw [h.fderiv_eq]
  exact ⟨rfl, rfl⟩

/-- 補題（軽）：U で等しい関数は U の点の近くで等しい -/
theorem near_eq {E : Type*} (hU : IsOpen U) {f g : ℝ × ℝ → E} (h : ∀ q ∈ U, f q = g q) {p : ℝ × ℝ} (hp : p ∈ U) : f =ᶠ[𝓝 p] g := by
  filter_upwards [hU.mem_nhds hp] with q hq
  exact h q hq

/-! ### 1. フェルミオン数の保存 -/

/-- 補題（中）：|f|² の微分 -/
theorem normSq_D1 {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {x y : ℂ} (h : D1 f p x y) : D1 (fun q => Complex.normSq (f q)) p
    (2 * ((f p).re * x.re + (f p).im * x.im)) (2 * ((f p).re * y.re + (f p).im * y.im)) := by
  have e : (fun q => Complex.normSq (f q)) = fun q => (f q).re * (f q).re + (f q).im * (f q).im :=
    funext fun q => Complex.normSq_apply _
  rw [e]
  exact ((h.re.mul h.re).add (h.im.mul h.im)).congr (by ring1) (by ring1)

/-- 定理（中）：フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0。仮定：p で a_v = −iμb、b_u = −iμa、a, b は微分可能 -/
theorem number_conserved {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (e1 : dv a p = -(Complex.I * mu r w W p * b p)) (e2 : du b p = -(Complex.I * mu r w W p * a p)) :
    dv (fun q => Complex.normSq (a q)) p + du (fun q => Complex.normSq (b q)) p = 0 := by
  rw [(normSq_D1 (D1.of_diff ha)).2.2, (normSq_D1 (D1.of_diff hb)).2.1, e1, e2]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring1

/-! ### 2. τ の微分 -/

/-- 補題（中）：ν の微分 ν_u = ν(ω_u/2 − r_u/r)。仮定：r ≠ 0 -/
theorem nu_D1 {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (hw : DifferentiableAt ℝ w p) (hr0 : r p ≠ 0) :
    D1 (nu r w) p (nu r w p * (du w p / 2 - du r p / r p)) (nu r w p * (dv w p / 2 - dv r p / r p)) := by
  have hq : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have e : nu r w = fun q => (√2)⁻¹ * Real.exp ((1 / 2) * w q) * (r q)⁻¹ := by
    funext q
    unfold nu
    rw [div_eq_mul_inv (Real.exp (w q / 2)), mul_inv, show (1 / 2) * w q = w q / 2 by ring1]
    ring1
  have k := (((D1.const ((√2)⁻¹ : ℝ) p).mul ((D1.const ((1 / 2) : ℝ) p).mul (D1.of_diff hw)).exp).mul ((D1.of_diff hr).inv hr0))
  rw [e]
  refine k.congr ?_ ?_
  · try beta_reduce
    first | ring1 | (field_simp; ring1)
  · try beta_reduce
    first | ring1 | (field_simp; ring1)

/-- 補題（中）：μ = Wν の微分 -/
theorem mu_D1 {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (hw : DifferentiableAt ℝ w p) (hW : DifferentiableAt ℝ W p)
    (hr0 : r p ≠ 0) : D1 (mu r w W) p (du W p * nu r w p + W p * (nu r w p * (du w p / 2 - du r p / r p)))
      (dv W p * nu r w p + W p * (nu r w p * (dv w p / 2 - dv r p / r p))) :=
  (D1.of_diff hW).mul (nu_D1 hr hw hr0)

/-- 補題（中）：B = 2Re(āb) の微分 -/
theorem BB_D1 {p : ℝ × ℝ} {a1 a2 b1 b2 : ℂ} (ha : D1 a p a1 a2) (hb : D1 b p b1 b2) : D1 (BB a b) p
    (2 * (a1.re * (b p).re + (a p).re * b1.re + (a1.im * (b p).im + (a p).im * b1.im)))
    (2 * (a2.re * (b p).re + (a p).re * b2.re + (a2.im * (b p).im + (a p).im * b2.im))) := by
  have e : BB a b = fun q => (fun _ => (2 : ℝ)) q * ((a q).re * (b q).re + (a q).im * (b q).im) := funext fun q => BB_eq a b q
  rw [e]
  exact ((D1.const (2 : ℝ) p).mul ((ha.re.mul hb.re).add (ha.im.mul hb.im))).congr (by ring1) (by ring1)

/-- 補題（重）：a_v = −iμb のもとで (a_u)_v = −i(μ_ub + μb_u)。仮定：U で a_v = −iμb、a は C² 級 -/
theorem a_uv (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U) (hw : ContDiffOn ℝ 1 w U) (hW : ContDiffOn ℝ 1 W U) (ha : ContDiffOn ℝ 2 a U)
    (hb : ContDiffOn ℝ 1 b U) (hr0 : ∀ q ∈ U, r q ≠ 0) (e1 : ∀ q ∈ U, dv a q = -(Complex.I * mu r w W q * b q)) {p : ℝ × ℝ}
    (hp : p ∈ U) : dv (du a) p = -(Complex.I * (du (mu r w W) p * b p + mu r w W p * du b p)) := by
  have dm := mu_D1 (diff_C1 hU hr hp) (diff_C1 hU hw hp) (diff_C1 hU hW hp) (hr0 p hp)
  have dm' := D1.of_diff dm.1
  have e : dv a =ᶠ[𝓝 p] fun q => mu r w W q • ((-Complex.I) * b q) := by
    refine near_eq hU (fun q hq => ?_) hp
    rw [e1 q hq, Complex.real_smul]
    ring1
  have db : D1 (fun q => (-Complex.I) * b q) p ((-Complex.I) * du b p) ((-Complex.I) * dv b p) := by
    have h := (D1.of_diff (diff_C1 hU hb hp)).1.hasFDerivAt.const_mul (-Complex.I)
    refine D1.of_has h ?_ ?_
    · rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl
    · rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl
  rw [← dudv_symm hU ha hp, (du_dv_congr e).1, (dm'.smul db).2.1, Complex.real_smul, Complex.real_smul]
  ring1

/-- 定理（重）：τ_v = (μ_uB − μB_u)/4（実際の関数の微分）。仮定：U で a_v = −iμb、b_u = −iμa、a は C² 級、b, r, ω, W は C¹ 級、r ≠ 0 -/
theorem tau_v (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U) (hw : ContDiffOn ℝ 1 w U) (hW : ContDiffOn ℝ 1 W U) (ha : ContDiffOn ℝ 2 a U)
    (hb : ContDiffOn ℝ 1 b U) (hr0 : ∀ q ∈ U, r q ≠ 0) (e1 : ∀ q ∈ U, dv a q = -(Complex.I * mu r w W q * b q))
    (e2 : ∀ q ∈ U, du b q = -(Complex.I * mu r w W q * a q)) {p : ℝ × ℝ} (hp : p ∈ U) :
    DifferentiableAt ℝ (tauU a) p ∧
      dv (tauU a) p = (du (mu r w W) p * BB a b p - mu r w W p * du (BB a b) p) / 4 := by
  have a0 := D1.of_diff (diff_C1 hU (ha.of_le (by norm_num)) hp)
  have b0 := D1.of_diff (diff_C1 hU hb hp)
  have au := D1.of_diff (diff_C1 hU (du_C1 hU ha) hp)
  have k := (D1.const ((1 / 2) : ℝ) p).mul ((a0.im.mul au.re).sub (a0.re.mul au.im))
  have k' : D1 (tauU a) p _ _ := k
  refine ⟨k'.1, ?_⟩
  rw [k'.2.2, (BB_D1 a0 b0).2.1, a_uv hU hr hw hW ha hb hr0 e1 hp, e1 p hp, e2 p hp, BB_eq]
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring1

/-! ### 3. 源の保存則 -/

/-- r の式の源 A = ℓ²Ω(1 − W²)²/(2r²) + μB/4（定義） -/
noncomputable def srcA (l : ℝ) (r w W : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ :=
  l ^ 2 * Om w q * (1 - W q ^ 2) ^ 2 / (2 * r q ^ 2) + mu r w W q * BB a b q / 4

/-- 拘束の源 B₀ = 2ℓ²W_u²/r + τ/r（定義） -/
noncomputable def srcB (l : ℝ) (r W : ℝ × ℝ → ℝ) (a : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ := 2 * l ^ 2 * du W q ^ 2 / r q + tauU a q / r q

/-- ω の式の源 D = ℓ²Ω(1 − W²)²/r⁴ + μB/(2r²)（定義） -/
noncomputable def srcD (l : ℝ) (r w W : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ :=
  l ^ 2 * Om w q * (1 - W q ^ 2) ^ 2 / r q ^ 4 + mu r w W q * BB a b q / (2 * r q ^ 2)

set_option maxHeartbeats 0 in
/-- 補題（重）：源 A の ∂_u の値。仮定：p で微分可能、r ≠ 0 -/
theorem srcA_u {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (hw : DifferentiableAt ℝ w p) (hW : DifferentiableAt ℝ W p)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hr0 : r p ≠ 0) : DifferentiableAt ℝ (srcA l r w W a b) p ∧
    du (srcA l r w W a b) p = Om w p * du w p * l ^ 2 * (1 - W p ^ 2) ^ 2 / (2 * r p ^ 2)
      - 2 * Om w p * l ^ 2 * W p * du W p * (1 - W p ^ 2) / r p ^ 2 - Om w p * l ^ 2 * (1 - W p ^ 2) ^ 2 * du r p / r p ^ 3
      + (du (mu r w W) p * BB a b p + W p * nu r w p * du (BB a b) p) / 4 := by
  have r0 := D1.of_diff hr
  have W0 := D1.of_diff hW
  have m0 := D1.of_diff (mu_D1 hr hw hW hr0).1
  have B0 := D1.of_diff (BB_D1 (D1.of_diff ha) (D1.of_diff hb)).1
  have o : D1 (fun q => 1 - W q * W q) p _ _ := (D1.const (1 : ℝ) p).sub (W0.mul W0)
  have k := (((D1.const (l ^ 2 / 2) p).mul (Om_D1 hw)).mul ((o.mul o).mul ((r0.mul r0).inv (mul_ne_zero hr0 hr0)))).add
    ((D1.const ((1 / 4) : ℝ) p).mul (m0.mul B0))
  have e : srcA l r w W a b = fun q => l ^ 2 / 2 * Om w q * ((1 - W q * W q) * (1 - W q * W q) * (r q * r q)⁻¹)
      + 1 / 4 * (mu r w W q * BB a b q) := by
    funext q
    unfold srcA
    ring1
  rw [e]
  refine ⟨k.1, k.2.1.trans ?_⟩
  have hm : mu r w W p = W p * nu r w p := rfl
  rw [hm]
  try beta_reduce
  generalize du (mu r w W) p = M
  generalize du (BB a b) p = N
  field_simp
  ring1

set_option maxHeartbeats 0 in
/-- 補題（重）：源 B₀ の ∂_v の値。仮定：p で微分可能、r ≠ 0 -/
theorem srcB_v {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (hW : DifferentiableAt ℝ (du W) p) (ht : DifferentiableAt ℝ (tauU a) p)
    (hr0 : r p ≠ 0) : DifferentiableAt ℝ (srcB l r W a) p ∧
    dv (srcB l r W a) p = 4 * l ^ 2 * du W p * dv (du W) p / r p - 2 * l ^ 2 * du W p ^ 2 * dv r p / r p ^ 2
      + dv (tauU a) p / r p - tauU a p * dv r p / r p ^ 2 := by
  have W0 := D1.of_diff hW
  have t0 := D1.of_diff ht
  have k := (((D1.const (2 * l ^ 2) p).mul (W0.mul W0)).add t0).mul ((D1.of_diff hr).inv hr0)
  have e : srcB l r W a = fun q => (2 * l ^ 2 * (du W q * du W q) + tauU a q) * (r q)⁻¹ := by
    funext q
    unfold srcB
    ring1
  rw [e]
  refine ⟨k.1, k.2.2.trans ?_⟩
  try beta_reduce
  field_simp
  ring1

/-- 定理（重）：縮約した系の源は XV.23 の保存則をみたす：r ∂_vB₀ + B₀r_v + ∂_uA − ω_uA + rDr_u = 0（実際の関数の微分）。
    仮定：U で発展の方程式、r, ω は C¹ 級、W, a は C² 級、b は C¹ 級、r ≠ 0、ℓ ≠ 0 -/
theorem source_conservation (hU : IsOpen U) (hl : l ≠ 0) (hr : ContDiffOn ℝ 1 r U) (hw : ContDiffOn ℝ 1 w U)
    (hW : ContDiffOn ℝ 2 W U) (ha : ContDiffOn ℝ 2 a U) (hb : ContDiffOn ℝ 1 b U) (hr0 : ∀ q ∈ U, r q ≠ 0)
    (H : ∀ q ∈ U, Evol2 l r w W a b q) {p : ℝ × ℝ} (hp : p ∈ U) :
    r p * dv (srcB l r W a) p + srcB l r W a p * dv r p + du (srcA l r w W a b) p - du w p * srcA l r w W a b p
      + r p * srcD l r w W a b p * du r p = 0 := by
  have hW1 := hW.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have ha1 := ha.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have r0 := hr0 p hp
  have hO : Om w p ≠ 0 := (Om_pos w p).ne'
  obtain ⟨tdiff, tv⟩ := tau_v hU hr hw hW1 ha hb hr0 (fun q hq => (H q hq).1) (fun q hq => (H q hq).2.1) hp
  have mu1 := (mu_D1 (diff_C1 hU hr hp) (diff_C1 hU hw hp) (diff_C1 hU hW1 hp) r0).2.1
  have A1 := (srcA_u (l := l) (diff_C1 hU hr hp) (diff_C1 hU hw hp) (diff_C1 hU hW1 hp) (diff_C1 hU ha1 hp) (diff_C1 hU hb hp) r0).2
  have B1 := (srcB_v (l := l) (diff_C1 hU hr hp) (diff_C1 hU (du_C1 hU hW) hp) tdiff r0).2
  have hq : Om w p * du w p / Om w p = du w p := by rw [mul_comm, mul_div_assoc, div_self hO, mul_one]
  have k := CFT.SC.sc_conservation (r p) (du r p) (dv r p) (Om w p) (Om w p * du w p) (W p) (du W p) (dv (du W) p) l (nu r w p)
    (BB a b p) (du (BB a b) p) (tauU a p) (dv (tauU a) p) (du (mu r w W) p) r0 hO hl
    (by
      rw [mu1, hq])
    (by
      rw [(H p hp).2.2.1])
    (by
      rw [tv]
      rfl)
  rw [hq] at k
  rw [A1, B1]
  unfold srcA srcB srcD
  have hm : mu r w W p = W p * nu r w p := rfl
  rw [hm]
  linear_combination k

/-! ### 4. 拘束の伝播 -/

/-- 補題（中）：r の式の微分から得る r_uuv の式：r r_uuv + 2r_ur_uv + r_uur_v + Ω_u/2 = ∂_uA。
    仮定：U で r の式、r は C³ 級、ω は C¹ 級、A は p で微分可能 -/
theorem r_uuv (hU : IsOpen U) (hr : ContDiffOn ℝ 3 r U) (hw : ContDiffOn ℝ 1 w U) {A : ℝ × ℝ → ℝ}
    (er : ∀ q ∈ U, r q * dv (du r) q + du r q * dv r q + Om w q / 2 = A q) {p : ℝ × ℝ} (hp : p ∈ U) :
    r p * dv (du (du r)) p + 2 * du r p * dv (du r) p + du (du r) p * dv r p + Om w p * du w p / 2 = du A p := by
  have hr2 := hr.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hdu : ContDiffOn ℝ 2 (du r) U := (hr.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  obtain ⟨r0, ru, rv⟩ := jet_D1 hU hr2 hp
  have ruv := D1.of_diff (diff_C1 hU (dv_C1 hU hdu) hp)
  have k := (((r0.mul ruv).add (ru.mul rv)).add ((Om_D1 (diff_C1 hU hw hp)).mul (D1.const ((1 / 2) : ℝ) p)))
  have e : A =ᶠ[𝓝 p] fun q => r q * dv (du r) q + du r q * dv r q + Om w q * (1 / 2) := by
    refine near_eq hU (fun q hq => ?_) hp
    rw [← er q hq]
    ring1
  rw [(du_dv_congr e).1, k.2.1, dudv_symm hU hdu hp]
  ring1

/-- 定理（重）：拘束の輸送 ∂_v(r C) = 0（C = r_uu − ω_ur_u + 2ℓ²W_u²/r + τ/r、実際の関数の微分）。
    仮定：U で発展の方程式、r は C³ 級、ω, W, a は C² 級、b は C¹ 級、r ≠ 0、ℓ ≠ 0 -/
theorem constraint_transport (hU : IsOpen U) (hl : l ≠ 0) (hr : ContDiffOn ℝ 3 r U) (hw : ContDiffOn ℝ 2 w U)
    (hW : ContDiffOn ℝ 2 W U) (ha : ContDiffOn ℝ 2 a U) (hb : ContDiffOn ℝ 1 b U) (hr0 : ∀ q ∈ U, r q ≠ 0)
    (H : ∀ q ∈ U, Evol2 l r w W a b q) {p : ℝ × ℝ} (hp : p ∈ U) :
    DifferentiableAt ℝ (fun q => r q * Cuu l r w W a q) p ∧ dv (fun q => r q * Cuu l r w W a q) p = 0 := by
  have hr2 := hr.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hr1 := hr.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hw1 := hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hW1 := hW.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hdu : ContDiffOn ℝ 2 (du r) U := (hr.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have r0' := hr0 p hp
  have cons := source_conservation hU hl hr1 hw1 hW ha hb hr0 H hp
  have R := r_uuv hU hr hw1 (A := srcA l r w W a b) (fun q hq => (H q hq).2.2.2.1) hp
  have tdiff := (tau_v hU hr1 hw1 hW1 ha hb hr0 (fun q hq => (H q hq).1) (fun q hq => (H q hq).2.1) hp).1
  have Bd := (srcB_v (l := l) (diff_C1 hU hr1 hp) (diff_C1 hU (du_C1 hU hW) hp) tdiff r0').1
  have B0 := D1.of_diff Bd
  obtain ⟨r0, ru, -⟩ := jet_D1 hU hr2 hp
  obtain ⟨-, wu, -⟩ := jet_D1 hU hw hp
  have ruu := D1.of_diff (diff_C1 hU (du_C1 hU hdu) hp)
  have k := r0.mul ((ruu.sub (wu.mul ru)).add B0)
  have e : (fun q => r q * Cuu l r w W a q) = fun q => r q * (du (du r) q - du w q * du r q + srcB l r W a q) := by
    funext q
    unfold Cuu srcB
    ring1
  rw [e]
  refine ⟨k.1, k.2.2.trans ?_⟩
  have er : r p * dv (du r) p + du r p * dv r p + Om w p / 2 = srcA l r w W a b p := (H p hp).2.2.2.1
  have ew : r p * dv (du w) p = -2 * dv (du r) p - r p * srcD l r w W a b p := by
    rw [(H p hp).2.2.2.2]
    unfold srcD
    field_simp
    ring1
  try beta_reduce
  linear_combination cons + R - (du r p) * ew - (du w p) * er

/-- 補題（中）：v 方向の線分の上の微分 -/
theorem line_v {F : ℝ × ℝ → ℝ} {u v : ℝ} (hF : DifferentiableAt ℝ F (u, v)) : HasDerivAt (fun t => F (u, t)) (dv F (u, v)) v := by
  have h : HasDerivAt (fun t : ℝ => ((u, t) : ℝ × ℝ)) (0, 1) v := (hasDerivAt_const v u).prod (hasDerivAt_id v)
  exact HasFDerivAt.comp_hasDerivAt (l := F) (f := fun t : ℝ => ((u, t) : ℝ × ℝ)) v hF.hasFDerivAt h

/-- 定理（重）：拘束の伝播。v = v₀ で拘束 C = 0 なら、U に入る線分 {u} × [v₀, v₁] の上で C = 0。仮定は `constraint_transport` と同じ -/
theorem constraint_preserved (hU : IsOpen U) (hl : l ≠ 0) (hr : ContDiffOn ℝ 3 r U) (hw : ContDiffOn ℝ 2 w U)
    (hW : ContDiffOn ℝ 2 W U) (ha : ContDiffOn ℝ 2 a U) (hb : ContDiffOn ℝ 1 b U) (hr0 : ∀ q ∈ U, r q ≠ 0)
    (H : ∀ q ∈ U, Evol2 l r w W a b q) {u v0 v1 : ℝ} (hK : ∀ v ∈ Icc v0 v1, (u, v) ∈ U) (h0 : Cuu l r w W a (u, v0) = 0) :
    ∀ v ∈ Icc v0 v1, Cuu l r w W a (u, v) = 0 := by
  have D : ∀ v ∈ Icc v0 v1, HasDerivAt (fun t => r (u, t) * Cuu l r w W a (u, t)) 0 v := by
    intro v hv
    obtain ⟨d, e⟩ := constraint_transport hU hl hr hw hW ha hb hr0 H (hK v hv)
    have k := line_v d
    rw [e] at k
    exact k
  have c := constant_of_has_deriv_right_zero (f := fun t => r (u, t) * Cuu l r w W a (u, t)) (a := v0) (b := v1)
    (fun v hv => (D v hv).continuousAt.continuousWithinAt) (fun v hv => (D v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
  intro v hv
  have k : r (u, v) * Cuu l r w W a (u, v) = r (u, v0) * Cuu l r w W a (u, v0) := c v hv
  rw [h0, mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (hr0 _ (hK v hv))

/-! ### 5. もう一つの拘束（u と v の入れ替え） -/

/-- u と v を入れ替えた関数（定義） -/
def sw {E : Type*} (f : ℝ × ℝ → E) (q : ℝ × ℝ) : E := f (q.2, q.1)

/-- 補題（中）：入れ替えた関数の偏微分 -/
theorem sw_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × ℝ → E) :
    du (sw f) = sw (dv f) ∧ dv (sw f) = sw (du f) := by
  have h : ∀ q, fderiv ℝ (sw f) q = (fderiv ℝ f (q.2, q.1)).comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    fun q => (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).comp_right_fderiv (f := f) (x := q)
  constructor
  · funext q
    show fderiv ℝ (sw f) q (1, 0) = fderiv ℝ f (q.2, q.1) (0, 1)
    rw [h q]
    rfl
  · funext q
    show fderiv ℝ (sw f) q (0, 1) = fderiv ℝ f (q.2, q.1) (1, 0)
    rw [h q]
    rfl

/-- 補題（軽）：入れ替えた関数の滑らかさ -/
theorem sw_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (sw f) {q | (q.2, q.1) ∈ U} :=
  hf.comp (contDiff_snd.prod contDiff_fst).contDiffOn fun _ h => h

/-- 定理（重）：もう一つの拘束 r_vv − ω_vr_v + 2ℓ²W_v²/r + τ′/r の伝播（u 方向）。u = u₀ で 0 なら U に入る線分 [u₀, u₁] × {v} の上で 0。
    仮定：U で発展の方程式、r は C³ 級、ω, W, b は C² 級、a は C¹ 級、r ≠ 0、ℓ ≠ 0 -/
theorem constraint_preserved_vv (hU : IsOpen U) (hl : l ≠ 0) (hr : ContDiffOn ℝ 3 r U) (hw : ContDiffOn ℝ 2 w U)
    (hW : ContDiffOn ℝ 2 W U) (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 2 b U) (hr0 : ∀ q ∈ U, r q ≠ 0)
    (H : ∀ q ∈ U, Evol2 l r w W a b q) {u0 u1 v : ℝ} (hK : ∀ u ∈ Icc u0 u1, (u, v) ∈ U) (h0 : Cvv l r w W b (u0, v) = 0) :
    ∀ u ∈ Icc u0 u1, Cvv l r w W b (u, v) = 0 := by
  have hc : Continuous fun q : ℝ × ℝ => ((q.2, q.1) : ℝ × ℝ) := continuous_snd.prod_mk continuous_fst
  have hV : IsOpen {q : ℝ × ℝ | (q.2, q.1) ∈ U} := hU.preimage hc
  have hr2 := hr.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have HS : ∀ q ∈ {q : ℝ × ℝ | (q.2, q.1) ∈ U}, Evol2 l (sw r) (sw w) (sw W) (sw b) (sw a) q := by
    intro q hq
    obtain ⟨g1, g2, g3, g4, g5⟩ := H (q.2, q.1) hq
    have sB : BB (sw b) (sw a) q = BB a b (q.2, q.1) := by
      rw [BB_eq, BB_eq]
      show 2 * ((b (q.2, q.1)).re * (a (q.2, q.1)).re + (b (q.2, q.1)).im * (a (q.2, q.1)).im) = _
      ring1
    have m2 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → dv (du (sw f)) q = dv (du f) (q.2, q.1) := by
      intro f hf
      rw [(sw_deriv f).1, (sw_deriv (dv f)).2]
      exact dudv_symm hU hf hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [(sw_deriv b).2]
      exact g2
    · rw [(sw_deriv a).1]
      exact g1
    · rw [m2 hW, sB]
      exact g3
    · rw [m2 hr2, sB, (sw_deriv r).1, (sw_deriv r).2]
      show r (q.2, q.1) * dv (du r) (q.2, q.1) + dv r (q.2, q.1) * du r (q.2, q.1) + Om w (q.2, q.1) / 2 = _
      rw [mul_comm (dv r (q.2, q.1))]
      exact g4
    · rw [m2 hw, m2 hr2, sB]
      exact g5
  have sC : ∀ q, Cuu l (sw r) (sw w) (sw W) (sw b) q = Cvv l r w W b (q.2, q.1) := by
    intro q
    unfold Cuu tauU
    rw [(sw_deriv r).1, (sw_deriv (dv r)).1, (sw_deriv w).1, (sw_deriv W).1, (sw_deriv b).1]
    rfl
  intro u hu
  have k := constraint_preserved hV hl (sw_C hr) (sw_C hw) (sw_C hW) (sw_C hb) (sw_C ha) (fun q hq => hr0 _ hq) HS (u := v)
    (v0 := u0) (v1 := u1) (fun t ht => hK t ht) ((sC (v, u0)).trans h0) u hu
  exact (sC (v, u)).symm.trans k

end CFT.EYMD
