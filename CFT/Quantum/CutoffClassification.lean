/-
  XV.13 の部品：切断（Wick の引き算）の選び方の分類。

  拘束の代数が閉じる条件（U の重みの式。`ShiftMatterModel.cu_weight`）
      ∂_ρU + α∂_XU − (ħ/4π)∂_φ²U = 2U、α = ħ/24π、φ = √2 ℓW
  の解のうち、古典の U と同じ形で、Wick の引き算の大きさだけが違う族
      U_s = e^{2ρ}/√(2Y)·(−½ + ℓ²Q(τ, W)/4Y)、Y = X − αρ、τ = ħ(ρ + s(Y))/4πℓ²
  を調べる（X = r²/2、e^{2ρ} = Λ²r）。
  1. `weight_any`：どんな関数 s でも重みの式が成り立つ。代数が決めるのは ρ への依存（長さを e^ρ で測ること）で、s(X) は決まらない
  2. `classical_any`：s が X で連続なら、ħ → 0 で古典の U に戻る。だから古典極限でも s は決まらない
  3. `minimal_iff`：ρ = 0 での U が ħ を含まない古典の U に等しいのは、s ≡ 0 のときだけ
  4. `frame_dx`：r を座標にとる切り口（Λ² = 1/F、F = 2μ/r）では e^ρ = √(2/μ)·(r/2) = √(2/μ)·dx/dr（x = r²/4）。
     e^ρ で測った長さは、μ の因子を除いて x の長さで、r による余分な因子は出ない
  5. `cutoff_factor`：切断の長さを λ 倍にすると、ρ が ρ − ln λ に替わる。つまり s = −ln λ

  帰結（文章）：x について等間隔な切断は、代数が閉じることと古典極限からは導けない。
  注意：1 は「任意の s で成り立つ」向きだけ。`ShiftMatter` の閉包に使うには、s は正則（複素微分可能）でなければならない。
  ρ は長さの単位で定数だけずれるので、3 の「ρ = 0」は基準の選び方による。

  断り：1〜3 は上の形の族の中での分類で、重みの式のすべての解の分類ではない（ρ = 0 での U を任意に選べば、ほかの解もある）。
  s ≡ 0（ħ を含む関数を手で足さない）を採るのは選択で、代数や古典極限から導いたのではない。μ = r/2 − M は場によって変わる量で、
  首で 0 になる。だから s ≡ 0 としても、
  そこから「x について等間隔」は出ない。切断を数（場によらない量）にするために √(2/μ) を定数とみなす段は、ここでは正当化していない。
-/
import CFT.Quantum.FreeFieldForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace CFT.CutoffClass

open Real Filter Topology

/-- Y = X − ħρ/24π -/
noncomputable def Y (hb ρ X : ℝ) : ℝ := X - hb / (24 * π) * ρ

/-- Wick の引き算の大きさ -/
noncomputable def tau (hb l : ℝ) (s : ℝ → ℝ) (ρ X : ℝ) : ℝ := hb * (ρ + s (Y hb ρ X)) / (4 * π * l ^ 2)

/-- (1 − W²)² の Wick 積 -/
def Q (t W : ℝ) : ℝ := 1 - 2 * (W ^ 2 + t) + W ^ 4 + 6 * t * W ^ 2 + 3 * t ^ 2

/-- s をもつ U -/
noncomputable def Us (hb l : ℝ) (s : ℝ → ℝ) (ρ X W : ℝ) : ℝ :=
  exp (2 * ρ) / √(2 * Y hb ρ X) * (-(1 / 2) + l ^ 2 * Q (tau hb l s ρ X) W / (4 * Y hb ρ X))

/-- W についての 1 階と 2 階の微分 -/
noncomputable def UW (hb l : ℝ) (s : ℝ → ℝ) (ρ X W : ℝ) : ℝ :=
  exp (2 * ρ) / √(2 * Y hb ρ X) * (l ^ 2 * (-4 * W + 4 * W ^ 3 + 12 * tau hb l s ρ X * W) / (4 * Y hb ρ X))

noncomputable def UWW (hb l : ℝ) (s : ℝ → ℝ) (ρ X W : ℝ) : ℝ :=
  exp (2 * ρ) / √(2 * Y hb ρ X) * (l ^ 2 * (-4 + 12 * W ^ 2 + 12 * tau hb l s ρ X) / (4 * Y hb ρ X))

theorem Us_W (hb l : ℝ) (s : ℝ → ℝ) (ρ X W : ℝ) :
    HasDerivAt (Us hb l s ρ X) (UW hb l s ρ X W) W ∧ HasDerivAt (UW hb l s ρ X) (UWW hb l s ρ X W) W := by
  have h1 := hasDerivAt_id W
  have h2 := hasDerivAt_pow 2 W
  have h3 := hasDerivAt_pow 3 W
  have h4 := hasDerivAt_pow 4 W
  constructor
  · have hq : HasDerivAt (Q (tau hb l s ρ X)) (-4 * W + 4 * W ^ 3 + 12 * tau hb l s ρ X * W) W := by
      have := ((((h2.add_const (tau hb l s ρ X)).const_mul 2).const_sub 1).add h4).add (h2.const_mul (6 * tau hb l s ρ X))
      have := this.add_const (3 * tau hb l s ρ X ^ 2)
      convert this using 1
      norm_num
      ring
    exact (((hq.const_mul (l ^ 2)).div_const (4 * Y hb ρ X)).const_add (-(1 / 2))).const_mul (exp (2 * ρ) / √(2 * Y hb ρ X))
  · have hq : HasDerivAt (fun W : ℝ => -4 * W + 4 * W ^ 3 + 12 * tau hb l s ρ X * W) (-4 + 12 * W ^ 2 + 12 * tau hb l s ρ X) W := by
      have := ((h1.const_mul (-4)).add (h3.const_mul 4)).add (h1.const_mul (12 * tau hb l s ρ X))
      convert this using 1
      norm_num
      ring
    exact ((hq.const_mul (l ^ 2)).div_const (4 * Y hb ρ X)).const_mul (exp (2 * ρ) / √(2 * Y hb ρ X))

/-- どんな s でも、代数が閉じる条件（重みの式）が成り立つ。左辺は (∂_ρ + α∂_X)U、∂_φ² = ∂_W²/2ℓ² -/
theorem weight_any {l : ℝ} (hl : l ≠ 0) (hb : ℝ) (s : ℝ → ℝ) (ρ X W : ℝ) :
    HasDerivAt (fun t : ℝ => Us hb l s (ρ + t) (X + hb / (24 * π) * t) W)
      (2 * Us hb l s ρ X W + hb / (4 * π) * (UWW hb l s ρ X W / (2 * l ^ 2))) 0 := by
  have hp : π ≠ 0 := pi_ne_zero
  have hY : ∀ t, Y hb (ρ + t) (X + hb / (24 * π) * t) = Y hb ρ X := fun t => by unfold Y; ring
  have ht : ∀ t, tau hb l s (ρ + t) (X + hb / (24 * π) * t) = tau hb l s ρ X + hb / (4 * π * l ^ 2) * t := fun t => by
    unfold tau; rw [hY]; ring
  have e : (fun t : ℝ => Us hb l s (ρ + t) (X + hb / (24 * π) * t) W)
      = fun t => exp (2 * (ρ + t)) / √(2 * Y hb ρ X) * (-(1 / 2) + l ^ 2 * Q (tau hb l s ρ X + hb / (4 * π * l ^ 2) * t) W / (4 * Y hb ρ X)) := by
    funext t
    unfold Us
    rw [hY, ht]
  rw [e]
  have i := hasDerivAt_id (0 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => exp (2 * (ρ + t))) (exp (2 * ρ) * 2) 0 := by
    have := ((i.const_add ρ).const_mul 2).exp
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => tau hb l s ρ X + hb / (4 * π * l ^ 2) * t) (hb / (4 * π * l ^ 2)) 0 := by
    have := (i.const_mul (hb / (4 * π * l ^ 2))).const_add (tau hb l s ρ X)
    simpa using this
  have h3 : HasDerivAt (fun t : ℝ => Q (tau hb l s ρ X + hb / (4 * π * l ^ 2) * t) W)
      (hb / (4 * π * l ^ 2) * (-2 + 6 * W ^ 2 + 6 * tau hb l s ρ X)) 0 := by
    have := ((((h2.const_add (W ^ 2)).const_mul 2).const_sub 1).add_const (W ^ 4)).add ((h2.const_mul 6).mul_const (W ^ 2))
    have := this.add ((h2.pow 2).const_mul 3)
    convert this using 1
    simp
    ring
  have := (h1.div_const (√(2 * Y hb ρ X))).mul (((h3.const_mul (l ^ 2)).div_const (4 * Y hb ρ X)).const_add (-(1 / 2)))
  convert this using 1
  simp only [mul_zero, add_zero]
  unfold Us UWW
  field_simp
  ring

/-- s が連続なら、ħ → 0 で古典の U に戻る -/
theorem classical_any (l : ℝ) {s : ℝ → ℝ} (ρ W : ℝ) {X : ℝ} (hX : 0 < X) (hs : ContinuousAt s X) :
    Tendsto (fun hb => Us hb l s ρ X W) (𝓝 0) (𝓝 (FreeField.Upot l ρ X W)) := by
  have y0 : Y 0 ρ X = X := by unfold Y; simp
  have cY : ContinuousAt (fun hb => Y hb ρ X) 0 := by unfold Y; fun_prop
  have cs : ContinuousAt (fun hb => s (Y hb ρ X)) 0 :=
    ContinuousAt.comp (f := fun hb => Y hb ρ X) (g := s) (by show ContinuousAt s (Y 0 ρ X); rw [y0]; exact hs) cY
  have ct : ContinuousAt (fun hb => tau hb l s ρ X) 0 := by
    unfold tau
    exact (continuousAt_id.mul (continuousAt_const.add cs)).div_const _
  have cQ : ContinuousAt (fun hb => Q (tau hb l s ρ X) W) 0 := by
    unfold Q
    exact (((continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.add ct))).add continuousAt_const).add
      ((continuousAt_const.mul ct).mul continuousAt_const)).add (continuousAt_const.mul (ct.pow 2))
  have n1 : √(2 * Y 0 ρ X) ≠ 0 := by rw [y0]; positivity
  have n2 : 4 * Y 0 ρ X ≠ 0 := by rw [y0]; positivity
  have c : ContinuousAt (fun hb => Us hb l s ρ X W) 0 := by
    unfold Us
    exact (continuousAt_const.div (continuous_sqrt.continuousAt.comp (continuousAt_const.mul cY)) n1).mul
      (continuousAt_const.add ((continuousAt_const.mul cQ).div (continuousAt_const.mul cY) n2))
  have v : Us 0 l s ρ X W = FreeField.Upot l ρ X W := by
    unfold Us FreeField.Upot
    rw [y0]
    unfold tau Q
    simp only [zero_mul, zero_div]
    ring
  rw [← v]
  exact c

/-- ρ = 0 での U が ħ を含まない古典の U に等しいのは、s ≡ 0 のときだけ -/
theorem minimal_iff {hb l : ℝ} (hh : 0 < hb) (hl : 0 < l) (s : ℝ → ℝ) :
    (∀ X W, 0 < X → Us hb l s 0 X W = FreeField.Upot l 0 X W) ↔ ∀ X, 0 < X → s X = 0 := by
  have hp := pi_pos
  have y0 : ∀ X, Y hb 0 X = X := fun X => by unfold Y; ring
  have t0 : ∀ X, tau hb l s 0 X = hb * s X / (4 * π * l ^ 2) := fun X => by unfold tau; rw [y0, zero_add]
  constructor
  · intro h X hX
    have key : ∀ W, Q (tau hb l s 0 X) W = (1 - W ^ 2) ^ 2 := fun W => by
      have h1 := h X W hX
      unfold Us FreeField.Upot at h1
      rw [y0] at h1
      have hne : exp (2 * 0) / √(2 * X) ≠ 0 := by positivity
      have h2 := add_left_cancel (mul_left_cancel₀ hne h1)
      have h4 : (4 * X) ≠ 0 := by positivity
      have h3 := (div_left_inj' h4).mp h2
      exact mul_left_cancel₀ (pow_ne_zero 2 hl.ne') h3
    have k0 := key 0
    have k1 := key 1
    unfold Q at k0 k1
    have ht : tau hb l s 0 X = 0 := by linarith
    rw [t0] at ht
    have : hb * s X = 0 := by
      have hd : 4 * π * l ^ 2 ≠ 0 := by positivity
      simpa [hd] using ht
    exact (mul_eq_zero.mp this).resolve_left hh.ne'
  · intro h X W hX
    unfold Us FreeField.Upot
    rw [y0, t0, h X hX]
    unfold Q
    simp only [mul_zero, zero_div]
    ring

/-- r を座標にとる切り口では、e^ρ は x = r²/4 の長さの √(2/μ) 倍 -/
theorem frame_dx {r μ L : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hL : 0 < L) (hF : L ^ 2 * (2 * μ / r) = 1) :
    HasDerivAt (fun r : ℝ => r ^ 2 / 4) (r / 2) r ∧ exp (log L + log r / 2) = √(2 / μ) * (r / 2) := by
  constructor
  · have := (hasDerivAt_pow 2 r).div_const 4
    convert this using 1
    norm_num
    ring
  · have h1 : exp (log L + log r / 2) ^ 2 = L ^ 2 * r := by
      rw [← FreeField.exp_rho hL hr, ← exp_nat_mul]
      congr 1
    have h2 : (√(2 / μ) * (r / 2)) ^ 2 = L ^ 2 * r := by
      rw [mul_pow, sq_sqrt (by positivity)]
      have : L ^ 2 = r / (2 * μ) := by
        have := hr.ne'
        have := hμ.ne'
        field_simp at hF ⊢
        linarith
      rw [this]
      have := hμ.ne'
      field_simp
      ring
    exact (pow_left_inj₀ (exp_pos _).le (by positivity) two_ne_zero).mp (h1.trans h2.symm)

/-- 切断の長さを λ 倍にすることは、s = −ln λ に当たる -/
theorem cutoff_factor {κ ρ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) :
    log (1 / (lam * (κ * exp (-ρ)))) = log (1 / κ) + (ρ + -log lam) := by
  rw [one_div, one_div, log_inv, log_inv, log_mul hl.ne' (mul_pos hκ (exp_pos _)).ne', log_mul hκ.ne' (exp_pos _).ne', log_exp]
  ring

end CFT.CutoffClass
