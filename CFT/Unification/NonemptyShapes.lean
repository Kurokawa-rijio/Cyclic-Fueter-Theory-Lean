import CFT.Quantum.HiggsCapNeck
import CFT.Quantum.SelfDualUniform
import CFT.Quantum.SphericalReductionIntegral
import CFT.Unification.NonemptyHandF

/-!
# 台帳の定理を、帽子 a = cos η と首 A = cos t、R = 1 に実際にあてはめる

仮定をみたす例には定数や 0 のことがある。ここでは、対象が帽子や首である主な定理について、
その幾何そのもの（定数でない関数）が仮定をみたすことを示し、結論を述べる。
-/

open Real Set

namespace CFT.NonemptyShapes

open CFT.NonemptyHandF

/-- 定理（軽）：帽子の方程式 a″ = −a、a(0) = ℓ、a′(0) = 0 を ℓ = 1 の cos がみたす
    （`cap_unique`、`cap_unique_local`、`s3_global`、`radius_wave_of_omega` の仮定） -/
theorem cap_data : ∃ a ad : ℝ → ℝ, (∀ η, HasDerivAt a (ad η) η) ∧ (∀ η, HasDerivAt ad (-a η) η) ∧
    a 0 = 1 ∧ ad 0 = 0 ∧ a (π / 2) = 0 :=
  ⟨cos, fun η => -sin η, hasDerivAt_cos, fun η => (hasDerivAt_sin η).neg, cos_zero, by simp, cos_pi_div_two⟩

/-- 結合定数 g² = 4π（G = 1、ℓ = 1） -/
theorem g_sq : (1 : ℝ) ^ 2 = 4 * π * 1 / (2 * √π) ^ 2 := by
  have h : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  rw [mul_pow, h]
  have := pi_ne_zero
  field_simp <;> norm_num
theorem g_ne : 2 * √π ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr pi_pos).ne'

/-- 首の座標の範囲 |t| < 1（定義） -/
def Un : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
theorem Un_open : IsOpen Un := isOpen_Ioo.prod isOpen_univ
theorem Un_box : Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ Un := fun p h =>
  ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, mem_univ _⟩

/-- 定理（中）：首 −dt² + cos²t dx² + dΩ²（W = 0）は、4 次元の Einstein–Yang–Mills 方程式の解である -/
theorem neck_four_dim {p : ℝ × ℝ} (hp : p ∈ Un) :
    CFT.ReducedAction.FourDimEYM 1 cA (fun _ => 1) (fun _ => 0) p :=
  (CFT.ReducedAction.alpha_iff_four_dim Un_open 1 cA_c2.contDiffOn contDiffOn_const contDiffOn_const
    (fun _ h => cA_pos h) (fun _ _ => one_pos) hp).1 (cap_neck_eqs hp)

/-- 定理（中）：首は、4 次元の作用の、球対称なすべての変分に対する停留点である（IX.0 を首にあてはめた形） -/
theorem neck_stationary (n a be r w : ℝ × ℝ → ℝ)
    (hn : CFT.ReducedAction.IsVar (-1 / 2) (1 / 2) 0 1 n) (ha : CFT.ReducedAction.IsVar (-1 / 2) (1 / 2) 0 1 a)
    (hbe : CFT.ReducedAction.IsVar (-1 / 2) (1 / 2) 0 1 be) (hr : CFT.ReducedAction.IsVar (-1 / 2) (1 / 2) 0 1 r)
    (hw : CFT.ReducedAction.IsVar (-1 / 2) (1 / 2) 0 1 w) :
    HasDerivAt (fun ε : ℝ => CFT.ReducedAction.S4s 1 (2 * √π) (CFT.ReducedAction.vr (fun _ => 1) n ε)
      (CFT.ReducedAction.vr cA a ε) (CFT.ReducedAction.vr (fun _ => 0) be ε)
      (CFT.ReducedAction.vr (fun _ => 1) r ε) (CFT.ReducedAction.vr (fun _ => 0) w ε)
      (-1 / 2) (1 / 2) 0 1) 0 0 :=
  (CFT.ReducedAction.first_variation_iff_alpha Un_open 1 (2 * √π) 1 one_ne_zero g_ne one_ne_zero g_sq
    cA_c2.contDiffOn contDiffOn_const contDiffOn_const (by norm_num) zero_le_one Un_box
    (fun _ h => cA_pos h) (fun _ _ => one_pos)).2
    (fun _ h => cap_neck_eqs (Un_box ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩)) n a be r w hn ha hbe hr hw

/-- 定理（中）：首の 4 次元の作用は、2 次元の作用と境界の項に縮約される（IX.10 を首にあてはめた形） -/
theorem neck_reduced :
    CFT.ReducedAction.S4 1 (2 * √π) (fun _ => 1) cA (fun _ => 1) (fun _ => 0) (-1 / 2) (1 / 2) 0 1
      = CFT.ReducedAction.S2 1 1 (fun _ => 1) cA (fun _ => 1) (fun _ => 0) (-1 / 2) (1 / 2) 0 1
        - 1 / (2 * 1) * CFT.ReducedAction.bdry (fun _ => 1) cA (fun _ => 1) (-1 / 2) (1 / 2) 0 1 :=
  CFT.ReducedAction.reduced_action Un_open 1 (2 * √π) 1 one_ne_zero g_ne g_sq contDiffOn_const cA_c2.contDiffOn
    contDiffOn_const contDiffOn_const (fun _ _ => one_pos) (fun _ h => cA_pos h) (fun _ _ => one_pos)
    (by norm_num) zero_le_one Un_box

/-- 定理（中）：帽子 Ω = cos η、W = cos χ、H = 0 は、λ = 0 の Einstein–Yang–Mills–Higgs 方程式の解である
    （XI.7 を帽子にあてはめた形） -/
theorem cap_higgs (v : ℝ) {η χ : ℝ} (hη : η ∈ Ioo (-(π / 2)) (π / 2)) (x0 : 0 < χ) (x1 : χ < π) :
    CFT.HiggsConf.FullEYMH 1 (2 * √π) 0 v (fun p => cos p.1) (fun p => cos p.2) (fun _ => 0) η χ := by
  refine (CFT.HiggsConf.cap_symmetric_iff 1 (2 * √π) 0 v 1 g_ne g_sq (Om := cos) (Om1 := fun t => -sin t)
    (Om2 := fun t => -cos t) (fun t _ => hasDerivAt_cos t) (fun t _ => (hasDerivAt_sin t).neg)
    contDiff_cos.contDiffOn (fun t ht => (cos_pos_of_mem_Ioo ht).ne') hη x0 x1).2 ⟨?_, ?_⟩
  · have := sin_sq_add_cos_sq η
    simp only [CFT.HiggsConf.lamC]
    linear_combination this
  · simp only [CFT.HiggsConf.lamC]
    ring

/-- 定理（中）：帽子の固有時 τ = sin η、a(τ) = √(1 − τ²) は `proper_time` の仮定をみたす（XII.3） -/
theorem cap_proper_time : ∃ (Om a τ : ℝ → ℝ) (ad η : ℝ), HasDerivAt τ (Om η) η ∧ HasDerivAt a ad (τ η) ∧
    (∀ s, Om s = a (τ s)) ∧ Om η ≠ 0 ∧ ad ≠ 0 := by
  have hc : 0 < cos (1 / 2) := CFT.HypothesisType.cos_half_pos
  have hs : 0 < sin (1 / 2) := CFT.HypothesisType.sin_half_pos
  have e : 1 - sin (1 / 2) ^ 2 = cos (1 / 2) ^ 2 := by linarith [sin_sq_add_cos_sq (1 / 2 : ℝ)]
  have hO : √(1 - sin (1 / 2) ^ 2) = cos (1 / 2) := by rw [e, Real.sqrt_sq hc.le]
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * sin (1 / 2))) (sin (1 / 2)) :=
    ((hasDerivAt_pow 2 (sin (1 / 2))).const_sub 1).congr_deriv (by norm_num)
  refine ⟨fun s => √(1 - sin s ^ 2), fun x => √(1 - x ^ 2), sin, _, 1 / 2, ?_, h1.sqrt ?_, fun _ => rfl, ?_, ?_⟩
  · beta_reduce
    rw [hO]; exact hasDerivAt_sin _
  · rw [e]; positivity
  · beta_reduce
    rw [hO]; exact hc.ne'
  · rw [hO]
    exact div_ne_zero (by linarith) (by positivity)

end CFT.NonemptyShapes
