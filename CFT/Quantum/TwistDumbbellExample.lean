/-
  鍵 K2（X.12）の例：帽子・首・帽子をつないだダンベルの断面は `twist_zero_modes_iff` の仮定をみたす。

  固有の長さ ρ ∈ (0, π + L) で
    r = sin ρ（ρ ≤ π/2）、1（π/2 ≤ ρ ≤ π/2 + L）、sin(ρ − L)（ρ ≥ π/2 + L）
    W = r′ = cos ρ、0、cos(ρ − L)
  共形座標 ρ = P(s) は 2 arctan s（s ≤ 1）、π/2 + ln s（1 ≤ s ≤ e^L）、π + L − 2 arctan(e^L/s)（s ≥ e^L）で、dP/ds = r/s。
  つなぎ目では値と 1 階の微分が合う（r は C¹）。質量は m = m₀（定数）、M = m₀ρ とした
  （m₀ ≠ 0 では Φ = m₀x̂·τ は極で不連続なので、仮定をみたす例であって、なめらかな Higgs の配位の例ではない）。
-/
import CFT.Quantum.TwistZeroModesGlobal

namespace CFT.TwistDirac.Dumbbell -- ダンベルの断面の例

open Set CFT.FrameDirac CFT.BridgeTwist

/-- 二つの関数を c でつないだもの（定義） -/
noncomputable def gl (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ c then f t else g t

/-- 補題（中）：値と微分が c で合えば、つないだ関数の微分は微分をつないだもの -/
theorem gl_deriv {c : ℝ} {f g f' g' : ℝ → ℝ} {t : ℝ} (hf : t ≤ c → HasDerivAt f (f' t) t) (hg : c ≤ t → HasDerivAt g (g' t) t)
    (e : f c = g c) (e' : f' c = g' c) : HasDerivAt (gl c f g) (gl c f' g' t) t := by
  rcases lt_trichotomy t c with h | h | h
  · have k : gl c f' g' t = f' t := if_pos h.le
    rw [k]
    refine (hf h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact if_pos (le_of_lt hs)
  · subst h
    have k : gl t f' g' t = f' t := if_pos le_rfl
    have v : gl t f g t = f t := if_pos le_rfl
    rw [k, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    have h1 : HasDerivWithinAt (gl t f g) (f' t) (Iic t) t :=
      (hf le_rfl).hasDerivWithinAt.congr (fun s (hs : s ≤ t) => if_pos hs) v
    have h2 : HasDerivWithinAt (gl t f g) (f' t) (Ici t) t := by
      refine ((hg le_rfl).congr_deriv e'.symm).hasDerivWithinAt.congr (fun s (hs : t ≤ s) => ?_) (v.trans e)
      by_cases hst : s ≤ t
      · have q : s = t := le_antisymm hst hs
        rw [q]
        exact v.trans e
      · exact if_neg hst
    exact h1.union h2
  · have k : gl c f' g' t = g' t := if_neg (not_le.mpr h)
    rw [k]
    refine (hg h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact if_neg (not_le.mpr hs)

/-- 断面の半径 r(ρ)（定義） -/
noncomputable def rD (L : ℝ) : ℝ → ℝ := gl (Real.pi / 2) Real.sin (gl (Real.pi / 2 + L) (fun _ => 1) fun ρ => Real.sin (ρ - L))

/-- ゲージ場 W = r′（定義） -/
noncomputable def WD (L : ℝ) : ℝ → ℝ := gl (Real.pi / 2) Real.cos (gl (Real.pi / 2 + L) (fun _ => 0) fun ρ => Real.cos (ρ - L))

/-- 共形座標 ρ = P(s)（定義） -/
noncomputable def PD (L : ℝ) : ℝ → ℝ := gl 1 (fun s => 2 * Real.arctan s)
  (gl (Real.exp L) (fun s => Real.pi / 2 + Real.log s) fun s => Real.pi + L - 2 * Real.arctan (Real.exp L / s))

/-- 定理（中）：r′ = W（つなぎ目も含む）。仮定：L ≥ 0 -/
theorem rD_deriv {L : ℝ} (hL : 0 ≤ L) (ρ : ℝ) : HasDerivAt (rD L) (WD L ρ) ρ := by
  have hc : Real.pi / 2 ≤ Real.pi / 2 + L := le_add_of_nonneg_right hL
  refine gl_deriv (fun _ => Real.hasDerivAt_sin ρ) (fun _ => gl_deriv (fun _ => hasDerivAt_const ρ 1) (fun _ => ?_) ?_ ?_) ?_ ?_
  · refine ((Real.hasDerivAt_sin (ρ - L)).comp ρ ((hasDerivAt_id' ρ).sub_const L)).congr_deriv ?_
    rw [mul_one]
  · show (1 : ℝ) = Real.sin (Real.pi / 2 + L - L)
    rw [add_sub_cancel_right, Real.sin_pi_div_two]
  · show (0 : ℝ) = Real.cos (Real.pi / 2 + L - L)
    rw [add_sub_cancel_right, Real.cos_pi_div_two]
  · rw [Real.sin_pi_div_two]
    exact (if_pos hc).symm
  · rw [Real.cos_pi_div_two]
    exact (if_pos hc).symm

/-- 定理（中）：(0, π + L) で r > 0。仮定：L ≥ 0 -/
theorem rD_pos {L ρ : ℝ} (hL : 0 ≤ L) (h : ρ ∈ Ioo 0 (Real.pi + L)) : 0 < rD L ρ := by
  unfold rD gl
  split_ifs with h1 h2
  · exact Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos])
  · exact one_pos
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, not_le.mp h2]) (by linarith [h.2])

/-- 補題（中）：sin(2 arctan s) = 2s/(1 + s²) -/
theorem sin_two_arctan (s : ℝ) : Real.sin (2 * Real.arctan s) = 2 * s * (1 / (1 + s ^ 2)) := by
  have hc : 0 < Real.cos (Real.arctan s) := Real.cos_arctan_pos s
  have hsin : Real.sin (Real.arctan s) = s * Real.cos (Real.arctan s) := by
    have h := Real.tan_eq_sin_div_cos (Real.arctan s)
    rw [Real.tan_arctan, eq_div_iff hc.ne'] at h
    exact h.symm
  rw [Real.sin_two_mul, hsin, ← Real.cos_sq_arctan s]
  ring1

/-- 補題（軽）：arctan は 1 以下で π/4 以下 -/
theorem arctan_le {s : ℝ} (h : s ≤ 1) : 2 * Real.arctan s ≤ Real.pi / 2 := by
  have k := Real.arctan_strictMono.monotone h
  rw [Real.arctan_one] at k
  linarith

/-- 定理（重）：s > 0 で dP/ds = r(P(s))/s（つなぎ目も含む）。仮定：L ≥ 0 -/
theorem PD_deriv {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s) : HasDerivAt (PD L) (rD L (PD L s) / s) s := by
  have hE : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hE0 := Real.exp_pos L
  have hs0 := hs.ne'
  have k : HasDerivAt (PD L) (gl 1 (fun s => 2 * (1 / (1 + s ^ 2)))
      (gl (Real.exp L) (fun s => s⁻¹) fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) s) s := by
    refine gl_deriv (fun _ => (Real.hasDerivAt_arctan s).const_mul 2)
      (fun _ => gl_deriv (fun _ => (Real.hasDerivAt_log hs0).const_add _) (fun _ => ?_) ?_ ?_) ?_ ?_
    · have q : HasDerivAt (fun s => Real.exp L / s) (Real.exp L * -(s ^ 2)⁻¹) s := (hasDerivAt_inv hs0).const_mul (Real.exp L)
      refine (((Real.hasDerivAt_arctan (Real.exp L / s)).comp s q).const_mul 2 |>.const_sub (Real.pi + L)).congr_deriv ?_
      have h1 : s ^ 2 + Real.exp L ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (Real.exp L / s) ^ 2 = (s ^ 2 + Real.exp L ^ 2) / s ^ 2 := by
        rw [div_pow, add_div, div_self (pow_ne_zero 2 hs0)]
      rw [h2]
      field_simp
      ring1
    · show Real.pi / 2 + Real.log (Real.exp L) = Real.pi + L - 2 * Real.arctan (Real.exp L / Real.exp L)
      rw [Real.log_exp, div_self hE0.ne', Real.arctan_one]
      ring1
    · show (Real.exp L)⁻¹ = 2 * Real.exp L / (Real.exp L ^ 2 + Real.exp L ^ 2)
      field_simp
      ring1
    · have e : gl (Real.exp L) (fun s => Real.pi / 2 + Real.log s) (fun s => Real.pi + L - 2 * Real.arctan (Real.exp L / s)) 1
          = Real.pi / 2 + Real.log 1 := if_pos hE
      rw [e, Real.log_one, Real.arctan_one]
      ring1
    · have e : gl (Real.exp L) (fun s : ℝ => s⁻¹) (fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) 1 = (1 : ℝ)⁻¹ := if_pos hE
      rw [e]
      norm_num
  refine k.congr_deriv ?_
  rcases le_or_lt s 1 with h1 | h1
  · have p : PD L s = 2 * Real.arctan s := if_pos h1
    have q : rD L (2 * Real.arctan s) = Real.sin (2 * Real.arctan s) := if_pos (arctan_le h1)
    have d : gl 1 (fun s => 2 * (1 / (1 + s ^ 2)))
      (gl (Real.exp L) (fun s => s⁻¹) fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) s = 2 * (1 / (1 + s ^ 2)) := if_pos h1
    rw [d, p, q, sin_two_arctan]
    field_simp
    ring1
  · have p : PD L s = gl (Real.exp L) (fun s => Real.pi / 2 + Real.log s)
      (fun s => Real.pi + L - 2 * Real.arctan (Real.exp L / s)) s := if_neg (not_le.mpr h1)
    have d : gl 1 (fun s => 2 * (1 / (1 + s ^ 2)))
      (gl (Real.exp L) (fun s => s⁻¹) fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) s
        = gl (Real.exp L) (fun s => s⁻¹) (fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) s := if_neg (not_le.mpr h1)
    have l0 : 0 < Real.log s := Real.log_pos h1
    rw [d, p]
    rcases le_or_lt s (Real.exp L) with h2 | h2
    · have p2 : gl (Real.exp L) (fun s => Real.pi / 2 + Real.log s)
        (fun s => Real.pi + L - 2 * Real.arctan (Real.exp L / s)) s = Real.pi / 2 + Real.log s := if_pos h2
      have d2 : gl (Real.exp L) (fun s => s⁻¹) (fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) s = s⁻¹ := if_pos h2
      have l1 : Real.log s ≤ L := (Real.log_le_iff_le_exp hs).mpr h2
      have q : rD L (Real.pi / 2 + Real.log s) = 1 :=
        (if_neg (by linarith)).trans (if_pos (by linarith))
      rw [p2, d2, q, one_div]
    · have p2 : gl (Real.exp L) (fun s => Real.pi / 2 + Real.log s)
        (fun s => Real.pi + L - 2 * Real.arctan (Real.exp L / s)) s = Real.pi + L - 2 * Real.arctan (Real.exp L / s) :=
        if_neg (not_le.mpr h2)
      have d2 : gl (Real.exp L) (fun s => s⁻¹) (fun s => 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2)) s
        = 2 * Real.exp L / (s ^ 2 + Real.exp L ^ 2) := if_neg (not_le.mpr h2)
      have a1 : 2 * Real.arctan (Real.exp L / s) < Real.pi / 2 := by
        have k := Real.arctan_strictMono ((div_lt_one hs).mpr h2)
        rw [Real.arctan_one] at k
        linarith
      have q : rD L (Real.pi + L - 2 * Real.arctan (Real.exp L / s)) = Real.sin (Real.pi + L - 2 * Real.arctan (Real.exp L / s) - L) :=
        (if_neg (by linarith)).trans (if_neg (by linarith))
      have e : Real.pi + L - 2 * Real.arctan (Real.exp L / s) - L = Real.pi - 2 * Real.arctan (Real.exp L / s) := by ring1
      have h3 : 1 + (Real.exp L / s) ^ 2 = (s ^ 2 + Real.exp L ^ 2) / s ^ 2 := by
        rw [div_pow, add_div, div_self (pow_ne_zero 2 hs0)]
      have h4 : s ^ 2 + Real.exp L ^ 2 ≠ 0 := by positivity
      rw [p2, d2, q, e, Real.sin_pi_sub, sin_two_arctan, h3]
      field_simp
      ring1

/-- 定理（中）：P は (0, ∞) を (0, π + L) の中へ写す。仮定：L ≥ 0 -/
theorem PD_mem {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s) : PD L s ∈ Ioo 0 (Real.pi + L) := by
  have hE0 := Real.exp_pos L
  have a0 : ∀ {t : ℝ}, 0 < t → 0 < Real.arctan t := fun ht => by
    have k := Real.arctan_strictMono ht
    rwa [Real.arctan_zero] at k
  unfold PD gl
  split_ifs with h1 h2
  · show 2 * Real.arctan s ∈ Ioo 0 (Real.pi + L)
    exact ⟨by linarith [a0 hs], by linarith [arctan_le h1, Real.pi_pos]⟩
  · have l0 : 0 < Real.log s := Real.log_pos (not_le.mp h1)
    have l1 : Real.log s ≤ L := (Real.log_le_iff_le_exp hs).mpr h2
    show Real.pi / 2 + Real.log s ∈ Ioo 0 (Real.pi + L)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have k := a0 (div_pos hE0 hs)
    have k2 := Real.arctan_lt_pi_div_two (Real.exp L / s)
    show Real.pi + L - 2 * Real.arctan (Real.exp L / s) ∈ Ioo 0 (Real.pi + L)
    exact ⟨by linarith, by linarith⟩

/-- 定理（中）：P は (0, π + L) の上への写像。仮定：L ≥ 0 -/
theorem PD_surj {L ρ : ℝ} (hL : 0 ≤ L) (h : ρ ∈ Ioo 0 (Real.pi + L)) : ∃ s, 0 < s ∧ PD L s = ρ := by
  have hE0 := Real.exp_pos L
  have hE : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hpi := Real.pi_pos
  -- 0 < x ≤ π/4 なら 0 < tan x ≤ 1
  have t1 : ∀ {x : ℝ}, 0 < x → x ≤ Real.pi / 4 → Real.tan x ≤ 1 := fun {x} hx hx1 => by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx1
  rcases le_or_lt ρ (Real.pi / 2) with h1 | h1
  · have hp := Real.tan_pos_of_pos_of_lt_pi_div_two (x := ρ / 2) (by linarith [h.1]) (by linarith)
    refine ⟨Real.tan (ρ / 2), hp, ?_⟩
    have e : PD L (Real.tan (ρ / 2)) = 2 * Real.arctan (Real.tan (ρ / 2)) := if_pos (t1 (by linarith [h.1]) (by linarith))
    rw [e, Real.arctan_tan (by linarith [h.1]) (by linarith)]
    ring1
  · rcases le_or_lt ρ (Real.pi / 2 + L) with h2 | h2
    · refine ⟨Real.exp (ρ - Real.pi / 2), Real.exp_pos _, ?_⟩
      have e : PD L (Real.exp (ρ - Real.pi / 2)) = Real.pi / 2 + Real.log (Real.exp (ρ - Real.pi / 2)) :=
        (if_neg (not_le.mpr (Real.one_lt_exp_iff.mpr (by linarith)))).trans (if_pos (Real.exp_le_exp.mpr (by linarith)))
      rw [e, Real.log_exp]
      ring1
    · have hx0 : 0 < (Real.pi + L - ρ) / 2 := by linarith [h.2]
      have hx1 : (Real.pi + L - ρ) / 2 < Real.pi / 4 := by linarith
      have hp := Real.tan_pos_of_pos_of_lt_pi_div_two hx0 (by linarith)
      have hlt : Real.tan ((Real.pi + L - ρ) / 2) < 1 := by
        rw [← Real.tan_pi_div_four]
        exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx1
      have hs : Real.exp L < Real.exp L / Real.tan ((Real.pi + L - ρ) / 2) := by
        rw [lt_div_iff₀ hp]
        nlinarith
      refine ⟨Real.exp L / Real.tan ((Real.pi + L - ρ) / 2), div_pos hE0 hp, ?_⟩
      have e : PD L (Real.exp L / Real.tan ((Real.pi + L - ρ) / 2))
          = Real.pi + L - 2 * Real.arctan (Real.exp L / (Real.exp L / Real.tan ((Real.pi + L - ρ) / 2))) :=
        (if_neg (not_le.mpr (hE.trans_lt hs))).trans (if_neg (not_le.mpr hs))
      rw [e, div_div_cancel₀ hE0.ne', Real.arctan_tan (by linarith) (by linarith)]
      ring1

/-- 定理（組立て・重）：長さ L ≥ 0 の首をもつダンベルの断面と定数の質量 m₀ ≥ 0 では、H(fε, gε) = 0 の解の全体は
    f = a e^{m₀ρ} + b e^{−m₀ρ}、g = i(a e^{m₀ρ} − b e^{−m₀ρ})。b の解は、右の帽子（ρ ≥ π/2 + L）のどの点でも、
    左の帽子（ρ ≤ π/2）のどの点に比べても |f|² が e^{−2m₀L} 倍以下。a の解は左右が逆 -/
theorem dumbbell_zero_modes {L m0 : ℝ} (hL : 0 ≤ L) (hm : 0 ≤ m0) {f g : ℝ → ℂ}
    (hf : ∀ ρ ∈ Ioo 0 (Real.pi + L), DifferentiableAt ℝ f ρ) (hg : ∀ ρ ∈ Ioo 0 (Real.pi + L), DifferentiableAt ℝ g ρ) :
    ((∀ x, 0 < nr x → Hop (rD L) (PD L) (WD L) (fun _ => m0) (fun y => f (PD L (nr y)) • e2)
        (fun y => g (PD L (nr y)) • e2) x = 0) ↔
      ∃ a b : ℂ, ∀ t ∈ Ioo 0 (Real.pi + L),
        f t = a * ((Real.exp (m0 * t) : ℝ) : ℂ) + b * ((Real.exp (-(m0 * t)) : ℝ) : ℂ) ∧
        g t = Complex.I * (a * ((Real.exp (m0 * t) : ℝ) : ℂ) - b * ((Real.exp (-(m0 * t)) : ℝ) : ℂ))) ∧
    ∀ p ∈ Ioc 0 (Real.pi / 2), ∀ q ∈ Ico (Real.pi / 2 + L) (Real.pi + L),
      Real.exp (-(m0 * q)) ^ 2 ≤ Real.exp (-2 * m0 * L) * Real.exp (-(m0 * p)) ^ 2 ∧
      Real.exp (m0 * p) ^ 2 ≤ Real.exp (-2 * m0 * L) * Real.exp (m0 * q) ^ 2 := by
  have hpi := Real.pi_pos
  have dM : ∀ t : ℝ, HasDerivAt (fun t => m0 * t) m0 t := fun t => ((hasDerivAt_id' t).const_mul m0).congr_deriv (mul_one m0)
  refine ⟨twist_zero_modes_iff (M := fun t => m0 * t) (fun s hs => PD_mem hL hs) (fun ρ h => PD_surj hL h)
    (fun s hs => PD_deriv hL hs) (fun ρ h => (rD_pos hL h).ne') (fun ρ _ => rD_deriv hL ρ) (fun t _ => dM t) hf hg,
    fun p hp q hq => ?_⟩
  have k := twist_cap_localization (M := fun t => m0 * t) (m := fun _ => m0) (α := 0) (β := Real.pi + L) (x1 := Real.pi / 2)
    (x2 := Real.pi / 2 + L) (m0 := m0) (by linarith) (by linarith) (by linarith) (fun t _ => dM t) (fun _ _ => hm)
    (fun _ _ => le_rfl) hp hq
  rw [add_sub_cancel_left] at k
  exact k

end CFT.TwistDirac.Dumbbell
