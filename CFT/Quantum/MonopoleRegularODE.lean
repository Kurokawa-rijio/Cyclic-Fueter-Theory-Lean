/-
  XI.7-B の重力の部分、7 段目の準備:s = 0 に特異点をもつ 1 階の方程式の解の滑らかさ

  c > 0 とし、s > 0 で
    2s g'(s) + c g(s) = f(s)
  をみたす g を考える。s = r² とおくと、球の中心で正則な動径の方程式がこの形になる。
  同次の解は s^{−c/2} で、条件 s^{c/2} g → 0(s → 0)がそれを除く。

  定理(decay は 0 < s < δ、ほかは [0, ∞) の上):
    * decay:|f| ≤ K s^θ(c + 2θ > 0)で s^{c/2} g → 0 なら |g| ≤ K s^θ/(c + 2θ)
    * reg:f が C^k なら、g(0) = f(0)/c とおいて g も C^k
    * gain:f = f₀ + s f₁ で f₀ が C^{k+1}、f₁ が C^k なら、g は C^{k+1}(1 階上がる)
  g についての仮定は、s > 0 で方程式をみたすこと(Sol)、同次の解を含まないこと(Van)、reg と gain では g(0) = f(0)/c。
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace CFT.SingularODE

open Real Set Filter Topology

/-- 2s g' + c g = f(s > 0) -/
def Sol (c : ℝ) (f g : ℝ → ℝ) : Prop := ∀ s, 0 < s → HasDerivAt g ((f s - c * g s) / (2 * s)) s

/-- 同次の解を除く条件 -/
def Van (c : ℝ) (g : ℝ → ℝ) : Prop := Tendsto (fun s => s ^ (c / 2) * g s) (𝓝[>] 0) (𝓝 0)

variable {c : ℝ} {f g : ℝ → ℝ}

theorem decay_aux {K θ δ : ℝ} (hc : 0 < c + 2 * θ) (hδ : 0 < δ)
    (hg : ∀ s, 0 < s → s < δ → HasDerivAt g ((f s - c * g s) / (2 * s)) s)
    (hf : ∀ s, 0 < s → s < δ → f s ≤ K * s ^ θ) (hv : Van c g) {s : ℝ} (h0 : 0 < s) (h1 : s < δ) :
    g s ≤ K / (c + 2 * θ) * s ^ θ := by
  set Φ : ℝ → ℝ := fun t => K / (c + 2 * θ) * t ^ (θ + c / 2) - t ^ (c / 2) * g t with hΦ
  have hd : ∀ t, 0 < t → t < δ → HasDerivAt Φ (t ^ (c / 2 - 1) * (K * t ^ θ - f t) / 2) t := by
    intro t ht ht'
    have a1 := (hasDerivAt_rpow_const (p := θ + c / 2) (Or.inl ht.ne')).const_mul (K / (c + 2 * θ))
    have a2 := (hasDerivAt_rpow_const (p := c / 2) (Or.inl ht.ne')).mul (hg t ht ht')
    convert a1.sub a2 using 1
    have e1 : t ^ (θ + c / 2 - 1) = t ^ (c / 2 - 1) * t ^ θ := by
      rw [← rpow_add ht]; congr 1; ring
    have e2 : t ^ (c / 2) = t ^ (c / 2 - 1) * t := by
      nth_rewrite 3 [← rpow_one t]
      rw [← rpow_add ht]; congr 1; ring
    rw [e1, e2]
    have hc' := hc.ne'
    have ht0 := ht.ne'
    field_simp; ring
  have hm : MonotoneOn Φ (Ioo 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ)
      (fun t ht => (hd t ht.1 ht.2).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hd t ht.1 ht.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hd t ht.1 ht.2).deriv]
      have a1 := rpow_pos_of_pos ht.1 (c / 2 - 1)
      have a2 := hf t ht.1 ht.2
      have a3 : 0 ≤ K * t ^ θ - f t := by linarith
      positivity
  have hl : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun t : ℝ => t ^ (θ + c / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hp : 0 < θ + c / 2 := by linarith
      have h := (continuousAt_rpow_const 0 (θ + c / 2) (Or.inr hp.le)).tendsto
      rw [zero_rpow hp.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using (a1.const_mul (K / (c + 2 * θ))).sub hv
  have hpos : 0 ≤ Φ s := by
    refine le_of_tendsto hl ?_
    have hmem : Ioo 0 s ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, h0⟩
    filter_upwards [hmem] with t ht
    exact hm ⟨ht.1, ht.2.trans h1⟩ ⟨h0, h1⟩ ht.2.le
  have hsp := rpow_pos_of_pos h0 (c / 2)
  have e : Φ s = s ^ (c / 2) * (K / (c + 2 * θ) * s ^ θ - g s) := by
    rw [hΦ]
    show K / (c + 2 * θ) * s ^ (θ + c / 2) - s ^ (c / 2) * g s = _
    rw [rpow_add h0]; ring
  rw [e] at hpos
  have := nonneg_of_mul_nonneg_right hpos hsp
  linarith

/-- 大きさの評価 -/
theorem decay {K θ δ : ℝ} (hc : 0 < c + 2 * θ) (hδ : 0 < δ)
    (hg : ∀ s, 0 < s → s < δ → HasDerivAt g ((f s - c * g s) / (2 * s)) s)
    (hf : ∀ s, 0 < s → s < δ → |f s| ≤ K * s ^ θ) (hv : Van c g) {s : ℝ} (h0 : 0 < s) (h1 : s < δ) :
    |g s| ≤ K / (c + 2 * θ) * s ^ θ := by
  refine abs_le.mpr ⟨?_, decay_aux hc hδ hg (fun t a b => (le_abs_self _).trans (hf t a b)) hv h0 h1⟩
  have h := decay_aux (g := fun t => -g t) (f := fun t => -f t) hc hδ
    (fun t a b => by
      convert (hg t a b).neg using 1
      ring)
    (fun t a b => (neg_le_abs _).trans (hf t a b)) (by
      have h2 := hv.neg
      rw [neg_zero] at h2
      exact h2.congr fun t => by ring) h0 h1
  linarith

/-- 連続性 -/
theorem reg_zero (hc : 0 < c) (hf : ContinuousOn f (Ici 0)) (hg : Sol c f g) (hv : Van c g)
    (h0 : g 0 = f 0 / c) : ContinuousOn g (Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
  · subst h
    rw [Metric.continuousWithinAt_iff]
    intro e he
    have hf0 := Metric.continuousWithinAt_iff.mp (hf 0 hs) (c * e / 2) (by positivity)
    obtain ⟨δ, hδ, H⟩ := hf0
    refine ⟨δ, hδ, fun {t} ht htd => ?_⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h2 | h2
    · subst h2; simpa using he
    · rw [Real.dist_eq, sub_zero, abs_of_pos h2] at htd
      have hd := decay (c := c) (K := c * e / 2) (θ := 0) (δ := δ) (f := fun s => f s - f 0)
        (g := fun s => g s - f 0 / c) (by linarith) hδ (fun u a _ => by
          convert (hg u a).sub_const (f 0 / c) using 1
          congr 1; field_simp; ring) (fun u a b => by
          have := H (x := u) (le_of_lt a) (by rw [Real.dist_eq, sub_zero, abs_of_pos a]; exact b)
          rw [Real.dist_eq] at this
          rw [rpow_zero, mul_one]; exact this.le) (by
          have a1 : Tendsto (fun t : ℝ => t ^ (c / 2)) (𝓝[>] 0) (𝓝 0) := by
            have hp : 0 < c / 2 := by linarith
            have h := (continuousAt_rpow_const 0 (c / 2) (Or.inr hp.le)).tendsto
            rw [zero_rpow hp.ne'] at h
            exact h.mono_left nhdsWithin_le_nhds
          have a2 := hv.sub (a1.mul_const (f 0 / c))
          rw [zero_mul, sub_zero] at a2
          exact a2.congr fun t => by ring) h2 htd
      rw [Real.dist_eq, h0]
      refine hd.trans_lt ?_
      rw [rpow_zero, mul_one, mul_zero, add_zero]
      have : c * e / 2 / c = e / 2 := by field_simp; ring
      rw [this]; linarith
  · exact (hg s h).continuousAt.continuousWithinAt

/-- 1 階上がる(R(k) を仮定) -/
theorem gain_of {k : ℕ}
    (R : ∀ (c : ℝ) (f g : ℝ → ℝ), 0 < c → ContDiffOn ℝ k f (Ici 0) → Sol c f g → Van c g →
      g 0 = f 0 / c → ContDiffOn ℝ k g (Ici 0))
    {f0 f1 : ℝ → ℝ} (hc : 0 < c) (h0 : ContDiffOn ℝ (k + 1) f0 (Ici 0)) (h1 : ContDiffOn ℝ k f1 (Ici 0))
    (hf : ∀ s, 0 ≤ s → f s = f0 s + s * f1 s) (hg : Sol c f g) (hv : Van c g) (hg0 : g 0 = f 0 / c) :
    ContDiffOn ℝ (k + 1) g (Ici 0) := by
  have hU : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hc' := hc.ne'
  have hc2 : c + 2 ≠ 0 := by linarith
  obtain ⟨d0, -, d1⟩ := (contDiffOn_succ_iff_derivWithin hU).mp h0
  set D := derivWithin f0 (Ici 0) with hD
  set φ : ℝ → ℝ := fun s => f1 s - 2 / c * D s with hφ
  have cφ : ContDiffOn ℝ k φ (Ici 0) := h1.sub (contDiffOn_const.mul d1)
  set y : ℝ → ℝ := fun s => if s = 0 then φ 0 / (c + 2) else (g s - f0 s / c) / s with hy
  have y0 : y 0 = φ 0 / (c + 2) := if_pos rfl
  have yp : ∀ s, 0 < s → y s = (g s - f0 s / c) / s := fun s hs => if_neg hs.ne'
  have hD' : ∀ s, 0 < s → HasDerivAt f0 (D s) s := fun s hs =>
    ((d0 s hs.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hs)
  have sy : Sol (c + 2) φ y := by
    intro s hs
    have a1 := ((hg s hs).sub ((hD' s hs).div_const c)).div (hasDerivAt_id' s) hs.ne'
    have a2 := a1.congr_of_eventuallyEq (f₁ := y) (by
      filter_upwards [Ioi_mem_nhds hs] with t ht using yp t ht)
    convert a2 using 1
    rw [yp s hs, hf s hs.le, hφ]
    have hs' := hs.ne'
    field_simp; ring
  have cf0 : ContinuousOn f0 (Ici 0) := h0.continuousOn
  have f00 : Tendsto f0 (𝓝[>] 0) (𝓝 (f0 0)) :=
    (cf0 0 left_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have vy : Van (c + 2) y := by
    have a1 : Tendsto (fun t : ℝ => t ^ (c / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hp : 0 < c / 2 := by linarith
      have h := (continuousAt_rpow_const 0 (c / 2) (Or.inr hp.le)).tendsto
      rw [zero_rpow hp.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    have a2 := hv.sub ((a1.mul f00).div_const c)
    rw [zero_mul, zero_div, sub_zero] at a2
    refine a2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    have hs' := hs0.ne'
    have e : s ^ ((c + 2) / 2) = s ^ (c / 2) * s := by
      nth_rewrite 3 [← rpow_one s]
      rw [← rpow_add hs0]; congr 1; ring
    rw [yp s hs0, e]; field_simp; ring
  have cy : ContDiffOn ℝ k y (Ici 0) := R (c + 2) φ y (by linarith) cφ sy vy y0
  -- s y の微分
  have dsy : ∀ s, s ∈ Ici (0 : ℝ) → HasDerivWithinAt (fun t => t * y t) ((φ s - c * y s) / 2) (Ici 0) s := by
    intro s hs
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
    · subst h
      have e : (φ 0 - c * y 0) / 2 = y 0 := by rw [y0]; field_simp; ring
      rw [e, hasDerivWithinAt_iff_tendsto_slope]
      have a1 : Tendsto y (𝓝[Ici 0 \ {0}] 0) (𝓝 (y 0)) :=
        (cy.continuousOn 0 left_mem_Ici).mono_left (nhdsWithin_mono 0 diff_subset)
      refine a1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht.2
      rw [slope_def_field]; field_simp
    · have a1 := (hasDerivAt_id' s).mul (sy s h)
      have hs' := h.ne'
      refine HasDerivAt.hasDerivWithinAt ?_
      convert a1 using 1
      field_simp; ring
  have csy : ContDiffOn ℝ (k + 1) (fun t => t * y t) (Ici 0) := by
    rw [contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun s hs => (dsy s hs).differentiableWithinAt, by simp, ?_⟩
    have c3 : ContDiffOn ℝ k (fun s => (φ s - c * y s) / 2) (Ici 0) :=
      (cφ.sub (contDiffOn_const.mul cy)).div_const 2
    refine c3.congr fun s hs => ?_
    exact (dsy s hs).derivWithin (hU s hs)
  refine ((h0.div_const c).add csy).congr fun s hs => ?_
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
  · subst h; rw [hg0, hf 0 le_rfl]; simp
  · rw [yp s h]
    have hs' := h.ne'
    field_simp; ring

/-- f が C^k なら g も C^k -/
theorem reg (k : ℕ) : ∀ (c : ℝ) (f g : ℝ → ℝ), 0 < c → ContDiffOn ℝ k f (Ici 0) → Sol c f g → Van c g →
    g 0 = f 0 / c → ContDiffOn ℝ k g (Ici 0) := by
  induction k with
  | zero =>
    intro c f g hc hf hg hv h0
    simp only [Nat.cast_zero] at hf ⊢
    exact contDiffOn_zero.mpr (reg_zero hc hf.continuousOn hg hv h0)
  | succ k ih =>
    intro c f g hc hf hg hv h0
    push_cast at hf ⊢
    exact gain_of ih (f1 := fun _ => 0) hc hf contDiffOn_const (fun s _ => by simp) hg hv h0

/-- 1 階上がる -/
theorem gain {k : ℕ} {f0 f1 : ℝ → ℝ} (hc : 0 < c) (h0 : ContDiffOn ℝ (k + 1) f0 (Ici 0))
    (h1 : ContDiffOn ℝ k f1 (Ici 0)) (hf : ∀ s, 0 ≤ s → f s = f0 s + s * f1 s) (hg : Sol c f g)
    (hv : Van c g) (hg0 : g 0 = f 0 / c) : ContDiffOn ℝ (k + 1) g (Ici 0) :=
  gain_of (reg k) hc h0 h1 hf hg hv hg0

end CFT.SingularODE
