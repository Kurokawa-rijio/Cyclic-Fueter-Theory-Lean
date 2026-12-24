/-
  閉じ込めの演算子 −d²/dx² + q（q は連続な偶関数、q ≥ 1 + x²）の固有関数。

  * `l2_multiple`：F″ = (q − c)F の L² の解は、一つの減衰する解の定数倍（固有値は単純）。
  * `confining_spectrum`：固有値 c の集合 S は無限集合で、それぞれに C² 級の固有関数 φ_c があり、
    φ_c は正規直交系、L²(ℝ) で完全。
-/
import CFT.Foundations.ConfiningOperator
import CFT.Foundations.CompactSpectral

set_option maxHeartbeats 3000000

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CFT.LinearOde -- 再+

variable {q u u' : ℝ → ℝ}

/-- 補題（中）：減衰する解 r と増大する解 s。[a, ∞) で p ≥ 1 のとき。r s′ − r′ s は 0 でない定数 -/
theorem basis_exists {p : ℝ → ℝ} (hp : Continuous p) {a : ℝ} (h1 : ∀ x, a ≤ x → 1 ≤ p x) :
    ∃ r r' s s' : ℝ → ℝ, ∃ w : ℝ, IsSol p r r' ∧ IsSol p s s' ∧ w ≠ 0 ∧ (∀ x, r x * s' x - r' x * s x = w) ∧
      ∀ x, a ≤ x → (0 < r x ∧ r x ≤ 1 / Real.cosh (x - a)) ∧ 1 ≤ s x := by
  obtain ⟨r, r', hr, hb⟩ := recessive_solution hp h1
  obtain ⟨s, s', hs, sa, sa'⟩ := second_order_global hp a 1 0
  have g := growth hs h1 (by rw [sa]; exact one_pos) (by rw [sa'])
  refine ⟨r, r', s, s', -r' a, hr, hs, ?_, fun x => ?_, fun x hx => ⟨⟨(hb x hx).1, (hb x hx).2.1⟩, ?_⟩⟩
  · intro h0
    have ra := (hb a le_rfl).1
    have g2 := growth hr h1 ra (le_of_eq (by linarith))
    obtain ⟨z, hz⟩ : ∃ z, z = √(1 / r a) := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by rw [hz]; exact Real.sqrt_nonneg _
    have hz2 : z ^ 2 = 1 / r a := by rw [hz, Real.sq_sqrt (by positivity)]
    have k1 := (g2 (a + z) (by linarith)).1
    have k2 := (hb (a + z) (by linarith)).2.1
    rw [add_sub_cancel_left] at k1 k2
    have k3 := k1.trans k2
    rw [le_div_iff₀ (Real.cosh_pos _)] at k3
    have k4 := one_add_sq_le_cosh_sq z
    have k5 : r a * (1 + z ^ 2) ≤ 1 := by nlinarith
    rw [hz2, mul_add, mul_one_div_cancel ra.ne'] at k5
    linarith
  · rw [wronskian_const hr hs x a, sa, sa']
    ring
  · have k := (g x hx).1
    rw [sa, one_mul] at k
    exact (Real.one_le_cosh _).trans k

/-- 恒等式（Cramer）：w F = A r − B s、A = F s′ − F′ s、B = F r′ − F′ r -/
theorem cramer {F F' r r' s s' w : ℝ} (h : r * s' - r' * s = w) :
    w * F = (F * s' - F' * s) * r - (F * r' - F' * r) * s := by
  rw [← h]
  ring

/-- 固有値は単純（定理・重）：F″ = (q − c)F の L² の解は、一つの関数 r の定数倍。仮定：q は連続で q ≥ 1 + x² -/
theorem l2_multiple (hq : Conf q) (c : ℝ) : ∃ r : ℝ → ℝ, ∀ F F' : ℝ → ℝ, IsSol (fun x => q x - c) F F' →
    (Integrable fun x => F x ^ 2) → ∃ α : ℝ, ∀ x, F x = α * r x := by
  have hp : Continuous fun x => q x - c := hq.cont.sub continuous_const
  have h1 : ∀ x, 1 + |c| ≤ x → 1 ≤ q x - c := fun x hx => by
    have h2 := hq.ge x
    nlinarith [abs_nonneg c, le_abs_self c]
  obtain ⟨r, r', s, s', w, hr, hs, hw, W, b⟩ := basis_exists hp h1
  refine ⟨r, fun F F' hF hI => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = F 0 * s' 0 - F' 0 * s 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = F 0 * r' 0 - F' 0 * r 0 := ⟨_, rfl⟩
  have e : ∀ x, w * F x = A * r x - B * s x := fun x => by
    rw [cramer (F := F x) (F' := F' x) (W x), wronskian_const hF hs x 0, wronskian_const hF hr x 0, hA, hB]
  have hB0 : B = 0 := by
    by_contra hn
    have i1 : IntegrableOn (fun x => r x ^ 2) (Ici (1 + |c|)) := by
      refine Integrable.mono' ((lor_int (1 + |c|)).integrableOn) ((continuous_iff_continuousAt.2 fun x =>
        (hr x).1.continuousAt).pow 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
      obtain ⟨⟨b1, b2⟩, -⟩ := b x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have b3 := pow_le_pow_left b1.le b2 2
      rw [div_pow, one_pow, one_div] at b3
      exact b3.trans (inv_anti₀ (by positivity) (one_add_sq_le_cosh_sq _))
    have i2 : IntegrableOn (fun x => 2 * A ^ 2 * r x ^ 2 + 2 * w ^ 2 * F x ^ 2) (Ici (1 + |c|)) :=
      (i1.const_mul (2 * A ^ 2)).add (hI.integrableOn.const_mul (2 * w ^ 2))
    have i3 : IntegrableOn (fun _ : ℝ => B ^ 2) (Ici (1 + |c|)) := by
      refine Integrable.mono' i2 aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
      have b1 := (b x hx).2
      have e1 := e x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have e2 : (B * s x) ^ 2 = (A * r x - w * F x) ^ 2 := by
        rw [e1]
        ring
      have e3 : B ^ 2 ≤ (B * s x) ^ 2 := by
        rw [mul_pow]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ b1)
      nlinarith [sq_nonneg (A * r x + w * F x)]
    rw [integrableOn_const] at i3
    rcases i3 with i3 | i3
    · exact hn (pow_eq_zero_iff two_ne_zero |>.1 i3)
    · rw [Real.volume_Ici] at i3
      exact lt_irrefl _ i3
  refine ⟨A / w, fun x => ?_⟩
  have e1 := e x
  rw [hB0, zero_mul, sub_zero] at e1
  field_simp
  linarith

/-- L²(ℝ) は有限次元でない（補題・中） -/
theorem l2_not_finite : ¬FiniteDimensional ℝ L2R := by
  intro hf
  have hm : ∀ n : ℕ, MeasurableSet (Ioc (n : ℝ) (n + 1)) := fun n => measurableSet_Ioc
  have hv : ∀ n : ℕ, volume (Ioc (n : ℝ) (n + 1)) ≠ ∞ := fun n => measure_Ioc_lt_top.ne
  let e : ℕ → L2R := fun n => indicatorConstLp 2 (hm n) (hv n) 1
  have ho : ∀ n m, (inner (e n) (e m) : ℝ) = if n = m then 1 else 0 := by
    intro n m
    show inner (indicatorConstLp 2 (hm n) (hv n) (1 : ℝ)) (e m) = _
    rw [L2.inner_indicatorConstLp_one]
    have h1 : ∫ x in Ioc (n : ℝ) (n + 1), e m x = ∫ x in Ioc (n : ℝ) (n + 1), (Ioc (m : ℝ) (m + 1)).indicator (fun _ => (1 : ℝ)) x :=
      integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn)
    rw [h1, setIntegral_indicator (hm m)]
    split_ifs with h
    · subst h
      rw [inter_self, setIntegral_const, Real.volume_Ioc]
      simp
    · have h2 : Ioc (n : ℝ) (n + 1) ∩ Ioc (m : ℝ) (m + 1) = ∅ := by
        refine eq_empty_of_forall_not_mem fun x hx => h ?_
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
        have b1 : (n : ℝ) < m + 1 := a1.trans_le a4
        have b2 : (m : ℝ) < n + 1 := a3.trans_le a2
        have b1' : n < m + 1 := by exact_mod_cast b1
        have b2' : m < n + 1 := by exact_mod_cast b2
        omega
      rw [h2, setIntegral_empty]
  have hon : Orthonormal ℝ e := orthonormal_iff_of_inner e ho
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) (hon.linearIndependent.finite)
where
  orthonormal_iff_of_inner (e : ℕ → L2R) (ho : ∀ n m, (inner (e n) (e m) : ℝ) = if n = m then 1 else 0) : Orthonormal ℝ e :=
    orthonormal_iff_inner_eq.2 ho
  orthonormal_iff_inner_eq {e : ℕ → L2R} : Orthonormal ℝ e ↔ ∀ n m, (inner (e n) (e m) : ℝ) = if n = m then 1 else 0 :=
    orthonormal_iff_ite

/-- 閉じ込めの演算子の固有関数（定理・重）：無限集合 S と φ : S → (ℝ → ℝ) があって、c ∈ S について
    (1) φ_c は 2 回微分できて φ_c″ = (q − c)φ_c、L² に入る (2) ∫φ_cφ_d = δ_cd
    (3) 完全：g ∈ L² がすべての φ_c と直交すれば g = 0 -/
theorem confining_spectrum (hq : Conf q) : ∃ (S : Set ℝ) (φ : S → ℝ → ℝ), S.Infinite ∧
    (∀ c : S, (∃ φ', IsSol (fun x => q x - c) (φ c) φ') ∧ Memℒp (φ c) 2 (volume : Measure ℝ)) ∧
    (∀ c d : S, ∫ x, φ c x * φ d x = if c = d then 1 else 0) ∧
    ∀ g : ℝ → ℝ, Memℒp g 2 (volume : Measure ℝ) → (∀ c : S, ∫ x, φ c x * g x = 0) → g =ᵐ[volume] 0 := by
  obtain ⟨u, u', h⟩ := exists_dec hq.cont hq.even hq.one_le
  have hs : ∀ x y, (inner (gT hq h x) y : ℝ) = inner x (gT hq h y) := fun x y => gT_symm hq h x y
  -- 固有ベクトルは μ ≠ 0
  have m0 : ∀ (m : ℝ) (v : L2R), v ≠ 0 → gT hq h v = m • v → m ≠ 0 := by
    rintro m v hv he rfl
    rw [zero_smul] at he
    exact hv (gT_injective hq h he)
  let S : Set ℝ := {c | c ≠ 0 ∧ ∃ v : L2R, v ≠ 0 ∧ gT hq h v = (1 / c) • v}
  -- 単位ベクトル
  have hv : ∀ c : S, ∃ v : L2R, ‖v‖ = 1 ∧ gT hq h v = (1 / (c : ℝ)) • v := by
    rintro ⟨c, hc, v, hv, he⟩
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)], ?_⟩
    show gT hq h (‖v‖⁻¹ • v) = (1 / c) • (‖v‖⁻¹ • v)
    rw [_root_.map_smul, he, smul_comm]
  choose e he1 he2 using hv
  have hF : ∀ c : S, ∃ F F' : ℝ → ℝ, IsSol (fun x => q x - c) F F' ∧ (e c : ℝ → ℝ) =ᵐ[volume] F := by
    intro c
    obtain ⟨F, F', k1, k2⟩ := eigen_regular hq h (one_div_ne_zero c.2.1) (he2 c)
    rw [one_div_one_div] at k1
    exact ⟨F, F', k1, k2⟩
  choose φ φ' hφ1 hφ2 using hF
  have mem : ∀ c, Memℒp (φ c) 2 (volume : Measure ℝ) := fun c => (memℒp_congr_ae (hφ2 c)).1 (Lp.memℒp (e c))
  have ip : ∀ (c : S) (g : L2R), (inner (e c) g : ℝ) = ∫ x, φ c x * g x := fun c g => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ2 c] with x hx
    rw [rin, hx]
  -- 単純性：固有ベクトルは e c の倍
  have simple : ∀ (c : S) (v : L2R), gT hq h v = (1 / (c : ℝ)) • v → ∃ α : ℝ, v = α • e c := by
    intro c v hv
    obtain ⟨r, hr⟩ := l2_multiple hq c
    obtain ⟨F, F', k1, k2⟩ := eigen_regular hq h (one_div_ne_zero c.2.1) hv
    rw [one_div_one_div] at k1
    have mF : Memℒp F 2 (volume : Measure ℝ) := (memℒp_congr_ae k2).1 (Lp.memℒp v)
    obtain ⟨α, hα⟩ := hr F F' k1 mF.integrable_sq
    obtain ⟨β, hβ⟩ := hr (φ c) (φ' c) (hφ1 c) (mem c).integrable_sq
    have hβ0 : β ≠ 0 := by
      rintro rfl
      have : e c = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 (by
        filter_upwards [hφ2 c] with x hx
        rw [hx, hβ, zero_mul]
        rfl)
      have k := he1 c
      rw [this, norm_zero] at k
      exact zero_ne_one k
    refine ⟨α / β, Lp.ext ?_⟩
    filter_upwards [k2, hφ2 c, Lp.coeFn_smul (α / β) (e c)] with x x1 x2 x3
    rw [x1, x3, Pi.smul_apply, x2, hα, hβ, smul_eq_mul]
    field_simp
    ring
  have orth : ∀ c d : S, c ≠ d → (inner (e c) (e d) : ℝ) = 0 := by
    intro c d hcd
    have k := hs (e c) (e d)
    rw [he2, he2, real_inner_smul_left, real_inner_smul_right] at k
    have hne : 1 / (c : ℝ) - 1 / (d : ℝ) ≠ 0 := by
      intro h0
      have h1 : 1 / (c : ℝ) = 1 / (d : ℝ) := by linarith
      rw [one_div, one_div] at h1
      exact hcd (Subtype.ext (inv_injective h1))
    exact (mul_eq_zero.1 (show (1 / (c : ℝ) - 1 / (d : ℝ)) * (inner (e c) (e d) : ℝ) = 0 by rw [sub_mul, k, sub_self])).resolve_left hne
  have complete : ∀ g : L2R, (∀ c : S, (inner (e c) g : ℝ) = 0) → g = 0 := by
    intro g hg
    refine CFT.CompactSpec.eigen_complete (gT_compact hq h) hs fun m v hv => ?_
    by_cases hv0 : v = 0
    · rw [hv0, inner_zero_left]
    · have hm := m0 m v hv0 hv
      have hS : (1 / m) ∈ S := ⟨one_div_ne_zero hm, v, hv0, by rw [one_div_one_div]; exact hv⟩
      obtain ⟨α, hα⟩ := simple ⟨1 / m, hS⟩ v (by
        show gT hq h v = (1 / (1 / m)) • v
        rw [one_div_one_div]
        exact hv)
      rw [hα, real_inner_smul_left, hg, mul_zero]
  refine ⟨S, φ, ?_, fun c => ⟨⟨φ' c, hφ1 c⟩, mem c⟩, fun c d => ?_, fun g hg h0 => ?_⟩
  · intro hfin
    haveI : Finite S := hfin
    let V : Submodule ℝ L2R := Submodule.span ℝ (range e)
    haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range e)
    have hV : V = ⊤ := by
      refine (Submodule.orthogonal_eq_bot_iff).1 ((Submodule.eq_bot_iff _).2 fun g hg => complete g fun c => ?_)
      exact (Submodule.mem_orthogonal V g).1 hg (e c) (Submodule.subset_span ⟨c, rfl⟩)
    refine l2_not_finite ?_
    haveI : FiniteDimensional ℝ (⊤ : Submodule ℝ L2R) := hV ▸ (inferInstance : FiniteDimensional ℝ V)
    exact (Submodule.topEquiv (R := ℝ) (M := L2R)).finiteDimensional
  · have k : ∫ x, φ c x * φ d x = (inner (e c) (e d) : ℝ) := by
      rw [ip]
      refine integral_congr_ae ?_
      filter_upwards [hφ2 d] with x hx
      rw [hx]
    rw [k]
    split_ifs with hcd
    · rw [hcd, real_inner_self_eq_norm_sq, he1, one_pow]
    · exact orth c d hcd
  · have k := complete (hg.toLp g) fun c => by
      rw [ip, ← h0 c]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    have k2 := hg.coeFn_toLp
    rw [k] at k2
    exact k2.symm.trans (Lp.coeFn_zero ℝ 2 volume)

end CFT.LinearOde
