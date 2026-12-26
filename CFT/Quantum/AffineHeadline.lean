/-
  VI.6 の見出し：物理的内積は要請 (P1)〜(P3) のもとで一意（`vi6_headline`）。

  要請は `Rep`（(P1)(P2)）と `Irred`（(P3)）。k̂ = K̂ − K₀ を T(t) = e^{−tk̂} で、D̂ を V(u) で表す。
  1. 古典：b > 0、p_a ≠ 0 なら K > K₀ = 8c²ℓ、{D, K} = K − K₀（D = (K − K₀)T）。
  2. 座標：f(u) = e^{u/2}ψ(e^u) で L²((0, ∞), dk) のノルムは L²(ℝ, du) のノルムになり、
     U(e^w, 0) は平行移動、e^{−tk} の掛け算は e^{−te^u} の掛け算になる。
  3. 標準の表現 S：T(t)、V(w) の式と、T(t) の生成子が k = e^u の掛け算であること。S は既約。
  4. (P1)〜(P3) をみたす 0 でない表現は、どれも S とユニタリ同値。
  5. 同じ T・V をもつ二つの内積（片方で既約、もう片方に有界に移る）は、正の定数倍を除いて一致。
  外部の分類定理（Gel'fand–Naimark）は使わない。
  断り：自己共役な K̂、D̂ と T(t)、V(u) の一般の対応（Stone・Hille–Yosida の定理）は使わず、要請を T・V で書くことを定義にする。
  (P1)〜(P3) を要請することは量子化の規則で、古典からは導かない。
-/
import CFT.Quantum.AffineUniqueness
import CFT.Quantum.PhysicalInnerProductUniquenessAssembly
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-! ### 座標 k = e^u -/

/-- ψ(k) を u = log k の関数にしたもの：e^{u/2}ψ(e^u)（定義） -/
noncomputable def lc (ψ : ℝ → ℂ) (u : ℝ) : ℂ := ((rexp (u / 2) : ℝ) : ℂ) * ψ (rexp u)

theorem lc_norm (ψ : ℝ → ℂ) : ∫ k in Ioi (0 : ℝ), ‖ψ k‖ ^ 2 = ∫ u, ‖lc ψ u‖ ^ 2 := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn (fun k => ‖ψ k‖ ^ 2)
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show |rexp u| • ‖ψ (rexp u)‖ ^ 2 = ‖((rexp (u / 2) : ℝ) : ℂ) * ψ (rexp u)‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, abs_of_pos (Real.exp_pos u), smul_eq_mul,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem lc_dilation (κ w : ℝ) (ψ : ℝ → ℂ) (u : ℝ) : lc (CFT.Affine.U κ (rexp w) 0 ψ) u = lc ψ (u + w) := by
  have s : Real.sqrt (rexp w) = rexp (w / 2) := by
    rw [show w = w / 2 + w / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    congr 1
    ring
  have e : rexp ((u + w) / 2) = rexp (u / 2) * rexp (w / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold lc CFT.Affine.U
  rw [s, e, show rexp w * rexp u = rexp (u + w) by rw [Real.exp_add, mul_comm], zero_mul, zero_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, Complex.ofReal_mul]
  ring

theorem lc_semigroup (t : ℝ) (ψ : ℝ → ℂ) (u : ℝ) :
    lc (fun k => ((rexp (-(t * k)) : ℝ) : ℂ) * ψ k) u = ((rexp (-(t * rexp u)) : ℝ) : ℂ) * lc ψ u := by
  unfold lc
  ring

theorem lc_surj (f : ℝ → ℂ) : ∃ ψ : ℝ → ℂ, lc ψ = f := by
  refine ⟨fun k => ((rexp (-(Real.log k / 2)) : ℝ) : ℂ) * f (Real.log k), funext fun u => ?_⟩
  show ((rexp (u / 2) : ℝ) : ℂ) * (((rexp (-(Real.log (rexp u) / 2)) : ℝ) : ℂ) * f (Real.log (rexp u))) = f u
  rw [Real.log_exp, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

/-! ### 生成子 -/

/-- (1 − e^{−tk})/(tk)、k = e^u（定義） -/
noncomputable def dq (t : ℝ) : Sym :=
  ⟨fun u => (((1 - rexp (-(|t| * rexp u))) / (|t| * rexp u) : ℝ) : ℂ), by
    constructor
    · rcases eq_or_ne t 0 with rfl | ht
      · simp only [abs_zero, zero_mul, div_zero]
        exact continuous_const
      · have c : Continuous fun u => |t| * rexp u := continuous_const.mul Real.continuous_exp
        exact Complex.continuous_ofReal.comp ((continuous_const.sub (Real.continuous_exp.comp c.neg)).div c fun u =>
          (mul_pos (abs_pos.mpr ht) (Real.exp_pos u)).ne')
    · intro u
      have x0 : 0 ≤ |t| * rexp u := mul_nonneg (abs_nonneg t) (Real.exp_pos u).le
      have a : rexp (-(|t| * rexp u)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr x0)
      have b := Real.add_one_le_exp (-(|t| * rexp u))
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) x0)]
      exact div_le_one_of_le₀ (by linarith) x0⟩

/-- 種類：定理。S の T(t) の生成子は k = e^u の掛け算：kf ∈ L² なら (f − T(t)f)/t → kf（t → 0+） -/
theorem S_generator {f g : L2R} (h : g =ᵐ[volume] fun u => ((rexp u : ℝ) : ℂ) * f u) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (f - S.T t f)) (𝓝[>] 0) (𝓝 g) := by
  have l : Tendsto (fun t => mulL (dq t) g) (𝓝[>] 0) (𝓝 g) := by
    refine mulL_lim (n := fun _ => 1) (fun u => by rw [norm_one]) (Eventually.of_forall fun u => (one_mul _).symm) fun u => ?_
    have d : HasDerivAt (fun x : ℝ => -rexp (-x)) 1 0 := by
      have k := ((hasDerivAt_neg (0 : ℝ)).exp).neg
      simpa using k
    have q := d.tendsto_slope_zero_right
    have m : Tendsto (fun t : ℝ => t * rexp u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have c : Tendsto (fun t : ℝ => t * rexp u) (𝓝 0) (𝓝 (0 * rexp u)) := (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at c
        exact c.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ht (Real.exp_pos u)
    have r := (Complex.continuous_ofReal.tendsto 1).comp (q.comp m)
    rw [Complex.ofReal_one] at r
    refine r.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show (((t * rexp u)⁻¹ • (-rexp (-(0 + t * rexp u)) - -rexp (-0)) : ℝ) : ℂ) = (((1 - rexp (-(|t| * rexp u))) / (|t| * rexp u) : ℝ) : ℂ)
    rw [abs_of_pos (show (0 : ℝ) < t from ht), zero_add, neg_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
    congr 2
    ring
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) < t := ht
  refine Lp.ext ?_
  filter_upwards [mulL_coe (dq t) g, h, Lp.coeFn_smul ((t⁻¹ : ℝ) : ℂ) (f - S.T t f), Lp.coeFn_sub f (S.T t f), S_T t t0.le f] with u h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.sub_apply, h5]
  show (((1 - rexp (-(|t| * rexp u))) / (|t| * rexp u) : ℝ) : ℂ) * (((rexp u : ℝ) : ℂ) * f u) = _
  have e0 : ((rexp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  have c0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t0.ne'
  rw [abs_of_pos t0, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp
  ring

/-! ### 見出し -/

universe u v

/-- 種類：定理（VI.6 の見出し）。物理的内積は (P1)〜(P3) のもとで、ユニタリ同値と正の定数倍を除いて一意 -/
theorem vi6_headline :
    -- 1. 古典：K の値域と affine の括弧
    ((∀ a b pa c l T : ℝ, 0 < b → pa ≠ 0 →
        8 * c ^ 2 * l < (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b
        ∧ (CFT.AlphaVI.Ka * T + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Ta b pa) * CFT.AlphaVI.Kpa b pa
          - (CFT.AlphaVI.Kpa b pa * T + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Tpa a b pa) * CFT.AlphaVI.Ka
          + (CFT.AlphaVI.Kb b pa c l * T + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Tb a pa) * CFT.AlphaVI.Kpb
          - (CFT.AlphaVI.Kpb * T + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Tpb) * CFT.AlphaVI.Kb b pa c l
          = (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l)
      ∧ ∀ c l C : ℝ, 0 < c → 0 < l → ((∃ b, 0 < b ∧ 0 < CFT.WKB.Q c l C b) ↔ 8 * c ^ 2 * l < C))
    -- 2. 座標 k = K − K₀ = e^u
    ∧ ((∀ ψ : ℝ → ℂ, ∫ k in Ioi (0 : ℝ), ‖ψ k‖ ^ 2 = ∫ u, ‖lc ψ u‖ ^ 2)
      ∧ (∀ f : ℝ → ℂ, ∃ ψ, lc ψ = f)
      ∧ (∀ (κ w : ℝ) (ψ : ℝ → ℂ) (u : ℝ), lc (CFT.Affine.U κ (rexp w) 0 ψ) u = lc ψ (u + w))
      ∧ ∀ (t : ℝ) (ψ : ℝ → ℂ) (u : ℝ), lc (fun k => ((rexp (-(t * k)) : ℝ) : ℂ) * ψ k) u = ((rexp (-(t * rexp u)) : ℝ) : ℂ) * lc ψ u)
    -- 3. 標準の表現
    ∧ ((∀ t, 0 ≤ t → ∀ f : L2R, S.T t f =ᵐ[volume] fun u => ((rexp (-(t * rexp u)) : ℝ) : ℂ) * f u)
      ∧ (∀ (w : ℝ) (f : L2R), S.V w f =ᵐ[volume] fun u => f (u + w))
      ∧ (∀ f g : L2R, g =ᵐ[volume] (fun u => ((rexp u : ℝ) : ℂ) * f u) →
          Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (f - S.T t f)) (𝓝[>] 0) (𝓝 g))
      ∧ Irred S)
    -- 4. (P1)〜(P3) をみたす表現はどれも標準の表現とユニタリ同値
    ∧ (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (R : Rep H),
        Irred R → Equivalent R S)
    -- 5. 内積は正の定数倍を除いて一意
    ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (H' : Type v) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] (R : Rep H) (R' : Rep H') (J : H →L[ℂ] H'),
        Irred R → J ≠ 0 → (∀ t, 0 ≤ t → ∀ x, J (R.T t x) = R'.T t (J x)) → (∀ u x, J (R.V u x) = R'.V u (J x)) →
        ∃ c : ℝ, 0 < c ∧ ∀ x y, (inner (J x) (J y) : ℂ) = c * inner x y :=
  ⟨⟨fun a b pa c l T hb hp => ⟨CFT.Phys2.K_gt_min b pa c l hb hp, CFT.Phys2.affine_bracket a b pa c l _ _ T hb.ne' hp⟩,
      CFT.Phys2.physical_branch⟩,
    ⟨lc_norm, lc_surj, lc_dilation, lc_semigroup⟩,
    ⟨S_T, S_V, fun _ _ => S_generator, S_irred⟩,
    fun _ _ _ _ _ _ ir => classification ir,
    fun _ _ _ _ _ _ _ _ _ _ _ ir j0 jT jV => inner_unique ir j0 jT jV⟩

end CFT.PhysInner
