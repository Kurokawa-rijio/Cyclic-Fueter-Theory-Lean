/-
  鍵 K6（V.5）の見出し：帽子の極での Dirac 作用素は limit point。

  1. `endpoint_zero`・`limitPoint_of_half_le`（`DiracLimitPoint`）：κ ≥ 1/2 なら、最大の定義域の境界形式は端点で 0。
  2. `not_limitPoint_of_lt_half`：0 ≤ κ < 1/2 では limit point でない（κ ≥ 1/2 は外せない）。
  3. `weyl_one_dim`：どの λ ∈ ℂ でも、端点の近くで L² の二つの解は Wronskian が 0（比例する）。
  4. 帽子（r = sin χ、W = cos χ）の球対称な Dirac 場 Ψ = (uε + v x̂σε)/r では、断面の作用素 D_A が、左の極 s = χ でも右の極
     s = π − χ でも (F, G) = (v, u) についての κ = 1 の作用素（cot s = 1/s + 有界な関数）になる（`cap_left_pole`・`cap_right_pole`）。
     したがって両方の極が limit point で、境界条件は要らない（`cap_limitPoint`）。
  p, q はエネルギー・質量などの有界な項。一般の κ（ほかの部分波）と帽子の部分波の対応は、一重項（κ = 1）だけを示した。
-/
import CFT.Quantum.DiracLimitPoint
import CFT.Quantum.TwistDirac2D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace CFT.LimitPoint -- 帽子の極（V.5）

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 1. κ < 1/2 の例 -/

/-- 補題（中）：微分が連続なら `IsAC` -/
theorem isAC_of_deriv {δ : ℝ} {F f : ℝ → ℂ} (h : ∀ s ∈ Ioc 0 δ, HasDerivAt F (f s) s) (hc : ContinuousOn f (Ioc 0 δ)) :
    IsAC δ F f := by
  intro a b ha hab hb
  have sub : Icc a b ⊆ Ioc 0 δ := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans hb⟩
  have i : IntervalIntegrable f volume a b := (hc.mono sub).intervalIntegrable_of_Icc hab
  refine ⟨i, (integral_eq_sub_of_hasDerivAt (fun x hx => h x (sub ?_)) i).symm⟩
  rwa [uIcc_of_le hab] at hx

/-- 補題（中）：σ > −1/2 なら s^σ は (0, δ) で L² -/
theorem rpow_l2 {δ σ : ℝ} (hδ : 0 < δ) (hσ : -(1 / 2) < σ) :
    Memℒp (fun s : ℝ => ((s ^ σ : ℝ) : ℂ)) 2 (volume.restrict (Ioo 0 δ)) := by
  have hc : ContinuousOn (fun s : ℝ => ((s ^ σ : ℝ) : ℂ)) (Ioo 0 δ) :=
    Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl hx.1.ne')
  rw [memℒp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Ioo)]
  have i : IntegrableOn (fun s : ℝ => s ^ (σ * 2)) (Ioo 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp (intervalIntegrable_rpow' (by linarith))
  refine IntegrableOn.congr_fun i (fun s hs => ?_) measurableSet_Ioo
  beta_reduce
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs.1.le _), Real.rpow_mul hs.1.le, Real.rpow_two]

/-- 補題（中）：s^σ の微分は σ/s·s^σ -/
theorem rpow_isAC {δ σ : ℝ} : IsAC δ (fun s : ℝ => ((s ^ σ : ℝ) : ℂ)) fun s => ((σ / s * s ^ σ : ℝ) : ℂ) := by
  refine isAC_of_deriv (fun s hs => ?_) ?_
  · have k := (Real.hasDerivAt_rpow_const (p := σ) (Or.inl hs.1.ne')).ofReal_comp
    refine k.congr_deriv ?_
    rw [Real.rpow_sub_one hs.1.ne']
    congr 1
    ring1
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne').mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl hx.1.ne')

/-- 定理（重）：0 ≤ κ < 1/2 では端点は limit point でない。(s^{−κ}, 0) と (0, s^κ) の境界形式は 1 -/
theorem not_limitPoint_of_lt_half {δ κ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ κ) (hκ : κ < 1 / 2) :
    ¬LimitPointAt δ κ (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro L
  have z : Memℒp (fun _ : ℝ => (0 : ℂ)) 2 (volume.restrict (Ioo 0 δ)) := memℒp_const 0
  have ac0 : IsAC δ (fun _ => 0) fun _ => 0 := isAC_of_deriv (fun s _ => hasDerivAt_const s 0) continuousOn_const
  have D1 : MaxDom δ κ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun s => ((s ^ (-κ) : ℝ) : ℂ)) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) := by
    refine ⟨rpow_l2 hδ (by linarith), z, z, z, ?_, ?_⟩
    · have k := rpow_isAC (δ := δ) (σ := -κ)
      have e : (fun s : ℝ => (0 : ℂ) - (((κ / s : ℝ) : ℂ) + 0) * ((s ^ (-κ) : ℝ) : ℂ) - 0 * 0)
          = fun s => ((-κ / s * s ^ (-κ) : ℝ) : ℂ) := by
        funext s
        push_cast
        ring1
      rw [e]
      exact k
    · have e : (fun s : ℝ => (((κ / s : ℝ) : ℂ) + 0) * 0 + 0 * ((s ^ (-κ) : ℝ) : ℂ) - 0) = fun _ => 0 := by
        funext s
        ring1
      rw [e]
      exact ac0
  have D2 : MaxDom δ κ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun s => ((s ^ κ : ℝ) : ℂ)) (fun _ => 0)
      (fun _ => 0) := by
    refine ⟨z, rpow_l2 hδ (by linarith), z, z, ?_, ?_⟩
    · have e : (fun s : ℝ => (0 : ℂ) - (((κ / s : ℝ) : ℂ) + 0) * 0 - 0 * ((s ^ κ : ℝ) : ℂ)) = fun _ => 0 := by
        funext s
        ring1
      rw [e]
      exact ac0
    · have k := rpow_isAC (δ := δ) (σ := κ)
      have e : (fun s : ℝ => (((κ / s : ℝ) : ℂ) + 0) * ((s ^ κ : ℝ) : ℂ) + 0 * 0 - 0) = fun s => ((κ / s * s ^ κ : ℝ) : ℂ) := by
        funext s
        push_cast
        ring1
      rw [e]
      exact k
  have t := L _ _ _ _ _ _ _ _ D1 D2
  have o : Tendsto (fun s : ℝ => ((s ^ (-κ) : ℝ) : ℂ) * (starRingEnd ℂ) ((s ^ κ : ℝ) : ℂ) - 0 * (starRingEnd ℂ) 0) (𝓝[>] 0)
      (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [Complex.conj_ofReal, zero_mul, sub_zero, ← Complex.ofReal_mul, ← Real.rpow_add hs', neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  exact one_ne_zero (tendsto_nhds_unique o t)

/-! ### 2. Weyl の形 -/

/-- H(F, G) = λ(F, G) の (0, δ) での解（定義、実際の微分） -/
def IsSol (δ κ : ℝ) (a p q : ℝ → ℂ) (lam : ℂ) (F G : ℝ → ℂ) : Prop := ∀ s ∈ Ioo 0 δ,
  HasDerivAt F (lam * G s - (((κ / s : ℝ) : ℂ) + a s) * F s - p s * G s) s ∧
    HasDerivAt G ((((κ / s : ℝ) : ℂ) + a s) * G s + q s * F s - lam * F s) s

/-- 補題（中）：L² の解は、少し短い区間の最大の定義域に入る -/
theorem sol_maxDom {δ κ : ℝ} (hδ : 0 < δ) {a p q F G : ℝ → ℂ} {lam : ℂ} (ca : ContinuousOn a (Ioo 0 δ))
    (cp : ContinuousOn p (Ioo 0 δ)) (cq : ContinuousOn q (Ioo 0 δ)) (h : IsSol δ κ a p q lam F G)
    (hF : Memℒp F 2 (volume.restrict (Ioo 0 δ))) (hG : Memℒp G 2 (volume.restrict (Ioo 0 δ))) :
    MaxDom (δ / 2) κ a p q F G (fun s => lam * F s) (fun s => lam * G s) := by
  have hle : volume.restrict (Ioo 0 (δ / 2)) ≤ volume.restrict (Ioo (0 : ℝ) δ) :=
    Measure.restrict_mono (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl
  have sub : Ioc 0 (δ / 2) ⊆ Ioo 0 δ := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have cF : ContinuousOn F (Ioo 0 δ) := fun s hs => (h s hs).1.continuousAt.continuousWithinAt
  have cG : ContinuousOn G (Ioo 0 δ) := fun s hs => (h s hs).2.continuousAt.continuousWithinAt
  have cw : ContinuousOn (fun s => ((κ / s : ℝ) : ℂ) + a s) (Ioo 0 δ) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne')).add ca
  have F2 := hF.mono_measure hle
  have G2 := hG.mono_measure hle
  exact ⟨F2, G2, F2.const_mul lam, G2.const_mul lam,
    isAC_of_deriv (fun s hs => (h s (sub hs)).1)
      ((((continuousOn_const.mul cG).sub (cw.mul cF)).sub (cp.mul cG)).mono sub),
    isAC_of_deriv (fun s hs => (h s (sub hs)).2)
      ((((cw.mul cG).add (cq.mul cF)).sub (continuousOn_const.mul cF)).mono sub)⟩

/-- 定理（重）：κ ≥ 1/2 なら、どの λ ∈ ℂ でも、端点の近くで L² の二つの解は Wronskian F₁G₂ − G₁F₂ が 0（一次従属）。
    仮定：a, p, q は (0, δ) で連続で有界 -/
theorem weyl_one_dim {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 / 2 ≤ κ) {a p q F₁ G₁ F₂ G₂ : ℝ → ℂ} {lam : ℂ}
    (ca : ContinuousOn a (Ioo 0 δ)) (cp : ContinuousOn p (Ioo 0 δ)) (cq : ContinuousOn q (Ioo 0 δ))
    (ba : ∃ B, ∀ s ∈ Ioo 0 δ, ‖a s‖ ≤ B) (bp : ∃ B, ∀ s ∈ Ioo 0 δ, ‖p s‖ ≤ B) (bq : ∃ B, ∀ s ∈ Ioo 0 δ, ‖q s‖ ≤ B)
    (h1 : IsSol δ κ a p q lam F₁ G₁) (h2 : IsSol δ κ a p q lam F₂ G₂)
    (f1 : Memℒp F₁ 2 (volume.restrict (Ioo 0 δ))) (g1 : Memℒp G₁ 2 (volume.restrict (Ioo 0 δ)))
    (f2 : Memℒp F₂ 2 (volume.restrict (Ioo 0 δ))) (g2 : Memℒp G₂ 2 (volume.restrict (Ioo 0 δ))) :
    ∀ s ∈ Ioo 0 δ, F₁ s * G₂ s - G₁ s * F₂ s = 0 := by
  have hd2 : 0 < δ / 2 := half_pos hδ
  have ss : Ioo 0 (δ / 2) ⊆ Ioo 0 δ := Ioo_subset_Ioo le_rfl (by linarith)
  have bd : ∀ {f : ℝ → ℂ}, ContinuousOn f (Ioo 0 δ) → (∃ B, ∀ s ∈ Ioo 0 δ, ‖f s‖ ≤ B) → Bdd (δ / 2) f := fun cf ⟨B, hB⟩ =>
    ⟨(cf.mono ss).aestronglyMeasurable measurableSet_Ioo, B, fun s hs => hB s (ss hs)⟩
  obtain ⟨tf1, tg1⟩ := endpoint_zero hd2 hκ (bd ca ba) (bd cp bp) (bd cq bq) (sol_maxDom hδ ca cp cq h1 f1 g1)
  obtain ⟨tf2, tg2⟩ := endpoint_zero hd2 hκ (bd ca ba) (bd cp bp) (bd cq bq) (sol_maxDom hδ ca cp cq h2 f2 g2)
  have dW : ∀ t ∈ Ioo 0 δ, HasDerivAt (fun s => F₁ s * G₂ s - G₁ s * F₂ s) 0 t := by
    intro t ht
    refine (((h1 t ht).1.mul (h2 t ht).2).sub ((h1 t ht).2.mul (h2 t ht).1)).congr_deriv ?_
    ring1
  intro s hs
  have l1 : Tendsto (fun t => F₁ t * G₂ t - G₁ t * F₂ t) (𝓝[>] 0) (𝓝 (0 * 0 - 0 * 0)) := (tf1.mul tg2).sub (tg1.mul tf2)
  have l2 : Tendsto (fun t => F₁ t * G₂ t - G₁ t * F₂ t) (𝓝[>] 0) (𝓝 (F₁ s * G₂ s - G₁ s * F₂ s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, hδ⟩ : (0 : ℝ) ∈ Ico 0 δ)] with t ht
    exact CFT.TwistDirac.const_on_Ioo dW hs ht
  have k := tendsto_nhds_unique l2 l1
  rwa [mul_zero, sub_zero] at k

/-! ### 3. 帽子の極 -/

/-- cot s − 1/s（定義） -/
noncomputable def capA (s : ℝ) : ℝ := Real.cos s / Real.sin s - 1 / s

/-- 補題（重）：0 < s < 1 で |cot s − 1/s| ≤ 1 -/
theorem capA_le {s : ℝ} (h : s ∈ Ioo 0 1) : |capA s| ≤ 1 := by
  have h1 := Real.sin_gt_sub_cube h.1 h.2.le
  have h2 := Real.sin_lt h.1
  have h3 := Real.one_sub_sq_div_two_le_cos (x := s)
  have h4 := Real.cos_le_one s
  have s0 := h.1
  have s2 : s ^ 2 < 1 := by nlinarith [h.2]
  have hs : 0 < Real.sin s := by nlinarith [pow_pos s0 3]
  have e : capA s = (s * Real.cos s - Real.sin s) / (Real.sin s * s) := by
    unfold capA
    rw [div_sub_div _ _ hs.ne' s0.ne']
    congr 1
    ring1
  have d : 0 < Real.sin s * s := mul_pos hs s0
  have ds : 3 / 4 * s ^ 2 ≤ Real.sin s * s := by nlinarith [mul_pos s0 s0]
  have cb : s ^ 3 ≤ s ^ 2 := by nlinarith [mul_pos s0 s0, h.2]
  rw [e, abs_le, le_div_iff₀ d, div_le_iff₀ d]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 s0.le]
  · nlinarith [mul_le_mul_of_nonneg_left h4 s0.le]

/-- 補題（中）：cot s − 1/s は (0, 1) で連続で有界 -/
theorem capA_bdd : Bdd 1 fun s => ((capA s : ℝ) : ℂ) := by
  have c : ContinuousOn (fun s => ((capA s : ℝ) : ℂ)) (Ioo 0 1) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun x hx =>
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three])).ne').sub
      (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne')
  refine ⟨c.aestronglyMeasurable measurableSet_Ioo, 1, fun s hs => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact capA_le hs

/-- 定理（組立て・重）：帽子の極（κ = 1、1/s + a(s) = cot s）は、有界な項 p, q をどう加えても limit point -/
theorem cap_limitPoint {p q : ℝ → ℂ} (hp : Bdd 1 p) (hq : Bdd 1 q) : LimitPointAt 1 1 (fun s => ((capA s : ℝ) : ℂ)) p q :=
  limitPoint_of_half_le one_pos (by norm_num) capA_bdd hp hq

open CFT.TwistDirac CFT.FrameDirac CFT.BridgeTwist in
/-- 定理（重）：左の極。s = χ = 2 arctan|x|、(F, G) = (v, u) とすると、帽子の断面の作用素は
    D_AΨ = ((F′ + cot s·F)ε − (−G′ + cot s·G)(x̂·σ)ε)/sin s、cot s = 1/s + a(s) -/
theorem cap_left_pole {u v : ℝ → ℂ} {x : Fin 3 → ℝ} {u1 v1 : ℂ} (hx : 0 < nr x)
    (hu : HasDerivAt u u1 (2 * Real.arctan (nr x))) (hv : HasDerivAt v v1 (2 * Real.arctan (nr x))) :
    DA Real.sin (fun s => 2 * Real.arctan s) Real.cos (sph Real.sin (fun s => 2 * Real.arctan s) u v) x
      = (((Real.sin (2 * Real.arctan (nr x)))⁻¹ : ℝ) * (v1 + (((1 / (2 * Real.arctan (nr x)) : ℝ) : ℂ)
            + ((capA (2 * Real.arctan (nr x)) : ℝ) : ℂ)) * v (2 * Real.arctan (nr x))) : ℂ) • e2
        + (-(((Real.sin (2 * Real.arctan (nr x)))⁻¹ : ℝ) * (-u1 + (((1 / (2 * Real.arctan (nr x)) : ℝ) : ℂ)
            + ((capA (2 * Real.arctan (nr x)) : ℝ) : ℂ)) * u (2 * Real.arctan (nr x)))) : ℂ) • xe x := by
  obtain ⟨p1, p2, p3⟩ := round_slice_example hx
  have k := DA_reduced (r := Real.sin) (P := fun s => 2 * Real.arctan s) (W := Real.cos) (u := u) (v := v) hx p2 p1 p3 hu hv
  have c : ((1 / (2 * Real.arctan (nr x)) : ℝ) : ℂ) + ((capA (2 * Real.arctan (nr x)) : ℝ) : ℂ)
      = ((Real.cos (2 * Real.arctan (nr x)) / Real.sin (2 * Real.arctan (nr x)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    unfold capA
    ring1
  rw [k, c]
  beta_reduce
  module

open CFT.TwistDirac CFT.FrameDirac CFT.BridgeTwist in
/-- 定理（重）：右の極。s = π − χ、(F, G)(s) = (v, u)(π − s) とすると、
    D_AΨ = (−(F′ + cot s·F)ε + (−G′ + cot s·G)(x̂·σ)ε)/sin s。左の極と同じ κ = 1 の作用素（全体の符号だけが違う） -/
theorem cap_right_pole {u v F G : ℝ → ℂ} {x : Fin 3 → ℝ} {F1 G1 : ℂ} (hx : 0 < nr x) (eF : ∀ s, F s = v (Real.pi - s))
    (eG : ∀ s, G s = u (Real.pi - s)) (hF : HasDerivAt F F1 (Real.pi - 2 * Real.arctan (nr x)))
    (hG : HasDerivAt G G1 (Real.pi - 2 * Real.arctan (nr x))) :
    DA Real.sin (fun s => 2 * Real.arctan s) Real.cos (sph Real.sin (fun s => 2 * Real.arctan s) u v) x
      = (-(((Real.sin (Real.pi - 2 * Real.arctan (nr x)))⁻¹ : ℝ) * (F1 + (((1 / (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)
            + ((capA (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)) * F (Real.pi - 2 * Real.arctan (nr x)))) : ℂ) • e2
        + (((Real.sin (Real.pi - 2 * Real.arctan (nr x)))⁻¹ : ℝ) * (-G1 + (((1 / (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)
            + ((capA (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)) * G (Real.pi - 2 * Real.arctan (nr x))) : ℂ) • xe x := by
  obtain ⟨p1, p2, p3⟩ := round_slice_example hx
  have back : ∀ {f g : ℝ → ℂ} {f1 : ℂ}, (∀ s, f s = g (Real.pi - s)) → HasDerivAt f f1 (Real.pi - 2 * Real.arctan (nr x)) →
      HasDerivAt g (-f1) (2 * Real.arctan (nr x)) := fun {f g f1} e hf => by
    have k := HasDerivAt.scomp (2 * Real.arctan (nr x)) (h := fun t : ℝ => Real.pi - t) hf
      ((hasDerivAt_id' (2 * Real.arctan (nr x))).const_sub Real.pi)
    have q : f ∘ (fun t : ℝ => Real.pi - t) = g := by
      funext t
      show f (Real.pi - t) = g t
      rw [e, sub_sub_cancel]
    rw [q] at k
    exact k.congr_deriv (by rw [neg_smul, one_smul])
  have k := DA_reduced (r := Real.sin) (P := fun s => 2 * Real.arctan s) (W := Real.cos) (u := u) (v := v) hx p2 p1 p3
    (back eG hG) (back eF hF)
  have c : ((1 / (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ) + ((capA (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)
      = -((Real.cos (2 * Real.arctan (nr x)) / Real.sin (2 * Real.arctan (nr x)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_neg]
    congr 1
    unfold capA
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    ring1
  rw [k, c, eF, eG, sub_sub_cancel, Real.sin_pi_sub]
  beta_reduce
  module

open CFT.TwistDirac CFT.FrameDirac CFT.BridgeTwist in
/-- V.5 の見出し（組立て・重）。Weyl の交代定理は使わない。
    (1) H(F, G) = (−G′ + (κ/s + a)G + qF, F′ + (κ/s + a)F + pG)（a, p, q は有界で可測）は、κ ≥ 1/2 なら端点で limit point：
        最大の定義域のどの二つの元でも境界形式 F₁G₂* − G₁F₂* → 0。
    (2) 0 ≤ κ < 1/2 では limit point でない例がある。
    (3) 帽子の極は κ = 1、κ/s + a(s) = cot s で、limit point。
    (4) 左の極（s = χ）と右の極（s = π − χ）で、帽子の断面の Dirac 作用素 D_A の一重項の部分はこの形（(F, G) = (v, u)） -/
theorem v5_headline :
    (∀ (δ κ : ℝ) (a p q : ℝ → ℂ), 0 < δ → 1 / 2 ≤ κ → Bdd δ a → Bdd δ p → Bdd δ q → LimitPointAt δ κ a p q) ∧
    (∀ δ κ : ℝ, 0 < δ → 0 ≤ κ → κ < 1 / 2 → ¬LimitPointAt δ κ (fun _ => 0) (fun _ => 0) (fun _ => 0)) ∧
    ((∀ p q : ℝ → ℂ, Bdd 1 p → Bdd 1 q → LimitPointAt 1 1 (fun s => ((capA s : ℝ) : ℂ)) p q) ∧
      ∀ s : ℝ, 1 / s + capA s = Real.cos s / Real.sin s) ∧
    (∀ (u v : ℝ → ℂ) (x : Fin 3 → ℝ) (u1 v1 : ℂ), 0 < nr x → HasDerivAt u u1 (2 * Real.arctan (nr x)) →
      HasDerivAt v v1 (2 * Real.arctan (nr x)) →
      DA Real.sin (fun s => 2 * Real.arctan s) Real.cos (sph Real.sin (fun s => 2 * Real.arctan s) u v) x
        = (((Real.sin (2 * Real.arctan (nr x)))⁻¹ : ℝ) * (v1 + (((1 / (2 * Real.arctan (nr x)) : ℝ) : ℂ)
              + ((capA (2 * Real.arctan (nr x)) : ℝ) : ℂ)) * v (2 * Real.arctan (nr x))) : ℂ) • e2
          + (-(((Real.sin (2 * Real.arctan (nr x)))⁻¹ : ℝ) * (-u1 + (((1 / (2 * Real.arctan (nr x)) : ℝ) : ℂ)
              + ((capA (2 * Real.arctan (nr x)) : ℝ) : ℂ)) * u (2 * Real.arctan (nr x)))) : ℂ) • xe x) ∧
    ∀ (u v F G : ℝ → ℂ) (x : Fin 3 → ℝ) (F1 G1 : ℂ), 0 < nr x → (∀ s, F s = v (Real.pi - s)) → (∀ s, G s = u (Real.pi - s)) →
      HasDerivAt F F1 (Real.pi - 2 * Real.arctan (nr x)) → HasDerivAt G G1 (Real.pi - 2 * Real.arctan (nr x)) →
      DA Real.sin (fun s => 2 * Real.arctan s) Real.cos (sph Real.sin (fun s => 2 * Real.arctan s) u v) x
        = (-(((Real.sin (Real.pi - 2 * Real.arctan (nr x)))⁻¹ : ℝ) * (F1 + (((1 / (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)
              + ((capA (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)) * F (Real.pi - 2 * Real.arctan (nr x)))) : ℂ) • e2
          + (((Real.sin (Real.pi - 2 * Real.arctan (nr x)))⁻¹ : ℝ) * (-G1 + (((1 / (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)
              + ((capA (Real.pi - 2 * Real.arctan (nr x)) : ℝ) : ℂ)) * G (Real.pi - 2 * Real.arctan (nr x))) : ℂ) • xe x :=
  ⟨fun _ _ _ _ _ hδ hκ ha hp hq => limitPoint_of_half_le hδ hκ ha hp hq,
    fun _ _ hδ h0 hκ => not_limitPoint_of_lt_half hδ h0 hκ,
    ⟨fun _ _ hp hq => cap_limitPoint hp hq, fun s => by unfold capA; ring1⟩,
    fun _ _ _ _ _ hx hu hv => cap_left_pole hx hu hv, fun _ _ _ _ _ _ _ hx eF eG hF hG => cap_right_pole hx eF eG hF hG⟩

end CFT.LimitPoint
