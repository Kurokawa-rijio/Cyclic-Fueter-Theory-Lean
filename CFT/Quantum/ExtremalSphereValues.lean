/-
  XIII.4（2）：共形平坦な解の、時間対称で W = r′ の切り口の極値球面では、r″ は 0 か −1/ℓ に限る。

  計量 Ω²(−dη² + dΩ₃²)、r = Ω sin χ、切り口 η = 0 の固有の長さ ds = Ω dχ、′ = d/ds。時間対称（Ω_η = 0）で W = r′、χ₀ で r′ = 0 とする。
  Einstein 方程式（4 成分）と実際の微分から、r = ℓ、r″ = sin χ₀ Ω_ηη/Ω²、r″ ∈ {0, −1/ℓ}（首と帽子の値）を導く（`extremal_values`）。
  r = ℓ も仮定ではなく結論。値は二つに離れているので、連続な族では変わらない（`no_transition`）：
  一つの Ω のままで、帽子の球面を首の球面に連続に変えることはできない。
-/
import CFT.Quantum.StaticConformalFlat

namespace CFT.ConformalEinstein

set_option maxHeartbeats 1000000

open Real Set Filter Topology CFT.DAlembert CFT.TraceKey

/-- 極値球面の値（定理・重、XIII.4）。仮定：Ω, W は帯で C² 級、χ₀ で Ω > 0、切り口の全体で Ω_η = 0、χ₀ の近くで W = r′ = r_χ/Ω、
    r′(χ₀) = 0、(0, χ₀) で磁気の Einstein 方程式。結論の W_χ/Ω は dW/ds = r″ -/
theorem extremal_values {l : ℝ} (hl : 0 < l) {Ω W : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip) (hW : ContDiffOn ℝ 2 W strip)
    {χ₀ θ : ℝ} (h0 : 0 < χ₀) (h1 : χ₀ < π) (hθ : sin θ ≠ 0) (hpos : 0 < Ω (0, χ₀))
    (hT : ∀ χ, 0 < χ → χ < π → pE Ω (0, χ) = 0)
    (hr : ∀ᶠ χ in 𝓝 χ₀, W (0, χ) = pC (areaR Ω) (0, χ) / Ω (0, χ)) (hx : pC (areaR Ω) (0, χ₀) = 0)
    (hE : EymAt l Ω W (0, χ₀) θ) :
    areaR Ω (0, χ₀) = l ∧
      HasDerivAt (fun χ => pC (areaR Ω) (0, χ) / Ω (0, χ)) (Ω (0, χ₀) * (sin χ₀ * pEE Ω (0, χ₀) / Ω (0, χ₀) ^ 2)) χ₀ ∧
      (sin χ₀ * pEE Ω (0, χ₀) / Ω (0, χ₀) ^ 2 = 0 ∨ sin χ₀ * pEE Ω (0, χ₀) / Ω (0, χ₀) ^ 2 = -1 / l) := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have sc := sin_sq_add_cos_sq χ₀
  have lC : HasDerivAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) χ₀ := (hasDerivAt_const χ₀ (0 : ℝ)).prod (hasDerivAt_id' χ₀)
  have mS := mem_strip (η := 0) h0 h1
  obtain ⟨hR, -, r2⟩ := areaR_second Ω hΩ 0 χ₀ h0 h1
  obtain ⟨-, r1, -⟩ := areaR_first_mixed Ω hΩ 0 χ₀ h0 h1
  rw [hx] at r1
  -- Ω_ηχ = 0
  have zEC : pEC Ω (0, χ₀) = 0 := by
    have g := curve_deriv2 hΩ (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) (1, 0) χ₀ lC mS
    have g0 : HasDerivAt (fun s : ℝ => fderiv ℝ Ω (0, s) (1, 0)) 0 χ₀ := by
      refine (hasDerivAt_const χ₀ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h0 h1] with s hs'
      exact hT s hs'.1 hs'.2
    have e : fderiv ℝ (fderiv ℝ Ω) (0, χ₀) (0, 1) (1, 0) = 0 := g.unique g0
    have sy : pEC Ω (0, χ₀) = pCE Ω (0, χ₀) := mixed_symm hΩ mS
    rw [sy]
    exact e
  obtain ⟨e1, e2, e3, e4⟩ := (eym_strip_iff l Ω W hΩ 0 χ₀ θ h0 h1 hθ hpos.ne').1 hE
  have W0 : W (0, χ₀) = 0 := by rw [hr.self_of_nhds, hx, zero_div]
  have hTc := hT χ₀ h0 h1
  rw [hTc, W0] at e2
  rw [hTc, zEC] at e3 e4
  -- W の微分
  have dW : HasDerivAt (fun χ => W (0, χ)) (pC W (0, χ₀)) χ₀ :=
    curve_deriv hW (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) χ₀ lC mS
  have dO : HasDerivAt (fun χ => Ω (0, χ)) (pC Ω (0, χ₀)) χ₀ :=
    curve_deriv hΩ (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) χ₀ lC mS
  have dR : HasDerivAt (fun χ => pC (areaR Ω) (0, χ)) (pCC (areaR Ω) (0, χ₀)) χ₀ :=
    curve_deriv2 hR (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) (0, 1) χ₀ lC mS
  have dQ := dR.div dO hpos.ne'
  have Wc := dW.unique (dQ.congr_of_eventuallyEq hr)
  rw [hx, zero_mul, sub_zero, r2] at Wc
  generalize pEE Ω (0, χ₀) = Oee at *
  generalize pCC Ω (0, χ₀) = Occ at *
  generalize pC Ω (0, χ₀) = Oc at *
  generalize pE W (0, χ₀) = We at *
  generalize hwc : pC W (0, χ₀) = wc at *
  have ar : areaR Ω (0, χ₀) = Ω (0, χ₀) * sin χ₀ := rfl
  rw [ar]
  generalize Ω (0, χ₀) = O at *
  generalize sin χ₀ = s at *
  generalize cos χ₀ = c at *
  have hs0 := hs.ne'
  have hO0 := hpos.ne'
  have c1 : c / s * s = c := div_mul_cancel₀ _ hs0
  have f1 : Oee * s - Occ * s - 2 * c * Oc + O * s = 0 := by linear_combination s * e1 + 2 * Oc * c1
  have f2 : (2 * O * (Oee - Occ) + 4 * O ^ 2) * s ^ 4 - 8 * c * s ^ 3 * O * Oc - 2 * Oc ^ 2 * s ^ 4 = 2 * l ^ 2 := by
    have k := (eq_div_iff (pow_ne_zero 4 hs0)).1 e2
    linear_combination k + 8 * O * Oc * s ^ 3 * c1
  have f3 : (2 * O ^ 2 - 2 * O * (Oee + Occ) + 4 * Oc ^ 2) * s ^ 2 = 4 * l ^ 2 * (We + wc) ^ 2 := by
    have k := (eq_div_iff (pow_ne_zero 2 hs0)).1 e3
    linear_combination k
  have f4 : (2 * O ^ 2 - 2 * O * (Oee + Occ) + 4 * Oc ^ 2) * s ^ 2 = 4 * l ^ 2 * (We - wc) ^ 2 := by
    have k := (eq_div_iff (pow_ne_zero 2 hs0)).1 e4
    linear_combination k
  -- 半径
  have g2 : (O * s) ^ 2 = l ^ 2 := by
    linear_combination (1 / 2) * f2 - O * s ^ 3 * f1 - s ^ 2 * (O * c + Oc * s) * r1 - O ^ 2 * s ^ 2 * sc
  have hrl : O * s = l := (pow_left_inj₀ (by positivity) hl.le two_ne_zero).1 g2
  -- W_χ = Ω r″
  have g3 : wc * O = Oee * s := by
    have k : wc * O = Occ * s + 2 * Oc * c - O * s := by
      rw [Wc, sq, mul_div_mul_right _ _ hO0, div_mul_cancel₀ _ hO0]
    linear_combination k - f1
  have y1 : wc = O * (s * Oee / O ^ 2) := by
    field_simp
    linear_combination O * g3
  have g4 : We * wc = 0 := by
    have : l ^ 2 * (We * wc) = 0 := by linear_combination (1 / 16) * (f4 - f3)
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  refine ⟨hrl, ?_, ?_⟩
  · rw [← y1, ← hwc]
    exact dW.congr_of_eventuallyEq (hr.mono fun _ h => h.symm)
  · rcases mul_eq_zero.1 g4 with h | h
    · -- W_η = 0
      have g5 : wc * (O ^ 2 * s + l ^ 2 * wc) = 0 := by
        rw [h] at f3
        linear_combination (-1 / 4) * f3 + O * s * g3 + (1 / 2) * O * s * f1 - Oc * s * r1
      rcases mul_eq_zero.1 g5 with k | k
      · left
        have : O * (s * Oee / O ^ 2) = 0 := by rw [← y1, k]
        exact (mul_eq_zero.1 this).resolve_left hO0
      · right
        have : O * (s * Oee / O ^ 2) = O * (-1 / l) := by
          rw [← y1]
          have hl0 := hl.ne'
          field_simp
          have : l * (wc * l + O) = 0 := by
            linear_combination k - O * hrl
          linarith [(mul_eq_zero.1 this).resolve_left hl0]
        exact mul_left_cancel₀ hO0 this
    · left
      have : O * (s * Oee / O ^ 2) = 0 := by rw [← y1, h]
      exact (mul_eq_zero.1 this).resolve_left hO0

/-- 移り変わりの不存在（定理・中）：連結な集合の上で連続で、値が 0 か −1/ℓ だけの関数は定数 -/
theorem no_transition {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {l : ℝ} (hl : 0 < l) {y : X → ℝ}
    (hy : ContinuousOn y S) (h : ∀ x ∈ S, y x = 0 ∨ y x = -1 / l) {a b : X} (ha : a ∈ S) (hb : b ∈ S) : y a = y b := by
  have hn : -1 / l < 0 := div_neg_of_neg_of_pos (by norm_num) hl
  by_contra hab
  have key : ∀ u ∈ S, ∀ v ∈ S, y u = -1 / l → y v = 0 → False := fun u hu v hv h1 h2 => by
    have hi := hS.intermediate_value hu hv hy
    have hm : -1 / l / 2 ∈ Icc (y u) (y v) := by
      rw [h1, h2]
      constructor <;> linarith
    obtain ⟨z, hz, e⟩ := hi hm
    rcases h z hz with k | k <;> rw [k] at e <;> linarith
  rcases h a ha with h1 | h1 <;> rcases h b hb with h2 | h2
  · exact hab (h1.trans h2.symm)
  · exact key b hb a ha h2 h1
  · exact key a ha b hb h1 h2
  · exact hab (h1.trans h2.symm)

end CFT.ConformalEinstein

