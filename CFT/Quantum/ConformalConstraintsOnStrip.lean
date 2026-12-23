/-
  鍵 K1（XV.1・XIV.8 の共通部分、段 b）：拘束を実際の関数 Ω(η, χ)、W(η, χ) につなぐ。

  帯 0 < χ < π の上の C² 級関数 Ω について、計量 Ω²(−dη² + dχ²) + r²dΩ₂²（r = Ω sin χ）の
  Einstein テンソルを、成分の関数 N = A = Ω、R = r の実際の 1 階・2 階偏微分を入れて定義する（`einStrip`）。
  r の偏微分は積の微分から
    r_η = Ω_η sin χ、r_χ = Ω_χ sin χ + Ω cos χ、r_ηη = Ω_ηη sin χ、r_ηχ = Ω_ηχ sin χ + Ω_η cos χ、
    r_χχ = Ω_χχ sin χ + 2Ω_χ cos χ − Ω sin χ
  となり、段 a の `einConf` に一致する。したがって、磁気の ansatz の Einstein 方程式は、帯の各点で
  トレースの方程式と拘束 M、N± の組と同値になる（`eym_strip_iff`）。

  仮定：Ω は帯で C² 級で零点をもたない、sin θ ≠ 0。
  残る同定：応力の成分の形が Yang–Mills の作用（場の強さ F）から出ること（段 c）。
-/
import CFT.Quantum.ConformalEinsteinComponents
import CFT.Quantum.ConformalTraceKey

namespace CFT.ConformalEinstein

open Real Set CFT.DiagonalMetricCurvature CFT.DAlembert CFT.TraceKey

/-- 補題（中）：r = Ω sin χ の 1 階偏微分と混合偏微分。
    r_η = Ω_η sin χ、r_χ = Ω_χ sin χ + Ω cos χ、r_ηχ = Ω_ηχ sin χ + Ω_η cos χ。
    仮定：Ω は帯で C² 級 -/
theorem areaR_first_mixed (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE (areaR Ω) (η, χ) = pE Ω (η, χ) * sin χ ∧
    pC (areaR Ω) (η, χ) = pC Ω (η, χ) * sin χ + Ω (η, χ) * cos χ ∧
    pEC (areaR Ω) (η, χ) = pEC Ω (η, χ) * sin χ + pE Ω (η, χ) * cos χ := by
  have hr : ContDiffOn ℝ 2 (areaR Ω) strip := (areaR_second Ω hΩ η χ h0 h1).1
  have hm : ∀ t : ℝ, ((t, χ) : ℝ × ℝ) ∈ strip := fun t => mem_strip h0 h1
  have hlE : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t := fun t =>
    (hasDerivAt_id' t).prod (hasDerivAt_const t χ)
  have hlC : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) χ := fun t =>
    (hasDerivAt_const χ t).prod (hasDerivAt_id' χ)
  have hE : ∀ t : ℝ, pE (areaR Ω) (t, χ) = pE Ω (t, χ) * sin χ := by
    intro t
    have a1 := curve_deriv hr (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t (hlE t) (hm t)
    have a2 := (curve_deriv hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t (hlE t) (hm t)).mul_const (sin χ)
    exact a1.unique a2
  have hC : ∀ t : ℝ, pC (areaR Ω) (t, χ) = pC Ω (t, χ) * sin χ + Ω (t, χ) * cos χ := by
    intro t
    have a1 := curve_deriv hr (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) χ (hlC t) (hm t)
    have a2 := (curve_deriv hΩ (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) χ (hlC t) (hm t)).mul
      (Real.hasDerivAt_sin χ)
    exact a1.unique a2
  refine ⟨hE η, hC η, ?_⟩
  have b1 : HasDerivAt (fun s : ℝ => pC (areaR Ω) (s, χ)) (pEC (areaR Ω) (η, χ)) η :=
    curve_deriv2 hr (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) η (hlE η) (hm η)
  have b2 : HasDerivAt (fun s : ℝ => pC Ω (s, χ) * sin χ + Ω (s, χ) * cos χ)
      (pEC Ω (η, χ) * sin χ + pE Ω (η, χ) * cos χ) η :=
    ((curve_deriv2 hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) η (hlE η) (hm η)).mul_const (sin χ)).add
      ((curve_deriv hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (hlE η) (hm η)).mul_const (cos χ))
  rw [funext hC] at b1
  exact b1.unique b2

/-- 計量 Ω²(−dη² + dχ²) + r²dΩ₂² の Einstein テンソル（定義）。N = A = Ω、R = r = Ω sin χ の
    実際の偏微分を計量の jet に入れ、一般の公式（Christoffel 記号 → Ricci テンソル → Einstein テンソル）で組み立てる -/
noncomputable def einStrip (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  einsteinOf (diagMetric (sphH (Ω p) (Ω p) (areaR Ω p) (sin θ)))
    (diagInv (sphH (Ω p) (Ω p) (areaR Ω p) (sin θ)))
    (sphJet (Ω p) (Ω p) (areaR Ω p) (sin θ) (cos θ) (pE Ω p) (pC Ω p) (pE Ω p) (pC Ω p)
      (pE (areaR Ω) p) (pC (areaR Ω) p) (pEE Ω p) (pEC Ω p) (pCC Ω p) (pEE Ω p) (pEC Ω p) (pCC Ω p)
      (pEE (areaR Ω) p) (pEC (areaR Ω) p) (pCC (areaR Ω) p)).chr2
    (sphJet (Ω p) (Ω p) (areaR Ω p) (sin θ) (cos θ) (pE Ω p) (pC Ω p) (pE Ω p) (pC Ω p)
      (pE (areaR Ω) p) (pC (areaR Ω) p) (pEE Ω p) (pEC Ω p) (pCC Ω p) (pEE Ω p) (pEC Ω p) (pCC Ω p)
      (pEE (areaR Ω) p) (pEC (areaR Ω) p) (pCC (areaR Ω) p)).dchr2

/-- 定理（中）：実際の関数から作った Einstein テンソルは、段 a の表 `einConf` に等しい。
    仮定：Ω は帯で C² 級、Ω ≠ 0、sin θ ≠ 0 -/
theorem einStrip_eq_einConf (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) :
    einStrip Ω (η, χ) θ = einConf (Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ)
      (pE Ω (η, χ)) (pC Ω (η, χ)) (pEE Ω (η, χ)) (pEC Ω (η, χ)) (pCC Ω (η, χ)) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  obtain ⟨hE, hC, hEC⟩ := areaR_first_mixed Ω hΩ η χ h0 h1
  obtain ⟨-, hEE, hCC⟩ := areaR_second Ω hΩ η χ h0 h1
  have hr : areaR Ω (η, χ) = Ω (η, χ) * sin χ := rfl
  unfold einStrip
  rw [hE, hC, hEC, hEE, hCC, hr]
  exact einConf_eq_einsteinOf (Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ)
    (pE Ω (η, χ)) (pC Ω (η, χ)) (pEE Ω (η, χ)) (pEC Ω (η, χ)) (pCC Ω (η, χ)) hne hs hθ

/-- 帯の一点での磁気の ansatz の Einstein 方程式（定義）。Einstein テンソルは `einStrip`、
    応力は W(η, χ) の実際の偏微分から。l は ℓ（ℓ² = 4πG/g²） -/
def EymAt (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Prop :=
  einStrip Ω p θ 0 0 = 2 * l ^ 2 * ((pE W p ^ 2 + pC W p ^ 2) / areaR Ω p ^ 2
      + Ω p ^ 2 * (1 - W p ^ 2) ^ 2 / (2 * areaR Ω p ^ 4)) ∧
  einStrip Ω p θ 0 1 = 4 * l ^ 2 * (pE W p * pC W p) / areaR Ω p ^ 2 ∧
  einStrip Ω p θ 1 1 = 2 * l ^ 2 * ((pE W p ^ 2 + pC W p ^ 2) / areaR Ω p ^ 2
      - Ω p ^ 2 * (1 - W p ^ 2) ^ 2 / (2 * areaR Ω p ^ 4)) ∧
  einStrip Ω p θ 2 2 = l ^ 2 * (1 - W p ^ 2) ^ 2 / areaR Ω p ^ 2

/-- XV.1 の拘束（定理・重、実際の関数の形）：帯の各点で、磁気の ansatz の Einstein 方程式は
    トレースの方程式 Ω_ηη − Ω_χχ − 2cot χ Ω_χ + Ω = 0 と拘束 M、N₊、N₋ の組と同値。
    仮定：Ω は帯で C² 級、Ω ≠ 0、sin θ ≠ 0 -/
theorem eym_strip_iff (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) :
    EymAt l Ω W (η, χ) θ ↔
      (pEE Ω (η, χ) - pCC Ω (η, χ) - 2 * (cos χ / sin χ) * pC Ω (η, χ) + Ω (η, χ) = 0 ∧
       2 * Ω (η, χ) * (pEE Ω (η, χ) - pCC Ω (η, χ)) + 4 * Ω (η, χ) ^ 2
          - 8 * (cos χ / sin χ) * Ω (η, χ) * pC Ω (η, χ) + 2 * (pE Ω (η, χ) ^ 2 - pC Ω (η, χ) ^ 2)
          = 2 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 / sin χ ^ 4 ∧
       2 * Ω (η, χ) ^ 2 - 2 * Ω (η, χ) * (pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * pEC Ω (η, χ))
          + 4 * (pE Ω (η, χ) + pC Ω (η, χ)) ^ 2
          = 4 * l ^ 2 * (pE W (η, χ) + pC W (η, χ)) ^ 2 / sin χ ^ 2 ∧
       2 * Ω (η, χ) ^ 2 - 2 * Ω (η, χ) * (pEE Ω (η, χ) + pCC Ω (η, χ) - 2 * pEC Ω (η, χ))
          + 4 * (pE Ω (η, χ) - pC Ω (η, χ)) ^ 2
          = 4 * l ^ 2 * (pE W (η, χ) - pC W (η, χ)) ^ 2 / sin χ ^ 2) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  unfold EymAt
  rw [einStrip_eq_einConf Ω hΩ η χ θ h0 h1 hθ hne]
  exact eym_iff_trace_and_constraints (Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ)
    (pE Ω (η, χ)) (pC Ω (η, χ)) (pEE Ω (η, χ)) (pEC Ω (η, χ)) (pCC Ω (η, χ)) l (W (η, χ))
    (pE W (η, χ)) (pC W (η, χ)) hne hs (sin_sq_add_cos_sq χ)

end CFT.ConformalEinstein
