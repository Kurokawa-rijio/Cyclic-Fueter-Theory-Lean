/-
  鍵 K1（XV.1 の組立て）：共形の枠では、重力は静的宇宙の上の自由場 Ω、Yang–Mills は Ω と直接結合せず、
  両者をつなぐのは拘束だけ。

  帯 0 < χ < π の C² 級関数 Ω(η, χ) > 0 と W(η, χ) について、計量 Ω²(−dη² + dχ² + sin²χ dΩ₂²) と
  磁気の ansatz A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ から出発して次を示す。
  1. Einstein–Hilbert の密度：√(−det g) R = sin²χ sin θ (6Ω² − 6Ω□̂Ω)（Ω の 2 次式）。
  2. Yang–Mills の密度：√(−det g) F² は Ω を含まない。
  3. Einstein 方程式 G_ij = 2ℓ²T_ij（2ℓ² = 8πG/g²）の 16 成分すべて ⇔ □̂Ω = Ω（W を含まない線形の式）と、
     Ω と W をつなぐ三つの拘束 M、N₊、N₋。
  計量の jet の値（成分の 1 階・2 階微分）が実際の関数 −Ω²、Ω²、r²、r² sin²θ の微分であることも示す
  （`sq_first`・`sq_second`・`sin_sq_first`・`sin_sq_second`）。
-/
import CFT.Quantum.ConformalConstraintsOnStrip
import CFT.Quantum.YangMillsAnsatzStress

namespace CFT.ConformalEinstein

open Real Set Filter Topology CFT.DiagonalMetricCurvature CFT.DAlembert CFT.TraceKey CFT.YMAnsatz

/-! ### 計量の jet の値は実際の微分 -/

/-- 補題（軽）：F² の 1 階の方向微分は 2F ∂F。仮定：F は帯で C² 級 -/
theorem sq_first (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 2 F strip) {p : ℝ × ℝ} (hp : p ∈ strip) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => F q ^ 2) p v = 2 * F p * fderiv ℝ F p v := by
  have h := (hasFDerivAt_of_C2 hF hp).mul (hasFDerivAt_of_C2 hF hp)
  have hfun : (fun q => F q ^ 2) = fun q => F q * F q := funext fun q => by ring1
  rw [hfun, h.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring1

/-- 補題（中）：F² の 2 階の方向微分は 2(∂_vF ∂_wF + F ∂_v∂_wF)。仮定：F は帯で C² 級 -/
theorem sq_second (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 2 F strip) {p : ℝ × ℝ} (hp : p ∈ strip) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun q => F q ^ 2)) p v w
      = 2 * (fderiv ℝ F p v * fderiv ℝ F p w + F p * fderiv ℝ (fderiv ℝ F) p v w) := by
  have hev : fderiv ℝ (fun q => F q ^ 2) =ᶠ[𝓝 p] fun q => (2 * F q) • fderiv ℝ F q := by
    filter_upwards [isOpen_strip.mem_nhds hp] with q hq
    ext w'
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sq_first F hF hq,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sq_first F hF hq,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
  have h := ((hasFDerivAt_of_C2 hF hp).const_mul (2 : ℝ)).smul (hasFDerivAt_fderiv_of_C2 hF hp)
  rw [hev.fderiv_eq, h.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring1

/-- 補題（軽）：∂_θ sin²θ = 2 sin θ cos θ -/
theorem sin_sq_first (θ : ℝ) : HasDerivAt (fun t : ℝ => sin t ^ 2) (2 * sin θ * cos θ) θ := by
  have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
  have hfun : (fun t : ℝ => sin t ^ 2) = fun t => sin t * sin t := funext fun t => by ring1
  rw [hfun]
  exact h.congr_deriv (by ring1)

/-- 補題（軽）：∂_θ(2 sin θ cos θ) = 2(cos²θ − sin²θ) -/
theorem sin_sq_second (θ : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * sin t * cos t) (2 * (cos θ ^ 2 - sin θ ^ 2)) θ := by
  have h := ((Real.hasDerivAt_sin θ).const_mul 2).mul (Real.hasDerivAt_cos θ)
  exact h.congr_deriv (by ring1)

/-! ### 16 成分の Einstein 方程式 -/

/-- 補題（中）：`einConf` の非対角成分（ηχ を除く）は 0、G_χη = G_ηχ、G_φφ = sin²θ G_θθ -/
theorem einConf_offdiag (O s c su cu Oe Oc Oee Oec Occ : ℝ) :
    let G := einConf O s c su cu Oe Oc Oee Oec Occ
    G 0 2 = 0 ∧ G 0 3 = 0 ∧ G 1 2 = 0 ∧ G 1 3 = 0 ∧ G 2 0 = 0 ∧ G 2 1 = 0 ∧ G 2 3 = 0 ∧
      G 3 0 = 0 ∧ G 3 1 = 0 ∧ G 3 2 = 0 ∧ G 1 0 = G 0 1 ∧ G 3 3 = su ^ 2 * G 2 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 磁気の ansatz の Einstein 方程式（源は Yang–Mills、定義）：一点で 16 成分すべて G_ij = 2ℓ²T_ij。
    W の Yang–Mills の方程式そのものは含めない（ここに書くのは Einstein 方程式だけ）。
    G は計量 Ω²(−dη² + dχ²) + r²dΩ₂²（r = Ω sin χ）から、T はゲージ場 A の場の強さから計算したもの。
    2ℓ² = 8πG/g² -/
def EymFull (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Prop :=
  ∀ i j, einStrip Ω p θ i j
    = 2 * l ^ 2 * ymT (diagMetric (sphH (Ω p) (Ω p) (areaR Ω p) (sin θ)))
        (diagInv (sphH (Ω p) (Ω p) (areaR Ω p) (sin θ)))
        (ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ)) i j

/-- 定理（重）：16 成分の Einstein–Yang–Mills の方程式 ⇔ 四つの成分（ηη, ηχ, χχ, θθ）。
    仮定：Ω は帯で C² 級、Ω ≠ 0、sin θ ≠ 0 -/
theorem eymFull_iff_eymAt (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) :
    EymFull l Ω W (η, χ) θ ↔ EymAt l Ω W (η, χ) θ := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hr : areaR Ω (η, χ) ≠ 0 := mul_ne_zero hne hs
  have hT := ymT_ansatz (Ω (η, χ)) (areaR Ω (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) (cos θ)
    hne hr hθ
  have t00 : tTab (Ω (η, χ)) (areaR Ω (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) 0 0
      = (pE W (η, χ) ^ 2 + pC W (η, χ) ^ 2) / areaR Ω (η, χ) ^ 2
        + Ω (η, χ) ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 / (2 * areaR Ω (η, χ) ^ 4) := rfl
  have t01 : tTab (Ω (η, χ)) (areaR Ω (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) 0 1
      = 2 * (pE W (η, χ) * pC W (η, χ)) / areaR Ω (η, χ) ^ 2 := rfl
  have t11 : tTab (Ω (η, χ)) (areaR Ω (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) 1 1
      = (pE W (η, χ) ^ 2 + pC W (η, χ) ^ 2) / areaR Ω (η, χ) ^ 2
        - Ω (η, χ) ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 / (2 * areaR Ω (η, χ) ^ 4) := rfl
  have t22 : tTab (Ω (η, χ)) (areaR Ω (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) 2 2
      = (1 - W (η, χ) ^ 2) ^ 2 / (2 * areaR Ω (η, χ) ^ 2) := rfl
  have q01 : 2 * l ^ 2 * (2 * (pE W (η, χ) * pC W (η, χ)) / areaR Ω (η, χ) ^ 2)
      = 4 * l ^ 2 * (pE W (η, χ) * pC W (η, χ)) / areaR Ω (η, χ) ^ 2 := by ring1
  have q22 : 2 * l ^ 2 * ((1 - W (η, χ) ^ 2) ^ 2 / (2 * areaR Ω (η, χ) ^ 2))
      = l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 / areaR Ω (η, χ) ^ 2 := by
    first | ring1 | (field_simp; ring1)
  unfold EymFull EymAt
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h 0 0, hT, t00]
    · rw [h 0 1, hT, t01, q01]
    · rw [h 1 1, hT, t11]
    · rw [h 2 2, hT, t22, q22]
  · rintro ⟨h00, h01, h11, h22⟩ i j
    rw [hT]
    have hG := einStrip_eq_einConf Ω hΩ η χ θ h0 h1 hθ hne
    obtain ⟨a02, a03, a12, a13, a20, a21, a23, a30, a31, a32, a10, a33⟩ :=
      einConf_offdiag (Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ)
        (pE Ω (η, χ)) (pC Ω (η, χ)) (pEE Ω (η, χ)) (pEC Ω (η, χ)) (pCC Ω (η, χ))
    rw [← hG] at a02 a03 a12 a13 a20 a21 a23 a30 a31 a32 a10 a33
    have z : (0 : ℝ) = 2 * l ^ 2 * 0 := by ring1
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01.trans q01.symm
    · exact a02.trans z
    · exact a03.trans z
    · exact (a10.trans h01).trans q01.symm
    · exact h11
    · exact a12.trans z
    · exact a13.trans z
    · exact a20.trans z
    · exact a21.trans z
    · exact h22.trans q22.symm
    · exact a23.trans z
    · exact a30.trans z
    · exact a31.trans z
    · exact a32.trans z
    · show einStrip Ω (η, χ) θ 3 3
        = 2 * l ^ 2 * (sin θ ^ 2 * ((1 - W (η, χ) ^ 2) ^ 2 / (2 * areaR Ω (η, χ) ^ 2)))
      rw [a33, h22, ← q22]
      ring1

/-- XV.1 の組立て（定理・重、各点の形）：共形の枠の定理。正であることは考えている点だけで仮定するので、
    Ω = ℓ cos η が時刻 ±π/2 で 0 になる帽子にも |η| < π/2 で使える。
    (1) Einstein–Hilbert の密度は Ω の 2 次式、(2) Yang–Mills の密度は Ω を含まない、
    (3) Einstein–Yang–Mills の 16 成分 ⇔ □̂Ω = Ω（W を含まない線形の式）と拘束 M、N₊、N₋。
    仮定：Ω は帯で C² 級、その点で Ω > 0、0 < θ < π。
    W の微分可能性は仮定しない（微分できない W では pE W, pC W は 0 になり、場の強さの意味をもたない）。ℓ² = 4πG/g² -/
theorem xv1_conformal_frame_at (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip)
    (η χ θ : ℝ) (h0 : 0 < χ) (h1 : χ < π) (hθ0 : 0 < θ) (hθ1 : θ < π) (hO : 0 < Ω (η, χ)) :
    (Real.sqrt (-CFT.ConformalScalarCurvature.diagProd (Ω (η, χ)) (sin χ) (sin θ)) * scalOmega Ω (η, χ) θ
        = sin χ ^ 2 * sin θ * (6 * Ω (η, χ) ^ 2 - 6 * Ω (η, χ) * boxOmega Ω (η, χ) θ)) ∧
    (Real.sqrt (-CFT.ConformalScalarCurvature.diagProd (Ω (η, χ)) (sin χ) (sin θ))
        * ymFsq (diagInv (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
            (ymF (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) (cos θ))
        = sin χ ^ 2 * sin θ * (4 * (pC W (η, χ) ^ 2 - pE W (η, χ) ^ 2) / sin χ ^ 2
            + 2 * (1 - W (η, χ) ^ 2) ^ 2 / sin χ ^ 4)) ∧
    (EymFull l Ω W (η, χ) θ ↔
      (boxOmega Ω (η, χ) θ = Ω (η, χ) ∧
       2 * Ω (η, χ) * (pEE Ω (η, χ) - pCC Ω (η, χ)) + 4 * Ω (η, χ) ^ 2
          - 8 * (cos χ / sin χ) * Ω (η, χ) * pC Ω (η, χ) + 2 * (pE Ω (η, χ) ^ 2 - pC Ω (η, χ) ^ 2)
          = 2 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 / sin χ ^ 4 ∧
       2 * Ω (η, χ) ^ 2 - 2 * Ω (η, χ) * (pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * pEC Ω (η, χ))
          + 4 * (pE Ω (η, χ) + pC Ω (η, χ)) ^ 2
          = 4 * l ^ 2 * (pE W (η, χ) + pC W (η, χ)) ^ 2 / sin χ ^ 2 ∧
       2 * Ω (η, χ) ^ 2 - 2 * Ω (η, χ) * (pEE Ω (η, χ) + pCC Ω (η, χ) - 2 * pEC Ω (η, χ))
          + 4 * (pE Ω (η, χ) - pC Ω (η, χ)) ^ 2
          = 4 * l ^ 2 * (pE W (η, χ) - pC W (η, χ)) ^ 2 / sin χ ^ 2)) := by
  have hs : 0 < sin χ := sin_pos_of_pos_of_lt_pi h0 h1
  have hθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ1
  refine ⟨?_, ?_, ?_⟩
  · exact CFT.ConformalScalarCurvature.eh_density_coordinate_volume (Ω (η, χ)) (jetO Ω (η, χ)) (jetQ Ω (η, χ))
      (sin χ) (cos χ) (sin θ) (cos θ) hO hs hθ (sin_sq_add_cos_sq χ)
  · rw [CFT.ConformalScalarCurvature.sqrt_neg_diagProd _ _ _ hO.le hs.le hθ.le]
    exact ym_density_no_conformal_factor (Ω (η, χ)) (sin χ) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ))
      (sin θ) (cos θ) hO.ne' hs.ne' hθ.ne'
  · rw [eymFull_iff_eymAt l Ω W hΩ η χ θ h0 h1 hθ.ne' hO.ne',
      eym_strip_iff l Ω W hΩ η χ θ h0 h1 hθ.ne' hO.ne']
    have hb : boxOmega Ω (η, χ) θ
        = -pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * cos χ / sin χ * pC Ω (η, χ) :=
      boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs.ne' hθ.ne'
    have hq : 2 * cos χ / sin χ * pC Ω (η, χ) = 2 * (cos χ / sin χ) * pC Ω (η, χ) := by ring1
    have hiff : (pEE Ω (η, χ) - pCC Ω (η, χ) - 2 * (cos χ / sin χ) * pC Ω (η, χ) + Ω (η, χ) = 0)
        ↔ boxOmega Ω (η, χ) θ = Ω (η, χ) := by
      rw [hb, hq]
      constructor <;> intro h <;> linarith
    rw [hiff]

/-- XV.1 の組立て（定理・重）：共形の枠の定理。
    (1) Einstein–Hilbert の密度は Ω の 2 次式、(2) Yang–Mills の密度は Ω を含まない、
    (3) Einstein–Yang–Mills の 16 成分 ⇔ □̂Ω = Ω（W を含まない線形の式）と拘束 M、N₊、N₋。
    仮定：Ω は帯で C² 級で正、0 < θ < π。ℓ² = 4πG/g² -/
theorem xv1_conformal_frame_headline (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip)
    (hpos : ∀ p ∈ strip, 0 < Ω p) (η χ θ : ℝ) (h0 : 0 < χ) (h1 : χ < π) (hθ0 : 0 < θ) (hθ1 : θ < π) :
    (Real.sqrt (-CFT.ConformalScalarCurvature.diagProd (Ω (η, χ)) (sin χ) (sin θ)) * scalOmega Ω (η, χ) θ
        = sin χ ^ 2 * sin θ * (6 * Ω (η, χ) ^ 2 - 6 * Ω (η, χ) * boxOmega Ω (η, χ) θ)) ∧
    (Real.sqrt (-CFT.ConformalScalarCurvature.diagProd (Ω (η, χ)) (sin χ) (sin θ))
        * ymFsq (diagInv (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
            (ymF (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) (cos θ))
        = sin χ ^ 2 * sin θ * (4 * (pC W (η, χ) ^ 2 - pE W (η, χ) ^ 2) / sin χ ^ 2
            + 2 * (1 - W (η, χ) ^ 2) ^ 2 / sin χ ^ 4)) ∧
    (EymFull l Ω W (η, χ) θ ↔
      (boxOmega Ω (η, χ) θ = Ω (η, χ) ∧
       2 * Ω (η, χ) * (pEE Ω (η, χ) - pCC Ω (η, χ)) + 4 * Ω (η, χ) ^ 2
          - 8 * (cos χ / sin χ) * Ω (η, χ) * pC Ω (η, χ) + 2 * (pE Ω (η, χ) ^ 2 - pC Ω (η, χ) ^ 2)
          = 2 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 / sin χ ^ 4 ∧
       2 * Ω (η, χ) ^ 2 - 2 * Ω (η, χ) * (pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * pEC Ω (η, χ))
          + 4 * (pE Ω (η, χ) + pC Ω (η, χ)) ^ 2
          = 4 * l ^ 2 * (pE W (η, χ) + pC W (η, χ)) ^ 2 / sin χ ^ 2 ∧
       2 * Ω (η, χ) ^ 2 - 2 * Ω (η, χ) * (pEE Ω (η, χ) + pCC Ω (η, χ) - 2 * pEC Ω (η, χ))
          + 4 * (pE Ω (η, χ) - pC Ω (η, χ)) ^ 2
          = 4 * l ^ 2 * (pE W (η, χ) - pC W (η, χ)) ^ 2 / sin χ ^ 2)) :=
  xv1_conformal_frame_at l Ω W hΩ η χ θ h0 h1 hθ0 hθ1 (hpos _ (mem_strip h0 h1))

end CFT.ConformalEinstein
