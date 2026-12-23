/-
  鍵 K1（XV.7）の訂正：首の一意性を、帯 0 < χ < π の上だけの仮定で述べる。

  前の定理 `CFT.NeckSelection.xv7_neck_unique_from_field_equations` は、微分と不変性の仮定を
  すべての実数 χ（χ = 0 を含む）に課していた。すると (sin χ Ω)′ = 0 が ℝ 全体で成り立ち、
  χ = 0 での値から Ω ≡ 0 となって、仮定 Ω > 0 と矛盾する（独立の検証で見つかった誤り）。
  ここでは仮定を帯の上だけに置き、結論を同値の形にする。首自身が左辺をみたすので空虚ではない。

  考え方：
  * ξ₀ の不変性 Ω_η = 0 と、ξ₁ の不変性の η = 0 の式から (sin χ Ω)′ = 0。区間 (0, π) の上で Ω = a/sin χ。
    W も同じで W = c（定数）。逆に、この形の配位は三つの生成子すべてで不変（`invariant_iff`）。
  * 拘束 M（Einstein の ηη 成分とトレース）に代入すると a² = ℓ²(1 − c²)²。
  * W の方程式は c(1 − c²) = 0。a ≠ 0 なので c = 0、a² = ℓ²。
-/
import CFT.Quantum.CapOrbitGroup
import CFT.Quantum.SphericalReductionIntegral

namespace CFT.NeckIsometry

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein CFT.NeckInvariant

/-- 帯の上の配位 (Ω, W) が sl(2,ℝ) の三つの生成子 ξ₀, ξ₁, ξ₂ で不変（定義）。微分は実際の偏微分 -/
def IsInvariant (Ω W : ℝ × ℝ → ℝ) : Prop :=
  ∀ η χ : ℝ, 0 < χ → χ < π →
    (deltaOmega 1 0 0 (pE Ω (η, χ)) (pC Ω (η, χ)) (Ω (η, χ)) = 0 ∧
     deltaOmega (sin η * cos χ) (cos η * sin χ) (cos η * cos χ) (pE Ω (η, χ)) (pC Ω (η, χ)) (Ω (η, χ)) = 0 ∧
     deltaOmega (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (Ω (η, χ)) = 0) ∧
    (deltaW 1 0 (pE W (η, χ)) (pC W (η, χ)) = 0 ∧
     deltaW (sin η * cos χ) (cos η * sin χ) (pE W (η, χ)) (pC W (η, χ)) = 0 ∧
     deltaW (cos η * cos χ) (-(sin η * sin χ)) (pE W (η, χ)) (pC W (η, χ)) = 0)

/-- 帯の上の Einstein–Yang–Mills の方程式（定義）：Einstein の 16 成分と W の方程式 -/
def IsEym (l : ℝ) (Ω W : ℝ × ℝ → ℝ) : Prop :=
  ∀ η χ : ℝ, 0 < χ → χ < π →
    (∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W (η, χ) θ) ∧
    pEE W (η, χ) - pCC W (η, χ) = W (η, χ) * (1 - W (η, χ) ^ 2) / sin χ ^ 2

/-- 補題（軽）：帯の上の C² 級関数は各点で微分可能 -/
theorem diff_strip {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f strip) {η χ : ℝ} (h0 : 0 < χ) (h1 : χ < π) :
    DifferentiableAt ℝ f (η, χ) :=
  (hasFDerivAt_of_C2 hf (mem_strip h0 h1)).differentiableAt

/-- 補題（中）：開区間 (0, π) で微分が 0 の関数は定数 -/
theorem const_on_Ioo {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < t → t < π → HasDerivAt f 0 t) {x : ℝ} (h0 : 0 < x)
    (h1 : x < π) : f x = f (π / 2) := by
  have hp := pi_pos
  have hm : (π / 2) ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have h := (convex_Ioo 0 π).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun t ht => (hf t ht.1 ht.2).hasDerivWithinAt) (fun t _ => by rw [norm_zero]) hm (⟨h0, h1⟩ : x ∈ Ioo 0 π)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- 補題（軽）：近くで等しい関数の 2 階偏微分は等しい -/
theorem second_congr {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] h) :
    pEE f p = pEE h p ∧ pEC f p = pEC h p ∧ pCC f p = pCC h p := by
  have k : fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ h) p := e.fderiv.fderiv_eq
  unfold pEE pEC pCC
  rw [k]
  exact ⟨rfl, rfl, rfl⟩

/-- 補題（軽）：帯の上で等しい関数は、帯の点の近くで等しい -/
theorem eventually_of_strip {f h : ℝ × ℝ → ℝ} (e : ∀ η χ : ℝ, 0 < χ → χ < π → f (η, χ) = h (η, χ)) {η χ : ℝ}
    (h0 : 0 < χ) (h1 : χ < π) : f =ᶠ[𝓝 (η, χ)] h := by
  filter_upwards [isOpen_strip.mem_nhds (mem_strip (η := η) h0 h1)] with p hp
  exact e p.1 p.2 hp.1 hp.2

/-- 補題（中）：a/sin χ は帯で C² 級 -/
theorem neckO_C2 (a : ℝ) : ContDiffOn ℝ 2 (neckO a) strip := by
  have hfun : neckO a = CFT.Superposition.supO 0 a := by
    funext p
    show a / sin p.2 = 0 * cos p.1 + a / sin p.2
    ring1
  rw [hfun]
  exact CFT.Superposition.supO_C2 0 a

/-- 計算（中）：a/sin χ の 1 階・2 階の偏微分 -/
theorem neckO_partials (a η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE (neckO a) (η, χ) = 0 ∧ pC (neckO a) (η, χ) = -(a * cos χ) / (sin χ * sin χ) ∧
    pEE (neckO a) (η, χ) = 0 ∧ pCC (neckO a) (η, χ) = a * (sin χ ^ 2 + 2 * cos χ ^ 2) / sin χ ^ 3 := by
  have hfun : neckO a = CFT.Superposition.supO 0 a := by
    funext p
    show a / sin p.2 = 0 * cos p.1 + a / sin p.2
    ring1
  obtain ⟨dE, dC, dEE, -, dCC⟩ := CFT.Superposition.supO_partials 0 a η χ h0 h1
  rw [← hfun] at dE dC dEE dCC
  exact ⟨dE.trans (by ring1), dC, dEE.trans (by ring1), dCC⟩

/-- 定理（重）：帯の上で、三つの生成子で不変 ⇔ Ω = a/sin χ、W = c（定数）。
    仮定：Ω, W は帯で C² 級（極での条件は置かない） -/
theorem invariant_iff (Ω W : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (hW : ContDiffOn ℝ 2 W strip) :
    IsInvariant Ω W ↔ ∃ a c : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) = a / sin χ ∧ W (η, χ) = c := by
  constructor
  · intro h
    -- η によらない
    have eE : ∀ η χ : ℝ, 0 < χ → χ < π → pE Ω (η, χ) = 0 ∧ pE W (η, χ) = 0 := by
      intro η χ h0 h1
      obtain ⟨⟨a1, -, -⟩, b1, -, -⟩ := h η χ h0 h1
      unfold deltaOmega at a1
      unfold deltaW at b1
      constructor <;> linarith
    have stat : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f strip → (∀ η χ : ℝ, 0 < χ → χ < π → pE f (η, χ) = 0) →
        ∀ η χ : ℝ, 0 < χ → χ < π → f (η, χ) = f (0, χ) := by
      intro f hf hz η χ h0 h1
      have d : ∀ t : ℝ, HasDerivAt (fun s => f (s, χ)) 0 t := fun t => by
        have k := CFT.ReducedAction.line_pE (diff_strip hf (η := t) h0 h1)
        rwa [hz t χ h0 h1] at k
      exact is_const_of_deriv_eq_zero (f := fun s => f (s, χ)) (fun t => (d t).differentiableAt)
        (fun t => (d t).deriv) η 0
    -- η = 0 の線の上で (sin χ Ω)′ = 0、W′ = 0
    have rO : ∀ t : ℝ, 0 < t → t < π → HasDerivAt (fun s => Ω (0, s) * sin s) 0 t := by
      intro t h0 h1
      have k := (CFT.ReducedAction.line_pC (diff_strip hΩ (η := 0) h0 h1)).mul (Real.hasDerivAt_sin t)
      obtain ⟨⟨-, a2, -⟩, -⟩ := h 0 t h0 h1
      unfold deltaOmega at a2
      rw [sin_zero, cos_zero] at a2
      refine k.congr_deriv ?_
      show pC Ω (0, t) * sin t + Ω (0, t) * cos t = 0
      linarith
    have rW : ∀ t : ℝ, 0 < t → t < π → HasDerivAt (fun s => W (0, s)) 0 t := by
      intro t h0 h1
      have k := CFT.ReducedAction.line_pC (diff_strip hW (η := 0) h0 h1)
      obtain ⟨-, -, b2, -⟩ := h 0 t h0 h1
      unfold deltaW at b2
      rw [sin_zero, cos_zero] at b2
      have b3 : sin t * pC W (0, t) = 0 := by linarith
      have b4 := (mul_eq_zero.mp b3).resolve_left (sin_pos_of_pos_of_lt_pi h0 h1).ne'
      rwa [b4] at k
    refine ⟨Ω (0, π / 2) * sin (π / 2), W (0, π / 2), fun η χ h0 h1 => ⟨?_, ?_⟩⟩
    · rw [stat hΩ (fun η χ h0 h1 => (eE η χ h0 h1).1) η χ h0 h1, eq_div_iff (sin_pos_of_pos_of_lt_pi h0 h1).ne']
      exact const_on_Ioo rO h0 h1
    · rw [stat hW (fun η χ h0 h1 => (eE η χ h0 h1).2) η χ h0 h1]
      exact const_on_Ioo rW h0 h1
  · rintro ⟨a, c, h⟩ η χ h0 h1
    have eO : Ω =ᶠ[𝓝 (η, χ)] neckO a := eventually_of_strip (fun η χ h0 h1 => (h η χ h0 h1).1) h0 h1
    have eW : W =ᶠ[𝓝 (η, χ)] fun _ => c := eventually_of_strip (fun η χ h0 h1 => (h η χ h0 h1).2) h0 h1
    obtain ⟨dE, dC, -, -⟩ := neckO_partials a η χ h0 h1
    have hj : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ (sin_pos_of_pos_of_lt_pi h0 h1).ne'
    rw [CFT.ReducedAction.pE_congr eO, CFT.ReducedAction.pC_congr eO, CFT.ReducedAction.pE_congr eW,
      CFT.ReducedAction.pC_congr eW, dE, dC, pE_const, pC_const, (h η χ h0 h1).1]
    unfold deltaOmega deltaW
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · ring1
    · linear_combination (-(cos η * cos χ * a * (sin χ)⁻¹)) * hj
    · linear_combination (sin η * cos χ * a * (sin χ)⁻¹) * hj
    · ring1
    · ring1
    · ring1

/-- 補題（中）：Einstein–Yang–Mills の方程式は、帯の上の値だけで決まる。仮定：C² 級、Ω ≠ 0 -/
theorem eym_congr (l : ℝ) {Ω W Ω' W' : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip) (hΩ' : ContDiffOn ℝ 2 Ω' strip)
    (eO : ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) = Ω' (η, χ)) (eW : ∀ η χ : ℝ, 0 < χ → χ < π → W (η, χ) = W' (η, χ))
    (hne : ∀ η χ : ℝ, 0 < χ → χ < π → Ω' (η, χ) ≠ 0) : IsEym l Ω W ↔ IsEym l Ω' W' := by
  have key : ∀ η χ : ℝ, 0 < χ → χ < π →
      (((∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W (η, χ) θ) ∧
        pEE W (η, χ) - pCC W (η, χ) = W (η, χ) * (1 - W (η, χ) ^ 2) / sin χ ^ 2) ↔
      ((∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω' W' (η, χ) θ) ∧
        pEE W' (η, χ) - pCC W' (η, χ) = W' (η, χ) * (1 - W' (η, χ) ^ 2) / sin χ ^ 2)) := by
    intro η χ h0 h1
    have fO := eventually_of_strip eO (η := η) h0 h1
    have fW := eventually_of_strip eW (η := η) h0 h1
    obtain ⟨o1, o2, o3⟩ := second_congr fO
    obtain ⟨w1, -, w3⟩ := second_congr fW
    have n' := hne η χ h0 h1
    have n : Ω (η, χ) ≠ 0 := by rwa [eO η χ h0 h1]
    refine and_congr (forall_congr' fun θ => imp_congr_right fun hθ => ?_) ?_
    · rw [eymFull_iff_eymAt l Ω W hΩ η χ θ h0 h1 hθ n, eym_strip_iff l Ω W hΩ η χ θ h0 h1 hθ n,
        eymFull_iff_eymAt l Ω' W' hΩ' η χ θ h0 h1 hθ n', eym_strip_iff l Ω' W' hΩ' η χ θ h0 h1 hθ n',
        o1, o2, o3, CFT.ReducedAction.pE_congr fO, CFT.ReducedAction.pC_congr fO,
        CFT.ReducedAction.pE_congr fW, CFT.ReducedAction.pC_congr fW, eO η χ h0 h1, eW η χ h0 h1]
    · rw [w1, w3, eW η χ h0 h1]
  constructor
  · intro h η χ h0 h1
    exact (key η χ h0 h1).mp (h η χ h0 h1)
  · intro h η χ h0 h1
    exact (key η χ h0 h1).mpr (h η χ h0 h1)

/-- 補題（重）：Ω = a/sin χ、W = c が Einstein–Yang–Mills の方程式をみたせば、a² = ℓ²(1 − c²)² かつ c(1 − c²) = 0。
    仮定：a ≠ 0 -/
theorem neck_family_constraint (l a c : ℝ) (ha : a ≠ 0) (h : IsEym l (neckO a) (fun _ => c)) :
    a ^ 2 = l ^ 2 * (1 - c ^ 2) ^ 2 ∧ c * (1 - c ^ 2) = 0 := by
  have hp := pi_pos
  have h1 : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  obtain ⟨hE, hY⟩ := h 0 1 one_pos h1
  have hs : sin (1 : ℝ) ≠ 0 := (sin_pos_of_pos_of_lt_pi one_pos h1).ne'
  have hhalf : sin (π / 2) ≠ 0 := by
    rw [sin_pi_div_two]
    exact one_ne_zero
  have hO : neckO a ((0 : ℝ), (1 : ℝ)) = a / sin 1 := rfl
  have hne : neckO a ((0 : ℝ), (1 : ℝ)) ≠ 0 := div_ne_zero ha hs
  have hA := (eym_strip_iff l (neckO a) (fun _ => c) (neckO_C2 a) 0 1 (π / 2) one_pos h1 hhalf hne).mp
    ((eymFull_iff_eymAt l (neckO a) (fun _ => c) (neckO_C2 a) 0 1 (π / 2) one_pos h1 hhalf hne).mp (hE _ hhalf))
  obtain ⟨-, h2, -, -⟩ := hA
  obtain ⟨dE, dC, dEE, dCC⟩ := neckO_partials a 0 1 one_pos h1
  rw [dE, dC, dEE, dCC, hO] at h2
  try beta_reduce at h2
  have ht := sin_sq_add_cos_sq (1 : ℝ)
  have hj : sin (1 : ℝ) * (sin 1)⁻¹ = 1 := mul_inv_cancel₀ hs
  constructor
  · linear_combination (sin 1 ^ 4 / 2) * h2 + (((sin 1)⁻¹*sin 1 + 1)*(-a ^ 2*cos 1 ^ 2*(sin 1)⁻¹ ^ 2*sin 1 ^ 2 - a ^ 2*cos 1 ^ 2 + a ^ 2*(sin 1)⁻¹ ^ 2*sin 1 ^ 4 - a ^ 2*sin 1 ^ 2 + (sin 1)⁻¹ ^ 2*c ^ 4*l ^ 2*sin 1 ^ 2 - 2*(sin 1)⁻¹ ^ 2*c ^ 2*l ^ 2*sin 1 ^ 2 + (sin 1)⁻¹ ^ 2*l ^ 2*sin 1 ^ 2 + c ^ 4*l ^ 2 - 2*c ^ 2*l ^ 2 + l ^ 2)) * hj + (-a ^ 2) * ht
  · have z : ∀ v : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun _ : ℝ × ℝ => c) ((0 : ℝ), (1 : ℝ)) v v = 0 := by
      intro v
      rw [fderiv_const]
      show fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ →L[ℝ] ℝ)) ((0 : ℝ), (1 : ℝ)) v v = 0
      rw [fderiv_const_apply]
      first | rfl | simp
    have z1 : pEE (fun _ : ℝ × ℝ => c) ((0 : ℝ), (1 : ℝ)) = 0 := z (1, 0)
    have z2 : pCC (fun _ : ℝ × ℝ => c) ((0 : ℝ), (1 : ℝ)) = 0 := z (0, 1)
    rw [z1, z2, sub_zero] at hY
    rcases div_eq_zero_iff.mp hY.symm with q | q
    · exact q
    · exact absurd q (pow_ne_zero 2 hs)

/-- XV.7 の一意性（定理・重、訂正版）：帯の上で C² 級、Ω > 0 の配位について、
    sl(2,ℝ) で不変で Einstein–Yang–Mills の方程式をみたす ⇔ 首 Ω = ℓ/sin χ、W = 0。
    右から左があるので、仮定は空虚ではない。仮定：ℓ > 0 -/
theorem neck_unique_iff (l : ℝ) (hl : 0 < l) (Ω W : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip)
    (hW : ContDiffOn ℝ 2 W strip) (hpos : ∀ p ∈ strip, 0 < Ω p) :
    (IsInvariant Ω W ∧ IsEym l Ω W) ↔
      ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) = l / sin χ ∧ W (η, χ) = 0 := by
  constructor
  · rintro ⟨hI, hF⟩
    obtain ⟨a, c, h⟩ := (invariant_iff Ω W hΩ hW).mp hI
    have hp := pi_pos
    have ha : 0 < a := by
      have m0 : (0 : ℝ) < π / 2 := by linarith
      have m1 : π / 2 < π := by linarith
      have k := hpos (0, π / 2) (mem_strip m0 m1)
      rw [(h 0 (π / 2) m0 m1).1, sin_pi_div_two, div_one] at k
      exact k
    have hF' : IsEym l (neckO a) (fun _ => c) :=
      (eym_congr l hΩ (neckO_C2 a) (fun η χ h0 h1 => (h η χ h0 h1).1) (fun η χ h0 h1 => (h η χ h0 h1).2)
        (fun η χ h0 h1 => div_ne_zero ha.ne' (sin_pos_of_pos_of_lt_pi h0 h1).ne')).mp hF
    obtain ⟨q1, q2⟩ := neck_family_constraint l a c ha.ne' hF'
    have hc : c = 0 := by
      rcases mul_eq_zero.mp q2 with q | q
      · exact q
      · rw [q] at q1
        have : a ^ 2 = 0 := by linarith
        exact absurd this (pow_ne_zero 2 ha.ne')
    rw [hc] at q1
    have hal : a = l := by
      have e : (a - l) * (a + l) = 0 := by linear_combination q1
      rcases mul_eq_zero.mp e with q | q <;> linarith
    intro η χ h0 h1
    obtain ⟨k1, k2⟩ := h η χ h0 h1
    exact ⟨by rw [k1, hal], by rw [k2, hc]⟩
  · intro h
    refine ⟨(invariant_iff Ω W hΩ hW).mpr ⟨l, 0, h⟩, ?_⟩
    refine (eym_congr l hΩ (neckO_C2 l) (W' := fun _ => 0) (fun η χ h0 h1 => (h η χ h0 h1).1)
      (fun η χ h0 h1 => (h η χ h0 h1).2)
      (fun η χ h0 h1 => div_ne_zero hl.ne' (sin_pos_of_pos_of_lt_pi h0 h1).ne')).mpr ?_
    intro η χ h0 h1
    exact neck_eym l hl.ne' η χ h0 h1

/-- XV.7 の見出し（組立て・重、訂正版）。
    (1) 不変性だけでは Ω = a/sin χ、W = c まで。(2) 不変で場の方程式をみたすのは首だけ（同値）。
    (3) 首の不変性と場の方程式、ゲージの対称性 = 首の等長変換、帽子は不変でなく軌道の上を動く（`xv7_headline`）。
    仮定：ℓ > 0、Ω, W は帯で C² 級、(2) では Ω > 0 -/
theorem xv7_headline_strip (l : ℝ) (hl : 0 < l) :
    (∀ Ω W : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Ω strip → ContDiffOn ℝ 2 W strip →
      ((IsInvariant Ω W ↔ ∃ a c : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) = a / sin χ ∧ W (η, χ) = c) ∧
       ((∀ p ∈ strip, 0 < Ω p) → ((IsInvariant Ω W ∧ IsEym l Ω W) ↔
          ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) = l / sin χ ∧ W (η, χ) = 0)))) ∧
    ((∀ η χ : ℝ, 0 < χ → χ < π →
      (deltaOmega 1 0 0 0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0 ∧
       deltaOmega (sin η * cos χ) (cos η * sin χ) (cos η * cos χ) 0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0 ∧
       deltaOmega (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ)) 0 (-(l * cos χ) / sin χ ^ 2)
         (l / sin χ) = 0) ∧
      pE (neckO l) (η, χ) = 0 ∧ pC (neckO l) (η, χ) = -(l * cos χ) / sin χ ^ 2 ∧
      (∀ θ : ℝ, sin θ ≠ 0 → EymFull l (neckO l) (fun _ => 0) (η, χ) θ)) ∧
    (∀ A B : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 A strip → ContDiffOn ℝ 2 B strip →
      (IsStaticConformalKilling A B ↔ IsNeckKilling l A B) ∧
      (IsNeckKilling l A B ↔ ∃ a b c : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
        A (η, χ) = spanA a b c η χ ∧ B (η, χ) = spanB b c η χ)) ∧
    ((∀ η χ : ℝ, orbO l e0 e2 (η, χ) = l * cos η ∧ orbW e2 (η, χ) = cos χ) ∧
      ∀ a b c : ℝ,
        (∀ η χ : ℝ, 0 < χ → χ < π → deltaOmega (spanA a b c η χ) (spanB b c η χ)
          (b * (cos η * cos χ) + c * -(sin η * cos χ))
          (pE (orbO l e0 e2) (η, χ)) (pC (orbO l e0 e2) (η, χ)) (orbO l e0 e2 (η, χ)) = 0) →
        (∀ η χ : ℝ, 0 < χ → χ < π → deltaW (spanA a b c η χ) (spanB b c η χ)
          (pE (orbW e2) (η, χ)) (pC (orbW e2) (η, χ)) = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧
    ((∀ m n : Fin 3 → ℝ,
      IsFlow (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
        (fun s => orbO l (rot s m) (rot s n)) (fun s => orbW (rot s n)) ∧
      IsFlow (fun η χ => sin η * cos χ) (fun η χ => cos η * sin χ) (fun η χ => cos η * cos χ)
        (fun s => orbO l (bst1 s m) (bst1 s n)) (fun s => orbW (bst1 s n)) ∧
      IsFlow (fun η χ => cos η * cos χ) (fun η χ => -(sin η * sin χ)) (fun η χ => -(sin η * cos χ))
        (fun s => orbO l (bst2 s m) (bst2 s n)) (fun s => orbW (bst2 s n))) ∧
      ∀ m n : Fin 3 → ℝ, CapOrbit m n ↔ Ortho m n ∧ 0 < n 2) ∧
    (∀ m n : Fin 3 → ℝ, CapOrbit m n → ∀ η χ : ℝ, 0 < χ → χ < π →
      (∀ θ : ℝ, sin θ ≠ 0 → orbO l m n (η, χ) ≠ 0 → EymFull l (orbO l m n) (orbW n) (η, χ) θ) ∧
      pEE (orbW n) (η, χ) - pCC (orbW n) (η, χ)
        = orbW n (η, χ) * (1 - orbW n (η, χ) ^ 2) / sin χ ^ 2)) :=
  ⟨fun Ω W hΩ hW => ⟨invariant_iff Ω W hΩ hW, fun hpos => neck_unique_iff l hl Ω W hΩ hW hpos⟩,
    xv7_headline l hl.ne'⟩

end CFT.NeckIsometry
