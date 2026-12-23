/-
  鍵 K1（XV.7）：帽子のゲージの対称性 = 首 AdS₂ の無限小の等長変換。

  ベクトル場 ξ = A(η,χ)∂_η + B(η,χ)∂_χ を帯 0 < χ < π の上の C² 級の場とする。
  (1) 静的宇宙 −dη² + dχ² + sin²χ dΩ₂² の共形 Killing 方程式 L_ξ g = 2φ g：
      2 次元の部分から A_η = φ、B_χ = φ、A_χ = B_η、球面の部分から B cot χ = φ。
  (2) 首 ℓ²/sin²χ (−dη² + dχ²) の Killing 方程式 L_ξ g = 0：
      A_η = B cot χ、B_χ = B cot χ、A_χ = B_η。
  (1) から φ を消すと (2) と同じ連立方程式になる。したがって二つの解の空間は等しい。
  さらに解は ξ₀, ξ₁, ξ₂ の線形結合にちょうど一致する（`killing_iff_span`）。
  必要性の証明：方程式を微分して混合偏微分の対称性を使うと B_ηη = −B、B_ηχ sin χ = B_η cos χ となり、
    (B cos η − B_η sin η)/sin χ、(B sin η + B_η cos η)/sin χ、A + B_η cos χ/sin χ
  の三つが帯の上で定数になる。

  Lie 微分は (L_ξ g)_ij = ξ^k ∂_k g_ij + g_kj ∂_i ξ^k + g_ik ∂_j ξ^k として定義し、成分は計算で出す。
  仮定：A, B は帯の上で C² 級、ℓ ≠ 0。
  定義に置いたもの：球面方向の成分をもたない ξ に対して、球面の部分の Lie 微分は ξ(sin²χ)dΩ₂² である。
-/
import CFT.Quantum.AreaRadiusDAlembert
import CFT.Quantum.NeckInvariantConfiguration

namespace CFT.NeckIsometry

open Real Set Filter Topology CFT.DAlembert

/-! ### Lie 微分 -/

/-- 共形に平らな 2 次元の計量 F(−dη² + dχ²)（定義） -/
def confMetric (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-(F p), 0], ![0, F p]]

/-- 座標方向の偏微分 ∂₀ = ∂_η、∂₁ = ∂_χ（定義） -/
noncomputable def dir : Fin 2 → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := ![pE, pC]

/-- 計量の Lie 微分の成分（定義）：(L_ξ g)_ij = ξ^k ∂_k g_ij + g_kj ∂_i ξ^k + g_ik ∂_j ξ^k -/
noncomputable def lie2 (g : ℝ × ℝ → Fin 2 → Fin 2 → ℝ) (ξ : Fin 2 → ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (i j : Fin 2) : ℝ :=
  (∑ k, ξ k p * dir k (fun q => g q i j) p)
    + ∑ k, (g p k j * dir i (ξ k) p + g p i k * dir j (ξ k) p)

/-- 補題（軽）：符号を変えた関数の偏微分 -/
theorem pE_neg (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : pE (fun q => -(F q)) p = -(pE F p) := by
  show fderiv ℝ (fun q => -(F q)) p (1, 0) = -(fderiv ℝ F p (1, 0))
  rw [fderiv_neg, ContinuousLinearMap.neg_apply]

/-- 補題（軽）：符号を変えた関数の偏微分 -/
theorem pC_neg (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : pC (fun q => -(F q)) p = -(pC F p) := by
  show fderiv ℝ (fun q => -(F q)) p (0, 1) = -(fderiv ℝ F p (0, 1))
  rw [fderiv_neg, ContinuousLinearMap.neg_apply]

/-- 補題（軽）：定数の偏微分は 0 -/
theorem pE_const (c : ℝ) (p : ℝ × ℝ) : pE (fun _ => c) p = 0 := by
  show fderiv ℝ (fun _ : ℝ × ℝ => c) p (1, 0) = 0
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-- 補題（軽）：定数の偏微分は 0 -/
theorem pC_const (c : ℝ) (p : ℝ × ℝ) : pC (fun _ => c) p = 0 := by
  show fderiv ℝ (fun _ : ℝ × ℝ => c) p (0, 1) = 0
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-- 計算（中）：F(−dη² + dχ²) の Lie 微分の成分。
    ηη：−(A F_η + B F_χ) − 2F A_η、ηχ：F(B_η − A_χ)、χχ：(A F_η + B F_χ) + 2F B_χ -/
theorem lie2_conf (F A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lie2 (confMetric F) ![A, B] p 0 0 = -(A p * pE F p + B p * pC F p) - 2 * F p * pE A p ∧
    lie2 (confMetric F) ![A, B] p 0 1 = F p * (pE B p - pC A p) ∧
    lie2 (confMetric F) ![A, B] p 1 0 = F p * (pE B p - pC A p) ∧
    lie2 (confMetric F) ![A, B] p 1 1 = (A p * pE F p + B p * pC F p) + 2 * F p * pC B p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : lie2 (confMetric F) ![A, B] p 0 0
        = (∑ k : Fin 2, (![A, B] : Fin 2 → ℝ × ℝ → ℝ) k p * dir k (fun q => -(F q)) p)
          + ∑ k : Fin 2, (confMetric F p k 0 * dir 0 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p
              + confMetric F p 0 k * dir 0 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p) := rfl
    rw [h, Fin.sum_univ_two, Fin.sum_univ_two]
    show (A p * pE (fun q => -(F q)) p + B p * pC (fun q => -(F q)) p)
      + ((-(F p) * pE A p + -(F p) * pE A p) + (0 * pE B p + 0 * pE B p)) = _
    rw [pE_neg, pC_neg]
    ring1
  · have h : lie2 (confMetric F) ![A, B] p 0 1
        = (∑ k : Fin 2, (![A, B] : Fin 2 → ℝ × ℝ → ℝ) k p * dir k (fun _ => (0 : ℝ)) p)
          + ∑ k : Fin 2, (confMetric F p k 1 * dir 0 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p
              + confMetric F p 0 k * dir 1 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p) := rfl
    rw [h, Fin.sum_univ_two, Fin.sum_univ_two]
    show (A p * pE (fun _ => (0 : ℝ)) p + B p * pC (fun _ => (0 : ℝ)) p)
      + ((0 * pE A p + -(F p) * pC A p) + (F p * pE B p + 0 * pC B p)) = _
    rw [pE_const, pC_const]
    ring1
  · have h : lie2 (confMetric F) ![A, B] p 1 0
        = (∑ k : Fin 2, (![A, B] : Fin 2 → ℝ × ℝ → ℝ) k p * dir k (fun _ => (0 : ℝ)) p)
          + ∑ k : Fin 2, (confMetric F p k 0 * dir 1 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p
              + confMetric F p 1 k * dir 0 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p) := rfl
    rw [h, Fin.sum_univ_two, Fin.sum_univ_two]
    show (A p * pE (fun _ => (0 : ℝ)) p + B p * pC (fun _ => (0 : ℝ)) p)
      + ((-(F p) * pC A p + 0 * pE A p) + (0 * pC B p + F p * pE B p)) = _
    rw [pE_const, pC_const]
    ring1
  · have h : lie2 (confMetric F) ![A, B] p 1 1
        = (∑ k : Fin 2, (![A, B] : Fin 2 → ℝ × ℝ → ℝ) k p * dir k (fun q => F q) p)
          + ∑ k : Fin 2, (confMetric F p k 1 * dir 1 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p
              + confMetric F p 1 k * dir 1 ((![A, B] : Fin 2 → ℝ × ℝ → ℝ) k) p) := rfl
    rw [h, Fin.sum_univ_two, Fin.sum_univ_two]
    show (A p * pE F p + B p * pC F p)
      + ((0 * pC A p + 0 * pC A p) + (F p * pC B p + F p * pC B p)) = _
    ring1

/-! ### 二つの Killing 方程式 -/

/-- 静的宇宙 −dη² + dχ² + sin²χ dΩ₂² の共形 Killing 方程式（定義）。
    2 次元の部分 L_ξ h = 2φ h と、球面の部分 ξ(sin²χ) = 2φ sin²χ -/
def IsStaticConformalKilling (A B : ℝ × ℝ → ℝ) : Prop :=
  ∃ φ : ℝ × ℝ → ℝ, ∀ p ∈ strip,
    (∀ i j, lie2 (confMetric fun _ => 1) ![A, B] p i j = 2 * φ p * confMetric (fun _ => 1) p i j) ∧
    A p * pE (fun q => sin q.2 ^ 2) p + B p * pC (fun q => sin q.2 ^ 2) p = 2 * φ p * sin p.2 ^ 2

/-- 首 ℓ²/sin²χ (−dη² + dχ²)（AdS₂）の Killing 方程式 L_ξ g = 0（定義） -/
def IsNeckKilling (l : ℝ) (A B : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ strip, ∀ i j, lie2 (confMetric fun q => l ^ 2 / sin q.2 ^ 2) ![A, B] p i j = 0

/-- 共通の連立方程式（定義）：A_η sin χ = B cos χ、B_χ sin χ = B cos χ、A_χ = B_η -/
def KillingSystem (A B : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ strip, pE A p * sin p.2 = B p * cos p.2 ∧ pC B p * sin p.2 = B p * cos p.2 ∧ pC A p = pE B p

/-- 補題（軽）：横の直線 (t, χ) の微分は (1, 0) -/
theorem line_E (χ t : ℝ) : HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t :=
  (hasDerivAt_id' t).prod (hasDerivAt_const t χ)

/-- 補題（軽）：縦の直線 (η, t) の微分は (0, 1) -/
theorem line_C (η t : ℝ) : HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) t :=
  (hasDerivAt_const t η).prod (hasDerivAt_id' t)

/-- 補題（軽）：χ だけの関数 f(χ) の偏微分は 0 と f′(χ) -/
theorem partials_of_snd (f : ℝ → ℝ) (d η χ : ℝ) (hf : HasDerivAt f d χ) :
    pE (fun q => f q.2) (η, χ) = 0 ∧ pC (fun q => f q.2) (η, χ) = d := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.2) (η, χ) :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => q.2) (g := f) (η, χ) hf.differentiableAt differentiableAt_snd
  have e1 : HasDerivAt (fun s : ℝ => f χ) (pE (fun q => f q.2) (η, χ)) η :=
    HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => f q.2) (f := fun s : ℝ => ((s, χ) : ℝ × ℝ)) η
      hd.hasFDerivAt (line_E χ η)
  have e2 : HasDerivAt (fun s : ℝ => f s) (pC (fun q => f q.2) (η, χ)) χ :=
    HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => f q.2) (f := fun s : ℝ => ((η, s) : ℝ × ℝ)) χ
      hd.hasFDerivAt (line_C η χ)
  exact ⟨e1.unique (hasDerivAt_const η (f χ)), e2.unique hf⟩

/-- 定理（中）：静的宇宙の共形 Killing 方程式 ⇔ 共通の連立方程式 -/
theorem static_iff_system (A B : ℝ × ℝ → ℝ) : IsStaticConformalKilling A B ↔ KillingSystem A B := by
  have hS : ∀ p ∈ strip, pE (fun q => sin q.2 ^ 2) p = 0 ∧
      pC (fun q => sin q.2 ^ 2) p = 2 * sin p.2 * cos p.2 := by
    rintro ⟨η, χ⟩ -
    refine partials_of_snd (fun t => sin t ^ 2) (2 * sin χ * cos χ) η χ ?_
    have h := (Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)
    have e : (fun t : ℝ => sin t ^ 2) = fun t => sin t * sin t := funext fun t => sq (sin t)
    rw [e]
    exact h.congr_deriv (by ring1)
  constructor
  · rintro ⟨φ, h⟩ p hp
    have hs : sin p.2 ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    obtain ⟨h1, h2⟩ := h p hp
    obtain ⟨c00, c01, -, c11⟩ := lie2_conf (fun _ => 1) A B p
    have k00 := h1 0 0
    have k01 := h1 0 1
    have k11 := h1 1 1
    rw [c00, pE_const, pC_const, show confMetric (fun _ => 1) p 0 0 = -1 from rfl] at k00
    rw [c01, show confMetric (fun _ => 1) p 0 1 = 0 from rfl] at k01
    rw [c11, pE_const, pC_const, show confMetric (fun _ => 1) p 1 1 = 1 from rfl] at k11
    rw [(hS p hp).1, (hS p hp).2] at h2
    have hφ : φ p * sin p.2 = B p * cos p.2 := by
      have h3 : sin p.2 * (φ p * sin p.2) = sin p.2 * (B p * cos p.2) := by
        linear_combination (-1 / 2 : ℝ) * h2
      exact mul_left_cancel₀ hs h3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(sin p.2) / 2) * k00 + hφ
    · linear_combination (sin p.2 / 2) * k11 + hφ
    · linear_combination -k01
  · intro h
    refine ⟨fun p => B p * cos p.2 / sin p.2, fun p hp => ?_⟩
    have hs : sin p.2 ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    obtain ⟨h1, h2, h3⟩ := h p hp
    have e1 : pE A p = B p * cos p.2 / sin p.2 := by rw [eq_div_iff hs]; exact h1
    have e2 : pC B p = B p * cos p.2 / sin p.2 := by rw [eq_div_iff hs]; exact h2
    obtain ⟨c00, c01, c10, c11⟩ := lie2_conf (fun _ => 1) A B p
    have m00 : confMetric (fun _ => 1) p 0 0 = -1 := rfl
    have m01 : confMetric (fun _ => 1) p 0 1 = 0 := rfl
    have m10 : confMetric (fun _ => 1) p 1 0 = 0 := rfl
    have m11 : confMetric (fun _ => 1) p 1 1 = 1 := rfl
    constructor
    · intro i j
      fin_cases i <;> fin_cases j
      · show lie2 (confMetric fun _ => 1) ![A, B] p 0 0
          = 2 * (B p * cos p.2 / sin p.2) * confMetric (fun _ => 1) p 0 0
        rw [c00, pE_const, pC_const, m00, e1]
        ring1
      · show lie2 (confMetric fun _ => 1) ![A, B] p 0 1
          = 2 * (B p * cos p.2 / sin p.2) * confMetric (fun _ => 1) p 0 1
        rw [c01, m01, h3]
        ring1
      · show lie2 (confMetric fun _ => 1) ![A, B] p 1 0
          = 2 * (B p * cos p.2 / sin p.2) * confMetric (fun _ => 1) p 1 0
        rw [c10, m10, h3]
        ring1
      · show lie2 (confMetric fun _ => 1) ![A, B] p 1 1
          = 2 * (B p * cos p.2 / sin p.2) * confMetric (fun _ => 1) p 1 1
        rw [c11, pE_const, pC_const, m11, e2]
        ring1
    · rw [(hS p hp).1, (hS p hp).2]
      have h4 : B p * cos p.2 / sin p.2 * sin p.2 = B p * cos p.2 := div_mul_cancel₀ _ hs
      show A p * 0 + B p * (2 * sin p.2 * cos p.2) = 2 * (B p * cos p.2 / sin p.2) * sin p.2 ^ 2
      linear_combination (-2 * sin p.2) * h4

/-- 定理（中）：首 AdS₂ の Killing 方程式 ⇔ 共通の連立方程式。仮定：ℓ ≠ 0 -/
theorem neck_iff_system (l : ℝ) (hl : l ≠ 0) (A B : ℝ × ℝ → ℝ) :
    IsNeckKilling l A B ↔ KillingSystem A B := by
  have hF : ∀ p ∈ strip, pE (fun q => l ^ 2 / sin q.2 ^ 2) p = 0 ∧
      pC (fun q => l ^ 2 / sin q.2 ^ 2) p = -(2 * l ^ 2 * cos p.2) / sin p.2 ^ 3 := by
    rintro ⟨η, χ⟩ hp
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    refine partials_of_snd (fun t => l ^ 2 / sin t ^ 2) (-(2 * l ^ 2 * cos χ) / sin χ ^ 3) η χ ?_
    have e : (fun t : ℝ => l ^ 2 / sin t ^ 2) = fun t => l ^ 2 / (sin t * sin t) :=
      funext fun t => by rw [sq (sin t)]
    rw [e]
    refine ((hasDerivAt_const χ (l ^ 2)).div ((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ))
      (mul_ne_zero hs hs)).congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hs hs)) (pow_ne_zero 3 hs)]
    ring1
  have key : ∀ p ∈ strip, ∀ x : ℝ,
      l ^ 2 / sin p.2 ^ 2 * x - l ^ 2 * (B p * cos p.2) / sin p.2 ^ 3 = 0 ↔ x * sin p.2 = B p * cos p.2 := by
    intro p hp x
    have hs : sin p.2 ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    have e : l ^ 2 / sin p.2 ^ 2 * x - l ^ 2 * (B p * cos p.2) / sin p.2 ^ 3
        = l ^ 2 / sin p.2 ^ 3 * (x * sin p.2 - B p * cos p.2) := by
      have h1 : l ^ 2 / sin p.2 ^ 2 = l ^ 2 / sin p.2 ^ 3 * sin p.2 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 hs) (pow_ne_zero 3 hs)]
        ring1
      rw [h1]
      ring1
    rw [e, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h (div_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 3 hs))
      · exact h
    · exact fun h => Or.inr h
  constructor
  · intro h p hp
    have hs : sin p.2 ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    have hne : l ^ 2 / sin p.2 ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 hs)
    obtain ⟨c00, c01, -, c11⟩ := lie2_conf (fun q => l ^ 2 / sin q.2 ^ 2) A B p
    have k00 := h p hp 0 0
    have k01 := h p hp 0 1
    have k11 := h p hp 1 1
    rw [c00, (hF p hp).1, (hF p hp).2] at k00
    rw [c01] at k01
    rw [c11, (hF p hp).1, (hF p hp).2] at k11
    refine ⟨(key p hp _).mp ?_, (key p hp _).mp ?_, ?_⟩
    · linear_combination (-1 / 2 : ℝ) * k00
    · linear_combination (1 / 2 : ℝ) * k11
    · have h5 := (mul_eq_zero.mp k01).resolve_left hne
      linarith
  · intro h p hp i j
    obtain ⟨h1, h2, h3⟩ := h p hp
    have g1 := (key p hp _).mpr h1
    have g2 := (key p hp _).mpr h2
    obtain ⟨c00, c01, c10, c11⟩ := lie2_conf (fun q => l ^ 2 / sin q.2 ^ 2) A B p
    fin_cases i <;> fin_cases j
    · show lie2 (confMetric fun q => l ^ 2 / sin q.2 ^ 2) ![A, B] p 0 0 = 0
      rw [c00, (hF p hp).1, (hF p hp).2]
      linear_combination (-2 : ℝ) * g1
    · show lie2 (confMetric fun q => l ^ 2 / sin q.2 ^ 2) ![A, B] p 0 1 = 0
      rw [c01, h3, sub_self, mul_zero]
    · show lie2 (confMetric fun q => l ^ 2 / sin q.2 ^ 2) ![A, B] p 1 0 = 0
      rw [c10, h3, sub_self, mul_zero]
    · show lie2 (confMetric fun q => l ^ 2 / sin q.2 ^ 2) ![A, B] p 1 1 = 0
      rw [c11, (hF p hp).1, (hF p hp).2]
      linear_combination (2 : ℝ) * g2

/-! ### 解は ξ₀, ξ₁, ξ₂ の線形結合だけ -/

/-- 補題（中）：方程式を 1 回微分して得る式。B_ηχ sin χ = B_η cos χ、B_ηη = −B。
    仮定：A, B は帯で C² 級 -/
theorem system_second {A B : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A strip) (hB : ContDiffOn ℝ 2 B strip)
    (h : KillingSystem A B) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pCE B (η, χ) * sin χ = pE B (η, χ) * cos χ ∧ pEE B (η, χ) = -(B (η, χ)) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hm : ∀ t : ℝ, ((t, χ) : ℝ × ℝ) ∈ strip := fun t => mem_strip h0 h1
  have hp := hm η
  -- B_χ sin χ = B cos χ を η で微分
  have a1 : HasDerivAt (fun t : ℝ => pC B (t, χ) * sin χ) (pEC B (η, χ) * sin χ) η :=
    HasDerivAt.mul_const (curve_deriv2 hB (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) η (line_E χ η) hp) _
  have a2 : HasDerivAt (fun t : ℝ => B (t, χ) * cos χ) (pE B (η, χ) * cos χ) η :=
    HasDerivAt.mul_const (curve_deriv hB (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) hp) _
  have ea : (fun t : ℝ => pC B (t, χ) * sin χ) = fun t : ℝ => B (t, χ) * cos χ :=
    funext fun t => (h _ (hm t)).2.1
  rw [ea] at a1
  have r1 : pEC B (η, χ) * sin χ = pE B (η, χ) * cos χ := a1.unique a2
  -- A_χ = B_η を η で微分
  have b1 : HasDerivAt (fun t : ℝ => pC A (t, χ)) (pEC A (η, χ)) η :=
    curve_deriv2 hA (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) η (line_E χ η) hp
  have b2 : HasDerivAt (fun t : ℝ => pE B (t, χ)) (pEE B (η, χ)) η :=
    curve_deriv2 hB (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η (line_E χ η) hp
  have eb : (fun t : ℝ => pC A (t, χ)) = fun t : ℝ => pE B (t, χ) := funext fun t => (h _ (hm t)).2.2
  rw [eb] at b1
  have r2 : pEC A (η, χ) = pEE B (η, χ) := b1.unique b2
  -- A_η sin χ = B cos χ を χ で微分
  have d1 : HasDerivAt (fun t : ℝ => pE A (η, t) * sin t)
      (pCE A (η, χ) * sin χ + pE A (η, χ) * cos χ) χ :=
    HasDerivAt.mul (curve_deriv2 hA (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (1, 0) χ (line_C η χ) hp)
      (Real.hasDerivAt_sin χ)
  have d2 : HasDerivAt (fun t : ℝ => B (η, t) * cos t)
      (pC B (η, χ) * cos χ + B (η, χ) * -(sin χ)) χ :=
    HasDerivAt.mul (curve_deriv hB (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) hp)
      (Real.hasDerivAt_cos χ)
  have hev : (fun t : ℝ => pE A (η, t) * sin t) =ᶠ[𝓝 χ] fun t => B (η, t) * cos t := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact (h (η, t) (mem_strip ht.1 ht.2)).1
  have r3 := d1.unique (d2.congr_of_eventuallyEq hev)
  have sA := mixed_symm hA hp
  have sB := mixed_symm hB hp
  have e1 : pE A (η, χ) * sin χ = B (η, χ) * cos χ := (h _ hp).1
  have e2 : pC B (η, χ) * sin χ = B (η, χ) * cos χ := (h _ hp).2.1
  have e3 : pE A (η, χ) = pC B (η, χ) := mul_right_cancel₀ hs (e1.trans e2.symm)
  refine ⟨by rw [← sB]; exact r1, ?_⟩
  have r4 : pEE B (η, χ) * sin χ = -(B (η, χ)) * sin χ := by
    rw [← r2, sA]
    linear_combination r3 - cos χ * e3
  exact mul_right_cancel₀ hs r4

/-- 補題（軽）：両方向の微分が 0 の関数は帯の上で定数 -/
theorem const_on_strip (f : ℝ → ℝ → ℝ)
    (hE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => f t χ) 0 η)
    (hC : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t => f η t) 0 χ) :
    ∀ η χ : ℝ, 0 < χ → χ < π → f η χ = f 0 (π / 2) := by
  intro η χ h0 h1
  have hpi := pi_pos
  have e1 : f η χ = f 0 χ := is_const_of_deriv_eq_zero (f := fun t => f t χ)
    (fun t => (hE t χ h0 h1).differentiableAt) (fun t => (hE t χ h0 h1).deriv) η 0
  have e2 : f 0 χ = f 0 (π / 2) := CFT.SliceInterval.const_on_Ioo 0 π (fun t => f 0 t)
    (fun t ht => hC 0 t ht.1 ht.2) χ ⟨h0, h1⟩ (π / 2) ⟨by linarith, by linarith⟩
  rw [e1, e2]

/-- 三つの生成子の線形結合（定義）：aξ₀ + bξ₁ + cξ₂ の η 成分 -/
noncomputable def spanA (a b c η χ : ℝ) : ℝ := a + b * (sin η * cos χ) + c * (cos η * cos χ)

/-- 三つの生成子の線形結合（定義）：aξ₀ + bξ₁ + cξ₂ の χ 成分 -/
noncomputable def spanB (b c η χ : ℝ) : ℝ := b * (cos η * sin χ) + c * -(sin η * sin χ)

/-- 定理（重）：連立方程式の C² 級の解は ξ₀, ξ₁, ξ₂ の線形結合だけ（必要性） -/
theorem system_imp_span {A B : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A strip) (hB : ContDiffOn ℝ 2 B strip)
    (h : KillingSystem A B) :
    ∃ a b c : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      A (η, χ) = spanA a b c η χ ∧ B (η, χ) = spanB b c η χ := by
  have dBE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t : ℝ => B (t, χ)) (pE B (η, χ)) η :=
    fun η χ h0 h1 => curve_deriv hB (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) (mem_strip h0 h1)
  have dBC : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t : ℝ => B (η, t)) (pC B (η, χ)) χ :=
    fun η χ h0 h1 => curve_deriv hB (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) (mem_strip h0 h1)
  have dAE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t : ℝ => A (t, χ)) (pE A (η, χ)) η :=
    fun η χ h0 h1 => curve_deriv hA (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) (mem_strip h0 h1)
  have dAC : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t : ℝ => A (η, t)) (pC A (η, χ)) χ :=
    fun η χ h0 h1 => curve_deriv hA (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) (mem_strip h0 h1)
  have dEE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t : ℝ => pE B (t, χ)) (-(B (η, χ))) η := by
    intro η χ h0 h1
    have k : HasDerivAt (fun t : ℝ => pE B (t, χ)) (pEE B (η, χ)) η :=
      curve_deriv2 hB (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η (line_E χ η) (mem_strip h0 h1)
    rwa [(system_second hA hB h η χ h0 h1).2] at k
  have dCE : ∀ η χ : ℝ, 0 < χ → χ < π → HasDerivAt (fun t : ℝ => pE B (η, t)) (pCE B (η, χ)) χ :=
    fun η χ h0 h1 => curve_deriv2 hB (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (1, 0) χ (line_C η χ)
      (mem_strip h0 h1)
  -- 三つの保存量
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      (B (η, χ) * cos η - pE B (η, χ) * sin η) / sin χ = b := ⟨_, const_on_strip (fun η χ => (B (η, χ) * cos η - pE B (η, χ) * sin η) / sin χ)
    (fun η χ h0 h1 => ((((dBE η χ h0 h1).mul (Real.hasDerivAt_cos η)).sub
      ((dEE η χ h0 h1).mul (Real.hasDerivAt_sin η))).div_const (sin χ)).congr_deriv (by ring1))
    (fun η χ h0 h1 => by
      have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
      refine ((((dBC η χ h0 h1).mul_const (cos η)).sub ((dCE η χ h0 h1).mul_const (sin η))).div
        (Real.hasDerivAt_sin χ) hs).congr_deriv ?_
      have k1 : pC B (η, χ) * sin χ = B (η, χ) * cos χ := (h (η, χ) (mem_strip h0 h1)).2.1
      have k2 := (system_second hA hB h η χ h0 h1).1
      rw [div_eq_zero_iff]
      left
      linear_combination cos η * k1 - sin η * k2)⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      (B (η, χ) * sin η + pE B (η, χ) * cos η) / sin χ = d := ⟨_, const_on_strip (fun η χ => (B (η, χ) * sin η + pE B (η, χ) * cos η) / sin χ)
    (fun η χ h0 h1 => ((((dBE η χ h0 h1).mul (Real.hasDerivAt_sin η)).add
      ((dEE η χ h0 h1).mul (Real.hasDerivAt_cos η))).div_const (sin χ)).congr_deriv (by ring1))
    (fun η χ h0 h1 => by
      have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
      refine ((((dBC η χ h0 h1).mul_const (sin η)).add ((dCE η χ h0 h1).mul_const (cos η))).div
        (Real.hasDerivAt_sin χ) hs).congr_deriv ?_
      have k1 : pC B (η, χ) * sin χ = B (η, χ) * cos χ := (h (η, χ) (mem_strip h0 h1)).2.1
      have k2 := (system_second hA hB h η χ h0 h1).1
      rw [div_eq_zero_iff]
      left
      linear_combination sin η * k1 + cos η * k2)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      A (η, χ) + pE B (η, χ) * cos χ / sin χ = a := ⟨_, const_on_strip (fun η χ => A (η, χ) + pE B (η, χ) * cos χ / sin χ)
    (fun η χ h0 h1 => by
      have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
      refine ((dAE η χ h0 h1).add (((dEE η χ h0 h1).mul_const (cos χ)).div_const (sin χ))).congr_deriv ?_
      have k0 : pE A (η, χ) = B (η, χ) * cos χ / sin χ := by
        rw [eq_div_iff hs]
        exact (h (η, χ) (mem_strip h0 h1)).1
      rw [k0]
      ring1)
    (fun η χ h0 h1 => by
      have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
      refine ((dAC η χ h0 h1).add (((dCE η χ h0 h1).mul (Real.hasDerivAt_cos χ)).div
        (Real.hasDerivAt_sin χ) hs)).congr_deriv ?_
      have k1 : pC A (η, χ) = pE B (η, χ) := (h (η, χ) (mem_strip h0 h1)).2.2
      have k2 := (system_second hA hB h η χ h0 h1).1
      have num : (pCE B (η, χ) * cos χ + pE B (η, χ) * -(sin χ)) * sin χ - pE B (η, χ) * cos χ * cos χ
          = -(pE B (η, χ)) * sin χ ^ 2 := by
        linear_combination cos χ * k2
      rw [num, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs), k1]
      ring1)⟩
  refine ⟨a, b, -d, fun η χ h0 h1 => ?_⟩
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hcs := sin_sq_add_cos_sq η
  have p1 : B (η, χ) * cos η - pE B (η, χ) * sin η = b * sin χ := (div_eq_iff hs).mp (hb η χ h0 h1)
  have p2 : B (η, χ) * sin η + pE B (η, χ) * cos η = d * sin χ := (div_eq_iff hs).mp (hd η χ h0 h1)
  have hBE : pE B (η, χ) = (d * cos η - b * sin η) * sin χ := by
    linear_combination cos η * p2 - sin η * p1 - pE B (η, χ) * hcs
  constructor
  · have k : pE B (η, χ) * cos χ / sin χ = (d * cos η - b * sin η) * cos χ := by
      rw [div_eq_iff hs]
      linear_combination cos χ * hBE
    show A (η, χ) = a + b * (sin η * cos χ) + -d * (cos η * cos χ)
    linear_combination ha η χ h0 h1 - k
  · show B (η, χ) = b * (cos η * sin χ) + -d * -(sin η * sin χ)
    linear_combination cos η * p1 + sin η * p2 - B (η, χ) * hcs

/-- 定理（中）：ξ₀, ξ₁, ξ₂ の線形結合は連立方程式をみたす（十分性） -/
theorem span_imp_system {A B : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A strip) (hB : ContDiffOn ℝ 2 B strip)
    (a b c : ℝ) (hAB : ∀ η χ : ℝ, 0 < χ → χ < π →
      A (η, χ) = spanA a b c η χ ∧ B (η, χ) = spanB b c η χ) : KillingSystem A B := by
  rintro ⟨η, χ⟩ ⟨h0, h1⟩
  have hp : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  have a1 : HasDerivAt (fun t : ℝ => A (t, χ)) (pE A (η, χ)) η :=
    curve_deriv hA (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) hp
  have b1 : HasDerivAt (fun t : ℝ => B (t, χ)) (pE B (η, χ)) η :=
    curve_deriv hB (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) hp
  have a2 : HasDerivAt (fun t : ℝ => A (η, t)) (pC A (η, χ)) χ :=
    curve_deriv hA (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) hp
  have b2 : HasDerivAt (fun t : ℝ => B (η, t)) (pC B (η, χ)) χ :=
    curve_deriv hB (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) hp
  rw [funext fun t => (hAB t χ h0 h1).1] at a1
  rw [funext fun t => (hAB t χ h0 h1).2] at b1
  have hevA : (fun t : ℝ => A (η, t)) =ᶠ[𝓝 χ] fun t => spanA a b c η t := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact (hAB η t ht.1 ht.2).1
  have hevB : (fun t : ℝ => B (η, t)) =ᶠ[𝓝 χ] fun t => spanB b c η t := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact (hAB η t ht.1 ht.2).2
  have sE := Real.hasDerivAt_sin η
  have cE := Real.hasDerivAt_cos η
  have sC := Real.hasDerivAt_sin χ
  have cC := Real.hasDerivAt_cos χ
  have a1' : HasDerivAt (fun t : ℝ => a + b * (sin t * cos χ) + c * (cos t * cos χ))
      (b * (cos η * cos χ) + c * (-(sin η) * cos χ)) η :=
    (((sE.mul_const (cos χ)).const_mul b).const_add a).add ((cE.mul_const (cos χ)).const_mul c)
  have b1' : HasDerivAt (fun t : ℝ => b * (cos t * sin χ) + c * -(sin t * sin χ))
      (b * (-(sin η) * sin χ) + c * -(cos η * sin χ)) η :=
    ((cE.mul_const (sin χ)).const_mul b).add (((sE.mul_const (sin χ)).neg).const_mul c)
  have a2' : HasDerivAt (fun t : ℝ => a + b * (sin η * cos t) + c * (cos η * cos t))
      (b * (sin η * -(sin χ)) + c * (cos η * -(sin χ))) χ :=
    (((cC.const_mul (sin η)).const_mul b).const_add a).add ((cC.const_mul (cos η)).const_mul c)
  have b2' : HasDerivAt (fun t : ℝ => b * (cos η * sin t) + c * -(sin η * sin t))
      (b * (cos η * cos χ) + c * -(sin η * cos χ)) χ :=
    ((sC.const_mul (cos η)).const_mul b).add (((sC.const_mul (sin η)).neg).const_mul c)
  have u1 : pE A (η, χ) = b * (cos η * cos χ) + c * (-(sin η) * cos χ) := a1.unique a1'
  have u2 : pE B (η, χ) = b * (-(sin η) * sin χ) + c * -(cos η * sin χ) := b1.unique b1'
  have u3 : pC A (η, χ) = b * (sin η * -(sin χ)) + c * (cos η * -(sin χ)) :=
    a2.unique (a2'.congr_of_eventuallyEq hevA)
  have u4 : pC B (η, χ) = b * (cos η * cos χ) + c * -(sin η * cos χ) :=
    b2.unique (b2'.congr_of_eventuallyEq hevB)
  have u5 : B (η, χ) = b * (cos η * sin χ) + c * -(sin η * sin χ) := (hAB η χ h0 h1).2
  refine ⟨?_, ?_, ?_⟩
  · show pE A (η, χ) * sin χ = B (η, χ) * cos χ
    rw [u1, u5]
    ring1
  · show pC B (η, χ) * sin χ = B (η, χ) * cos χ
    rw [u4, u5]
    ring1
  · rw [u3, u2]
    ring1

/-- XV.7（定理・重）：帽子のゲージの対称性（静的宇宙の共形 Killing 場）と、首 AdS₂ の無限小の等長変換
    （Killing 場）はちょうど同じで、どちらも ξ₀, ξ₁, ξ₂ の線形結合の全体に等しい。
    仮定：A, B は帯で C² 級、ℓ ≠ 0 -/
theorem killing_iff_span (l : ℝ) (hl : l ≠ 0) (A B : ℝ × ℝ → ℝ)
    (hA : ContDiffOn ℝ 2 A strip) (hB : ContDiffOn ℝ 2 B strip) :
    (IsStaticConformalKilling A B ↔ IsNeckKilling l A B) ∧
    (IsNeckKilling l A B ↔ ∃ a b c : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      A (η, χ) = spanA a b c η χ ∧ B (η, χ) = spanB b c η χ) := by
  refine ⟨(static_iff_system A B).trans (neck_iff_system l hl A B).symm, ?_⟩
  rw [neck_iff_system l hl A B]
  exact ⟨system_imp_span hA hB, fun ⟨a, b, c, h⟩ => span_imp_system hA hB a b c h⟩

end CFT.NeckIsometry
