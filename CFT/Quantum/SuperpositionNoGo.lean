/-
  鍵 K1（XIV.8）：帽子と首の倍率の足し算 Ω = A cos η + B/sin χ（AB ≠ 0）は、どの開集合の上でも
  Einstein–Yang–Mills の解にならない。

  Ω の線形の方程式 □̂Ω = Ω はみたす（足し算ができる）。しかし拘束が禁じる。S = sin χ、C = cos χ、
  c = cos η、s = sin η とすると、段 b の拘束 M、N± は
    M：      ℓ²(1 − W²)² = A²S⁴ + 2ABcS + B²
    N₊ − N₋：ℓ² W_η W_χ = AB s C
    N₊ + N₋：ℓ²(W_η² + W_χ²) S = A²S³ + 2ABcS² − ABc
  になる。M を η, χ で微分した式と N₊ − N₋ を合わせると、r = 1 − W² の 3 次式
    −8ℓ²r³ + 9ℓ²r² + 3A²S⁴ − B² = 0
  が出る。さらに N₊ + N₋ を合わせると W が消えて、cos η の 1 次式
    3ABcS = 4A²S⁶ − 6A²S⁴ − B²
  になる。左辺だけが η で動くので、開集合の上では成り立たない。

  また AB cos η > 0 なら、極 χ → 0 の近くで G_ij k^i k^j < 0（k = ∂_η ± ∂_χ、ヌル方向）となり、
  この計量を支える物質はヌルエネルギー条件を破る。

  注意：`CFT.LiftingSteps.no_superposition_open` の仮定 h3 は W_ηW_u sin u = AB sin η cos u で、
  ここで Einstein 方程式から導いた N₊ − N₋（ℓ² W_ηW_χ = AB sin η cos χ）と sin u の因子が一つ違う。
  本モジュールは関係式を仮定せず、Yang–Mills を源とする Einstein 方程式の 16 成分（`EymFull`）から導く。
  W の Yang–Mills の方程式は使わない（課さなくても矛盾するので、否定はより強い）。
-/
import CFT.Quantum.ConformalFrameTheorem

namespace CFT.Superposition

open Real Set Filter Topology CFT.DAlembert CFT.TraceKey CFT.ConformalEinstein

/-- 帽子と首の倍率の足し算 Ω = A cos η + B/sin χ（定義） -/
noncomputable def supO (A B : ℝ) (p : ℝ × ℝ) : ℝ := A * cos p.1 + B / sin p.2

/-- 補題（軽）：帯の上で C² 級 -/
theorem supO_C2 (A B : ℝ) : ContDiffOn ℝ 2 (supO A B) strip := by
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => A * cos p.1) :=
    contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => sin p.2) := Real.contDiff_sin.comp contDiff_snd
  exact h1.contDiffOn.add (contDiffOn_const.div h2.contDiffOn
    fun p hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne')

/-- 補題（中）：Ω = A cos η + B/sin χ の偏微分。Ω_η = −A sin η、Ω_χ = −B cos χ/sin²χ、
    Ω_ηη = −A cos η、Ω_ηχ = 0、Ω_χχ = B(sin²χ + 2cos²χ)/sin³χ -/
theorem supO_partials (A B η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE (supO A B) (η, χ) = -(A * sin η) ∧
    pC (supO A B) (η, χ) = -(B * cos χ) / (sin χ * sin χ) ∧
    pEE (supO A B) (η, χ) = -(A * cos η) ∧
    pEC (supO A B) (η, χ) = 0 ∧
    pCC (supO A B) (η, χ) = B * (sin χ ^ 2 + 2 * cos χ ^ 2) / sin χ ^ 3 := by
  have hf := supO_C2 A B
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hm : ∀ t : ℝ, ((t, χ) : ℝ × ℝ) ∈ strip := fun t => mem_strip h0 h1
  have hlE : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t := fun t =>
    (hasDerivAt_id' t).prod (hasDerivAt_const t χ)
  have hlC : ∀ a t : ℝ, HasDerivAt (fun s : ℝ => ((a, s) : ℝ × ℝ)) (0, 1) t := fun a t =>
    (hasDerivAt_const t a).prod (hasDerivAt_id' t)
  have hE : ∀ t : ℝ, pE (supO A B) (t, χ) = -(A * sin t) := by
    intro t
    have a1 := curve_deriv hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t (hlE t) (hm t)
    have a2 : HasDerivAt (fun s : ℝ => A * cos s + B / sin χ) (-(A * sin t)) t :=
      (((Real.hasDerivAt_cos t).const_mul A).add_const (B / sin χ)).congr_deriv (by ring1)
    exact a1.unique a2
  have hC : ∀ a t : ℝ, 0 < t → t < π → pC (supO A B) (a, t) = -(B * cos t) / (sin t * sin t) := by
    intro a t ht0 ht1
    have hst : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi ht0 ht1).ne'
    have a1 := curve_deriv hf (fun s : ℝ => ((a, s) : ℝ × ℝ)) (0, 1) t (hlC a t) (mem_strip ht0 ht1)
    have a2 : HasDerivAt (fun s : ℝ => A * cos a + B / sin s) (-(B * cos t) / (sin t * sin t)) t :=
      (((hasDerivAt_const t B).div (Real.hasDerivAt_sin t) hst).const_add (A * cos a)).congr_deriv (by ring1)
    exact a1.unique a2
  refine ⟨hE η, hC η χ h0 h1, ?_, ?_, ?_⟩
  · have b1 : HasDerivAt (fun s : ℝ => pE (supO A B) (s, χ)) (pEE (supO A B) (η, χ)) η :=
      curve_deriv2 hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η (hlE η) (hm η)
    rw [funext hE] at b1
    exact b1.unique (((Real.hasDerivAt_sin η).const_mul A).neg)
  · have b1 : HasDerivAt (fun s : ℝ => pC (supO A B) (s, χ)) (pEC (supO A B) (η, χ)) η :=
      curve_deriv2 hf (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (0, 1) η (hlE η) (hm η)
    rw [funext fun s => hC s χ h0 h1] at b1
    exact b1.unique (hasDerivAt_const η _)
  · have b1 : HasDerivAt (fun s : ℝ => pC (supO A B) (η, s)) (pCC (supO A B) (η, χ)) χ :=
      curve_deriv2 hf (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ (hlC η χ) (hm η)
    have hev : (fun s : ℝ => pC (supO A B) (η, s)) =ᶠ[𝓝 χ] fun s => -(B * cos s) / (sin s * sin s) := by
      filter_upwards [Ioo_mem_nhds h0 h1] with t ht
      exact hC η t ht.1 ht.2
    have b2 := ((((Real.hasDerivAt_cos χ).const_mul B).neg).div
      ((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)) (mul_ne_zero hs hs)).congr_of_eventuallyEq hev
    rw [b1.unique b2]
    first | (field_simp; ring1) | (field_simp; done)

/-! ### 拘束の代数 -/

section Algebra

variable (A B c s C S W We Wc l : ℝ)

/-- 計算（中）：拘束 M → ℓ²(1 − W²)² = A²S⁴ + 2ABcS + B²。仮定：S ≠ 0、C² + S² = 1、s² + c² = 1 -/
theorem rel_M (hS : S ≠ 0) (hC : C ^ 2 + S ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1)
    (hM : 2 * (A * c + B / S) * (-(A * c) - B * (S ^ 2 + 2 * C ^ 2) / S ^ 3) + 4 * (A * c + B / S) ^ 2
        - 8 * (C / S) * (A * c + B / S) * (-(B * C) / (S * S))
        + 2 * ((-(A * s)) ^ 2 - (-(B * C) / (S * S)) ^ 2) = 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / S ^ 4) :
    l ^ 2 * (1 - W ^ 2) ^ 2 = A ^ 2 * S ^ 4 + 2 * A * B * c * S + B ^ 2 := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  linear_combination (-S ^ 4 / 2) * hM + (B * S ^ 4 * S⁻¹ ^ 3 * (2 * A * c + B * S⁻¹)) * hC + (A ^ 2 * S ^ 4) * hs
    + (-3*A*B*S^5*c*S⁻¹^2 - 3*A*B*S^4*c*S⁻¹ + 2*A*B*S^3*c*S⁻¹^2 + 2*A*B*S^2*c*S⁻¹ + 2*A*B*S*c - 2*B^2*S^5*S⁻¹^3
      - 2*B^2*S^4*S⁻¹^2 + B^2*S^3*S⁻¹^3 + B^2*S^2*S⁻¹^2 + B^2*S*S⁻¹ + B^2
      - l^2*(1-W^2)^2*(S^3*S⁻¹^3 + S^2*S⁻¹^2 + S*S⁻¹ + 1)) * hi

/-- 計算（中）：N₊ − N₋ → ℓ² W_ηW_χ = AB s C。仮定：S ≠ 0 -/
theorem rel_X (hS : S ≠ 0)
    (hP : 2 * (A * c + B / S) ^ 2 - 2 * (A * c + B / S) * (-(A * c) + B * (S ^ 2 + 2 * C ^ 2) / S ^ 3 + 2 * 0)
        + 4 * (-(A * s) + -(B * C) / (S * S)) ^ 2 = 4 * l ^ 2 * (We + Wc) ^ 2 / S ^ 2)
    (hN : 2 * (A * c + B / S) ^ 2 - 2 * (A * c + B / S) * (-(A * c) + B * (S ^ 2 + 2 * C ^ 2) / S ^ 3 - 2 * 0)
        + 4 * (-(A * s) - -(B * C) / (S * S)) ^ 2 = 4 * l ^ 2 * (We - Wc) ^ 2 / S ^ 2) :
    l ^ 2 * (We * Wc) = A * B * s * C := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  linear_combination (-S ^ 2 / 16) * hP + (S ^ 2 / 16) * hN
    + ((S * S⁻¹ + 1) * (A * B * C * s - Wc * We * l ^ 2)) * hi

/-- 計算（中）：N₊ + N₋ → ℓ²(W_η² + W_χ²)S = A²S³ + 2ABcS² − ABc。
    仮定：S ≠ 0、C² + S² = 1、s² + c² = 1 -/
theorem rel_P (hS : S ≠ 0) (hC : C ^ 2 + S ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1)
    (hP : 2 * (A * c + B / S) ^ 2 - 2 * (A * c + B / S) * (-(A * c) + B * (S ^ 2 + 2 * C ^ 2) / S ^ 3 + 2 * 0)
        + 4 * (-(A * s) + -(B * C) / (S * S)) ^ 2 = 4 * l ^ 2 * (We + Wc) ^ 2 / S ^ 2)
    (hN : 2 * (A * c + B / S) ^ 2 - 2 * (A * c + B / S) * (-(A * c) + B * (S ^ 2 + 2 * C ^ 2) / S ^ 3 - 2 * 0)
        + 4 * (-(A * s) - -(B * C) / (S * S)) ^ 2 = 4 * l ^ 2 * (We - Wc) ^ 2 / S ^ 2) :
    l ^ 2 * (We ^ 2 + Wc ^ 2) * S = A ^ 2 * S ^ 3 + 2 * A * B * c * S ^ 2 - A * B * c := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  linear_combination (-S ^ 3 / 8) * hP + (-S ^ 3 / 8) * hN + (-A*B*S^3*c*S⁻¹^3) * hC + (A ^ 2 * S ^ 3) * hs
    + ((A*B*S^4*c*S⁻¹^2 + A*B*S^3*c*S⁻¹ - 2*A*B*S^2*c*S⁻¹^2 + 4*A*B*S^2*c - 2*A*B*S*c*S⁻¹ - 2*A*B*c
      - B^2*S^4*S⁻¹^3 - B^2*S^3*S⁻¹^2 - 2*S^2*Wc^2*S⁻¹*l^2 - 2*S^2*We^2*S⁻¹*l^2 - 2*S*Wc^2*l^2 - 2*S*We^2*l^2)/2) * hi

/-- 定理（中）：M の微分と N₊ − N₋ から (2ℓ²W(1 − W²))² = −ℓ²S(2A²S³ + ABc)。
    仮定：A, B, s, C, ≠ 0 -/
theorem square_relation (hA : A ≠ 0) (hB : B ≠ 0) (hs0 : s ≠ 0) (hC0 : C ≠ 0)
    (h1 : 2 * l ^ 2 * (W * (1 - W ^ 2)) * We = A * B * s * S)
    (h2 : 2 * l ^ 2 * (W * (1 - W ^ 2)) * Wc = -(C * (2 * A ^ 2 * S ^ 3 + A * B * c)))
    (hX : l ^ 2 * (We * Wc) = A * B * s * C) :
    (2 * l ^ 2 * (W * (1 - W ^ 2))) ^ 2 = -(l ^ 2 * S * (2 * A ^ 2 * S ^ 3 + A * B * c)) := by
  have hne : A * B * s * C ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hs0) hC0
  refine mul_left_cancel₀ hne ?_
  have e : (2 * l ^ 2 * (W * (1 - W ^ 2)) * We) * (2 * l ^ 2 * (W * (1 - W ^ 2)) * Wc) * l ^ 2
      = A * B * s * S * (-(C * (2 * A ^ 2 * S ^ 3 + A * B * c))) * l ^ 2 := by rw [h1, h2]
  linear_combination e - (2 * l ^ 2 * (W * (1 - W ^ 2))) ^ 2 * hX

/-- 定理（中）：r = 1 − W² の 3 次式 −8ℓ²r³ + 9ℓ²r² + 3A²S⁴ − B² = 0。
    仮定：`square_relation` の結論と M の式、ℓ ≠ 0 -/
theorem cubic_relation (hl : l ≠ 0)
    (hQ : (2 * l ^ 2 * (W * (1 - W ^ 2))) ^ 2 = -(l ^ 2 * S * (2 * A ^ 2 * S ^ 3 + A * B * c)))
    (hM : l ^ 2 * (1 - W ^ 2) ^ 2 = A ^ 2 * S ^ 4 + 2 * A * B * c * S + B ^ 2) :
    -8 * l ^ 2 * (1 - W ^ 2) ^ 3 + 9 * l ^ 2 * (1 - W ^ 2) ^ 2 + 3 * A ^ 2 * S ^ 4 - B ^ 2 = 0 := by
  have h1 : 4 * l ^ 2 * W ^ 2 * (1 - W ^ 2) ^ 2 + S * (2 * A ^ 2 * S ^ 3 + A * B * c) = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hl) ?_
    linear_combination hQ
  linear_combination 2 * h1 + hM

/-- 定理（中）：W を消した cos η の 1 次式 3ABcS = 4A²S⁶ − 6A²S⁴ − B²。
    仮定：A, S, ℓ ≠ 0、C² + S² = 1、s² + c² = 1、上の関係式 -/
theorem linear_relation (hA : A ≠ 0) (hS : S ≠ 0) (hl : l ≠ 0) (hC : C ^ 2 + S ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1)
    (h1 : 2 * l ^ 2 * (W * (1 - W ^ 2)) * We = A * B * s * S)
    (h2 : 2 * l ^ 2 * (W * (1 - W ^ 2)) * Wc = -(C * (2 * A ^ 2 * S ^ 3 + A * B * c)))
    (hQ : (2 * l ^ 2 * (W * (1 - W ^ 2))) ^ 2 = -(l ^ 2 * S * (2 * A ^ 2 * S ^ 3 + A * B * c)))
    (hP : l ^ 2 * (We ^ 2 + Wc ^ 2) * S = A ^ 2 * S ^ 3 + 2 * A * B * c * S ^ 2 - A * B * c) :
    3 * A * B * c * S = 4 * A ^ 2 * S ^ 6 - 6 * A ^ 2 * S ^ 4 - B ^ 2 := by
  -- Q²(W_η² + W_χ²) を二通りに計算する
  have e1 : (2 * l ^ 2 * (W * (1 - W ^ 2))) ^ 2 * (We ^ 2 + Wc ^ 2)
      = (A * B * s * S) ^ 2 + (C * (2 * A ^ 2 * S ^ 3 + A * B * c)) ^ 2 := by
    have a1 : (2 * l ^ 2 * (W * (1 - W ^ 2)) * We) ^ 2 = (A * B * s * S) ^ 2 := by rw [h1]
    have a2 : (2 * l ^ 2 * (W * (1 - W ^ 2)) * Wc) ^ 2 = (-(C * (2 * A ^ 2 * S ^ 3 + A * B * c))) ^ 2 := by rw [h2]
    linear_combination a1 + a2
  rw [hQ] at e1
  have e2 : -((2 * A ^ 2 * S ^ 3 + A * B * c) * (A ^ 2 * S ^ 3 + 2 * A * B * c * S ^ 2 - A * B * c))
      = (A * B * s * S) ^ 2 + (C * (2 * A ^ 2 * S ^ 3 + A * B * c)) ^ 2 := by
    linear_combination e1 + (2 * A ^ 2 * S ^ 3 + A * B * c) * hP
  have e3 : A ^ 2 * S ^ 2 * (4 * A ^ 2 * S ^ 6 - 6 * A ^ 2 * S ^ 4 - 3 * A * B * c * S - B ^ 2) = 0 := by
    linear_combination e2 + (A ^ 2 * (2 * A * S ^ 3 + B * c) ^ 2) * hC + (A ^ 2 * B ^ 2 * S ^ 2) * hs
  have e4 := (mul_eq_zero.mp e3).resolve_left (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hS))
  linarith

end Algebra

/-! ### 実際の関数での関係式 -/

/-- 定理（重）：帯の一点で Einstein–Yang–Mills の方程式が成り立てば、三つの関係式が成り立つ。
    仮定：Ω ≠ 0、sin θ ≠ 0 -/
theorem relations_of_eym (A B l : ℝ) (W : ℝ × ℝ → ℝ) (η χ θ : ℝ) (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0)
    (hne : supO A B (η, χ) ≠ 0) (hE : EymFull l (supO A B) W (η, χ) θ) :
    l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 = A ^ 2 * sin χ ^ 4 + 2 * A * B * cos η * sin χ + B ^ 2 ∧
    l ^ 2 * (pE W (η, χ) * pC W (η, χ)) = A * B * sin η * cos χ ∧
    l ^ 2 * (pE W (η, χ) ^ 2 + pC W (η, χ) ^ 2) * sin χ
      = A ^ 2 * sin χ ^ 3 + 2 * A * B * cos η * sin χ ^ 2 - A * B * cos η := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have h := (eym_strip_iff l (supO A B) W (supO_C2 A B) η χ θ h0 h1 hθ hne).mp
    ((eymFull_iff_eymAt l (supO A B) W (supO_C2 A B) η χ θ h0 h1 hθ hne).mp hE)
  obtain ⟨dE, dC, dEE, dEC, dCC⟩ := supO_partials A B η χ h0 h1
  have hO : supO A B (η, χ) = A * cos η + B / sin χ := rfl
  rw [dE, dC, dEE, dEC, dCC, hO] at h
  obtain ⟨-, hM, hP, hN⟩ := h
  exact ⟨rel_M A B (cos η) (sin η) (cos χ) (sin χ) (W (η, χ)) l hs (cos_sq_add_sin_sq χ)
      (sin_sq_add_cos_sq η) hM,
    rel_X A B (cos η) (sin η) (cos χ) (sin χ) (pE W (η, χ)) (pC W (η, χ)) l hs hP hN,
    rel_P A B (cos η) (sin η) (cos χ) (sin χ) (pE W (η, χ)) (pC W (η, χ)) l hs (cos_sq_add_sin_sq χ)
      (sin_sq_add_cos_sq η) hP hN⟩

/-- 定理（重）：開集合 U の上で M の式が成り立てば、その微分
    2ℓ²W(1 − W²)W_η = AB sin η sin χ、2ℓ²W(1 − W²)W_χ = −cos χ(2A² sin³χ + AB cos η)。
    仮定：U は開集合、W は U で微分可能 -/
theorem derivative_relations (A B l : ℝ) (W : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hW : ∀ p ∈ U, DifferentiableAt ℝ W p)
    (hM : ∀ p ∈ U, l ^ 2 * (1 - W p ^ 2) ^ 2
      = A ^ 2 * sin p.2 ^ 4 + 2 * A * B * cos p.1 * sin p.2 + B ^ 2)
    (η χ : ℝ) (hp : ((η, χ) : ℝ × ℝ) ∈ U) :
    2 * l ^ 2 * (W (η, χ) * (1 - W (η, χ) ^ 2)) * pE W (η, χ) = A * B * sin η * sin χ ∧
    2 * l ^ 2 * (W (η, χ) * (1 - W (η, χ) ^ 2)) * pC W (η, χ)
      = -(cos χ * (2 * A ^ 2 * sin χ ^ 3 + A * B * cos η)) := by
  have hWd : HasFDerivAt W (fderiv ℝ W (η, χ)) (η, χ) := (hW _ hp).hasFDerivAt
  have key : ∀ (f f' x : ℝ → ℝ) (t : ℝ), HasDerivAt f (f' t) t →
      HasDerivAt (fun s => l ^ 2 * ((1 - f s * f s) * (1 - f s * f s)))
        (-(4 * l ^ 2 * (f t * (1 - f t ^ 2)) * f' t)) t := by
    intro f f' _ t hf
    have k := (((hasDerivAt_const t (1 : ℝ)).sub (hf.mul hf)))
    exact ((k.mul k).const_mul (l ^ 2)).congr_deriv (by ring1)
  constructor
  · have hl : HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η :=
      (hasDerivAt_id' η).prod (hasDerivAt_const η χ)
    have w1 : HasDerivAt (fun s : ℝ => W (s, χ)) (pE W (η, χ)) η := hWd.comp_hasDerivAt η hl
    have k1 := key (fun s => W (s, χ)) (fun _ => pE W (η, χ)) id η w1
    have hmem : ∀ᶠ s in 𝓝 η, ((s, χ) : ℝ × ℝ) ∈ U :=
      hl.continuousAt.eventually (hU.mem_nhds hp)
    have hev : (fun s : ℝ => l ^ 2 * ((1 - W (s, χ) * W (s, χ)) * (1 - W (s, χ) * W (s, χ))))
        =ᶠ[𝓝 η] fun s => A ^ 2 * sin χ ^ 4 + 2 * A * B * sin χ * cos s + B ^ 2 := by
      filter_upwards [hmem] with s hs
      have h := hM _ hs
      linear_combination h
    have k2 : HasDerivAt (fun s : ℝ => A ^ 2 * sin χ ^ 4 + 2 * A * B * sin χ * cos s + B ^ 2)
        (2 * A * B * sin χ * -sin η) η :=
      (((Real.hasDerivAt_cos η).const_mul (2 * A * B * sin χ)).const_add (A ^ 2 * sin χ ^ 4)).add_const (B ^ 2)
    have h := k1.unique (k2.congr_of_eventuallyEq hev)
    have h' : -(4 * l ^ 2 * (W (η, χ) * (1 - W (η, χ) ^ 2)) * pE W (η, χ)) = 2 * A * B * sin χ * -sin η := h
    linear_combination (-1 / 2 : ℝ) * h'
  · have hl : HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ :=
      (hasDerivAt_const χ η).prod (hasDerivAt_id' χ)
    have w1 : HasDerivAt (fun s : ℝ => W (η, s)) (pC W (η, χ)) χ := hWd.comp_hasDerivAt χ hl
    have k1 := key (fun s => W (η, s)) (fun _ => pC W (η, χ)) id χ w1
    have hmem : ∀ᶠ s in 𝓝 χ, ((η, s) : ℝ × ℝ) ∈ U :=
      hl.continuousAt.eventually (hU.mem_nhds hp)
    have hev : (fun s : ℝ => l ^ 2 * ((1 - W (η, s) * W (η, s)) * (1 - W (η, s) * W (η, s))))
        =ᶠ[𝓝 χ] fun s => A ^ 2 * (sin s * sin s * (sin s * sin s)) + 2 * A * B * cos η * sin s + B ^ 2 := by
      filter_upwards [hmem] with s hs
      have h := hM _ hs
      linear_combination h
    have s2 := (Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)
    have k2 : HasDerivAt (fun s : ℝ => A ^ 2 * (sin s * sin s * (sin s * sin s)) + 2 * A * B * cos η * sin s + B ^ 2)
        (4 * A ^ 2 * sin χ ^ 3 * cos χ + 2 * A * B * cos η * cos χ) χ :=
      ((((s2.mul s2).const_mul (A ^ 2)).add
        ((Real.hasDerivAt_sin χ).const_mul (2 * A * B * cos η))).add_const (B ^ 2)).congr_deriv (by ring1)
    have h := k1.unique (k2.congr_of_eventuallyEq hev)
    have h' : -(4 * l ^ 2 * (W (η, χ) * (1 - W (η, χ) ^ 2)) * pC W (η, χ))
        = 4 * A ^ 2 * sin χ ^ 3 * cos χ + 2 * A * B * cos η * cos χ := h
    linear_combination (-1 / 2 : ℝ) * h'

/-- 補題（軽）：任意の η₀ の近くに sin η ≠ 0 の点がある -/
theorem exists_sin_ne_zero (a δ : ℝ) (hδ : 0 < δ) : ∃ x, |x - a| < δ ∧ sin x ≠ 0 := by
  by_cases h : sin a = 0
  · have hm : 0 < min δ 1 := lt_min hδ one_pos
    have h1 : min δ 1 / 2 < δ := by have := min_le_left δ 1; linarith
    have h2 : min δ 1 / 2 < π := by have := min_le_right δ 1; have := Real.two_le_pi; linarith
    have hs : 0 < sin (min δ 1 / 2) := sin_pos_of_pos_of_lt_pi (by linarith) h2
    refine ⟨a + min δ 1 / 2, ?_, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      exact h1
    · have hc : cos a ≠ 0 := by
        intro hc
        have := sin_sq_add_cos_sq a
        rw [h, hc] at this
        norm_num at this
      rw [sin_add, h, zero_mul, zero_add]
      exact mul_ne_zero hc hs.ne'
  · exact ⟨a, by rw [sub_self, abs_zero]; exact hδ, h⟩

/-- 補題（軽）：任意の χ₀ の近くに cos χ ≠ 0 の点がある -/
theorem exists_cos_ne_zero (a δ : ℝ) (hδ : 0 < δ) : ∃ x, |x - a| < δ ∧ cos x ≠ 0 := by
  obtain ⟨x, hx, hs⟩ := exists_sin_ne_zero (a + π / 2) δ hδ
  refine ⟨x - π / 2, ?_, ?_⟩
  · rw [show x - π / 2 - a = x - (a + π / 2) by ring1]
    exact hx
  · rw [cos_sub_pi_div_two]
    exact hs

/-- 定理（重）：開集合の各点で Einstein–Yang–Mills の方程式が成り立てば、sin η cos χ ≠ 0 の点で
    r = 1 − W² の 3 次式と、cos η の 1 次式 3AB cos η sin χ = 4A² sin⁶χ − 6A² sin⁴χ − B² が成り立つ。
    仮定：A, B, ℓ ≠ 0、U は帯の中の開集合、W は U で微分可能、Ω ≠ 0 -/
theorem forced_relations (A B l : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hl : l ≠ 0) (W : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hUs : U ⊆ strip) (hW : ∀ p ∈ U, DifferentiableAt ℝ W p)
    (hne : ∀ p ∈ U, supO A B p ≠ 0)
    (hE : ∀ p ∈ U, ∃ θ, sin θ ≠ 0 ∧ EymFull l (supO A B) W p θ)
    (η χ : ℝ) (hp : ((η, χ) : ℝ × ℝ) ∈ U) (hsη : sin η ≠ 0) (hcχ : cos χ ≠ 0) :
    -8 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 3 + 9 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 + 3 * A ^ 2 * sin χ ^ 4 - B ^ 2 = 0 ∧
    3 * A * B * cos η * sin χ = 4 * A ^ 2 * sin χ ^ 6 - 6 * A ^ 2 * sin χ ^ 4 - B ^ 2 := by
  have hrel : ∀ p ∈ U, l ^ 2 * (1 - W p ^ 2) ^ 2
      = A ^ 2 * sin p.2 ^ 4 + 2 * A * B * cos p.1 * sin p.2 + B ^ 2 := by
    rintro ⟨a, b⟩ hq
    obtain ⟨θ, hθ, hEq⟩ := hE _ hq
    exact (relations_of_eym A B l W a b θ (hUs hq).1 (hUs hq).2 hθ (hne _ hq) hEq).1
  obtain ⟨θ, hθ, hEq⟩ := hE _ hp
  obtain ⟨hM, hX, hP⟩ := relations_of_eym A B l W η χ θ (hUs hp).1 (hUs hp).2 hθ (hne _ hp) hEq
  obtain ⟨h1, h2⟩ := derivative_relations A B l W U hU hW hrel η χ hp
  have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hUs hp).1 (hUs hp).2).ne'
  have hQ := square_relation A B (cos η) (sin η) (cos χ) (sin χ) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) l
    hA hB hsη hcχ h1 h2 hX
  exact ⟨cubic_relation A B (cos η) (sin χ) (W (η, χ)) l hl hQ hM,
    linear_relation A B (cos η) (sin η) (cos χ) (sin χ) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) l hA hS hl
      (cos_sq_add_sin_sq χ) (sin_sq_add_cos_sq η) h1 h2 hQ hP⟩

/-- XIV.8 の否定（定理・重）：Ω = A cos η + B/sin χ（AB ≠ 0）は、どの空でない開集合の上でも
    Einstein–Yang–Mills の解にならない。関係式は仮定せず、16 成分の方程式から導く。
    仮定：A, B, ℓ ≠ 0、U は帯の中の空でない開集合、W は U で微分可能、Ω ≠ 0（計量が非退化） -/
theorem no_superposition (A B l : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hl : l ≠ 0) (W : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hUn : U.Nonempty) (hUs : U ⊆ strip)
    (hW : ∀ p ∈ U, DifferentiableAt ℝ W p) (hne : ∀ p ∈ U, supO A B p ≠ 0) :
    ¬ ∀ p ∈ U, ∃ θ, sin θ ≠ 0 ∧ EymFull l (supO A B) W p θ := by
  intro hE
  obtain ⟨⟨η0, χ0⟩, hp0⟩ := hUn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ hp0
  obtain ⟨η, hη, hsη⟩ := exists_sin_ne_zero η0 δ hδ
  obtain ⟨χ, hχ, hcχ⟩ := exists_cos_ne_zero χ0 δ hδ
  have hp : ((η, χ) : ℝ × ℝ) ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact hη) (by rw [Real.dist_eq]; exact hχ)
  have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hUs hp).1 (hUs hp).2).ne'
  have hl' : HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η :=
    (hasDerivAt_id' η).prod (hasDerivAt_const η χ)
  have hev : (fun s : ℝ => 3 * A * B * sin χ * cos s)
      =ᶠ[𝓝 η] fun _ => 4 * A ^ 2 * sin χ ^ 6 - 6 * A ^ 2 * sin χ ^ 4 - B ^ 2 := by
    have m1 : ∀ᶠ s in 𝓝 η, ((s, χ) : ℝ × ℝ) ∈ U := hl'.continuousAt.eventually (hU.mem_nhds hp)
    have m2 : ∀ᶠ s in 𝓝 η, sin s ≠ 0 := Real.continuous_sin.continuousAt.eventually_ne hsη
    filter_upwards [m1, m2] with s h1 h2
    have h := (forced_relations A B l hA hB hl W U hU hUs hW hne hE s χ h1 h2 hcχ).2
    linear_combination h
  have d1 : HasDerivAt (fun s : ℝ => 3 * A * B * sin χ * cos s) (3 * A * B * sin χ * -sin η) η :=
    (Real.hasDerivAt_cos η).const_mul (3 * A * B * sin χ)
  have d2 := (hasDerivAt_const η (4 * A ^ 2 * sin χ ^ 6 - 6 * A ^ 2 * sin χ ^ 4 - B ^ 2)).congr_of_eventuallyEq hev
  have h0 : 3 * A * B * sin χ * -sin η = 0 := d1.unique d2
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hB) hS) (neg_ne_zero.mpr hsη)) h0

/-! ### ヌルエネルギー条件 -/

/-- 計算（中）：Ω²(G_ηη + G_χχ + 2σG_ηχ) = (4A²S³ + ABc(8S² − 4) + 8σAB s C S)/S³（Ω = Ac + B/S）。
    仮定：S ≠ 0、C² + S² = 1、s² + c² = 1 -/
theorem null_component_algebra (A B c s C S g : ℝ) (hS : S ≠ 0) (hC : C ^ 2 + S ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1) :
    (3 * (A * c + B / S) ^ 2 - 4 * (C / S) * (A * c + B / S) * (-(B * C) / (S * S))
        - 2 * (A * c + B / S) * (B * (S ^ 2 + 2 * C ^ 2) / S ^ 3) + (-(B * C) / (S * S)) ^ 2
        + 3 * (-(A * s)) ^ 2)
      + (-(A * c + B / S) ^ 2 + 4 * (C / S) * (A * c + B / S) * (-(B * C) / (S * S))
        - 2 * (A * c + B / S) * -(A * c) + 3 * (-(B * C) / (S * S)) ^ 2 + (-(A * s)) ^ 2)
      + 2 * g * (-2 * (A * c + B / S) * 0 + 4 * -(A * s) * (-(B * C) / (S * S)))
      = (4 * A ^ 2 * S ^ 3 + A * B * c * (8 * S ^ 2 - 4) + 8 * g * A * B * s * C * S) / S ^ 3 := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  linear_combination (-4*A*B*c*S⁻¹^3) * hC + (4*A^2) * hs
    + (-2*(2*A^2*S^2*S⁻¹^2 + 2*A^2*S*S⁻¹ + 2*A^2 + 4*A*B*C*g*S⁻¹^2*s + 3*A*B*S*c*S⁻¹^2 + 3*A*B*c*S⁻¹
      + B^2*S*S⁻¹^3 + B^2*S⁻¹^2)) * hi

/-- XIV.8 のヌルエネルギー条件（定理・重）：AB cos η > 0 なら、極 χ → 0+ の近くで、二つのヌル方向
    k = ∂_η ± ∂_χ の両方について G_ij k^i k^j = G_ηη + G_χχ ± 2G_ηχ < 0。Einstein 方程式を課すと、
    この計量を支える物質は T_ij k^i k^j < 0 となり、ヌルエネルギー条件を破る。仮定：AB cos η > 0 -/
theorem violates_null_energy (A B η : ℝ) (h : 0 < A * B * cos η) :
    ∀ᶠ χ in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, sin θ ≠ 0 →
      einStrip (supO A B) (η, χ) θ 0 0 + einStrip (supO A B) (η, χ) θ 1 1
          + 2 * einStrip (supO A B) (η, χ) θ 0 1 < 0 ∧
      einStrip (supO A B) (η, χ) θ 0 0 + einStrip (supO A B) (η, χ) θ 1 1
          - 2 * einStrip (supO A B) (η, χ) θ 0 1 < 0 := by
  have hB : B ≠ 0 := by
    intro hB
    rw [hB, mul_zero, zero_mul] at h
    exact lt_irrefl _ h
  have hneg : ∀ g : ℝ, ∀ᶠ χ in 𝓝 (0 : ℝ),
      4 * A ^ 2 * sin χ ^ 3 + A * B * cos η * (8 * sin χ ^ 2 - 4) + 8 * g * A * B * sin η * cos χ * sin χ < 0 := by
    intro g
    have hc : Continuous fun χ : ℝ => 4 * A ^ 2 * sin χ ^ 3 + A * B * cos η * (8 * sin χ ^ 2 - 4)
        + 8 * g * A * B * sin η * cos χ * sin χ := by fun_prop
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [sin_zero]
    linarith
  have hOne : ∀ᶠ χ in 𝓝 (0 : ℝ), A * cos η * sin χ + B ≠ 0 := by
    have hc : Continuous fun χ : ℝ => A * cos η * sin χ + B := by fun_prop
    refine hc.continuousAt.eventually_ne ?_
    rw [sin_zero, mul_zero, zero_add]
    exact hB
  filter_upwards [Ioo_mem_nhdsWithin_Ioi' pi_pos, nhdsWithin_le_nhds (hneg 1), nhdsWithin_le_nhds (hneg (-1)),
    nhdsWithin_le_nhds hOne] with χ hχ n1 n2 n3 θ hθ
  have hs : 0 < sin χ := sin_pos_of_pos_of_lt_pi hχ.1 hχ.2
  have hO : supO A B (η, χ) = A * cos η + B / sin χ := rfl
  have hOne' : A * cos η + B / sin χ ≠ 0 := by
    intro h0
    apply n3
    have : (A * cos η + B / sin χ) * sin χ = 0 := by rw [h0, zero_mul]
    rw [add_mul, div_mul_cancel₀ B hs.ne'] at this
    exact this
  have hO2 : 0 < (A * cos η + B / sin χ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hOne'))
  obtain ⟨dE, dC, dEE, dEC, dCC⟩ := supO_partials A B η χ hχ.1 hχ.2
  have hG := einStrip_eq_einConf (supO A B) (supO_C2 A B) η χ θ hχ.1 hχ.2 hθ (by rw [hO]; exact hOne')
  rw [dE, dC, dEE, dEC, dCC, hO] at hG
  rw [hG, einConf_tt _ _ _ _ _ _ _ _ _ _ hOne' hs.ne' (sin_sq_add_cos_sq χ),
    einConf_xx _ _ _ _ _ _ _ _ _ _ hOne' hs.ne' (sin_sq_add_cos_sq χ),
    einConf_tx _ _ _ _ _ _ _ _ _ _ hOne' hs.ne']
  have a1 := null_component_algebra A B (cos η) (sin η) (cos χ) (sin χ) 1 hs.ne' (cos_sq_add_sin_sq χ)
    (sin_sq_add_cos_sq η)
  have a2 := null_component_algebra A B (cos η) (sin η) (cos χ) (sin χ) (-1) hs.ne' (cos_sq_add_sin_sq χ)
    (sin_sq_add_cos_sq η)
  have b1 := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos n1 (pow_pos hs 3)) hO2
  have b2 := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos n2 (pow_pos hs 3)) hO2
  rw [← a1] at b1
  rw [← a2] at b2
  constructor
  · refine lt_of_eq_of_lt ?_ b1
    ring1
  · refine lt_of_eq_of_lt ?_ b2
    ring1

/-- XIV.8 の組立て（定理・重）：Ω = A cos η + B/sin χ（AB ≠ 0）について、
    (1) 線形の方程式 □̂Ω = Ω はみたす（足し算ができる）。
    (2) 開集合の上で Einstein–Yang–Mills の方程式をみたすなら、ℓ²(1 − W²)² = A² sin⁴χ + 2AB cos η sin χ + B²、
        ℓ² W_ηW_χ = AB sin η cos χ、および（sin η cos χ ≠ 0 の点で）r = 1 − W² の 3 次式が成り立つ。
    (3) しかし、どの空でない開集合の上でも Einstein–Yang–Mills の解にならない。
    (4) AB cos η > 0 なら、極の近くでヌルエネルギー条件を破る。
    仮定：A, B, ℓ ≠ 0。W は開集合の上で微分可能、Ω ≠ 0（計量が非退化） -/
theorem xiv8_superposition_headline (A B l : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hl : l ≠ 0) :
    (∀ η χ θ : ℝ, 0 < χ → χ < π → sin θ ≠ 0 → boxOmega (supO A B) (η, χ) θ = supO A B (η, χ)) ∧
    (∀ (W : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)), IsOpen U → U ⊆ strip → (∀ p ∈ U, DifferentiableAt ℝ W p) →
      (∀ p ∈ U, supO A B p ≠ 0) → (∀ p ∈ U, ∃ θ, sin θ ≠ 0 ∧ EymFull l (supO A B) W p θ) →
      ∀ η χ : ℝ, ((η, χ) : ℝ × ℝ) ∈ U →
        l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2 = A ^ 2 * sin χ ^ 4 + 2 * A * B * cos η * sin χ + B ^ 2 ∧
        l ^ 2 * (pE W (η, χ) * pC W (η, χ)) = A * B * sin η * cos χ ∧
        (sin η ≠ 0 → cos χ ≠ 0 →
          -8 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 3 + 9 * l ^ 2 * (1 - W (η, χ) ^ 2) ^ 2
            + 3 * A ^ 2 * sin χ ^ 4 - B ^ 2 = 0)) ∧
    (∀ (W : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)), IsOpen U → U.Nonempty → U ⊆ strip →
      (∀ p ∈ U, DifferentiableAt ℝ W p) → (∀ p ∈ U, supO A B p ≠ 0) →
      ¬ ∀ p ∈ U, ∃ θ, sin θ ≠ 0 ∧ EymFull l (supO A B) W p θ) ∧
    (∀ η : ℝ, 0 < A * B * cos η → ∀ᶠ χ in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, sin θ ≠ 0 →
      einStrip (supO A B) (η, χ) θ 0 0 + einStrip (supO A B) (η, χ) θ 1 1
          + 2 * einStrip (supO A B) (η, χ) θ 0 1 < 0 ∧
      einStrip (supO A B) (η, χ) θ 0 0 + einStrip (supO A B) (η, χ) θ 1 1
          - 2 * einStrip (supO A B) (η, χ) θ 0 1 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η χ θ h0 h1 hθ
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
    obtain ⟨-, dC, dEE, -, dCC⟩ := supO_partials A B η χ h0 h1
    have hb : boxOmega (supO A B) (η, χ) θ
        = -pEE (supO A B) (η, χ) + pCC (supO A B) (η, χ) + 2 * cos χ / sin χ * pC (supO A B) (η, χ) :=
      boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs hθ
    have hO : supO A B (η, χ) = A * cos η + B / sin χ := rfl
    have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
    rw [hb, dC, dEE, dCC, hO]
    linear_combination (B * (sin χ)⁻¹ * (sin χ * (sin χ)⁻¹ + 1)) * hi
  · intro W U hU hUs hW hne hE η χ hp
    obtain ⟨θ, hθ, hEq⟩ := hE _ hp
    obtain ⟨hM, hX, -⟩ := relations_of_eym A B l W η χ θ (hUs hp).1 (hUs hp).2 hθ (hne _ hp) hEq
    exact ⟨hM, hX, fun hsη hcχ => (forced_relations A B l hA hB hl W U hU hUs hW hne hE η χ hp hsη hcχ).1⟩
  · intro W U hU hUn hUs hW hne
    exact no_superposition A B l hA hB hl W U hU hUn hUs hW hne
  · intro η h
    exact violates_null_energy A B η h

end CFT.Superposition
