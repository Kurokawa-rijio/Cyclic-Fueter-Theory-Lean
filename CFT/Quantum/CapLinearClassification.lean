/-
  鍵 K1（X.11）：帽子の線形化した方程式の解の分類。摂動はすべてゲージ。

  帽子 Ω = ℓ cos η、W = cos χ（|η| < π/2、0 < χ < π）のまわりの摂動 δΩ = ℓ f、δW = w について、
  線形化した方程式のうち次の三つだけを使う（導出は `CapLinearizedEquations`）：
    (T) f_ηη − f_χχ + f − 2cot χ f_χ = 0
    (M) 2cos χ w + sin²χ (cos η f − sin η f_η) − sin χ cos χ cos η f_χ = 0
    (E) w_η = (sin χ/2)(cos η f_ηχ + 2 sin η f_χ)
  証明の道筋（極での正則性も、群の一般論も使わない）：
  1. (M) を η で微分して (E) を入れると sin χ sin η·L[f] = 0、L[f] = sin χ (f_ηη + f) − 3cos χ f_χ。連続なので L[f] = 0。
  2. (T) と合わせて f_χχ sin χ = f_χ cos χ、つまり f_χ/sin χ は χ によらない：f = q(η) − p(η) cos χ。
  3. L[f] = 0 を χ = π/2, π/3 で読むと q″ = −q、p″ = −4p。
  4. (M) を χ = π/2 で読むと cos η q − sin η q′ = 0、つまり q(0) = 0。振幅の変化 f = cos η は除かれる。
  5. (M) を cos χ で割って w が決まる（χ = π/2 は連続性）。
  残るのは 3 個の定数だけで、ちょうど ξ₀, ξ₁, ξ₂（首の等長変換）が帽子を動かす方向である。
-/
import CFT.Quantum.CapOrbitGroup
import CFT.Quantum.NeckUniqueOnStrip
import CFT.Quantum.SphericalJetRealization

namespace CFT.CapLinear

open Real Set Filter Topology CFT.DAlembert CFT.ReducedAction CFT.NeckInvariant

/-- 帽子の時間と空間の範囲 |η| < π/2、0 < χ < π（定義） -/
def capDom : Set (ℝ × ℝ) := {p | (-(π / 2) < p.1 ∧ p.1 < π / 2) ∧ (0 < p.2 ∧ p.2 < π)}

/-- 補題（軽）：範囲は開集合 -/
theorem isOpen_capDom : IsOpen capDom :=
  ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

/-- 補題（軽）：範囲の点 -/
theorem mem_cap {η χ : ℝ} (e0 : -(π / 2) < η) (e1 : η < π / 2) (h0 : 0 < χ) (h1 : χ < π) :
    ((η, χ) : ℝ × ℝ) ∈ capDom := ⟨⟨e0, e1⟩, ⟨h0, h1⟩⟩

/-- 補題（軽）：連続な関数が、一点を除いた近くで 0 なら、その点でも 0 -/
theorem zero_of_punctured {g : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt g a) (h : ∀ᶠ t in 𝓝[≠] a, g t = 0) : g a = 0 :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ ht => ht.symm))

/-- 補題（中）：開区間で微分が 0 の関数は定数 -/
theorem const_on_interval {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ t : ℝ, a < t → t < b → HasDerivAt f 0 t) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : f x = f y := by
  have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun t ht => (hf t ht.1 ht.2).hasDerivWithinAt) (fun t _ => by rw [norm_zero]) hy hx
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- 補題（中）：開区間（0 を含む）の上の振動子 y″ = −k²y の解。仮定：k ≠ 0 -/
theorem oscillator {y y1 : ℝ → ℝ} {k a b : ℝ} (hk : k ≠ 0) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hy : ∀ t : ℝ, a < t → t < b → HasDerivAt y (y1 t) t)
    (hy1 : ∀ t : ℝ, a < t → t < b → HasDerivAt y1 (-(k ^ 2 * y t)) t) {t : ℝ} (ht : t ∈ Ioo a b) :
    y t = y 0 * cos (k * t) + y1 0 / k * sin (k * t) ∧ y1 t = -(k * y 0) * sin (k * t) + y1 0 * cos (k * t) := by
  have hl : ∀ s : ℝ, HasDerivAt (fun u : ℝ => k * u) k s := fun s => by
    simpa using (hasDerivAt_id' s).const_mul k
  have hA : ∀ s : ℝ, a < s → s < b → HasDerivAt (fun u => k * y u * cos (k * u) - y1 u * sin (k * u)) 0 s := by
    intro s s0 s1
    refine ((((hy s s0 s1).const_mul k).mul (hl s).cos).sub ((hy1 s s0 s1).mul (hl s).sin)).congr_deriv ?_
    ring1
  have hB : ∀ s : ℝ, a < s → s < b → HasDerivAt (fun u => k * y u * sin (k * u) + y1 u * cos (k * u)) 0 s := by
    intro s s0 s1
    refine ((((hy s s0 s1).const_mul k).mul (hl s).sin).add ((hy1 s s0 s1).mul (hl s).cos)).congr_deriv ?_
    ring1
  have a1 : k * y t * cos (k * t) - y1 t * sin (k * t) = k * y 0 * cos (k * 0) - y1 0 * sin (k * 0) :=
    const_on_interval hA ht h0
  have b1 : k * y t * sin (k * t) + y1 t * cos (k * t) = k * y 0 * sin (k * 0) + y1 0 * cos (k * 0) :=
    const_on_interval hB ht h0
  rw [mul_zero, cos_zero, sin_zero] at a1 b1
  have h1 := sin_sq_add_cos_sq (k * t)
  have hi : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  constructor
  · linear_combination (k⁻¹ * cos (k * t)) * a1 + (k⁻¹ * sin (k * t)) * b1 - (y t) * h1
      - (y t * (sin (k * t) ^ 2 + cos (k * t) ^ 2) - y 0 * cos (k * t)) * hi
  · linear_combination cos (k * t) * b1 - sin (k * t) * a1 - (y1 t) * h1

variable {f w : ℝ × ℝ → ℝ}

/-- L[f] = sin χ (f_ηη + f) − 3cos χ f_χ（定義） -/
noncomputable def Lop (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := sin p.2 * (pE (pE f) p + f p) - 3 * cos p.2 * pC f p

/-- 線形化した方程式 (T)（定義） -/
def EqT (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  sin p.2 * (pE (pE f) p - pC (pC f) p + f p) - 2 * cos p.2 * pC f p = 0

/-- 線形化した方程式 (M)（定義） -/
def EqM (f w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  2 * cos p.2 * w p + sin p.2 ^ 2 * (cos p.1 * f p - sin p.1 * pE f p) - sin p.2 * cos p.2 * (cos p.1 * pC f p) = 0

/-- 線形化した方程式 (E)（定義） -/
def EqE (f w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  pE w p = sin p.2 / 2 * (cos p.1 * pE (pC f) p + 2 * sin p.1 * pC f p)

/-- 定理（重）：η 方向の可積分性。(M) を η で微分し (E) を入れると L[f] = 0。
    仮定：f, w は範囲で C² 級、(M) と (E) -/
theorem integrability (hf : ContDiffOn ℝ 2 f capDom) (hw : ContDiffOn ℝ 2 w capDom)
    (hM : ∀ p ∈ capDom, EqM f w p) (hE : ∀ p ∈ capDom, EqE f w p) : ∀ p ∈ capDom, Lop f p = 0 := by
  have hO := isOpen_capDom
  -- η ≠ 0 の点
  have key : ∀ η χ : ℝ, -(π / 2) < η → η < π / 2 → 0 < χ → χ < π → η ≠ 0 → Lop f (η, χ) = 0 := by
    intro η χ e0 e1 h0 h1 hne
    have hp := mem_cap e0 e1 h0 h1
    have d1 := line_pE (diff_of_C2 hO hw hp)
    have d2 := line_pE (diff_of_C2 hO hf hp)
    have d3 := line_pE (diff_of_C1 hO (pE_C1 hO hf) hp)
    have d4 := line_pE (diff_of_C1 hO (pC_C1 hO hf) hp)
    have hs := Real.hasDerivAt_sin η
    have hc := Real.hasDerivAt_cos η
    have D := ((d1.const_mul (2 * cos χ)).add (((hc.mul d2).sub (hs.mul d3)).const_mul (sin χ ^ 2))).sub
      ((hc.mul d4).const_mul (sin χ * cos χ))
    have hz : (fun t => 2 * cos χ * w (t, χ) + sin χ ^ 2 * (cos t * f (t, χ) - sin t * pE f (t, χ))
        - sin χ * cos χ * (cos t * pC f (t, χ))) =ᶠ[𝓝 η] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds e0 e1] with t ht
      show 2 * cos χ * w (t, χ) + sin χ ^ 2 * (cos t * f (t, χ) - sin t * pE f (t, χ))
        - sin χ * cos χ * (cos t * pC f (t, χ)) = 0
      exact hM (t, χ) (mem_cap ht.1 ht.2 h0 h1)
    have D0 : 2 * cos χ * pE w (η, χ) + sin χ ^ 2 * (-sin η * f (η, χ) + cos η * pE f (η, χ)
          - (cos η * pE f (η, χ) + sin η * pE (pE f) (η, χ)))
        - sin χ * cos χ * (-sin η * pC f (η, χ) + cos η * pE (pC f) (η, χ)) = 0 :=
      D.unique ((hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hz)
    have e2 : pE w (η, χ) = sin χ / 2 * (cos η * pE (pC f) (η, χ) + 2 * sin η * pC f (η, χ)) := hE (η, χ) hp
    have h3 : (sin χ * sin η) * Lop f (η, χ) = 0 := by
      show (sin χ * sin η) * (sin χ * (pE (pE f) (η, χ) + f (η, χ)) - 3 * cos χ * pC f (η, χ)) = 0
      linear_combination (2 * cos χ) * e2 - D0
    have hsη : sin η ≠ 0 := by
      intro h
      have hpi := pi_pos
      exact hne ((sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp h)
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (sin_pos_of_pos_of_lt_pi h0 h1).ne' hsη)
  rintro ⟨η, χ⟩ ⟨⟨e0, e1⟩, h0, h1⟩
  by_cases hη : η = 0
  · subst hη
    have hp := mem_cap e0 e1 h0 h1
    have hn := hO.mem_nhds hp
    have hl : ContinuousAt (fun t : ℝ => ((t, χ) : ℝ × ℝ)) 0 := (continuous_id.prod_mk continuous_const).continuousAt
    have c0 : ContinuousAt (fun t : ℝ => f (t, χ)) 0 :=
      ContinuousAt.comp (g := f) (f := fun t : ℝ => ((t, χ) : ℝ × ℝ)) (hf.continuousOn.continuousAt hn) hl
    have c1 : ContinuousAt (fun t : ℝ => pC f (t, χ)) 0 :=
      ContinuousAt.comp (g := pC f) (f := fun t : ℝ => ((t, χ) : ℝ × ℝ))
        ((pC_C1 hO hf).continuousOn.continuousAt hn) hl
    have c2 : ContinuousAt (fun t : ℝ => pE (pE f) (t, χ)) 0 :=
      ContinuousAt.comp (g := pE (pE f)) (f := fun t : ℝ => ((t, χ) : ℝ × ℝ))
        ((pE_cont hO (pE_C1 hO hf)).continuousAt hn) hl
    have hg : ContinuousAt (fun t : ℝ => Lop f (t, χ)) 0 :=
      (continuousAt_const.mul (c2.add c0)).sub (continuousAt_const.mul c1)
    refine zero_of_punctured (g := fun t : ℝ => Lop f (t, χ)) (a := 0) hg ?_
    have hI : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Ioo (-(π / 2)) (π / 2) := nhdsWithin_le_nhds (Ioo_mem_nhds e0 e1)
    filter_upwards [hI, self_mem_nhdsWithin] with t ht hne
    exact key t χ ht.1 ht.2 h0 h1 hne
  · exact key η χ e0 e1 h0 h1 hη

/-- 定理（重）：χ 方向の方程式。f_χ/sin χ は χ によらず、f = q(η) − p(η) cos χ、
    p(η) = f_χ(η, π/2)、q(η) = f(η, π/2)。仮定：(T) と L[f] = 0 -/
theorem chi_form (hf : ContDiffOn ℝ 2 f capDom) (hT : ∀ p ∈ capDom, EqT f p) (hL : ∀ p ∈ capDom, Lop f p = 0)
    {η χ : ℝ} (e0 : -(π / 2) < η) (e1 : η < π / 2) (h0 : 0 < χ) (h1 : χ < π) :
    pC f (η, χ) = pC f (η, π / 2) * sin χ ∧ f (η, χ) = f (η, π / 2) - pC f (η, π / 2) * cos χ := by
  have hO := isOpen_capDom
  have hpi := pi_pos
  have A : ∀ t : ℝ, 0 < t → t < π → pC f (η, t) = pC f (η, π / 2) * sin t := by
    intro t t0 t1
    have h : ∀ s : ℝ, 0 < s → s < π → HasDerivAt (fun u => pC f (η, u) * (sin u)⁻¹) 0 s := by
      intro s s0 s1
      have hp := mem_cap e0 e1 s0 s1
      have hs : sin s ≠ 0 := (sin_pos_of_pos_of_lt_pi s0 s1).ne'
      have k := (line_pC (diff_of_C1 hO (pC_C1 hO hf) hp)).mul ((Real.hasDerivAt_sin s).inv hs)
      refine k.congr_deriv ?_
      have a1 : sin s * (pE (pE f) (η, s) - pC (pC f) (η, s) + f (η, s)) - 2 * cos s * pC f (η, s) = 0 := hT (η, s) hp
      have a2 : sin s * (pE (pE f) (η, s) + f (η, s)) - 3 * cos s * pC f (η, s) = 0 := hL (η, s) hp
      have hi : sin s * (sin s)⁻¹ = 1 := mul_inv_cancel₀ hs
      show pC (pC f) (η, s) * (sin s)⁻¹ + pC f (η, s) * (-cos s / sin s ^ 2) = 0
      linear_combination ((sin s)⁻¹ ^ 2) * a2 - ((sin s)⁻¹ ^ 2) * a1
        - (pC (pC f) (η, s) * (sin s)⁻¹) * hi
    have e := CFT.NeckIsometry.const_on_Ioo h t0 t1
    have e' : pC f (η, t) * (sin t)⁻¹ = pC f (η, π / 2) * (sin (π / 2))⁻¹ := e
    rw [sin_pi_div_two, inv_one, mul_one] at e'
    have hi : sin t * (sin t)⁻¹ = 1 := mul_inv_cancel₀ (sin_pos_of_pos_of_lt_pi t0 t1).ne'
    linear_combination (sin t) * e' - (pC f (η, t)) * hi
  refine ⟨A χ h0 h1, ?_⟩
  have h : ∀ s : ℝ, 0 < s → s < π → HasDerivAt (fun u => f (η, u) + pC f (η, π / 2) * cos u) 0 s := by
    intro s s0 s1
    have k := (line_pC (diff_of_C2 hO hf (mem_cap e0 e1 s0 s1))).add
      ((Real.hasDerivAt_cos s).const_mul (pC f (η, π / 2)))
    refine k.congr_deriv ?_
    rw [A s s0 s1]
    ring1
  have e : f (η, χ) + pC f (η, π / 2) * cos χ = f (η, π / 2) + pC f (η, π / 2) * cos (π / 2) :=
    CFT.NeckIsometry.const_on_Ioo h h0 h1
  rw [cos_pi_div_two, mul_zero, add_zero] at e
  linarith

/-- X.11 の分類（定理・重）：(T)、(M)、(E) の C² 級の解は、3 個の定数 a, b, c による
      f = −a sin η + b cos χ (cos²η − sin²η) − c cos χ (2 sin η cos η)、 w = −b cos η sin²χ + c sin η sin²χ
    だけ。極での条件は仮定しない -/
theorem classification (hf : ContDiffOn ℝ 2 f capDom) (hw : ContDiffOn ℝ 2 w capDom)
    (hT : ∀ p ∈ capDom, EqT f p) (hM : ∀ p ∈ capDom, EqM f w p) (hE : ∀ p ∈ capDom, EqE f w p) :
    ∃ a b c : ℝ, ∀ η χ : ℝ, -(π / 2) < η → η < π / 2 → 0 < χ → χ < π →
      f (η, χ) = -a * sin η + b * (cos χ * (cos η ^ 2 - sin η ^ 2)) - c * (cos χ * (2 * sin η * cos η)) ∧
      w (η, χ) = -b * (cos η * sin χ ^ 2) + c * (sin η * sin χ ^ 2) := by
  have hO := isOpen_capDom
  have hL := integrability hf hw hM hE
  have hpi := pi_pos
  have I0 : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have m0 : (0 : ℝ) < π / 2 := by linarith
  have m1 : π / 2 < π := by linarith
  have t0 : (0 : ℝ) < π / 3 := by linarith
  have t1 : π / 3 < π := by linarith
  have s3 : sin (π / 3) ≠ 0 := (sin_pos_of_pos_of_lt_pi t0 t1).ne'
  have form := fun {η χ : ℝ} (e0 : -(π / 2) < η) (e1 : η < π / 2) (h0 : 0 < χ) (h1 : χ < π) =>
    chi_form hf hT hL e0 e1 h0 h1
  -- q(η) = f(η, π/2)
  have q1 : ∀ t : ℝ, -(π / 2) < t → t < π / 2 → HasDerivAt (fun s => f (s, π / 2)) (pE f (t, π / 2)) t :=
    fun t a0 a1 => line_pE (diff_of_C2 hO hf (mem_cap a0 a1 m0 m1))
  have q2 : ∀ t : ℝ, -(π / 2) < t → t < π / 2 →
      HasDerivAt (fun s => pE f (s, π / 2)) (-((1 : ℝ) ^ 2 * f (t, π / 2))) t := by
    intro t a0 a1
    have hp := mem_cap a0 a1 m0 m1
    refine (line_pE (diff_of_C1 hO (pE_C1 hO hf) hp)).congr_deriv ?_
    have l1 : sin (π / 2) * (pE (pE f) (t, π / 2) + f (t, π / 2)) - 3 * cos (π / 2) * pC f (t, π / 2) = 0 := hL (t, π / 2) hp
    rw [sin_pi_div_two, cos_pi_div_two] at l1
    linarith
  -- p(η) = f_χ(η, π/2) = 2(f(η, π/2) − f(η, π/3))
  have pv : ∀ t : ℝ, -(π / 2) < t → t < π / 2 → pC f (t, π / 2) = 2 * (f (t, π / 2) - f (t, π / 3)) := by
    intro t a0 a1
    have k := (form a0 a1 t0 t1).2
    rw [cos_pi_div_three] at k
    linarith
  have p1 : ∀ t : ℝ, -(π / 2) < t → t < π / 2 →
      HasDerivAt (fun s => 2 * (f (s, π / 2) - f (s, π / 3))) (2 * (pE f (t, π / 2) - pE f (t, π / 3))) t :=
    fun t a0 a1 => ((q1 t a0 a1).sub (line_pE (diff_of_C2 hO hf (mem_cap a0 a1 t0 t1)))).const_mul 2
  have p2 : ∀ t : ℝ, -(π / 2) < t → t < π / 2 →
      HasDerivAt (fun s => 2 * (pE f (s, π / 2) - pE f (s, π / 3)))
        (-((2 : ℝ) ^ 2 * (2 * (f (t, π / 2) - f (t, π / 3))))) t := by
    intro t a0 a1
    have hp := mem_cap a0 a1 t0 t1
    refine (((q2 t a0 a1).sub (line_pE (diff_of_C1 hO (pE_C1 hO hf) hp))).const_mul 2).congr_deriv ?_
    have l1 : sin (π / 3) * (pE (pE f) (t, π / 3) + f (t, π / 3)) - 3 * cos (π / 3) * pC f (t, π / 3) = 0 := hL (t, π / 3) hp
    rw [(form a0 a1 t0 t1).1, pv t a0 a1, cos_pi_div_three] at l1
    have l2 : sin (π / 3) * (pE (pE f) (t, π / 3) + f (t, π / 3) - 3 * (f (t, π / 2) - f (t, π / 3))) = 0 := by
      linear_combination l1
    have l3 := (mul_eq_zero.mp l2).resolve_left s3
    linarith
  -- 振動子を解く
  have Q := fun {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) =>
    oscillator (y := fun s => f (s, π / 2)) (y1 := fun s => pE f (s, π / 2)) one_ne_zero I0 q1 q2 ht
  have P := fun {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) =>
    oscillator (y := fun s => 2 * (f (s, π / 2) - f (s, π / 3)))
      (y1 := fun s => 2 * (pE f (s, π / 2) - pE f (s, π / 3))) two_ne_zero I0 p1 p2 ht
  -- (M) を χ = π/2、η = 0 で読む：q(0) = 0
  have hq0 : f (0, π / 2) = 0 := by
    have k : 2 * cos (π / 2) * w (0, π / 2) + sin (π / 2) ^ 2 * (cos 0 * f (0, π / 2) - sin 0 * pE f (0, π / 2))
        - sin (π / 2) * cos (π / 2) * (cos 0 * pC f (0, π / 2)) = 0 := hM (0, π / 2) (mem_cap I0.1 I0.2 m0 m1)
    rw [sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero] at k
    linarith
  refine ⟨-pE f (0, π / 2), -(2 * (f (0, π / 2) - f (0, π / 3))), 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2, ?_⟩
  -- f の形
  have F : ∀ η χ : ℝ, -(π / 2) < η → η < π / 2 → 0 < χ → χ < π →
      f (η, χ) = pE f (0, π / 2) * sin η - cos χ * (2 * (f (0, π / 2) - f (0, π / 3)) * (cos η ^ 2 - sin η ^ 2)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (2 * sin η * cos η)) := by
    intro η χ e0 e1 h0 h1
    have a1 : f (η, π / 2) = f (0, π / 2) * cos (1 * η) + pE f (0, π / 2) / 1 * sin (1 * η) := (Q ⟨e0, e1⟩).1
    have a2 : 2 * (f (η, π / 2) - f (η, π / 3)) = 2 * (f (0, π / 2) - f (0, π / 3)) * cos (2 * η)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * sin (2 * η) := (P ⟨e0, e1⟩).1
    rw [one_mul, hq0] at a1
    rw [cos_two_mul', sin_two_mul] at a2
    have k := (form e0 e1 h0 h1).2
    rw [pv η e0 e1, a2] at k
    linear_combination k + a1
  have Fe : ∀ η χ : ℝ, -(π / 2) < η → η < π / 2 → 0 < χ → χ < π →
      pE f (η, χ) = pE f (0, π / 2) * cos η - cos χ * (2 * (f (0, π / 2) - f (0, π / 3)) * (-(4 * sin η * cos η))
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (2 * (cos η ^ 2 - sin η ^ 2))) := by
    intro η χ e0 e1 h0 h1
    have hs := Real.hasDerivAt_sin η
    have hc := Real.hasDerivAt_cos η
    have D : HasDerivAt (fun t => pE f (0, π / 2) * sin t - cos χ * (2 * (f (0, π / 2) - f (0, π / 3))
          * (cos t * cos t - sin t * sin t)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (2 * sin t * cos t)))
        (pE f (0, π / 2) * cos η - cos χ * (2 * (f (0, π / 2) - f (0, π / 3)) * (-(4 * sin η * cos η))
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (2 * (cos η ^ 2 - sin η ^ 2)))) η := by
      refine ((hs.const_mul _).sub (((((hc.mul hc).sub (hs.mul hs)).const_mul _).add
        (((hs.const_mul 2).mul hc).const_mul _)).const_mul (cos χ))).congr_deriv ?_
      ring1
    refine (line_pE (diff_of_C2 hO hf (mem_cap e0 e1 h0 h1))).unique (D.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds e0 e1] with t ht
    show f (t, χ) = pE f (0, π / 2) * sin t - cos χ * (2 * (f (0, π / 2) - f (0, π / 3))
          * (cos t * cos t - sin t * sin t)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (2 * sin t * cos t))
    rw [F t χ ht.1 ht.2 h0 h1]
    ring1
  -- w の形（cos χ ≠ 0 のとき）
  have Wne : ∀ η χ : ℝ, -(π / 2) < η → η < π / 2 → 0 < χ → χ < π → cos χ ≠ 0 →
      w (η, χ) = 2 * (f (0, π / 2) - f (0, π / 3)) * (cos η * sin χ ^ 2)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (sin η * sin χ ^ 2) := by
    intro η χ e0 e1 h0 h1 hC
    have hp := mem_cap e0 e1 h0 h1
    have k : 2 * cos χ * w (η, χ) + sin χ ^ 2 * (cos η * f (η, χ) - sin η * pE f (η, χ))
        - sin χ * cos χ * (cos η * pC f (η, χ)) = 0 := hM (η, χ) hp
    have a2 : 2 * (f (η, π / 2) - f (η, π / 3)) = 2 * (f (0, π / 2) - f (0, π / 3)) * cos (2 * η)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * sin (2 * η) := (P ⟨e0, e1⟩).1
    rw [cos_two_mul', sin_two_mul] at a2
    rw [F η χ e0 e1 h0 h1, Fe η χ e0 e1 h0 h1, (form e0 e1 h0 h1).1, pv η e0 e1, a2] at k
    have h1' := sin_sq_add_cos_sq η
    have e : (2 * cos χ) * (w (η, χ) - (2 * (f (0, π / 2) - f (0, π / 3)) * (cos η * sin χ ^ 2)
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (sin η * sin χ ^ 2))) = 0 := by
      linear_combination k + (2 * cos χ * sin χ ^ 2 * (2 * (f (0, π / 2) - f (0, π / 3)) * cos η
        + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * sin η)) * h1'
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero hC))
  intro η χ e0 e1 h0 h1
  constructor
  · rw [F η χ e0 e1 h0 h1]
    ring1
  · by_cases hC : cos χ = 0
    · -- χ = π/2 は連続性で
      have hp := mem_cap e0 e1 h0 h1
      have hl : ContinuousAt (fun t : ℝ => ((η, t) : ℝ × ℝ)) χ := (continuous_const.prod_mk continuous_id).continuousAt
      have cw : ContinuousAt (fun t : ℝ => w (η, t)) χ :=
        ContinuousAt.comp (g := w) (f := fun t : ℝ => ((η, t) : ℝ × ℝ))
          (hw.continuousOn.continuousAt (hO.mem_nhds hp)) hl
      have cs : ContinuousAt (fun t : ℝ => sin t ^ 2) χ := (Real.continuous_sin.pow 2).continuousAt
      have cg : ContinuousAt (fun t : ℝ => w (η, t) - (2 * (f (0, π / 2) - f (0, π / 3)) * (cos η * sin t ^ 2)
          + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (sin η * sin t ^ 2))) χ :=
        cw.sub ((continuousAt_const.mul (continuousAt_const.mul cs)).add
          (continuousAt_const.mul (continuousAt_const.mul cs)))
      have hz := zero_of_punctured cg (by
        have hI : ∀ᶠ t in 𝓝[≠] χ, t ∈ Ioo 0 π := nhdsWithin_le_nhds (Ioo_mem_nhds h0 h1)
        filter_upwards [hI, self_mem_nhdsWithin] with t ht hne
        have hct : cos t ≠ 0 := by
          intro h
          exact hne (injOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨h0.le, h1.le⟩ (h.trans hC.symm))
        show w (η, t) - (2 * (f (0, π / 2) - f (0, π / 3)) * (cos η * sin t ^ 2)
          + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (sin η * sin t ^ 2)) = 0
        rw [Wne η t e0 e1 ht.1 ht.2 hct, sub_self])
      have hz' : w (η, χ) - (2 * (f (0, π / 2) - f (0, π / 3)) * (cos η * sin χ ^ 2)
          + 2 * (pE f (0, π / 2) - pE f (0, π / 3)) / 2 * (sin η * sin χ ^ 2)) = 0 := hz
      linear_combination hz'
    · rw [Wne η χ e0 e1 h0 h1 hC]
      ring1

end CFT.CapLinear
