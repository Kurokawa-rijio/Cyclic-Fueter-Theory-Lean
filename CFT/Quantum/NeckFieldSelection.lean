/-
  鍵 K1（XV.7）：不変性に場の方程式を足すと、首がただ一つに決まる。

  sl(2,ℝ)（ξ₀, ξ₁）で不変な配位は、帯 0 < χ < π で Ω = a/sin χ、W = c（定数）までしか決まらない
  （`CFT.NeckInvariant.invariant_omega_eq_neck`・`invariant_w_const`）。
  ここに Einstein–Yang–Mills の方程式を二つ足す。
  * Yang–Mills：W_ηη − W_χχ = W(1 − W²)/sin²χ。定数 W では W(1 − W²) = 0。
  * Einstein の ηη 成分：G_ηη = 8πG ρ N²（N = a/sin χ、磁気のエネルギー密度 ρ = (1 − W²)²/(2g²a⁴)）。
    G_ηη は計量 a²/sin²χ (−dη² + dχ²) + a² dΩ² から Einstein テンソルとして計算し、N²/a² になる。
  二つ目から a² = ℓ²(1 − W²)²（ℓ² = 4πG/g²）。a ≠ 0 なので W² ≠ 1、したがって W = 0、a = ℓ。
  W = ±1（磁場なし）は a = 0 を要求するので、非退化な不変解は首だけである。

  入力（仮定）：不変性の作用の表示、Yang–Mills の方程式の形、磁気のエネルギー密度の形。
  帽子のゲージの対称性と首 AdS₂ の等長変換の同定、有限の流れの軌道は含まない。
  二つの代数の式を首がみたすことは `neck_satisfies_selection`。一意性の正しい形と、仮定をみたす例は
  `CFT.NeckIsometry.neck_unique_iff`（NeckUniqueOnStrip.lean）。
-/
import CFT.Quantum.NeckInvariantConfiguration
import CFT.Geometry.DiagonalMetricCurvature

namespace CFT.NeckSelection

open Real Set CFT.DiagonalMetricCurvature

/-- 補題（計算・中）：R = a が定数の球対称計量 −N²dη² + A²dχ² + a²dΩ² では G_ηη = N²/a²。
    N, A の微分によらない。仮定：N, A, a, sin θ ≠ 0 -/
theorem einstein_tt_const_radius (N A a s c Nt Nr At Ar Ntt Ntr Nrr Att Atr Arr : ℝ)
    (hN : N ≠ 0) (hA : A ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    einsteinOf (diagMetric (sphH N A a s)) (diagInv (sphH N A a s))
        (sphJet N A a s c Nt Nr At Ar 0 0 Ntt Ntr Nrr Att Atr Arr 0 0 0).chr2
        (sphJet N A a s c Nt Nr At Ar 0 0 Ntt Ntr Nrr Att Atr Arr 0 0 0).dchr2 0 0
      = N ^ 2 / a ^ 2 := by
  have h := einsteinOf_sphJet (N := N) (A := A) (R := a) (s := s) (c := c)
    (Nt := Nt) (Nr := Nr) (At := At) (Ar := Ar) (Rt := 0) (Rr := 0)
    (Ntt := Ntt) (Ntr := Ntr) (Nrr := Nrr) (Att := Att) (Atr := Atr)
    (Arr := Arr) (Rtt := 0) (Rtr := 0) (Rrr := 0) (hN := hN) (hA := hA) (hR := ha) (hs := hs)
  rw [h]
  have h2 : einSph N A a s c Nt Nr At Ar 0 0 Ntt Ntr Nrr Att Atr Arr 0 0 0 0 0
      = (A ^ 3 * N ^ 2 + A ^ 3 * 0 ^ 2 + 2 * A ^ 2 * At * a * 0 - 2 * A * N ^ 2 * a * 0
          - A * N ^ 2 * 0 ^ 2 + 2 * Ar * N ^ 2 * a * 0) / (A ^ 3 * a ^ 2) := rfl
  have h3 : A ^ 3 * N ^ 2 + A ^ 3 * 0 ^ 2 + 2 * A ^ 2 * At * a * 0 - 2 * A * N ^ 2 * a * 0
      - A * N ^ 2 * 0 ^ 2 + 2 * Ar * N ^ 2 * a * 0 = A ^ 3 * N ^ 2 := by ring1
  rw [h2, h3, mul_div_mul_left _ _ (pow_ne_zero 3 hA)]

/-- 定理（中）：場の方程式による選択。定数 W の Yang–Mills W(1 − W²) = 0 と
    N²/a² = 8πG N² (1 − W²)²/(2g²a⁴) から、W = 0 かつ a = ℓ。
    仮定：ℓ² = 4πG/g²、ℓ > 0、a > 0、g ≠ 0、N ≠ 0 -/
theorem field_selection (G g l a W N : ℝ) (hg : g ≠ 0) (hN : N ≠ 0) (hl : 0 < l) (ha : 0 < a)
    (hell : l ^ 2 = 4 * π * G / g ^ 2) (hYM : W * (1 - W ^ 2) = 0)
    (hE : N ^ 2 / a ^ 2 = 8 * π * G * ((1 - W ^ 2) ^ 2 / (2 * g ^ 2 * a ^ 4)) * N ^ 2) :
    W = 0 ∧ a = l := by
  have ha0 : a ≠ 0 := ha.ne'
  have hG : 4 * π * G = l ^ 2 * g ^ 2 := by
    rw [hell, div_mul_cancel₀ _ (pow_ne_zero 2 hg)]
  have h1 : 8 * π * G * ((1 - W ^ 2) ^ 2 / (2 * g ^ 2 * a ^ 4)) = l ^ 2 * (1 - W ^ 2) ^ 2 / a ^ 4 := by
    have e : 8 * π * G = 2 * (l ^ 2 * g ^ 2) := by linear_combination 2 * hG
    rw [e]
    first | (field_simp; ring1) | (field_simp; done)
  rw [h1] at hE
  have h2 : a ^ 2 = l ^ 2 * (1 - W ^ 2) ^ 2 := by
    have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
    have h3 : N ^ 2 * a ^ 2 = N ^ 2 * (l ^ 2 * (1 - W ^ 2) ^ 2) := by
      have e1 : N ^ 2 * a ^ 2 = N ^ 2 / a ^ 2 * a ^ 4 := by
        first | (field_simp; ring1) | (field_simp; done)
      have e2 : l ^ 2 * (1 - W ^ 2) ^ 2 / a ^ 4 * N ^ 2 * a ^ 4 = N ^ 2 * (l ^ 2 * (1 - W ^ 2) ^ 2) := by
        first | (field_simp; ring1) | (field_simp; done)
      rw [e1, hE, e2]
    exact mul_left_cancel₀ hN2 h3
  have hW : W = 0 := by
    rcases mul_eq_zero.mp hYM with h | h
    · exact h
    · rw [h] at h2
      have : a ^ 2 = 0 := by rw [h2]; ring1
      exact absurd this (pow_ne_zero 2 ha0)
  refine ⟨hW, ?_⟩
  rw [hW] at h2
  have h4 : a ^ 2 = l ^ 2 := by rw [h2]; ring1
  have h5 : (a - l) * (a + l) = 0 := by linear_combination h4
  rcases mul_eq_zero.mp h5 with h | h <;> linarith

/-- 磁気の ansatz のエネルギー密度（定義）：ρ = ((W_η² + W_χ²)/(Ω²r²) + (1 − W²)²/(2r⁴))/g²。
    正規直交枠で、`CFT.EYM.rho` に時間微分の項を足したもの -/
noncomputable def rhoYM (g Om r W We Wc : ℝ) : ℝ :=
  ((We ^ 2 + Wc ^ 2) / (Om ^ 2 * r ^ 2) + (1 - W ^ 2) ^ 2 / (2 * r ^ 4)) / g ^ 2

/-- 【注意：この定理の仮定は互いに矛盾していて、内容がない】微分と不変性をすべての実数 χ（χ = 0 を含む）で
    仮定しているため、(sin χ Ω)′ = 0 から Ω ≡ 0 となり、Ω > 0 と矛盾する。首 ℓ/sin χ もこの仮定をみたさない。
    正しい一意性は、帯の上だけで仮定する `CFT.NeckIsometry.neck_unique_iff`（NeckUniqueOnStrip.lean）。
    以下は元の説明：sl(2,ℝ) の ξ₀, ξ₁ で不変で、Einstein–Yang–Mills の方程式をみたす
    非退化な配位は、帯 0 < χ < π の上で首 Ω = ℓ/sin χ、W = 0 だけ。
    計量は Ω²(−dη² + dχ²) + r²dΩ²、r = Ω sin χ。r の偏微分が 0 になることは不変性から導く。
    仮定：Ω, W の偏微分、不変性、Ω > 0、Yang–Mills の方程式 W_ηη − W_χχ = W(1 − W²)/sin²χ、
    Einstein の ηη 成分 G_ηη = 8πG ρ Ω²（Ω の 2 階偏微分の値は存在だけを仮定）、ℓ² = 4πG/g²、ℓ > 0 -/
theorem xv7_neck_unique_from_field_equations (G g l : ℝ) (hg : g ≠ 0) (hl : 0 < l)
    (hell : l ^ 2 = 4 * π * G / g ^ 2)
    {Ω Ωe Ωc W We Wc Wee Wcc ree rxc rcc : ℝ → ℝ → ℝ}
    (hΩe : ∀ η χ, HasDerivAt (fun t => Ω t χ) (Ωe η χ) η)
    (hΩc : ∀ η χ, HasDerivAt (fun t => Ω η t) (Ωc η χ) χ)
    (hree : ∀ η χ, HasDerivAt (fun t => Ωe t χ * sin χ) (ree η χ) η)
    (hrxc : ∀ η χ, HasDerivAt (fun t => Ωe η t * sin t) (rxc η χ) χ)
    (hrcc : ∀ η χ, HasDerivAt (fun t => sin t * Ωc η t + cos t * Ω η t) (rcc η χ) χ)
    (hWe : ∀ η χ, HasDerivAt (fun t => W t χ) (We η χ) η)
    (hWc : ∀ η χ, HasDerivAt (fun t => W η t) (Wc η χ) χ)
    (hWee : ∀ η χ, HasDerivAt (fun t => We t χ) (Wee η χ) η)
    (hWcc : ∀ η χ, HasDerivAt (fun t => Wc η t) (Wcc η χ) χ)
    (hΩ0 : ∀ η χ, CFT.NeckInvariant.deltaOmega 1 0 0 (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
    (hΩ1 : ∀ η χ, CFT.NeckInvariant.deltaOmega (sin η * cos χ) (cos η * sin χ)
      (cos η * cos χ) (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
    (hW0 : ∀ η χ, CFT.NeckInvariant.deltaW 1 0 (We η χ) (Wc η χ) = 0)
    (hW1 : ∀ η χ, CFT.NeckInvariant.deltaW (sin η * cos χ) (cos η * sin χ) (We η χ) (Wc η χ) = 0)
    (hpos : ∀ η χ, χ ∈ Ioo 0 π → 0 < Ω η χ)
    (hYM : ∀ η χ, χ ∈ Ioo 0 π → Wee η χ - Wcc η χ = W η χ * (1 - W η χ ^ 2) / sin χ ^ 2)
    (hEin : ∀ η χ θ, χ ∈ Ioo 0 π → sin θ ≠ 0 → ∃ Ntt Ntr Nrr : ℝ,
      einsteinOf (diagMetric (sphH (Ω η χ) (Ω η χ) (Ω η χ * sin χ) (sin θ)))
          (diagInv (sphH (Ω η χ) (Ω η χ) (Ω η χ * sin χ) (sin θ)))
          (sphJet (Ω η χ) (Ω η χ) (Ω η χ * sin χ) (sin θ) (cos θ)
            (Ωe η χ) (Ωc η χ) (Ωe η χ) (Ωc η χ) (Ωe η χ * sin χ) (sin χ * Ωc η χ + cos χ * Ω η χ)
            Ntt Ntr Nrr Ntt Ntr Nrr (ree η χ) (rxc η χ) (rcc η χ)).chr2
          (sphJet (Ω η χ) (Ω η χ) (Ω η χ * sin χ) (sin θ) (cos θ)
            (Ωe η χ) (Ωc η χ) (Ωe η χ) (Ωc η χ) (Ωe η χ * sin χ) (sin χ * Ωc η χ + cos χ * Ω η χ)
            Ntt Ntr Nrr Ntt Ntr Nrr (ree η χ) (rxc η χ) (rcc η χ)).dchr2 0 0
        = 8 * π * G * rhoYM g (Ω η χ) (Ω η χ * sin χ) (W η χ) (We η χ) (Wc η χ) * Ω η χ ^ 2) :
    ∀ η χ, χ ∈ Ioo 0 π → Ω η χ = l / sin χ ∧ W η χ = 0 := by
  obtain ⟨-, hbr, -, -⟩ := CFT.NeckInvariant.invariant_omega_eq_neck hΩe hΩc hΩ0 hΩ1
  obtain ⟨c, hc⟩ := CFT.NeckInvariant.invariant_w_const hWe hWc hW0 hW1
  have hΩe0 : ∀ η χ, Ωe η χ = 0 := by
    intro η χ
    have h := hΩ0 η χ
    rwa [CFT.NeckInvariant.deltaOmega_xi0] at h
  have hWe0 : ∀ η χ, We η χ = 0 := by
    intro η χ
    have h := hW0 η χ
    unfold CFT.NeckInvariant.deltaW at h
    linarith
  have hWc0 : ∀ η χ, χ ∈ Ioo 0 π → Wc η χ = 0 := by
    intro η χ hχ
    have hev : (fun t => W η t) =ᶠ[nhds χ] fun _ => c := by
      filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with t ht
      exact hc η t ht
    exact (hWc η χ).unique ((hasDerivAt_const χ c).congr_of_eventuallyEq hev)
  intro η χ hχ
  have hsin : 0 < sin χ := sin_pos_of_pos_of_lt_pi hχ.1 hχ.2
  have hhalf : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  have hΩpos := hpos η χ hχ
  -- r の偏微分はすべて 0
  have z1 : Ωe η χ * sin χ = 0 := by rw [hΩe0, zero_mul]
  have z2 : sin χ * Ωc η χ + cos χ * Ω η χ = 0 := hbr η χ
  have z3 : ree η χ = 0 := by
    have hf : (fun t => Ωe t χ * sin χ) = fun _ => (0 : ℝ) := funext fun t => by rw [hΩe0, zero_mul]
    have h := hree η χ
    rw [hf] at h
    exact h.unique (hasDerivAt_const η 0)
  have z4 : rxc η χ = 0 := by
    have hf : (fun t => Ωe η t * sin t) = fun _ => (0 : ℝ) := funext fun t => by rw [hΩe0, zero_mul]
    have h := hrxc η χ
    rw [hf] at h
    exact h.unique (hasDerivAt_const χ 0)
  have z5 : rcc η χ = 0 := by
    have hf : (fun t => sin t * Ωc η t + cos t * Ω η t) = fun _ => (0 : ℝ) := funext fun t => hbr η t
    have h := hrcc η χ
    rw [hf] at h
    exact h.unique (hasDerivAt_const χ 0)
  -- 定数 W の Yang–Mills
  have hWee0 : Wee η χ = 0 := by
    have hf : (fun t => We t χ) = fun _ => (0 : ℝ) := funext fun t => hWe0 t χ
    have h := hWee η χ
    rw [hf] at h
    exact h.unique (hasDerivAt_const η 0)
  have hWcc0 : Wcc η χ = 0 := by
    have hev : (fun t => Wc η t) =ᶠ[nhds χ] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with t ht
      exact hWc0 η t ht
    exact (hWcc η χ).unique ((hasDerivAt_const χ (0 : ℝ)).congr_of_eventuallyEq hev)
  have hYM0 : W η χ * (1 - W η χ ^ 2) = 0 := by
    have h := hYM η χ hχ
    rw [hWee0, hWcc0, sub_zero] at h
    rcases div_eq_zero_iff.mp h.symm with h2 | h2
    · exact h2
    · exact absurd h2 (pow_ne_zero 2 hsin.ne')
  -- Einstein の ηη 成分
  obtain ⟨Ntt, Ntr, Nrr, hE⟩ := hEin η χ (π / 2) hχ hhalf
  rw [z1, z2, z3, z4, z5, einstein_tt_const_radius _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΩpos.ne' hΩpos.ne'
    (mul_pos hΩpos hsin).ne' hhalf] at hE
  have hrho : rhoYM g (Ω η χ) (Ω η χ * sin χ) (W η χ) (We η χ) (Wc η χ)
      = (1 - W η χ ^ 2) ^ 2 / (2 * g ^ 2 * (Ω η χ * sin χ) ^ 4) := by
    unfold rhoYM
    rw [hWe0, hWc0 η χ hχ, show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, zero_div, zero_add, div_div]
    congr 1
    ring1
  rw [hrho] at hE
  obtain ⟨hW, ha⟩ := field_selection G g l (Ω η χ * sin χ) (W η χ) (Ω η χ) hg hΩpos.ne' hl
    (mul_pos hΩpos hsin) hell hYM0 hE
  exact ⟨by rw [eq_div_iff hsin.ne']; exact ha, hW⟩

/-- 補題（軽）：首 a = ℓ、W = 0 は、場の方程式から出る二つの代数の式をみたす
    （上の一意性の定理の仮定がみたされることは示していない）。
    仮定：ℓ² = 4πG/g²、ℓ, g, N ≠ 0 -/
theorem neck_satisfies_selection (G g l N : ℝ) (hg : g ≠ 0) (hl : l ≠ 0)
    (hell : l ^ 2 = 4 * π * G / g ^ 2) :
    (0 : ℝ) * (1 - 0 ^ 2) = 0 ∧
    N ^ 2 / l ^ 2 = 8 * π * G * ((1 - (0 : ℝ) ^ 2) ^ 2 / (2 * g ^ 2 * l ^ 4)) * N ^ 2 := by
  refine ⟨by ring1, ?_⟩
  have hG : 8 * π * G = 2 * (l ^ 2 * g ^ 2) := by
    rw [hell, div_mul_cancel₀ _ (pow_ne_zero 2 hg)]
    ring1
  rw [hG]
  first | (field_simp; ring1) | (field_simp; done)

end CFT.NeckSelection
