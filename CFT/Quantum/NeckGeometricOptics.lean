/-
  鍵 K6（X.2）：首 −dt² + cos²(t/ℓ)dz² の上の波、アイコナール方程式、質量ゼロの Hamilton–Jacobi 方程式。

  * 波動の作用素 □ψ = −(1/c)∂_t(c∂_tψ) + ψ_zz/c²（c = cos(t/ℓ) = √(−g)）に ψ = Ae^{ikS} を入れると
      □ψ = e^{ikS}[−k²A·G + ik(2⟨dS, dA⟩ + A□S) + □A]、G = −S_t² + S_z²/c²。
    A ≠ 0 なら、すべての k で □ψ = 0 ⇔ アイコナール G = 0、輸送方程式、□A = 0。
  * τ′ = 1/c となる τ をとると、S = F(z − στ)、A = a(z − στ)（σ = ±1）は三つともみたす。
    だから首の上では Ae^{ikS} は近似でなく、どの k でも厳密な解。
  * G = 0 は、質量ゼロの粒子の H = ½(−p_t² + p_z²/c²) に p = dS を入れた式 H = 0 と同じ。
    dS に沿う線（光線）の上で S は一定、p = dS は Hamilton の方程式をみたし、線は光的な測地線になる。
-/
import CFT.Geometry.DiagonalMetricCurvature
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace CFT.NeckOptics -- X.2

set_option maxHeartbeats 3000000

open Real Filter Topology

/-- 点 x での 2 階までの微分（定義）：x の近くで f′ = f1、x で f1′ = f2 -/
structure Jet2 (f f1 : ℝ → ℝ) (f2 x : ℝ) : Prop where
  ev : ∀ᶠ y in 𝓝 x, HasDerivAt f (f1 y) y
  d2 : HasDerivAt f1 f2 x

/-- 平面波の形 a·e^{iks}（1 変数、定義） -/
noncomputable def pw (k : ℝ) (a s : ℝ → ℝ) (y : ℝ) : ℂ :=
  (a y : ℂ) * Complex.exp (Complex.I * k * s y)

/-- 計算（中）：(ae^{iks})′ = (a′ + ik a s′)e^{iks} -/
theorem pw_deriv (k : ℝ) {a s : ℝ → ℝ} {a1 s1 y : ℝ} (ha : HasDerivAt a a1 y)
    (hs : HasDerivAt s s1 y) :
    HasDerivAt (pw k a s) (((a1 : ℂ) + Complex.I * k * a y * s1)
      * Complex.exp (Complex.I * k * s y)) y := by
  refine (ha.ofReal_comp.mul ((hs.ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp)).congr_deriv ?_
  ring1

/-- 計算（中）：(ae^{iks})″ = (a″ + ik(2a′s′ + a s″) + (ik)² a s′²)e^{iks} -/
theorem pw_deriv2 (k : ℝ) {a a1 s s1 : ℝ → ℝ} {a2 s2 y : ℝ} (ha : Jet2 a a1 a2 y)
    (hs : Jet2 s s1 s2 y) :
    HasDerivAt (deriv (pw k a s)) (((a2 : ℂ) + Complex.I * k * (2 * a1 y * s1 y + a y * s2)
      + (Complex.I * k) ^ 2 * a y * s1 y ^ 2) * Complex.exp (Complex.I * k * s y)) y := by
  have hev : deriv (pw k a s) =ᶠ[𝓝 y] fun x => ((a1 x : ℂ) + Complex.I * k * a x * s1 x)
      * Complex.exp (Complex.I * k * s x) := by
    filter_upwards [ha.ev, hs.ev] with x h1 h2
    exact (pw_deriv k h1 h2).deriv
  have h0 := ha.ev.self_of_nhds
  have h0' := hs.ev.self_of_nhds
  have h1 := (ha.d2.ofReal_comp.add (((h0.ofReal_comp.const_mul (Complex.I * (k : ℂ)))).mul
    hs.d2.ofReal_comp)).mul ((h0'.ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq hev
  ring1

/-- 首の波動の作用素 □ψ = −(1/c)∂_t(c∂_tψ) + ψ_zz/c²、c = cos(t/ℓ)（定義） -/
noncomputable def boxC (l : ℝ) (ψ : ℝ → ℝ → ℂ) (t z : ℝ) : ℂ :=
  -(1 / (cos (t / l) : ℂ)) * deriv (fun s => ((cos (s / l) : ℝ) : ℂ) * deriv (fun r => ψ r z) s) t
    + 1 / ((cos (t / l) : ℝ) : ℂ) ^ 2 * deriv (deriv (ψ t)) z

/-- 実関数の □ の値（定義）：−f_tt + (sin/(ℓ cos))f_t + f_zz/cos² -/
noncomputable def boxV (l t ft ftt fzz : ℝ) : ℝ :=
  -ftt + sin (t / l) / (l * cos (t / l)) * ft + fzz / cos (t / l) ^ 2

/-- 余接ベクトルの内積 g^{ij}p_i q_j = −p_t q_t + p_z q_z/cos²（定義） -/
noncomputable def ip (l t pt pz qt qz : ℝ) : ℝ := -(pt * qt) + pz * qz / cos (t / l) ^ 2

/-- 補題（軽）：cos(t/ℓ) の微分 -/
theorem cos_deriv (l t : ℝ) : HasDerivAt (fun s => cos (s / l)) (-(sin (t / l) / l)) t := by
  refine (((hasDerivAt_id' t).div_const l).cos).congr_deriv ?_
  ring1

/-- WKB の展開（定理・重）：□(Ae^{ikS}) = e^{ikS}[(−k²A·G + □A) + i k(2⟨dS, dA⟩ + A□S)]。
    仮定：cos(t/ℓ) ≠ 0、A, S は t, z のそれぞれの向きに 2 回微分できる -/
theorem wkb_expansion (l k : ℝ) {A S At St Az Sz : ℝ → ℝ → ℝ} {Att Stt Azz Szz t z : ℝ}
    (hc : cos (t / l) ≠ 0)
    (hAt : Jet2 (fun s => A s z) (fun s => At s z) Att t)
    (hSt : Jet2 (fun s => S s z) (fun s => St s z) Stt t)
    (hAz : Jet2 (A t) (Az t) Azz z) (hSz : Jet2 (S t) (Sz t) Szz z) :
    boxC l (fun s y => (A s y : ℂ) * Complex.exp (Complex.I * k * S s y)) t z
      = Complex.exp (Complex.I * k * S t z)
        * (((-(k ^ 2 * A t z * ip l t (St t z) (Sz t z) (St t z) (Sz t z))
              + boxV l t (At t z) Att Azz : ℝ) : ℂ)
          + ((k * (2 * ip l t (St t z) (Sz t z) (At t z) (Az t z)
              + A t z * boxV l t (St t z) Stt Szz) : ℝ) : ℂ) * Complex.I) := by
  have hcC : ((cos (t / l) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have h1 := pw_deriv k hAt.ev.self_of_nhds hSt.ev.self_of_nhds
  have h2 := pw_deriv2 k hAt hSt
  have h3 := pw_deriv2 k hAz hSz
  have h4 := (cos_deriv l t).ofReal_comp.mul h2
  have e1 : deriv (fun s => ((cos (s / l) : ℝ) : ℂ)
      * deriv (fun r => (A r z : ℂ) * Complex.exp (Complex.I * k * S r z)) s) t = _ := h4.deriv
  have e2 : deriv (deriv (fun y => (A t y : ℂ) * Complex.exp (Complex.I * k * S t y))) z = _ := h3.deriv
  have e3 : deriv (pw k (fun s => A s z) (fun s => S s z)) t = _ := h1.deriv
  unfold boxC
  rw [e1, e2, e3]
  unfold boxV ip
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcc : (Complex.cos ((t : ℂ) / l)) * (Complex.cos ((t : ℂ) / l))⁻¹ = 1 := by
    have h : Complex.cos ((t : ℂ) / l) ≠ 0 := by
      have := hcC
      push_cast at this
      exact this
    exact mul_inv_cancel₀ h
  generalize Complex.cos ((t : ℂ) / l) = c at hcc ⊢
  generalize Complex.sin ((t : ℂ) / l) = σ
  generalize Complex.exp (Complex.I * k * S t z) = E
  simp only [div_eq_mul_inv, mul_inv, one_mul, inv_pow]
  linear_combination
    (-(((Att : ℂ) + Complex.I * k * (2 * At t z * St t z + A t z * Stt)
        + (Complex.I * k) ^ 2 * A t z * St t z ^ 2) * E)) * hcc
      + (E * k ^ 2 * A t z * (-(St t z : ℂ) ^ 2 + (Sz t z : ℂ) ^ 2 * c⁻¹ ^ 2)) * hI

/-- WKB の判定（定理・中）：A(t, z) ≠ 0 のとき、すべての k で □(Ae^{ikS}) = 0
    ⇔ アイコナール G = 0、輸送方程式 2⟨dS, dA⟩ + A□S = 0、□A = 0 -/
theorem wkb_iff (l : ℝ) {A S At St Az Sz : ℝ → ℝ → ℝ} {Att Stt Azz Szz t z : ℝ}
    (hc : cos (t / l) ≠ 0)
    (hAt : Jet2 (fun s => A s z) (fun s => At s z) Att t)
    (hSt : Jet2 (fun s => S s z) (fun s => St s z) Stt t)
    (hAz : Jet2 (A t) (Az t) Azz z) (hSz : Jet2 (S t) (Sz t) Szz z) (hA : A t z ≠ 0) :
    (∀ k : ℝ, boxC l (fun s y => (A s y : ℂ) * Complex.exp (Complex.I * k * S s y)) t z = 0) ↔
      ip l t (St t z) (Sz t z) (St t z) (Sz t z) = 0 ∧
      2 * ip l t (St t z) (Sz t z) (At t z) (Az t z) + A t z * boxV l t (St t z) Stt Szz = 0 ∧
      boxV l t (At t z) Att Azz = 0 := by
  have key : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I = 0 ↔ x = 0 ∧ y = 0 := by
    intro x y
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Complex.ofReal_zero, zero_mul, add_zero]
  have hk : ∀ k : ℝ, boxC l (fun s y => (A s y : ℂ) * Complex.exp (Complex.I * k * S s y)) t z = 0 ↔
      -(k ^ 2 * A t z * ip l t (St t z) (Sz t z) (St t z) (Sz t z)) + boxV l t (At t z) Att Azz = 0 ∧
      k * (2 * ip l t (St t z) (Sz t z) (At t z) (Az t z) + A t z * boxV l t (St t z) Stt Szz) = 0 := by
    intro k
    rw [wkb_expansion l k hc hAt hSt hAz hSz, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), key]
  simp only [hk]
  constructor
  · intro h
    have h0 := (h 0).1
    obtain ⟨h1, h2⟩ := h 1
    have hB : boxV l t (At t z) Att Azz = 0 := by linear_combination h0
    refine ⟨(mul_eq_zero.1 (show A t z * ip l t (St t z) (Sz t z) (St t z) (Sz t z) = 0 by
      linear_combination hB - h1)).resolve_left hA, ?_, hB⟩
    linear_combination h2
  · rintro ⟨h1, h2, h3⟩ k
    rw [h1, h2, h3]
    constructor <;> ring1

/-! ### 光的な座標と厳密な解 -/

/-- τ(t) = (ℓ/2)(log(1 + sin(t/ℓ)) − log(1 − sin(t/ℓ)))（定義） -/
noncomputable def tau (l t : ℝ) : ℝ := l / 2 * (log (1 + sin (t / l)) - log (1 - sin (t / l)))

/-- 計算（中）：τ′ = 1/cos(t/ℓ)。仮定：ℓ ≠ 0、cos(t/ℓ) > 0 -/
theorem tau_deriv {l t : ℝ} (hl : l ≠ 0) (hc : 0 < cos (t / l)) :
    HasDerivAt (tau l) (1 / cos (t / l)) t := by
  have hsc := sin_sq_add_cos_sq (t / l)
  have hs : sin (t / l) ^ 2 < 1 := by have := pow_pos hc 2; linarith
  have hab := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hs)
  have h1 : 0 < 1 + sin (t / l) := by linarith [hab.1]
  have h2 : 0 < 1 - sin (t / l) := by linarith [hab.2]
  have hd : HasDerivAt (fun s => sin (s / l)) (cos (t / l) * (1 / l)) t :=
    ((hasDerivAt_id' t).div_const l).sin
  refine (((hd.const_add 1).log h1.ne').sub ((hd.const_sub 1).log h2.ne')).const_mul (l / 2)
    |>.congr_deriv ?_
  have hc' := hc.ne'
  have h1' := h1.ne'
  have h2' := h2.ne'
  generalize sin (t / l) = s at *
  generalize cos (t / l) = c at *
  have e : c * (1 / l) / (1 + s) - -(c * (1 / l)) / (1 - s) = 2 / l * (1 / c) := by
    rw [div_sub_div _ _ h1' h2', div_eq_iff (mul_ne_zero h1' h2')]
    have e2 : (1 + s) * (1 - s) = c ^ 2 := by linear_combination -hsc
    rw [e2]
    field_simp
    ring1
  rw [e]
  field_simp

/-- 補題（軽）：cos(t/ℓ) > 0 は近くでも成り立つ -/
theorem cos_pos_near {l t : ℝ} (hc : 0 < cos (t / l)) : ∀ᶠ s in 𝓝 t, 0 < cos (s / l) :=
  (cos_deriv l t).continuousAt.eventually (lt_mem_nhds hc)

/-- 補題（中）：f(z − στ(t)) の t についての微分。f_t = −σf′/c、f_tt = σ²f″/c² − σf′ sin/(ℓc²) -/
theorem wave_jet_t {l t : ℝ} (hl : l ≠ 0) (hc : 0 < cos (t / l)) (σ z : ℝ) {f f1 f2 : ℝ → ℝ}
    (h1 : ∀ u, HasDerivAt f (f1 u) u) (h2 : ∀ u, HasDerivAt f1 (f2 u) u) :
    Jet2 (fun s => f (z - σ * tau l s)) (fun s => -(σ * f1 (z - σ * tau l s) / cos (s / l)))
      (σ ^ 2 * f2 (z - σ * tau l t) / cos (t / l) ^ 2
        - σ * f1 (z - σ * tau l t) * sin (t / l) / (l * cos (t / l) ^ 2)) t := by
  have hu : ∀ s, 0 < cos (s / l) →
      HasDerivAt (fun s => z - σ * tau l s) (-(σ * (1 / cos (s / l)))) s := fun s hs =>
    ((tau_deriv hl hs).const_mul σ).const_sub z
  constructor
  · filter_upwards [cos_pos_near hc] with s hs
    refine ((h1 _).comp s (hu s hs)).congr_deriv ?_
    ring1
  · have h3 : HasDerivAt (fun s => f1 (z - σ * tau l s))
        (f2 (z - σ * tau l t) * -(σ * (1 / cos (t / l)))) t := (h2 _).comp t (hu t hc)
    refine (((h3.const_mul σ).div (cos_deriv l t) hc.ne').neg).congr_deriv ?_
    have hc' := hc.ne'
    field_simp
    ring1

/-- 補題（軽）：f(z − στ(t)) の z についての微分 -/
theorem wave_jet_z (l σ t z : ℝ) {f f1 f2 : ℝ → ℝ}
    (h1 : ∀ u, HasDerivAt f (f1 u) u) (h2 : ∀ u, HasDerivAt f1 (f2 u) u) :
    Jet2 (fun y => f (y - σ * tau l t)) (fun y => f1 (y - σ * tau l t)) (f2 (z - σ * tau l t)) z := by
  have hu : ∀ y, HasDerivAt (fun y : ℝ => y - σ * tau l t) 1 y := fun y =>
    (hasDerivAt_id' y).sub_const _
  exact ⟨Eventually.of_forall fun y => ((h1 _).comp y (hu y)).congr_deriv (mul_one _),
    ((h2 _).comp z (hu z)).congr_deriv (mul_one _)⟩

/-- 計算（中）：f(z − στ) は □f = 0（σ² = 1） -/
theorem wave_box {l t : ℝ} (hl : l ≠ 0) (hc : 0 < cos (t / l)) {σ : ℝ} (hσ : σ ^ 2 = 1) (p q : ℝ) :
    boxV l t (-(σ * p / cos (t / l)))
      (σ ^ 2 * q / cos (t / l) ^ 2 - σ * p * sin (t / l) / (l * cos (t / l) ^ 2)) q = 0 := by
  have hc' := hc.ne'
  unfold boxV
  rw [hσ]
  field_simp
  ring1

/-- 計算（中）：二つの波 f(z − στ), g(z − στ) では ⟨df, dg⟩ = 0（σ² = 1） -/
theorem wave_null {l t : ℝ} (hc : 0 < cos (t / l)) {σ : ℝ} (hσ : σ ^ 2 = 1) (p q : ℝ) :
    ip l t (-(σ * p / cos (t / l))) p (-(σ * q / cos (t / l))) q = 0 := by
  have hc' := hc.ne'
  unfold ip
  have e : -(σ * p / cos (t / l)) * -(σ * q / cos (t / l)) = σ ^ 2 * (p * q / cos (t / l) ^ 2) := by
    field_simp
    ring1
  rw [e, hσ]
  ring1

/-- 厳密な解（定理・重）：σ = ±1、F, a が 2 回微分できるとき、S = F(z − στ)、A = a(z − στ) は
    アイコナール・輸送方程式・□A = 0 をみたし、Ae^{ikS} はどの k でも □ψ = 0 の解。
    仮定：ℓ ≠ 0、cos(t/ℓ) > 0 -/
theorem exact_waves {l t z σ : ℝ} (hl : l ≠ 0) (hc : 0 < cos (t / l)) (hσ : σ ^ 2 = 1)
    {F F1 F2 a a1 a2 : ℝ → ℝ} (hF1 : ∀ u, HasDerivAt F (F1 u) u) (hF2 : ∀ u, HasDerivAt F1 (F2 u) u)
    (ha1 : ∀ u, HasDerivAt a (a1 u) u) (ha2 : ∀ u, HasDerivAt a1 (a2 u) u) (k : ℝ) :
    boxC l (fun s y => (a (y - σ * tau l s) : ℂ)
      * Complex.exp (Complex.I * k * F (y - σ * tau l s))) t z = 0 := by
  have h := wkb_expansion l k
    (A := fun s y => a (y - σ * tau l s)) (S := fun s y => F (y - σ * tau l s))
    (At := fun s y => -(σ * a1 (y - σ * tau l s) / cos (s / l)))
    (St := fun s y => -(σ * F1 (y - σ * tau l s) / cos (s / l)))
    (Az := fun s y => a1 (y - σ * tau l s)) (Sz := fun s y => F1 (y - σ * tau l s)) (z := z) hc.ne'
    (wave_jet_t hl hc σ z ha1 ha2) (wave_jet_t hl hc σ z hF1 hF2)
    (wave_jet_z l σ t z ha1 ha2) (wave_jet_z l σ t z hF1 hF2)
  rw [h, wave_box hl hc hσ, wave_box hl hc hσ, wave_null hc hσ, wave_null hc hσ]
  norm_num

/-! ### 質量ゼロの Hamilton–Jacobi 方程式と光線 -/

/-- 質量ゼロの粒子の Hamiltonian H = ½ g^{ij}p_i p_j（定義） -/
noncomputable def ham (l t pt pz : ℝ) : ℝ := ip l t pt pz pt pz / 2

/-- アイコナール = 質量ゼロの HJ（定理・軽）：G(dS) = 0 ⇔ H(x, dS) = 0 ⇔ S_t = S_z/c または S_t = −S_z/c。
    仮定：cos(t/ℓ) ≠ 0 -/
theorem eikonal_iff_hj {l t : ℝ} (hc : cos (t / l) ≠ 0) (St Sz : ℝ) :
    (ip l t St Sz St Sz = 0 ↔ ham l t St Sz = 0) ∧
    (ham l t St Sz = 0 ↔ St = Sz / cos (t / l) ∨ St = -(Sz / cos (t / l))) := by
  have e : ham l t St Sz = -((St - Sz / cos (t / l)) * (St + Sz / cos (t / l))) / 2 := by
    unfold ham ip
    field_simp
    ring1
  constructor
  · unfold ham
    constructor <;> intro h <;> linarith
  · rw [e]
    constructor
    · intro h
      have h2 : (St - Sz / cos (t / l)) * (St + Sz / cos (t / l)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> ring1

/-- H の偏微分（計算・中）：∂H/∂p_t = −p_t、∂H/∂p_z = p_z/c²、∂H/∂t = p_z² sin/(ℓc³)。
    仮定：cos(t/ℓ) ≠ 0 -/
theorem ham_partials {l t : ℝ} (hc : cos (t / l) ≠ 0) (pt pz : ℝ) :
    HasDerivAt (fun p => ham l t p pz) (-pt) pt ∧
    HasDerivAt (fun p => ham l t pt p) (pz / cos (t / l) ^ 2) pz ∧
    HasDerivAt (fun s => ham l s pt pz) (pz ^ 2 * sin (t / l) / (l * cos (t / l) ^ 3)) t := by
  unfold ham ip
  refine ⟨?_, ?_, ?_⟩
  · refine ((((hasDerivAt_id' pt).mul (hasDerivAt_id' pt)).neg.add_const _).div_const 2).congr_deriv ?_
    ring1
  · refine (((((hasDerivAt_id' pz).mul (hasDerivAt_id' pz)).div_const (cos (t / l) ^ 2)).const_add
      (-(pt * pt))).div_const 2).congr_deriv ?_
    ring1
  · have h1 := (cos_deriv l t).mul (cos_deriv l t)
    have hf : (fun s => (-(pt * pt) + pz * pz / cos (s / l) ^ 2) / 2)
        = fun s => (-(pt * pt) + pz * pz / (cos (s / l) * cos (s / l))) / 2 := by
      funext s; rw [pow_two]
    rw [hf]
    refine ((((hasDerivAt_const t (pz * pz)).div h1 (mul_ne_zero hc hc)).const_add
      (-(pt * pt))).div_const 2).congr_deriv ?_
    by_cases hl : l = 0
    · rw [hl]; simp
    · field_simp
      ring1

/-- 光線（定理・重）：S = F(z − στ)（σ = ±1）の dS に沿う線 ṫ = −S_t、ż = S_z/c² の上で
    (1) z − στ、したがって S は一定。(2) p = dS は Hamilton の方程式 ṗ_z = 0、ṗ_t = −∂H/∂t をみたす。
    (3) 線は光的：−ṫ² + c²ż² = 0。(4) 測地線の方程式 ẗ = (sin c/ℓ)ż²、z̈ = 2(sin/(ℓc))ṫż をみたす。
    仮定：ℓ ≠ 0、線の上の点で cos > 0 -/
theorem rays {l σ : ℝ} (hl : l ≠ 0) (hσ : σ ^ 2 = 1) {F1 F2 : ℝ → ℝ}
    (hF2 : ∀ u, HasDerivAt F1 (F2 u) u) {T Z : ℝ → ℝ} {x : ℝ} (hc : 0 < cos (T x / l))
    (hT : HasDerivAt T (σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l)) x)
    (hZ : HasDerivAt Z (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) x) :
    HasDerivAt (fun y => Z y - σ * tau l (T y)) 0 x ∧
    HasDerivAt (fun y => F1 (Z y - σ * tau l (T y))) 0 x ∧
    HasDerivAt (fun y => -(σ * F1 (Z y - σ * tau l (T y)) / cos (T y / l)))
      (-(F1 (Z x - σ * tau l (T x)) ^ 2 * sin (T x / l) / (l * cos (T x / l) ^ 3))) x ∧
    -(σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l)) ^ 2
      + cos (T x / l) ^ 2 * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) ^ 2 = 0 ∧
    HasDerivAt (fun y => σ * F1 (Z y - σ * tau l (T y)) / cos (T y / l))
      (sin (T x / l) * cos (T x / l) / l * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) ^ 2) x ∧
    HasDerivAt (fun y => F1 (Z y - σ * tau l (T y)) / cos (T y / l) ^ 2)
      (2 * (sin (T x / l) / (l * cos (T x / l)))
        * (σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l))
        * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2)) x := by
  have hc' := hc.ne'
  have h1 : HasDerivAt (fun y => Z y - σ * tau l (T y)) 0 x := by
    refine (hZ.sub (((tau_deriv hl hc).comp x hT).const_mul σ)).congr_deriv ?_
    have e : σ * (1 / cos (T x / l) * (σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l)))
        = σ ^ 2 * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) := by
      field_simp
      ring1
    rw [e, hσ, one_mul, sub_self]
  have h2 : HasDerivAt (fun y => F1 (Z y - σ * tau l (T y))) 0 x :=
    ((hF2 _).comp x h1).congr_deriv (mul_zero _)
  have h3 : HasDerivAt (fun y => cos (T y / l))
      (-(sin (T x / l) / l) * (σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l))) x :=
    (cos_deriv l (T x)).comp x hT
  have h4 := (h2.const_mul σ).div h3 hc'
  have h5 := h2.div (h3.mul h3) (mul_ne_zero hc' hc')
  have hf : (fun y => F1 (Z y - σ * tau l (T y)) / cos (T y / l) ^ 2)
      = fun y => F1 (Z y - σ * tau l (T y)) / (cos (T y / l) * cos (T y / l)) := by
    funext y; rw [pow_two]
  generalize hP : F1 (Z x - σ * tau l (T x)) = P at *
  refine ⟨h1, h2, h4.neg.congr_deriv ?_, ?_, h4.congr_deriv ?_, ?_⟩
  · generalize sin (T x / l) = s
    generalize cos (T x / l) = c at *
    field_simp
    linear_combination (P ^ 2 * s * (l * c ^ 3)) * hσ
  · generalize cos (T x / l) = c at *
    field_simp
    linear_combination (-(P ^ 2 * c ^ 4)) * hσ
  · generalize sin (T x / l) = s
    generalize cos (T x / l) = c at *
    field_simp
    linear_combination (P ^ 2 * s * (l * c ^ 4)) * hσ
  · rw [hf]
    refine h5.congr_deriv ?_
    generalize sin (T x / l) = s
    generalize cos (T x / l) = c at *
    field_simp
    ring1

/-- 光線の存在（定理・中）：p_z = P の光線は T = ℓ arcsin(σPx/ℓ)、Z = u₀ + στ(T)（|Px| < ℓ）。
    仮定：ℓ > 0、σ² = 1 -/
theorem ray_exists {l σ P u0 x : ℝ} (hl : 0 < l) (hσ : σ ^ 2 = 1) (hx : |σ * P * x / l| < 1) :
    0 < cos (l * arcsin (σ * P * x / l) / l) ∧
    HasDerivAt (fun y => l * arcsin (σ * P * y / l))
      (σ * P / cos (l * arcsin (σ * P * x / l) / l)) x ∧
    HasDerivAt (fun y => u0 + σ * tau l (l * arcsin (σ * P * y / l)))
      (P / cos (l * arcsin (σ * P * x / l) / l) ^ 2) x := by
  have hl' := hl.ne'
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have e : l * arcsin (σ * P * x / l) / l = arcsin (σ * P * x / l) := mul_div_cancel_left₀ _ hl'
  have hq : 0 < 1 - (σ * P * x / l) ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one _).2 hx
    linarith
  have hc : 0 < cos (l * arcsin (σ * P * x / l) / l) := by
    rw [e, cos_arcsin]; exact sqrt_pos.2 hq
  have hT : HasDerivAt (fun y => l * arcsin (σ * P * y / l))
      (σ * P / cos (l * arcsin (σ * P * x / l) / l)) x := by
    have h3 : HasDerivAt (fun y : ℝ => σ * P * y / l) (σ * P * 1 / l) x :=
      ((hasDerivAt_id' x).const_mul (σ * P)).div_const l
    have h4 := (hasDerivAt_arcsin h1.ne' h2.ne).comp x h3
    refine (h4.const_mul l).congr_deriv ?_
    rw [e, cos_arcsin]
    have hw := (sqrt_pos.2 hq).ne'
    generalize √(1 - (σ * P * x / l) ^ 2) = w at hw ⊢
    first
    | (field_simp; done)
    | (field_simp; ring1)
  have h5 : HasDerivAt (fun y => tau l (l * arcsin (σ * P * y / l)))
      (1 / cos (l * arcsin (σ * P * x / l) / l)
        * (σ * P / cos (l * arcsin (σ * P * x / l) / l))) x :=
    HasDerivAt.comp (h₂ := tau l) (h := fun y => l * arcsin (σ * P * y / l)) x (tau_deriv hl' hc) hT
  refine ⟨hc, hT, ((h5.const_mul σ).const_add u0).congr_deriv ?_⟩
  have e2 : σ * (1 / cos (l * arcsin (σ * P * x / l) / l)
      * (σ * P / cos (l * arcsin (σ * P * x / l) / l)))
      = σ ^ 2 * (P / cos (l * arcsin (σ * P * x / l) / l) ^ 2) := by
    have := hc.ne'
    field_simp
    ring1
  rw [e2, hσ, one_mul]

/-- X.2 の組立て（定理・重）：首 −dt² + cos²(t/ℓ)dz²（ℓ > 0、cos(t/ℓ) > 0）の上で
    (1) A ≠ 0 のとき、すべての k で □(Ae^{ikS}) = 0 ⇔ アイコナール・輸送方程式・□A = 0（WKB）。
    (2) アイコナール ⇔ 質量ゼロの HJ 方程式 H(x, dS) = 0 ⇔ S_t = ±S_z/c。
    (3) S = F(z − στ)、A = a(z − στ)（σ = ±1、τ′ = 1/c）では Ae^{ikS} が厳密な解。
    (4) その波面 S = 一定に沿う光線は、S を一定に保ち、Hamilton の方程式をみたす光的な測地線（幾何光学）。
    光線があることは `ray_exists` -/
theorem x2_headline {l : ℝ} (hl : 0 < l) :
    (∀ {A S At St Az Sz : ℝ → ℝ → ℝ} {Att Stt Azz Szz t z : ℝ}, 0 < cos (t / l) →
      Jet2 (fun s => A s z) (fun s => At s z) Att t → Jet2 (fun s => S s z) (fun s => St s z) Stt t →
      Jet2 (A t) (Az t) Azz z → Jet2 (S t) (Sz t) Szz z → A t z ≠ 0 →
      ((∀ k : ℝ, boxC l (fun s y => (A s y : ℂ) * Complex.exp (Complex.I * k * S s y)) t z = 0) ↔
        ip l t (St t z) (Sz t z) (St t z) (Sz t z) = 0 ∧
        2 * ip l t (St t z) (Sz t z) (At t z) (Az t z) + A t z * boxV l t (St t z) Stt Szz = 0 ∧
        boxV l t (At t z) Att Azz = 0)) ∧
    (∀ t St Sz, 0 < cos (t / l) → (ip l t St Sz St Sz = 0 ↔ ham l t St Sz = 0) ∧
      (ham l t St Sz = 0 ↔ St = Sz / cos (t / l) ∨ St = -(Sz / cos (t / l)))) ∧
    (∀ {t z σ : ℝ}, 0 < cos (t / l) → σ ^ 2 = 1 → ∀ {F F1 F2 a a1 a2 : ℝ → ℝ},
      (∀ u, HasDerivAt F (F1 u) u) → (∀ u, HasDerivAt F1 (F2 u) u) →
      (∀ u, HasDerivAt a (a1 u) u) → (∀ u, HasDerivAt a1 (a2 u) u) → ∀ k : ℝ,
      boxC l (fun s y => (a (y - σ * tau l s) : ℂ)
        * Complex.exp (Complex.I * k * F (y - σ * tau l s))) t z = 0) ∧
    (∀ {σ : ℝ}, σ ^ 2 = 1 → ∀ {F1 F2 : ℝ → ℝ}, (∀ u, HasDerivAt F1 (F2 u) u) →
      ∀ {T Z : ℝ → ℝ} {x : ℝ}, 0 < cos (T x / l) →
      HasDerivAt T (σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l)) x →
      HasDerivAt Z (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) x →
      HasDerivAt (fun y => Z y - σ * tau l (T y)) 0 x ∧
      HasDerivAt (fun y => F1 (Z y - σ * tau l (T y))) 0 x ∧
      HasDerivAt (fun y => -(σ * F1 (Z y - σ * tau l (T y)) / cos (T y / l)))
        (-(F1 (Z x - σ * tau l (T x)) ^ 2 * sin (T x / l) / (l * cos (T x / l) ^ 3))) x ∧
      -(σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l)) ^ 2
        + cos (T x / l) ^ 2 * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) ^ 2 = 0 ∧
      HasDerivAt (fun y => σ * F1 (Z y - σ * tau l (T y)) / cos (T y / l))
        (sin (T x / l) * cos (T x / l) / l * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2) ^ 2) x ∧
      HasDerivAt (fun y => F1 (Z y - σ * tau l (T y)) / cos (T y / l) ^ 2)
        (2 * (sin (T x / l) / (l * cos (T x / l)))
          * (σ * F1 (Z x - σ * tau l (T x)) / cos (T x / l))
          * (F1 (Z x - σ * tau l (T x)) / cos (T x / l) ^ 2)) x) :=
  ⟨fun hc h1 h2 h3 h4 hA => wkb_iff l hc.ne' h1 h2 h3 h4 hA, fun _ St Sz hc => eikonal_iff_hj hc.ne' St Sz,
    fun hc hσ => fun h1 h2 h3 h4 k => exact_waves hl.ne' hc hσ h1 h2 h3 h4 k,
    fun hσ => fun hF => fun hc hT hZ => rays hl.ne' hσ hF hc hT hZ⟩

end CFT.NeckOptics
