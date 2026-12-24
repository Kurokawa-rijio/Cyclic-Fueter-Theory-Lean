/-
  鍵 K6（X.2）の仕上げ：首 −dt² + cos²(t/ℓ)dz² の上で、波・アイコナール・Hamilton–Jacobi・光線を一つにつなぐ。

  S = F(z − στ(t))（σ = ±1）、A = a(z − στ(t))、p_t = ∂_tS、p_z = ∂_zS（実際の偏微分）として
  * □(Ae^{ikS}) = e^{ikS}[−k²A·G + ik(2⟨dS, dA⟩ + A□S) + □A]（k の次数ごとの展開）
  * S, A はアイコナール G = 0、輸送方程式、□A = 0 をみたす
  * 光線は Hamilton の方程式 ẋ = ∂H/∂p（H の実際の偏微分）で p = dS を入れて定義する。その上で
    S は一定、ṗ = −∂H/∂x、線は光的で、測地線の方程式 ẍ^a = −Γ^a_bc ẋ^b ẋ^c をみたす。
    Γ は計量の成分の実際の偏微分から作る（`neckGam`）
  * どの F、どの波面 z − στ = u₀ にも、そのような光線がある（`ray_family`）
-/
import CFT.Quantum.NeckGeometricOptics

namespace CFT.NeckOptics -- X.2 の仕上げ

set_option maxHeartbeats 3000000

open Real Filter Topology CFT.DiagonalMetricCurvature

/-- 光的な座標の関数 f(z − στ(t))（定義） -/
noncomputable def Sw (f : ℝ → ℝ) (l σ t z : ℝ) : ℝ := f (z - σ * tau l t)

/-- ∂_t f(z − στ)（定義、実際の偏微分） -/
noncomputable def dT (f : ℝ → ℝ) (l σ t z : ℝ) : ℝ := deriv (fun s => Sw f l σ s z) t

/-- ∂_z f(z − στ)（定義、実際の偏微分） -/
noncomputable def dZ (f : ℝ → ℝ) (l σ t z : ℝ) : ℝ := deriv (fun y => Sw f l σ t y) z

/-- 実関数の □f = −(1/c)∂_t(c∂_tf) + f_zz/c²（定義、実際の偏微分） -/
noncomputable def boxR (l : ℝ) (f : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  -(1 / cos (t / l)) * deriv (fun s => cos (s / l) * deriv (fun r => f r z) s) t
    + 1 / cos (t / l) ^ 2 * deriv (deriv (f t)) z

/-- 補題（中）：2 階までの微分から □f の値 -/
theorem boxR_eq {l t z : ℝ} {f ft fz : ℝ → ℝ → ℝ} {ftt fzz : ℝ} (hc : cos (t / l) ≠ 0)
    (h1 : Jet2 (fun s => f s z) (fun s => ft s z) ftt t) (h2 : Jet2 (f t) (fz t) fzz z) :
    boxR l f t z = boxV l t (ft t z) ftt fzz := by
  have e1 : (fun s => cos (s / l) * deriv (fun r => f r z) s) =ᶠ[𝓝 t] fun s => cos (s / l) * ft s z := by
    filter_upwards [h1.ev] with s hs
    rw [hs.deriv]
  have e2 : deriv (f t) =ᶠ[𝓝 z] fz t := by
    filter_upwards [h2.ev] with y hy
    exact hy.deriv
  have d1 : HasDerivAt (fun s => cos (s / l) * ft s z)
      (-(sin (t / l) / l) * ft t z + cos (t / l) * ftt) t := (cos_deriv l t).mul h1.d2
  unfold boxR
  rw [e1.deriv_eq, d1.deriv, e2.deriv_eq, h2.d2.deriv]
  unfold boxV
  by_cases hl : l = 0
  · rw [hl]
    simp
  · field_simp
    ring1

/-- 補題（中）：f(z − στ) の偏微分の値 -/
theorem dT_dZ {l t : ℝ} (hl : l ≠ 0) (hc : 0 < cos (t / l)) (σ z : ℝ) {f f1 f2 : ℝ → ℝ}
    (h1 : ∀ u, HasDerivAt f (f1 u) u) (h2 : ∀ u, HasDerivAt f1 (f2 u) u) :
    dT f l σ t z = -(σ * f1 (z - σ * tau l t) / cos (t / l)) ∧ dZ f l σ t z = f1 (z - σ * tau l t) :=
  ⟨(wave_jet_t hl hc σ z h1 h2).ev.self_of_nhds.deriv, (wave_jet_z l σ t z h1 h2).ev.self_of_nhds.deriv⟩

/-- 定理（中）：S = F(z − στ)、A = a(z − στ) はアイコナール、輸送方程式、□A = 0 をみたす（□S = 0 も） -/
theorem wave_solves {l t z σ : ℝ} (hl : l ≠ 0) (hc : 0 < cos (t / l)) (hσ : σ ^ 2 = 1)
    {F F1 F2 a a1 a2 : ℝ → ℝ} (hF1 : ∀ u, HasDerivAt F (F1 u) u) (hF2 : ∀ u, HasDerivAt F1 (F2 u) u)
    (ha1 : ∀ u, HasDerivAt a (a1 u) u) (ha2 : ∀ u, HasDerivAt a1 (a2 u) u) :
    ip l t (dT F l σ t z) (dZ F l σ t z) (dT F l σ t z) (dZ F l σ t z) = 0 ∧
    2 * ip l t (dT F l σ t z) (dZ F l σ t z) (dT a l σ t z) (dZ a l σ t z)
      + Sw a l σ t z * boxR l (Sw F l σ) t z = 0 ∧
    boxR l (Sw a l σ) t z = 0 := by
  have hb : ∀ {f f1 f2 : ℝ → ℝ}, (∀ u, HasDerivAt f (f1 u) u) → (∀ u, HasDerivAt f1 (f2 u) u) →
      boxR l (Sw f l σ) t z = 0 := by
    intro f f1 f2 h1 h2
    have h := boxR_eq (f := Sw f l σ) (ft := fun s y => -(σ * f1 (y - σ * tau l s) / cos (s / l)))
      (fz := fun s y => f1 (y - σ * tau l s)) hc.ne' (wave_jet_t hl hc σ z h1 h2) (wave_jet_z l σ t z h1 h2)
    rw [h]
    exact wave_box hl hc hσ _ _
  obtain ⟨e1, e2⟩ := dT_dZ hl hc σ z hF1 hF2
  obtain ⟨e3, e4⟩ := dT_dZ hl hc σ z ha1 ha2
  refine ⟨?_, ?_, hb ha1 ha2⟩
  · rw [e1, e2]
    exact wave_null hc hσ _ _
  · rw [e1, e2, e3, e4, wave_null hc hσ, hb hF1 hF2, mul_zero, mul_zero, add_zero]

/-! ### 計量から作る接続と、Hamilton の方程式で定義した光線 -/

/-- 計量の成分 g_tt = −1（定義） -/
def gE (_ _ : ℝ) : ℝ := -1

/-- 計量の成分 g_zz = cos²(t/ℓ)（定義） -/
noncomputable def gG (l t _z : ℝ) : ℝ := cos (t / l) ^ 2

/-- 首の Christoffel 記号 Γ^a_bc（定義）：計量の成分の実際の偏微分から作る。2 階微分の欄は Γ に入らない -/
noncomputable def neckGam (l t z : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  (jet2 (gE t z) (gG l t z) (deriv (fun s => gE s z) t) (deriv (fun y => gE t y) z)
    (deriv (fun s => gG l s z) t) (deriv (fun y => gG l t y) z)
    (deriv (deriv fun s => gE s z) t) (deriv (fun y => deriv (fun s => gE s y) t) z)
    (deriv (deriv fun y => gE t y) z)
    (deriv (deriv fun s => gG l s z) t) (deriv (fun y => deriv (fun s => gG l s y) t) z)
    (deriv (deriv fun y => gG l t y) z)).chr2

/-- 計算（中）：Γ の表。Γ^t_zz = −sin·cos/ℓ、Γ^z_tz = Γ^z_zt = −sin/(ℓcos)、ほかは 0 -/
theorem neckGam_val {l t : ℝ} (hc : cos (t / l) ≠ 0) (z : ℝ) :
    neckGam l t z = ![![![0, 0], ![0, -(sin (t / l) * cos (t / l) / l)]],
      ![![0, -(sin (t / l) / (l * cos (t / l)))], ![-(sin (t / l) / (l * cos (t / l))), 0]]] := by
  have hG : HasDerivAt (fun s => gG l s z) (2 * cos (t / l) * -(sin (t / l) / l)) t := by
    have h := (cos_deriv l t).mul (cos_deriv l t)
    have hf : (fun s => gG l s z) = fun s => cos (s / l) * cos (s / l) := by
      funext s
      exact pow_two _
    rw [hf]
    refine h.congr_deriv ?_
    ring1
  have h1 : deriv (fun s => gE s z) t = 0 := deriv_const t (-1 : ℝ)
  have h2 : deriv (fun y => gE t y) z = 0 := deriv_const z (-1 : ℝ)
  have h3 : deriv (fun y => gG l t y) z = 0 := deriv_const z (cos (t / l) ^ 2)
  have hE0 : gE t z ≠ 0 := by
    show (-1 : ℝ) ≠ 0
    norm_num
  have hG0 : gG l t z ≠ 0 := pow_ne_zero 2 hc
  have e1 : -(2 * cos (t / l) * -(sin (t / l) / l)) / (2 * gE t z) = -(sin (t / l) * cos (t / l) / l) := by
    show -(2 * cos (t / l) * -(sin (t / l) / l)) / (2 * (-1 : ℝ)) = _
    ring1
  have e2 : 2 * cos (t / l) * -(sin (t / l) / l) / (2 * gG l t z) = -(sin (t / l) / (l * cos (t / l))) := by
    show 2 * cos (t / l) * -(sin (t / l) / l) / (2 * cos (t / l) ^ 2) = _
    by_cases hl : l = 0
    · rw [hl]
      simp
    · field_simp
      ring1
  unfold neckGam
  rw [chr2_jet2 _ _ _ _ _ _ _ _ _ _ _ _ hE0 hG0, h1, h2, h3, hG.deriv]
  unfold gamma2
  rw [e1, e2, neg_zero, zero_div, zero_div]

/-- 光線（定義）：開集合 U の上で、点 (T, Z) での運動量を p = dS（S = F(z − στ) の実際の偏微分）として
    Hamilton の方程式の前半 Ṫ = ∂H/∂p_t、Ż = ∂H/∂p_z をみたす線。cos(T/ℓ) > 0 の範囲を動く -/
def IsRay (l σ : ℝ) (F T Z : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ y ∈ U, 0 < cos (T y / l)
    ∧ HasDerivAt T (deriv (fun p => ham l (T y) p (dZ F l σ (T y) (Z y))) (dT F l σ (T y) (Z y))) y
    ∧ HasDerivAt Z (deriv (fun p => ham l (T y) (dT F l σ (T y) (Z y)) p) (dZ F l σ (T y) (Z y))) y

/-- 定理（中）：光線の速度の値 -/
theorem ray_velocity {l σ : ℝ} (hl : l ≠ 0) {F F1 F2 : ℝ → ℝ} (hF1 : ∀ u, HasDerivAt F (F1 u) u)
    (hF2 : ∀ u, HasDerivAt F1 (F2 u) u) {T Z : ℝ → ℝ} {y : ℝ} (hc : 0 < cos (T y / l)) :
    deriv (fun p => ham l (T y) p (dZ F l σ (T y) (Z y))) (dT F l σ (T y) (Z y))
      = σ * F1 (Z y - σ * tau l (T y)) / cos (T y / l) ∧
    deriv (fun p => ham l (T y) (dT F l σ (T y) (Z y)) p) (dZ F l σ (T y) (Z y))
      = F1 (Z y - σ * tau l (T y)) / cos (T y / l) ^ 2 := by
  obtain ⟨e1, e2⟩ := dT_dZ hl hc σ (Z y) hF1 hF2
  constructor
  · rw [(ham_partials hc.ne' _ _).1.deriv, e1, neg_neg]
  · rw [(ham_partials hc.ne' _ _).2.1.deriv, e2]

/-- 光線の性質（定理・重）：(1) S は一定。(2) Hamilton の方程式の後半 ṗ_t = −∂H/∂t、ṗ_z = −∂H/∂z。
    (3) 線は光的 g_ab ẋ^a ẋ^b = 0。(4) 測地線の方程式 ẍ^a = −Σ Γ^a_bc ẋ^b ẋ^c -/
theorem ray_laws {l σ : ℝ} (hl : l ≠ 0) (hσ : σ ^ 2 = 1) {F F1 F2 : ℝ → ℝ}
    (hF1 : ∀ u, HasDerivAt F (F1 u) u) (hF2 : ∀ u, HasDerivAt F1 (F2 u) u) {T Z : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h : IsRay l σ F T Z U) {y : ℝ} (hy : y ∈ U) :
    HasDerivAt (fun w => Sw F l σ (T w) (Z w)) 0 y ∧
    HasDerivAt (fun w => dT F l σ (T w) (Z w))
      (-deriv (fun s => ham l s (dT F l σ (T y) (Z y)) (dZ F l σ (T y) (Z y))) (T y)) y ∧
    HasDerivAt (fun w => dZ F l σ (T w) (Z w))
      (-deriv (fun _ : ℝ => ham l (T y) (dT F l σ (T y) (Z y)) (dZ F l σ (T y) (Z y))) (Z y)) y ∧
    gE (T y) (Z y) * deriv T y ^ 2 + gG l (T y) (Z y) * deriv Z y ^ 2 = 0 ∧
    HasDerivAt (deriv T)
      (-∑ b, ∑ c, neckGam l (T y) (Z y) 0 b c * ![deriv T y, deriv Z y] b * ![deriv T y, deriv Z y] c) y ∧
    HasDerivAt (deriv Z)
      (-∑ b, ∑ c, neckGam l (T y) (Z y) 1 b c * ![deriv T y, deriv Z y] b * ![deriv T y, deriv Z y] c) y := by
  have hT : ∀ w ∈ U, HasDerivAt T (σ * F1 (Z w - σ * tau l (T w)) / cos (T w / l)) w := by
    intro w hw
    obtain ⟨hc, h1, _⟩ := h w hw
    rwa [(ray_velocity hl hF1 hF2 hc).1] at h1
  have hZ : ∀ w ∈ U, HasDerivAt Z (F1 (Z w - σ * tau l (T w)) / cos (T w / l) ^ 2) w := by
    intro w hw
    obtain ⟨hc, _, h2⟩ := h w hw
    rwa [(ray_velocity hl hF1 hF2 hc).2] at h2
  have hev : ∀ᶠ w in 𝓝 y, w ∈ U := hU.mem_nhds hy
  have hc := (h y hy).1
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rays hl hσ hF2 hc (hT y hy) (hZ y hy)
  obtain ⟨e1, e2⟩ := dT_dZ hl hc σ (Z y) hF1 hF2
  have g1 : (fun w => dT F l σ (T w) (Z w)) =ᶠ[𝓝 y] fun w => -(σ * F1 (Z w - σ * tau l (T w)) / cos (T w / l)) :=
    hev.mono fun w hw => (dT_dZ hl (h w hw).1 σ (Z w) hF1 hF2).1
  have g2 : (fun w => dZ F l σ (T w) (Z w)) =ᶠ[𝓝 y] fun w => F1 (Z w - σ * tau l (T w)) :=
    hev.mono fun w hw => (dT_dZ hl (h w hw).1 σ (Z w) hF1 hF2).2
  have g3 : deriv T =ᶠ[𝓝 y] fun w => σ * F1 (Z w - σ * tau l (T w)) / cos (T w / l) :=
    hev.mono fun w hw => (hT w hw).deriv
  have g4 : deriv Z =ᶠ[𝓝 y] fun w => F1 (Z w - σ * tau l (T w)) / cos (T w / l) ^ 2 :=
    hev.mono fun w hw => (hZ w hw).deriv
  refine ⟨((hF1 _).comp y r1).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_, ?_⟩
  · refine (r3.congr_of_eventuallyEq g1).congr_deriv ?_
    rw [(ham_partials hc.ne' _ _).2.2.deriv, e2]
  · refine (r2.congr_of_eventuallyEq g2).congr_deriv ?_
    rw [deriv_const, neg_zero]
  · rw [(hT y hy).deriv, (hZ y hy).deriv]
    show (-1 : ℝ) * _ + cos (T y / l) ^ 2 * _ = 0
    linear_combination r4
  · refine (r5.congr_of_eventuallyEq g3).congr_deriv ?_
    rw [neckGam_val hc.ne', (hT y hy).deriv, (hZ y hy).deriv]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring1
  · refine (r6.congr_of_eventuallyEq g4).congr_deriv ?_
    rw [neckGam_val hc.ne', (hT y hy).deriv, (hZ y hy).deriv]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring1

/-- 光線の存在（定理・中）：どの F と波面 z − στ = u₀ にも、0 を含む開集合の上の光線があり、その波面の上を動く。
    P = F′(u₀) として T = ℓ arcsin(σPx/ℓ)、Z = u₀ + στ(T)。仮定：ℓ > 0、σ² = 1 -/
theorem ray_family {l σ : ℝ} (hl : 0 < l) (hσ : σ ^ 2 = 1) {F F1 F2 : ℝ → ℝ}
    (hF1 : ∀ u, HasDerivAt F (F1 u) u) (hF2 : ∀ u, HasDerivAt F1 (F2 u) u) (u0 : ℝ) :
    ∃ (T Z : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ (0 : ℝ) ∈ U ∧ IsRay l σ F T Z U ∧ T 0 = 0
      ∧ (∀ y, Z y - σ * tau l (T y) = u0) ∧ HasDerivAt T (σ * F1 u0) 0 := by
  have hu : ∀ y, (u0 + σ * tau l (l * arcsin (σ * F1 u0 * y / l))) - σ * tau l (l * arcsin (σ * F1 u0 * y / l)) = u0 :=
    fun y => add_sub_cancel_right _ _
  have h00 : l * arcsin (σ * F1 u0 * 0 / l) = 0 := by rw [mul_zero, zero_div, arcsin_zero, mul_zero]
  have hm : |σ * F1 u0 * 0 / l| < 1 := by
    rw [mul_zero, zero_div, abs_zero]
    exact one_pos
  refine ⟨fun y => l * arcsin (σ * F1 u0 * y / l), fun y => u0 + σ * tau l (l * arcsin (σ * F1 u0 * y / l)),
    {y | |σ * F1 u0 * y / l| < 1}, ?_, hm, ?_, h00, hu, ?_⟩
  · exact isOpen_lt (((continuous_const.mul continuous_id).div_const l).abs) continuous_const
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := ray_exists (u0 := u0) hl hσ hy
    have hv := ray_velocity (σ := σ) hl.ne' hF1 hF2 (T := fun y => l * arcsin (σ * F1 u0 * y / l))
      (Z := fun y => u0 + σ * tau l (l * arcsin (σ * F1 u0 * y / l))) (y := y) h1
    refine ⟨h1, h2.congr_deriv ?_, h3.congr_deriv ?_⟩
    · rw [hv.1]
      beta_reduce
      rw [hu]
    · rw [hv.2]
      beta_reduce
      rw [hu]
  · obtain ⟨_, h2, _⟩ := ray_exists (u0 := u0) hl hσ hm
    refine h2.congr_deriv ?_
    rw [h00, zero_div, cos_zero, div_one]

/-- X.2 の見出し（組立て定理・重）：幾何光学 = Hamilton–Jacobi = WKB（首の波面）。ℓ > 0、cos(t/ℓ) > 0。
    (1) k の次数ごとの展開。(2) A ≠ 0 なら、すべての k で □(Ae^{ikS}) = 0 ⇔ アイコナール・輸送方程式・□A = 0。
    (3) アイコナール ⇔ 質量ゼロの HJ 方程式 H(x, dS) = 0。
    (4) S = F(z − στ)、A = a(z − στ)（σ = ±1）は三つの方程式をみたし、Ae^{ikS} はどの k でも厳密な解。
    (5) p = dS で決まる光線の上で S は一定、Hamilton の方程式が成り立ち、線は光的な測地線。
    (6) どの波面の上にも光線がある。 -/
theorem x2_full {l : ℝ} (hl : 0 < l) :
    (∀ {A S At St Az Sz : ℝ → ℝ → ℝ} {Att Stt Azz Szz t z : ℝ}, 0 < cos (t / l) →
      Jet2 (fun s => A s z) (fun s => At s z) Att t → Jet2 (fun s => S s z) (fun s => St s z) Stt t →
      Jet2 (A t) (Az t) Azz z → Jet2 (S t) (Sz t) Szz z →
      (∀ k : ℝ, boxC l (fun s y => (A s y : ℂ) * Complex.exp (Complex.I * k * S s y)) t z
        = Complex.exp (Complex.I * k * S t z)
          * (((-(k ^ 2 * A t z * ip l t (St t z) (Sz t z) (St t z) (Sz t z)) + boxV l t (At t z) Att Azz : ℝ) : ℂ)
            + ((k * (2 * ip l t (St t z) (Sz t z) (At t z) (Az t z)
                + A t z * boxV l t (St t z) Stt Szz) : ℝ) : ℂ) * Complex.I))
      ∧ boxR l A t z = boxV l t (At t z) Att Azz ∧ boxR l S t z = boxV l t (St t z) Stt Szz
      ∧ (A t z ≠ 0 →
        ((∀ k : ℝ, boxC l (fun s y => (A s y : ℂ) * Complex.exp (Complex.I * k * S s y)) t z = 0) ↔
          ip l t (St t z) (Sz t z) (St t z) (Sz t z) = 0 ∧
          2 * ip l t (St t z) (Sz t z) (At t z) (Az t z) + A t z * boxV l t (St t z) Stt Szz = 0 ∧
          boxV l t (At t z) Att Azz = 0)))
    ∧ (∀ t St Sz, 0 < cos (t / l) → (ip l t St Sz St Sz = 0 ↔ ham l t St Sz = 0) ∧
      (ham l t St Sz = 0 ↔ St = Sz / cos (t / l) ∨ St = -(Sz / cos (t / l))))
    ∧ (∀ {σ : ℝ}, σ ^ 2 = 1 → ∀ {F F1 F2 : ℝ → ℝ},
      (∀ u, HasDerivAt F (F1 u) u) → (∀ u, HasDerivAt F1 (F2 u) u) →
      (∀ {a a1 a2 : ℝ → ℝ}, (∀ u, HasDerivAt a (a1 u) u) → (∀ u, HasDerivAt a1 (a2 u) u) →
        ∀ {t z : ℝ}, 0 < cos (t / l) →
        ip l t (dT F l σ t z) (dZ F l σ t z) (dT F l σ t z) (dZ F l σ t z) = 0 ∧
        2 * ip l t (dT F l σ t z) (dZ F l σ t z) (dT a l σ t z) (dZ a l σ t z)
          + Sw a l σ t z * boxR l (Sw F l σ) t z = 0 ∧
        boxR l (Sw a l σ) t z = 0 ∧
        ∀ k : ℝ, boxC l (fun s y => (Sw a l σ s y : ℂ) * Complex.exp (Complex.I * k * Sw F l σ s y)) t z = 0)
      ∧ (∀ {T Z : ℝ → ℝ} {U : Set ℝ}, IsOpen U → IsRay l σ F T Z U → ∀ y ∈ U,
        HasDerivAt (fun w => Sw F l σ (T w) (Z w)) 0 y ∧
        HasDerivAt (fun w => dT F l σ (T w) (Z w))
          (-deriv (fun s => ham l s (dT F l σ (T y) (Z y)) (dZ F l σ (T y) (Z y))) (T y)) y ∧
        HasDerivAt (fun w => dZ F l σ (T w) (Z w))
          (-deriv (fun _ : ℝ => ham l (T y) (dT F l σ (T y) (Z y)) (dZ F l σ (T y) (Z y))) (Z y)) y ∧
        gE (T y) (Z y) * deriv T y ^ 2 + gG l (T y) (Z y) * deriv Z y ^ 2 = 0 ∧
        HasDerivAt (deriv T)
          (-∑ b, ∑ c, neckGam l (T y) (Z y) 0 b c * ![deriv T y, deriv Z y] b * ![deriv T y, deriv Z y] c) y ∧
        HasDerivAt (deriv Z)
          (-∑ b, ∑ c, neckGam l (T y) (Z y) 1 b c * ![deriv T y, deriv Z y] b * ![deriv T y, deriv Z y] c) y)
      ∧ (∀ u0 : ℝ, ∃ (T Z : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ (0 : ℝ) ∈ U ∧ IsRay l σ F T Z U ∧ T 0 = 0
        ∧ (∀ y, Z y - σ * tau l (T y) = u0) ∧ HasDerivAt T (σ * F1 u0) 0)) := by
  refine ⟨?_, fun _ St Sz hc => eikonal_iff_hj hc.ne' St Sz, ?_⟩
  · intro A S At St Az Sz Att Stt Azz Szz t z hc h1 h2 h3 h4
    exact ⟨fun k => wkb_expansion l k hc.ne' h1 h2 h3 h4, boxR_eq hc.ne' h1 h3, boxR_eq hc.ne' h2 h4,
      fun hA => wkb_iff l hc.ne' h1 h2 h3 h4 hA⟩
  · intro σ hσ F F1 F2 hF1 hF2
    refine ⟨?_, ?_, fun u0 => ray_family hl hσ hF1 hF2 u0⟩
    · intro a a1 a2 ha1 ha2 t z hc
      obtain ⟨h1, h2, h3⟩ := wave_solves (z := z) hl.ne' hc hσ hF1 hF2 ha1 ha2
      exact ⟨h1, h2, h3, fun k => exact_waves hl.ne' hc hσ hF1 hF2 ha1 ha2 k⟩
    · intro T Z U hU h y hy
      exact ray_laws hl.ne' hσ hF1 hF2 hU h hy

end CFT.NeckOptics
