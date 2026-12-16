/-
  台帳項目の組立て定理。

  部品定理のあいだに推論の段がある場合に、その段を一つの定理として書く:
  仮定の解消（部品の結論が別の部品の仮定をみたす）、中間変数の消去、
  存在と一意性からの ∃!、等号の場合の同定、和へのスケーリングの合成。
  例外として、部品の対付け・連言の包装だけの定理も含む
  （energy_deriv_nonneg、twist_charge_unique_zero_mode、
  rn_first_law_smarr_extremal、os_backreaction_deriv_ne、
  ds2_bound_saturated）。これら自体は推論の段ではなく、台帳では
  完（連言）または部品完として数え、IV.4 の見出しは部品定理
  energy_deriv が述べる。各定理の仮定は部品定理の仮定の和集合であり、
  結論は台帳の見出しの主張、または docstring に明示したその部分である。
  部分だけを述べる定理は docstring の冒頭に「の部分」と書き、含まれない
  範囲を明記する。
-/
import CFT.Foundations.CyclicMatrixKernels
import CFT.Foundations.QuaternionBasics
import CFT.Foundations.LorentzPolarDecomposition
import CFT.Junction.DumbbellJunctionNecessity
import CFT.Junction.RealFunctionClosings
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Quantum.FermionDiracSpectrum
import CFT.Quantum.KMSFluctuationDissipation
import CFT.Quantum.MagneticChargeThermo
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.DumbbellBogomolnyBound
import CFT.Spherical.OpenItemsSplit
import CFT.Spherical.SliceGlobalPhases
import CFT.Spherical.StaticSmoothnessMap
import CFT.Spherical.WavefrontEvolution
import CFT.Unification.EYMInitialData
import CFT.Unification.GaugeStandardEmbedding
import CFT.Unification.IdeaChecks
import CFT.Unification.NoetherWkbNeck

open Real Set MeasureTheory Quaternion Matrix

namespace CFT.Assembly

/-- I.2 の部分: 巡回 Fueter 係数行列の右核はちょうど一つの四元数で parametrize
    される: C y = 0 ⇔ ∃! q, y = γ(−k)·q。一意性は第0成分
    γ(−k)₀ = 1 から q = y₀ と回収できることによる。
    階数3と特異性はこの定理には含まれない。 -/
theorem fueterC_kernel_unique (y : Fin 4 → ℍ[ℝ]) :
    (∀ r, ∑ a, CFT.FueterC.C r a * y a = 0)
      ↔ ∃! q : ℍ[ℝ], ∀ a, y a = CFT.FueterC.gam (-CFT.FueterC.qk) a * q := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (CFT.FueterC.right_kernel y).mp h
    refine ⟨q, hq, fun q' hq' => ?_⟩
    have e0 := hq 0
    have e0' := hq' 0
    simp only [CFT.FueterC.gam, Matrix.cons_val_zero, one_mul] at e0 e0'
    rw [← e0, ← e0']
  · rintro ⟨q, hq, -⟩
    exact (CFT.FueterC.right_kernel y).mpr ⟨q, hq⟩

/-- I.3 の部分: 単位四元数の ρ 像は行列式 1 で、ρ は積を保つ。
    det ρ(pq) = det ρp · det ρq = ‖p‖²‖q‖² = 1 と消去する。
    Lorentz 不変量 det_lorentz はこの定理には含まれない。 -/
theorem rho_unit_det_mul (p q : ℍ[ℝ])
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    (CFT.AlphaI.rho (p * q)).det = 1
      ∧ CFT.AlphaI.rho (p * q) = CFT.AlphaI.rho p * CFT.AlphaI.rho q := by
  refine ⟨?_, CFT.AlphaI.rho_mul p q⟩
  rw [CFT.AlphaI.rho_mul, Matrix.det_mul, CFT.AlphaI.det_rho, CFT.AlphaI.det_rho,
    hp, hq]
  norm_num

/-- I.4 の部分: Clifford 関係のもとで H² = E²（E² = m² + p₁² + p₂² + p₃²）
    が正エネルギー射影 P = (1 + E⁻¹H)/2 の冪等性の仮定を解消する。
    量子計量 quantum_metric はこの定理には含まれない。 -/
theorem dirac_projector_idem {A : Type*} [Ring A] [Algebra ℝ A]
    (β a1 a2 a3 : A) (m p1 p2 p3 E : ℝ)
    (hb : β * β = 1) (h1 : a1 * a1 = 1) (h2 : a2 * a2 = 1) (h3 : a3 * a3 = 1)
    (hb1 : a1 * β = -(β * a1)) (hb2 : a2 * β = -(β * a2))
    (hb3 : a3 * β = -(β * a3)) (h12 : a2 * a1 = -(a1 * a2))
    (h13 : a3 * a1 = -(a1 * a3)) (h23 : a3 * a2 = -(a2 * a3))
    (hE : E ≠ 0) (hE2 : E ^ 2 = m ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2) :
    ((1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3)))
        * ((1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3)))
      = (1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3)) := by
  apply CFT.AlphaI.proj_idem _ E hE
  rw [hE2]
  exact CFT.AlphaI.dirac_sq β a1 a2 a3 m p1 p2 p3 hb h1 h2 h3 hb1 hb2 hb3
    h12 h13 h23

/-- III.7: Einstein 方程式の帽子での形 16πG·(3/(2g²ℓ⁴)) = 6/ℓ² から
    ℓ² = 4πG/g² を経て ℓ/(2G) = √π/(√G g) を得る（ℓ > 0 で平方根を取る）。 -/
theorem ell_min_mass_of_einstein (G g l : ℝ) (hG : 0 < G) (hg : 0 < g)
    (hl : 0 < l)
    (heq : 16 * π * G * (3 / (2 * g ^ 2 * l ^ 4)) = 6 / l ^ 2) :
    l / (2 * G) = √π * (1 / √G) / g := by
  have hl2 : l ^ 2 = 4 * π * G / g ^ 2 :=
    (CFT.EYM.ell_cap G g l hg.ne' hl.ne' hG.ne').mp heq
  have hsqrt : l = √(4 * π * G / g ^ 2) := by
    rw [← hl2, Real.sqrt_sq hl.le]
  rw [hsqrt]
  exact CFT.AlphaIII.min_mass G g hG hg

/-- IV.4（対付け）: 中心の質量 E(τ) = r(1 + r′²) + ℓ²/r の微分は −2W²r′ で、
    崩壊側 r′ ≤ 0 ではこの微分値は非負である。部品定理二つの対付けであり、
    推論の段はない。見出しは energy_deriv が述べる。 -/
theorem energy_deriv_nonneg (r rp W : ℝ → ℝ) (l τ : ℝ) (hr : r τ ≠ 0)
    (h1 : HasDerivAt r (rp τ) τ)
    (h2 : HasDerivAt rp (-(rp τ ^ 2 + 1 - l ^ 2 / r τ ^ 2) / (2 * r τ)
      - W τ ^ 2 / r τ) τ)
    (hcollapse : rp τ ≤ 0) :
    HasDerivAt (fun τ => r τ * (1 + rp τ ^ 2) + l ^ 2 / r τ)
        (-2 * W τ ^ 2 * rp τ) τ
      ∧ 0 ≤ -2 * W τ ^ 2 * rp τ :=
  ⟨CFT.AlphaIV.energy_deriv r rp W l τ hr h1 h2,
    CFT.AlphaIV.energy_nondecreasing (W τ) (rp τ) hcollapse⟩

/-- VII.9（連言）: ひねりの電荷は q = 1/2 で、両端で L² なモードはちょうど
    一つ（m = 0）である。主張はこの二つの列挙であり、
    この定理はその連言の包装である。 -/
theorem twist_charge_unique_zero_mode :
    1 / (4 * π) * (1 / 2 * ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, sin θ)
        = 1 / 2
      ∧ ∃! m : ℤ,
          IntegrableOn (fun θ => (tan (θ / 2) ^ (m : ℝ)
              * sin θ ^ (1 / 2 : ℝ)) ^ 2) (Ioo 0 (π / 2))
            ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ (m : ℝ)
              * sin (π - φ) ^ (1 / 2 : ℝ)) ^ 2) (Ioo 0 (π / 2)) := by
  refine ⟨CFT.FixGauge.twist_charge, 0, ?_, fun m hm => ?_⟩
  · exact (CFT.FixGauge.twist_zero_mode 0).mpr rfl
  · exact (CFT.FixGauge.twist_zero_mode m).mp hm

/-- IX.17 の部分: 帽子は輻射の宇宙である。半径 a = ℓ cos η の球面で
    p_r = ρ/3 であり、Friedmann 式 a′² + a² = (8πG/3)ρa⁴ の ρ は
    その球面のエネルギー密度そのもので、a² ≤ ℓ²（最大半径は首の半径 ℓ）。
    ここで ρ, p_r は a を尺度とする帽子の値 ρ(g; 0, −1/a, a) の形で書く。
    接線圧力と a′² + a² = ℓ² の字面形はこの定理には含まれない。 -/
theorem cap_radiation_friedmann (G g l η : ℝ) (hg : g ≠ 0) (hl : l ≠ 0)
    (hc : cos η ≠ 0) (hℓ : l ^ 2 = 4 * π * G / g ^ 2) :
    CFT.EYM.pr g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
        = CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η) / 3
      ∧ (l * -sin η) ^ 2 + (l * cos η) ^ 2
        = 8 * π * G / 3
          * CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
          * (l * cos η) ^ 4
      ∧ (l * cos η) ^ 2 ≤ l ^ 2 := by
  have ha : l * cos η ≠ 0 := mul_ne_zero hl hc
  have hstress := CFT.EYM.cap_stress g (l * cos η) (π / 2) hg ha (by simp)
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two] at hstress
  obtain ⟨hrho, hpr, -⟩ := hstress
  have hrho' : CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
      = 3 / (2 * g ^ 2 * (l * cos η) ^ 4) := by
    simpa using hrho
  refine ⟨?_, ?_, ?_⟩
  · have hpr' : CFT.EYM.pr g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
        = 1 / (2 * g ^ 2 * (l * cos η) ^ 4) := by
      simpa using hpr
    rw [hpr', hrho']
    field_simp
  · rw [hrho']
    exact CFT.FixGeo.cap_friedmann_l G g l η hg hl hc hℓ
  · have h := Real.cos_sq_le_one η
    nlinarith [sq_nonneg l, h]

/-- IX.23（連言）: 磁荷 RN の第一法則と Smarr 関係を、温度
    T = (r₊ − Q²/r₊)/(4πr₊²)、エントロピー S = πr₊²、電位 Φ = Q/r₊
    の言葉で書く。極限 T = 0 は Q² = r₊² と同値である。主張はこの列挙であり、
    この定理はその連言の包装である。 -/
theorem rn_first_law_smarr_extremal (rp Q : ℝ) (hp : rp ≠ 0) :
    HasDerivAt (fun r => CFT.Thermo.Mrn r Q)
        (((rp - Q ^ 2 / rp) / (4 * π * rp ^ 2)) * (2 * π * rp)) rp
      ∧ HasDerivAt (fun q => CFT.Thermo.Mrn rp q) (Q / rp) Q
      ∧ CFT.Thermo.Mrn rp Q
        = 2 * ((rp - Q ^ 2 / rp) / (4 * π * rp ^ 2)) * (π * rp ^ 2)
          + Q / rp * Q
      ∧ ((rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) = 0 ↔ Q ^ 2 = rp ^ 2) := by
  obtain ⟨h1, h2⟩ := CFT.Thermo.first_law rp Q hp
  refine ⟨h1, h2, CFT.Thermo.smarr rp Q hp, ?_⟩
  have hden : (4 : ℝ) * π * rp ^ 2 ≠ 0 := by
    positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · field_simp at h
      linarith [h]
    · exact absurd h hden
  · intro h
    left
    field_simp
    linarith [h]

/-- IX.28: Planck 積分 ∫₀^∞ t³/(eᵗ − 1) dt = π⁴/15 を代入して
    Stefan–Boltzmann の係数 π²/15 · T⁴ を得る。 -/
theorem stefan_boltzmann_integral (T : ℝ) :
    2 / (2 * π ^ 2) * T ^ 4
        * (∫ t in Ioi (0 : ℝ), t ^ 3 / (Real.exp t - 1))
      = π ^ 2 / 15 * T ^ 4 := by
  rw [CFT.Stat.bose_integral]
  exact CFT.Stat.stefan_boltzmann T

/-- IX.30: 有限系の揺動散逸関係。KMS の重み g(ω) = e^{−βω}h(ω) と
    スペクトル恒等式 (h + g)sinh(βω/2) = (h − g)cosh(βω/2) から、
    比 (h + g)/(h − g) は coth(βω/2) の二つの表示に等しい。 -/
theorem fdt_coth {n : ℕ} (E : Fin n → ℝ) (β : ℝ) (w : Fin n → Fin n → ℝ)
    (ω : ℝ)
    (hne : CFT.FixThermo.hω E β w ω - CFT.FixThermo.gω E β w ω ≠ 0)
    (hsinh : Real.sinh (β * ω / 2) ≠ 0)
    (hh : CFT.FixThermo.hω E β w ω ≠ 0)
    (hexp : (1 : ℝ) - Real.exp (-(β * ω)) ≠ 0) :
    (CFT.FixThermo.hω E β w ω + CFT.FixThermo.gω E β w ω)
        / (CFT.FixThermo.hω E β w ω - CFT.FixThermo.gω E β w ω)
      = Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)
    ∧ (CFT.FixThermo.hω E β w ω + CFT.FixThermo.gω E β w ω)
        / (CFT.FixThermo.hω E β w ω - CFT.FixThermo.gω E β w ω)
      = (1 + Real.exp (-(β * ω))) / (1 - Real.exp (-(β * ω))) := by
  constructor
  · rw [div_eq_div_iff hne hsinh]
    have h := CFT.FixThermo.fdt_spectral E β w ω
    linarith [h]
  · rw [CFT.FixThermo.kms_weights E β w ω]
    have hden : CFT.FixThermo.hω E β w ω
        - Real.exp (-(β * ω)) * CFT.FixThermo.hω E β w ω ≠ 0 := by
      have hprod := mul_ne_zero hh hexp
      convert hprod using 1
      ring
    rw [div_eq_div_iff hden hexp]
    ring

/-- X.4 の部分: 帽子の Misner–Sharp 質量 m = (4π/3)(C/a⁴)(a sin χ)³ の
    時間微分は dm/dt = −p dV/dt の形である。ここで p = (C/a⁴)/3 は
    輻射の圧力、dV/dt = 4π(a sin χ)²(a′ sin χ) は体積の変化率。
    弱い不連続で質量が跳ばないことはこの定理には含まれない。 -/
theorem cap_first_law_pressure (a : ℝ → ℝ) (ad C χ t : ℝ)
    (ha : HasDerivAt a ad t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => 4 * π / 3 * (C / a s ^ 4) * (a s * sin χ) ^ 3)
      (-((C / a t ^ 4) / 3) * (4 * π * (a t * sin χ) ^ 2 * (ad * sin χ))) t := by
  exact CFT.FixUnify.cap_first_law a ad C χ t ha h0

/-- X.11-C の部分: Q の源 −3Ωℓ²(1 − W²)²/r⁴ の W についての微分は
    12Ωℓ²W(1 − W²)/r⁴ で、Ω, ℓ, r, W, 1 − W² がすべて非零なら
    この微分値は非零である（W の摂動は一次で源を変える）。
    面積と Q の方程式そのものはこの定理には含まれない。 -/
theorem os_backreaction_deriv_ne (Om l r W : ℝ) (hO : Om ≠ 0) (hl : l ≠ 0)
    (hr : r ≠ 0) (hW : W ≠ 0) (h1 : 1 - W ^ 2 ≠ 0) :
    HasDerivAt (fun W : ℝ => -3 * Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
        (12 * Om * l ^ 2 * W * (1 - W ^ 2) / r ^ 4) W
      ∧ 12 * Om * l ^ 2 * W * (1 - W ^ 2) / r ^ 4 ≠ 0 :=
  ⟨CFT.OS.os_backreaction Om l r W,
    CFT.OS.os_backreaction_ne Om l r W hO hl hr hW h1⟩

/-- XI.7-C の部分: W = 1/Z と置くと Bogomolny の一本目
    W′ = −W·(Z′/Z) は恒等式として成り立つ。
    Z の分配関数表示と二本目はこの定理には含まれない。 -/
theorem id_bogomolny_first {Z : ℝ → ℝ} {Z' x : ℝ}
    (hZ : HasDerivAt Z Z' x) (h0 : Z x ≠ 0) :
    HasDerivAt (fun y => (Z y)⁻¹) (-((Z x)⁻¹ * (Z' * (Z x)⁻¹))) x := by
  rw [← CFT.ID.id_bog1_form (Z x) Z']
  exact CFT.ID.id_bog1 hZ h0

/-- XII.1 極分解: 行列式 1 の複素 2×2 行列は、回転（ユニタリかつ
    行列式 1）とブースト（正の Hermite、行列式 1、トレース正）の積に
    ただ一通りに分かれる。 -/
theorem polar_exists_unique (M : CFT.Polar.M2) (hM : M.det = 1) :
    ∃! p : CFT.Polar.M2 × CFT.Polar.M2,
      p.1ᴴ * p.1 = 1 ∧ p.1.det = 1 ∧ p.2ᴴ = p.2 ∧ p.2.det = 1
        ∧ (∃ τ : ℝ, 0 < τ ∧ p.2.trace = τ) ∧ p.1 * p.2 = M := by
  obtain ⟨U, B, hU, hUd, hB, hBd, ⟨τ, hτ, htr⟩, hprod⟩ :=
    CFT.Polar.polar_exists M hM
  refine ⟨(U, B), ⟨hU, hUd, hB, hBd, ⟨τ, hτ, htr⟩, hprod⟩, ?_⟩
  rintro ⟨U', B'⟩ ⟨hU', -, hB', hBd', ⟨τ', hτ', htr'⟩, hprod'⟩
  have hEq : U' * B' = U * B := by rw [hprod', hprod]
  obtain ⟨hBeq, hUeq⟩ := CFT.Polar.polar_unique U' U B' B hU' hU hB' hB
    hBd' hBd τ' τ htr' htr hτ' hτ hEq
  exact Prod.ext hUeq hBeq

/-- XIII.4-D の部分: 共形平坦の拘束のもとで r′² ≤ W² であり、
    等号 W² = r′² の場合は一階の方程式 r r′W′ + W(1 − W²) = 0 になる
    （スピン接続型は不等式の等号の場合）。
    質量の形の拘束と Friedmann 形はこの定理には含まれない。 -/
theorem ds2_bound_saturated (r r' W W' : ℝ) (hr : r ≠ 0)
    (hW : 1 - W ^ 2 ≠ 0)
    (hQ : r * r' * W' ^ 2 + 2 * W * W' * (1 - W ^ 2)
      + (1 - W ^ 2) ^ 2 * r' / r = 0) :
    r' ^ 2 ≤ W ^ 2
      ∧ (W ^ 2 = r' ^ 2 → r * r' * W' + W * (1 - W ^ 2) = 0) :=
  ⟨CFT.DS.ds2_W_ge r r' W W' hr hW hQ,
    fun hE => CFT.DS.ds2_saturated r r' W W' hr hE hQ⟩

/-- XIII.4-G: 一般の W では極値球面の r″ は
    (W² − W⁴/2 − ℓ²W′²)/ℓ と書け、W = 0 では任意の r″ ≤ 0 が
    拘束をみたす W′ で実現できる（離散的な跳びは W = r′ に固有）。 -/
theorem rr_general_W_realizable (l : ℝ) (hl : 0 < l) :
    (∀ W Wp y : ℝ,
      -4 * l * y + 2 * (1 - 0 ^ 2)
          = 4 * l ^ 2 * (Wp ^ 2 + (1 - W ^ 2) ^ 2 / (2 * l ^ 2))
        → y = (W ^ 2 - W ^ 4 / 2 - l ^ 2 * Wp ^ 2) / l)
      ∧ (∀ y : ℝ, y ≤ 0 → ∃ Wp : ℝ,
          -4 * l * y + 2 * (1 - 0 ^ 2)
            = 4 * l ^ 2 * (Wp ^ 2 + (1 - 0 ^ 2) ^ 2 / (2 * l ^ 2))) := by
  refine ⟨fun W Wp y ham => CFT.RR.rr_general_W_rpp l W Wp y hl ham, ?_⟩
  intro y hy
  obtain ⟨Wp, hWp⟩ := CFT.RR.rr_general_W_any l y hl hy
  refine ⟨Wp, ?_⟩
  have h1 : l ^ 2 * Wp ^ 2 = -l * y := by
    field_simp at hWp
    linarith [hWp]
  field_simp
  nlinarith [h1]

/-- XIV.2 の部分（ℓ = 1 の規格化）: 円柱の族の方程式のもとで
    Λ ≤ 1/4、等号は R² = 2 のときちょうどそのときに限り、
    k² = (2 − R²)/R⁴、Λ = 0 なら R² = 1 である。 -/
theorem cylinder_family_max (R L k : ℝ) (hR : R ≠ 0)
    (hfam : 0 = 1 - R ^ 2 * (1 / R ^ 4 + L) ∧ k ^ 2 = 1 / R ^ 4 - L) :
    L ≤ 1 / 4 ∧ (L = 1 / 4 ↔ R ^ 2 = 2) ∧ k ^ 2 = (2 - R ^ 2) / R ^ 4
      ∧ (L = 0 → R ^ 2 = 1) := by
  obtain ⟨hL, hk⟩ := (CFT.Smooth.cylinder_family R L k hR).mp hfam
  obtain ⟨hmax, heq⟩ := CFT.Smooth.cylinder_max R hR
  refine ⟨hL ▸ hmax, ?_, hk, ?_⟩
  · rw [hL]
    exact heq
  · intro hL0
    rw [hL0] at hL
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
    field_simp at hL
    nlinarith [hL]

/-- XV.4 の部分: 一様モードのエネルギー係数 (1/(16πG))·6·2π² = 3π/(4G) を
    量子化条件に代入すると、ℓ²/G = 4(n + 1/2)/(3π) と
    g²/(4π) = 3π/(4n + 2) が得られる。振動子の質量・振動数・符号と
    古典の拘束 ℓ² = 4πG/g² はこの定理には含まれない。 -/
theorem oq_quantized_of_coeff (G g l : ℝ) (n : ℕ) (hG : G ≠ 0) (hg : g ≠ 0)
    (hΩ : 1 / (16 * π * G) * 6 * (2 * π ^ 2) * l ^ 2 = n + 1 / 2)
    (hYM : 3 * π ^ 2 / g ^ 2 = n + 1 / 2) :
    l ^ 2 / G = 4 * (n + 1 / 2) / (3 * π)
      ∧ g ^ 2 / (4 * π) = 3 * π / (4 * n + 2) := by
  rw [CFT.OQ.oq_energy_coeff G hG] at hΩ
  exact CFT.OQ.oq_quantized_scale G g l n hG hg hΩ hYM

/-- XV.9-I の部分: 反転 r → ℓ²/r、a → ar/ℓ のもとで運動項は −(ℓ³/r³) 倍、
    ポテンシャルは −(r³/ℓ³) 倍になる。ラプスを ℓ³/r³ 倍に取り直すと
    作用の和（運動項は 1/N、ポテンシャルは N に比例する）は
    符号だけが変わる。解が解に写ること、地平線の入れ替え、
    W ≠ 0 で成り立たないことはこの定理には含まれない。 -/
theorem id_inversion_action_sign (a r ad rd l : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) :
    (r ^ 3 / l ^ 3) * (-(a * r / l) * (-(l ^ 2 * rd / r ^ 2)) ^ 2
        - 2 * (l ^ 2 / r) * ((ad * r + a * rd) / l) * (-(l ^ 2 * rd / r ^ 2)))
      + (l ^ 3 / r ^ 3) * ((a * r / l) * (1 - l ^ 2 / (l ^ 2 / r) ^ 2))
    = -((-a * rd ^ 2 - 2 * r * ad * rd) + a * (1 - l ^ 2 / r ^ 2)) := by
  rw [CFT.ID.id_inv_kinetic a r ad rd l hr hl,
    CFT.ID.id_inv_potential a r l hr hl]
  field_simp
  ring

/-- XV.23 の部分: Yang–Mills の源は保存則をみたすので、物質によらない
    拘束伝播の定理に YM の源 A, B, D の値を代入すると、YM の場合の
    拘束の伝播が得られる。フェルミオンの源が保存則をみたすことは
    この定理には含まれない。 -/
theorem fer_ym_constraint_prop
    (r ru rv ruu ruv ruuv Om Omu wuv W Wu Wuv l : ℝ)
    (hr : r ≠ 0) (hO : Om ≠ 0)
    (hW : Wuv = Om * W * (1 - W ^ 2) / (2 * r ^ 2))
    (h1 : r * ruv + ru * rv + Om / 2
      = Om * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
    (h1u : 2 * ru * ruv + r * ruuv + ruu * rv + Omu / 2
      = Omu * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
        - 2 * Om * l ^ 2 * W * Wu * (1 - W ^ 2) / r ^ 2
        - Om * l ^ 2 * (1 - W ^ 2) ^ 2 * ru / r ^ 3)
    (h3 : r * wuv + 2 * ruv + r * (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) = 0)
    (hC : ruu - Omu / Om * ru + 2 * l ^ 2 * Wu ^ 2 / r = 0) :
    ruuv - wuv * ru - Omu / Om * ruv
        + (4 * l ^ 2 * Wu * Wuv / r - 2 * l ^ 2 * Wu ^ 2 * rv / r ^ 2) = 0 := by
  have hw : Omu / Om * Om = Omu := by field_simp
  exact CFT.FER.fer_constraint_prop r ru rv ruu ruv ruuv Om Omu (Omu / Om)
    wuv (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
    (Omu * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
      - 2 * Om * l ^ 2 * W * Wu * (1 - W ^ 2) / r ^ 2
      - Om * l ^ 2 * (1 - W ^ 2) ^ 2 * ru / r ^ 3)
    (2 * l ^ 2 * Wu ^ 2 / r)
    (4 * l ^ 2 * Wu * Wuv / r - 2 * l ^ 2 * Wu ^ 2 * rv / r ^ 2)
    (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
    hr h1 h1u h3 hC hw
    (CFT.FER.fer_ym_conservation r ru rv Om Omu W Wu Wuv l hr hO hW)

end CFT.Assembly
