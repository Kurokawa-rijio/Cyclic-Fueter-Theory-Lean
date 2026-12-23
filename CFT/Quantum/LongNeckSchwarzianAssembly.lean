/-
  長い首の範囲と Schwarzian 熱力学の組立て

  * 接合 sin u_c = sech(L/ℓ)（0 < u_c ≤ π/2）について、指数関数の
    両側評価 e^{−L/ℓ} < u_c ≤ πe^{−L/ℓ}（L/ℓ ≥ 0）を示す。したがって
    任意の ε > 0 に対して L/ℓ ≥ log(π/ε) なら u_c ≤ ε であり、
    L → ∞（ℓ > 0 固定）で u_c → 0 である。「長い首」の範囲は
    この定量的な条件として述べられる。
  * 首の dilaton φ = A sin(t/ℓ) + cos(t/ℓ)(B cosh(z/ℓ) + C sinh(z/ℓ)) が
    t → −t と z → −z の両方で対称であることと A = C = 0 は同値である。
    対称な解は B cos(t/ℓ)cosh(z/ℓ) で、t = πℓ/2 で消え、勾配の二乗は
    (B/ℓ)²(sinh²(z/ℓ) − sin²(t/ℓ)cosh²(z/ℓ))、中心では 0 である。
  * Schwarzian のエネルギー E(T) = 3T/2 + 2π²CT² とエントロピー
    S(T) = 4π²CT + (3/2)log T + S₀ + (3/2)(1 + log C) について
    T S′(T) = E′(T) = 3/2 + 4π²CT > 0（C > 0、T > 0）であり、
    E は T の狭義単調増加関数である。
  * 以上と規格化 G₂ = G/(4π) のもとでの log Z の微分を合わせる。
    log Z の形そのものと、接合が境界に近いことが Schwarzian の
    前提を満たすという同定は、ここでは入力の側に残る。
-/
import CFT.Spherical.NeckDilatonEquation
import CFT.Quantum.ReducedNeckAssembly

namespace CFT.LongNeckSchwarzian

open Real Filter Topology

/-! ### 接合位置の両側評価と長い首の定量的な範囲 -/

/-- 種類：組立て（接合の上界に下界を接続）。
    強さ：sin u_c = sech(L/ℓ)、0 < u_c ≤ π/2、L/ℓ ≥ 0 のもとで
    e^{−L/ℓ} < u_c ≤ πe^{−L/ℓ}。接合が境界 u = 0 に近づく速さが
    ちょうど e^{−L/ℓ} のオーダーであることを述べる。sin u_c = sech(L/ℓ)
    という接合の同定自体は仮定として置く。
    仮定：0 < u_c ≤ π/2、0 ≤ L/ℓ、sin u_c = 1/cosh(L/ℓ)。 -/
theorem junction_two_sided (L l uc : ℝ) (huc : 0 < uc) (huc2 : uc ≤ π / 2)
    (hx : 0 ≤ L / l) (hjoin : sin uc = 1 / cosh (L / l)) :
    rexp (-(L / l)) < uc ∧ uc ≤ π * rexp (-(L / l)) := by
  refine ⟨?_, CFT.FixNeck.junction_near_boundary L l uc huc huc2 hjoin⟩
  have hcosh_le : cosh (L / l) ≤ rexp (L / l) := by
    rw [Real.cosh_eq]
    have h1 : rexp (-(L / l)) ≤ rexp (L / l) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hlower : rexp (-(L / l)) ≤ 1 / cosh (L / l) := by
    rw [Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le (Real.cosh_pos _) hcosh_le
  have hsin : sin uc < uc := Real.sin_lt huc
  rw [hjoin] at hsin
  linarith

/-- 種類：組立て（長い首の定量的な十分条件）。
    強さ：任意の ε > 0 に対して L/ℓ ≥ log(π/ε) なら接合位置は
    u_c ≤ ε をみたす。「L/ℓ ≫ 1」を ε ごとの明示的な下限として
    述べ直したものである。u_c ≤ ε で Schwarzian の前提が十分に
    成り立つという同定は主張しない。
    仮定：0 < u_c ≤ π/2、sin u_c = 1/cosh(L/ℓ)、0 < ε、
    log(π/ε) ≤ L/ℓ。 -/
theorem junction_small_of_long_neck (L l uc ε : ℝ) (huc : 0 < uc)
    (huc2 : uc ≤ π / 2) (hjoin : sin uc = 1 / cosh (L / l))
    (hε : 0 < ε) (hL : Real.log (π / ε) ≤ L / l) :
    uc ≤ ε := by
  have hub := CFT.FixNeck.junction_near_boundary L l uc huc huc2 hjoin
  have hπ : 0 < π := pi_pos
  have hexp : rexp (-(L / l)) ≤ ε / π := by
    have h1 : rexp (-(L / l)) ≤ rexp (-Real.log (π / ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : rexp (-Real.log (π / ε)) = ε / π := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  have h3 : π * rexp (-(L / l)) ≤ ε := by
    have h4 := mul_le_mul_of_nonneg_left hexp hπ.le
    rw [mul_div_cancel₀ ε hπ.ne'] at h4
    exact h4
  linarith

/-- 種類：組立て（接合位置の極限）。
    強さ：ℓ > 0 を固定し、各 L で 0 < u_c(L) ≤ π/2 かつ
    sin u_c(L) = sech(L/ℓ) なら、L → ∞ で u_c(L) → 0 である。
    接合が漸近境界に近づくことを極限として述べる。境界での
    Schwarzian 作用への帰着は主張しない。
    仮定：0 < ℓ、各 L での接合の条件。 -/
theorem junction_tendsto_zero (l : ℝ) (hl : 0 < l) (uc : ℝ → ℝ)
    (huc : ∀ L : ℝ, 0 < uc L ∧ uc L ≤ π / 2 ∧
      sin (uc L) = 1 / cosh (L / l)) :
    Tendsto uc atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨l * Real.log (2 * π / ε), fun L hL => ?_⟩
  obtain ⟨hpos, hle, hjoin⟩ := huc L
  have hlog : Real.log (π / (ε / 2)) ≤ L / l := by
    have e : π / (ε / 2) = 2 * π / ε := by ring
    rw [e]
    have h := (div_le_div_right hl).mpr hL
    rwa [mul_div_cancel_left₀ _ hl.ne'] at h
  have hsmall := junction_small_of_long_neck L l (uc L) (ε / 2)
    hpos hle hjoin (by linarith) hlog
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

/-! ### 対称な dilaton の特徴付け -/

/-- 種類：組立て（対称性の条件と係数の同値）。
    強さ：φ = A sin(t/ℓ) + cos(t/ℓ)(B cosh(z/ℓ) + C sinh(z/ℓ)) が
    t → −t と z → −z の両方で不変であることと A = 0 かつ C = 0 は
    同値である。対称な解が B cos(t/ℓ)cosh(z/ℓ) の形に限ることを
    係数の言葉で述べる。φ の形そのものは仮定として置く。
    仮定：0 < ℓ。 -/
theorem symmetric_dilaton_iff (l A B C : ℝ) (hl : 0 < l) :
    ((∀ t z : ℝ,
        A * sin ((-t) / l) + cos ((-t) / l) * (B * cosh (z / l) + C * sinh (z / l))
          = A * sin (t / l) + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ∧
      (∀ t z : ℝ,
        A * sin (t / l) + cos (t / l) * (B * cosh ((-z) / l) + C * sinh ((-z) / l))
          = A * sin (t / l) + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))))
      ↔ A = 0 ∧ C = 0 := by
  have hl0 : l ≠ 0 := hl.ne'
  constructor
  · rintro ⟨ht, hz⟩
    have hA : A = 0 := by
      have h1 := ht (l * (π / 2)) 0
      have e1 : (-(l * (π / 2))) / l = -(π / 2) := by
        rw [neg_div, mul_div_cancel_left₀ _ hl0]
      have e2 : (l * (π / 2)) / l = π / 2 := mul_div_cancel_left₀ _ hl0
      rw [e1, e2] at h1
      simp only [zero_div, cosh_zero, sinh_zero, sin_neg, cos_neg,
        sin_pi_div_two, cos_pi_div_two] at h1
      linarith
    have hC : C = 0 := by
      have h2 := hz 0 l
      have e3 : (-l) / l = -1 := by rw [neg_div, div_self hl0]
      rw [e3, div_self hl0] at h2
      simp only [zero_div, sin_zero, cos_zero, cosh_neg, sinh_neg] at h2
      have hsinh : sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
      have h3 : C * sinh 1 = 0 := by
        have h4 : 2 * (C * sinh 1) = 0 := by linear_combination -h2
        linarith
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact h5
      · exact absurd h5 hsinh
    exact ⟨hA, hC⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro t z
      rw [neg_div, cos_neg]
      ring
    · intro t z
      rw [neg_div, cosh_neg]
      ring

/-- 種類：組立て（対称な解の値・消滅・勾配）。
    強さ：A = C = 0 の解は B cos(t/ℓ)cosh(z/ℓ) であり、
    t = πℓ/2 で消え、勾配の二乗 −φ_t² + φ_z²/cos²(t/ℓ) は
    (B/ℓ)²(sinh²(z/ℓ) − sin²(t/ℓ)cosh²(z/ℓ)) に等しく、
    中心 (0, 0) では 0 である。この形を永遠のブラックホールの
    dilaton と読む同定は主張しない。
    仮定：ℓ ≠ 0、cos(t/ℓ) ≠ 0。 -/
theorem symmetric_dilaton_assembly (l B t z : ℝ) (hl : l ≠ 0)
    (hc : cos (t / l) ≠ 0) :
    (∀ t' z' : ℝ,
        (0 : ℝ) * sin (t' / l)
            + cos (t' / l) * (B * cosh (z' / l) + (0 : ℝ) * sinh (z' / l))
          = B * cos (t' / l) * cosh (z' / l)) ∧
      (0 : ℝ) * sin ((l * (π / 2)) / l)
          + cos ((l * (π / 2)) / l)
            * (B * cosh (z / l) + (0 : ℝ) * sinh (z / l)) = 0 ∧
      -(-(sin (t / l) / l) * (B * cosh (z / l))) ^ 2
          + (cos (t / l) * (B * sinh (z / l) / l)) ^ 2 / cos (t / l) ^ 2
        = (B / l) ^ 2 * (sinh (z / l) ^ 2 - sin (t / l) ^ 2 * cosh (z / l) ^ 2) ∧
      (B / l) ^ 2 * (sinh (0 / l) ^ 2 - sin (0 / l) ^ 2 * cosh (0 / l) ^ 2) = 0 := by
  refine ⟨fun t' z' => by ring, ?_,
    CFT.FixNeck.jt_gradient l B t z hl hc, CFT.FixNeck.jt_bifurcation l B⟩
  rw [mul_div_cancel_left₀ _ hl, cos_pi_div_two]
  ring

/-! ### Schwarzian の第一法則と単調性 -/

/-- 種類：組立て（エネルギーとエントロピーの微分の整合）。
    強さ：E(T) = 3T/2 + 2π²CT²、
    S(T) = 4π²CT + (3/2)log T + S₀ + (3/2)(1 + log C) について
    E′(T) = 3/2 + 4π²CT、S′(T) = 3/(2T) + 4π²C であり、
    T S′(T) = E′(T) > 0 である。E と S の形そのものは
    log Z の形から得た入力の側にある。
    仮定：0 < C、0 < T。 -/
theorem schwarzian_first_law (S0 C T : ℝ) (hC : 0 < C) (hT : 0 < T) :
    HasDerivAt (fun x : ℝ => 3 / 2 * x + 2 * π ^ 2 * C * x ^ 2)
        (3 / 2 + 4 * π ^ 2 * C * T) T ∧
      HasDerivAt (fun x : ℝ => 4 * π ^ 2 * C * x + 3 / 2 * Real.log x
          + (S0 + 3 / 2 * (1 + Real.log C)))
        (3 / (2 * T) + 4 * π ^ 2 * C) T ∧
      T * (3 / (2 * T) + 4 * π ^ 2 * C) = 3 / 2 + 4 * π ^ 2 * C * T ∧
      0 < 3 / 2 + 4 * π ^ 2 * C * T := by
  have hE := CFT.JT.schwarzian_heat_capacity C T hC hT
  have hT0 : T ≠ 0 := hT.ne'
  refine ⟨hE.1, ?_, by field_simp [hT0] <;> ring, hE.2⟩
  have h := (((hasDerivAt_id' T).const_mul (4 * π ^ 2 * C)).add
    ((Real.hasDerivAt_log hT.ne').const_mul (3 / 2))).const_add
    (S0 + 3 / 2 * (1 + Real.log C))
  convert h using 1
  · funext x
    ring
  · field_simp [hT0]
    ring

/-- 種類：組立て（エネルギーの狭義単調性）。
    強さ：C > 0 のとき 0 < T₁ < T₂ なら E(T₁) < E(T₂) である。
    比熱の正値性の積分形にあたる。E の形は入力の側にある。
    仮定：0 < C、0 < T₁ < T₂。 -/
theorem schwarzian_energy_strictMono_pairwise (C T1 T2 : ℝ)
    (hC : 0 < C) (h1 : 0 < T1) (hlt : T1 < T2) :
    3 / 2 * T1 + 2 * π ^ 2 * C * T1 ^ 2
      < 3 / 2 * T2 + 2 * π ^ 2 * C * T2 ^ 2 := by
  have hdiff : (3 / 2 * T2 + 2 * π ^ 2 * C * T2 ^ 2)
        - (3 / 2 * T1 + 2 * π ^ 2 * C * T1 ^ 2)
      = (T2 - T1) * (3 / 2 + 2 * π ^ 2 * C * (T1 + T2)) := by ring
  have hpos : 0 < 3 / 2 + 2 * π ^ 2 * C * (T1 + T2) := by
    have h2 : 0 < π ^ 2 * C * (T1 + T2) :=
      mul_pos (mul_pos (pow_pos pi_pos 2) hC) (by linarith)
    linarith
  have h3 : 0 < (3 / 2 * T2 + 2 * π ^ 2 * C * T2 ^ 2)
      - (3 / 2 * T1 + 2 * π ^ 2 * C * T1 ^ 2) := by
    rw [hdiff]
    exact mul_pos (by linarith) hpos
  linarith

/-! ### 長い首と熱力学の接続 -/

/-- 種類：組立て（長い首の範囲と規格化された熱力学の接続）。
    強さ：L/ℓ ≥ log(π/ε) なら接合位置は u_c ≤ ε をみたし、同時に
    G₂ = G/(4π) の規格化で S₀ = πℓ²/G、C = φ_r/(2G) と置いた
    log Z について E = −∂_β log Z、S = log Z + βE、比熱の正値性が
    出て、T = 1/β で T S′(T) = E′(T) が成り立つ。log Z の形が
    厳密であることと、u_c ≤ ε の範囲で Schwarzian の前提が
    成り立つという同定は、型の外の入力として残る。
    仮定：G、φ_r、β、ε が正、0 < u_c ≤ π/2、
    sin u_c = 1/cosh(L/ℓ)、log(π/ε) ≤ L/ℓ。 -/
theorem long_neck_schwarzian_assembly (G l φr β L uc ε : ℝ)
    (hG : 0 < G) (hφr : 0 < φr) (hβ : 0 < β) (hε : 0 < ε)
    (huc : 0 < uc) (huc2 : uc ≤ π / 2)
    (hjoin : sin uc = 1 / cosh (L / l))
    (hL : Real.log (π / ε) ≤ L / l) :
    uc ≤ ε ∧
      HasDerivAt (CFT.JT.logZ (l ^ 2 / (4 * (G / (4 * π))))
          (φr / (8 * π * (G / (4 * π)))))
          (-(3 / (2 * β) + 2 * π ^ 2 * (φr / (2 * G)) / β ^ 2)) β ∧
      CFT.JT.logZ (l ^ 2 / (4 * (G / (4 * π))))
            (φr / (8 * π * (G / (4 * π)))) β
          + β * (3 / (2 * β) + 2 * π ^ 2 * (φr / (2 * G)) / β ^ 2)
        = π * l ^ 2 / G + 4 * π ^ 2 * (φr / (2 * G)) * (1 / β)
          + 3 / 2 * Real.log (1 / β)
          + 3 / 2 * (1 + Real.log (φr / (2 * G))) ∧
      0 < 3 / 2 + 4 * π ^ 2 * (φr / (2 * G)) * (1 / β) ∧
      (1 / β) * (3 / (2 * (1 / β)) + 4 * π ^ 2 * (φr / (2 * G)))
        = 3 / 2 + 4 * π ^ 2 * (φr / (2 * G)) * (1 / β) := by
  have hthermo := CFT.ReducedNeckAssembly.schwarzian_thermodynamics_normalized
    G l φr β hG hφr hβ
  have hC : 0 < φr / (2 * G) := div_pos hφr (mul_pos two_pos hG)
  have hT : 0 < 1 / β := one_div_pos.mpr hβ
  have hfirst := schwarzian_first_law (π * l ^ 2 / G) (φr / (2 * G))
    (1 / β) hC hT
  exact ⟨junction_small_of_long_neck L l uc ε huc huc2 hjoin hε hL,
    hthermo.1, hthermo.2.1, hthermo.2.2, hfirst.2.2.1⟩

end CFT.LongNeckSchwarzian
