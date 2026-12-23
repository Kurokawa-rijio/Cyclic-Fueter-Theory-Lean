/-
  ねじれ W = r′ のもとでの一重項の残差とゼロモードの組立て。

  スピンとアイソスピンの一重項の上で、ゲージ場の項と湯川の項は
  同じ行列 (x̂·σ)ε の定数倍として現れる。共形写像で移した残差では、
  係数 (r′ − W)/r が消えることがねじれ条件 W = r′ と同値である。
  係数が消えた系 f′ = −img、g′ = imf は、符号 s = ±1 ごとに
  g = si f、f = exp(sM)（M′ = m）という解をもち、その解は定数倍を
  除いて一意であり、首の上で質量の下限がある向きには指数的に
  減衰する。

  Dirac 作用素から一重項の残差の形への縮約、湯川結合の行列の同定、
  共形共変性による残差の移行そのもの、指数の計算はここでは
  扱わない。残差の形は仮定として明示する。
-/
import CFT.Unification.BridgeTwistDirac
import Mathlib.Tactic

open Matrix Complex

namespace CFT.TwistZeroModeAssembly

/-- 種類：組立て定理（一重項の上でのゲージ項と湯川項の合成）。
    強さ：2 行 2 列の複素行列についての主張。ゲージ場と湯川項が
    Dirac 作用素の中でこの形に現れることの同定は型に含めない。
    仮定：なし。c、d は複素数、x は実ベクトルの成分である。
    結論：ゲージ項の c 倍と湯川項の d 倍の和は
    (c − d)(x̂·σ)ε に等しく、特に c = d なら消える。 -/
theorem singlet_gauge_yukawa_residual (c d : ℂ) (x0 x1 x2 : ℝ) :
    c • ((-Complex.I / 2) • ((x2 : ℂ) • (CFT.BridgeTwist.s2 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s1ᵀ)
        + (x0 : ℂ) • (CFT.BridgeTwist.s3 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s2ᵀ)
        + (x1 : ℂ) • (CFT.BridgeTwist.s1 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s3ᵀ)
        - (x1 : ℂ) • (CFT.BridgeTwist.s3 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s1ᵀ)
        - (x0 : ℂ) • (CFT.BridgeTwist.s2 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s3ᵀ)
        - (x2 : ℂ) • (CFT.BridgeTwist.s1 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s2ᵀ)))
      + d • (CFT.BridgeTwist.eps * (CFT.BridgeTwist.xs x0 x1 x2)ᵀ)
      = (c - d) • (CFT.BridgeTwist.xs x0 x1 x2 * CFT.BridgeTwist.eps)
    ∧ (c = d →
      c • ((-Complex.I / 2) • ((x2 : ℂ) • (CFT.BridgeTwist.s2
            * CFT.BridgeTwist.eps * CFT.BridgeTwist.s1ᵀ)
          + (x0 : ℂ) • (CFT.BridgeTwist.s3 * CFT.BridgeTwist.eps
            * CFT.BridgeTwist.s2ᵀ)
          + (x1 : ℂ) • (CFT.BridgeTwist.s1 * CFT.BridgeTwist.eps
            * CFT.BridgeTwist.s3ᵀ)
          - (x1 : ℂ) • (CFT.BridgeTwist.s3 * CFT.BridgeTwist.eps
            * CFT.BridgeTwist.s1ᵀ)
          - (x0 : ℂ) • (CFT.BridgeTwist.s2 * CFT.BridgeTwist.eps
            * CFT.BridgeTwist.s3ᵀ)
          - (x2 : ℂ) • (CFT.BridgeTwist.s1 * CFT.BridgeTwist.eps
            * CFT.BridgeTwist.s2ᵀ)))
        + d • (CFT.BridgeTwist.eps * (CFT.BridgeTwist.xs x0 x1 x2)ᵀ) = 0) := by
  have hmain : c • ((-Complex.I / 2) • ((x2 : ℂ) • (CFT.BridgeTwist.s2
          * CFT.BridgeTwist.eps * CFT.BridgeTwist.s1ᵀ)
        + (x0 : ℂ) • (CFT.BridgeTwist.s3 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s2ᵀ)
        + (x1 : ℂ) • (CFT.BridgeTwist.s1 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s3ᵀ)
        - (x1 : ℂ) • (CFT.BridgeTwist.s3 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s1ᵀ)
        - (x0 : ℂ) • (CFT.BridgeTwist.s2 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s3ᵀ)
        - (x2 : ℂ) • (CFT.BridgeTwist.s1 * CFT.BridgeTwist.eps
          * CFT.BridgeTwist.s2ᵀ)))
      + d • (CFT.BridgeTwist.eps * (CFT.BridgeTwist.xs x0 x1 x2)ᵀ)
      = (c - d) • (CFT.BridgeTwist.xs x0 x1 x2 * CFT.BridgeTwist.eps) := by
    rw [CFT.BridgeTwist.gauge_singlet, CFT.BridgeTwist.eps_xsT, smul_neg,
      ← sub_eq_add_neg, ← sub_smul]
  refine ⟨hmain, fun hcd => ?_⟩
  rw [hmain, hcd, sub_self, zero_smul]

/-- 種類：組立て定理（ねじれによる係数の消去の同値）。
    強さ：実数の係数 (r′ − W)/r についての主張。W がゲージ場の
    関数であり r′ が断面の半径の微分であることの同定は型に
    含めない。
    仮定：r ≠ 0。
    結論：係数が消えるのは W = r′ のとき、そのときに限る。 -/
theorem twist_coefficient_eq_zero_iff {r r' W : ℝ} (hr : r ≠ 0) :
    (r' - W) / r = 0 ↔ W = r' := by
  constructor
  · intro h
    have hsub : r' - W = 0 := by
      rcases div_eq_zero_iff.mp h with h1 | h1
      · exact h1
      · exact absurd h1 hr
    linarith
  · intro h
    exact CFT.BridgeTwist.twist_cancel r r' W h

/-- 種類：組立て定理（共形写像で移した残差とねじれとゼロモード）。
    強さ：残差の式の形を与えた上での実関数の主張。Dirac 作用素
    から残差の式への縮約と、共形共変性による移行の同定は型に
    含めない。
    仮定：W = r′、r ≠ 0、R ≠ 0、χ = (r/R)f の微分の材料として
    r、R、f の微分可能性と dR/dρ = R/r、f の微分の値が
    s·m·f であること。
    結論：χ の微分は通常の式で与えられ、符号 −s の湯川項をもつ
    平坦な残差は消える。 -/
theorem conformal_twist_residual_zero
    {r R f : ℝ → ℝ} {r' f' s m W ρ : ℝ}
    (hW : W = r') (hr : r ρ ≠ 0) (hR : R ρ ≠ 0)
    (hdr : HasDerivAt r r' ρ)
    (hdR : HasDerivAt R (R ρ / r ρ) ρ)
    (hdf : HasDerivAt f f' ρ)
    (hf' : f' = s * m * f ρ) :
    HasDerivAt (fun x => r x / R x * f x)
        ((r' - 1) / R ρ * f ρ + r ρ / R ρ * f') ρ
      ∧ ((r' - 1) / R ρ * f ρ + r ρ / R ρ * f') * (r ρ / R ρ)
          + (1 - W) / R ρ * (r ρ / R ρ * f ρ)
          + r ρ / R ρ * (-s * m) * (r ρ / R ρ * f ρ) = 0 := by
  refine ⟨CFT.BridgeTwist.chi_deriv r R f r' f' ρ hdr hdR hdf hr hR, ?_⟩
  rw [CFT.BridgeTwist.conformal_transfer (r ρ) r' (R ρ) (f ρ) f' W
    (-s * m) hr hR, CFT.BridgeTwist.twist_cancel (r ρ) r' W hW, hf']
  ring

/-- 種類：組立て定理（両符号のゼロモードが系をみたすこと）。
    強さ：縮約された系 f′ = −img、g′ = imf の形を与えた上での
    主張。4 次元の Dirac–湯川系からこの系への縮約は型に含めない。
    仮定：s² = 1、点 ρ で M の微分が m ρ であること。
    結論：f = exp(sM) の微分は s·m·f であり、g = si f と置くと
    系の二つの式の右辺はこの微分の値と imf に一致する。 -/
theorem zero_mode_system_both_signs
    {M m : ℝ → ℝ} {s ρ : ℝ} (hs : s ^ 2 = 1)
    (hM : HasDerivAt M (m ρ) ρ) :
    HasDerivAt (fun x => Real.exp (s * M x))
        (s * m ρ * Real.exp (s * M ρ)) ρ
      ∧ -(Complex.I * m ρ * ((s : ℂ) * Complex.I * Real.exp (s * M ρ)))
          = (s : ℂ) * m ρ * Real.exp (s * M ρ)
      ∧ (s : ℂ) * Complex.I * ((s : ℂ) * m ρ * Real.exp (s * M ρ))
          = Complex.I * m ρ * Real.exp (s * M ρ) := by
  obtain ⟨h1, h2⟩ := CFT.BridgeTwist.system_reduce (m ρ)
    (Real.exp (s * M ρ)) s hs
  exact ⟨CFT.BridgeTwist.zero_mode M m s ρ hM, h1, h2⟩

/-- 種類：組立て定理（両符号のゼロモードの一意性）。
    強さ：実関数 f が微分方程式 f′ = s·m·f を全点でみたすという
    形を与えた上での主張。縮約の同定は型に含めない。
    仮定：全点で M の微分が m であり、f の微分が s·m·f である。
    結論：f·exp(−sM) は定数であり、f は一点の値で決まる。
    特に一点で消えれば全点で消え、一点で消えなければ全点で
    消えない。 -/
theorem zero_mode_unique_both_signs
    {M m f : ℝ → ℝ} {s : ℝ}
    (hM : ∀ x, HasDerivAt M (m x) x)
    (hf : ∀ x, HasDerivAt f (s * m x * f x) x) (y : ℝ) :
    f y * Real.exp (-s * M y) = f 0 * Real.exp (-s * M 0)
      ∧ (f 0 = 0 → f y = 0)
      ∧ (f 0 ≠ 0 → f y ≠ 0) := by
  have hg : ∀ x, HasDerivAt (fun x => f x * Real.exp (-s * M x)) 0 x := by
    intro x
    have hexp : HasDerivAt (fun x => Real.exp (-s * M x))
        (-s * m x * Real.exp (-s * M x)) x := by
      have h := ((hM x).const_mul (-s)).exp
      convert h using 1
      ring
    have h := (hf x).mul hexp
    convert h using 1
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) y 0
  simp only at hc
  refine ⟨hc, fun h0 => ?_, fun h0 hy => ?_⟩
  · rw [h0, zero_mul] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h (Real.exp_ne_zero _)
  · rw [hy, zero_mul] at hc
    exact (mul_ne_zero h0 (Real.exp_ne_zero _)) hc.symm

/-- 種類：組立て定理（両符号の局在）。
    強さ：実関数 M、m についての主張。区間 [a, b] が首であり、
    減衰する向きが帽子を指すことの同定は型に含めない。
    仮定：a ≤ b、全点で M の微分が m であり、区間 [a, b] 上で
    m0 ≤ −s·m であること。
    結論：比の二乗 (exp(sM b)/exp(sM a))² は
    exp(−2m0(b − a)) 以下である。s = −1 では m ≥ m0 が、
    s = 1 では m ≤ −m0 がこの仮定になる。 -/
theorem zero_mode_localization_both_signs
    {M m : ℝ → ℝ} {s a b m0 : ℝ} (hab : a ≤ b)
    (hMall : ∀ x, HasDerivAt M (m x) x)
    (hm : ∀ x ∈ Set.Icc a b, m0 ≤ -(s * m x)) :
    (Real.exp (s * M b) / Real.exp (s * M a)) ^ 2
      ≤ Real.exp (-2 * (m0 * (b - a))) := by
  have hratio : (Real.exp (s * M b) / Real.exp (s * M a)) ^ 2
      = Real.exp (-2 * ((-s * M b) - (-s * M a))) := by
    rw [← Real.exp_sub, pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hratio]
  have hderiv : ∀ x, HasDerivAt (fun x => -s * M x) (-(s * m x)) x := by
    intro x
    have h := (hMall x).const_mul (-s)
    convert h using 1
    ring
  exact CFT.BridgeTwist.localization (fun x => -s * M x)
    (fun x => -(s * m x)) a b m0 hab hderiv hm

end CFT.TwistZeroModeAssembly
