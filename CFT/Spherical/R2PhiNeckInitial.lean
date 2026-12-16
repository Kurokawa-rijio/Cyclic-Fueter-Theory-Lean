import CFT.Junction.E2NeckDataUniqueness
import CFT.Spherical.R2OmegaVv
import CFT.Spherical.R2PhiHatDomination

/-
  PHI-0.94-d2b1b1b4 :
  自由ジェットの u-輸送 (R2PhiJetTransport) の初期データの Lean 化。

  物理: 球対称 EYM くさびの首光線 u = 0 上では Ω(0,v) = sech²(v/√2)、
  W(0,v) = 0。輸送 ODE の初期値として要る二階 v 微分は
    Ω_vv(0,v) = sech²(v/√2)·(3 tanh²(v/√2) − 1),  W_vv(0,v) = 0。
  既存の e2_neckOm_hasDerivAt (一階) と e2_tanh_scaled_hasDerivAt から
  積の微分で組み立てる。sech² = 1 − tanh² は tanh_sq_eq。
  R2OmegaVv.neckOvv の形 (2 sinh²−1)/cosh⁴ との一致も示す。
  符号は tanh² < 1/3 と同値 (v = 0.87, 0.885 では tanh² ≈ 0.300, 0.308
  で負。50 桁 mpmath: Ω_vv(0,0.87) ≈ −0.06989727703003880、
  Ω_vv(0,0.885) ≈ −0.05218915058211289。数値は診断で証明には使わない)。
  sympy で二階微分の恒等式と neckOvv 形の一致は差 0。
  残り: d2b1b1b5 (輸送の区間積分による対角ジェットの認定、重い)。
-/

namespace CFT.R2PhiNeckInitial

/-- neckOm = 1 − tanh²(v/√2) (sech² の形)。 -/
theorem neckOm_eq_one_sub_tanh_sq (v : ℝ) :
    CFT.Wedge.neckOm v = 1 - Real.tanh (v / Real.sqrt 2) ^ 2 := by
  have h := CFT.R2PhiHatDomination.tanh_sq_eq (x := v / Real.sqrt 2)
  simp only [CFT.Wedge.neckOm]
  rw [eq_sub_iff_add_eq, ← one_div]
  linarith

/-- deriv neckOm の関数としての表示。 -/
theorem deriv_neckOm_eq :
    deriv CFT.Wedge.neckOm
      = fun v => -Real.sqrt 2 * Real.tanh (v / Real.sqrt 2)
          * CFT.Wedge.neckOm v :=
  funext fun v => CFT.E2.e2_deriv_neckOm v

/-- 初期データ Ω_vv(0,v): deriv neckOm の微分係数は
    neckOm v · (3 tanh²(v/√2) − 1)。 -/
theorem hasDerivAt_deriv_neckOm (v : ℝ) :
    HasDerivAt (deriv CFT.Wedge.neckOm)
      (CFT.Wedge.neckOm v * (3 * Real.tanh (v / Real.sqrt 2) ^ 2 - 1)) v := by
  have hprod := (CFT.E2.e2_tanh_scaled_hasDerivAt v).mul
    (CFT.E2.e2_neckOm_hasDerivAt v)
  have hs := hprod.const_mul (-Real.sqrt 2)
  rw [deriv_neckOm_eq]
  have hev : (fun x => -Real.sqrt 2 * Real.tanh (x / Real.sqrt 2)
        * CFT.Wedge.neckOm x)
      =ᶠ[nhds v] fun x => -Real.sqrt 2
        * (Real.tanh (x / Real.sqrt 2) * CFT.Wedge.neckOm x) := by
    filter_upwards with x
    ring
  have hs2 := hs.congr_of_eventuallyEq hev
  apply hs2.congr_deriv
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel hne
  have hneck := neckOm_eq_one_sub_tanh_sq v
  linear_combination
    (-(CFT.Wedge.neckOm v ^ 2)) * h1
    + (Real.tanh (v / Real.sqrt 2) ^ 2 * CFT.Wedge.neckOm v) * h2
    - CFT.Wedge.neckOm v * hneck

/-- 初期データの deriv 形。 -/
theorem deriv_deriv_neckOm (v : ℝ) :
    deriv (deriv CFT.Wedge.neckOm) v
      = CFT.Wedge.neckOm v * (3 * Real.tanh (v / Real.sqrt 2) ^ 2 - 1) :=
  (hasDerivAt_deriv_neckOm v).deriv

/-- 角での値: Ω_vv(0,0) = −1。 -/
theorem deriv_deriv_neckOm_zero :
    deriv (deriv CFT.Wedge.neckOm) 0 = -1 := by
  rw [deriv_deriv_neckOm]
  simp [CFT.Wedge.neckOm]

/-- R2OmegaVv.neckOvv の形との一致。 -/
theorem neckOvv_eq (v : ℝ) :
    CFT.R2OmegaVv.neckOvv v
      = CFT.Wedge.neckOm v * (3 * Real.tanh (v / Real.sqrt 2) ^ 2 - 1) := by
  have hc : Real.cosh (v / Real.sqrt 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hcs : Real.cosh (v / Real.sqrt 2) ^ 2
      - Real.sinh (v / Real.sqrt 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  simp only [CFT.R2OmegaVv.neckOvv, CFT.Wedge.neckOm, Real.tanh_eq_sinh_div_cosh, div_pow]
  rw [show Real.sinh (v / Real.sqrt 2) ^ 2
      = Real.cosh (v / Real.sqrt 2) ^ 2 - 1 from by linarith [hcs]]
  field_simp
  ring

/-- 符号判定: Ω_vv(0,v) < 0 ⟺ tanh²(v/√2) < 1/3。 -/
theorem deriv_deriv_neckOm_neg_iff (v : ℝ) :
    deriv (deriv CFT.Wedge.neckOm) v < 0
      ↔ Real.tanh (v / Real.sqrt 2) ^ 2 < 1 / 3 := by
  rw [deriv_deriv_neckOm]
  have hpos : 0 < CFT.Wedge.neckOm v := CFT.E2.e2_neckOm_pos v
  constructor
  · intro h
    have h1 : 3 * Real.tanh (v / Real.sqrt 2) ^ 2 - 1 < 0 := by
      by_contra hc
      push_neg at hc
      exact not_lt_of_ge (mul_nonneg hpos.le hc) h
    linarith
  · intro h
    apply mul_neg_of_pos_of_neg hpos
    linarith

/-- W 側の初期データ: 首で恒等的に 0 な W の v 二階微分は 0。 -/
theorem wvv_neck_zero {W : ℝ → ℝ → ℝ}
    (hW : ∀ v, W 0 v = 0) (v : ℝ) :
    deriv (deriv (fun v' => W 0 v')) v = 0 := by
  have hfun : (fun v' => W 0 v') = fun _ => (0 : ℝ) := funext hW
  rw [hfun]
  simp

end CFT.R2PhiNeckInitial
