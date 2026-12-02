import CFT.Junction.E2DiffREquation

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第6段 (E2-2c-6) (2026-11-23 夜間): Ω・W 方程式の u 微分
  (正則性ブートストラップの第2段)。

  E2-2c-5 で r 方程式 Duv r = rhsR を u で微分し、1 階微分 p := Du r が
  線形 Goursat 系を満たすことを示した。同じ段取りで残りの 2 本の方程式を
  微分する:
  (a) W 方程式 Duv W = rhsW(Om, W, r) = (1/2)·Om·W·(1−W²)/r²。
      q := Du W と置くと Duv q = c_Om·Du Om + c_W·Du W + c_r·Du r
      (係数は場の値だけの有理式)。角 (0,0) では Du Om = Du r = 0、
      Du W = 1/√2 なので Duv q (0,0) = 1/(2√2)。
  (b) Ω 方程式 Duv Om = rhsOm(Om, Ou, Ov, ruv, r, W)
      = Ou·Ov/Om − 2·Om·ruv/r − Om²·(1−W²)²/r⁴。
      s := Du Om と置くと Duv s は Du Om・Duu Om・Duv Om・Duv(Du r)・
      Du r・Du W の線形結合 (係数は場の値だけの有理式)。
      ruv スロットの u 微分は E2-2c-5 の e2_diff_r_eq で与えられる。
      角 (0,0) では Du Om = Dv Om = Du r = 0 かつ Duv(Du r) = 0
      (e2_diff_r_corner) なので、Duu Om・Duv Om の値は要らず
      Duv s (0,0) = 0。

  すなわち 1 階微分 (p, q, s) はすべて同じ形の線形 Goursat 系を満たし、
  角では Duv p = Duv s = 0、Duv q = 1/(2√2) と値が決まる。
  これがブートストラップの第2段である。

  数値・代数の照合: sympy (/tmp/e2_2c6_check.py) で偏微分 9 件・
  角の値 (W: √2/4 = 1/(2√2)、Om: 各項に 0 因子) を確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
  残り: 微分した系の一意性・伝播への組立て (すなわち C² 性そのものの導出)、
  内部での D̃ < 0 の符号の解析的な証明。
-/

namespace CFT.E2

/-- rhsW の Om 偏微分。 -/
theorem e2_rhsW_partial_Om {Om W r : ℝ} :
    deriv (fun x => CFT.Wedge.rhsW x W r) Om
      = (1 / 2) * W * (1 - W ^ 2) / r ^ 2 := by
  have hfun : (fun x => CFT.Wedge.rhsW x W r)
      = fun x => ((1 / 2) * W * (1 - W ^ 2) / r ^ 2) * x := by
    funext x
    show (1 / 2) * x * W * (1 - W ^ 2) / r ^ 2
        = ((1 / 2) * W * (1 - W ^ 2) / r ^ 2) * x
    ring
  have h : HasDerivAt (fun x => ((1 / 2) * W * (1 - W ^ 2) / r ^ 2) * x)
      ((1 / 2) * W * (1 - W ^ 2) / r ^ 2) Om := by
    simpa only [mul_one] using
      ((hasDerivAt_id' Om).const_mul ((1 / 2) * W * (1 - W ^ 2) / r ^ 2))
  rw [hfun, h.deriv]

/-- rhsW の W 偏微分。 -/
theorem e2_rhsW_partial_W {Om W r : ℝ} :
    deriv (fun x => CFT.Wedge.rhsW Om x r) W
      = (1 / 2) * Om * (1 - 3 * W ^ 2) / r ^ 2 := by
  have hfun : (fun x => CFT.Wedge.rhsW Om x r)
      = fun x => ((1 / 2) * Om / r ^ 2) * (x - x ^ 3) := by
    funext x
    show (1 / 2) * Om * x * (1 - x ^ 2) / r ^ 2
        = ((1 / 2) * Om / r ^ 2) * (x - x ^ 3)
    ring
  have h1 : HasDerivAt (fun x => x ^ 3) (3 * W ^ 2) W := by
    simpa using (hasDerivAt_id' W).pow 3
  have hsub : HasDerivAt (fun x => x - x ^ 3) (1 - 3 * W ^ 2) W :=
    (hasDerivAt_id' W).sub h1
  have h : HasDerivAt (fun x => ((1 / 2) * Om / r ^ 2) * (x - x ^ 3))
      ((1 / 2) * Om / r ^ 2 * (1 - 3 * W ^ 2)) W :=
    hsub.const_mul ((1 / 2) * Om / r ^ 2)
  rw [hfun, h.deriv]
  ring

/-- rhsW の r 偏微分。 -/
theorem e2_rhsW_partial_r {Om W r : ℝ} (hr : r ≠ 0) :
    deriv (fun x => CFT.Wedge.rhsW Om W x) r
      = -Om * W * (1 - W ^ 2) / r ^ 3 := by
  have hfun : (fun x => CFT.Wedge.rhsW Om W x)
      = fun x => ((1 / 2) * Om * W * (1 - W ^ 2)) / x ^ 2 := by
    funext x
    show (1 / 2) * Om * W * (1 - W ^ 2) / x ^ 2
        = ((1 / 2) * Om * W * (1 - W ^ 2)) / x ^ 2
    ring
  have h : HasDerivAt (fun x => ((1 / 2) * Om * W * (1 - W ^ 2)) / x ^ 2) _ r :=
    (hasDerivAt_const r ((1 / 2) * Om * W * (1 - W ^ 2))).div
      ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr)
  rw [hfun, h.deriv]
  field_simp
  ring

/-- rhsW の 3 変数合成の鎖則。 -/
theorem e2_rhsW_chain_rule {a b c : ℝ → ℝ} {u₀ : ℝ}
    (ha : DifferentiableAt ℝ a u₀) (hb : DifferentiableAt ℝ b u₀)
    (hc : DifferentiableAt ℝ c u₀) (hc0 : c u₀ ≠ 0) :
    deriv (fun u => CFT.Wedge.rhsW (a u) (b u) (c u)) u₀
      = ((1 / 2) * (b u₀) * (1 - (b u₀) ^ 2) / (c u₀) ^ 2) * deriv a u₀
        + ((1 / 2) * (a u₀) * (1 - 3 * (b u₀) ^ 2) / (c u₀) ^ 2) * deriv b u₀
        + (-(a u₀) * (b u₀) * (1 - (b u₀) ^ 2) / (c u₀) ^ 3) * deriv c u₀ := by
  have hfun : (fun u => CFT.Wedge.rhsW (a u) (b u) (c u))
      = fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2)) / (c u) ^ 2 := by
    funext u
    show (1 / 2) * (a u) * (b u) * (1 - (b u) ^ 2) / (c u) ^ 2
        = (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2)) / (c u) ^ 2
    ring
  have hb2 : HasDerivAt (fun u => (b u) ^ 2) _ u₀ := (hb.hasDerivAt).pow 2
  have h1m : HasDerivAt (fun u => 1 - (b u) ^ 2) _ u₀ := hb2.const_sub 1
  have hprod : HasDerivAt (fun u => (b u) * (1 - (b u) ^ 2)) _ u₀ :=
    hb.hasDerivAt.mul h1m
  have hmul : HasDerivAt (fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2))) _ u₀ :=
    ((ha.hasDerivAt).const_mul (1 / 2)).mul hprod
  have h : HasDerivAt (fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2))
      / (c u) ^ 2) _ u₀ :=
    hmul.div ((hc.hasDerivAt).pow 2) (pow_ne_zero 2 hc0)
  rw [hfun, h.deriv]
  field_simp
  ring

/-- 鎖則のウェッジのスライスへの特殊化。 -/
theorem e2_rhsW_chain_rule_wedge {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    deriv (fun u' => CFT.Wedge.rhsW (F.Om u' v) (F.W u' v) (F.r u' v)) u
      = ((1 / 2) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 2)
          * CFT.Wedge.Du F.Om u v
        + ((1 / 2) * (F.Om u v) * (1 - 3 * (F.W u v) ^ 2) / (F.r u v) ^ 2)
          * CFT.Wedge.Du F.W u v
        + (-(F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.r u v :=
  e2_rhsW_chain_rule hOm hW hr hr0

/-- W 方程式を u で微分した方程式 (q := Du W の混合微分)。 -/
theorem e2_diff_W_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') u v
      = ((1 / 2) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 2)
          * CFT.Wedge.Du F.Om u v
        + ((1 / 2) * (F.Om u v) * (1 - 3 * (F.W u v) ^ 2) / (F.r u v) ^ 2)
          * CFT.Wedge.Du F.W u v
        + (-(F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.r u v := by
  have hstep1 : CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') u v
      = deriv (fun u' => CFT.Wedge.Duv F.W u' v) u := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.W u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.W u' v) :=
      funext fun u' => hCommW u'
    show deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.W u'' v'') u' v) u
        = deriv (fun u' => CFT.Wedge.Duv F.W u' v) u
    rw [hfun]
  have hstep2 : deriv (fun u' => CFT.Wedge.Duv F.W u' v) u
      = deriv (fun u' => CFT.Wedge.rhsW (F.Om u' v) (F.W u' v) (F.r u' v)) u := by
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall fun u' => (hev u' v).2.2
  rw [hstep1, hstep2]
  exact e2_rhsW_chain_rule_wedge hOm hW hr hr0

/-- 角 (0,0) での評価: Duv (Du W) = 1/(2√2)。 -/
theorem e2_diff_W_corner {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.W u' 0)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') 0 0
      = (1 / 2) * (1 / Real.sqrt 2) := by
  have hr0 : F.r 0 0 ≠ 0 := by
    rw [(CFT.WedgeCorner.data_values hdata).1]
    norm_num
  have h := e2_diff_W_eq hev hCommW hOm hW hr hr0
  rw [h, CFT.WedgeCorner.data_r_u hdata, CFT.WedgeCorner.data_W_u hdata,
    CFT.WedgeCorner.data_Om_u hdata,
    (CFT.WedgeCorner.data_values hdata).1,
    (CFT.WedgeCorner.data_values hdata).2.1,
    (CFT.WedgeCorner.data_values hdata).2.2]
  norm_num

/-- 角での評価の C² 版: 帽子光線に沿って W が C² なら hCommW は要らない。 -/
theorem e2_diff_W_corner_of_c2 {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hC2W : ∀ u', ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.W p.1 p.2) (u', 0))
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') 0 0
      = (1 / 2) * (1 / Real.sqrt 2) := by
  apply e2_diff_W_corner hdata hev _ hOm hW hr
  intro u'
  exact e2_mixed_partial_comm (hC2W u')

/-- rhsOm の Om 偏微分。 -/
theorem e2_rhsOm_partial_Om {Om Ou Ov ruv r W : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    deriv (fun x => CFT.Wedge.rhsOm x Ou Ov ruv r W) Om
      = -Ou * Ov / Om ^ 2 - 2 * ruv / r - 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 4 := by
  have hfun : (fun x => CFT.Wedge.rhsOm x Ou Ov ruv r W)
      = fun x => Ou * Ov / x - (2 * ruv / r) * x - ((1 - W ^ 2) ^ 2 / r ^ 4) * x ^ 2 := by
    funext x
    show Ou * Ov / x - 2 * x * ruv / r - x ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
        = Ou * Ov / x - (2 * ruv / r) * x - ((1 - W ^ 2) ^ 2 / r ^ 4) * x ^ 2
    ring
  have h1 : HasDerivAt (fun x => Ou * Ov / x) _ Om :=
    (hasDerivAt_const Om (Ou * Ov)).div (hasDerivAt_id' Om) hOm
  have h2 : HasDerivAt (fun x => (2 * ruv / r) * x) _ Om :=
    (hasDerivAt_id' Om).const_mul (2 * ruv / r)
  have h3 : HasDerivAt (fun x => ((1 - W ^ 2) ^ 2 / r ^ 4) * x ^ 2) _ Om :=
    ((hasDerivAt_id' Om).pow 2).const_mul ((1 - W ^ 2) ^ 2 / r ^ 4)
  have h : HasDerivAt (fun x => Ou * Ov / x - (2 * ruv / r) * x
      - ((1 - W ^ 2) ^ 2 / r ^ 4) * x ^ 2) _ Om := (h1.sub h2).sub h3
  rw [hfun, h.deriv]
  field_simp
  ring

/-- rhsOm の Ou 偏微分。 -/
theorem e2_rhsOm_partial_Ou {Om Ou Ov ruv r W : ℝ} :
    deriv (fun x => CFT.Wedge.rhsOm Om x Ov ruv r W) Ou = Ov / Om := by
  have hfun : (fun x => CFT.Wedge.rhsOm Om x Ov ruv r W)
      = fun x => (Ov / Om) * x - (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) := by
    funext x
    show x * Ov / Om - 2 * Om * ruv / r - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
        = (Ov / Om) * x - (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
    ring
  have h : HasDerivAt (fun x => (Ov / Om) * x
      - (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)) (Ov / Om) Ou := by
    simpa only [mul_one] using
      (((hasDerivAt_id' Ou).const_mul (Ov / Om)).sub_const
        (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4))
  rw [hfun, h.deriv]

/-- rhsOm の Ov 偏微分。 -/
theorem e2_rhsOm_partial_Ov {Om Ou Ov ruv r W : ℝ} :
    deriv (fun x => CFT.Wedge.rhsOm Om Ou x ruv r W) Ov = Ou / Om := by
  have hfun : (fun x => CFT.Wedge.rhsOm Om Ou x ruv r W)
      = fun x => (Ou / Om) * x - (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) := by
    funext x
    show Ou * x / Om - 2 * Om * ruv / r - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
        = (Ou / Om) * x - (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
    ring
  have h : HasDerivAt (fun x => (Ou / Om) * x
      - (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)) (Ou / Om) Ov := by
    simpa only [mul_one] using
      (((hasDerivAt_id' Ov).const_mul (Ou / Om)).sub_const
        (2 * Om * ruv / r + Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4))
  rw [hfun, h.deriv]

/-- rhsOm の ruv 偏微分。 -/
theorem e2_rhsOm_partial_ruv {Om Ou Ov ruv r W : ℝ} :
    deriv (fun x => CFT.Wedge.rhsOm Om Ou Ov x r W) ruv = -2 * Om / r := by
  have hfun : (fun x => CFT.Wedge.rhsOm Om Ou Ov x r W)
      = fun x => (Ou * Ov / Om - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) - (2 * Om / r) * x := by
    funext x
    show Ou * Ov / Om - 2 * Om * x / r - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
        = (Ou * Ov / Om - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) - (2 * Om / r) * x
    ring
  have h : HasDerivAt (fun x => (Ou * Ov / Om - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
      - (2 * Om / r) * x) (-(2 * Om / r)) ruv := by
    simpa only [mul_one, neg_div, neg_mul] using
      (((hasDerivAt_id' ruv).const_mul (2 * Om / r)).const_sub
        (Ou * Ov / Om - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4))
  rw [hfun, h.deriv]
  ring

/-- rhsOm の r 偏微分。 -/
theorem e2_rhsOm_partial_r {Om Ou Ov ruv r W : ℝ} (hr : r ≠ 0) :
    deriv (fun x => CFT.Wedge.rhsOm Om Ou Ov ruv x W) r
      = 2 * Om * ruv / r ^ 2 + 4 * Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 5 := by
  have hfun : (fun x => CFT.Wedge.rhsOm Om Ou Ov ruv x W)
      = fun x => (Ou * Ov / Om) - (2 * Om * ruv) / x
          - (Om ^ 2 * (1 - W ^ 2) ^ 2) / x ^ 4 := by
    funext x
    show Ou * Ov / Om - 2 * Om * ruv / x - Om ^ 2 * (1 - W ^ 2) ^ 2 / x ^ 4
        = (Ou * Ov / Om) - (2 * Om * ruv) / x - (Om ^ 2 * (1 - W ^ 2) ^ 2) / x ^ 4
    ring
  have h1 : HasDerivAt (fun x => (2 * Om * ruv) / x) _ r :=
    (hasDerivAt_const r (2 * Om * ruv)).div (hasDerivAt_id' r) hr
  have h2 : HasDerivAt (fun x => (Om ^ 2 * (1 - W ^ 2) ^ 2) / x ^ 4) _ r :=
    (hasDerivAt_const r (Om ^ 2 * (1 - W ^ 2) ^ 2)).div
      ((hasDerivAt_id' r).pow 4) (pow_ne_zero 4 hr)
  have h : HasDerivAt (fun x => (Ou * Ov / Om) - (2 * Om * ruv) / x
      - (Om ^ 2 * (1 - W ^ 2) ^ 2) / x ^ 4) _ r :=
    ((hasDerivAt_const r (Ou * Ov / Om)).sub h1).sub h2
  rw [hfun, h.deriv]
  field_simp
  ring

/-- rhsOm の W 偏微分。 -/
theorem e2_rhsOm_partial_W {Om Ou Ov ruv r W : ℝ} :
    deriv (fun x => CFT.Wedge.rhsOm Om Ou Ov ruv r x) W
      = 4 * Om ^ 2 * W * (1 - W ^ 2) / r ^ 4 := by
  have hfun : (fun x => CFT.Wedge.rhsOm Om Ou Ov ruv r x)
      = fun x => (Ou * Ov / Om - 2 * Om * ruv / r) - (Om ^ 2 / r ^ 4) * (1 - x ^ 2) ^ 2 := by
    funext x
    show Ou * Ov / Om - 2 * Om * ruv / r - Om ^ 2 * (1 - x ^ 2) ^ 2 / r ^ 4
        = (Ou * Ov / Om - 2 * Om * ruv / r) - (Om ^ 2 / r ^ 4) * (1 - x ^ 2) ^ 2
    ring
  have h1 : HasDerivAt (fun x => 1 - x ^ 2) _ W :=
    ((hasDerivAt_id' W).pow 2).const_sub 1
  have h2 : HasDerivAt (fun x => (1 - x ^ 2) ^ 2) _ W := h1.pow 2
  have h3 : HasDerivAt (fun x => (Om ^ 2 / r ^ 4) * (1 - x ^ 2) ^ 2) _ W :=
    h2.const_mul (Om ^ 2 / r ^ 4)
  have h : HasDerivAt (fun x => (Ou * Ov / Om - 2 * Om * ruv / r)
      - (Om ^ 2 / r ^ 4) * (1 - x ^ 2) ^ 2) _ W :=
    h3.const_sub (Ou * Ov / Om - 2 * Om * ruv / r)
  rw [hfun, h.deriv]
  field_simp
  ring

/-- rhsOm の 6 変数合成の鎖則。 -/
theorem e2_rhsOm_chain_rule {a b c d e f : ℝ → ℝ} {u₀ : ℝ}
    (ha : DifferentiableAt ℝ a u₀) (hb : DifferentiableAt ℝ b u₀)
    (hc : DifferentiableAt ℝ c u₀) (hd : DifferentiableAt ℝ d u₀)
    (he : DifferentiableAt ℝ e u₀) (hf : DifferentiableAt ℝ f u₀)
    (ha0 : a u₀ ≠ 0) (he0 : e u₀ ≠ 0) :
    deriv (fun u => CFT.Wedge.rhsOm (a u) (b u) (c u) (d u) (e u) (f u)) u₀
      = (-(b u₀) * (c u₀) / (a u₀) ^ 2 - 2 * (d u₀) / (e u₀)
          - 2 * (a u₀) * (1 - (f u₀) ^ 2) ^ 2 / (e u₀) ^ 4) * deriv a u₀
        + ((c u₀) / (a u₀)) * deriv b u₀
        + ((b u₀) / (a u₀)) * deriv c u₀
        + (-2 * (a u₀) / (e u₀)) * deriv d u₀
        + (2 * (a u₀) * (d u₀) / (e u₀) ^ 2
            + 4 * (a u₀) ^ 2 * (1 - (f u₀) ^ 2) ^ 2 / (e u₀) ^ 5) * deriv e u₀
        + (4 * (a u₀) ^ 2 * (f u₀) * (1 - (f u₀) ^ 2) / (e u₀) ^ 4) * deriv f u₀ := by
  have hfun : (fun u => CFT.Wedge.rhsOm (a u) (b u) (c u) (d u) (e u) (f u))
      = fun u => (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
          - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4 := by
    funext u
    show (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
        - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4
        = (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
          - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4
    ring
  have hbc : HasDerivAt (fun u => (b u) * (c u)) _ u₀ :=
    hb.hasDerivAt.mul hc.hasDerivAt
  have hterm1 : HasDerivAt (fun u => (b u) * (c u) / (a u)) _ u₀ :=
    hbc.div ha.hasDerivAt ha0
  have hterm2 : HasDerivAt (fun u => 2 * (a u) * (d u) / (e u)) _ u₀ :=
    (((ha.hasDerivAt).const_mul 2).mul hd.hasDerivAt).div he.hasDerivAt he0
  have hf2 : HasDerivAt (fun u => (f u) ^ 2) _ u₀ := (hf.hasDerivAt).pow 2
  have h1m : HasDerivAt (fun u => 1 - (f u) ^ 2) _ u₀ := hf2.const_sub 1
  have h1sq : HasDerivAt (fun u => (1 - (f u) ^ 2) ^ 2) _ u₀ := h1m.pow 2
  have ha2 : HasDerivAt (fun u => (a u) ^ 2) _ u₀ := (ha.hasDerivAt).pow 2
  have hnum : HasDerivAt (fun u => (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2) _ u₀ :=
    ha2.mul h1sq
  have he4 : HasDerivAt (fun u => (e u) ^ 4) _ u₀ := (he.hasDerivAt).pow 4
  have hterm3 : HasDerivAt (fun u => (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4) _ u₀ :=
    hnum.div he4 (pow_ne_zero 4 he0)
  have h : HasDerivAt (fun u => (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
      - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4) _ u₀ :=
    (hterm1.sub hterm2).sub hterm3
  rw [hfun, h.deriv]
  field_simp
  ring

/-- 鎖則のウェッジのスライスへの特殊化。ruv スロットの u 微分は
    `deriv (fun u' => Duv F.r u' v) u` の形のまま残す
    (e2_diff_Om_eq で hComm_r により Duv (Du r) に読み替える)。 -/
theorem e2_rhsOm_chain_rule_wedge {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hOm0 : F.Om u v ≠ 0) (hr0 : F.r u v ≠ 0) :
    deriv (fun u' => CFT.Wedge.rhsOm (F.Om u' v) (CFT.Wedge.Du F.Om u' v)
        (CFT.Wedge.Dv F.Om u' v) (CFT.Wedge.Duv F.r u' v) (F.r u' v) (F.W u' v)) u
      = (-(CFT.Wedge.Du F.Om u v) * (CFT.Wedge.Dv F.Om u v) / (F.Om u v) ^ 2
          - 2 * (CFT.Wedge.Duv F.r u v) / (F.r u v)
          - 2 * (F.Om u v) * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
          * CFT.Wedge.Du F.Om u v
        + ((CFT.Wedge.Dv F.Om u v) / (F.Om u v)) * CFT.Wedge.Duu F.Om u v
        + ((CFT.Wedge.Du F.Om u v) / (F.Om u v)) * CFT.Wedge.Duv F.Om u v
        + (-2 * (F.Om u v) / (F.r u v))
          * deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
        + (2 * (F.Om u v) * (CFT.Wedge.Duv F.r u v) / (F.r u v) ^ 2
            + 4 * (F.Om u v) ^ 2 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 5)
          * CFT.Wedge.Du F.r u v
        + (4 * (F.Om u v) ^ 2 * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 4)
          * CFT.Wedge.Du F.W u v :=
  e2_rhsOm_chain_rule hOm hDuuOm hDvOm hDuvr hr hW hOm0 hr0

/-- Ω 方程式を u で微分した方程式 (s := Du Om の混合微分)。
    ruv スロットは E2-2c-5 の e2_diff_r_eq で与えられる Duv (Du r) の形。 -/
theorem e2_diff_Om_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v
      = (-(CFT.Wedge.Du F.Om u v) * (CFT.Wedge.Dv F.Om u v) / (F.Om u v) ^ 2
          - 2 * (CFT.Wedge.Duv F.r u v) / (F.r u v)
          - 2 * (F.Om u v) * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
          * CFT.Wedge.Du F.Om u v
        + ((CFT.Wedge.Dv F.Om u v) / (F.Om u v)) * CFT.Wedge.Duu F.Om u v
        + ((CFT.Wedge.Du F.Om u v) / (F.Om u v)) * CFT.Wedge.Duv F.Om u v
        + (-2 * (F.Om u v) / (F.r u v))
          * CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
        + (2 * (F.Om u v) * (CFT.Wedge.Duv F.r u v) / (F.r u v) ^ 2
            + 4 * (F.Om u v) ^ 2 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 5)
          * CFT.Wedge.Du F.r u v
        + (4 * (F.Om u v) ^ 2 * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 4)
          * CFT.Wedge.Du F.W u v := by
  have hstep1 : CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v
      = deriv (fun u' => CFT.Wedge.Duv F.Om u' v) u := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.Om u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.Om u' v) :=
      funext fun u' => hCommOm u'
    show deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.Om u'' v'') u' v) u
        = deriv (fun u' => CFT.Wedge.Duv F.Om u' v) u
    rw [hfun]
  have hstep2 : deriv (fun u' => CFT.Wedge.Duv F.Om u' v) u
      = deriv (fun u' => CFT.Wedge.rhsOm (F.Om u' v) (CFT.Wedge.Du F.Om u' v)
          (CFT.Wedge.Dv F.Om u' v) (CFT.Wedge.Duv F.r u' v) (F.r u' v)
          (F.W u' v)) u := by
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall fun u' => (hev u' v).2.1
  have hstep3 : deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
      = CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.r u' v) :=
      funext fun u' => hComm_r u'
    show deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
        = deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v) u
    rw [hfun]
  rw [hstep1, hstep2,
    e2_rhsOm_chain_rule_wedge hOm hDuuOm hDvOm hDuvr hr hW hOm0 hr0, hstep3]

/-- 角 (0,0) での評価: Duv (Du Om) = 0。
    Duu Om・Duv Om の値は要らない (係数が 0 になるため)。 -/
theorem e2_diff_Om_corner {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hcon : CFT.Wedge.WedgeConstraints F)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.Om u' 0)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.r u' 0)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' 0) 0)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' 0) 0)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' 0) 0)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') 0 0 = 0 := by
  have hr0 : F.r 0 0 ≠ 0 := by
    rw [(CFT.WedgeCorner.data_values hdata).1]
    norm_num
  have hOm0 : F.Om 0 0 ≠ 0 := by
    rw [(CFT.WedgeCorner.data_values hdata).2.1]
    norm_num
  have h := e2_diff_Om_eq hev hCommOm hComm_r hOm hDuuOm hDvOm hDuvr hr hW hr0 hOm0
  have hrc := e2_diff_r_corner hdata hev hcon hComm_r hOm hW hr hDu hDv
  rw [h, hrc, CFT.WedgeCorner.data_r_u hdata, CFT.WedgeCorner.data_W_u hdata,
    CFT.WedgeCorner.data_Om_u hdata, CFT.WedgeCorner.data_Om_v hdata,
    (CFT.WedgeCorner.data_values hdata).1,
    (CFT.WedgeCorner.data_values hdata).2.1,
    (CFT.WedgeCorner.data_values hdata).2.2]
  norm_num

/-- 角での評価の C² 版: 帽子光線に沿って Om・r が C² なら交換の仮定は要らない。 -/
theorem e2_diff_Om_corner_of_c2 {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hcon : CFT.Wedge.WedgeConstraints F)
    (hC2Om : ∀ u', ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.Om p.1 p.2) (u', 0))
    (hC2r : ∀ u', ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (u', 0))
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' 0) 0)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' 0) 0)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' 0) 0)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') 0 0 = 0 := by
  apply e2_diff_Om_corner hdata hev hcon _ _ hOm hDuuOm hDvOm hDuvr hr hW hDu hDv
  · intro u'
    exact e2_mixed_partial_comm (hC2Om u')
  · intro u'
    exact e2_mixed_partial_comm (hC2r u')

/-- まとめ: 角での 1 階微分の混合微分の値 (W: 1/(2√2)、Om: 0)。 -/
theorem e2_diff_omw_corners {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hcon : CFT.Wedge.WedgeConstraints F)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.W u' 0)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.Om u' 0)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.r u' 0)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' 0) 0)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' 0) 0)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' 0) 0)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') 0 0
        = (1 / 2) * (1 / Real.sqrt 2)
      ∧ CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') 0 0 = 0 :=
  ⟨e2_diff_W_corner hdata hev hCommW hOm hW hr,
    e2_diff_Om_corner hdata hev hcon hCommOm hComm_r hOm hDuuOm hDvOm hDuvr hr hW hDu hDv⟩

end CFT.E2
