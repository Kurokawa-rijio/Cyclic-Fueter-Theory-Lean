import CFT.Junction.E2MixedPartials
import CFT.Spherical.WedgeCornerConditions

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第5段 (E2-2c-5) (2026-11-23 夜間): r 方程式の u 微分
  (正則性ブートストラップの第1段)。

  E2-2c-4 で混合偏微分の交換が「r の C² 性」一本に帰着した。残る核心は
  ウェッジ解そのものの C² 性 (発展方程式からの正則性の伝播) である。
  その第1段として、r の発展方程式 Duv r = rhsR を u で微分した方程式を
  導く。p := Du r と置くと、Duv p は p・Du Ω・Du W・(Du W)²・Duv r・Du r
  の線形結合 (係数は場の値だけの有理式) になる。すなわち 1 階微分は
  同じ形の線形 Goursat 系を満たし、これがブートストラップの骨格である。

  段取り:
  (1) rhsR の 5 変数についての偏微分の公式 (e2_rhsR_partial_*)。
  (2) 5 変数合成の鎖則 (e2_rhsR_chain_rule)。
  (3) ウェッジのスライスへの特殊化 (e2_rhsR_chain_rule_wedge)。
      deriv (fun u' => Dv F.r u' v) u = Duv F.r u v は Duv の定義そのもの、
      deriv (fun u' => Du F.r u' v) u = Duu F.r u v も定義そのもの。
  (4) 交換の仮定 (hComm: E2-2c-4 の e2_mixed_partial_comm が C² から与える形)
      のもとで Duv p = 鎖則の右辺 (e2_diff_r_eq)。
  (5) C_u 拘束で Duu r を消去した組立て形 (e2_diff_r_eq_cu)。
      Du Om の係数は c_Om − (Du r · Dv r)/(Ω·r) にずれる。
  (6) 角 (0,0) での評価: 1 階微分は W_u = 1/√2 を除いて 0、場の値は
      r = Ω = 1、W = 0 なので Duv p (0,0) = 0 (e2_diff_r_corner)。
      C² の仮定のもとでは hComm なしの版も付けた (e2_diff_r_corner_of_c2)。

  数値・代数の照合: sympy (/tmp/e2_2c5_check.py・check2.py) で偏微分 5 件・
  組立て形・鎖則の有限差分との一致 (誤差 8e-11) を確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
  残り: Ω・W の方程式の微分 (同じ段取り)、微分した系の一意性・
  伝播への組立て、内部での D̃ < 0 の符号の解析的な証明。
-/

namespace CFT.E2

/-- rhsR の Om 偏微分。 -/
theorem e2_rhsR_partial_Om {Om W ru rv r : ℝ} :
    deriv (fun x => CFT.Wedge.rhsR x W ru rv r) Om
      = (1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r := by
  have hfun : (fun x => CFT.Wedge.rhsR x W ru rv r)
      = fun x => ((1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r) * x - ru * rv / r := by
    funext x
    show (1 / 2) * x * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r
        = ((1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r) * x - ru * rv / r
    ring
  have h : HasDerivAt (fun x => ((1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r) * x
      - ru * rv / r) ((1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r) Om := by
    simpa only [mul_one] using
      (((hasDerivAt_id' Om).const_mul ((1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r)).sub_const
        (ru * rv / r))
  rw [hfun, h.deriv]

/-- rhsR の W 偏微分。 -/
theorem e2_rhsR_partial_W {Om W ru rv r : ℝ} (hr : r ≠ 0) :
    deriv (fun x => CFT.Wedge.rhsR Om x ru rv r) W
      = -2 * Om * W * (1 - W ^ 2) / r ^ 3 := by
  have hfun : (fun x => CFT.Wedge.rhsR Om x ru rv r)
      = fun x => ((1 / 2) * Om / r) * ((1 - x ^ 2) ^ 2 / r ^ 2 - 1) - ru * rv / r := by
    funext x
    show (1 / 2) * Om * ((1 - x ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r
        = ((1 / 2) * Om / r) * ((1 - x ^ 2) ^ 2 / r ^ 2 - 1) - ru * rv / r
    ring
  have h1 : HasDerivAt (fun x => 1 - x ^ 2) _ W :=
    ((hasDerivAt_id' W).pow 2).const_sub 1
  have h2 : HasDerivAt (fun x => (1 - x ^ 2) ^ 2) _ W := h1.pow 2
  have h3 : HasDerivAt (fun x => (1 - x ^ 2) ^ 2 / r ^ 2 - 1) _ W :=
    (h2.div_const (r ^ 2)).sub_const 1
  have h4 : HasDerivAt (fun x => ((1 / 2) * Om / r) * ((1 - x ^ 2) ^ 2 / r ^ 2 - 1)) _ W :=
    h3.const_mul ((1 / 2) * Om / r)
  have h5 : HasDerivAt (fun x => ((1 / 2) * Om / r) * ((1 - x ^ 2) ^ 2 / r ^ 2 - 1)
      - ru * rv / r) _ W := h4.sub_const (ru * rv / r)
  rw [hfun, h5.deriv]
  field_simp
  ring

/-- rhsR の ru 偏微分。 -/
theorem e2_rhsR_partial_ru {Om W ru rv r : ℝ} :
    deriv (fun x => CFT.Wedge.rhsR Om W x rv r) ru = -rv / r := by
  have hfun : (fun x => CFT.Wedge.rhsR Om W x rv r)
      = fun x => (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - x * (rv / r) := by
    funext x
    show (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - x * rv / r
        = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - x * (rv / r)
    ring
  have h : HasDerivAt (fun x => (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - x * (rv / r)) (-(rv / r)) ru := by
    simpa only [one_mul] using
      (((hasDerivAt_id' ru).mul_const (rv / r)).const_sub
        ((1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r))
  rw [hfun, h.deriv]
  ring

/-- rhsR の rv 偏微分。 -/
theorem e2_rhsR_partial_rv {Om W ru rv r : ℝ} :
    deriv (fun x => CFT.Wedge.rhsR Om W ru x r) rv = -ru / r := by
  have hfun : (fun x => CFT.Wedge.rhsR Om W ru x r)
      = fun x => (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - (ru / r) * x := by
    funext x
    show (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * x / r
        = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - (ru / r) * x
    ring
  have h : HasDerivAt (fun x => (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - (ru / r) * x) (-(ru / r)) rv := by
    simpa only [mul_one] using
      (((hasDerivAt_id' rv).const_mul (ru / r)).const_sub
        ((1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r))
  rw [hfun, h.deriv]
  ring

/-- rhsR の r 偏微分。 -/
theorem e2_rhsR_partial_r {Om W ru rv r : ℝ} (hr : r ≠ 0) :
    deriv (fun x => CFT.Wedge.rhsR Om W ru rv x) r
      = (1 / 2) * Om * (1 / r ^ 2 - 3 * (1 - W ^ 2) ^ 2 / r ^ 4) + ru * rv / r ^ 2 := by
  have hfun : (fun x => CFT.Wedge.rhsR Om W ru rv x)
      = fun x => (1 / 2) * Om * (((1 - W ^ 2) ^ 2 / x ^ 2 - 1) / x) - ru * rv / x := by
    funext x
    show (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / x ^ 2 - 1) / x - ru * rv / x
        = (1 / 2) * Om * (((1 - W ^ 2) ^ 2 / x ^ 2 - 1) / x) - ru * rv / x
    ring
  have h1 : HasDerivAt (fun x => (1 - W ^ 2) ^ 2 / x ^ 2) _ r :=
    (hasDerivAt_const r ((1 - W ^ 2) ^ 2)).div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero 2 hr)
  have h2 : HasDerivAt (fun x => (1 - W ^ 2) ^ 2 / x ^ 2 - 1) _ r := h1.sub_const 1
  have h3 : HasDerivAt (fun x => ((1 - W ^ 2) ^ 2 / x ^ 2 - 1) / x) _ r :=
    h2.div (hasDerivAt_id' r) hr
  have h4 : HasDerivAt (fun x => (1 / 2) * Om * (((1 - W ^ 2) ^ 2 / x ^ 2 - 1) / x)) _ r :=
    h3.const_mul ((1 / 2) * Om)
  have h5 : HasDerivAt (fun x => ru * rv / x) _ r :=
    (hasDerivAt_const r (ru * rv)).div (hasDerivAt_id' r) hr
  have h6 : HasDerivAt (fun x => (1 / 2) * Om * (((1 - W ^ 2) ^ 2 / x ^ 2 - 1) / x)
      - ru * rv / x) _ r := h4.sub h5
  rw [hfun, h6.deriv]
  field_simp
  ring

/-- rhsR の 5 変数合成の鎖則。 -/
theorem e2_rhsR_chain_rule {a b c d e : ℝ → ℝ} {u₀ : ℝ}
    (ha : DifferentiableAt ℝ a u₀) (hb : DifferentiableAt ℝ b u₀)
    (hc : DifferentiableAt ℝ c u₀) (hd : DifferentiableAt ℝ d u₀)
    (he : DifferentiableAt ℝ e u₀) (he0 : e u₀ ≠ 0) :
    deriv (fun u => CFT.Wedge.rhsR (a u) (b u) (c u) (d u) (e u)) u₀
      = ((1 / 2) * ((1 - (b u₀) ^ 2) ^ 2 / (e u₀) ^ 2 - 1) / (e u₀)) * deriv a u₀
        + (-2 * (a u₀) * (b u₀) * (1 - (b u₀) ^ 2) / (e u₀) ^ 3) * deriv b u₀
        + (-(d u₀) / (e u₀)) * deriv c u₀
        + (-(c u₀) / (e u₀)) * deriv d u₀
        + (((1 / 2) * (a u₀) * (1 / (e u₀) ^ 2 - 3 * (1 - (b u₀) ^ 2) ^ 2 / (e u₀) ^ 4)
            + (c u₀) * (d u₀) / (e u₀) ^ 2)) * deriv e u₀ := by
  have hfun : (fun u => CFT.Wedge.rhsR (a u) (b u) (c u) (d u) (e u))
      = fun u => (1 / 2) * (a u) * ((1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1) / (e u)
          - (c u) * (d u) / (e u) := by
    funext u
    show (1 / 2) * (a u) * ((1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1) / (e u)
        - (c u) * (d u) / (e u)
        = (1 / 2) * (a u) * ((1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1) / (e u)
          - (c u) * (d u) / (e u)
    ring
  have hb2 : HasDerivAt (fun u => (b u) ^ 2) _ u₀ := (hb.hasDerivAt).pow 2
  have h1m : HasDerivAt (fun u => 1 - (b u) ^ 2) _ u₀ := hb2.const_sub 1
  have h1sq : HasDerivAt (fun u => (1 - (b u) ^ 2) ^ 2) _ u₀ := h1m.pow 2
  have he2 : HasDerivAt (fun u => (e u) ^ 2) _ u₀ := (he.hasDerivAt).pow 2
  have hdiv : HasDerivAt (fun u => (1 - (b u) ^ 2) ^ 2 / (e u) ^ 2) _ u₀ :=
    h1sq.div he2 (pow_ne_zero 2 he0)
  have hsub : HasDerivAt (fun u => (1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1) _ u₀ :=
    hdiv.sub_const 1
  have hmul : HasDerivAt (fun u => (1 / 2) * (a u)
      * ((1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1)) _ u₀ :=
    ((ha.hasDerivAt).const_mul (1 / 2)).mul hsub
  have hterm1 : HasDerivAt (fun u => (1 / 2) * (a u)
      * ((1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1) / (e u)) _ u₀ :=
    hmul.div he.hasDerivAt he0
  have hterm2 : HasDerivAt (fun u => (c u) * (d u) / (e u)) _ u₀ :=
    ((hc.hasDerivAt).mul hd.hasDerivAt).div he.hasDerivAt he0
  have h : HasDerivAt (fun u => (1 / 2) * (a u)
      * ((1 - (b u) ^ 2) ^ 2 / (e u) ^ 2 - 1) / (e u)
      - (c u) * (d u) / (e u)) _ u₀ := hterm1.sub hterm2
  rw [hfun, h.deriv]
  field_simp
  ring

/-- 鎖則のウェッジのスライスへの特殊化。 -/
theorem e2_rhsR_chain_rule_wedge {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    deriv (fun u' => CFT.Wedge.rhsR (F.Om u' v) (F.W u' v) (CFT.Wedge.Du F.r u' v)
        (CFT.Wedge.Dv F.r u' v) (F.r u' v)) u
      = ((1 / 2) * ((1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 2 - 1) / (F.r u v))
          * CFT.Wedge.Du F.Om u v
        + (-2 * (F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.W u v
        + (-(CFT.Wedge.Dv F.r u v) / (F.r u v)) * CFT.Wedge.Duu F.r u v
        + (-(CFT.Wedge.Du F.r u v) / (F.r u v)) * CFT.Wedge.Duv F.r u v
        + (((1 / 2) * (F.Om u v)
            * (1 / (F.r u v) ^ 2 - 3 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
            + (CFT.Wedge.Du F.r u v) * (CFT.Wedge.Dv F.r u v) / (F.r u v) ^ 2))
          * CFT.Wedge.Du F.r u v :=
  e2_rhsR_chain_rule hOm hW hDu hDv hr hr0

/-- r 方程式を u で微分した方程式 (p := Du r の混合微分)。
    交換 hComm は E2-2c-4 の e2_mixed_partial_comm が C² から与える形。 -/
theorem e2_diff_r_eq {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hComm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = ((1 / 2) * ((1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 2 - 1) / (F.r u v))
          * CFT.Wedge.Du F.Om u v
        + (-2 * (F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.W u v
        + (-(CFT.Wedge.Dv F.r u v) / (F.r u v)) * CFT.Wedge.Duu F.r u v
        + (-(CFT.Wedge.Du F.r u v) / (F.r u v)) * CFT.Wedge.Duv F.r u v
        + (((1 / 2) * (F.Om u v)
            * (1 / (F.r u v) ^ 2 - 3 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
            + (CFT.Wedge.Du F.r u v) * (CFT.Wedge.Dv F.r u v) / (F.r u v) ^ 2))
          * CFT.Wedge.Du F.r u v := by
  have hstep1 : CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = deriv (fun u' => CFT.Wedge.Duv F.r u' v) u := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.r u' v) :=
      funext fun u' => hComm u'
    show deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v) u
        = deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
    rw [hfun]
  have hstep2 : deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
      = deriv (fun u' => CFT.Wedge.rhsR (F.Om u' v) (F.W u' v)
          (CFT.Wedge.Du F.r u' v) (CFT.Wedge.Dv F.r u' v) (F.r u' v)) u := by
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall fun u' => (hev u' v).1
  rw [hstep1, hstep2]
  exact e2_rhsR_chain_rule_wedge hOm hW hr hDu hDv hr0

/-- C_u 拘束で Duu r を消去した組立て形 (ブートストラップ方程式)。
    Du Ω の係数は c_Om − (Du r · Dv r)/(Ω·r) にずれ、
    (Du W)² の係数は 2·Dv r/r² になる。 -/
theorem e2_diff_r_eq_cu {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hcon : CFT.Wedge.WedgeConstraints F)
    (hComm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = (((1 / 2) * ((1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 2 - 1) / (F.r u v)
          - (CFT.Wedge.Du F.r u v * CFT.Wedge.Dv F.r u v) / (F.Om u v * F.r u v))
          * CFT.Wedge.Du F.Om u v
        + (-2 * (F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.W u v
        + (2 * CFT.Wedge.Dv F.r u v / (F.r u v) ^ 2) * (CFT.Wedge.Du F.W u v) ^ 2
        + (-(CFT.Wedge.Du F.r u v) / (F.r u v)) * CFT.Wedge.Duv F.r u v
        + (((1 / 2) * (F.Om u v)
            * (1 / (F.r u v) ^ 2 - 3 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
            + (CFT.Wedge.Du F.r u v) * (CFT.Wedge.Dv F.r u v) / (F.r u v) ^ 2))
          * CFT.Wedge.Du F.r u v) := by
  have hdiff := e2_diff_r_eq hev hComm hOm hW hr hDu hDv hr0
  have hC := (hcon u v).1
  have hDuu : CFT.Wedge.Duu F.r u v
      = (CFT.Wedge.Du F.Om u v / F.Om u v) * CFT.Wedge.Du F.r u v
        - 2 * (CFT.Wedge.Du F.W u v) ^ 2 / F.r u v := by
    linarith [hC]
  rw [hDuu] at hdiff
  rw [hdiff]
  field_simp
  ring

/-- 角 (0,0) での評価: Duv (Du r) = 0。
    1 階微分は W_u = 1/√2 を除いて 0、場の値は r = Ω = 1、W = 0。 -/
theorem e2_diff_r_corner {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hcon : CFT.Wedge.WedgeConstraints F)
    (hComm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') (0 : ℝ)
      = CFT.Wedge.Duv F.r u' 0)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' 0) 0)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') 0 0 = 0 := by
  have hr0 : F.r 0 0 ≠ 0 := by
    rw [(CFT.WedgeCorner.data_values hdata).1]
    norm_num
  have hOm0 : F.Om 0 0 ≠ 0 := by
    rw [(CFT.WedgeCorner.data_values hdata).2.1]
    norm_num
  have h := e2_diff_r_eq_cu hev hcon hComm hOm hW hr hDu hDv hr0 hOm0
  rw [h, CFT.WedgeCorner.data_r_u hdata, CFT.WedgeCorner.data_r_v hdata,
    CFT.WedgeCorner.data_W_u hdata, CFT.WedgeCorner.data_Om_u hdata,
    (CFT.WedgeCorner.data_values hdata).1,
    (CFT.WedgeCorner.data_values hdata).2.1,
    (CFT.WedgeCorner.data_values hdata).2.2]
  norm_num

/-- 角での評価の C² 版: 帽子光線に沿って r が C² なら hComm は要らない。 -/
theorem e2_diff_r_corner_of_c2 {F : CFT.Wedge.WedgeFields}
    (hdata : CFT.Wedge.HasWedgeData F)
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hcon : CFT.Wedge.WedgeConstraints F)
    (hC2 : ∀ u', ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (u', 0))
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' 0) 0)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' 0) 0)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' 0) 0)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' 0) 0)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') 0 0 = 0 := by
  apply e2_diff_r_corner hdata hev hcon _ hOm hW hr hDu hDv
  intro u'
  exact e2_mixed_partial_comm (hC2 u')

end CFT.E2
