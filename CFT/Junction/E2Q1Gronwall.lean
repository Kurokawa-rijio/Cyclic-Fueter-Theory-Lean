import CFT.Junction.E2ZGeR

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第21段 (E2-2c-21) (2026-11-24 日中): Q1 ≤ 0 への Gronwall による組立て
  (条件付き)。

  Q1 := r² + W² − 1、D := 1 − r² − W² = −Q1 とおく (c-20 の e2_Q1_mixed_val:
  Duv Q1 = −(s²/r²)·Q1 + 2q·qv、ただし s = √Ω、q = Du W、qv = Dv W)。
  この段で示すこと:
  - 帽子光線 (v = 0): Q1(u, 0) = −cos²(u/√2)·sin²(u/√2) ≤ 0、D(u, 0) ∈ [0, 1/4]
    (`e2_Q1_cap`、`e2_Q1_cap_nonpos`、`e2_Q1_cap_ge`、`e2_D_cap`)。
    帽子光線では q² = cos²(u/√2)/2 ≤ 1/2 (`e2_q_sq_cap`)。
  - 首光線 (u = 0): Q1(0, v) = 0 (`e2_Q1_neck`)、Dv Q1(0, v) = 0
    (`e2_Q1_Dv_neck`)。
  - D の v 微分の u 方向の輸送 (`e2_Q1_Dv_hasDerivAt_u`):
    ∂_u(Dv Q1) = −(Ω/r²)·Q1 + 2q·qv。すなわち ∂_u(Dv D) = −m²D − S
    (m² = Ω/r²、S = 2q·qv ≥ 0)。Dv D(0, v) = 0 と合わせ、D は v 方向に
    非増加で、Dv D の大きさは帽子欠損 D(u, 0) で抑えられる形になる。
  - 主定理 (`e2_Q1_nonpos_of_balance`): バランス仮定
    Dv D(u, t) ≥ −C·D(u, 0) (C·V ≤ 1) のもとで、矩形 [0, U] × [0, V] で
    Q1 ≤ 0。v ↦ D(u, v) + C·D(u, 0)·v の単調性 (monotoneOn_of_deriv_nonneg、
    c-18・c-20 と同じ流儀) による。

  数値による照合 (numerics、WedgeEvolution.py の発展、N = 200/400):
  - Duv Q1 の恒等式と有限差分の一致は最大 3.46×10⁻⁶ (c-20 の再確認)。
  - Dv D ≤ 0 は全点で成立 (最小 −0.2182)。D(u, v) ≤ D(u, 0) も全点で成立。
  - バランス比 |Dv D|/D(u, 0) の最大は N = 200 で 0.8885、N = 400 で 0.8957
    (u > 0.02)。すなわち C = 1 で約 10% の余裕があり、仮定は数値的に
    満たされる。V ≤ 1 なら C·V ≤ 1。
  - 二重積分のバランス: ∫∫2q·qv ≤ 0.0571、∫∫m²D ≤ 0.0803、
    (∫∫S + ∫∫m²D)/D(1, 0) ≤ 0.563。源と安定化項の和は帽子欠損の 6 割弱。
  - qv = Dv W ∈ [0, 0.1684] (≤ 1/5)、S = 2q·qv ≤ 0.1816。

  訂正 (c-20 の記録の訂正): c-20 で「q² ≤ 1/2 のような q の上界の補題も
  要る」と書いたが、q² ≤ 1/2 は内部では成り立たない。数値では
  q = Du W の最大は 0.7896 で q² の最大は 0.6234 > 1/2 (N = 200/400 で
  安定)。正しい上界は q ≤ 4/5 (q² ≤ 16/25 = 0.64)。q² ≤ 1/2 が成り立つ
  のは帽子光線の上だけ (`e2_q_sq_cap`: q(u, 0)² = cos²(u/√2)/2 ≤ 1/2)。
  この段の主定理は q の上界を使わない (バランス仮定に吸収される) ため、
  訂正は結論に影響しない。

  正直な記録: 主定理はバランス仮定 (hBal) を条件とする。hBal そのものの
  導出 (輸送恒等式からの u 方向の積分と、∫₀^u D(t, 0) dt = u/8 −
  √2·sin(2√2u)/32 などの定量評価) は残る。符号補題 (w ∈ [0, 1]、q ≥ 0、
  qv ≥ 0) も hBal の外側では使わず、主定理の仮定としては D の微分の
  形だけを置く。E2 は「着手」のまま。
-/

open Real Set
open scoped Topology

namespace CFT.E2

/-- Q1 := r² + W² − 1。 -/
noncomputable def e2Q1 (F : CFT.Wedge.WedgeFields) (u v : ℝ) : ℝ :=
  (F.r u v)^2 + (F.W u v)^2 - 1

/-- D := 1 − r² − W² = −Q1。 -/
noncomputable def e2D (F : CFT.Wedge.WedgeFields) (u v : ℝ) : ℝ :=
  1 - (F.r u v)^2 - (F.W u v)^2

/-- D = −Q1。 -/
theorem e2_D_eq_neg_Q1 (F : CFT.Wedge.WedgeFields) (u v : ℝ) :
    e2D F u v = -e2Q1 F u v := by
  simp only [e2D, e2Q1]
  ring

/-- cos²x·sin²x ≤ 1/4 (sin 2x の二倍角公式から)。 -/
theorem e2_cos_sq_sin_sq_le_quarter (x : ℝ) :
    (Real.cos x)^2 * (Real.sin x)^2 ≤ 1/4 := by
  have h2 := Real.sin_two_mul x
  have hsq : (Real.sin (2 * x))^2 = 4 * ((Real.cos x)^2 * (Real.sin x)^2) := by
    rw [h2]
    ring
  have hle : (Real.sin (2 * x))^2 ≤ 1 := Real.sin_sq_le_one _
  have h4 : 4 * ((Real.cos x)^2 * (Real.sin x)^2) ≤ 1 := by
    rw [← hsq]
    exact hle
  linarith

/-- 帽子光線 (v = 0) での Q1 の値: −cos²(u/√2)·sin²(u/√2)。 -/
theorem e2_Q1_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    e2Q1 F u 0
      = -((Real.cos (u / Real.sqrt 2))^2 * (Real.sin (u / Real.sqrt 2))^2) := by
  have hr : F.r u 0 = (Real.cos (u / Real.sqrt 2))^2 := by
    have h := (hData.1 u).1
    simp only [CFT.Wedge.capR] at h
    exact h
  have hw : F.W u 0 = Real.sin (u / Real.sqrt 2) := by
    have h := (hData.1 u).2.2
    simp only [CFT.Wedge.capW] at h
    exact h
  have hsc := Real.sin_sq_add_cos_sq (u / Real.sqrt 2)
  show (F.r u 0)^2 + (F.W u 0)^2 - 1 = _
  rw [hr, hw]
  linear_combination ((Real.cos (u / Real.sqrt 2))^2 + 1) * hsc

/-- 帽子光線では Q1 ≤ 0。 -/
theorem e2_Q1_cap_nonpos {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) : e2Q1 F u 0 ≤ 0 := by
  rw [e2_Q1_cap hData u]
  exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- 帽子光線では Q1 ≥ −1/4。 -/
theorem e2_Q1_cap_ge {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) : -1/4 ≤ e2Q1 F u 0 := by
  rw [e2_Q1_cap hData u]
  have h := e2_cos_sq_sin_sq_le_quarter (u / Real.sqrt 2)
  linarith

/-- 帽子光線での D の値。 -/
theorem e2_D_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    e2D F u 0
      = (Real.cos (u / Real.sqrt 2))^2 * (Real.sin (u / Real.sqrt 2))^2 := by
  rw [e2_D_eq_neg_Q1, e2_Q1_cap hData u, neg_neg]

/-- 帽子光線では D ≥ 0。 -/
theorem e2_D_cap_nonneg {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) : 0 ≤ e2D F u 0 := by
  rw [e2_D_cap hData u]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- 帽子光線では D ≤ 1/4。 -/
theorem e2_D_cap_le_quarter {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) : e2D F u 0 ≤ 1/4 := by
  rw [e2_D_cap hData u]
  exact e2_cos_sq_sin_sq_le_quarter (u / Real.sqrt 2)

/-- 首光線 (u = 0) では Q1 = 0。 -/
theorem e2_Q1_neck {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (v : ℝ) : e2Q1 F 0 v = 0 := by
  have hr : F.r 0 v = 1 := (hData.2 v).1
  have hw : F.W 0 v = 0 := (hData.2 v).2.2
  show (F.r 0 v)^2 + (F.W 0 v)^2 - 1 = 0
  rw [hr, hw]
  norm_num

/-- 首光線では Dv Q1 = 0 (Q1(0, ·) は恒等的に 0)。 -/
theorem e2_Q1_Dv_neck {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (v : ℝ) :
    deriv (fun v' => e2Q1 F 0 v') v = 0 := by
  have hfun : (fun v' => e2Q1 F 0 v') = fun _ => 0 :=
    funext fun v' => e2_Q1_neck hData v'
  rw [hfun]
  exact deriv_const v 0

/-- 帽子光線では q² = cos²(u/√2)/2 ≤ 1/2 (q² ≤ 1/2 が成り立つのはここだけ)。 -/
theorem e2_q_sq_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    (CFT.Wedge.Du F.W u 0)^2 = (Real.cos (u / Real.sqrt 2))^2 / 2 ∧
    (CFT.Wedge.Du F.W u 0)^2 ≤ 1/2 := by
  have hq := e2_cap_du_W_val hData u
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos : (Real.cos (u / Real.sqrt 2))^2 ≤ 1 := Real.cos_sq_le_one _
  constructor
  · rw [hq, div_pow, h2]
  · rw [hq, div_pow, h2]
    linarith

/-- 源 S = 2q·qv の符号 (q ≥ 0、qv ≥ 0 のもとで)。 -/
theorem e2_Q1_source_nonneg {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hq : 0 ≤ CFT.Wedge.Du F.W u v) (hqv : 0 ≤ CFT.Wedge.Dv F.W u v) :
    0 ≤ 2 * CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.W u v :=
  mul_nonneg (mul_nonneg (by norm_num) hq) hqv

/-- D の v 微分の明示式 (deriv の形)。 -/
theorem e2_D_hasDerivAt_v {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hRv : HasDerivAt (fun v' => F.r u v') (CFT.Wedge.Dv F.r u v) v)
    (hWv : HasDerivAt (fun v' => F.W u v') (CFT.Wedge.Dv F.W u v) v) :
    HasDerivAt (fun v' => e2D F u v')
      (-(2 * F.r u v * CFT.Wedge.Dv F.r u v
        + 2 * F.W u v * CFT.Wedge.Dv F.W u v)) v := by
  have h1 : HasDerivAt (fun v' => (F.r u v')^2)
      (2 * F.r u v * CFT.Wedge.Dv F.r u v) v := by
    simpa using hRv.pow 2
  have h2 : HasDerivAt (fun v' => (F.W u v')^2)
      (2 * F.W u v * CFT.Wedge.Dv F.W u v) v := by
    simpa using hWv.pow 2
  have h := (hasDerivAt_const v (1:ℝ)).sub (h1.add h2)
  convert h using 1
  · funext v'
    simp only [e2D]
    ring
  · ring

/-- D の v 微分 (deriv の形)。 -/
theorem e2_D_Dv {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hRv : HasDerivAt (fun v' => F.r u v') (CFT.Wedge.Dv F.r u v) v)
    (hWv : HasDerivAt (fun v' => F.W u v') (CFT.Wedge.Dv F.W u v) v) :
    deriv (fun v' => e2D F u v') v
      = -(2 * F.r u v * CFT.Wedge.Dv F.r u v
        + 2 * F.W u v * CFT.Wedge.Dv F.W u v) :=
  (e2_D_hasDerivAt_v u v hRv hWv).deriv

/-- Dv Q1 の u 方向の輸送: ∂_u(Dv Q1) = −(Ω/r²)·Q1 + 2q·qv。
    混合正則性 (Dv r・Dv W の u 微分可能性) と発展方程式を仮定として明示する。 -/
theorem e2_Q1_Dv_hasDerivAt_u {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hDur : ∀ u', HasDerivAt (fun u'' => F.r u'' v) (CFT.Wedge.Du F.r u' v) u')
    (hDuW : ∀ u', HasDerivAt (fun u'' => F.W u'' v) (CFT.Wedge.Du F.W u' v) u')
    (hDvr : ∀ u', HasDerivAt (fun v' => F.r u' v') (CFT.Wedge.Dv F.r u' v) v)
    (hDvW : ∀ u', HasDerivAt (fun v' => F.W u' v') (CFT.Wedge.Dv F.W u' v) v)
    (hDvr_u : ∀ u', HasDerivAt (fun u'' => CFT.Wedge.Dv F.r u'' v)
      (CFT.Wedge.Duv F.r u' v) u')
    (hDvW_u : ∀ u', HasDerivAt (fun u'' => CFT.Wedge.Dv F.W u'' v)
      (CFT.Wedge.Duv F.W u' v) u')
    (hOm : 0 ≤ F.Om u v) (hr : F.r u v ≠ 0) :
    HasDerivAt (fun u' => CFT.Wedge.Dv (fun a b => e2Q1 F a b) u' v)
      (-((F.Om u v) / (F.r u v)^2) * e2Q1 F u v
        + 2 * CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.W u v) u := by
  -- 第1段: Dv Q1(u', v) = 2·(r·Dv r) + 2·(W·Dv W)。
  have hval : ∀ u', CFT.Wedge.Dv (fun a b => e2Q1 F a b) u' v
      = 2 * (F.r u' v * CFT.Wedge.Dv F.r u' v)
        + 2 * (F.W u' v * CFT.Wedge.Dv F.W u' v) := by
    intro u'
    have h1 : HasDerivAt (fun v' => (F.r u' v')^2)
        (2 * F.r u' v * CFT.Wedge.Dv F.r u' v) v := by
      simpa using (hDvr u').pow 2
    have h2 : HasDerivAt (fun v' => (F.W u' v')^2)
        (2 * F.W u' v * CFT.Wedge.Dv F.W u' v) v := by
      simpa using (hDvW u').pow 2
    have h := (h1.add h2).sub_const (1:ℝ)
    have hd := h.deriv
    show deriv (fun v' => e2Q1 F u' v') v
      = 2 * (F.r u' v * CFT.Wedge.Dv F.r u' v)
        + 2 * (F.W u' v * CFT.Wedge.Dv F.W u' v)
    rw [show (fun v' => e2Q1 F u' v')
        = (fun v' => (F.r u' v')^2 + (F.W u' v')^2 - 1) from funext fun v' => rfl]
    rw [hd]
    ring
  -- 第2段: 明示式の u 微分。
  have hexp : HasDerivAt (fun u' => 2 * (F.r u' v * CFT.Wedge.Dv F.r u' v)
        + 2 * (F.W u' v * CFT.Wedge.Dv F.W u' v))
      (2 * (CFT.Wedge.Du F.r u v * CFT.Wedge.Dv F.r u v
          + F.r u v * CFT.Wedge.Duv F.r u v)
        + 2 * (CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.W u v
          + F.W u v * CFT.Wedge.Duv F.W u v)) u := by
    have m1 := (hDur u).mul (hDvr_u u)
    have m2 := (hDuW u).mul (hDvW_u u)
    have c1 := m1.const_mul (2:ℝ)
    have c2 := m2.const_mul (2:ℝ)
    exact c1.add c2
  -- 第3段: 発展方程式と混合恒等式による値の書き換え。
  have hEvR := (hEv u v).1
  have hEvW := (hEv u v).2.2
  have hsq : (Real.sqrt (F.Om u v))^2 = F.Om u v := Real.sq_sqrt hOm
  have hval_eq : (-((F.Om u v) / (F.r u v)^2) * e2Q1 F u v
        + 2 * CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.W u v)
      = 2 * (CFT.Wedge.Du F.r u v * CFT.Wedge.Dv F.r u v
          + F.r u v * CFT.Wedge.rhsR (F.Om u v) (F.W u v)
            (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v) (F.r u v))
        + 2 * (CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.W u v
          + F.W u v * CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v)) := by
    have hmix := e2_Q1_mixed_val (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
      (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v)
      (CFT.Wedge.Du F.W u v) (CFT.Wedge.Dv F.W u v) hr
    rw [hsq] at hmix
    simp only [e2Q1]
    linarith [hmix]
  have hfun : (fun u' => CFT.Wedge.Dv (fun a b => e2Q1 F a b) u' v)
      = (fun u' => 2 * (F.r u' v * CFT.Wedge.Dv F.r u' v)
        + 2 * (F.W u' v * CFT.Wedge.Dv F.W u' v)) :=
    funext hval
  rw [hfun]
  convert hexp using 1
  rw [hEvR, hEvW]
  exact hval_eq

/-- Q1 ≤ 0 への Gronwall による組立て (条件付き)。
    バランス仮定 Dv D(u, t) ≥ −C·D(u, 0) (C·V ≤ 1) のもとで、
    矩形 [0, U] × [0, V] で Q1 ≤ 0。数値では C = 1 で比 ≤ 0.896 と
    余裕がある (N = 200/400)。 -/
theorem e2_Q1_nonpos_of_balance {F : CFT.Wedge.WedgeFields} {U V C : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hC : 0 ≤ C) (hCV : C * V ≤ 1)
    (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u v, HasDerivAt (fun v' => F.r u v') (CFT.Wedge.Dv F.r u v) v)
    (hWv : ∀ u v, HasDerivAt (fun v' => F.W u v') (CFT.Wedge.Dv F.W u v) v)
    (hBal : ∀ u v, 0 ≤ u → u ≤ U → 0 < v → v < V →
      -(C * e2D F u 0) ≤ deriv (fun v' => e2D F u v') v)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) U) (hv : v ∈ Set.Icc (0:ℝ) V) :
    e2Q1 F u v ≤ 0 := by
  have hD0 : 0 ≤ e2D F u 0 := e2_D_cap_nonneg hData u
  rcases hv.1.eq_or_lt with hv0 | hvpos
  · rw [← hv0]
    exact e2_Q1_cap_nonpos hData u
  · have hHas : ∀ t ∈ Set.Icc (0:ℝ) v,
        HasDerivAt (fun t' => e2D F u t' + C * e2D F u 0 * t')
          (-(2 * F.r u t * CFT.Wedge.Dv F.r u t
            + 2 * F.W u t * CFT.Wedge.Dv F.W u t) + C * e2D F u 0) t := by
      intro t ht
      have hD := e2_D_hasDerivAt_v u t (hRv u t) (hWv u t)
      have hlin : HasDerivAt (fun t' => C * e2D F u 0 * t') (C * e2D F u 0) t := by
        simpa using (hasDerivAt_id t).const_mul (C * e2D F u 0)
      exact hD.add hlin
    have hcont : ContinuousOn (fun t' => e2D F u t' + C * e2D F u 0 * t')
        (Set.Icc 0 v) := by
      intro t ht
      exact (hHas t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t' => e2D F u t' + C * e2D F u 0 * t')
        (interior (Set.Icc (0:ℝ) v)) := by
      intro t ht
      rw [interior_Icc] at ht
      exact (hHas t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    have hderiv : ∀ t ∈ interior (Set.Icc (0:ℝ) v),
        0 ≤ deriv (fun t' => e2D F u t' + C * e2D F u 0 * t') t := by
      intro t ht
      rw [interior_Icc] at ht
      have hbal := hBal u t hu.1 hu.2 ht.1 (lt_of_lt_of_le ht.2 hv.2)
      have hd := (hHas t ⟨ht.1.le, ht.2.le⟩).deriv
      rw [hd]
      have hdD := (e2_D_hasDerivAt_v u t (hRv u t) (hWv u t)).deriv
      rw [hdD] at hbal
      linarith [hbal]
    have hmono : MonotoneOn (fun t' => e2D F u t' + C * e2D F u 0 * t')
        (Set.Icc 0 v) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 v) hcont hdiff hderiv
    have hle := hmono (Set.left_mem_Icc.mpr hvpos.le)
      (Set.right_mem_Icc.mpr hvpos.le) hvpos.le
    have hle2 : e2D F u 0 ≤ e2D F u v + C * e2D F u 0 * v := by
      have hle' : e2D F u 0 + C * e2D F u 0 * 0
          ≤ e2D F u v + C * e2D F u 0 * v := hle
      simpa using hle'
    have hCv : C * v ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hv.2 hC) hCV
    have hDv : 0 ≤ e2D F u v := by
      have hnonneg : (0:ℝ) ≤ 1 - C * v := by linarith [hCv]
      have hprod : (0:ℝ) ≤ e2D F u 0 * (1 - C * v) := mul_nonneg hD0 hnonneg
      have hle3 : e2D F u 0 * (1 - C * v) ≤ e2D F u v := by
        have h2 : e2D F u 0 - C * e2D F u 0 * v ≤ e2D F u v := by linarith [hle2]
        have h4 : e2D F u 0 * (1 - C * v) = e2D F u 0 - C * e2D F u 0 * v := by ring
        rw [h4]
        exact h2
      linarith [hprod, hle3]
    linarith [e2_D_eq_neg_Q1 F u v, hDv]

end CFT.E2
