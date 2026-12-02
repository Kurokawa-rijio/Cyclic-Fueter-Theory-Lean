import CFT.Junction.E2DtildeDeriv
import CFT.Junction.E2DiffRayData
import CFT.Junction.E2DiffRayDataC1

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第20段 (E2-2c-20) (2026-11-24 日中): 定量的な補題の第1段——z ≥ r。

  命題帳 E2: c-19 で Du D̃ < 0 は二つの純粋な一階微分の評価 (E < 0 と判別式
  条件 C1² < 8·A·|E|) に帰着し、E の各 piece の符号は三つの定量的な補題
  (c1 < 0、z ≥ r、r² + w² ≤ 1) を仮定すれば決まることが分かっている。
  この段はその三つのうち z ≥ r を、微分した系・発展方程式からの輸送で
  閉じる (条件付き: 符号補題を仮定として明示する)。

  記号 (s := √Ω、q := Du W、w := W、pv := Dv Ω、b := Dv r):
    z := √2·q/s。z ≥ r は q-pair の符号条件 √2·r·s ≤ 2q と同値
    (e2_num_E_pieces の仮定 hz)。
  輸送恒等式 (`e2_z_hasDerivAt_v`、sympy と数値で照合):
    Dv z = √2·(s·w·(1−w²)/(2r²) − q·pv/(2s³))。
  w ∈ [0, 1]、q ≥ 0、pv ≤ 0 なら右辺の二項はともに ≥ 0 なので Dv z ≥ 0。
  帽子光線 v = 0 の上では z = 1 (Du W = cos(u/√2)/√2、Ω = cos²(u/√2))、
  r = cos²(u/√2) なので z − r = sin²(u/√2) ≥ 0 (`e2_z_minus_r_cap`)。
  Dv r = b ≤ 0 と合わせて Dv(z − r) ≥ 0 となり、v 方向の FTC
  (monotoneOn_of_deriv_nonneg) から内部で z ≥ r (`e2_z_ge_r`)。

  数値による照合 (numerics、WedgeEvolution.py の発展、N = 400):
  - Dv z の公式と有限差分の一致は最大 1.27×10⁻⁶。Dv z は全点で正
    (最小 +0.0038)。z − r ≥ 0 は全点で成立 (最小 0.0000)。
  - 符号補題: w ∈ [0.0018, 0.7622]、q ≥ 0.5392、pv ≤ −0.0050、
    b ≤ 6.3×10⁻⁸ (ノイズレベル)。フロートの桁は証明に使わず、
    Lean の定理が本体。

  残る二つの補題の輸送 (この段で記録し、次段以降で形式化する):
  - r² + w² ≤ 1: 混合微分の恒等式
      Duv(r²+w²−1) = −(s²/r²)(r²+w²−1) + 2q·qv
    を値の恒等式として `e2_Q1_mixed_val` に付けた (sympy と数値で照合、
    Duv Q1 の公式と有限差分の一致は最大 3.46×10⁻⁶)。
    帽子光線では r²+w²−1 = −sin²cos² ≤ 0、首光線では = 0。
    源の二重積分 ∫∫2q·qv は最大 0.0571 で、帽子光線の欠損 |Q1(u,0)|
    (最大 0.2436) と安定化項 ∫∫(s²/r²)|Q1| に対して比は最大 0.176
    と余裕がある (numerics)。Q1 ≤ 0 への Gronwall による組立ては次段。
    なおこのためには q² ≤ 1/2 のような q の上界の補題も要る。
  - c1 < 0: Dv c1 の公式は sympy で得たが、符号は自明に分離しない
    (Dv c1 の正の部分は最大 +0.045 と小さいが、別段の定量比較が要る)。
    帽子光線では c1 = 0、首光線では c1 = 2·Du Ω(0,v) ≤ 0。
    Dv c1 の公式の形式化と c1 < 0 の証明は次段以降に回す。
  - 角 (u ≈ 1, v ≈ 0) の近くの評価の真偽 (Duv D̃ の符号変化と同じ角)
    は引き続き未確定。条件付き定理そのものはこの角の問題とは無関係に
    正しい。

  正直な記録: z ≥ r は符号補題 (w ∈ [0,1]、q ≥ 0、pv ≤ 0、b ≤ 0) と
  横断微分の C¹ 性 (hDuWv・hOmv・hRv) を仮定として明示する条件付きの
  形である。符号補題そのものの導出 (微分した系・最大値原理から) は
  残る。E2 は「着手」のまま。
-/

open Real Set
open scoped Topology

namespace CFT.E2

/-- z := √2·Du W/√Ω。q-pair の符号条件 √2·r·s ≤ 2q と同値な量。 -/
noncomputable def e2Z (F : CFT.Wedge.WedgeFields) (u v : ℝ) : ℝ :=
  Real.sqrt 2 * CFT.Wedge.Du F.W u v / Real.sqrt (F.Om u v)

/-- z の v 微分の輸送恒等式 (W の発展方程式 Duv W = rhsW から)。 -/
theorem e2_z_hasDerivAt_v {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hDuWv : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v) v)
    (hOmv : HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v)
    (hOmpos : 0 < F.Om u v) (hr : F.r u v ≠ 0) :
    HasDerivAt (fun v' => e2Z F u v')
      (Real.sqrt 2 * (Real.sqrt (F.Om u v) * F.W u v * (1 - (F.W u v)^2)
          / (2 * (F.r u v)^2)
        - CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.Om u v
          / (2 * (Real.sqrt (F.Om u v))^3))) v := by
  have hOmne : F.Om u v ≠ 0 := ne_of_gt hOmpos
  have hs : Real.sqrt (F.Om u v) ≠ 0 := (Real.sqrt_pos.mpr hOmpos).ne'
  have hsqrt : HasDerivAt (fun v' => Real.sqrt (F.Om u v'))
      (CFT.Wedge.Dv F.Om u v / (2 * Real.sqrt (F.Om u v))) v :=
    hOmv.sqrt hOmne
  have hnum : HasDerivAt (fun v' => Real.sqrt 2 * CFT.Wedge.Du F.W u v')
      (Real.sqrt 2 * CFT.Wedge.Duv F.W u v) v := hDuWv.const_mul _
  have hdiv := hnum.div hsqrt hs
  have hDuvW : CFT.Wedge.Duv F.W u v
      = CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v) := (hEv u v).2.2
  have hOm2 : (Real.sqrt (F.Om u v))^2 = F.Om u v :=
    Real.sq_sqrt (le_of_lt hOmpos)
  show HasDerivAt (fun v' => Real.sqrt 2 * CFT.Wedge.Du F.W u v'
      / Real.sqrt (F.Om u v')) _ v
  convert hdiv using 1
  rw [hDuvW]
  simp only [CFT.Wedge.rhsW]
  set s := Real.sqrt (F.Om u v) with hs_def
  rw [← hOm2]
  field_simp
  ring

/-- z の v 微分の明示式 (deriv の形)。 -/
theorem e2_z_Dv {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hDuWv : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v) v)
    (hOmv : HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v)
    (hOmpos : 0 < F.Om u v) (hr : F.r u v ≠ 0) :
    deriv (fun v' => e2Z F u v') v
      = Real.sqrt 2 * (Real.sqrt (F.Om u v) * F.W u v * (1 - (F.W u v)^2)
          / (2 * (F.r u v)^2)
        - CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.Om u v
          / (2 * (Real.sqrt (F.Om u v))^3)) :=
  (e2_z_hasDerivAt_v u v hEv hDuWv hOmv hOmpos hr).deriv

/-- Dv z ≥ 0: 符号補題 (w ∈ [0,1]、q ≥ 0、pv ≤ 0) のもとで。 -/
theorem e2_z_Dv_nonneg {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hDuWv : HasDerivAt (fun v' => CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v) v)
    (hOmv : HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v)
    (hw0 : 0 ≤ F.W u v) (hw1 : (F.W u v)^2 ≤ 1)
    (hq : 0 ≤ CFT.Wedge.Du F.W u v) (hpv : CFT.Wedge.Dv F.Om u v ≤ 0)
    (hr : 0 < F.r u v) (hOmpos : 0 < F.Om u v) :
    0 ≤ deriv (fun v' => e2Z F u v') v := by
  rw [e2_z_Dv u v hEv hDuWv hOmv hOmpos (ne_of_gt hr)]
  have hs : (0:ℝ) < Real.sqrt (F.Om u v) := Real.sqrt_pos.mpr hOmpos
  have hA : (0:ℝ) ≤ Real.sqrt (F.Om u v) * F.W u v * (1 - (F.W u v)^2)
      / (2 * (F.r u v)^2) :=
    div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs) hw0) (sub_nonneg.mpr hw1))
      (by positivity)
  have hB : CFT.Wedge.Du F.W u v * CFT.Wedge.Dv F.Om u v
      / (2 * (Real.sqrt (F.Om u v))^3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hq hpv) (by positivity)
  have h2 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact mul_nonneg h2 (by linarith)

/-- u ∈ [0, 1] では cos(u/√2) > 0。 -/
theorem e2_cos_pos_of_Icc01 {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < Real.cos (u / Real.sqrt 2) := by
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt2 : (1:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have h0 : (0:ℝ) ≤ u / Real.sqrt 2 :=
      div_nonneg hu.1 (Real.sqrt_nonneg 2)
    linarith [Real.pi_pos]
  · have h1 : u / Real.sqrt 2 ≤ 1 / Real.sqrt 2 :=
      (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mpr hu.2
    have h2 : (1:ℝ) / Real.sqrt 2 < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mpr hsqrt2
    linarith

/-- 帽子光線 v = 0 の上では z − r = sin²(u/√2) ≥ 0。 -/
theorem e2_z_minus_r_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) {u : ℝ}
    (hcos : 0 < Real.cos (u / Real.sqrt 2)) :
    e2Z F u 0 - F.r u 0 = (Real.sin (u / Real.sqrt 2))^2 := by
  have hq : CFT.Wedge.Du F.W u 0
      = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := e2_cap_du_W_val hData u
  have hOm : F.Om u 0 = (Real.cos (u / Real.sqrt 2))^2 := by
    have h := (hData.1 u).2.1
    simp only [CFT.Wedge.capOm] at h
    exact h
  have hr : F.r u 0 = (Real.cos (u / Real.sqrt 2))^2 := by
    have h := (hData.1 u).1
    simp only [CFT.Wedge.capR] at h
    exact h
  have hs : Real.sqrt (F.Om u 0) = Real.cos (u / Real.sqrt 2) := by
    rw [hOm, Real.sqrt_sq (le_of_lt hcos)]
  have h2 : Real.sqrt 2 ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h1 : Real.sqrt 2 * (Real.cos (u / Real.sqrt 2) / Real.sqrt 2)
      = Real.cos (u / Real.sqrt 2) := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ h2
  show Real.sqrt 2 * CFT.Wedge.Du F.W u 0 / Real.sqrt (F.Om u 0) - F.r u 0
      = (Real.sin (u / Real.sqrt 2))^2
  rw [hq, hs, hr, h1, div_self (ne_of_gt hcos)]
  have hsin := Real.sin_sq (u / Real.sqrt 2)
  linarith

/-- z ≥ r: v 方向の輸送と帽子光線での値からの FTC による帰着。
    符号補題 (w ∈ [0,1]、q ≥ 0、pv ≤ 0、b ≤ 0) と横断微分の C¹ 性は
    仮定として明示する (条件付きの形)。 -/
theorem e2_z_ge_r {F : CFT.Wedge.WedgeFields} {U V : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hData : CFT.Wedge.HasWedgeData F)
    (hDuWv : ∀ u v, HasDerivAt (fun v' => CFT.Wedge.Du F.W u v')
      (CFT.Wedge.Duv F.W u v) v)
    (hOmv : ∀ u v, HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v)
    (hRv : ∀ u v, HasDerivAt (fun v' => F.r u v') (CFT.Wedge.Dv F.r u v) v)
    (hSign : ∀ u v, 0 ≤ u → u ≤ U → 0 ≤ v → v ≤ V →
      0 ≤ F.W u v ∧ (F.W u v)^2 ≤ 1 ∧ 0 ≤ CFT.Wedge.Du F.W u v
      ∧ CFT.Wedge.Dv F.Om u v ≤ 0 ∧ CFT.Wedge.Dv F.r u v ≤ 0
      ∧ 0 < F.r u v ∧ 0 < F.Om u v)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) U) (hv : 0 < v) (hvV : v ≤ V) :
    F.r u v ≤ e2Z F u v := by
  have hu1 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1, le_trans hu.2 hU1⟩
  have hcos : 0 < Real.cos (u / Real.sqrt 2) := e2_cos_pos_of_Icc01 hu1
  have hHas : ∀ t ∈ Set.Icc (0:ℝ) v,
      HasDerivAt (fun v' => e2Z F u v' - F.r u v')
        (Real.sqrt 2 * (Real.sqrt (F.Om u t) * F.W u t * (1 - (F.W u t)^2)
            / (2 * (F.r u t)^2)
          - CFT.Wedge.Du F.W u t * CFT.Wedge.Dv F.Om u t
            / (2 * (Real.sqrt (F.Om u t))^3)) - CFT.Wedge.Dv F.r u t) t := by
    intro t ht
    have hsig := hSign u t hu.1 hu.2 ht.1 (le_trans ht.2 hvV)
    exact (e2_z_hasDerivAt_v u t hEv (hDuWv u t) (hOmv u t)
      hsig.2.2.2.2.2.2 hsig.2.2.2.2.2.1.ne').sub (hRv u t)
  have hcont : ContinuousOn (fun v' => e2Z F u v' - F.r u v') (Set.Icc 0 v) := by
    intro t ht
    exact (hHas t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun v' => e2Z F u v' - F.r u v')
      (interior (Set.Icc (0:ℝ) v)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hHas t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Set.Icc (0:ℝ) v),
      0 ≤ deriv (fun v' => e2Z F u v' - F.r u v') t := by
    intro t ht
    rw [interior_Icc] at ht
    have hsig := hSign u t hu.1 hu.2 ht.1.le (le_trans ht.2.le hvV)
    rw [(hHas t ⟨ht.1.le, ht.2.le⟩).deriv,
      ← e2_z_Dv u t hEv (hDuWv u t) (hOmv u t)
        hsig.2.2.2.2.2.2 hsig.2.2.2.2.2.1.ne']
    have hZ := e2_z_Dv_nonneg u t hEv (hDuWv u t) (hOmv u t)
      hsig.1 hsig.2.1 hsig.2.2.1 hsig.2.2.2.1
      hsig.2.2.2.2.2.1 hsig.2.2.2.2.2.2
    linarith [hZ, hsig.2.2.2.2.1]
  have hmono : MonotoneOn (fun v' => e2Z F u v' - F.r u v') (Set.Icc 0 v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 v) hcont hdiff hderiv
  have h0 : (0:ℝ) ≤ e2Z F u 0 - F.r u 0 := by
    rw [e2_z_minus_r_cap hData hcos]
    positivity
  have hle := hmono (Set.left_mem_Icc.mpr hv.le) (Set.right_mem_Icc.mpr hv.le) hv.le
  have hle2 : e2Z F u 0 - F.r u 0 ≤ e2Z F u v - F.r u v := hle
  linarith

/-- Q1 := r² + w² − 1 の混合微分の値の恒等式
    (Duv Q1 = −(s²/r²)·Q1 + 2q·qv の代数的な形。次段の Q1 ≤ 0 への入口)。 -/
theorem e2_Q1_mixed_val (r s w a b q qv : ℝ) (hr : r ≠ 0) :
    2*a*b + 2*r*CFT.Wedge.rhsR (s^2) w a b r + 2*q*qv
        + 2*w*CFT.Wedge.rhsW (s^2) w r
      = -(s^2/r^2)*(r^2 + w^2 - 1) + 2*q*qv := by
  simp only [CFT.Wedge.rhsR, CFT.Wedge.rhsW]
  field_simp
  ring

end CFT.E2
