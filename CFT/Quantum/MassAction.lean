/-
  XV.13 の部品（A）：W を定数で止めた部分の、拘束の汎関数としての解 S_m。

  q² = ℓ²(1 − W²)²（ここでは実数 q₂ と書く）、y = r r′、k = r² − 2mr + q₂、w = √(y² − Λ²k) とおき、
    S_m[Λ, r] = ∫ { w − y log((y + w)/Λ) } dx。
  F_m > 0 の所では、F_m = 1 − 2m/r + q₂/r² を使う形 r√(r′² − F_mΛ²) − r r′ log((r′ + √(r′² − F_mΛ²))/(Λ√F_m)) との差は
  ½ r r′ log k で、r だけの関数の全微分（この一致は Lean では示していない）。この形には 1/F_m も log F_m もないので、
  下の範囲に入る限り（たとえば r′ > 0）、F_m = 0 の点を含む区間でも使える。
  * `sm_grad`：実際の汎関数の微分（`IsGrad`）は δS_m/δΛ = w/Λ、δS_m/δr = (r(r r′)′ − r y Λ′/Λ − Λ²(r − m))/w。
  * `classical_iff`・`mass_unique`：W が定数、P_W = 0、P_Λ > 0、y + ΛP_Λ > 0 のとき、区間の内部で
    H = H_x = 0 ⇔ ある m で P_Λ = δS_m/δΛ、P_r = δS_m/δr。区間が空でなければ m は一つに決まる。
  * `quantum_solution`・`quantum_rigid`：一階の形の方程式 −iħδΨ/δ(Λ, r) = (δS_m/δ(Λ, r))Ψ を e^{iS_m/ħ} がみたす。
    差が滑らかで台が区間の内部にあり、定義域の中の線分で結べる二つの場の間では、解の値の比が決まる。
    端の近くの場だけによる因子は決まらない。定義域の連結性は示していない。
  範囲：Λ, r > 0、w² > 0、y + w > 0 の場。k ≥ 0 の所では r′ > 0 に限られる。P_Λ < 0 の枝（−S_m にあたる）、
  P_Λ = 0 の時間対称な切り口、首 r = ℓ（y = k = 0、w = 0）、帽子（W が定数でなく P_Λ = 0）、極 r = 0 は含まない。
  y + ΛP_Λ > 0 は、S_m が定義できる範囲に合わせた仮定。
  一階の形は、枝と m を一つ選び、古典で解いた P = δS_m/δq を演算子に置き換えた式で、二階の拘束 H を量子化した式とは別のもの
  （同じ点での二回の汎関数微分は扱わない）。異なる m の重ね合わせも含まない。
  W の量子の揺れは入れていない。W の運動方程式と合うのは W = 0, ±1 のときだけで、ほかの定数 W では拘束の式としてだけ成り立つ。
-/
import CFT.Quantum.ConstraintAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

set_option maxHeartbeats 1000000

namespace CFT.MassAct -- 再

open Set Filter Topology MeasureTheory CFT.Canon CFT.XV12CanonicalMass
open scoped ContDiff

/-- k = r² − 2mr + q₂（定義） -/
def kj (m q r : ℝ) : ℝ := r ^ 2 - 2 * m * r + q

/-- w² = (r r′)² − Λ²k（定義） -/
def Pj (m q L r r1 : ℝ) : ℝ := (r * r1) ^ 2 - L ^ 2 * kj m q r

/-- 密度 w − y(log(y + w) − log Λ)（定義） -/
noncomputable def sj (m q L r r1 : ℝ) : ℝ :=
  √(Pj m q L r r1) - r * r1 * (Real.log (r * r1 + √(Pj m q L r r1)) - Real.log L)

/-- S_m（定義） -/
noncomputable def Sm (m q x0 x1 : ℝ) (z : Fld) : ℝ := ∫ x in x0..x1, sj m q (z 0 x) (z 1 x) (deriv (z 1) x)

/-- w = √((r r′)² − Λ²k) を場で書いたもの（定義） -/
noncomputable def wF (m q : ℝ) (z : Fld) (x : ℝ) : ℝ := √(Pj m q (z 0 x) (z 1 x) (deriv (z 1) x))

/-- 定義域（定義）：C³ 級で、区間の上で Λ, r > 0、w² > 0、y + w > 0 -/
structure Dom (m q x0 x1 : ℝ) (z : Fld) : Prop where
  smooth : ∀ k, C3 (z k)
  L0 : ∀ x ∈ Icc x0 x1, 0 < z 0 x
  r0 : ∀ x ∈ Icc x0 x1, 0 < z 1 x
  P0 : ∀ x ∈ Icc x0 x1, 0 < Pj m q (z 0 x) (z 1 x) (deriv (z 1) x)
  y0 : ∀ x ∈ Icc x0 x1, 0 < z 1 x * deriv (z 1) x + wF m q z x

/-- δS_m/δΛ = w/Λ（定義） -/
noncomputable def gL (m q : ℝ) (z : Fld) (x : ℝ) : ℝ := wF m q z x / z 0 x

/-- δS_m/δr = (r(r r′)′ − r y Λ′/Λ − Λ²(r − m))/w（定義） -/
noncomputable def gR (m q : ℝ) (z : Fld) (x : ℝ) : ℝ :=
  (z 1 x * (deriv (z 1) x ^ 2 + z 1 x * deriv (deriv (z 1)) x)
    - z 1 x * (z 1 x * deriv (z 1) x) * deriv (z 0) x / z 0 x - z 0 x ^ 2 * (z 1 x - m)) / wF m q z x

/-- S_m の微分の組（定義） -/
noncomputable def gS (m q : ℝ) (z : Fld) : Fld := fun k x => ![gL m q z x, gR m q z x, 0, 0, 0, 0] k

/-- 計算：曲線に沿った η = log(y + w) − log Λ の微分 -/
theorem eta_line {L r r1 : ℝ → ℝ} {dL dr dr1 t m q w : ℝ} (hL : HasDerivAt L dL t) (hr : HasDerivAt r dr t)
    (hr1 : HasDerivAt r1 dr1 t) (L0 : 0 < L t) (P0 : 0 < Pj m q (L t) (r t) (r1 t))
    (hw : w = √(Pj m q (L t) (r t) (r1 t))) (y0 : 0 < r t * r1 t + w) :
    HasDerivAt (fun s => √(Pj m q (L s) (r s) (r1 s)))
      ((r t * r1 t * (dr * r1 t + r t * dr1) - kj m q (r t) * L t * dL - L t ^ 2 * (r t - m) * dr) / w) t ∧
    HasDerivAt (fun s => Real.log (r s * r1 s + √(Pj m q (L s) (r s) (r1 s))) - Real.log (L s))
      ((dr * r1 t + r t * dr1) / w - r t * r1 t * dL / (L t * w) - L t ^ 2 * (r t - m) * dr / (w * (r t * r1 t + w))) t := by
  have w0 : 0 < w := by rw [hw]; exact Real.sqrt_pos.mpr P0
  have w2 : w ^ 2 = (r t * r1 t) ^ 2 - L t ^ 2 * kj m q (r t) := by rw [hw, Real.sq_sqrt P0.le]; rfl
  have hy := hr.mul hr1
  have hk : HasDerivAt (fun s => kj m q (r s)) (2 * (r t - m) * dr) t := by
    have := ((hr.pow 2).sub (hr.const_mul (2 * m))).add_const q
    refine this.congr_deriv ?_
    norm_num
    ring
  have hP : HasDerivAt (fun s => Pj m q (L s) (r s) (r1 s))
      (2 * (r t * r1 t) * (dr * r1 t + r t * dr1) - (2 * L t * dL * kj m q (r t) + L t ^ 2 * (2 * (r t - m) * dr))) t := by
    have := (hy.pow 2).sub ((hL.pow 2).mul hk)
    refine this.congr_deriv ?_
    norm_num
  have hs := hP.sqrt P0.ne'
  rw [← hw] at hs
  have a : HasDerivAt (fun s => √(Pj m q (L s) (r s) (r1 s)))
      ((r t * r1 t * (dr * r1 t + r t * dr1) - kj m q (r t) * L t * dL - L t ^ 2 * (r t - m) * dr) / w) t := by
    refine hs.congr_deriv ?_
    field_simp
    ring
  refine ⟨a, ?_⟩
  have y0' : 0 < r t * r1 t + √(Pj m q (L t) (r t) (r1 t)) := by rw [← hw]; exact y0
  have b := ((hy.add a).log y0'.ne').sub (hL.log L0.ne')
  refine b.congr_deriv ?_
  try simp only [Pi.add_apply, Pi.mul_apply]
  rw [← hw]
  have e : kj m q (r t) = ((r t * r1 t) ^ 2 - w ^ 2) / L t ^ 2 := by
    rw [w2]; field_simp
  rw [e]
  have h1 := y0.ne'
  have h2 := w0.ne'
  have h3 := L0.ne'
  field_simp
  ring

/-- 計算：曲線に沿った密度の微分 ds = (w/Λ)dΛ − η dy − Λ²(r − m)/(y + w) dr -/
theorem sj_line {L r r1 : ℝ → ℝ} {dL dr dr1 t m q w : ℝ} (hL : HasDerivAt L dL t) (hr : HasDerivAt r dr t)
    (hr1 : HasDerivAt r1 dr1 t) (L0 : 0 < L t) (P0 : 0 < Pj m q (L t) (r t) (r1 t))
    (hw : w = √(Pj m q (L t) (r t) (r1 t))) (y0 : 0 < r t * r1 t + w) :
    HasDerivAt (fun s => sj m q (L s) (r s) (r1 s))
      (w / L t * dL - (Real.log (r t * r1 t + w) - Real.log (L t)) * (dr * r1 t + r t * dr1)
        - L t ^ 2 * (r t - m) / (r t * r1 t + w) * dr) t := by
  obtain ⟨a, b⟩ := eta_line hL hr hr1 L0 P0 hw y0
  have w0 : 0 < w := by rw [hw]; exact Real.sqrt_pos.mpr P0
  have w2 : w ^ 2 = (r t * r1 t) ^ 2 - L t ^ 2 * kj m q (r t) := by rw [hw, Real.sq_sqrt P0.le]; rfl
  refine (a.sub ((hr.mul hr1).mul b)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [← hw]
  have e : kj m q (r t) = ((r t * r1 t) ^ 2 - w ^ 2) / L t ^ 2 := by
    rw [w2]; field_simp
  rw [e]
  have h1 := y0.ne'
  have h2 := w0.ne'
  have h3 := L0.ne'
  generalize Real.log (r t * r1 t + w) - Real.log (L t) = η
  field_simp
  ring

theorem wF_pos {m q x0 x1 : ℝ} {z : Fld} (D : Dom m q x0 x1 z) {x : ℝ} (hx : x ∈ Icc x0 x1) : 0 < wF m q z x :=
  Real.sqrt_pos.mpr (D.P0 x hx)

theorem wF_cont {m q : ℝ} {z : Fld} (hz : ∀ k, C3 (z k)) : Continuous (wF m q z) := by
  have j0 := jets (hz 0)
  have j1 := jets (hz 1)
  have c0 := j0.2.2.1
  have c1 := j1.2.2.1
  have c2 := j1.2.2.2.1
  unfold wF Pj kj
  fun_prop

theorem gS_cont {m q x0 x1 : ℝ} {z : Fld} (D : Dom m q x0 x1 z) (k : Fin 6) : ContinuousOn (gS m q z k) (Icc x0 x1) := by
  have j0 := jets (D.smooth 0)
  have j1 := jets (D.smooth 1)
  have c0 := j0.2.2.1.continuousOn (s := Icc x0 x1)
  have c0' := j0.2.2.2.1.continuousOn (s := Icc x0 x1)
  have c1 := j1.2.2.1.continuousOn (s := Icc x0 x1)
  have c1' := j1.2.2.2.1.continuousOn (s := Icc x0 x1)
  have c1'' := j1.2.2.2.2.1.continuousOn (s := Icc x0 x1)
  have cw := (wF_cont (m := m) (q := q) D.smooth).continuousOn (s := Icc x0 x1)
  have n0 : ∀ x ∈ Icc x0 x1, z 0 x ≠ 0 := fun x hx => (D.L0 x hx).ne'
  have nw : ∀ x ∈ Icc x0 x1, wF m q z x ≠ 0 := fun x hx => (wF_pos D hx).ne'
  fin_cases k
  · exact cw.div c0 n0
  · exact (((c1.mul ((c1'.pow 2).add (c1.mul c1''))).sub (((c1.mul (c1.mul c1')).mul c0').div c0 n0)).sub
      ((c0.pow 2).mul (c1.sub continuousOn_const))).div cw nw
  all_goals exact continuousOn_const

/-- 汎関数の微分（実際の変分） -/
theorem sm_grad {m q x0 x1 : ℝ} (h01 : x0 ≤ x1) {z : Fld} (D : Dom m q x0 x1 z) :
    IsGrad x0 x1 (Sm m q x0 x1) z (gS m q z) := by
  refine ⟨gS_cont D, fun δ hδ => ?_⟩
  have jz := fun k => jets (D.smooth k)
  have jd := fun k => jets (contDiff_infty.1 (hδ.smooth k) 3)
  have huI : uIcc x0 x1 = Icc x0 x1 := uIcc_of_le h01
  let A : ℝ × ℝ → ℝ := fun p => z 0 p.2 + p.1 * δ 0 p.2
  let B : ℝ × ℝ → ℝ := fun p => z 1 p.2 + p.1 * δ 1 p.2
  let C : ℝ × ℝ → ℝ := fun p => deriv (z 1) p.2 + p.1 * deriv (δ 1) p.2
  have pw : ∀ {f g : ℝ → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.2 + p.1 * g p.2) := fun hf hg =>
    (hf.comp contDiff_snd).add (contDiff_fst.mul (hg.comp contDiff_snd))
  have cA : ContDiff ℝ 1 A := pw (jz 0).2.2.2.2.2.1 (jd 0).2.2.2.2.2.1
  have cB : ContDiff ℝ 1 B := pw (jz 1).2.2.2.2.2.1 (jd 1).2.2.2.2.2.1
  have cC : ContDiff ℝ 1 C := pw (jz 1).2.2.2.2.2.2.1 (jd 1).2.2.2.2.2.2.1
  have cP : ContDiff ℝ 1 (fun p => Pj m q (A p) (B p) (C p)) := by
    unfold Pj kj
    exact ((cB.mul cC).pow 2).sub ((cA.pow 2).mul (((cB.pow 2).sub (contDiff_const.mul cB)).add contDiff_const))
  let V : Set (ℝ × ℝ) := {p | 0 < A p} ∩ ({p | 0 < Pj m q (A p) (B p) (C p)} ∩
    {p | 0 < B p * C p + √(Pj m q (A p) (B p) (C p))})
  have hV : IsOpen V := (isOpen_lt continuous_const cA.continuous).inter
    ((isOpen_lt continuous_const cP.continuous).inter
      (isOpen_lt continuous_const ((cB.mul cC).continuous.add (Real.continuous_sqrt.comp cP.continuous))))
  let F : ℝ × ℝ → ℝ := fun p => sj m q (A p) (B p) (C p)
  have hF : ContDiffOn ℝ 1 F V := by
    have s1 : ContDiffOn ℝ 1 (fun p => √(Pj m q (A p) (B p) (C p))) V := cP.contDiffOn.sqrt fun p hp => hp.2.1.ne'
    have s2 : ContDiffOn ℝ 1 (fun p => Real.log (B p * C p + √(Pj m q (A p) (B p) (C p)))) V :=
      ((cB.mul cC).contDiffOn.add s1).log fun p hp => hp.2.2.ne'
    have s3 : ContDiffOn ℝ 1 (fun p => Real.log (A p)) V := cA.contDiffOn.log fun p hp => hp.1.ne'
    exact s1.sub ((cB.mul cC).contDiffOn.mul (s2.sub s3))
  have h0 : ∀ x ∈ Icc x0 x1, ((0, x) : ℝ × ℝ) ∈ V := fun x hx => by
    have a0 : A (0, x) = z 0 x := by simp [A]
    have b0 : B (0, x) = z 1 x := by simp [B]
    have c0 : C (0, x) = deriv (z 1) x := by simp [C]
    refine ⟨?_, ?_, ?_⟩
    · show 0 < A (0, x); rw [a0]; exact D.L0 x hx
    · show 0 < Pj m q (A (0, x)) (B (0, x)) (C (0, x)); rw [a0, b0, c0]; exact D.P0 x hx
    · show 0 < B (0, x) * C (0, x) + √(Pj m q (A (0, x)) (B (0, x)) (C (0, x))); rw [a0, b0, c0]; exact D.y0 x hx
  let et : ℝ → ℝ := fun x => Real.log (z 1 x * deriv (z 1) x + wF m q z x) - Real.log (z 0 x)
  -- 端の項 −η r δr とその微分
  let P0 : ℝ → ℝ := fun x => -(et x * (z 1 x * δ 1 x))
  let P1 : ℝ → ℝ := fun x => -((gR m q z x + z 0 x ^ 2 * (z 1 x - m) / (z 1 x * deriv (z 1) x + wF m q z x)) * δ 1 x
    + et x * (deriv (z 1) x * δ 1 x + z 1 x * deriv (δ 1) x))
  have hP0 : ∀ x ∈ uIcc x0 x1, HasDerivAt P0 (P1 x) x := by
    intro x hx
    rw [huI] at hx
    have e := (eta_line (m := m) (q := q) ((jz 0).1 x) ((jz 1).1 x) ((jz 1).2.1 x) (D.L0 x hx) (D.P0 x hx)
      (w := wF m q z x) rfl (D.y0 x hx)).2
    have k := (e.mul (((jz 1).1 x).mul ((jd 1).1 x))).neg
    refine k.congr_deriv ?_
    have h1 := (D.y0 x hx).ne'
    have h2 := (wF_pos D hx).ne'
    have h3 := (D.L0 x hx).ne'
    simp only [P1, et, gR, Pi.mul_apply]
    rw [show √(Pj m q (z 0 x) (z 1 x) (deriv (z 1) x)) = wF m q z x from rfl]
    generalize Real.log (z 1 x * deriv (z 1) x + wF m q z x) - Real.log (z 0 x) = η
    field_simp
    ring
  have hD : ∀ x ∈ Icc x0 x1, HasDerivAt (fun e => F (e, x)) (∑ k, gS m q z k x * δ k x + P1 x) 0 := by
    intro x hx
    have ln : ∀ c d : ℝ, HasDerivAt (fun e : ℝ => c + e * d) d 0 := fun c d => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
    have k := sj_line (m := m) (q := q) (w := wF m q z x) (ln (z 0 x) (δ 0 x)) (ln (z 1 x) (δ 1 x))
      (ln (deriv (z 1) x) (deriv (δ 1) x)) (by simpa using D.L0 x hx) (by simpa using D.P0 x hx)
      (by simp [wF]) (by simpa using D.y0 x hx)
    refine k.congr_deriv ?_
    rw [Fin.sum_univ_six]
    have g0 : gS m q z 0 x = wF m q z x / z 0 x := rfl
    have g1 : gS m q z 1 x = gR m q z x := rfl
    have g2 : gS m q z 2 x = 0 := rfl
    have g3 : gS m q z 3 x = 0 := rfl
    have g4 : gS m q z 4 x = 0 := rfl
    have g5 : gS m q z 5 x = 0 := rfl
    rw [g0, g1, g2, g3, g4, g5]
    simp only [P1, et, zero_mul, add_zero]
    ring
  have key := param_deriv1 hV hF h01 h0 hD
  have k0 : ∀ k, ContinuousOn (z k) (Icc x0 x1) := fun k => (jz k).2.2.1.continuousOn
  have k1 : ∀ k, ContinuousOn (deriv (z k)) (Icc x0 x1) := fun k => (jz k).2.2.2.1.continuousOn
  have d0 : ∀ k, ContinuousOn (δ k) (Icc x0 x1) := fun k => (jd k).2.2.1.continuousOn
  have d1 : ∀ k, ContinuousOn (deriv (δ k)) (Icc x0 x1) := fun k => (jd k).2.2.2.1.continuousOn
  have cw := (wF_cont (m := m) (q := q) D.smooth).continuousOn (s := Icc x0 x1)
  have cy : ContinuousOn (fun x => z 1 x * deriv (z 1) x + wF m q z x) (Icc x0 x1) := ((k0 1).mul (k1 1)).add cw
  have cet : ContinuousOn et (Icc x0 x1) :=
    (cy.log fun x hx => (D.y0 x hx).ne').sub ((k0 0).log fun x hx => (D.L0 x hx).ne')
  have cg : ContinuousOn (gR m q z) (Icc x0 x1) := gS_cont D 1
  have cP1 : ContinuousOn P1 (Icc x0 x1) :=
    (((cg.add ((((k0 0).pow 2).mul ((k0 1).sub continuousOn_const)).div cy fun x hx => (D.y0 x hx).ne')).mul (d0 1)).add
      (cet.mul (((k1 1).mul (d0 1)).add ((k0 1).mul (d1 1))))).neg
  have iP1 : IntervalIntegrable P1 volume x0 x1 := ContinuousOn.intervalIntegrable (by rw [huI]; exact cP1)
  have iS : IntervalIntegrable (fun x => ∑ k, gS m q z k x * δ k x) volume x0 x1 :=
    ContinuousOn.intervalIntegrable (by
      rw [huI]
      exact continuousOn_finset_sum _ fun k _ => (gS_cont D k).mul (d0 k))
  have hzero : ∫ x in x0..x1, P1 x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP0 iP1]
    have a := (test_end (hδ.supp 1) (x := x1) (fun h => lt_irrefl _ h.2)).1
    have b := (test_end (hδ.supp 1) (x := x0) (fun h => lt_irrefl _ h.1)).1
    simp only [P0]
    rw [a, b]
    ring
  rw [intervalIntegral.integral_add iS iP1, hzero, add_zero] at key
  have e1 : (fun e : ℝ => Sm m q x0 x1 (fun k x => z k x + e * δ k x)) = fun e => ∫ x in x0..x1, F (e, x) := by
    funext e
    have q1 : deriv (fun x => z 1 x + e * δ 1 x) = fun x => deriv (z 1) x + e * deriv (δ 1) x :=
      funext fun x => (((jz 1).1 x).add (((jd 1).1 x).const_mul e)).deriv
    unfold Sm
    refine intervalIntegral.integral_congr fun x _ => ?_
    show sj m q (z 0 x + e * δ 0 x) (z 1 x + e * δ 1 x) (deriv (fun x => z 1 x + e * δ 1 x) x) = F (e, x)
    rw [q1]
  rw [e1]
  exact key

end CFT.MassAct
