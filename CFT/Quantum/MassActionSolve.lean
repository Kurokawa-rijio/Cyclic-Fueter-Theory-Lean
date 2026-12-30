/-
  XV.13 の部品（A）：S_m と拘束の関係、一階の形の量子の方程式の解。説明は `MassAction` の冒頭。
-/
import CFT.Quantum.MassAction
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.RealDeriv

set_option maxHeartbeats 1000000

namespace CFT.MassAct -- 再

open Set Filter Topology MeasureTheory CFT.Canon CFT.XV12CanonicalMass
open scoped ContDiff

/-! ### 古典：拘束との同値 -/

/-- 計算：P_Λ = w/Λ、P_r = δS_m/δr なら H = 0 -/
theorem jetH {L r w m q r1 r2 L1 : ℝ} (hL : L ≠ 0) (hr : r ≠ 0) (hw : w ≠ 0)
    (w2 : w ^ 2 = (r * r1) ^ 2 - L ^ 2 * kj m q r) :
    gravHamiltonianJet r r1 r2 L L1 (w / L)
      ((r * (r1 ^ 2 + r * r2) - r * (r * r1) * L1 / L - L ^ 2 * (r - m)) / w) + L * q / (2 * r ^ 2) = 0 := by
  have e : q = ((r * r1) ^ 2 - w ^ 2) / L ^ 2 - r ^ 2 + 2 * m * r := by
    rw [w2]; unfold kj; field_simp; ring
  rw [e]
  unfold gravHamiltonianJet
  field_simp
  ring

/-- 計算：同じく H_x = 0（P_Λ′ は w/Λ の微分） -/
theorem jetK {L r w m q r1 r2 L1 : ℝ} (hL : L ≠ 0) (hw : w ≠ 0) (w2 : w ^ 2 = (r * r1) ^ 2 - L ^ 2 * kj m q r) :
    (r * (r1 ^ 2 + r * r2) - r * (r * r1) * L1 / L - L ^ 2 * (r - m)) / w * r1
      - L * (((r * r1 * (r1 * r1 + r * r2) - kj m q r * L * L1 - L ^ 2 * (r - m) * r1) / w * L - w * L1) / L ^ 2) = 0 := by
  have e : kj m q r = ((r * r1) ^ 2 - w ^ 2) / L ^ 2 := by
    rw [w2]; field_simp
  rw [e]
  field_simp
  ring

/-- 計算：質量 P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) + q₂/(2r) の微分は −((r′/Λ)H + (P_Λ/(rΛ))H_x) -/
theorem mass_line {L r r1 P : ℝ → ℝ} {L1 r2 P1 Q q x : ℝ} (hL : HasDerivAt L L1 x) (hr : HasDerivAt r (r1 x) x)
    (hr1 : HasDerivAt r1 r2 x) (hP : HasDerivAt P P1 x) (L0 : L x ≠ 0) (r0 : r x ≠ 0) :
    HasDerivAt (fun s => P s ^ 2 / (2 * r s) + r s / 2 * (1 - r1 s ^ 2 / L s ^ 2) + q / (2 * r s))
      (-(r1 x / L x * (gravHamiltonianJet (r x) (r1 x) r2 (L x) L1 (P x) Q + L x * q / (2 * r x ^ 2))
        + P x / (r x * L x) * (Q * r1 x - L x * P1))) x := by
  have a := (hP.pow 2).div (hr.const_mul 2) (mul_ne_zero two_ne_zero r0)
  have b := (hr.div_const 2).mul (((hr1.pow 2).div (hL.pow 2) (pow_ne_zero 2 L0)).const_sub 1)
  have c := (hasDerivAt_const x q).div (hr.const_mul 2) (mul_ne_zero two_ne_zero r0)
  refine ((a.add b).add c).congr_deriv ?_
  unfold gravHamiltonianJet
  norm_num
  field_simp
  ring

/-- W が定数、P_W = 0 のときの H と H_x -/
theorem HK_const {l W : ℝ} {z : Fld} (hW : z 2 = fun _ => W) (hP : z 5 = fun _ => 0) (x : ℝ) :
    Hd l z x = gravHamiltonianJet (z 1 x) (deriv (z 1) x) (deriv (deriv (z 1)) x) (z 0 x) (deriv (z 0) x) (z 3 x) (z 4 x)
      + z 0 x * (l ^ 2 * (1 - W ^ 2) ^ 2) / (2 * z 1 x ^ 2) ∧
    Kd z x = z 4 x * deriv (z 1) x - z 0 x * deriv (z 3) x := by
  have d : deriv (z 2) x = 0 := by rw [hW]; simp
  have e2 : z 2 x = W := by rw [hW]
  have e5 : z 5 x = 0 := by rw [hP]
  constructor
  · unfold Hd matterHamiltonianJet
    rw [d, e2, e5]
    ring
  · unfold Kd momentumConstraintJet
    rw [d, e5]
    ring

/-- 拘束の組 ⇔ ある m で運動量が S_m の微分に等しい。
    仮定：z は C³ 級、W は定数、P_W = 0、区間の内部で Λ, r, P_Λ > 0、r r′ + ΛP_Λ > 0 -/
theorem classical_iff {l W x0 x1 : ℝ} {z : Fld} (hz : ∀ k, C3 (z k)) (hW : z 2 = fun _ => W) (hP : z 5 = fun _ => 0)
    (h : ∀ x ∈ Ioo x0 x1, 0 < z 0 x ∧ 0 < z 1 x ∧ 0 < z 3 x ∧ 0 < z 1 x * deriv (z 1) x + z 0 x * z 3 x) :
    (∀ x ∈ Ioo x0 x1, Hd l z x = 0 ∧ Kd z x = 0) ↔
      ∃ m, ∀ x ∈ Ioo x0 x1, 0 < Pj m (l ^ 2 * (1 - W ^ 2) ^ 2) (z 0 x) (z 1 x) (deriv (z 1) x) ∧
        z 3 x = gL m (l ^ 2 * (1 - W ^ 2) ^ 2) z x ∧ z 4 x = gR m (l ^ 2 * (1 - W ^ 2) ^ 2) z x := by
  have jz := fun k => jets (hz k)
  set q : ℝ := l ^ 2 * (1 - W ^ 2) ^ 2 with hq
  constructor
  · intro hc
    let μ : ℝ → ℝ := fun s => z 3 s ^ 2 / (2 * z 1 s) + z 1 s / 2 * (1 - deriv (z 1) s ^ 2 / z 0 s ^ 2) + q / (2 * z 1 s)
    have hμ : ∀ x ∈ Ioo x0 x1, HasDerivAt μ 0 x := by
      intro x hx
      obtain ⟨h0, h1, _, _⟩ := h x hx
      have k := mass_line (Q := z 4 x) (q := q) ((jz 0).1 x) ((jz 1).1 x) ((jz 1).2.1 x) ((jz 3).1 x) h0.ne' h1.ne'
      refine k.congr_deriv ?_
      obtain ⟨e1, e2⟩ := HK_const (l := l) hW hP x
      rw [← e1, ← e2, (hc x hx).1, (hc x hx).2]
      ring
    rcases (Ioo x0 x1).eq_empty_or_nonempty with he | ⟨c, hcI⟩
    · exact ⟨0, fun x hx => by rw [he] at hx; exact absurd hx (not_mem_empty x)⟩
    · have hm : ∀ x ∈ Ioo x0 x1, μ x = μ c := fun x hx =>
        (convex_Ioo x0 x1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (fun y hy => (hμ y hy).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hy) (hμ y hy).differentiableAt]
            have := (hμ y hy).hasFDerivAt.fderiv
            rw [this]
            ext
            simp) hx hcI
      refine ⟨μ c, fun x hx => ?_⟩
      obtain ⟨h0, h1, h3, _⟩ := h x hx
      have e : Pj (μ c) q (z 0 x) (z 1 x) (deriv (z 1) x) = (z 0 x * z 3 x) ^ 2 := by
        rw [← hm x hx]
        have a := h0.ne'
        have b := h1.ne'
        simp only [μ, Pj, kj]
        field_simp
        ring
      have p0 : 0 < z 0 x * z 3 x := mul_pos h0 h3
      have ew : wF (μ c) q z x = z 0 x * z 3 x := by
        unfold wF; rw [e, Real.sqrt_sq p0.le]
      have e3 : z 3 x = wF (μ c) q z x / z 0 x := by rw [ew]; field_simp
      have w0 : 0 < wF (μ c) q z x := by rw [ew]; exact p0
      refine ⟨by rw [e]; positivity, e3, ?_⟩
      have w2 : wF (μ c) q z x ^ 2 = (z 1 x * deriv (z 1) x) ^ 2 - z 0 x ^ 2 * kj (μ c) q (z 1 x) := by
        rw [ew, ← e]; rfl
      have k := jetH (r2 := deriv (deriv (z 1)) x) (L1 := deriv (z 0) x) h0.ne' h1.ne' w0.ne' w2
      have k' := (HK_const (l := l) hW hP x).1
      rw [(hc x hx).1, ← hq] at k'
      rw [← e3] at k
      have f : (z 4 x - gR (μ c) q z x) * (z 3 x / z 1 x) = 0 := by
        unfold gravHamiltonianJet at k k'
        unfold gR
        linear_combination k + k'
      have := (mul_eq_zero.1 f).resolve_right (div_ne_zero h3.ne' h1.ne')
      linarith
  · rintro ⟨m, hm⟩ x hx
    obtain ⟨h0, h1, h3, _⟩ := h x hx
    obtain ⟨p0, e3, e4⟩ := hm x hx
    have w0 : 0 < wF m q z x := Real.sqrt_pos.mpr p0
    have w2 : wF m q z x ^ 2 = (z 1 x * deriv (z 1) x) ^ 2 - z 0 x ^ 2 * kj m q (z 1 x) := by
      unfold wF; rw [Real.sq_sqrt p0.le]; rfl
    obtain ⟨k1, k2⟩ := HK_const (l := l) hW hP x
    constructor
    · rw [k1, e3, e4]
      exact jetH h0.ne' h1.ne' w0.ne' w2
    · have ev : z 3 =ᶠ[𝓝 x] fun s => wF m q z s / z 0 s := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
        exact (hm s hs).2.1
      have y0 : 0 < z 1 x * deriv (z 1) x + wF m q z x := by
        have := (h x hx).2.2.2
        rw [e3] at this
        have a := h0.ne'
        rwa [show z 0 x * gL m q z x = wF m q z x by unfold gL; field_simp] at this
      have dw := (eta_line (m := m) (q := q) ((jz 0).1 x) ((jz 1).1 x) ((jz 1).2.1 x) h0 p0 (w := wF m q z x) rfl y0).1
      have d3 := (dw.div ((jz 0).1 x) h0.ne').deriv
      rw [k2, ev.deriv_eq, e4]
      rw [show deriv (fun s => wF m q z s / z 0 s) x = _ from d3]
      exact jetK h0.ne' w0.ne' w2

/-- 質量 m は一つに決まる：同じ点で同じ P_Λ を与える m は等しい -/
theorem mass_unique {m m' q : ℝ} {z : Fld} {x : ℝ} (h0 : 0 < z 0 x) (h1 : 0 < z 1 x)
    (p : 0 < Pj m q (z 0 x) (z 1 x) (deriv (z 1) x)) (p' : 0 < Pj m' q (z 0 x) (z 1 x) (deriv (z 1) x))
    (h : gL m q z x = gL m' q z x) : m = m' := by
  have e : wF m q z x = wF m' q z x := by
    unfold gL at h
    exact (div_left_inj' h0.ne').1 h
  have e2 : Pj m q (z 0 x) (z 1 x) (deriv (z 1) x) = Pj m' q (z 0 x) (z 1 x) (deriv (z 1) x) := by
    have := congrArg (fun t => t ^ 2) e
    simpa only [wF, Real.sq_sqrt p.le, Real.sq_sqrt p'.le] using this
  have e3 : (2 * z 0 x ^ 2 * z 1 x) * (m - m') = 0 := by
    unfold Pj kj at e2
    linear_combination e2
  have := (mul_eq_zero.1 e3).resolve_left (by positivity)
  linarith

/-! ### 量子：一階の形の方程式 -/

/-- 一階の形の方程式（定義）：定義域の各点とすべての変分で dΨ = (i/ħ)(∫Σ(δS_m/δq)δq dx)Ψ。
    変分は 6 成分すべてにとるので、Ψ が W と運動量の内部での変化によらないことも含む -/
def FirstOrder (m q h x0 x1 : ℝ) (Ψ : Fld → ℂ) : Prop :=
  ∀ z, Dom m q x0 x1 z → ∀ δ, IsTest x0 x1 δ →
    HasDerivAt (fun e : ℝ => Ψ (fun k x => z k x + e * δ k x))
      (Complex.I / h * ((∫ x in x0..x1, ∑ k, gS m q z k x * δ k x : ℝ) : ℂ) * Ψ z) 0

/-- e^{iS_m/ħ}（定義） -/
noncomputable def wave (m q h x0 x1 : ℝ) (z : Fld) : ℂ := Complex.exp (Complex.I / h * (Sm m q x0 x1 z : ℂ))

/-- e^{iS_m/ħ} は解 -/
theorem quantum_solution {m q x0 x1 : ℝ} (h01 : x0 ≤ x1) (h : ℝ) : FirstOrder m q h x0 x1 (wave m q h x0 x1) := by
  intro z D δ hδ
  have k := (((sm_grad h01 D).var δ hδ).ofReal_comp.const_mul (Complex.I / h)).cexp
  have e : (fun k x => z k x + (0 : ℝ) * δ k x) = z := by funext k x; ring
  refine k.congr_deriv ?_
  rw [e]
  unfold wave
  ring

/-- 線分の上での微分から値の比を出す（一般の Ψ, S） -/
theorem line_ratio {h : ℝ} (Ψ : Fld → ℂ) (S : Fld → ℝ) (z δ : Fld) (J : ℝ → ℝ)
    (hΨ : ∀ e0 ∈ Icc (0 : ℝ) 1, HasDerivAt (fun e : ℝ => Ψ (fun k x => (z k x + e0 * δ k x) + e * δ k x))
      (Complex.I / h * (J e0 : ℂ) * Ψ (fun k x => z k x + e0 * δ k x)) 0)
    (hS : ∀ e0 ∈ Icc (0 : ℝ) 1, HasDerivAt (fun e : ℝ => S (fun k x => (z k x + e0 * δ k x) + e * δ k x)) (J e0) 0) :
    Ψ (fun k x => z k x + δ k x)
      = Complex.exp (Complex.I / h * ((S (fun k x => z k x + δ k x) - S z : ℝ) : ℂ)) * Ψ z := by
  have sh : ∀ e0 e : ℝ, (fun (k : Fin 6) (x : ℝ) => (z k x + e0 * δ k x) + (e - e0) * δ k x)
      = fun k x => z k x + e * δ k x := fun e0 e => by
    funext k x
    ring
  have s0 : ∀ e0 : ℝ, HasDerivAt (fun e : ℝ => e - e0) 1 e0 := fun e0 => (hasDerivAt_id e0).sub_const e0
  have b1 : ∀ e0 ∈ Icc (0 : ℝ) 1, HasDerivAt (fun e : ℝ => Ψ (fun k x => z k x + e * δ k x))
      (Complex.I / h * (J e0 : ℂ) * Ψ (fun k x => z k x + e0 * δ k x)) e0 := fun e0 he => by
    have a := hΨ e0 he
    have a' : HasDerivAt (fun e : ℝ => Ψ (fun k x => (z k x + e0 * δ k x) + e * δ k x))
      (Complex.I / h * (J e0 : ℂ) * Ψ (fun k x => z k x + e0 * δ k x)) (e0 - e0) := by rw [sub_self]; exact a
    have b := HasDerivAt.scomp (h := fun e : ℝ => e - e0) e0 a' (s0 e0)
    rw [one_smul] at b
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
    simp only [Function.comp_apply]
    rw [sh e0 e]
  have b2 : ∀ e0 ∈ Icc (0 : ℝ) 1, HasDerivAt (fun e : ℝ => S (fun k x => z k x + e * δ k x)) (J e0) e0 :=
    fun e0 he => by
    have a := hS e0 he
    have a' : HasDerivAt (fun e : ℝ => S (fun k x => (z k x + e0 * δ k x) + e * δ k x)) (J e0) (e0 - e0) := by
      rw [sub_self]; exact a
    have b := HasDerivAt.scomp (h := fun e : ℝ => e - e0) e0 a' (s0 e0)
    rw [one_smul] at b
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
    simp only [Function.comp_apply]
    rw [sh e0 e]
  have hφ : ∀ e0 ∈ Icc (0 : ℝ) 1, HasDerivAt (fun e : ℝ => Ψ (fun k x => z k x + e * δ k x)
      * Complex.exp (-(Complex.I / h * (S (fun k x => z k x + e * δ k x) : ℂ)))) 0 e0 := fun e0 he => by
    have k := (b1 e0 he).mul (((b2 e0 he).ofReal_comp.const_mul (Complex.I / h)).neg.cexp)
    refine k.congr_deriv ?_
    ring
  have con := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (fun e he => (hφ e he).continuousAt.continuousWithinAt)
    (fun e he => (hφ e ⟨he.1, he.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have c0 : (fun (k : Fin 6) (x : ℝ) => z k x + (0 : ℝ) * δ k x) = z := by funext k x; ring
  have c1 : (fun (k : Fin 6) (x : ℝ) => z k x + (1 : ℝ) * δ k x) = fun k x => z k x + δ k x := by funext k x; ring
  simp only at con
  rw [c0, c1] at con
  have ne := Complex.exp_ne_zero (-(Complex.I / h * (S (fun k x => z k x + δ k x) : ℂ)))
  apply mul_right_cancel₀ ne
  rw [con, mul_right_comm, ← Complex.exp_add, mul_comm (Ψ z)]
  congr 2
  push_cast
  ring

/-- 解の値の比は決まる：線分 z + eδ（0 ≤ e ≤ 1）が定義域に入れば Ψ(z + δ) = e^{i(S_m(z + δ) − S_m(z))/ħ}Ψ(z) -/
theorem quantum_rigid {m q h x0 x1 : ℝ} (h01 : x0 ≤ x1) {Ψ : Fld → ℂ} (H : FirstOrder m q h x0 x1 Ψ) {z δ : Fld}
    (hδ : IsTest x0 x1 δ) (hD : ∀ e ∈ Icc (0 : ℝ) 1, Dom m q x0 x1 (fun k x => z k x + e * δ k x)) :
    Ψ (fun k x => z k x + δ k x)
      = Complex.exp (Complex.I / h * ((Sm m q x0 x1 (fun k x => z k x + δ k x) - Sm m q x0 x1 z : ℝ) : ℂ)) * Ψ z :=
  line_ratio Ψ (Sm m q x0 x1) z δ
    (fun e0 => ∫ x in x0..x1, ∑ k, gS m q (fun k x => z k x + e0 * δ k x) k x * δ k x)
    (fun e0 he => H _ (hD e0 he) δ hδ) (fun e0 he => (sm_grad h01 (hD e0 he)).var δ hδ)

end CFT.MassAct
