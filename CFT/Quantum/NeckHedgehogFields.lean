/-
  XV.22（8）：U による場の対応と、Dirac 方程式の解の対応。

  x = tan(ρ/2)·x̂(θ, φ)。z 軸の外（x₁² + x₂² ≠ 0）の微分可能な場 Ψ(η, x) と、0 < ρ < π、0 < θ < π の上の、φ について 2π 周期の微分可能な場
  Φ(η, ρ, θ, φ) は、Φ = UΨ で一対一に対応し、どの W(ρ) でも D_直交Ψ = 0 ⇔ D_球面Φ = 0（`xv22_field_corr`）。W = 0 の D_球面 が XV.22 のもの（`aW_zero`）。
  逆は Ψ = U⁻¹Φ。φ の選び方（2π の整数倍）によらないので、切れ目のない場になる。
  Ψ が x ≠ 0 で C¹ 級、W が (0, π) で連続なら、z 軸の外での D_直交Ψ = 0 は、z 軸の上（球面の両極）でも成り立つ（`xv22_axis`）。
  だから、x ≠ 0 の全体での D_直交Ψ = 0 ⇔ 0 < θ < π での D_球面(UΨ) = 0（`xv22_axis_iff`。W = 0 の形は `xv22_solutions`）。
  球面の枠は両極で特異なので、UΨ そのものの両極での連続性は言わない。
-/
import CFT.Quantum.NeckHedgehogBijection
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.TwistDirac CFT.BridgeTwist Matrix CFT.FrameDirac CFT.LorentzDirac Set Filter Topology
open CFT.S3Op (sgn)

/-! ### 1. 極座標 -/

/-- z 軸の外（定義） -/
def Off (z : ℝ × (Fin 3 → ℝ)) : Prop := z.2 0 ^ 2 + z.2 1 ^ 2 ≠ 0
/-- 0 < ρ < π、0 < θ < π（定義） -/
def Str (y : X4) : Prop := y.1.2 ∈ Ioo 0 π ∧ y.2.1 ∈ Ioo 0 π
/-- |x| = tan(ρ/2)（定義） -/
noncomputable def Sn (t : ℝ) : ℝ := tan (t / 2)
/-- θ(x) = arccos(x₃/|x|)（定義） -/
noncomputable def tx (x : Fin 3 → ℝ) : ℝ := arccos (x 2 / nr x)
/-- x₁ + ix₂（定義） -/
def zx (x : Fin 3 → ℝ) : ℂ := ⟨x 0, x 1⟩

theorem rr3 (x : Fin 3 → ℝ) : rr x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := rfl

theorem nr_sq (x : Fin 3 → ℝ) : nr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (rr_nonneg x)

theorem off_pos {z : ℝ × (Fin 3 → ℝ)} (h : Off z) : 0 < nr z.2 := by
  refine Real.sqrt_pos.2 ?_
  rw [rr3]
  have : 0 < z.2 0 ^ 2 + z.2 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have := sq_nonneg (z.2 2)
  linarith

/-- φ が x の方位角（定義） -/
def Az (x : Fin 3 → ℝ) (φ : ℝ) : Prop := √(x 0 ^ 2 + x 1 ^ 2) * cos φ = x 0 ∧ √(x 0 ^ 2 + x 1 ^ 2) * sin φ = x 1

theorem acos_lt_pi {x : ℝ} : arccos x < π ↔ -1 < x := by
  constructor
  · intro h
    by_contra q
    exact h.ne (Real.arccos_eq_pi.2 (not_lt.1 q))
  · intro h
    exact lt_of_le_of_ne (arccos_le_pi x) fun e => absurd (Real.arccos_eq_pi.1 e) (not_le.2 h)

/-- 補題（中）：極座標から x に戻る -/
theorem polar {z : ℝ × (Fin 3 → ℝ)} (h : Off z) {φ : ℝ} (hφ : Az z.2 φ) : tx z.2 ∈ Ioo 0 π ∧ Xs (nr z.2) (tx z.2) φ = z.2 := by
  have s0 := off_pos h
  set x := z.2
  set s := nr x
  set R := √(x 0 ^ 2 + x 1 ^ 2)
  have Rp : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have R2 : R ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt Rp.le
  have s2 : s ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := nr_sq x
  have ab : |x 2| < s := abs_lt_of_sq_lt_sq (by linarith) s0.le
  have a1 := (abs_lt.1 ab)
  have u1 : x 2 / s < 1 := (div_lt_one s0).2 a1.2
  have u2 : -1 < x 2 / s := by
    rw [lt_div_iff₀ s0]
    linarith [a1.1]
  have ct : cos (tx x) = x 2 / s := cos_arccos u2.le u1.le
  have st : sin (tx x) = R / s := by
    have e : 1 - (x 2 / s) ^ 2 = (R / s) ^ 2 := by
      rw [div_pow, div_pow, R2]
      field_simp
      linarith
    show sin (arccos (x 2 / s)) = R / s
    rw [sin_arccos, e, Real.sqrt_sq (by positivity)]
  refine ⟨⟨arccos_pos.2 u1, acos_lt_pi.2 u2⟩, ?_⟩
  funext i
  fin_cases i
  · show s * (sin (tx x) * cos φ) = x 0
    rw [st, ← hφ.1]
    field_simp
  · show s * (sin (tx x) * sin φ) = x 1
    rw [st, ← hφ.2]
    field_simp
  · show s * cos (tx x) = x 2
    rw [ct, mul_div_cancel₀ _ s0.ne']

/-- 補題（中）：球面の点から -/
theorem polar_inv {s θ φ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioo 0 π) (η : ℝ) :
    Off (η, Xs s θ φ) ∧ nr (Xs s θ φ) = s ∧ tx (Xs s θ φ) = θ ∧ Az (Xs s θ φ) φ := by
  have st := sin_pos_of_mem_Ioo hθ
  have e : (Xs s θ φ) 0 ^ 2 + (Xs s θ φ) 1 ^ 2 = (s * sin θ) ^ 2 := by
    show (s * (sin θ * cos φ)) ^ 2 + (s * (sin θ * sin φ)) ^ 2 = _
    linear_combination (s * sin θ) ^ 2 * sin_sq_add_cos_sq φ
  have n := nr_Xs hs θ φ
  refine ⟨?_, n, ?_, ?_⟩
  · show (Xs s θ φ) 0 ^ 2 + (Xs s θ φ) 1 ^ 2 ≠ 0
    rw [e]
    positivity
  · unfold tx
    rw [n]
    show arccos (s * cos θ / s) = θ
    rw [mul_div_cancel_left₀ _ hs.ne', arccos_cos hθ.1.le hθ.2.le]
  · unfold Az
    rw [e, Real.sqrt_sq (by positivity)]
    exact ⟨by show s * sin θ * cos φ = s * (sin θ * cos φ); ring, by show s * sin θ * sin φ = s * (sin θ * sin φ); ring⟩

/-- 補題（中）：方位角は 2π の整数倍を除いて一つ -/
theorem az_unique {x : Fin 3 → ℝ} (h : x 0 ^ 2 + x 1 ^ 2 ≠ 0) {φ φ' : ℝ} (a : Az x φ) (a' : Az x φ') : ∃ n : ℤ, φ' = φ + n * (2 * π) := by
  have R0 : √(x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h))).ne'
  have c : cos φ' = cos φ := mul_left_cancel₀ R0 (a'.1.trans a.1.symm)
  have s : sin φ' = sin φ := mul_left_cancel₀ R0 (a'.2.trans a.2.symm)
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj c s)
  exact ⟨n, by linarith⟩

theorem az_one (x : Fin 3 → ℝ) : Az x (Complex.arg (zx x)) := by
  have e : Complex.abs (zx x) = √(x 0 ^ 2 + x 1 ^ 2) := Complex.abs_eq_sqrt_sq_add_sq _
  unfold Az
  rw [← e]
  exact ⟨Complex.abs_mul_cos_arg _, Complex.abs_mul_sin_arg _⟩

theorem az_two (x : Fin 3 → ℝ) : Az x (Complex.arg (-zx x) + π) := by
  have e : Complex.abs (-zx x) = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [Complex.abs.map_neg]
    exact Complex.abs_eq_sqrt_sq_add_sq _
  unfold Az
  rw [← e, cos_add_pi, sin_add_pi, mul_neg, mul_neg, Complex.abs_mul_cos_arg, Complex.abs_mul_sin_arg]
  exact ⟨neg_neg _, neg_neg _⟩

/-! ### 2. 逆の場 -/

/-- (U⁻¹Φ)(η, x)（定義）：方位角を f で選ぶ -/
noncomputable def UB (f : (Fin 3 → ℝ) → ℝ) (Φ : X4 → Fin 2 → V4) (z : ℝ × (Fin 3 → ℝ)) : V2 × V2 :=
  Ui (tx z.2) (f z.2) (Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)))

theorem rho_mem {s : ℝ} (hs : 0 < s) : 2 * arctan s ∈ Ioo 0 π := by
  have h1 := arctan_lt_pi_div_two s
  have h2 : 0 < arctan s := by
    rw [← arctan_zero]
    exact arctan_strictMono hs
  exact ⟨by linarith, by linarith⟩

theorem Sn_rho (s : ℝ) : Sn (2 * arctan s) = s := by
  unfold Sn
  rw [mul_div_cancel_left₀ _ (two_ne_zero), tan_arctan]

variable {Φ : X4 → Fin 2 → V4} {Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2}

theorem per_int (hp : ∀ η ρ θ φ, ρ ∈ Ioo 0 π → θ ∈ Ioo 0 π → Φ ((η, ρ), (θ, φ + 2 * π)) = Φ ((η, ρ), (θ, φ))) {η ρ θ : ℝ} (hρ : ρ ∈ Ioo 0 π)
    (hθ : θ ∈ Ioo 0 π) (φ : ℝ) (n : ℤ) : Φ ((η, ρ), (θ, φ + n * (2 * π))) = Φ ((η, ρ), (θ, φ)) := by
  have h : Function.Periodic (fun φ => Φ ((η, ρ), (θ, φ))) (2 * π) := fun φ => hp η ρ θ φ hρ hθ
  exact (h.int_mul n) φ

/-- 補題（中）：方位角の選び方によらない -/
theorem UB_eq (hp : ∀ η ρ θ φ, ρ ∈ Ioo 0 π → θ ∈ Ioo 0 π → Φ ((η, ρ), (θ, φ + 2 * π)) = Φ ((η, ρ), (θ, φ))) {f : (Fin 3 → ℝ) → ℝ}
    {z : ℝ × (Fin 3 → ℝ)} (h : Off z) (hf : Az z.2 (f z.2)) {φ : ℝ} (hφ : Az z.2 φ) :
    UB f Φ z = Ui (tx z.2) φ (Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, φ))) := by
  obtain ⟨n, hn⟩ := az_unique h hφ hf
  unfold UB
  rw [hn, Ui_period_int, per_int hp (rho_mem (off_pos h)) (polar h hφ).1]

/-- 補題（中）：U(U⁻¹Φ) = Φ -/
theorem UF_UB (hp : ∀ η ρ θ φ, ρ ∈ Ioo 0 π → θ ∈ Ioo 0 π → Φ ((η, ρ), (θ, φ + 2 * π)) = Φ ((η, ρ), (θ, φ))) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ∀ x, Az x (f x)) {y : X4} (hy : Str y) : UF Sn (UB f Φ) y = Φ y := by
  obtain ⟨⟨η, ρ⟩, ⟨θ, φ⟩⟩ := y
  have hρ : ρ ∈ Ioo 0 π := hy.1
  have hθ : θ ∈ Ioo 0 π := hy.2
  obtain ⟨s0, -, r, -⟩ := neck_radial one_pos hρ
  obtain ⟨o, n, t, a⟩ := polar_inv (φ := φ) s0 hθ η
  show Ut θ φ (UB f Φ (η, Xs (tan (ρ / 2)) θ φ)) = _
  rw [UB_eq hp o (hf _) a]
  show Ut θ φ (Ui (tx (Xs (tan (ρ / 2)) θ φ)) φ (Φ ((η, 2 * arctan (nr (Xs (tan (ρ / 2)) θ φ))), (tx (Xs (tan (ρ / 2)) θ φ), φ)))) = _
  rw [n, t, r, Ut_Ui]

/-- 補題（中）：UΨ′ = Φ となる Ψ′ は U⁻¹Φ だけ -/
theorem UB_unique {f : (Fin 3 → ℝ) → ℝ} (hf : ∀ x, Az x (f x)) (h : ∀ y, Str y → UF Sn Ψ y = Φ y) {z : ℝ × (Fin 3 → ℝ)} (hz : Off z) : Ψ z = UB f Φ z := by
  obtain ⟨t, e⟩ := polar hz (hf z.2)
  have k := h ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)) ⟨rho_mem (off_pos hz), t⟩
  have k' : Ut (tx z.2) (f z.2) (Ψ (z.1, Xs (Sn (2 * arctan (nr z.2))) (tx z.2) (f z.2))) = Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)) := k
  rw [Sn_rho, e] at k'
  unfold UB
  rw [← k', Ui_Ut]

/-- J⁻¹ は線形（定義） -/
noncomputable def JiL : (Fin 2 → V4) →ₗ[ℝ] V2 × V2 where
  toFun a := Ji a
  map_add' a b := by
    have h : J (Ji (a + b) - (Ji a + Ji b)) = 0 := by rw [J_sub, J_add, J_Ji, J_Ji, J_Ji, sub_self]
    exact sub_eq_zero.1 (J_inj h)
  map_smul' c a := by
    have h : J (Ji (c • a) - c • Ji a) = 0 := by rw [J_sub, J_smul, J_Ji, J_Ji, sub_self]
    exact sub_eq_zero.1 (J_inj h)

theorem off_open : IsOpen {z : ℝ × (Fin 3 → ℝ) | Off z} := by
  have c : ∀ i : Fin 3, Continuous fun z : ℝ × (Fin 3 → ℝ) => z.2 i := fun i => (continuous_apply i).comp continuous_snd
  exact isOpen_ne_fun (((c 0).pow 2).add ((c 1).pow 2)) continuous_const

theorem nr_diff {z : ℝ × (Fin 3 → ℝ)} (h : 0 < nr z.2) : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => nr z.2) z := by
  have c : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => z.2 i) z := fun i => differentiableAt_pi.1 differentiableAt_snd i
  have q : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => z.2 0 ^ 2 + z.2 1 ^ 2 + z.2 2 ^ 2) z := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)
  refine q.sqrt ?_
  have k := nr_sq z.2
  rw [← k]
  positivity

/-- 補題（重）：微分可能な方位角を選べる点では U⁻¹Φ は微分可能 -/
theorem UB_diff_at {f : (Fin 3 → ℝ) → ℝ} {z : ℝ × (Fin 3 → ℝ)} (h : Off z) (hf : Az z.2 (f z.2)) (df : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => f z.2) z)
    (hΦ : ∀ y, Str y → DifferentiableAt ℝ Φ y) : DifferentiableAt ℝ (UB f Φ) z := by
  have s0 := off_pos h
  have dn := nr_diff s0
  obtain ⟨t, -⟩ := polar h hf
  have c2 : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => z.2 2) z := differentiableAt_pi.1 differentiableAt_snd 2
  have dq : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => z.2 2 / nr z.2) z :=
    (c2.mul (dn.inv s0.ne')).congr_of_eventuallyEq (Eventually.of_forall fun z => div_eq_mul_inv _ _)
  have n1 : z.2 2 / nr z.2 ≠ 1 := fun e => (arccos_pos.1 t.1).ne e
  have n2 : z.2 2 / nr z.2 ≠ -1 := fun e => (acos_lt_pi.1 t.2).ne' e
  have dt : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => tx z.2) z := DifferentiableAt.comp (g := arccos) z (differentiableAt_arccos.2 ⟨n2, n1⟩) dq
  have dr : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => 2 * arctan (nr z.2)) z := dn.arctan.const_mul 2
  have dy : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => (((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)) : X4)) z :=
    (differentiableAt_fst.prod dr).prod (dt.prod df)
  have dΦ : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2))) z :=
    DifferentiableAt.comp (g := Φ) z (hΦ _ ⟨rho_mem s0, t⟩) dy
  have dJ : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => JiL (Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)))) z :=
    (LinearMap.toContinuousLinearMap JiL).differentiableAt.comp z dΦ
  have q1 : ∀ j l, DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => (JiL (Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)))).1 j l) z := fun j l =>
    differentiableAt_pi.1 (differentiableAt_pi.1 dJ.fst j) l
  have q2 : ∀ j l, DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => (JiL (Φ ((z.1, 2 * arctan (nr z.2)), (tx z.2, f z.2)))).2 j l) z := fun j l =>
    differentiableAt_pi.1 (differentiableAt_pi.1 dJ.snd j) l
  have dV : ∀ i j, DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => (gV (tx z.2) (f z.2))ᴴ i j) z := fun i j => by
    have k := DifferentiableAt.comp (g := fun y : X4 => gV y.2.1 y.2.2 j i) z (gV_diff _ j i) dy
    exact Complex.conjCLE.differentiableAt.comp z k
  have e : ∀ (A : M2c) (B : V2) (i k : Fin 2), rt A B i k = (A i 0 * B 0 0 + A i 1 * B 1 0) * A k 0 + (A i 0 * B 0 1 + A i 1 * B 1 1) * A k 1 := fun A B i k => by
    unfold rt
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have r : ∀ {Q : ℝ × (Fin 3 → ℝ) → V2}, (∀ j l, DifferentiableAt ℝ (fun y => Q y j l) z) → ∀ i k,
      DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => rt ((gV (tx z.2) (f z.2))ᴴ) (Q z) i k) z :=
    fun {Q} hq i k => ((((((dV i 0).mul (hq 0 0)).add ((dV i 1).mul (hq 1 0))).mul (dV k 0)).add
      ((((dV i 0).mul (hq 0 1)).add ((dV i 1).mul (hq 1 1))).mul (dV k 1)))).congr_of_eventuallyEq (Eventually.of_forall fun y => e _ _ i k)
  exact (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun k => r q1 i k).prod (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun k => r q2 i k)

theorem arg_diff {w : ℂ} (h : w ∈ Complex.slitPlane) : DifferentiableAt ℝ Complex.arg w := by
  have k : DifferentiableAt ℝ Complex.log w := (Complex.hasStrictDerivAt_log h).hasDerivAt.differentiableAt.restrictScalars ℝ
  exact (Complex.imCLM.differentiableAt.comp w k).congr_of_eventuallyEq (Eventually.of_forall fun w => (Complex.log_im w).symm)

theorem zx_diff (z : ℝ × (Fin 3 → ℝ)) : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => zx z.2) z := by
  have c : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => z.2 i) z := fun i => differentiableAt_pi.1 differentiableAt_snd i
  have k : DifferentiableAt ℝ (fun z : ℝ × (Fin 3 → ℝ) => ((z.2 0 : ℝ) : ℂ) + ((z.2 1 : ℝ) : ℂ) * Complex.I) z :=
    (Complex.ofRealCLM.differentiableAt.comp z (c 0)).add ((Complex.ofRealCLM.differentiableAt.comp z (c 1)).mul_const _)
  exact k.congr_of_eventuallyEq (Eventually.of_forall fun z => Complex.mk_eq_add_mul_I _ _)

/-- 定理（重）：U⁻¹Φ は z 軸の外で微分可能（方位角の切れ目でも） -/
theorem UB_diff (hp : ∀ η ρ θ φ, ρ ∈ Ioo 0 π → θ ∈ Ioo 0 π → Φ ((η, ρ), (θ, φ + 2 * π)) = Φ ((η, ρ), (θ, φ)))
    (hΦ : ∀ y, Str y → DifferentiableAt ℝ Φ y) {z : ℝ × (Fin 3 → ℝ)} (h : Off z) : DifferentiableAt ℝ (UB (fun x => Complex.arg (zx x)) Φ) z := by
  by_cases m : zx z.2 ∈ Complex.slitPlane
  · exact UB_diff_at h (az_one _) (DifferentiableAt.comp (g := Complex.arg) z (arg_diff m) (zx_diff z)) hΦ
  · have m' : -zx z.2 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at m ⊢
      push_neg at m
      obtain ⟨m1, m2⟩ := m
      left
      have m1' : z.2 0 ≤ 0 := m1
      have m2' : z.2 1 = 0 := m2
      have n0 : z.2 0 ≠ 0 := fun e => h (by rw [e, m2']; norm_num)
      show 0 < -(z.2 0)
      exact neg_pos.2 (lt_of_le_of_ne m1' n0)
    have k := UB_diff_at (Φ := Φ) (f := fun x => Complex.arg (-zx x) + π) h (az_two _)
      ((DifferentiableAt.comp (g := Complex.arg) z (arg_diff m') (zx_diff z).neg).add_const π) hΦ
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [off_open.mem_nhds h] with y hy
    refine (UB_eq (f := fun x => Complex.arg (zx x)) (φ := Complex.arg (-zx y.2) + π) hp hy (az_one _) (az_two _)).trans ?_
    rfl

/-! ### 3. Dirac 方程式 -/

/-- 球面の枠の Dirac 作用素（首、定義） -/
noncomputable def Ds (l : ℝ) (W : ℝ → ℝ) (Φ : X4 → Fin 2 → V4) (y : X4) : Fin 2 → V4 :=
  ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gD (aW W) Φ y
/-- 直交座標の枠の Dirac 作用素（首、定義） -/
noncomputable def Dc (l : ℝ) (W : ℝ → ℝ) (Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2) (z : ℝ × (Fin 3 → ℝ)) : V2 × V2 :=
  ldirac sgn (dcE (fun ρ => l / sin ρ) (fun s => 2 * arctan s) l) (dcT (fun ρ => l / sin ρ) (fun s => 2 * arctan s) l) gamW
    (hedA (fun s => 2 * arctan s) W) Ψ z

theorem str_open : IsOpen {y : X4 | Str y} := by
  have c1 : Continuous fun y : X4 => y.1.2 := continuous_snd.comp continuous_fst
  have c2 : Continuous fun y : X4 => y.2.1 := continuous_fst.comp continuous_snd
  exact (isOpen_Ioo.preimage c1).inter (isOpen_Ioo.preimage c2)

/-- 補題（重）：Dirac 方程式の対応（場の全体） -/
theorem dirac_zero_iff {l : ℝ} (hl : 0 < l) (W : ℝ → ℝ) (hΨ : ∀ z, Off z → DifferentiableAt ℝ Ψ z) :
    (∀ z, Off z → Dc l W Ψ z = 0) ↔ ∀ y, Str y → Ds l W (UF Sn Ψ) y = 0 := by
  have key : ∀ y, Str y → Ds l W (UF Sn Ψ) y = Ut y.2.1 y.2.2 (Dc l W Ψ (y.1.1, Xs (Sn y.1.2) y.2.1 y.2.2)) := fun y hy => by
    obtain ⟨⟨η, ρ⟩, ⟨θ, φ⟩⟩ := y
    have s0 := (neck_radial one_pos hy.1).1
    exact (xv22_dirac_corr hl hy.1 hy.2 (hΨ _ (polar_inv s0 hy.2 η).1)).1 W
  constructor
  · intro h y hy
    obtain ⟨⟨η, ρ⟩, ⟨θ, φ⟩⟩ := y
    have s0 := (neck_radial one_pos hy.1).1
    rw [key _ hy]
    have z0 : Dc l W Ψ (η, Xs (Sn ρ) θ φ) = 0 := h _ (polar_inv s0 hy.2 η).1
    show Ut θ φ (Dc l W Ψ (η, Xs (Sn ρ) θ φ)) = 0
    have u := Ut_smul θ φ 0 0
    rw [zero_smul, zero_smul] at u
    rw [z0, u]
  · intro h z hz
    obtain ⟨t, e⟩ := polar hz (az_one z.2)
    have hy : Str ((z.1, 2 * arctan (nr z.2)), (tx z.2, Complex.arg (zx z.2))) := ⟨rho_mem (off_pos hz), t⟩
    have k := h _ hy
    rw [key _ hy] at k
    have k' : Ut (tx z.2) (Complex.arg (zx z.2)) (Dc l W Ψ (z.1, Xs (Sn (2 * arctan (nr z.2))) (tx z.2) (Complex.arg (zx z.2)))) = 0 := k
    rw [Sn_rho, e] at k'
    exact Ut_inj k'

/-- XV.22（定理・重・主）：場の対応と、Dirac 方程式の解の対応。首 ds² = (ℓ/sin ρ)²(−dη² + dρ²) + ℓ²dΩ²、x = tan(ρ/2)·x̂、W は任意。
    (1) z 軸の外で微分可能な Ψ から、UΨ は 0 < ρ < π、0 < θ < π で微分可能で φ について 2π 周期、D_直交Ψ = 0 ⇔ D_球面(UΨ) = 0
    (2) 逆に、そこで微分可能で φ について 2π 周期の Φ は、z 軸の外で微分可能なただ一つの Ψ によって Φ = UΨ と書け、D_直交Ψ = 0 ⇔ D_球面Φ = 0 -/
theorem xv22_field_corr {l : ℝ} (hl : 0 < l) (W : ℝ → ℝ) :
    (∀ Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2, (∀ z, Off z → DifferentiableAt ℝ Ψ z) →
      (∀ y, Str y → DifferentiableAt ℝ (UF Sn Ψ) y) ∧ (∀ η ρ θ φ, UF Sn Ψ ((η, ρ), (θ, φ + 2 * π)) = UF Sn Ψ ((η, ρ), (θ, φ))) ∧
      ((∀ z, Off z → Dc l W Ψ z = 0) ↔ ∀ y, Str y → Ds l W (UF Sn Ψ) y = 0)) ∧
    ∀ Φ : X4 → Fin 2 → V4, (∀ y, Str y → DifferentiableAt ℝ Φ y) →
      (∀ η ρ θ φ, ρ ∈ Ioo 0 π → θ ∈ Ioo 0 π → Φ ((η, ρ), (θ, φ + 2 * π)) = Φ ((η, ρ), (θ, φ))) →
      ∃ Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2, (∀ z, Off z → DifferentiableAt ℝ Ψ z) ∧ (∀ y, Str y → UF Sn Ψ y = Φ y) ∧
        (∀ Ψ' : ℝ × (Fin 3 → ℝ) → V2 × V2, (∀ y, Str y → UF Sn Ψ' y = Φ y) → ∀ z, Off z → Ψ' z = Ψ z) ∧
        ((∀ z, Off z → Dc l W Ψ z = 0) ↔ ∀ y, Str y → Ds l W Φ y = 0) := by
  refine ⟨fun Ψ hΨ => ⟨fun y hy => ?_, fun η ρ θ φ => UF_period _ _ _ _ _ _, dirac_zero_iff hl W hΨ⟩, fun Φ hΦ hp => ?_⟩
  · obtain ⟨⟨η, ρ⟩, ⟨θ, φ⟩⟩ := y
    obtain ⟨s0, d, -, -⟩ := neck_radial one_pos hy.1
    exact UF_diff d.differentiableAt (hΨ _ (polar_inv s0 hy.2 η).1)
  · have hd : ∀ z, Off z → DifferentiableAt ℝ (UB (fun x => Complex.arg (zx x)) Φ) z := fun z hz => UB_diff hp hΦ hz
    have hU : ∀ y, Str y → UF Sn (UB (fun x => Complex.arg (zx x)) Φ) y = Φ y := fun y hy => UF_UB hp (fun x => az_one x) hy
    refine ⟨_, hd, hU, fun Ψ' h z hz => UB_unique (fun x => az_one x) h hz, (dirac_zero_iff hl W hd).trans ?_⟩
    refine forall₂_congr fun y hy => ?_
    have e : UF Sn (UB (fun x => Complex.arg (zx x)) Φ) =ᶠ[𝓝 y] Φ := by
      filter_upwards [str_open.mem_nhds hy] with y' hy' using hU y' hy'
    unfold Ds
    rw [ldirac_congr e]

/-! ### 4. z 軸の上（球面の両極） -/

theorem isoR_cont : Continuous fun p : M2c × V2 => isoR p.1 p.2 := by
  have h : Continuous fun p : M2c × V2 => (tm p.2) * (p.1)ᵀ := (continuous_snd : Continuous fun p : M2c × V2 => tm p.2).matrix_mul (continuous_fst.matrix_transpose)
  exact h

theorem gL_cont (a : Fin 3) : Continuous (gL a) := LinearMap.continuous_of_finiteDimensional _

/-- 補題（中）：直交座標の側の成分は連続 -/
theorem cC_cont {Z : Type*} [TopologicalSpace Z] {l : ℝ} {w κ : Z → ℝ} {x : Z → Fin 3 → ℝ} {d : Z → Fin 3 → V2} {χ : Z → V2} {z : Z}
    (hw : ContinuousAt w z) (hκ : ContinuousAt κ z) (hx : ContinuousAt x z) (hn : ContinuousAt (fun z => nr (x z)) z) (h0 : nr (x z) ≠ 0)
    (hd : ∀ a, ContinuousAt (fun z => d z a) z) (hχ : ContinuousAt χ z) : ContinuousAt (fun z => cC (w z) l (κ z) (x z) (d z) (χ z)) z := by
  have xi : ∀ i, ContinuousAt (fun z => x z i) z := fun i => (continuous_apply i).continuousAt.comp hx
  have q : ∀ i, ContinuousAt (fun z => x z i / nr (x z)) z := fun i => (xi i).div hn h0
  have qc : ∀ i, ContinuousAt (fun z => ((x z i / nr (x z) : ℝ) : ℂ)) z := fun i => Complex.continuous_ofReal.continuousAt.comp (q i)
  have c : ContinuousAt (fun z => (-Complex.I / 2) * (((1 - w z) / nr (x z) : ℝ) : ℂ)) z :=
    continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.sub hw).div hn h0))
  have hA : ∀ a, ContinuousAt (fun z => hedge (w z) (x z) a) z := fun a => by
    fin_cases a
    · exact c.smul (((qc 1).smul continuousAt_const).sub ((qc 2).smul continuousAt_const))
    · exact c.smul (((qc 2).smul continuousAt_const).sub ((qc 0).smul continuousAt_const))
    · exact c.smul (((qc 0).smul continuousAt_const).sub ((qc 1).smul continuousAt_const))
  have hI : ∀ a, ContinuousAt (fun z => isoR (hedge (w z) (x z) a) (χ z)) z := fun a =>
    ContinuousAt.comp (g := fun p : M2c × V2 => isoR p.1 p.2) (f := fun z => (hedge (w z) (x z) a, χ z)) isoR_cont.continuousAt ((hA a).prod hχ)
  have s1 : ContinuousAt (fun z => ∑ a, gL a (d z a + isoR (hedge (w z) (x z) a) (χ z))) z :=
    tendsto_finset_sum _ fun a _ => (gL_cont a).continuousAt.comp ((hd a).add (hI a))
  have s2 : ContinuousAt (fun z => ∑ a, (x z a / nr (x z)) • gL a (χ z)) z :=
    tendsto_finset_sum _ fun a _ => (q a).smul ((gL_cont a).continuousAt.comp hχ)
  exact ((hn.div_const l).smul s1).add (hκ.smul s2)

/-- 定理（重）：Ψ が x ≠ 0 で C¹ 級、W が (0, π) で連続なら、z 軸の外での D_直交Ψ = 0 は x ≠ 0 の全体で成り立つ -/
theorem xv22_axis {l : ℝ} (hl : 0 < l) {W : ℝ → ℝ} (hW : ContinuousOn W (Ioo 0 π)) (hΨ : ContDiffOn ℝ 1 Ψ {z | z.2 ≠ 0})
    (h : ∀ z, Off z → Dc l W Ψ z = 0) (z : ℝ × (Fin 3 → ℝ)) (hz : z.2 ≠ 0) : Dc l W Ψ z = 0 := by
  have op : IsOpen {z : ℝ × (Fin 3 → ℝ) | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have np : ∀ z : ℝ × (Fin 3 → ℝ), z.2 ≠ 0 → 0 < nr z.2 := fun z hz => by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => hz ?_
    have k := nr_sq z.2
    rw [← e] at k
    have a0 := sq_nonneg (z.2 0)
    have a1 := sq_nonneg (z.2 1)
    have a2 := sq_nonneg (z.2 2)
    funext i
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    fin_cases i
    · show z.2 0 ^ 2 = 0
      linarith
    · show z.2 1 ^ 2 = 0
      linarith
    · show z.2 2 ^ 2 = 0
      linarith
  let R : ℝ × (Fin 3 → ℝ) → ℝ := fun z => 2 * arctan (nr z.2)
  let κ : ℝ × (Fin 3 → ℝ) → ℝ := fun z => -(l * cos (R z)) / sin (R z) ^ 2 / (l / sin (R z)) ^ 2 / 2 - 1 / l
  let G : ℝ × (Fin 3 → ℝ) → V2 × V2 := fun z =>
    ((l / sin (R z))⁻¹ • (fderiv ℝ Ψ z (1, 0)).2 + cC (W (R z)) l (κ z) z.2 (fun b => (fderiv ℝ Ψ z (0, Pi.single b 1)).2) (Ψ z).2,
      -((l / sin (R z))⁻¹ • (fderiv ℝ Ψ z (1, 0)).1) + cC (W (R z)) l (κ z) z.2 (fun b => (fderiv ℝ Ψ z (0, Pi.single b 1)).1) (Ψ z).1)
  have eq : ∀ z : ℝ × (Fin 3 → ℝ), z.2 ≠ 0 → Dc l W Ψ z = G z := fun z hz => by
    have s0 := np z hz
    have hρ := rho_mem s0
    have sρ := sin_pos_of_mem_Ioo hρ
    obtain ⟨-, -, -, d⟩ := neck_radial hl hρ
    have t : tan (2 * arctan (nr z.2) / 2) = nr z.2 := Sn_rho _
    rw [t] at d
    have ha : HasDerivAt (fun ρ => l / sin ρ) (-(l * cos (R z)) / sin (R z) ^ 2) (2 * arctan (nr z.2)) :=
      ((hasDerivAt_const (R z) l).div (hasDerivAt_sin (R z)) sρ.ne').congr_deriv (by ring)
    exact cart_dirac (P := fun s => 2 * arctan s) (W := W) hl s0 ha (div_pos hl sρ) d (((hΨ.contDiffAt (op.mem_nhds hz)).differentiableAt le_rfl))
  have s0 := np z hz
  have sρ := sin_pos_of_mem_Ioo (rho_mem s0)
  have cn : ContinuousAt (fun z : ℝ × (Fin 3 → ℝ) => nr z.2) z := (nr_diff s0).continuousAt
  have cR : ContinuousAt R z := continuousAt_const.mul (continuous_arctan.continuousAt.comp cn)
  have cs : ContinuousAt (fun z => sin (R z)) z := continuous_sin.continuousAt.comp cR
  have cc : ContinuousAt (fun z => cos (R z)) z := continuous_cos.continuousAt.comp cR
  have cq : ContinuousAt (fun z => l / sin (R z)) z := continuousAt_const.div cs sρ.ne'
  have q0 : l / sin (R z) ≠ 0 := (div_pos hl sρ).ne'
  have cκ : ContinuousAt κ z := ((((continuousAt_const.mul cc).neg.div (cs.pow 2) (pow_ne_zero 2 sρ.ne')).div (cq.pow 2) (pow_ne_zero 2 q0)).div_const 2).sub continuousAt_const
  have cW : ContinuousAt (fun z => W (R z)) z := ContinuousAt.comp (g := W) (hW.continuousAt (isOpen_Ioo.mem_nhds (rho_mem s0))) cR
  have cD : ContinuousAt (fun z => fderiv ℝ Ψ z) z := (hΨ.continuousOn_fderiv_of_isOpen op le_rfl).continuousAt (op.mem_nhds hz)
  have cv : ∀ v, ContinuousAt (fun z => fderiv ℝ Ψ z v) z := fun v =>
    (ContinuousLinearMap.apply ℝ (V2 × V2) v).continuous.continuousAt.comp cD
  have cΨ : ContinuousAt Ψ z := hΨ.continuousOn.continuousAt (op.mem_nhds hz)
  have cG : ContinuousAt G z :=
    ContinuousAt.prod (((cq.inv₀ q0).smul (cv _).snd).add (cC_cont cW cκ continuousAt_snd cn s0.ne' (fun b => (cv _).snd) cΨ.snd))
      ((((cq.inv₀ q0).smul (cv _).fst).neg).add (cC_cont cW cκ continuousAt_snd cn s0.ne' (fun b => (cv _).fst) cΨ.fst))
  by_cases hzo : Off z
  · exact h z hzo
  have z01 : z.2 0 ^ 2 + z.2 1 ^ 2 = 0 := not_not.1 hzo
  have z0 : z.2 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)])
  let p : ℝ → ℝ × (Fin 3 → ℝ) := fun t => (z.1, z.2 + t • (Pi.single 0 1 : Fin 3 → ℝ))
  have p0 : p 0 = z := by
    show (z.1, z.2 + (0 : ℝ) • (Pi.single 0 1 : Fin 3 → ℝ)) = z
    rw [zero_smul, add_zero]
  have cp : ContinuousAt p 0 := by
    have c : Continuous p := continuous_const.prod_mk (continuous_const.add (continuous_id.smul continuous_const))
    exact c.continuousAt
  have po : ∀ t, t ≠ 0 → Off (p t) := fun t ht => by
    show (z.2 0 + t * (Pi.single 0 1 : Fin 3 → ℝ) 0) ^ 2 + (z.2 1 + t * (Pi.single 0 1 : Fin 3 → ℝ) 1) ^ 2 ≠ 0
    rw [z0, Pi.single_eq_same, zero_add, mul_one]
    have := sq_pos_of_ne_zero ht
    positivity
  have l1 : Tendsto (fun t => G (p t)) (𝓝[≠] 0) (𝓝 (G z)) := by
    have k : ContinuousAt (fun t => G (p t)) 0 := ContinuousAt.comp (g := G) (by rw [p0]; exact cG) cp
    have k' : Tendsto (fun t => G (p t)) (𝓝 0) (𝓝 (G (p 0))) := k
    rw [p0] at k'
    exact k'.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun t => G (p t)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have o := po t ht
    have n : (p t).2 ≠ 0 := fun e => o (by rw [e]; norm_num)
    rw [← eq _ n, h _ o]
  rw [eq z hz]
  exact tendsto_nhds_unique l1 l2

/-- 定理（重）：両極を含む形。Ψ が x ≠ 0 で C¹ 級、W が (0, π) で連続なら、x ≠ 0 の全体で D_直交Ψ = 0 ⇔ 0 < ρ < π、0 < θ < π で D_球面(UΨ) = 0 -/
theorem xv22_axis_iff {l : ℝ} (hl : 0 < l) {W : ℝ → ℝ} (hW : ContinuousOn W (Ioo 0 π)) (hΨ : ContDiffOn ℝ 1 Ψ {z | z.2 ≠ 0}) :
    (∀ z : ℝ × (Fin 3 → ℝ), z.2 ≠ 0 → Dc l W Ψ z = 0) ↔ ∀ y, Str y → Ds l W (UF Sn Ψ) y = 0 := by
  have op : IsOpen {z : ℝ × (Fin 3 → ℝ) | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have o : ∀ z : ℝ × (Fin 3 → ℝ), Off z → z.2 ≠ 0 := fun z h e => h (by rw [e]; norm_num)
  rw [← dirac_zero_iff hl W fun z hz => (hΨ.contDiffAt (op.mem_nhds (o z hz))).differentiableAt le_rfl]
  exact ⟨fun h z hz => h z (o z hz), fun h => xv22_axis hl hW hΨ h⟩

/-- XV.22（定理・重・主）：ヘッジホッグの W = 0 の場の中の Dirac 方程式の、x ≠ 0 で C¹ 級の Ψ について、
    Ψ が解 ⇔ UΨ が見出し `xv22_headline` の一方向の単極子（ゲージ場 iT₃cos θ dφ、`aD`）の中の解（0 < θ < π）。0 でない解の例は `NeckHedgehogSolution` -/
theorem xv22_solutions {l : ℝ} (hl : 0 < l) (hΨ : ContDiffOn ℝ 1 Ψ {z | z.2 ≠ 0}) :
    (∀ z : ℝ × (Fin 3 → ℝ), z.2 ≠ 0 → Dc l (fun _ => 0) Ψ z = 0) ↔
      ∀ y, Str y → ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gD aD (UF Sn Ψ) y = 0 := by
  have k := xv22_axis_iff hl (W := fun _ => 0) continuousOn_const hΨ
  unfold Ds at k
  rwa [aW_zero] at k

/-! ### 仮定をみたす例（Ψ = 0） -/

theorem Dc_zero (l : ℝ) (W : ℝ → ℝ) (z : ℝ × (Fin 3 → ℝ)) : Dc l W (fun _ => 0) z = 0 := by
  have e : ∀ g : V2 × V2 →ₗ[ℝ] V2 × V2, g 0 = 0 := fun g => g.map_zero
  unfold Dc ldirac
  refine Finset.sum_eq_zero fun a _ => ?_
  beta_reduce
  rw [fderiv_const_apply, Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by rw [e, e, smul_zero], smul_zero, sub_zero, e, add_zero]
  exact e _

theorem xv22_axis_iff_nonempty : hyp% xv22_axis_iff := ⟨fun _ => 0, 1, one_pos, fun _ => 0, continuousOn_const, contDiffOn_const, trivial⟩

theorem xv22_solutions_nonempty : hyp% xv22_solutions := ⟨fun _ => 0, 1, one_pos, contDiffOn_const, trivial⟩

theorem xv22_field_corr_nonempty : hyp% xv22_field_corr := by
  have m : (1 : ℝ) < π := by linarith [pi_gt_three]
  refine ⟨⟨1, one_pos, fun _ => 0, fun _ => 0, fun _ _ => differentiableAt_const _, ((0, 1), (1, 0)),
      ⟨⟨one_pos, m⟩, ⟨one_pos, m⟩⟩, trivial⟩,
    ⟨1, one_pos, fun _ => 0, fun _ => 0, fun _ _ => differentiableAt_const _, 0, 0, 0, 0, trivial⟩,
    ⟨1, one_pos, fun _ => 0, fun _ => 0, fun _ _ => differentiableAt_const _, trivial⟩,
    ⟨1, one_pos, fun _ => 0, fun _ => 0, fun _ _ => differentiableAt_const _, fun _ _ _ _ _ _ => rfl, trivial⟩⟩

theorem xv22_axis_nonempty : hyp% xv22_axis := by
  refine ⟨fun _ => 0, 1, one_pos, fun _ => 0, continuousOn_const, contDiffOn_const, fun z _ => ?_, (0, fun _ => 1), fun h => ?_, trivial⟩
  · exact Dc_zero 1 _ z
  · exact one_ne_zero (congrFun h 0)

end CFT.NeckDirac

