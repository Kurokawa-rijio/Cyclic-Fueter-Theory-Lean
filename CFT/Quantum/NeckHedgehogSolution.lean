/-
  XV.22（11）：0 でない解の例。

  動径の関数 f が sin ρ·f′ = (W + ½cos ρ)f をみたせば、Ψ = (f(ρ)ε, 0)（ρ = 2arctan|x|）は、直交座標の枠の Dirac 方程式 D_直交Ψ = 0 の解（`radial_solution`）。
  W = 0 では f = √(sin ρ)。これは x ≠ 0 で C¹ 級で、x ≠ 0 のどこでも 0 でなく、UΨ も一方向の単極子の中の Dirac 方程式の 0 でない解（`xv22_solution`）。
  だから、W = 0 の場合に、`xv22_axis_iff`・`xv22_solutions` の同値は 0 でない解をもつ。
-/
import CFT.Quantum.NeckHedgehogFields

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.TwistDirac CFT.BridgeTwist Matrix CFT.FrameDirac CFT.LorentzDirac Set

theorem nr_pos_of_ne {x : Fin 3 → ℝ} (h : x ≠ 0) : 0 < nr x := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => h ?_
  have k := nr_sq x
  rw [← e] at k
  have a0 := sq_nonneg (x 0)
  have a1 := sq_nonneg (x 1)
  have a2 := sq_nonneg (x 2)
  funext i
  refine pow_eq_zero_iff two_ne_zero |>.1 ?_
  fin_cases i
  · show x 0 ^ 2 = 0
    linarith
  · show x 1 ^ 2 = 0
    linarith
  · show x 2 ^ 2 = 0
    linarith

theorem cC_zero (w l κ : ℝ) (x : Fin 3 → ℝ) : cC w l κ x (fun _ => 0) 0 = 0 := by
  have i : ∀ A : M2c, isoR A 0 = 0 := fun A => Matrix.zero_mul _
  unfold cC
  simp only [i, add_zero, map_zero, smul_zero, Finset.sum_const_zero]

/-- 計算（中）：一重項の上の直交座標の側の成分 -/
theorem cC_singlet (w l κ q f f1 : ℝ) (x : Fin 3 → ℝ) :
    cC w l κ x (fun a => (x a / nr x) • q • ((f1 : ℂ) • e2)) ((f : ℂ) • e2)
      = ((nr x / l * (q * f1 + f * ((1 - w) / nr x)) + κ * f : ℝ) : ℂ) • xe x := by
  have t1 : ∑ a, gL a ((x a / nr x) • q • ((f1 : ℂ) • e2)) = ((q : ℂ) * (f1 : ℂ)) • xe x := by
    rw [← sum_xhat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.map_smul, _root_.map_smul, gL_smul, ← Complex.coe_smul q, smul_smul, smul_comm]
  have t3 : ∑ a, (x a / nr x) • gL a ((f : ℂ) • e2) = (f : ℂ) • xe x := by
    rw [← sum_xhat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gL_smul, smul_comm]
  unfold cC
  simp only [map_add, Finset.sum_add_distrib]
  rw [t1, t3, hedge_singlet, ← add_smul, ← Complex.coe_smul (nr x / l), ← Complex.coe_smul κ, smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- 動径の一重項の場 (f(2arctan|x|)ε, 0)（定義） -/
noncomputable def Rs (f : ℝ → ℝ) (z : ℝ × (Fin 3 → ℝ)) : V2 × V2 := ((f (2 * arctan (nr z.2)) : ℂ) • e2, 0)

/-- 定理（重）：sin ρ·f′ = (W + ½cos ρ)f なら (fε, 0) は Dirac 方程式の解 -/
theorem radial_solution {l : ℝ} (hl : 0 < l) {W f : ℝ → ℝ} {f1 : ℝ} {z : ℝ × (Fin 3 → ℝ)} (hz : z.2 ≠ 0) (hf : HasDerivAt f f1 (2 * arctan (nr z.2)))
    (ode : sin (2 * arctan (nr z.2)) * f1 = (W (2 * arctan (nr z.2)) + cos (2 * arctan (nr z.2)) / 2) * f (2 * arctan (nr z.2))) :
    Dc l W (Rs f) z = 0 := by
  obtain ⟨η, x⟩ := z
  have s0 : 0 < nr x := nr_pos_of_ne hz
  have hρ := rho_mem s0
  have sρ := sin_pos_of_mem_Ioo hρ
  obtain ⟨-, -, -, d⟩ := neck_radial hl hρ
  have t : tan (2 * arctan (nr x) / 2) = nr x := Sn_rho _
  rw [t] at d
  have ha : HasDerivAt (fun ρ => l / sin ρ) (-(l * cos (2 * arctan (nr x))) / sin (2 * arctan (nr x)) ^ 2) (2 * arctan (nr x)) :=
    ((hasDerivAt_const _ l).div (hasDerivAt_sin _) sρ.ne').congr_deriv (by ring)
  have hc : HasDerivAt (fun ρ => (f ρ : ℂ) • e2) ((f1 : ℂ) • e2) (2 * arctan (nr x)) := HasDerivAt.smul_const (HasDerivAt.ofReal_comp hf) e2
  obtain ⟨g1, g2⟩ := radial_partial (h := fun ρ => (f ρ : ℂ) • e2) (P := fun s => 2 * arctan s) (x := x) s0 d hc
  have D : HasFDerivAt (Rs f) (((fderiv ℝ (fun y => (f (2 * arctan (nr y)) : ℂ) • e2) x).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).prod 0) (η, x) :=
    (HasFDerivAt.comp (η, x) (g := fun y => (f (2 * arctan (nr y)) : ℂ) • e2) (f := Prod.snd) g1.hasFDerivAt hasFDerivAt_snd).prod (hasFDerivAt_const (0 : V2) (η, x))
  refine (cart_dirac (P := fun s => 2 * arctan s) (W := W) hl s0 ha (div_pos hl sρ) d D.differentiableAt).trans ?_
  rw [D.fderiv]
  refine Prod.ext ?_ ?_
  · show (l / sin (2 * arctan (nr x)))⁻¹ • (0 : V2) + cC _ l _ x (fun _ => 0) 0 = 0
    rw [cC_zero, smul_zero, add_zero]
  · show -((l / sin (2 * arctan (nr x)))⁻¹ • fderiv ℝ (fun y => (f (2 * arctan (nr y)) : ℂ) • e2) x 0)
      + cC (W (2 * arctan (nr x))) l _ x (fun b => fderiv ℝ (fun y => (f (2 * arctan (nr y)) : ℂ) • e2) x (Pi.single b 1)) ((f (2 * arctan (nr x)) : ℂ) • e2) = 0
    have e : (fun b => fderiv ℝ (fun y => (f (2 * arctan (nr y)) : ℂ) • e2) x (Pi.single b 1))
        = fun a => (x a / nr x) • (l / (l / sin (2 * arctan (nr x))) / nr x) • ((f1 : ℂ) • e2) := funext g2
    rw [map_zero, smul_zero, neg_zero, zero_add, e, cC_singlet]
    have ode' : sin (2 * arctan (nr x)) * f1 = (W (2 * arctan (nr x)) + cos (2 * arctan (nr x)) / 2) * f (2 * arctan (nr x)) := ode
    have l0 := hl.ne'
    generalize f (2 * arctan (nr x)) = F at *
    generalize W (2 * arctan (nr x)) = w at *
    generalize cos (2 * arctan (nr x)) = c at *
    generalize sin (2 * arctan (nr x)) = S at *
    generalize nr x = s at *
    have S0 := sρ.ne'
    have s1 := s0.ne'
    have z : s / l * (l / (l / S) / s * f1 + F * ((1 - w) / s)) + (-(l * c) / S ^ 2 / (l / S) ^ 2 / 2 - 1 / l) * F = (S * f1 - (w + c / 2) * F) / l := by
      have q1 : l / (l / S) = S := by field_simp
      have q2 : -(l * c) / S ^ 2 / (l / S) ^ 2 = -c / l := by field_simp; ring
      have q3 : s / l * (S / s * f1 + F * ((1 - w) / s)) = (S * f1 + F * (1 - w)) / l := by
        have h1 : S / s * f1 + F * ((1 - w) / s) = (S * f1 + F * (1 - w)) / s := by ring
        rw [h1, div_mul_div_comm, mul_comm l s, mul_div_mul_left _ _ s1]
      rw [q1, q2, q3]
      ring
    beta_reduce
    rw [z, ode', sub_self, zero_div, Complex.ofReal_zero, zero_smul]

/-- XV.22 の W = 0 の解 (√(sin ρ)ε, 0)（定義） -/
noncomputable def Ps : ℝ × (Fin 3 → ℝ) → V2 × V2 := Rs fun ρ => √(sin ρ)

theorem Ps_smooth : ContDiffOn ℝ 1 Ps {z | z.2 ≠ 0} := by
  intro z hz
  have s0 : 0 < nr z.2 := nr_pos_of_ne hz
  have c : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun z : ℝ × (Fin 3 → ℝ) => z.2 i) z := fun i => contDiffAt_pi.1 contDiffAt_snd i
  have q : ContDiffAt ℝ 1 (fun z : ℝ × (Fin 3 → ℝ) => z.2 0 ^ 2 + z.2 1 ^ 2 + z.2 2 ^ 2) z := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)
  have q0 : z.2 0 ^ 2 + z.2 1 ^ 2 + z.2 2 ^ 2 ≠ 0 := by
    rw [← nr_sq]
    positivity
  have n : ContDiffAt ℝ 1 (fun z : ℝ × (Fin 3 → ℝ) => nr z.2) z := q.sqrt q0
  have a : ContDiffAt ℝ 1 (fun z : ℝ × (Fin 3 → ℝ) => sin (2 * arctan (nr z.2))) z := (contDiffAt_const.mul n.arctan).sin
  have r : ContDiffAt ℝ 1 (fun z : ℝ × (Fin 3 → ℝ) => √(sin (2 * arctan (nr z.2)))) z := a.sqrt (sin_pos_of_mem_Ioo (rho_mem s0)).ne'
  have r' : ContDiffAt ℝ 1 (fun z : ℝ × (Fin 3 → ℝ) => ((√(sin (2 * arctan (nr z.2))) : ℝ) : ℂ) • e2) z :=
    ContDiffAt.comp (g := fun t : ℝ => ((t : ℝ) : ℂ) • e2) z (ContinuousLinearMap.smulRight Complex.ofRealCLM e2).contDiff.contDiffAt r
  exact (r'.prod contDiffAt_const).contDiffWithinAt

theorem Ps_ne {z : ℝ × (Fin 3 → ℝ)} (hz : z.2 ≠ 0) : Ps z ≠ 0 := by
  intro h
  have k : ((√(sin (2 * arctan (nr z.2))) : ℝ) : ℂ) * 1 = 0 := congrFun (congrFun (congrArg Prod.fst h) 0) 1
  rw [mul_one, Complex.ofReal_eq_zero] at k
  exact (Real.sqrt_pos.2 (sin_pos_of_mem_Ioo (rho_mem (nr_pos_of_ne hz)))).ne' k

/-- XV.22（定理・重・主）：0 でない解。Ψ = (√(sin ρ)ε, 0) は x ≠ 0 で C¹ 級、x ≠ 0 のどこでも 0 でなく、ヘッジホッグの W = 0 の場の中の Dirac 方程式をみたす。
    UΨ も 0 < ρ < π、0 < θ < π のどこでも 0 でなく、一方向の単極子の場の中の Dirac 方程式をみたす -/
theorem xv22_solution {l : ℝ} (hl : 0 < l) :
    ContDiffOn ℝ 1 Ps {z | z.2 ≠ 0} ∧ (∀ z : ℝ × (Fin 3 → ℝ), z.2 ≠ 0 → Dc l (fun _ => 0) Ps z = 0 ∧ Ps z ≠ 0) ∧
      ∀ y, Str y → ldirac CFT.S3Op.sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gD aD (UF Sn Ps) y = 0 ∧ UF Sn Ps y ≠ 0 := by
  have a : ∀ z : ℝ × (Fin 3 → ℝ), z.2 ≠ 0 → Dc l (fun _ => 0) Ps z = 0 := fun z hz => by
    have sρ := sin_pos_of_mem_Ioo (rho_mem (nr_pos_of_ne hz))
    refine radial_solution hl hz ((hasDerivAt_sin _).sqrt sρ.ne') ?_
    have q := Real.sq_sqrt sρ.le
    have q0 := (Real.sqrt_pos.2 sρ).ne'
    generalize √(sin (2 * arctan (nr z.2))) = r at *
    rw [← q]
    field_simp
    ring
  refine ⟨Ps_smooth, fun z hz => ⟨a z hz, Ps_ne hz⟩, fun y hy => ⟨(xv22_solutions hl Ps_smooth).1 a y hy, fun h => ?_⟩⟩
  obtain ⟨⟨η, ρ⟩, ⟨θ, φ⟩⟩ := y
  have s0 := (neck_radial one_pos hy.1).1
  have o := (polar_inv (φ := φ) s0 hy.2 η).1
  have k : Ps (η, Xs (Sn ρ) θ φ) = 0 := Ut_inj h
  have o' : Off (η, Xs (Sn ρ) θ φ) := o
  refine Ps_ne (fun e => o' ?_) k
  have e' : Xs (Sn ρ) θ φ = 0 := e
  show Xs (Sn ρ) θ φ 0 ^ 2 + Xs (Sn ρ) θ φ 1 ^ 2 = 0
  rw [e']
  norm_num

theorem radial_solution_nonempty : hyp% radial_solution := by
  have h : (fun _ => 1 : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have sρ := sin_pos_of_mem_Ioo (rho_mem (nr_pos_of_ne h))
  refine ⟨1, one_pos, fun _ => 0, fun ρ => √(sin ρ), _, (0, fun _ => 1), h, (hasDerivAt_sin _).sqrt sρ.ne', ?_, trivial⟩
  have q := Real.sq_sqrt sρ.le
  have q0 := (Real.sqrt_pos.2 sρ).ne'
  beta_reduce
  generalize √(sin (2 * arctan (nr (fun _ => 1)))) = r at *
  rw [← q]
  field_simp
  ring

theorem xv22_solution_nonempty : hyp% xv22_solution := by
  have m : (1 : ℝ) < π := by linarith [pi_gt_three]
  exact ⟨⟨1, one_pos, trivial⟩, ⟨1, one_pos, (0, fun _ => 1), fun h => one_ne_zero (congrFun h 0), trivial⟩,
    ⟨1, one_pos, ((0, 1), (1, 0)), ⟨⟨one_pos, m⟩, ⟨one_pos, m⟩⟩, trivial⟩⟩

end CFT.NeckDirac
