/-
  鍵 K2（XV.20 の最後の節）：帽子の Dirac 作用素の 2 乗と、K = 1/2・全角運動量 1/2 の部分の固有値。

  D = D_{1/2} = 2σ·K + σ·τ/2 + 3/2 について
    D² = 2ΣK_a² + 2ΣG_a² = −½ΣX_a² + 2ΣG_a²（`dirac_half_sq`、K_a = −(i/2)X_a、G_a = K_a + σ_a/2 + τ_a/2）。
  {σ_a, σ_b} = 2δ_ab と [K_a, K_b] = iε_abc K_c から出る。
  したがって K(K+1) = 3/4 かつ j(j+1) = 3/4 のなめらかな関数の上では D² = 3 で、固有値は √3 と −√3 に限り、
  どちらも実際に現れる（`xv20_half_levels`）。
  注意：全角運動量 1/2 だけを決めても、K = 3/2 の部分が別にある。K と j の両方を決める必要がある。
-/
import CFT.Quantum.S3DiracHeadline

namespace CFT.S3Op -- D² = 2K² + 2G²（XV.20、鍵 K2）

open Quaternion CFT.S3Dirac Matrix

/-- 計算（重）：一点での恒等式 D² = −½ΣX_a² + 2ΣG_a²。y a c は X_aX_cψ、x c は X_cψ、v は ψ の値。
    仮定は交換関係 [X_a, X_b] = −2ε_abc X_c の値だけ -/
theorem sq_point (y : Fin 3 → Fin 3 → V4) (x : Fin 3 → V4) (v : V4) (h01 : ∀ i, y 0 1 i - y 1 0 i = -2 * x 2 i)
    (h12 : ∀ i, y 1 2 i - y 2 1 i = -2 * x 0 i) (h20 : ∀ i, y 2 0 i - y 0 2 i = -2 * x 1 i) :
    dm (1 / 2) (fun a => dm (1 / 2) (y a) (x a)) (dm (1 / 2) x v)
      = (-(1 / 2) : ℂ) • ∑ a, y a a
        + (2 : ℂ) • ∑ a, ((-(Complex.I / 2)) • ((-(Complex.I / 2)) • y a a + mop a (x a))
          + mop a ((-(Complex.I / 2)) • x a + mop a v)) := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dm00]
    simp only [mop, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (-Complex.I) * h01 (0, 0) + (-Complex.I) * h12 (1, 0) + (-1) * h20 (1, 0) + (-Complex.I^2*y 1 1
      (0, 0) + Complex.I*y 0 1 (0, 0) - Complex.I*y 1 0 (0, 0) + Complex.I*y 1 2 (1, 0) - Complex.I*y 2 1 (1, 0) + v
      (0, 0) - v (1, 1) + 2*x 1 (1, 0) + y 0 0 (0, 0)/2 - y 0 2 (1, 0) + y 1 1 (0, 0)/2 + y 2 0 (1, 0) + y 2 2 (0,
      0)/2) * Complex.I_sq
  · rw [dm01]
    simp only [mop, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (-Complex.I) * h01 (0, 1) + (-Complex.I) * h12 (1, 1) + (-1) * h20 (1, 1) + (-Complex.I^2*y 1 1
      (0, 1) + Complex.I*y 0 1 (0, 1) - Complex.I*y 1 0 (0, 1) + Complex.I*y 1 2 (1, 1) - Complex.I*y 2 1 (1, 1) + v
      (0, 1) + v (1, 0) + 2*x 1 (1, 1) + y 0 0 (0, 1)/2 - y 0 2 (1, 1) + y 1 1 (0, 1)/2 + y 2 0 (1, 1) + y 2 2 (0,
      1)/2) * Complex.I_sq
  · rw [dm10]
    simp only [mop, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (Complex.I) * h01 (1, 0) + (-Complex.I) * h12 (0, 0) + (1) * h20 (0, 0) + (-Complex.I^2*y 1 1
      (1, 0) - Complex.I*y 0 1 (1, 0) + Complex.I*y 1 0 (1, 0) + Complex.I*y 1 2 (0, 0) - Complex.I*y 2 1 (0, 0) + v
      (0, 1) + v (1, 0) - 2*x 1 (0, 0) + y 0 0 (1, 0)/2 + y 0 2 (0, 0) + y 1 1 (1, 0)/2 - y 2 0 (0, 0) + y 2 2 (1,
      0)/2) * Complex.I_sq
  · rw [dm11]
    simp only [mop, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, dm00, dm01, dm10, dm11, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linear_combination (Complex.I) * h01 (1, 1) + (-Complex.I) * h12 (0, 1) + (1) * h20 (0, 1) + (-Complex.I^2*y 1 1
      (1, 1) - Complex.I*y 0 1 (1, 1) + Complex.I*y 1 0 (1, 1) + Complex.I*y 1 2 (0, 1) - Complex.I*y 2 1 (0, 1) - v
      (0, 0) + v (1, 1) - 2*x 1 (0, 1) + y 0 0 (1, 1)/2 + y 0 2 (0, 1) + y 1 1 (1, 1)/2 - y 2 0 (0, 1) + y 2 2 (1,
      1)/2) * Complex.I_sq

/-- 定理（重）：なめらかな ψ について D_{1/2}(D_{1/2}ψ) = −½ΣX_a²ψ + 2ΣG_a²ψ -/
theorem dirac_half_sq {ψ : S3 → V4} (h : Sm ψ) (p : S3) :
    dirac (1 / 2) (dirac (1 / 2) ψ) p = (-(1 / 2) : ℂ) • ∑ a, Xd a (Xd a ψ) p + (2 : ℂ) • casimir ψ p := by
  have r01 : ∀ i, Xd 0 (Xd 1 ψ) p i - Xd 1 (Xd 0 ψ) p i = -2 * Xd 2 ψ p i := by
    intro i
    have k := congrFun (Xd_commutator h 0 1 p) i
    rw [Fin.sum_univ_three] at k
    have k' : Xd 0 (Xd 1 ψ) p i - Xd 1 (Xd 0 ψ) p i = (-(2 * (0 : ℝ))) • Xd 0 ψ p i + (-(2 * (0 : ℝ))) • Xd 1 ψ p i
        + (-(2 * (1 : ℝ))) • Xd 2 ψ p i := k
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul] at k'
    push_cast at k'
    linear_combination k'
  have r12 : ∀ i, Xd 1 (Xd 2 ψ) p i - Xd 2 (Xd 1 ψ) p i = -2 * Xd 0 ψ p i := by
    intro i
    have k := congrFun (Xd_commutator h 1 2 p) i
    rw [Fin.sum_univ_three] at k
    have k' : Xd 1 (Xd 2 ψ) p i - Xd 2 (Xd 1 ψ) p i = (-(2 * (1 : ℝ))) • Xd 0 ψ p i + (-(2 * (0 : ℝ))) • Xd 1 ψ p i
        + (-(2 * (0 : ℝ))) • Xd 2 ψ p i := k
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul] at k'
    push_cast at k'
    linear_combination k'
  have r20 : ∀ i, Xd 2 (Xd 0 ψ) p i - Xd 0 (Xd 2 ψ) p i = -2 * Xd 1 ψ p i := by
    intro i
    have k := congrFun (Xd_commutator h 2 0 p) i
    rw [Fin.sum_univ_three] at k
    have k' : Xd 2 (Xd 0 ψ) p i - Xd 0 (Xd 2 ψ) p i = (-(2 * (0 : ℝ))) • Xd 0 ψ p i + (-(2 * (1 : ℝ))) • Xd 1 ψ p i
        + (-(2 * (0 : ℝ))) • Xd 2 ψ p i := k
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul] at k'
    push_cast at k'
    linear_combination k'
  have e1 : (fun a => Xd a (dirac (1 / 2) ψ) p) = fun a => dm (1 / 2) (fun c => Xd a (Xd c ψ) p) (Xd a ψ p) :=
    funext fun a => Xd_dirac (1 / 2) h a p
  have e2 : casimir ψ p = ∑ a, ((-(Complex.I / 2)) • ((-(Complex.I / 2)) • Xd a (Xd a ψ) p + mop a (Xd a ψ p))
      + mop a ((-(Complex.I / 2)) • Xd a ψ p + mop a (ψ p))) := by
    unfold casimir
    refine Finset.sum_congr rfl fun a _ => ?_
    show (-(Complex.I / 2)) • Xd a (Gop a ψ) p + mop a (Gop a ψ p) = _
    rw [Xd_Gop h a a p]
    rfl
  show dm (1 / 2) (fun a => Xd a (dirac (1 / 2) ψ) p) (dirac (1 / 2) ψ p) = _
  rw [e1, e2]
  exact sq_point (fun a c => Xd a (Xd c ψ) p) (fun c => Xd c ψ p) (ψ p) r01 r12 r20

/-- 補題（中）：DΨ = μΨ なら μ²Ψ = −½ΣX_a²Ψ + 2ΣG_a²Ψ -/
theorem sq_eigen {Ψ : S3 → V4} (h : Sm Ψ) {μ : ℂ} (hD : ∀ p, dirac (1 / 2) Ψ p = μ • Ψ p) (p : S3) :
    (μ * μ) • Ψ p = (-(1 / 2) : ℂ) • ∑ a, Xd a (Xd a Ψ) p + (2 : ℂ) • casimir Ψ p := by
  have e1 : dirac (1 / 2) Ψ = fun q => μ • Ψ q + (0 : ℂ) • Ψ q := by
    funext q
    rw [hD q, zero_smul, add_zero]
  rw [← dirac_half_sq h p, e1, dirac_lin (1 / 2) μ 0 h h p, hD p, zero_smul, add_zero, smul_smul]

/-- 定理（重）：帽子（λ = 1/2）で、K(K+1) = 3/4（ΣX_a²Ψ = −3Ψ）かつ全角運動量 j(j+1) = 3/4 のなめらかな Ψ ≠ 0 が
    DΨ = μΨ をみたすのは、μ = √3 または μ = −√3 のときで、そのときに限る -/
theorem xv20_half_levels (μ : ℂ) :
    (∃ Ψ : S3 → V4, Sm Ψ ∧ (∃ p, Ψ p ≠ 0) ∧ (∀ p, ∑ a, Xd a (Xd a Ψ) p = (-3 : ℂ) • Ψ p)
        ∧ (∀ p, casimir Ψ p = (3 / 4 : ℂ) • Ψ p) ∧ ∀ p, dirac (1 / 2) Ψ p = μ • Ψ p)
      ↔ μ = (Real.sqrt 3 : ℂ) ∨ μ = -(Real.sqrt 3 : ℂ) := by
  have r3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor
  · rintro ⟨Ψ, h, ⟨p, hp⟩, hX, hG, hD⟩
    have k := sq_eigen h hD p
    rw [hX p, hG p, smul_smul, smul_smul, ← add_smul] at k
    have k2 : (μ * μ - 3) • Ψ p = 0 := by
      rw [sub_smul, k, ← sub_smul]
      norm_num
    have k3 : μ * μ - 3 = 0 := (smul_eq_zero.mp k2).resolve_right hp
    have k4 : (μ - (Real.sqrt 3 : ℂ)) * (μ + (Real.sqrt 3 : ℂ)) = 0 := by linear_combination k3 - r3
    exact (mul_eq_zero.mp k4).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · obtain ⟨-, -, -, -, -, -, -, -, ⟨ζ, hζ, hl, hne⟩, H⟩ := xv20_headline
    obtain ⟨Φ, Φ', s1, s2, -, c1, c2, li, -, ep, em⟩ := H ζ hζ hl hne
    have mk : ∀ ε μ : ℂ, μ * μ = 3 → (∀ p, dirac (1 / 2) (fun p => (1 : ℂ) • Φ p + ε • Φ' p) p
        = μ • ((1 : ℂ) • Φ p + ε • Φ' p)) →
        ∃ Ψ : S3 → V4, Sm Ψ ∧ (∃ p, Ψ p ≠ 0) ∧ (∀ p, ∑ a, Xd a (Xd a Ψ) p = (-3 : ℂ) • Ψ p)
          ∧ (∀ p, casimir Ψ p = (3 / 4 : ℂ) • Ψ p) ∧ ∀ p, dirac (1 / 2) Ψ p = μ • Ψ p := by
      intro ε μ hμ hD
      have sm : Sm fun p => (1 : ℂ) • Φ p + ε • Φ' p := (s1.clm (csm 1)).add (s2.clm (csm ε))
      have hG : ∀ p, casimir (fun p => (1 : ℂ) • Φ p + ε • Φ' p) p = (3 / 4 : ℂ) • ((1 : ℂ) • Φ p + ε • Φ' p) := by
        intro p
        rw [casimir_lin 1 ε s1 s2 p, c1 p, c2 p, smul_add, smul_comm (1 : ℂ), smul_comm ε]
      refine ⟨_, sm, ?_, fun p => ?_, hG, hD⟩
      · by_contra hn
        push_neg at hn
        exact one_ne_zero (li 1 ε hn).1
      · show ∑ a, Xd a (Xd a fun p => (1 : ℂ) • Φ p + ε • Φ' p) p = (-3 : ℂ) • ((1 : ℂ) • Φ p + ε • Φ' p)
        have k : (μ * μ) • ((1 : ℂ) • Φ p + ε • Φ' p) = (-(1 / 2) : ℂ) • ∑ a, Xd a (Xd a fun p => (1 : ℂ) • Φ p + ε • Φ' p) p
            + (2 : ℂ) • casimir (fun p => (1 : ℂ) • Φ p + ε • Φ' p) p := sq_eigen sm hD p
        rw [hG p, hμ] at k
        generalize ∑ a, Xd a (Xd a fun p => (1 : ℂ) • Φ p + ε • Φ' p) p = S at k ⊢
        generalize (1 : ℂ) • Φ p + ε • Φ' p = w at k ⊢
        have k2 : (-(1 / 2) : ℂ) • S = (3 : ℂ) • w - (2 : ℂ) • (3 / 4 : ℂ) • w := eq_sub_of_add_eq k.symm
        have k3 : S = (-2 : ℂ) • ((-(1 / 2) : ℂ) • S) := by
          rw [smul_smul]
          norm_num
        rw [k3, k2]
        module
    rintro (rfl | rfl)
    · exact mk 1 _ r3 ep
    · exact mk (-1) _ (by linear_combination r3) em

end CFT.S3Op
