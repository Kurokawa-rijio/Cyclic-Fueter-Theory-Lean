/-
  鍵 K2（XV.20 の見出し）：Dirac 場 (1) 帽子の上の方程式。

  1. 質量のない Dirac 場の共形不変性と ℝ × S³ への帰着：計量 Ω²(−dη² + g_{S³})（Ω > 0 は任意の微分可能な関数）と、左不変な SU(2) の場
     A = iλ τ_a θ^a について、ψ = Ω^{−3/2}(χ₁, χ₂) が Dψ = 0 をみたす ⇔ i∂_ηχ₂ = D_λχ₂、i∂_ηχ₁ = −D_λχ₁。
  2. S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2。[K_a, K_b] = iε_abc K_c、T = τ/2。
  3. λ = 0 のなめらかな固有関数の固有値の全体は { ±(n + 3/2) : n ≥ 0 }。
  4. K = 0 の一重項（ヘッジホッグ）の固有値は 3/2 − 3λ = −(3/2)f（f = 2λ − 1）で、0 になるのは帽子 λ = 1/2 だけ。
  5. 帽子のなめらかなゼロモードの全体は、定数の一重項の張る 1 次元の空間。
  6. K = 1/2（ΣX_a²ζ = −3ζ、S³ の上の一次式）の ζ を一つ決めるごとに、ζs と D(ζs) の張る 2 次元の空間（全角運動量 1/2）は帽子の D で
     不変で、行列は [[0, √3], [√3, 0]]、固有値は ±√3。K = 1/2 かつ全角運動量 1/2 の固有値がこれに限ることは `S3DiracSquare`。
  範囲：4 次元の Dirac 作用素は、時間と空間の枠を ℍ∖{0} ≅ ℝ × S³ の上にとったもの。断面はなめらかな関数（C^∞）。
-/
import CFT.Quantum.S3DiracSpectrum
import CFT.Quantum.S3DiracTotalSpin
import CFT.Quantum.CylinderDiracReduction

namespace CFT.S3Op -- XV.20 の見出し（K2）（監査し直し）

open Quaternion CFT.S3Dirac Matrix CFT.LorentzDirac

/-- 自由なスペクトル（定理・重）：μ がなめらかな固有関数をもつ ⇔ μ = ±(n + 3/2)（n ≥ 0） -/
theorem free_spectrum_iff (μ : ℂ) :
    (∃ ψ : S3 → V4, Sm ψ ∧ (∃ p, ψ p ≠ 0) ∧ ∀ p, dirac 0 ψ p = μ • ψ p)
      ↔ ∃ n : ℕ, μ = (n : ℂ) + 3 / 2 ∨ μ = -((n : ℂ) + 3 / 2) := by
  constructor
  · rintro ⟨ψ, h, hne, hD⟩
    exact free_eigenvalue h μ hD hne
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨psiPlus n, psiPlus_sm n, (psi_ne n).1, free_plus n⟩
    · exact ⟨psiMinus n, psiMinus_sm n, (psi_ne n).2, free_minus n⟩

/-- ヘッジホッグ（定理・中）：固有値 3/2 − 3λ = −(3/2)(2λ − 1) で、0 ⇔ λ = 1/2 -/
theorem hedgehog_level (lam : ℂ) :
    (∀ (c : ℂ) (p : S3), dirac lam (fun _ => c • CFT.AlphaV.singlet) p = (3 / 2 - 3 * lam) • (c • CFT.AlphaV.singlet))
      ∧ 3 / 2 - 3 * lam = -(3 / 2) * (2 * lam - 1) ∧ (3 / 2 - 3 * lam = 0 ↔ lam = 1 / 2) := by
  refine ⟨fun c p => dirac_singlet lam c p, by ring1, fun h => ?_, fun h => ?_⟩
  · linear_combination (-(1 / 3 : ℂ)) * h
  · rw [h]
    norm_num

/-- 4 次元の解の例（定理・中）：帽子の一重項 ψ = Ω^{−3/2}(c s, c′ s) は、Ω > 0 が何であっても質量のない Dirac 方程式をみたす -/
theorem cap_solution {Ω : ℍ[ℝ] → ℝ} (c c' : ℂ) (η : ℝ) (p : S3)
    (hΩ : DifferentiableAt ℝ Ω (Real.exp η • (p : ℍ[ℝ]))) (h0 : 0 < Ω (Real.exp η • (p : ℍ[ℝ]))) :
    ldirac sgn (fun a y => (Ω y)⁻¹ • cylE a y) (fun k y => Ω y • cylT k y) gam (capA fun _ => 1 / 2)
      (fun y => Ω y ^ (-(3 / 2) : ℝ) • ((c • CFT.AlphaV.singlet, c' • CFT.AlphaV.singlet) : V4 × V4))
      (Real.exp η • (p : ℍ[ℝ])) = 0 := by
  have hz : (3 / 2 - 3 * (1 / 2) : ℂ) = 0 := by norm_num
  refine (massless_dirac_iff (fun _ => 1 / 2) (χ := fun _ => (c • CFT.AlphaV.singlet, c' • CFT.AlphaV.singlet)) hΩ h0
    (differentiableAt_const _)).mpr ⟨?_, ?_⟩
  · show Complex.I • deriv (fun _ : ℝ => c' • CFT.AlphaV.singlet) η
      = dirac (1 / 2) (fun _ => c' • CFT.AlphaV.singlet) p
    rw [deriv_const, dirac_singlet, hz, zero_smul, smul_zero]
  · show Complex.I • deriv (fun _ : ℝ => c • CFT.AlphaV.singlet) η
      = -dirac (1 / 2) (fun _ => c • CFT.AlphaV.singlet) p
    rw [deriv_const, dirac_singlet, hz, zero_smul, smul_zero, neg_zero]

/-- 【XV.20】Dirac 場 (1) 帽子の上の方程式の見出し（組立て定理・重）。外部の定理の仮定はない -/
theorem xv20_headline :
    -- 0. ℍ∖{0} ≅ ℝ × S³ の正規直交枠：θ^k(E_a) = δ_ka、θ⁰ = d log‖q‖ = dη、Σθ^kθ^k = |dq|²/|q|²、A(E₀) = 0、A(E_b) = iλτ_b
    (∀ q : ℍ[ℝ], q ≠ 0 → (∀ k a : Fin 4, cylT k q (cylE a q) = CFT.FrameDirac.dl k a)
      ∧ HasFDerivAt (fun y : ℍ[ℝ] => Real.log ‖y‖) (cylT 0 q) q
      ∧ (∀ v w : ℍ[ℝ], cylT 0 q v * cylT 0 q w + ∑ a : Fin 3, cylT a.succ q v * cylT a.succ q w
          = (rq q)⁻¹ * innerSL ℝ v w)
      ∧ ∀ lam : ℍ[ℝ] → ℂ, capA lam q (cylE 0 q) = 0 ∧ ∀ b : Fin 3, capA lam q (cylE b.succ q) = tamD b (lam q))
    -- 1. 共形不変性と ℝ × S³ への帰着
    ∧ (∀ (lam : ℍ[ℝ] → ℂ) (Ω : ℍ[ℝ] → ℝ) (χ : ℍ[ℝ] → V4 × V4) (η : ℝ) (p : S3),
      DifferentiableAt ℝ Ω (Real.exp η • (p : ℍ[ℝ])) → 0 < Ω (Real.exp η • (p : ℍ[ℝ])) →
      DifferentiableAt ℝ χ (Real.exp η • (p : ℍ[ℝ])) →
      (ldirac sgn (fun a y => (Ω y)⁻¹ • cylE a y) (fun k y => Ω y • cylT k y) gam (capA lam)
          (fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y) (Real.exp η • (p : ℍ[ℝ])) = 0
        ↔ (Complex.I • deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).2) η
              = dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).2) p)
          ∧ Complex.I • deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).1) η
              = -dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).1) p))
    -- 2. D_λ = 2σ·(K + λT) + 3/2
    ∧ (∀ (f : S3 → ℂ), Sm f → ∀ (a b : Fin 3) (p : S3),
        Kop a (Kop b f) p - Kop b (Kop a f) p = Complex.I * ∑ c, ((eps a b c : ℝ) : ℂ) * Kop c f p)
    ∧ (∀ (lam : ℂ) (ψ : S3 → V4) (p : S3), dirac lam ψ p
        = (2 : ℂ) • ∑ a, sgm a *ᵥ (Kop a ψ p + lam • ((1 / 2 : ℂ) • (tam a *ᵥ ψ p))) + (3 / 2 : ℂ) • ψ p)
    -- 3. 自由なスペクトル
    ∧ (∀ μ : ℂ, (∃ ψ : S3 → V4, Sm ψ ∧ (∃ p, ψ p ≠ 0) ∧ ∀ p, dirac 0 ψ p = μ • ψ p)
        ↔ ∃ n : ℕ, μ = (n : ℂ) + 3 / 2 ∨ μ = -((n : ℂ) + 3 / 2))
    -- 4. ヘッジホッグ
    ∧ (∀ lam : ℂ, (∀ (c : ℂ) (p : S3), dirac lam (fun _ => c • CFT.AlphaV.singlet) p
          = (3 / 2 - 3 * lam) • (c • CFT.AlphaV.singlet))
        ∧ 3 / 2 - 3 * lam = -(3 / 2) * (2 * lam - 1) ∧ (3 / 2 - 3 * lam = 0 ↔ lam = 1 / 2))
    -- 5. 帽子のゼロモードは一つ
    ∧ (∀ ψ : S3 → V4, (Sm ψ ∧ ∀ p, dirac (1 / 2) ψ p = 0)
        ↔ ψ ∈ Submodule.span ℂ {fun _ : S3 => CFT.AlphaV.singlet})
    ∧ Module.finrank ℂ (Submodule.span ℂ {fun _ : S3 => CFT.AlphaV.singlet} : Submodule ℂ (S3 → V4)) = 1
    -- 6. K = 1/2 の ζ ごとの、全角運動量 1/2 の 2 次元の不変部分空間：行列と ±√3
    ∧ (∃ ζ : S3 → ℂ, Sm ζ ∧ (∀ p, lap ζ p = -3 * ζ p) ∧ ∃ p, ζ p ≠ 0)
    ∧ ∀ ζ : S3 → ℂ, Sm ζ → (∀ p, lap ζ p = -3 * ζ p) → (∃ p, ζ p ≠ 0) →
        ∃ Φ Φ' : S3 → V4, Sm Φ ∧ Sm Φ' ∧ (∀ p, Φ p = ζ p • CFT.AlphaV.singlet)
          ∧ (∀ p, casimir Φ p = (3 / 4 : ℂ) • Φ p) ∧ (∀ p, casimir Φ' p = (3 / 4 : ℂ) • Φ' p)
          ∧ (∀ α β : ℂ, (∀ p, α • Φ p + β • Φ' p = 0) → α = 0 ∧ β = 0)
          ∧ (∀ (α β : ℂ) (p : S3), dirac (1 / 2) (fun p => α • Φ p + β • Φ' p) p
              = (halfM *ᵥ ![α, β]) 0 • Φ p + (halfM *ᵥ ![α, β]) 1 • Φ' p)
          ∧ (∀ p, dirac (1 / 2) (fun p => (1 : ℂ) • Φ p + (1 : ℂ) • Φ' p) p
              = (Real.sqrt 3 : ℂ) • ((1 : ℂ) • Φ p + (1 : ℂ) • Φ' p))
          ∧ ∀ p, dirac (1 / 2) (fun p => (1 : ℂ) • Φ p + (-1 : ℂ) • Φ' p) p
              = (-(Real.sqrt 3 : ℂ)) • ((1 : ℂ) • Φ p + (-1 : ℂ) • Φ' p) := by
  refine ⟨fun q hq => ⟨cyl_dual hq, cylT_zero hq, cyl_metric hq, fun lam => capA_frame lam hq⟩,
    fun lam Ω χ η p hΩ h0 h => massless_dirac_iff lam hΩ h0 h, fun f h a b p => Kop_commutator h a b p,
    dirac_eq_K, free_spectrum_iff, hedgehog_level, zeroMode_iff_mem_span, zeroMode_finrank,
    ⟨zf, zf_sm, lap_zf.1, lap_zf.2⟩, ?_⟩
  intro ζ h hl hne
  obtain ⟨Φ, Φ', s1, s2, e1, li, act, ep, em⟩ := cap_half_block h hl hne
  have hΦ : Φ = tower ζ := funext fun p => (e1 p).trans (tower_eq ζ p).symm
  have r3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have rn : (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro k
    rw [k, zero_mul] at r3
    exact absurd r3 (by norm_num)
  -- D Φ = √3 Φ′
  have hD : ∀ p, dirac (1 / 2) (tower ζ) p = (Real.sqrt 3 : ℂ) • Φ' p := by
    intro p
    have t1 := act 1 0 p
    have m0 : (halfM *ᵥ ![(1 : ℂ), 0]) 0 = 0 := by simp [halfM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have m1 : (halfM *ᵥ ![(1 : ℂ), 0]) 1 = (Real.sqrt 3 : ℂ) := by
      simp [halfM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e2 : (fun p => (1 : ℂ) • Φ p + (0 : ℂ) • Φ' p) = tower ζ := by
      funext q
      rw [hΦ, one_smul, zero_smul, add_zero]
    rw [m0, m1, e2, zero_smul, zero_add] at t1
    exact t1
  obtain hc := casimir_half (1 / 2) h hl
  have hΦ' : Φ' = fun q => (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) q + (0 : ℂ) • dirac (1 / 2) (tower ζ) q := by
    funext q
    rw [hD q, smul_smul, inv_mul_cancel₀ rn, one_smul, zero_smul, add_zero]
  refine ⟨Φ, Φ', s1, s2, e1, fun p => ?_, fun p => ?_, li, act, ep, em⟩
  · rw [hΦ]
    exact (hc p).1
  · have hs := dirac_sm (1 / 2) (tower_sm h)
    have t := casimir_lin (Real.sqrt 3 : ℂ)⁻¹ 0 hs hs p
    rw [← hΦ', (hc p).2, zero_smul, add_zero, smul_comm, hD p, smul_smul (Real.sqrt 3 : ℂ)⁻¹, inv_mul_cancel₀ rn,
      one_smul] at t
    exact t

end CFT.S3Op
