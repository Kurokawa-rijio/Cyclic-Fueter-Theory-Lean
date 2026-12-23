/-
  鍵 K2（XV.20 の固有関数）：S³ の上の Dirac 作用素の、明示の固有関数。

  z(p) = p₀ − ip₃、w(p) = p₁ − ip₂（S³ ⊂ ℍ = ℝ⁴ の上の線形関数、`zf`・`wf`）について
  * λ = 0：ψ = (zⁿ, 0) は固有値 n + 3/2、ψ = (i zⁿw, z^(n+1)) は固有値 −(n + 3/2)（`free_plus`・`free_minus`）。
    したがって ±(n + 3/2)（n ≥ 0）はすべて固有値。
  * λ = 1/2：ΣX_a²ζ = −κζ の関数 ζ と一重項 s について D²(ζ s) = κ ζ s（`cap_sq_singlet`）。
    K = 1/2（κ = 4·½·(3/2) = 3、ζ は q の一次式）では Φ = ζ s、Φ′ = D Φ/√3 が D Φ = √3 Φ′、D Φ′ = √3 Φ をみたし、
    この 2 次元の空間への D の制限は行列 [[0, √3], [√3, 0]]（`cap_half_block`）。固有値は ±√3。
-/
import CFT.Quantum.S3DiracOperator

namespace CFT.S3Op -- 明示の固有関数（K2）（監査し直し）

open Quaternion CFT.S3Dirac Matrix

/-! ### 線形関数 z, w -/

/-- 実の座標からつくる複素数値の線形関数 p ↦ Re ⟨u, p⟩（定義） -/
noncomputable def cof (u : ℍ[ℝ]) (p : S3) : ℂ := Complex.ofRealCLM.comp (innerSL ℝ u) (p : ℍ[ℝ])

/-- 補題（軽）：なめらか -/
theorem cof_sm (u : ℍ[ℝ]) : Sm (cof u) := Sm.lin (Complex.ofRealCLM.comp (innerSL ℝ u))

/-- 計算（中）：成分 -/
theorem cof_eq (u : ℍ[ℝ]) (p : S3) :
    cof u p = ((u.re * (p : ℍ[ℝ]).re + u.imI * (p : ℍ[ℝ]).imI + u.imJ * (p : ℍ[ℝ]).imJ + u.imK * (p : ℍ[ℝ]).imK : ℝ) : ℂ) := by
  show (((u * star (p : ℍ[ℝ])).re : ℝ) : ℂ) = _
  rw [Quaternion.mul_re, Quaternion.star_re, Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK]
  congr 1
  ring1

/-- 補題（中）：X_a⟨u, p⟩ = ⟨u, −p e_a⟩ の成分 -/
theorem Xd_cof (u : ℍ[ℝ]) (a : Fin 3) (p : S3) : Xd a (cof u) p = cof (u * e a) p := by
  refine (Xd_lin (Complex.ofRealCLM.comp (innerSL ℝ u)) a p).trans ?_
  rw [cof_eq]
  show (((u * star (fld a (p : ℍ[ℝ]))).re : ℝ) : ℂ) = _
  congr 1
  rw [fld_apply]
  fin_cases a <;> simp [e] <;> ring

/-- z(p) = p₀ − ip₃（定義） -/
noncomputable def zf (p : S3) : ℂ := cof 1 p + -Complex.I * cof (e 2) p

/-- w(p) = p₁ − ip₂（定義） -/
noncomputable def wf (p : S3) : ℂ := cof (e 0) p + -Complex.I * cof (e 1) p

/-- 補題（軽）：z はなめらか -/
theorem zf_sm : Sm zf := (cof_sm 1).add (Sm.cmul (-Complex.I) (cof_sm (e 2)))

/-- 補題（軽）：w はなめらか -/
theorem wf_sm : Sm wf := (cof_sm (e 0)).add (Sm.cmul (-Complex.I) (cof_sm (e 1)))

/-- 補題（軽）：⟨−u, p⟩ = −⟨u, p⟩ -/
theorem cof_neg (u : ℍ[ℝ]) (p : S3) : cof (-u) p = -cof u p := by
  rw [cof_eq, cof_eq, Quaternion.neg_re, Quaternion.neg_imI, Quaternion.neg_imJ, Quaternion.neg_imK]
  push_cast
  ring1

/-- 計算（軽）：四元数の積の表 -/
theorem e_table : e 0 * e 1 = e 2 ∧ e 1 * e 2 = e 0 ∧ e 2 * e 0 = e 1 ∧ e 1 * e 0 = -e 2 ∧ e 2 * e 1 = -e 0
    ∧ e 0 * e 2 = -e 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [e]

/-- 補題（中）：X_a z -/
theorem Xd_zf (a : Fin 3) (p : S3) : Xd a zf p = cof (e a) p + -Complex.I * cof (e 2 * e a) p := by
  have h : Xd a zf p = Xd a (cof 1) p + Xd a (fun p => -Complex.I * cof (e 2) p) p :=
    Xd_add (cof_sm 1) (Sm.cmul (-Complex.I) (cof_sm (e 2))) a p
  rw [h, Xd_cmul _ (cof_sm (e 2)), Xd_cof, Xd_cof, one_mul]

/-- 補題（中）：X_a w -/
theorem Xd_wf (a : Fin 3) (p : S3) : Xd a wf p = cof (e 0 * e a) p + -Complex.I * cof (e 1 * e a) p := by
  have h : Xd a wf p = Xd a (cof (e 0)) p + Xd a (fun p => -Complex.I * cof (e 1) p) p :=
    Xd_add (cof_sm (e 0)) (Sm.cmul (-Complex.I) (cof_sm (e 1))) a p
  rw [h, Xd_cmul _ (cof_sm (e 1)), Xd_cof, Xd_cof]

/-- 計算（軽）：X₁z = w -/
theorem X0z (p : S3) : Xd 0 zf p = wf p := by
  rw [Xd_zf, e_table.2.2.1]
  rfl

/-- 計算（軽）：X₂z = iw -/
theorem X1z (p : S3) : Xd 1 zf p = Complex.I * wf p := by
  rw [Xd_zf, e_table.2.2.2.2.1, cof_neg]
  unfold wf
  linear_combination (cof (e 1) p) * Complex.I_sq

/-- 計算（軽）：X₃z = iz -/
theorem X2z (p : S3) : Xd 2 zf p = Complex.I * zf p := by
  rw [Xd_zf, e_sq, cof_neg]
  unfold zf
  linear_combination (cof (e 2) p) * Complex.I_sq

/-- 計算（軽）：X₁w = −z -/
theorem X0w (p : S3) : Xd 0 wf p = -zf p := by
  rw [Xd_wf, e_sq, e_table.2.2.2.1, cof_neg, cof_neg]
  unfold zf
  ring1

/-- 計算（軽）：X₂w = iz -/
theorem X1w (p : S3) : Xd 1 wf p = Complex.I * zf p := by
  rw [Xd_wf, e_sq, e_table.1, cof_neg]
  unfold zf
  linear_combination (cof (e 2) p) * Complex.I_sq

/-- 計算（軽）：X₃w = −iw -/
theorem X2w (p : S3) : Xd 2 wf p = -Complex.I * wf p := by
  rw [Xd_wf, e_table.2.1, e_table.2.2.2.2.2, cof_neg]
  unfold wf
  linear_combination (-cof (e 1) p) * Complex.I_sq

/-- 計算（軽）：z(1) = 1 -/
theorem zf_one : zf 1 = 1 := by
  unfold zf
  rw [cof_eq, cof_eq]
  show (((1 : ℍ[ℝ]).re * (1 : ℍ[ℝ]).re + (1 : ℍ[ℝ]).imI * (1 : ℍ[ℝ]).imI + (1 : ℍ[ℝ]).imJ * (1 : ℍ[ℝ]).imJ
    + (1 : ℍ[ℝ]).imK * (1 : ℍ[ℝ]).imK : ℝ) : ℂ) + -Complex.I * (((e 2).re * (1 : ℍ[ℝ]).re + (e 2).imI * (1 : ℍ[ℝ]).imI
    + (e 2).imJ * (1 : ℍ[ℝ]).imJ + (e 2).imK * (1 : ℍ[ℝ]).imK : ℝ) : ℂ) = 1
  simp [e]

/-- 補題（中）：X₃zⁿ = in zⁿ -/
theorem X2zn (n : ℕ) (p : S3) : Xd 2 (fun p => zf p ^ n) p = (n : ℂ) * Complex.I * zf p ^ n := by
  rcases n with _ | m
  · have e1 : (fun p => zf p ^ 0) = fun _ => (1 : ℂ) := funext fun p => pow_zero _
    rw [e1, Xd_const, Nat.cast_zero, zero_mul, zero_mul]
  · rw [Xd_pow_succ zf_sm, X2z, Nat.cast_add, Nat.cast_one]
    ring1

/-- 補題（中）：(X₁ + iX₂)zⁿ = 0 -/
theorem X01zn (n : ℕ) (p : S3) :
    Xd 0 (fun p => zf p ^ n) p + Complex.I * Xd 1 (fun p => zf p ^ n) p = 0 := by
  rcases n with _ | m
  · have e1 : (fun p => zf p ^ 0) = fun _ => (1 : ℂ) := funext fun p => pow_zero _
    rw [e1, Xd_const, Xd_const, mul_zero, add_zero]
  · rw [Xd_pow_succ zf_sm, Xd_pow_succ zf_sm, X0z, X1z]
    linear_combination (((m : ℂ) + 1) * zf p ^ m * wf p) * Complex.I_sq

/-! ### 4 成分の組み立て -/

/-- 4 つの成分からつくる元（定義） -/
def mk4 (a b c d : ℂ) : V4 := fun i => ![![a, b], ![c, d]] i.1 i.2

/-- 補題（軽）：4 つの成分がなめらかなら、なめらか -/
theorem mk4_sm {a b c d : S3 → ℂ} (ha : Sm a) (hb : Sm b) (hc : Sm c) (hd : Sm d) :
    Sm fun p => mk4 (a p) (b p) (c p) (d p) := by
  refine Sm.of4 fun i => ?_
  obtain ⟨i, j⟩ := i
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- 補題（軽）：恒等的に 0 の関数 -/
theorem zero_sm : Sm fun _ : S3 => (0 : ℂ) := Sm.const 0

/-- 自由な固有関数 (zⁿ, 0)（定義） -/
noncomputable def psiPlus (n : ℕ) (p : S3) : V4 := mk4 (zf p ^ n) 0 0 0

/-- 自由な固有関数 (i zⁿw, z^(n+1))（定義） -/
noncomputable def psiMinus (n : ℕ) (p : S3) : V4 := mk4 (Complex.I * (zf p ^ n * wf p)) 0 (zf p ^ (n + 1)) 0

/-- 補題（軽）：なめらか -/
theorem psiPlus_sm (n : ℕ) : Sm (psiPlus n) := mk4_sm (zf_sm.pow n) zero_sm zero_sm zero_sm

/-- 補題（軽）：なめらか -/
theorem psiMinus_sm (n : ℕ) : Sm (psiMinus n) :=
  mk4_sm (Sm.cmul Complex.I ((zf_sm.pow n).mul wf_sm)) zero_sm (zf_sm.pow (n + 1)) zero_sm

/-- 定理（重）：D₀(zⁿ, 0) = (n + 3/2)(zⁿ, 0) -/
theorem free_plus (n : ℕ) (p : S3) : dirac 0 (psiPlus n) p = ((n : ℂ) + 3 / 2) • psiPlus n p := by
  have hs := psiPlus_sm n
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dirac00 0 hs]
    show -Complex.I * (Xd 2 (fun p => zf p ^ n) p + Xd 0 (fun _ => (0 : ℂ)) p - Complex.I * Xd 1 (fun _ => (0 : ℂ)) p)
      + 0 * zf p ^ n + 3 / 2 * zf p ^ n = ((n : ℂ) + 3 / 2) * zf p ^ n
    rw [X2zn, Xd_const, Xd_const]
    linear_combination (-(n : ℂ) * zf p ^ n) * Complex.I_sq
  · rw [dirac01 0 hs]
    show -Complex.I * (Xd 2 (fun _ => (0 : ℂ)) p + Xd 0 (fun _ => (0 : ℂ)) p - Complex.I * Xd 1 (fun _ => (0 : ℂ)) p)
      + 0 * (-0 + 2 * 0) + 3 / 2 * 0 = ((n : ℂ) + 3 / 2) * 0
    rw [Xd_const, Xd_const, Xd_const]
    ring1
  · rw [dirac10 0 hs]
    show -Complex.I * (Xd 0 (fun p => zf p ^ n) p + Complex.I * Xd 1 (fun p => zf p ^ n) p - Xd 2 (fun _ => (0 : ℂ)) p)
      + 0 * (-0 + 2 * 0) + 3 / 2 * 0 = ((n : ℂ) + 3 / 2) * 0
    rw [X01zn, Xd_const]
    ring1
  · rw [dirac11 0 hs]
    show -Complex.I * (Xd 0 (fun _ => (0 : ℂ)) p + Complex.I * Xd 1 (fun _ => (0 : ℂ)) p - Xd 2 (fun _ => (0 : ℂ)) p)
      + 0 * 0 + 3 / 2 * 0 = ((n : ℂ) + 3 / 2) * 0
    rw [Xd_const, Xd_const, Xd_const]
    ring1

/-- 定理（重）：D₀(i zⁿw, z^(n+1)) = −(n + 3/2)(i zⁿw, z^(n+1)) -/
theorem free_minus (n : ℕ) (p : S3) : dirac 0 (psiMinus n) p = (-((n : ℂ) + 3 / 2)) • psiMinus n p := by
  have hs := psiMinus_sm n
  have hzw : Sm fun p => zf p ^ n * wf p := (zf_sm.pow n).mul wf_sm
  have hX : ∀ a, Xd a (fun p => Complex.I * (zf p ^ n * wf p)) p
      = Complex.I * (Xd a (fun p => zf p ^ n) p * wf p + zf p ^ n * Xd a wf p) := by
    intro a
    rw [Xd_cmul _ hzw, Xd_mul (zf_sm.pow n) wf_sm]
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dirac00 0 hs]
    show -Complex.I * (Xd 2 (fun p => Complex.I * (zf p ^ n * wf p)) p + Xd 0 (fun p => zf p ^ (n + 1)) p
        - Complex.I * Xd 1 (fun p => zf p ^ (n + 1)) p)
      + 0 * (Complex.I * (zf p ^ n * wf p)) + 3 / 2 * (Complex.I * (zf p ^ n * wf p))
      = (-((n : ℂ) + 3 / 2)) * (Complex.I * (zf p ^ n * wf p))
    rw [hX 2, X2zn, X2w, Xd_pow_succ zf_sm, Xd_pow_succ zf_sm, X0z, X1z]
    linear_combination (2 * Complex.I * zf p ^ n * wf p) * Complex.I_sq
  · rw [dirac01 0 hs]
    show -Complex.I * (Xd 2 (fun _ => (0 : ℂ)) p + Xd 0 (fun _ => (0 : ℂ)) p - Complex.I * Xd 1 (fun _ => (0 : ℂ)) p)
      + 0 * (-0 + 2 * zf p ^ (n + 1)) + 3 / 2 * 0 = (-((n : ℂ) + 3 / 2)) * 0
    rw [Xd_const, Xd_const, Xd_const]
    ring1
  · rw [dirac10 0 hs]
    show -Complex.I * (Xd 0 (fun p => Complex.I * (zf p ^ n * wf p)) p
        + Complex.I * Xd 1 (fun p => Complex.I * (zf p ^ n * wf p)) p - Xd 2 (fun p => zf p ^ (n + 1)) p)
      + 0 * (-zf p ^ (n + 1) + 2 * 0) + 3 / 2 * zf p ^ (n + 1) = (-((n : ℂ) + 3 / 2)) * zf p ^ (n + 1)
    rw [hX 0, hX 1, X0w, X1w, Xd_pow_succ zf_sm, X2z]
    linear_combination (wf p) * X01zn n p + (-(Xd 0 (fun p => zf p ^ n) p * wf p) - Complex.I * Xd 1 (fun p => zf p ^ n) p * wf p
      - Complex.I ^ 2 * zf p ^ n * zf p + (n : ℂ) * zf p ^ n * zf p + 3 * zf p ^ n * zf p) * Complex.I_sq
  · rw [dirac11 0 hs]
    show -Complex.I * (Xd 0 (fun _ => (0 : ℂ)) p + Complex.I * Xd 1 (fun _ => (0 : ℂ)) p - Xd 2 (fun _ => (0 : ℂ)) p)
      + 0 * 0 + 3 / 2 * 0 = (-((n : ℂ) + 3 / 2)) * 0
    rw [Xd_const, Xd_const, Xd_const]
    ring1

/-- 定理（中）：どちらも 0 でない -/
theorem psi_ne (n : ℕ) : (∃ p, psiPlus n p ≠ 0) ∧ ∃ p, psiMinus n p ≠ 0 := by
  constructor
  · refine ⟨1, fun h => ?_⟩
    have k : zf 1 ^ n = 0 := congrFun h (0, 0)
    rw [zf_one, one_pow] at k
    exact one_ne_zero k
  · refine ⟨1, fun h => ?_⟩
    have k : zf 1 ^ (n + 1) = 0 := congrFun h (1, 0)
    rw [zf_one, one_pow] at k
    exact one_ne_zero k

/-! ### D_λ の線形性となめらかさ -/

/-- 補題（中）：D_λψ もなめらか -/
theorem dirac_sm (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) : Sm (dirac lam ψ) := by
  have c := fun i => h.comp4 i
  refine Sm.of4 fun i => ?_
  obtain ⟨i, j⟩ := i
  fin_cases i <;> fin_cases j
  · have e1 : (fun p => dirac lam ψ p (0, 0)) = fun p => (nu0 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p
        + lam * ψ p (0, 0)) + 3 / 2 * ψ p (0, 0) := funext fun p => dirac00 lam h p
    show Sm fun p => dirac lam ψ p (0, 0)
    rw [e1]
    exact ((nu0_sm (c _) (c _)).add (Sm.cmul lam (c _))).add (Sm.cmul (3 / 2) (c _))
  · have e1 : (fun p => dirac lam ψ p (0, 1)) = fun p => (nu0 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p
        + (lam * -1 * ψ p (0, 1) + lam * 2 * ψ p (1, 0))) + 3 / 2 * ψ p (0, 1) :=
      funext fun p => by rw [dirac01 lam h p]; ring1
    show Sm fun p => dirac lam ψ p (0, 1)
    rw [e1]
    exact ((nu0_sm (c _) (c _)).add ((Sm.cmul _ (c _)).add (Sm.cmul _ (c _)))).add (Sm.cmul (3 / 2) (c _))
  · have e1 : (fun p => dirac lam ψ p (1, 0)) = fun p => (nu1 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p
        + (lam * -1 * ψ p (1, 0) + lam * 2 * ψ p (0, 1))) + 3 / 2 * ψ p (1, 0) :=
      funext fun p => by rw [dirac10 lam h p]; ring1
    show Sm fun p => dirac lam ψ p (1, 0)
    rw [e1]
    exact ((nu1_sm (c _) (c _)).add ((Sm.cmul _ (c _)).add (Sm.cmul _ (c _)))).add (Sm.cmul (3 / 2) (c _))
  · have e1 : (fun p => dirac lam ψ p (1, 1)) = fun p => (nu1 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p
        + lam * ψ p (1, 1)) + 3 / 2 * ψ p (1, 1) := funext fun p => dirac11 lam h p
    show Sm fun p => dirac lam ψ p (1, 1)
    rw [e1]
    exact ((nu1_sm (c _) (c _)).add (Sm.cmul lam (c _))).add (Sm.cmul (3 / 2) (c _))

/-- 補題（軽）：一点での作用素の線形性 -/
theorem dm_lin (lam c d : ℂ) (x y : Fin 3 → V4) (v w : V4) :
    dm lam (fun a => c • x a + d • y a) (c • v + d • w) = c • dm lam x v + d • dm lam y w := by
  refine ext4 ?_ ?_ ?_ ?_
  · show _ = c * dm lam x v (0, 0) + d * dm lam y w (0, 0)
    rw [dm00, dm00, dm00]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring1
  · show _ = c * dm lam x v (0, 1) + d * dm lam y w (0, 1)
    rw [dm01, dm01, dm01]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring1
  · show _ = c * dm lam x v (1, 0) + d * dm lam y w (1, 0)
    rw [dm10, dm10, dm10]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring1
  · show _ = c * dm lam x v (1, 1) + d * dm lam y w (1, 1)
    rw [dm11, dm11, dm11]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring1

/-- 補題（軽）：複素数倍の写像（定義） -/
noncomputable def csm (c : ℂ) : V4 →L[ℝ] V4 := c • ContinuousLinearMap.id ℝ V4

/-- 定理（中）：D_λ(cψ + dφ) = cD_λψ + dD_λφ -/
theorem dirac_lin (lam c d : ℂ) {ψ φ : S3 → V4} (h : Sm ψ) (k : Sm φ) (p : S3) :
    dirac lam (fun p => c • ψ p + d • φ p) p = c • dirac lam ψ p + d • dirac lam φ p := by
  have h1 : ∀ a, Xd a (fun p => c • ψ p + d • φ p) p = c • Xd a ψ p + d • Xd a φ p := by
    intro a
    have t := Xd_add (h.clm (csm c)) (k.clm (csm d)) a p
    rw [Xd_clm h (csm c), Xd_clm k (csm d)] at t
    exact t
  have h2 : (fun a => Xd a (fun p => c • ψ p + d • φ p) p) = fun a => c • Xd a ψ p + d • Xd a φ p := funext h1
  show dm lam (fun a => Xd a (fun p => c • ψ p + d • φ p) p) (c • ψ p + d • φ p) = _
  rw [h2]
  exact dm_lin lam c d _ _ _ _

/-! ### 帽子の上の一重項の塔 -/

/-- 一重項に関数を掛けたもの ζ(p)·(|↑↓⟩ − |↓↑⟩)（定義） -/
noncomputable def tower (ζ : S3 → ℂ) (p : S3) : V4 := mk4 0 (ζ p) (-1 * ζ p) 0

/-- 補題（軽）：`tower` は一重項の倍数 -/
theorem tower_eq (ζ : S3 → ℂ) (p : S3) : tower ζ p = ζ p • CFT.AlphaV.singlet := by
  refine ext4 ?_ ?_ ?_ ?_
  · show 0 = ζ p * CFT.AlphaV.singlet (0, 0)
    rw [sing00]
    ring1
  · show ζ p = ζ p * CFT.AlphaV.singlet (0, 1)
    rw [sing01]
    ring1
  · show -1 * ζ p = ζ p * CFT.AlphaV.singlet (1, 0)
    rw [sing10]
    ring1
  · show 0 = ζ p * CFT.AlphaV.singlet (1, 1)
    rw [sing11]
    ring1

/-- 補題（軽）：なめらか -/
theorem tower_sm {ζ : S3 → ℂ} (h : Sm ζ) : Sm (tower ζ) := mk4_sm zero_sm h (Sm.cmul (-1) h) zero_sm

/-- 定理（重）：帽子で D²(ζ s) = κ ζ s（ΣX_a²ζ = −κζ、s は一重項）。固有値は ±√κ -/
theorem cap_sq_singlet {ζ : S3 → ℂ} (h : Sm ζ) (κ : ℂ) (hl : ∀ p, lap ζ p = -κ * ζ p) (p : S3) :
    dirac (1 / 2) (dirac (1 / 2) (tower ζ)) p = κ • tower ζ p := by
  have hs := tower_sm h
  have hD := dirac_sm (1 / 2) hs
  have hm : Sm fun p => -1 * ζ p := Sm.cmul (-1) h
  have f00 : (fun p => dirac (1 / 2) (tower ζ) p (0, 0)) = nu0 (fun _ => 0) (fun p => -1 * ζ p) := by
    funext q
    refine (dirac00 (1 / 2) hs q).trans ?_
    show nu0 (fun _ => 0) (fun p => -1 * ζ p) q + 1 / 2 * 0 + 3 / 2 * 0 = _
    ring1
  have f10 : (fun p => dirac (1 / 2) (tower ζ) p (1, 0)) = nu1 (fun _ => 0) (fun p => -1 * ζ p) := by
    funext q
    refine (dirac10 (1 / 2) hs q).trans ?_
    show nu1 (fun _ => 0) (fun p => -1 * ζ p) q + 1 / 2 * (-(-1 * ζ q) + 2 * ζ q) + 3 / 2 * (-1 * ζ q) = _
    ring1
  have f01 : (fun p => dirac (1 / 2) (tower ζ) p (0, 1)) = nu0 ζ (fun _ => 0) := by
    funext q
    refine (dirac01 (1 / 2) hs q).trans ?_
    show nu0 ζ (fun _ => 0) q + 1 / 2 * (-ζ q + 2 * (-1 * ζ q)) + 3 / 2 * ζ q = _
    ring1
  have f11 : (fun p => dirac (1 / 2) (tower ζ) p (1, 1)) = nu1 ζ (fun _ => 0) := by
    funext q
    refine (dirac11 (1 / 2) hs q).trans ?_
    show nu1 ζ (fun _ => 0) q + 1 / 2 * 0 + 3 / 2 * 0 = _
    ring1
  have sy : nu0 ζ (fun _ => 0) p = nu1 (fun _ => 0) (fun p => -1 * ζ p) p := by
    unfold nu0 nu1
    rw [Xd_const, Xd_const, Xd_cmul _ h]
    ring1
  have l0 : lap (fun _ : S3 => (0 : ℂ)) p = 0 := by
    have k : ∀ a, Xd a (Xd a (fun _ : S3 => (0 : ℂ))) p = 0 := by
      intro a
      rw [show Xd a (fun _ : S3 => (0 : ℂ)) = fun _ => 0 from funext fun q => Xd_const 0 a q, Xd_const]
    unfold lap
    rw [Fin.sum_univ_three, k 0, k 1, k 2, add_zero, add_zero]
  have lm : lap (fun p => -1 * ζ p) p = -1 * lap ζ p := by
    have k : ∀ a, Xd a (Xd a (fun p => -1 * ζ p)) p = -1 * Xd a (Xd a ζ) p := by
      intro a
      rw [show Xd a (fun p => -1 * ζ p) = fun p => -1 * Xd a ζ p from funext fun q => Xd_cmul _ h a q,
        Xd_cmul _ (h.xd a)]
    unfold lap
    rw [Fin.sum_univ_three, Fin.sum_univ_three, k 0, k 1, k 2]
    ring1
  have g00 : dirac (1 / 2) (tower ζ) p (0, 0) = nu0 (fun _ => 0) (fun p => -1 * ζ p) p := congrFun f00 p
  have g10 : dirac (1 / 2) (tower ζ) p (1, 0) = nu1 (fun _ => 0) (fun p => -1 * ζ p) p := congrFun f10 p
  have g01 : dirac (1 / 2) (tower ζ) p (0, 1) = nu0 ζ (fun _ => 0) p := congrFun f01 p
  have g11 : dirac (1 / 2) (tower ζ) p (1, 1) = nu1 ζ (fun _ => 0) p := congrFun f11 p
  have q0 := nu_sq0 zero_sm hm p
  have q1 := nu_sq1 zero_sm hm p
  have q2 := nu_sq0 h zero_sm p
  have q3 := nu_sq1 h zero_sm p
  rw [l0] at q0 q3
  rw [lm, hl p] at q1
  rw [hl p] at q2
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dirac00 (1 / 2) hD, f00, f10, g00]
    show _ = κ * 0
    linear_combination q0
  · rw [dirac01 (1 / 2) hD, f01, f11, g01, g10]
    show _ = κ * ζ p
    linear_combination q2 - sy
  · rw [dirac10 (1 / 2) hD, f00, f10, g01, g10]
    show _ = κ * (-1 * ζ p)
    linear_combination q1 + sy
  · rw [dirac11 (1 / 2) hD, f01, f11, g11]
    show _ = κ * 0
    linear_combination q3

/-- j = 1/2 の 2 行 2 列の行列（定義、`CFT.DiracEigenId.xv20_j_half_eigenvectors` の行列の複素化） -/
noncomputable def halfM : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt 3 : ℂ); (Real.sqrt 3 : ℂ), 0]

/-- 定理（重）：K = 1/2（ΣX_a²ζ = −3ζ）の ζ ≠ 0 を一つ決めると、Φ = ζ s、Φ′ = D Φ/√3 の張る 2 次元の空間は帽子の Dirac 作用素で
    不変で、その上の行列は [[0, √3], [√3, 0]]、固有値は ±√3 -/
theorem cap_half_block {ζ : S3 → ℂ} (h : Sm ζ) (hl : ∀ p, lap ζ p = -3 * ζ p) (hne : ∃ p, ζ p ≠ 0) :
    ∃ Φ Φ' : S3 → V4, Sm Φ ∧ Sm Φ' ∧ (∀ p, Φ p = ζ p • CFT.AlphaV.singlet)
      ∧ (∀ α β : ℂ, (∀ p, α • Φ p + β • Φ' p = 0) → α = 0 ∧ β = 0)
      ∧ (∀ (α β : ℂ) (p : S3), dirac (1 / 2) (fun p => α • Φ p + β • Φ' p) p
          = (halfM *ᵥ ![α, β]) 0 • Φ p + (halfM *ᵥ ![α, β]) 1 • Φ' p)
      ∧ (∀ p, dirac (1 / 2) (fun p => (1 : ℂ) • Φ p + (1 : ℂ) • Φ' p) p
          = (Real.sqrt 3 : ℂ) • ((1 : ℂ) • Φ p + (1 : ℂ) • Φ' p))
      ∧ ∀ p, dirac (1 / 2) (fun p => (1 : ℂ) • Φ p + (-1 : ℂ) • Φ' p) p
          = (-(Real.sqrt 3 : ℂ)) • ((1 : ℂ) • Φ p + (-1 : ℂ) • Φ' p) := by
  have r3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have rn : (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro k
    rw [k, zero_mul] at r3
    exact absurd r3 (by norm_num)
  have ri : (Real.sqrt 3 : ℂ)⁻¹ * 3 = (Real.sqrt 3 : ℂ) := by
    rw [← r3, ← mul_assoc, inv_mul_cancel₀ rn, one_mul]
  have hs := tower_sm h
  have hD := dirac_sm (1 / 2) hs
  have hΦ' : Sm fun p => (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p := hD.clm (csm _)
  have d1 : ∀ p, dirac (1 / 2) (tower ζ) p
      = (Real.sqrt 3 : ℂ) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p) := by
    intro p
    rw [smul_smul, mul_inv_cancel₀ rn, one_smul]
  have d2 : ∀ p, dirac (1 / 2) (fun p => (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p) p
      = (Real.sqrt 3 : ℂ) • tower ζ p := by
    intro p
    have t := dirac_lin (1 / 2) (Real.sqrt 3 : ℂ)⁻¹ 0 hD hs p
    have e1 : (fun p => (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p + (0 : ℂ) • tower ζ p)
        = fun p => (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p := funext fun p => by rw [zero_smul, add_zero]
    rw [e1, zero_smul, add_zero, cap_sq_singlet h 3 hl p, smul_smul, ri] at t
    exact t
  have m0 : ∀ α β : ℂ, (halfM *ᵥ ![α, β]) 0 = (Real.sqrt 3 : ℂ) * β := by
    intro α β
    simp [halfM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have m1 : ∀ α β : ℂ, (halfM *ᵥ ![α, β]) 1 = (Real.sqrt 3 : ℂ) * α := by
    intro α β
    simp [halfM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have act : ∀ (α β : ℂ) (p : S3), dirac (1 / 2)
      (fun p => α • tower ζ p + β • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p)) p
      = ((Real.sqrt 3 : ℂ) * β) • tower ζ p
        + ((Real.sqrt 3 : ℂ) * α) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p) := by
    intro α β p
    rw [dirac_lin (1 / 2) α β hs hΦ' p, d2 p]
    conv_lhs => rw [d1 p]
    generalize (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p = Y
    module
  refine ⟨tower ζ, fun p => (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p, hs, hΦ', tower_eq ζ, ?_, ?_, ?_, ?_⟩
  · intro α β hz0
    have hz : ∀ p, α • tower ζ p + β • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p) = 0 := hz0
    -- D を掛けると √3(β Φ + α Φ′) = 0
    have z1 : ∀ p, ((Real.sqrt 3 : ℂ) * β) • tower ζ p
        + ((Real.sqrt 3 : ℂ) * α) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p) = 0 := by
      intro p
      rw [← act α β p, show (fun p => α • tower ζ p + β • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p))
        = fun _ => (0 : ℂ) • CFT.AlphaV.singlet from funext fun p => by rw [hz p, zero_smul], dirac_singlet, zero_smul,
        smul_zero]
    obtain ⟨p, hp⟩ := hne
    -- D Φ は (0,1) と (1,0) の成分が等しい
    have sy : dirac (1 / 2) (tower ζ) p (0, 1) = dirac (1 / 2) (tower ζ) p (1, 0) := by
      rw [dirac01 (1 / 2) hs, dirac10 (1 / 2) hs]
      show nu0 ζ (fun _ => 0) p + 1 / 2 * (-ζ p + 2 * (-1 * ζ p)) + 3 / 2 * ζ p
        = nu1 (fun _ => 0) (fun p => -1 * ζ p) p + 1 / 2 * (-(-1 * ζ p) + 2 * ζ p) + 3 / 2 * (-1 * ζ p)
      unfold nu0 nu1
      rw [Xd_const, Xd_const, Xd_cmul _ h]
      ring1
    have a1 : α * ζ p + β * ((Real.sqrt 3 : ℂ)⁻¹ * dirac (1 / 2) (tower ζ) p (0, 1)) = 0 := congrFun (hz p) (0, 1)
    have a2 : α * (-1 * ζ p) + β * ((Real.sqrt 3 : ℂ)⁻¹ * dirac (1 / 2) (tower ζ) p (1, 0)) = 0 :=
      congrFun (hz p) (1, 0)
    have b1 : ((Real.sqrt 3 : ℂ) * β) * ζ p
        + ((Real.sqrt 3 : ℂ) * α) * ((Real.sqrt 3 : ℂ)⁻¹ * dirac (1 / 2) (tower ζ) p (0, 1)) = 0 := congrFun (z1 p) (0, 1)
    have b2 : ((Real.sqrt 3 : ℂ) * β) * (-1 * ζ p)
        + ((Real.sqrt 3 : ℂ) * α) * ((Real.sqrt 3 : ℂ)⁻¹ * dirac (1 / 2) (tower ζ) p (1, 0)) = 0 := congrFun (z1 p) (1, 0)
    rw [← sy] at a2 b2
    have ha : α * ζ p = 0 := by linear_combination (1 / 2 : ℂ) * a1 - (1 / 2 : ℂ) * a2
    have hb : (Real.sqrt 3 : ℂ) * (β * ζ p) = 0 := by linear_combination (1 / 2 : ℂ) * b1 - (1 / 2 : ℂ) * b2
    exact ⟨(mul_eq_zero.mp ha).resolve_right hp,
      (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left rn)).resolve_right hp⟩
  · intro α β p
    rw [m0, m1]
    exact act α β p
  · intro p
    refine (act 1 1 p).trans ?_
    show ((Real.sqrt 3 : ℂ) * 1) • tower ζ p + ((Real.sqrt 3 : ℂ) * 1) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p)
      = (Real.sqrt 3 : ℂ) • ((1 : ℂ) • tower ζ p + (1 : ℂ) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p))
    generalize (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p = Y
    module
  · intro p
    refine (act 1 (-1) p).trans ?_
    show ((Real.sqrt 3 : ℂ) * -1) • tower ζ p + ((Real.sqrt 3 : ℂ) * 1) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p)
      = (-(Real.sqrt 3 : ℂ)) • ((1 : ℂ) • tower ζ p + (-1 : ℂ) • ((Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p))
    generalize (Real.sqrt 3 : ℂ)⁻¹ • dirac (1 / 2) (tower ζ) p = Y
    module

/-- 補題（中）：K = 1/2 の例 ζ = z（q の一次式）：ΣX_a²z = −3z、z ≠ 0 -/
theorem lap_zf : (∀ p, lap zf p = -3 * zf p) ∧ ∃ p, zf p ≠ 0 := by
  constructor
  · intro p
    have h0 : Xd 0 (Xd 0 zf) p = -zf p := by rw [show Xd 0 zf = wf from funext X0z, X0w]
    have h1 : Xd 1 (Xd 1 zf) p = Complex.I * (Complex.I * zf p) := by
      rw [show Xd 1 zf = fun p => Complex.I * wf p from funext X1z, Xd_cmul _ wf_sm, X1w]
    have h2 : Xd 2 (Xd 2 zf) p = Complex.I * (Complex.I * zf p) := by
      rw [show Xd 2 zf = fun p => Complex.I * zf p from funext X2z, Xd_cmul _ zf_sm, X2z]
    unfold lap
    rw [Fin.sum_univ_three, h0, h1, h2]
    linear_combination (2 * zf p) * Complex.I_sq
  · refine ⟨1, ?_⟩
    rw [zf_one]
    exact one_ne_zero

end CFT.S3Op
