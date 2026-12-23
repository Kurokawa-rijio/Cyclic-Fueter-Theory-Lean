/-
  鍵 K2（XV.21）：球対称な Dirac 場の縮約。質量 m = W/r の 2 次元の Dirac 方程式。

  `TwistDiracReduction` と同じ断面 dρ² + r²dΩ² とヘッジホッグの場 W の上で、一重項の相方 (x̂·σ)ε への作用を求める：
    D_A(g (x̂·σ)ε) = [g′ + ((r′ + W)/r) g] ε（`twist_dirac_partner`）。
  一重項の式 D_A(f ε) = [f′ + ((r′ − W)/r) f](x̂·σ)ε と合わせ、f = u/r、g = v/r とおくと
    D_A((u/r) ε) = (1/r)(u′ − mu)(x̂·σ)ε、 D_A((v/r)(x̂·σ)ε) = (1/r)(v′ + mv) ε、 m = W/r（`TwistDirac2D` の `DA_reduced`）。
  したがって静的な枠 −dη² + dρ² + r²dΩ² の質量のない Weyl 方程式 ∂_ηΨ = −D_AΨ は、Ψ = (uε + v(x̂·σ)ε)/r について
    u_η = −(v_ρ + mv)、 v_η = −(u_ρ − mu)（同 `weyl_iff`）：質量 m = W/r の 2 次元の Dirac 方程式。
  微分はすべて実際の微分。|x| > 0。
-/
import CFT.Quantum.TwistDiracReduction

namespace CFT.TwistDirac -- 相方と 2 次元の Dirac 方程式

open CFT.FrameDirac CFT.BridgeTwist
open CFT.AlphaI_AW (σ)

/-- 補題（中）：Σ_a x̂_a σ_a M = (x̂·σ)M -/
theorem sum_xhat_mul (x : Fin 3 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, (x a / nr x) • gL a M = (xh x * M : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Fin.sum_univ_three]
  unfold xh xs
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  rfl

/-- 補題（中）：(x̂·σ)(x̂·σ)ε = ε。仮定：|x| > 0 -/
theorem xh_xe {x : Fin 3 → ℝ} (hs : 0 < nr x) : (xh x * (xh x * eps) : Matrix (Fin 2) (Fin 2) ℂ) = eps := by
  have h3 : (x 0 / nr x) ^ 2 + (x 1 / nr x) ^ 2 + (x 2 / nr x) ^ 2 = 1 := by
    have hq : nr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (rr_nonneg x)
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hq, div_self (pow_ne_zero 2 hs.ne')]
  rw [← Matrix.mul_assoc]
  unfold xh
  rw [xs_sq, h3, Complex.ofReal_one, one_smul, Matrix.one_mul]

/-- 計算（重）：ゲージ場の項の相方の行列の恒等式 −(i/2)Σ ε_abk x_b σ_a (x·σ)ε σ_kᵀ = −|x|² ε -/
theorem gauge_partner (x0 x1 x2 : ℝ) :
    (-Complex.I / 2) • ((x2 : ℂ) • (s2 * (xs x0 x1 x2 * eps) * s1.transpose) + (x0 : ℂ) • (s3 * (xs x0 x1 x2 * eps) * s2.transpose)
      + (x1 : ℂ) • (s1 * (xs x0 x1 x2 * eps) * s3.transpose) - (x1 : ℂ) • (s3 * (xs x0 x1 x2 * eps) * s1.transpose)
      - (x0 : ℂ) • (s2 * (xs x0 x1 x2 * eps) * s3.transpose) - (x2 : ℂ) • (s1 * (xs x0 x1 x2 * eps) * s2.transpose))
      = (-(x0 ^ 2 + x1 ^ 2 + x2 ^ 2 : ℝ) : ℂ) • eps := by
  rw [s1T, s2T, s3T]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eps, xs, s1, s2, s3, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, pow_two] <;>
    (try constructor) <;> ring

/-- 計算（重）：ゲージ場の分 Σ_a σ_a (c(x̂·σ)ε)A_aᵀ = −c((1 − w)/|x|) ε。仮定：|x| > 0 -/
theorem hedge_partner (w : ℝ) {x : Fin 3 → ℝ} (hs : 0 < nr x) (c : ℂ) :
    ∑ a, gL a (isoR (hedge w x a) (c • xe x)) = (-(c * (((1 - w) / nr x : ℝ) : ℂ))) • e2 := by
  have g := gauge_partner (x 0 / nr x) (x 1 / nr x) (x 2 / nr x)
  have h3 : (x 0 / nr x) ^ 2 + (x 1 / nr x) ^ 2 + (x 2 / nr x) ^ 2 = 1 := by
    have hq : nr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (rr_nonneg x)
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hq, div_self (pow_ne_zero 2 hs.ne')]
  rw [h3] at g
  rw [Fin.sum_univ_three]
  show (s1 * ((c • (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps)) * (((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ))
          • (((x 1 / nr x : ℝ) : ℂ) • s3 - ((x 2 / nr x : ℝ) : ℂ) • s2)).transpose)
      + s2 * ((c • (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps)) * (((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ))
          • (((x 2 / nr x : ℝ) : ℂ) • s1 - ((x 0 / nr x : ℝ) : ℂ) • s3)).transpose)
      + s3 * ((c • (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps)) * (((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ))
          • (((x 0 / nr x : ℝ) : ℂ) • s2 - ((x 1 / nr x : ℝ) : ℂ) • s1)).transpose) : Matrix (Fin 2) (Fin 2) ℂ)
    = (-(c * (((1 - w) / nr x : ℝ) : ℂ))) • eps
  have z : ((-(c * (((1 - w) / nr x : ℝ) : ℂ))) • eps : Matrix (Fin 2) (Fin 2) ℂ)
      = (c * (((1 - w) / nr x : ℝ) : ℂ)) • ((-((1 : ℝ) : ℂ)) • eps) := by
    rw [smul_smul, Complex.ofReal_one]
    congr 1
    ring1
  rw [z, ← g]
  generalize xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps = Y
  simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc]
  module

/-- 補題（軽）：Σ_b δ_ab v_b = v_a -/
theorem sum_dl1 (a : Fin 3) (v : Fin 3 → V2) : ∑ b, dl a b • v b = v a := by
  have h := sum_dl a 1 v
  rw [one_smul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => by rw [one_mul]

/-- 定理（重）：D_A(g (x̂·σ)ε) = [g′ + ((r′ + W)/r) g] ε。仮定は `twist_dirac_singlet` と同じ -/
theorem twist_dirac_partner {r P W : ℝ → ℝ} {g : ℝ → ℂ} {x : Fin 3 → ℝ} {r1 : ℝ} {g1 : ℂ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hg : HasDerivAt g g1 (P (nr x))) :
    DA r P W (fun y => g (P (nr y)) • xe y) x
      = (g1 + (((r1 + W (P (nr x))) / r (P (nr x)) : ℝ) : ℂ) * g (P (nr x))) • e2 := by
  have hs0 := hs.ne'
  have hF0 : cf r P x ≠ 0 := div_ne_zero hr0 hs0
  have q : HasDerivAt (fun s : ℝ => s * (r (P s))⁻¹) ((1 - r1) / r (P (nr x))) (nr x) := by
    have k := (hasDerivAt_id' (nr x)).mul ((hr.comp (nr x) hP).inv hr0)
    refine k.congr_deriv ?_
    show 1 * (r (P (nr x)))⁻¹ + nr x * (-(r1 * (r (P (nr x)) / nr x)) / r (P (nr x)) ^ 2) = (1 - r1) / r (P (nr x))
    field_simp
    ring1
  have eF : (fun y => (cf r P y)⁻¹) = fun y => (fun s : ℝ => s * (r (P s))⁻¹) (id (nr y)) := by
    funext y
    show (r (P (nr y)) / nr y)⁻¹ = nr y * (r (P (nr y)))⁻¹
    rw [inv_div, div_eq_mul_inv]
  obtain ⟨dF, pF⟩ := radial_partial (h := fun s : ℝ => s * (r (P s))⁻¹) (P := id) (x := x) hs (hasDerivAt_id (nr x)) q
  rw [← eF] at dF pF
  -- g(ρ)(x̂·σ)ε = Σ_b y_b G(|y|) σ_b ε、G(s) = s⁻¹ g(P(s))
  have hG : HasDerivAt (fun s : ℝ => s⁻¹ • g (P s))
      ((nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x))) (nr x) :=
    (hasDerivAt_inv hs0).smul (hg.scomp (nr x) hP)
  have eψ : (fun y => g (P (nr y)) • xe y)
      = fun y => ∑ b, y b • (fun s : ℝ => (s⁻¹ • g (P s)) • gL b e2) (id (nr y)) := by
    funext y
    have k := sum_xhat_mul y eps
    have k' : ∑ a, (y a / nr y) • gL a e2 = xe y := k
    rw [← k', Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    show g (P (nr y)) • (y b / nr y) • gL b e2 = y b • ((nr y)⁻¹ • g (P (nr y))) • gL b e2
    rw [smul_comm, div_eq_mul_inv, mul_smul, smul_assoc]
  have hb : ∀ b : Fin 3, HasDerivAt (fun s : ℝ => (s⁻¹ • g (P s)) • gL b e2)
      (((nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x))) • gL b e2) (nr x) :=
    fun b => hG.smul_const (gL b e2)
  have pb := fun b : Fin 3 => radial_partial (h := fun s : ℝ => (s⁻¹ • g (P s)) • gL b e2) (P := id) (x := x) hs
    (hasDerivAt_id (nr x)) (hb b)
  have dy : ∀ b : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y b) x := fun b => (hasFDerivAt_apply b x).differentiableAt
  have pψ : ∀ a, fderiv ℝ (fun y => g (P (nr y)) • xe y) x (Pi.single a 1)
      = (x a / nr x) • ((nr x : ℂ) * (((nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x))))) • xe x
        + ((nr x)⁻¹ • g (P (nr x))) • gL a e2 := by
    intro a
    rw [eψ, fderiv_sum fun b _ => (dy b).smul (pb b).1, ContinuousLinearMap.sum_apply]
    have t : ∀ b : Fin 3, fderiv ℝ (fun y => y b • (fun s : ℝ => (s⁻¹ • g (P s)) • gL b e2) (id (nr y))) x (Pi.single a 1)
        = (x a / nr x) • ((nr x : ℂ) * (((nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x)))))
            • ((x b / nr x) • gL b e2)
          + dl a b • (((nr x)⁻¹ • g (P (nr x))) • gL b e2) := by
      intro b
      rw [fderiv_smul (dy b) (pb b).1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, (pb b).2 a, (hasFDerivAt_apply b x).fderiv, ContinuousLinearMap.proj_apply,
        Pi.single_apply]
      have hδ : (if b = a then (1 : ℝ) else 0) = dl a b := dl_comm b a
      rw [hδ, one_smul]
      congr 1
      generalize (nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x)) = D
      have hsC : ((nr x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      rw [← Complex.coe_smul (x b), ← Complex.coe_smul (x a / nr x), ← Complex.coe_smul (x a / nr x),
        ← Complex.coe_smul (x b / nr x), smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      ring1
    rw [Finset.sum_congr rfl fun b _ => t b, Finset.sum_add_distrib, sum_dl1 a fun b => ((nr x)⁻¹ • g (P (nr x))) • gL b e2,
      ← Finset.smul_sum, ← Finset.smul_sum]
    have k' : ∑ a, (x a / nr x) • gL a e2 = xe x := sum_xhat_mul x eps
    rw [k']
  have hX : ∑ a, (x a / nr x) • gL a (xe x) = e2 := (sum_xhat_mul x (xh x * eps)).trans (xh_xe hs)
  have h33 : ∑ a, gL a (gL a e2) = (3 : ℂ) • e2 := by
    rw [Finset.sum_congr rfl fun a _ => gamma_sq gL_clifford a e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  have t1 : ∑ a, gL a (fderiv ℝ (fun y => g (P (nr y)) • xe y) x (Pi.single a 1))
      = ((nr x : ℂ) * (((nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x))))
          + 3 * ((nr x)⁻¹ • g (P (nr x)))) • e2 := by
    have t : ∀ a, gL a (fderiv ℝ (fun y => g (P (nr y)) • xe y) x (Pi.single a 1))
        = ((nr x : ℂ) * (((nr x)⁻¹ • ((r (P (nr x)) / nr x) • g1) + (-(nr x ^ 2)⁻¹) • g (P (nr x)))))
            • ((x a / nr x) • gL a (xe x)) + ((nr x)⁻¹ • g (P (nr x))) • gL a (gL a e2) := by
      intro a
      rw [pψ a, map_add, map_smul, gL_smul, gL_smul, smul_comm]
    rw [Finset.sum_congr rfl fun a _ => t a, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hX, h33,
      smul_smul ((nr x)⁻¹ • g (P (nr x))) (3 : ℂ) e2, ← add_smul, mul_comm ((nr x)⁻¹ • g (P (nr x))) (3 : ℂ)]
  have t2 : ∑ k, fderiv ℝ (fun y => (cf r P y)⁻¹) x (Pi.single k 1) • gL k (g (P (nr x)) • xe x)
      = ((((1 - r1) / r (P (nr x)) : ℝ) : ℂ) * g (P (nr x))) • e2 := by
    have t : ∀ a, fderiv ℝ (fun y => (cf r P y)⁻¹) x (Pi.single a 1) • gL a (g (P (nr x)) • xe x)
        = ((((1 - r1) / r (P (nr x)) : ℝ) : ℂ) * g (P (nr x))) • ((x a / nr x) • gL a (xe x)) := by
      intro a
      rw [pF a, gL_smul, one_smul, smul_eq_mul, mul_smul, ← Complex.coe_smul ((1 - r1) / r (P (nr x))), smul_smul, smul_comm]
    rw [Finset.sum_congr rfl fun a _ => t a, ← Finset.smul_sum, hX]
  have t3 : ∑ a, gL a ((cf r P x)⁻¹ • isoR (hedge (W (P (nr x))) x a) (g (P (nr x)) • xe x))
      = (cf r P x)⁻¹ • ((-(g (P (nr x)) * (((1 - W (P (nr x))) / nr x : ℝ) : ℂ))) • e2) := by
    rw [← hedge_partner _ hs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have k := dirac_rescale (e := fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
    (θ := fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c)
    (γ := gL) (Ω := cf r P) (x := x) gL_clifford (fun k a => by
      show (Pi.single a (1 : ℝ) : Fin 3 → ℝ) k = dl k a
      rw [Pi.single_apply]
      rfl) (fun a => differentiableAt_const _) dF hF0 (fun y => g (P (nr y)) • xe y)
  have k' : dirac (fr (cf r P)) (cofr (cf r P)) gL (fun y => g (P (nr y)) • xe y) x = _ := k
  unfold DA
  rw [k', dirac_flat, t1, t2, t3, Fintype.card_fin]
  simp only [Complex.real_smul]
  rw [← Complex.coe_smul (cf r P x)⁻¹, ← Complex.coe_smul (cf r P x)⁻¹,
    ← Complex.coe_smul ((((3 : ℕ) : ℝ) - 1) / 2), smul_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  have hrC : ((r (P (nr x)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hsC : ((nr x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hi : ((nr x : ℝ) : ℂ) * ((nr x : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsC
  have hj : ((r (P (nr x)) : ℝ) : ℂ) * ((r (P (nr x)) : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrC
  unfold cf
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow]
  generalize ((nr x : ℝ) : ℂ)⁻¹ = i at hi ⊢
  generalize ((r (P (nr x)) : ℝ) : ℂ)⁻¹ = j at hj ⊢
  generalize ((nr x : ℝ) : ℂ) = s at hi ⊢
  generalize ((r (P (nr x)) : ℝ) : ℂ) = R at hj ⊢
  linear_combination (g1 * (s * i) ^ 2) * hj
    + (g1 * (s * i + 1) + g (P (nr x)) * j * (((W (P (nr x)) : ℝ) : ℂ) - s * i + 1)) * hi

end CFT.TwistDirac
