/-
  XV.27（5）：球対称な Dirac 場の応力と SU(2) のカレント。

  Dirac 場の Lagrangian 密度 𝓛 = Re[iΨ†(−γ⁰)Σ_aγ^aD_aΨ]（Ψ̄Ψ の形で書けば Ψ̄ = Ψ†(−γ⁰)、`lagD`）から
    応力 T_ab = ½Re[iΨ†γ⁰(γ_aD_b + γ_bD_a)Ψ] + η_ab𝓛（対称化した応力、`strD`、定義。T₀₀ = Re[iΨ†D₀Ψ] で、時間の依存が e^{−iEt} のとき E > 0 で正）
    カレント J^{ak} = ∂𝓛/∂A^a_k = ½Ψ†(−γ⁰)γ^kτ_aΨ（`curD`、`current_variation` で変分として確かめる）
  座標の成分は双対の枠で移す（`TDc`・`Jc`）。
  球対称な場 Ψ（`Psi`、重み c r⁻¹e^{−ω/4}）で、Dirac 方程式 a_v = −iμb、b_u = −iμa のもとで（`TDc_null`・`Jc_null`）
    T_uu = 4√2c²τ/r²、 T_vv = 4√2c²τ′/r²、 T_uv = √2c²μB/r²、 T_θθ = √2c²μB/Ω、 T_φφ = sin²θT_θθ、 ほかは 0
    J^{1θ} = sin θ J^{2φ} = −√2c²f B/r³（f = e^{−ω/2}/√2）、 ほかは 0
    B = 2Re(āb)、 τ = ½(a₂a₁_u − a₁a₂_u)、 τ′ = ½(b₂b₁_v − b₁b₂_v)
  `weyl_alone_current`：一方のカイラリティだけ（ψ₂ = 0）なら J³ の成分に |b|² − |a|² と −(|a|² + |b|²) が残り、磁気の ansatz の
    Yang–Mills 方程式と両立しない（場が 0 のときを除く）。両方のカイラリティを上の形で入れると打ち消し合う。
-/
import CFT.Spherical.EYMDDirac

namespace CFT.EYMD -- 応力とカレント（XV.27、鍵 K2）

open Real Set Filter Topology CFT.FrameDirac CFT.LorentzDirac

/-- 内積 M†N = Σ conj(M) N（定義） -/
noncomputable def inn (M N : V4) : ℂ := ∑ c, ∑ i, ∑ j, (starRingEnd ℂ) (M c i j) * N c i j

/-- N ↦ Re[iΨ†(−γ⁰)N]（定義、実線形） -/
noncomputable def pairL (Ψ : V4) : V4 →ₗ[ℝ] ℝ where
  toFun N := -(Complex.I * inn Ψ (gam 0 N)).re
  map_add' M N := by
    have h : inn Ψ (gam 0 M + gam 0 N) = inn Ψ (gam 0 M) + inn Ψ (gam 0 N) := by
      unfold inn
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    show -(Complex.I * inn Ψ (gam 0 (M + N))).re = -(Complex.I * inn Ψ (gam 0 M)).re + -(Complex.I * inn Ψ (gam 0 N)).re
    rw [map_add, h, mul_add, Complex.add_re, neg_add]
  map_smul' s M := by
    have h : inn Ψ (s • gam 0 M) = (s : ℂ) * inn Ψ (gam 0 M) := by
      unfold inn
      simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm]
    show -(Complex.I * inn Ψ (gam 0 (s • M))).re = s * -(Complex.I * inn Ψ (gam 0 M)).re
    rw [map_smul, h, mul_left_comm, Complex.re_ofReal_mul, mul_neg]

/-- Dirac 場の Lagrangian 密度 𝓛 = Re[iΨ†(−γ⁰)Σ_aγ^aD_aΨ]（定義） -/
noncomputable def lagD (Ψ : V4) (D : Fin 4 → V4) : ℝ := pairL Ψ (∑ a, gam a (D a))

/-- 対称化した応力の対称な部分 ½Re[iΨ†γ⁰(γ_aD_b + γ_bD_a)Ψ]（定義、γ_a = η_aaγ^a） -/
noncomputable def symD (Ψ : V4) (D : Fin 4 → V4) (a b : Fin 4) : ℝ :=
  1 / 2 * (Complex.I * inn Ψ (gam 0 (sg a • gam a (D b) + sg b • gam b (D a)))).re

/-- Dirac 場の応力 T_ab = ½Re[iΨ†γ⁰(γ_aD_b + γ_bD_a)Ψ] + η_ab𝓛（定義、枠の成分） -/
noncomputable def strD (Ψ : V4) (D : Fin 4 → V4) (a b : Fin 4) : ℝ := symD Ψ D a b + sg a * dl a b * lagD Ψ D

/-- SU(2) のカレント J^{ak} = Re[iΨ†(−γ⁰)γ^kT_aΨ]、T_a = −(i/2)τ_a（定義、枠の成分） -/
noncomputable def curD (Ψ : V4) (a : Fin 3) (k : Fin 4) : ℝ := pairL Ψ (gam k (gen a Ψ))

/-- 定理（中）：カレントは 𝓛 のゲージ場による微分：D_k を D_k + Σ_a δA^a_kT_a に変えると 𝓛 は Σ δA^a_kJ^{ak} だけ変わる -/
theorem current_variation (Ψ : V4) (D : Fin 4 → V4) (δ : Fin 3 → Fin 4 → ℝ) :
    lagD Ψ (fun k => D k + ∑ a, δ a k • gen a Ψ) = lagD Ψ D + ∑ k, ∑ a, δ a k * curD Ψ a k := by
  have e : ∀ k, pairL Ψ (gam k (D k + ∑ a, δ a k • gen a Ψ))
      = pairL Ψ (gam k (D k)) + ∑ a, δ a k * pairL Ψ (gam k (gen a Ψ)) := by
    intro k
    simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul]
  unfold lagD curD
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => e k

/-! ### 枠の成分の表 -/

/-- 応力の枠の成分の表（定義） -/
noncomputable def symT (k W : ℝ) (P Q X0 Y0 X3 Y3 : ℂ) : Fin 4 → Fin 4 → ℝ :=
  ![![2 * (P.im * X0.re - P.re * X0.im + (Q.im * Y0.re - Q.re * Y0.im)), 0, 0,
      P.im * X3.re - P.re * X3.im + (Q.im * Y3.re - Q.re * Y3.im) - (P.im * X0.re - P.re * X0.im) + (Q.im * Y0.re - Q.re * Y0.im)],
    ![0, 2 * k * W * (P.re * Q.re + P.im * Q.im), 0, 0], ![0, 0, 2 * k * W * (P.re * Q.re + P.im * Q.im), 0],
    ![P.im * X3.re - P.re * X3.im + (Q.im * Y3.re - Q.re * Y3.im) - (P.im * X0.re - P.re * X0.im) + (Q.im * Y0.re - Q.re * Y0.im), 0, 0,
      2 * (-(P.im * X3.re - P.re * X3.im) + (Q.im * Y3.re - Q.re * Y3.im))]]

/-- 共変微分の表の 0, 3 成分を文字にしたもの（定義） -/
noncomputable def covX (f k W r1 r2 : ℝ) (P Q X0 Y0 X3 Y3 : ℂ) : Fin 4 → V4 :=
  ![pack X0 Y0,
    mk8 (-(k * (Complex.I * (W / 2 : ℝ) * P + f * r1 * Q))) 0 0 (k * (Complex.I * (W / 2 : ℝ) * Q + f * r2 * P))
      (-(k * (Complex.I * (W / 2 : ℝ) * Q + f * r2 * P))) 0 0 (-(k * (Complex.I * (W / 2 : ℝ) * P + f * r1 * Q))),
    mk8 (k * (Complex.I * f * r1 * Q - (W / 2 : ℝ) * P)) 0 0 (k * (Complex.I * f * r2 * P - (W / 2 : ℝ) * Q))
      (k * (Complex.I * f * r2 * P - (W / 2 : ℝ) * Q)) 0 0 (-(k * (Complex.I * f * r1 * Q - (W / 2 : ℝ) * P))),
    pack X3 Y3]

set_option maxHeartbeats 0 in
/-- 計算（重）：応力の対称な部分の 16 成分。r_u, r_v の項は落ち、θφ・uθ などの成分は 0 -/
theorem symD_alg (f k W r1 r2 : ℝ) (P Q X0 Y0 X3 Y3 : ℂ) :
    ∀ a b, symD (pack P Q) (covX f k W r1 r2 P Q X0 Y0 X3 Y3) a b = symT k W P Q X0 Y0 X3 Y3 a b := by
  simp only [symD, inn, Fin.sum_univ_two, gam_apply]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [covX, symT, sg, pack, gf_eq, mk8_c, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
     simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, map_zero, map_neg]
     ring1)

/-- 計算（重）：カレントの枠の成分：J^{1,1} = J^{2,2} = −2Re(P̄Q)、ほかは 0 -/
theorem curD_alg (P Q : ℂ) : ∀ a k, curD (pack P Q) a k
    = (![![0, -2 * (P.re * Q.re + P.im * Q.im), 0, 0], ![0, 0, -2 * (P.re * Q.re + P.im * Q.im), 0], ![0, 0, 0, 0]] :
        Fin 3 → Fin 4 → ℝ) a k := by
  have h : ∀ Ψ N : V4, pairL Ψ N = -(Complex.I * inn Ψ (gam 0 N)).re := fun _ _ => rfl
  have h2 : (-(Complex.I / 2)) = ((-(1 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring1
  simp only [curD, h, inn, Fin.sum_univ_two, gam_apply, gen_apply, h2]
  refine all3 ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [pack, gf_eq, tf_eq, mk8_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
     simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, map_zero, map_neg]
     ring1)

/-- 定理（中）：一方のカイラリティだけの場 (ψ₁, 0) では、動径の向きのアイソスピンのカレント J³ の成分が |Q|² − |P|² と −(|P|² + |Q|²)
    に比例して残る。これが 0 になるのは P = Q = 0 のときだけ -/
theorem weyl_alone_current (P Q : ℂ) :
    curD (mk8 0 P (-Q) 0 0 0 0 0) 2 0 = 1 / 2 * (Complex.normSq Q - Complex.normSq P) ∧
    curD (mk8 0 P (-Q) 0 0 0 0 0) 2 3 = -(1 / 2) * (Complex.normSq P + Complex.normSq Q) ∧
    (curD (mk8 0 P (-Q) 0 0 0 0 0) 2 3 = 0 → P = 0 ∧ Q = 0) := by
  have h : ∀ Ψ N : V4, pairL Ψ N = -(Complex.I * inn Ψ (gam 0 N)).re := fun _ _ => rfl
  have h2 : (-(Complex.I / 2)) = ((-(1 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring1
  have h3 : curD (mk8 0 P (-Q) 0 0 0 0 0) 2 3 = -(1 / 2) * (Complex.normSq P + Complex.normSq Q) := by
    simp only [curD, h, inn, Fin.sum_univ_two, gam_apply, gen_apply, h2]
    simp only [gf_eq, tf_eq, mk8_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, map_zero, map_neg, Complex.normSq_apply]
    ring1
  refine ⟨?_, h3, fun e => ?_⟩
  · simp only [curD, h, inn, Fin.sum_univ_two, gam_apply, gen_apply, h2]
    simp only [gf_eq, tf_eq, mk8_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, map_zero, map_neg, Complex.normSq_apply]
    ring1
  · rw [h3] at e
    have p := Complex.normSq_nonneg P
    have q := Complex.normSq_nonneg Q
    exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩

/-! ### 座標の成分 -/

/-- Dirac 場の応力の座標の成分 T_ij = Σ_ab θ^a_i θ^b_j T_ab（定義） -/
noncomputable def TDc (r w W : ℝ × ℝ → ℝ) (Ψ : X4 → V4) (x : X4) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ b, cofr r w a x (Pi.single i 1) * cofr r w b x (Pi.single j 1) * strD (Ψ x) (cov r w W Ψ x) a b

/-- カレントの座標の成分 J^{an} = Σ_k J^{ak}e_k^n（定義） -/
noncomputable def Jc (r w : ℝ × ℝ → ℝ) (Ψ : X4 → V4) (x : X4) (a : Fin 3) (n : Fin 4) : ℝ :=
  ∑ k, curD (Ψ x) a k * fr r w k x n

/-- 双対の枠の座標の成分の表（定義） -/
noncomputable def cofT (f r s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![f⁻¹ / 2, f⁻¹ / 2, 0, 0], ![0, 0, r, 0], ![0, 0, 0, r * s], ![-(f⁻¹ / 2), f⁻¹ / 2, 0, 0]]

/-- 補題（中）：双対の枠の座標の成分 -/
theorem cofr_coord (r w : ℝ × ℝ → ℝ) (x : X4) :
    ∀ a i, cofr r w a x (Pi.single i 1) = cofT (fF w (uv x)) (r (uv x)) (Real.sin (x 2)) a i := by
  have e : ∀ μ i : Fin 4, dx μ (Pi.single i 1) = dl μ i := by
    intro μ i
    unfold dx
    rw [ContinuousLinearMap.proj_apply, Pi.single_apply]
    rfl
  simp only [cofr, ContinuousLinearMap.smul_apply, smul_eq_mul, cf, sep]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Ec, cfH, cfK, k1, kin, fR, cofT, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul, e, dl_tab, mul_inv, inv_inv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
    ring1

/-- 計算（重）：枠の表から座標の成分へ。h は光錐の向きの組み合わせ -/
theorem coord_sum (f r s k W : ℝ) (P Q X0 Y0 X3 Y3 : ℂ) : ∀ i j, ∑ a, ∑ b, cofT f r s a i * cofT f r s b j * symT k W P Q X0 Y0 X3 Y3 a b
    = (![![(f⁻¹) ^ 2 * ((P.im * (X0 - X3).re - P.re * (X0 - X3).im)),
          (f⁻¹) ^ 2 / 2 * ((P.im * (X0 + X3).re - P.re * (X0 + X3).im) + (Q.im * (Y0 - Y3).re - Q.re * (Y0 - Y3).im)), 0, 0],
        ![(f⁻¹) ^ 2 / 2 * ((P.im * (X0 + X3).re - P.re * (X0 + X3).im) + (Q.im * (Y0 - Y3).re - Q.re * (Y0 - Y3).im)),
          (f⁻¹) ^ 2 * ((Q.im * (Y0 + Y3).re - Q.re * (Y0 + Y3).im)), 0, 0],
        ![0, 0, r ^ 2 * (2 * k * W * (P.re * Q.re + P.im * Q.im)), 0],
        ![0, 0, 0, r ^ 2 * (2 * k * W * (P.re * Q.re + P.im * Q.im)) * s ^ 2]] : Fin 4 → Fin 4 → ℝ) i j := by
  simp only [Fin.sum_univ_four]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [cofT, symT, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
    ring1

/-! ### 縮約した量 -/

/-- B = 2Re(āb)（定義、成分で 2(a₁b₁ + a₂b₂)） -/
noncomputable def BB (a b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := 2 * ((starRingEnd ℂ) (a p) * b p).re

/-- τ = ½(a₂a₁_u − a₁a₂_u)（定義） -/
noncomputable def tauU (a : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := 1 / 2 * ((a p).im * (du a p).re - (a p).re * (du a p).im)

/-- τ′ = ½(b₂b₁_v − b₁b₂_v)（定義） -/
noncomputable def tauV (b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := 1 / 2 * ((b p).im * (dv b p).re - (b p).re * (dv b p).im)

/-- 補題（軽）：B = 2(a₁b₁ + a₂b₂) -/
theorem BB_eq (a b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : BB a b p = 2 * ((a p).re * (b p).re + (a p).im * (b p).im) := by
  unfold BB
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring1

/-- 補題（中）：重みの 2 乗 (c r⁻¹e^{−ω/4})² = √2c²f/r²。f = e^{−ω/2}/√2 -/
theorem wt_sq (c : ℝ) (r w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : wt c r w q ^ 2 = √2 * c ^ 2 * fF w q * (r q)⁻¹ ^ 2 := by
  have hi : (√2 : ℝ) * (√2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have e : Real.exp (-(1 / 4) * w q) ^ 2 = Real.exp (-(1 / 2) * w q) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring1
  unfold wt fF
  rw [mul_pow, e]
  linear_combination (-(c ^ 2 * (r q)⁻¹ ^ 2 * Real.exp (-(1 / 2) * w q))) * hi

/-- 応力の座標の成分の表（定義）：T_uu = 4√2c²τ/r²、T_uv = √2c²μB/r²、T_θθ = √2c²μB/Ω -/
noncomputable def TDT (c : ℝ) (r w W : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![√2 * c ^ 2 * (4 * tauU a p / r p ^ 2), √2 * c ^ 2 * (mu r w W p * BB a b p / r p ^ 2), 0, 0],
    ![√2 * c ^ 2 * (mu r w W p * BB a b p / r p ^ 2), √2 * c ^ 2 * (4 * tauV b p / r p ^ 2), 0, 0],
    ![0, 0, √2 * c ^ 2 * (mu r w W p * BB a b p / Om w p), 0],
    ![0, 0, 0, √2 * c ^ 2 * (mu r w W p * BB a b p / Om w p * Real.sin θ ^ 2)]]

/-- 複素数の実部・虚部を展開する計算（u, v の向きの微分の組。m は重み、f は枠の係数、κ は接続の係数） -/
theorem re_vals (m f κ1 κ2 κ3 κ4 : ℝ) (A A1 A2 : ℂ) :
    (((m • A : ℂ)).im * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) + (κ3 : ℂ) * (m • A))
          - (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) + (κ4 : ℂ) * (m • A))).re
        - ((m • A : ℂ)).re * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) + (κ3 : ℂ) * (m • A))
          - (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) + (κ4 : ℂ) * (m • A))).im
      = 2 * f * m ^ 2 * (A.im * A1.re - A.re * A1.im)) ∧
    (((m • A : ℂ)).im * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) + (κ3 : ℂ) * (m • A))
          + (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) + (κ4 : ℂ) * (m • A))).re
        - ((m • A : ℂ)).re * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) + (κ3 : ℂ) * (m • A))
          + (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) + (κ4 : ℂ) * (m • A))).im
      = 2 * f * m ^ 2 * (A.im * A2.re - A.re * A2.im)) ∧
    (((m • A : ℂ)).im * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) - (κ3 : ℂ) * (m • A))
          - (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) - (κ4 : ℂ) * (m • A))).re
        - ((m • A : ℂ)).re * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) - (κ3 : ℂ) * (m • A))
          - (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) - (κ4 : ℂ) * (m • A))).im
      = 2 * f * m ^ 2 * (A.im * A1.re - A.re * A1.im)) ∧
    (((m • A : ℂ)).im * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) - (κ3 : ℂ) * (m • A))
          + (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) - (κ4 : ℂ) * (m • A))).re
        - ((m • A : ℂ)).re * ((f : ℂ) * ((m : ℂ) * (A1 - (κ1 : ℂ) * A) + (m : ℂ) * (A2 - (κ2 : ℂ) * A) - (κ3 : ℂ) * (m • A))
          + (f : ℂ) * ((m : ℂ) * (A2 - (κ2 : ℂ) * A) - (m : ℂ) * (A1 - (κ1 : ℂ) * A) - (κ4 : ℂ) * (m • A))).im
      = 2 * f * m ^ 2 * (A.im * A2.re - A.re * A2.im)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring1

/-- 補題（軽）：重みのついた場の Re(P̄Q) -/
theorem re_PQ (m : ℝ) (A B : ℂ) : ((m • A : ℂ)).re * ((m • B : ℂ)).re + ((m • A : ℂ)).im * ((m • B : ℂ)).im
    = m ^ 2 * (A.re * B.re + A.im * B.im) := by
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring1

set_option maxHeartbeats 0 in
/-- 定理（重）：4 次元の Dirac 場の応力の 16 成分（球対称な場の上、Dirac 方程式のもとで）。
    仮定：r, ω, a, b は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0、a_v = −iμb、b_u = −iμa -/
theorem TDc_null (c : ℝ) {r w W : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℂ} {x : X4} (hr : DifferentiableAt ℝ r (uv x))
    (hw : DifferentiableAt ℝ w (uv x)) (ha : DifferentiableAt ℝ a (uv x)) (hb : DifferentiableAt ℝ b (uv x))
    (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (e1 : dv a (uv x) = -(Complex.I * mu r w W (uv x) * b (uv x)))
    (e2 : du b (uv x) = -(Complex.I * mu r w W (uv x) * a (uv x))) :
    ∀ i j, TDc r w W (Psi c r w a b) x i j = TDT c r w W a b (uv x) (x 2) i j := by
  have hP := field_D1 c hr hw hr0 ha
  have hQ := field_D1 c hr hw hr0 hb
  obtain ⟨hf, hO⟩ := fF_facts w (uv x)
  have hf0 := hf.ne'
  have hm := wt_sq c r w (uv x)
  have hn := two_f_nu r w (uv x)
  have hOm : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  have L0 : lagD (Psi c r w a b x) (cov r w W (Psi c r w a b) x) = 0 := by
    have h := ldirac_ansatz (W := W) c hr hw ha hb hr0 hs
    rw [ldirac_eq, e1, e2] at h
    unfold lagD
    rw [h]
    have z : mk8 0 (-(2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) * (-(Complex.I * mu r w W (uv x) * a (uv x)) + Complex.I * mu r w W (uv x) * a (uv x))))
          (-(2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) * (-(Complex.I * mu r w W (uv x) * b (uv x)) + Complex.I * mu r w W (uv x) * b (uv x)))) 0 0
          (2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) * (-(Complex.I * mu r w W (uv x) * b (uv x)) + Complex.I * mu r w W (uv x) * b (uv x)))
          (-(2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) * (-(Complex.I * mu r w W (uv x) * a (uv x)) + Complex.I * mu r w W (uv x) * a (uv x)))) 0 = 0 := by
      refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [mk8_c, Pi.zero_apply] <;> ring1
    rw [z, map_zero]
  have C : cov r w W (Psi c r w a b) x = _ := funext fun j => cov_ansatz (W := W) hr hw hP hQ hr0 hs j
  have hfi : (fF w (uv x))⁻¹ * fF w (uv x) = 1 := inv_mul_cancel₀ hf0
  have hri : r (uv x) * (r (uv x))⁻¹ = 1 := mul_inv_cancel₀ hr0
  have hB := BB_eq a b (uv x)
  have h1 : (a (uv x)).im * (dv a (uv x)).re - (a (uv x)).re * (dv a (uv x)).im = mu r w W (uv x) * BB a b (uv x) / 2 := by
    rw [hB, e1]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring1
  have h2 : (b (uv x)).im * (du b (uv x)).re - (b (uv x)).re * (du b (uv x)).im = mu r w W (uv x) * BB a b (uv x) / 2 := by
    rw [hB, e2]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring1
  have h3 : mu r w W (uv x) * BB a b (uv x) / Om w (uv x) = W (uv x) * fF w (uv x) * (r (uv x))⁻¹ * BB a b (uv x) := by
    rw [div_eq_iff hOm]
    unfold mu
    linear_combination (W (uv x) * fF w (uv x) * Om w (uv x) * BB a b (uv x)) * hn - (W (uv x) * nu r w (uv x) * BB a b (uv x)) * hO
  have h4 : ∀ t : ℝ, (r (uv x)) ^ 2 * (2 * (r (uv x))⁻¹ * W (uv x) * (wt c r w (uv x) ^ 2 * ((a (uv x)).re * (b (uv x)).re
      + (a (uv x)).im * (b (uv x)).im))) * t = √2 * c ^ 2 * (W (uv x) * fF w (uv x) * (r (uv x))⁻¹ * BB a b (uv x) * t) := by
    intro t
    rw [hB, hm]
    linear_combination (2 * √2 * c ^ 2 * W (uv x) * fF w (uv x) * (r (uv x))⁻¹ * ((a (uv x)).re * (b (uv x)).re
      + (a (uv x)).im * (b (uv x)).im) * t * (r (uv x) * (r (uv x))⁻¹ + 1)) * hri
  have huv : (fF w (uv x))⁻¹ ^ 2 / 2 * (2 * fF w (uv x) * wt c r w (uv x) ^ 2 * (mu r w W (uv x) * BB a b (uv x) / 2)
      + 2 * fF w (uv x) * wt c r w (uv x) ^ 2 * (mu r w W (uv x) * BB a b (uv x) / 2))
      = √2 * c ^ 2 * (mu r w W (uv x) * BB a b (uv x) / r (uv x) ^ 2) := by
    rw [hm]
    linear_combination (√2 * c ^ 2 * mu r w W (uv x) * BB a b (uv x) * (r (uv x))⁻¹ ^ 2 * ((fF w (uv x))⁻¹ * fF w (uv x) + 1)) * hfi
  have htt : ∀ t : ℝ, (fF w (uv x))⁻¹ ^ 2 * (2 * fF w (uv x) * wt c r w (uv x) ^ 2 * t)
      = √2 * c ^ 2 * (4 * (1 / 2 * t) / r (uv x) ^ 2) := by
    intro t
    rw [hm]
    linear_combination (2 * √2 * c ^ 2 * t * (r (uv x))⁻¹ ^ 2 * ((fF w (uv x))⁻¹ * fF w (uv x) + 1)) * hfi
  intro i j
  unfold TDc strD
  simp only [L0, mul_zero, add_zero, cofr_coord]
  rw [C]
  refine Eq.trans (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    congrArg (cofT (fF w (uv x)) (r (uv x)) (Real.sin (x 2)) a' i * cofT (fF w (uv x)) (r (uv x)) (Real.sin (x 2)) b' j * ·)
      (symD_alg _ _ _ _ _ _ _ _ _ _ _ a' b')) ((coord_sum _ _ _ _ _ _ _ _ _ _ _ i j).trans ?_)
  have R1 := re_vals (wt c r w (uv x)) (fF w (uv x)) ((r (uv x))⁻¹ * du r (uv x) + du w (uv x) / 4)
    ((r (uv x))⁻¹ * dv r (uv x) + dv w (uv x) / 4) ((dv w (uv x) - du w (uv x)) / 4) ((du w (uv x) + dv w (uv x)) / 4)
    (a (uv x)) (du a (uv x)) (dv a (uv x))
  have R2 := re_vals (wt c r w (uv x)) (fF w (uv x)) ((r (uv x))⁻¹ * du r (uv x) + du w (uv x) / 4)
    ((r (uv x))⁻¹ * dv r (uv x) + dv w (uv x) / 4) ((dv w (uv x) - du w (uv x)) / 4) ((du w (uv x) + dv w (uv x)) / 4)
    (b (uv x)) (du b (uv x)) (dv b (uv x))
  obtain ⟨u1, u2, -, -⟩ := R1
  obtain ⟨-, -, v1, v2⟩ := R2
  rw [h1] at u2
  rw [h2] at v1
  simp only [u1, u2, v1, v2, re_PQ]
  revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [TDT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]
  · exact htt _
  · exact huv
  · exact huv
  · exact htt _
  · rw [h3]
    linear_combination h4 1
  · rw [h3]
    exact h4 _

/-- カレントの座標の成分の表（定義）：J^{1θ} = sin θ J^{2φ} = −√2c²f B/r³ -/
noncomputable def JT (c : ℝ) (r w : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (θ : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, -(√2 * c ^ 2 * fF w p * BB a b p * (r p)⁻¹ ^ 3), 0],
    ![0, 0, 0, -(√2 * c ^ 2 * fF w p * BB a b p * (r p)⁻¹ ^ 3) * (Real.sin θ)⁻¹], ![0, 0, 0, 0]]

set_option maxHeartbeats 0 in
/-- 定理（重）：4 次元の SU(2) のカレントの 12 成分（球対称な場の上）。W の向きだけが残る -/
theorem Jc_null (c : ℝ) (r w : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (x : X4) :
    ∀ d n, Jc r w (Psi c r w a b) x d n = JT c r w a b (uv x) (x 2) d n := by
  have hm := wt_sq c r w (uv x)
  have E : ∀ d k, curD (Psi c r w a b x) d k = _ := curD_alg _ _
  unfold Jc
  simp only [E, re_PQ, hm, Fin.sum_univ_four, fr, cf, sep, Pi.smul_apply, smul_eq_mul]
  refine all3 ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [JT, BB_eq, cfH, cfK, k1, kin, fR, Ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add] <;> ring1

end CFT.EYMD
