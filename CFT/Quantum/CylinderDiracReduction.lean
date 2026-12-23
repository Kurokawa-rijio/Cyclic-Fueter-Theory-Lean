/-
  鍵 K2（XV.20 の帰着）：4 次元の計量 Ω²(−dη² + g_{S³}) の質量のない Dirac 方程式を、ℝ × S³ の上の方程式に帰着する。

  ℝ × S³ は ℍ∖{0} と同じ：q = e^η p（p ∈ S³、η = log‖q‖）。ℍ∖{0} の上の枠
    E₀(q) = q（= ∂_η）、 E_a(q) = −q e_a（a = 1, 2, 3、S³ の左不変な枠 X_a）
  双対の枠 θ^k(q) = ⟨E_k(q), ·⟩/|q|²。θ⁰ = d(log‖q‖) = dη（`cylT_zero`）、Σ_k θ^k(v)θ^k(w) = ⟨v, w⟩/|q|²（`cyl_metric`）なので、
  S³ に接する方向では Σ_a θ^aθ^a は単位 S³ の丸い計量。符号 (−,+,+,+) を入れて η_ab θ^aθ^b = −dη² + g_{S³}。
  ゲージ場は A = Σ_a iλ(q) τ_a θ^a（λ = (1 + f)/2 とおくと A = (1 + f) θ^a (iτ_a/2)。`UniformEYM` の一様な場との同定は
  紙の計算で、ここでは定理にしていない）。

  示すこと（微分はすべて実際の微分。4 成分の行列は `gam`）：
  1. [E₀, E_a] = 0、[E_a, E_b] = −2ε_abc E_c、ω_abk = −ε_abk（空間）、0 を含む成分は 0（`cyl_conn`・`cyl_conn_zero`）。
  2. χ = Ω^{3/2}ψ、χ = (χ₁, χ₂) で（`cap_conformal_reduction`）
       Dψ = Ω^{−5/2} (∂_ηχ₂ + i D_λχ₂, −∂_ηχ₁ + i D_λχ₁)
     したがって Dψ = 0 ⇔ i∂_ηχ₂ = D_λχ₂ かつ i∂_ηχ₁ = −D_λχ₁（`massless_dirac_iff`）。D_λ は S³ の上の Dirac 作用素（`S3Op.dirac`）。
-/
import CFT.Quantum.LorentzFrameDirac
import CFT.Quantum.S3DiracOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace CFT.S3Op -- ℝ × S³ への帰着（K2）（監査し直し）

open Quaternion CFT.S3Dirac Matrix CFT.FrameDirac CFT.LorentzDirac

/-! ### 枠と計量 -/

/-- |q|²（定義、成分で） -/
def rq (q : ℍ[ℝ]) : ℝ := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- 補題（軽）：|q|² = ‖q‖² -/
theorem rq_eq (q : ℍ[ℝ]) : rq q = ‖q‖ ^ 2 := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at h
  rw [sq]
  exact h

/-- 補題（軽）：q ≠ 0 なら |q|² ≠ 0 -/
theorem rq_ne {q : ℍ[ℝ]} (h : q ≠ 0) : rq q ≠ 0 := by
  rw [rq_eq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)

/-- 枠の線形写像（定義）：E₀ = 恒等写像、E_a = `fld a` -/
noncomputable def cylL : Fin 4 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := Fin.cons (ContinuousLinearMap.id ℝ ℍ[ℝ]) fld

/-- ℝ × S³ ≅ ℍ∖{0} の枠 E₀(q) = q、E_a(q) = −q e_a（定義） -/
noncomputable def cylE (a : Fin 4) (q : ℍ[ℝ]) : ℍ[ℝ] := cylL a q

/-- 双対の枠 θ^k(q) = ⟨E_k(q), ·⟩/|q|²（定義） -/
noncomputable def cylT (k : Fin 4) (q : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℝ := (rq q)⁻¹ • innerSL ℝ (cylE k q)

/-- 補題（軽）：E₀(q) = q -/
theorem cylE_zero (q : ℍ[ℝ]) : cylE 0 q = q := rfl

/-- 補題（軽）：E_a(q) = −q e_a -/
theorem cylE_succ (a : Fin 3) (q : ℍ[ℝ]) : cylE a.succ q = fld a q := rfl

/-- 計算（軽）：ℍ の内積の成分 -/
theorem inn_comp (u q : ℍ[ℝ]) :
    innerSL ℝ u q = u.re * q.re + u.imI * q.imI + u.imJ * q.imJ + u.imK * q.imK := by
  show (u * star q).re = _
  rw [Quaternion.mul_re, Quaternion.star_re, Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK]
  ring1

/-- 計算（中）：⟨q, q⟩ = |q|²、⟨q, E_a⟩ = 0、⟨E_a, E_b⟩ = |q|²δ_ab -/
theorem cyl_orth (q : ℍ[ℝ]) : innerSL ℝ q q = rq q ∧ (∀ a, innerSL ℝ q (fld a q) = 0)
    ∧ (∀ a, innerSL ℝ (fld a q) q = 0) ∧ ∀ a b, innerSL ℝ (fld a q) (fld b q) = rq q * dl a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inn_comp]
    unfold rq
    ring1
  · intro a
    rw [inn_comp, fld_apply]
    fin_cases a <;> simp [e] <;> ring
  · intro a
    rw [inn_comp, fld_apply]
    fin_cases a <;> simp [e] <;> ring
  · intro a b
    rw [inn_comp, fld_apply, fld_apply]
    fin_cases a <;> fin_cases b <;> simp [e, dl, rq] <;> ring

/-- 補題（軽）：δ の値 -/
theorem dl_zero_succ (a : Fin 3) : dl (0 : Fin 4) a.succ = 0 := if_neg (Fin.succ_ne_zero a).symm

/-- 補題（軽）：δ の値 -/
theorem dl_succ_zero (a : Fin 3) : dl a.succ (0 : Fin 4) = 0 := if_neg (Fin.succ_ne_zero a)

/-- 定理（中）：θ^k(E_a) = δ_ka（q ≠ 0） -/
theorem cyl_dual {q : ℍ[ℝ]} (h : q ≠ 0) (k a : Fin 4) : cylT k q (cylE a q) = dl k a := by
  have hr := rq_ne h
  obtain ⟨o1, o2, o3, o4⟩ := cyl_orth q
  refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) a
  · show (rq q)⁻¹ * innerSL ℝ q q = dl (0 : Fin 4) 0
    rw [o1, inv_mul_cancel₀ hr]
    exact (if_pos rfl).symm
  · show (rq q)⁻¹ * innerSL ℝ q (fld j q) = dl (0 : Fin 4) j.succ
    rw [o2, mul_zero, dl_zero_succ]
  · show (rq q)⁻¹ * innerSL ℝ (fld i q) q = dl i.succ (0 : Fin 4)
    rw [o3, mul_zero, dl_succ_zero]
  · show (rq q)⁻¹ * innerSL ℝ (fld i q) (fld j q) = dl i.succ j.succ
    rw [o4, dl_succ, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- 定理（中）：Σ_k θ^k(v)θ^k(w) = ⟨v, w⟩/|q|²。S³（|q| = 1）に接する v, w では Σ_a θ^a(v)θ^a(w) は丸い計量 ⟨v, w⟩ -/
theorem cyl_metric {q : ℍ[ℝ]} (h : q ≠ 0) (v w : ℍ[ℝ]) :
    cylT 0 q v * cylT 0 q w + ∑ a : Fin 3, cylT a.succ q v * cylT a.succ q w = (rq q)⁻¹ * innerSL ℝ v w := by
  have hr := rq_ne h
  have key : innerSL ℝ q v * innerSL ℝ q w + (innerSL ℝ (fld 0 q) v * innerSL ℝ (fld 0 q) w
      + innerSL ℝ (fld 1 q) v * innerSL ℝ (fld 1 q) w + innerSL ℝ (fld 2 q) v * innerSL ℝ (fld 2 q) w)
      = rq q * innerSL ℝ v w := by
    simp only [inn_comp, fld_apply]
    unfold rq
    simp [e]
    ring
  rw [Fin.sum_univ_three]
  show (rq q)⁻¹ * innerSL ℝ q v * ((rq q)⁻¹ * innerSL ℝ q w)
    + ((rq q)⁻¹ * innerSL ℝ (fld 0 q) v * ((rq q)⁻¹ * innerSL ℝ (fld 0 q) w)
      + (rq q)⁻¹ * innerSL ℝ (fld 1 q) v * ((rq q)⁻¹ * innerSL ℝ (fld 1 q) w)
      + (rq q)⁻¹ * innerSL ℝ (fld 2 q) v * ((rq q)⁻¹ * innerSL ℝ (fld 2 q) w)) = _
  have hi : (rq q)⁻¹ * rq q = 1 := inv_mul_cancel₀ hr
  linear_combination ((rq q)⁻¹ * (rq q)⁻¹) * key + ((rq q)⁻¹ * innerSL ℝ v w) * hi

/-- 定理（中）：θ⁰ は η = log‖q‖ の微分（実際の微分、q ≠ 0） -/
theorem cylT_zero {q : ℍ[ℝ]} (h : q ≠ 0) : HasFDerivAt (fun y : ℍ[ℝ] => Real.log ‖y‖) (cylT 0 q) q := by
  have h1 : HasFDerivAt (fun y : ℍ[ℝ] => ‖y‖ ^ 2) (2 • innerSL ℝ q) q := (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  have h2 := (h1.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).const_mul (1 / 2 : ℝ)
  have e1 : (fun y : ℍ[ℝ] => (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2)) = fun y => Real.log ‖y‖ := by
    funext y
    rw [Real.log_pow]
    push_cast
    ring1
  rw [e1] at h2
  refine h2.congr_fderiv ?_
  ext v
  show (1 / 2 : ℝ) * ((‖q‖ ^ 2)⁻¹ * (2 • innerSL ℝ q) v) = (rq q)⁻¹ * innerSL ℝ q v
  rw [rq_eq, ContinuousLinearMap.smul_apply, nsmul_eq_mul]
  push_cast
  ring1

/-! ### 構造関数と接続 -/

/-- 補題（中）：枠の括弧は [E_a, E_b](q) = E_b(E_a q) − E_a(E_b q) -/
theorem cyl_bracket (a b : Fin 4) (q : ℍ[ℝ]) :
    bracket (cylE a) (cylE b) q = cylL b (cylL a q) - cylL a (cylL b q) := by
  have h : ∀ c, fderiv ℝ (cylE c) q = cylL c := fun c => (cylL c).hasFDerivAt.fderiv
  unfold bracket
  rw [h a, h b]
  rfl

/-- 補題（中）：構造関数。どれかの添字が 0 なら 0、空間の成分は −2ε_abk -/
theorem cyl_strc {q : ℍ[ℝ]} (h : q ≠ 0) :
    (∀ b k, strc cylE cylT 0 b k q = 0) ∧ (∀ a k, strc cylE cylT a 0 k q = 0)
      ∧ (∀ a b : Fin 3, strc cylE cylT a.succ b.succ 0 q = 0)
      ∧ ∀ a b k : Fin 3, strc cylE cylT a.succ b.succ k.succ q = -(2 * eps a b k) := by
  have hb : ∀ a b : Fin 3, bracket (cylE a.succ) (cylE b.succ) q = ∑ c, (-(2 * eps a b c)) • cylE c.succ q := by
    intro a b
    rw [cyl_bracket]
    show fld b (fld a q) - fld a (fld b q) = ∑ c, (-(2 * eps a b c)) • fld c q
    have t := frame_bracket q a b
    simp only [fld_apply, neg_mul, neg_neg, smul_neg, neg_smul]
    exact t
  refine ⟨fun b k => ?_, fun a k => ?_, fun a b => ?_, fun a b k => ?_⟩
  · have z : bracket (cylE 0) (cylE b) q = 0 := by
      rw [cyl_bracket]
      exact sub_self _
    unfold strc
    rw [z, map_zero]
  · have z : bracket (cylE a) (cylE 0) q = 0 := by
      rw [cyl_bracket]
      exact sub_self _
    unfold strc
    rw [z, map_zero]
  · unfold strc
    rw [hb, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [_root_.map_smul, cyl_dual h, dl_zero_succ, smul_zero]
  · unfold strc
    rw [hb, map_sum]
    have t := sum_dl k 1 (fun c => -(2 * eps a b c))
    rw [one_smul] at t
    rw [← t]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [_root_.map_smul, cyl_dual h, dl_succ, smul_eq_mul, smul_eq_mul]
    ring1

/-- 定理（中）：接続の時間の成分は 0 -/
theorem cyl_conn_zero {q : ℍ[ℝ]} (h : q ≠ 0) :
    (∀ b k, lconn sgn cylE cylT 0 b k q = 0) ∧ (∀ a k, lconn sgn cylE cylT a 0 k q = 0)
      ∧ ∀ a b, lconn sgn cylE cylT a b 0 q = 0 := by
  obtain ⟨s1, s2, s3, _⟩ := cyl_strc h
  have s3' : ∀ a b, strc cylE cylT a b 0 q = 0 := by
    intro a b
    refine Fin.cases (s1 b 0) (fun i => ?_) a
    refine Fin.cases (s2 _ 0) (fun j => ?_) b
    exact s3 i j
  refine ⟨fun b k => ?_, fun a k => ?_, fun a b => ?_⟩
  · unfold lconn
    rw [s1, s3', s2]
    ring1
  · unfold lconn
    rw [s2, s1, s3']
    ring1
  · unfold lconn
    rw [s3', s2, s1]
    ring1

/-- 定理（中）：接続の空間の成分は ω_abk = −ε_abk -/
theorem cyl_conn {q : ℍ[ℝ]} (h : q ≠ 0) (a b k : Fin 3) :
    lconn sgn cylE cylT a.succ b.succ k.succ q = -eps a b k := by
  obtain ⟨_, _, _, s4⟩ := cyl_strc h
  have hs : ∀ i : Fin 3, sgn i.succ = 1 := fun _ => rfl
  have t := koszul a b k
  unfold lconn
  rw [s4, s4, s4, hs, hs, hs]
  linear_combination -t

/-! ### ゲージ場 -/

/-- 2 成分に作用する iλτ_a（定義） -/
noncomputable def tamD (a : Fin 3) (l : ℂ) : V4 × V4 →ₗ[ℝ] V4 × V4 :=
  LinearMap.prodMap (((Complex.I * l) • Matrix.mulVecLin (tam a)).restrictScalars ℝ)
    (((Complex.I * l) • Matrix.mulVecLin (tam a)).restrictScalars ℝ)

/-- 補題（軽）：`tamD` の値 -/
theorem tamD_apply (a : Fin 3) (l : ℂ) (w : V4 × V4) :
    tamD a l w = ((Complex.I * l) • (tam a *ᵥ w.1), (Complex.I * l) • (tam a *ᵥ w.2)) := rfl

/-- 左不変な SU(2) ゲージ場の 1-形式 A = Σ_a iλ(q) τ_a θ^a（定義） -/
noncomputable def capA (lam : ℍ[ℝ] → ℂ) (q : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] V4 × V4 →ₗ[ℝ] V4 × V4 :=
  ∑ a : Fin 3, ((cylT a.succ q : ℍ[ℝ] →L[ℝ] ℝ) : ℍ[ℝ] →ₗ[ℝ] ℝ).smulRight (tamD a (lam q))

/-- 補題（中）：A(v) = Σ_a θ^a(v) iλτ_a -/
theorem capA_apply (lam : ℍ[ℝ] → ℂ) (q v : ℍ[ℝ]) :
    capA lam q v = ∑ a : Fin 3, cylT a.succ q v • tamD a (lam q) := by
  unfold capA
  rw [LinearMap.sum_apply]
  rfl

/-- 定理（中）：A(E₀) = 0、A(E_b) = iλτ_b -/
theorem capA_frame (lam : ℍ[ℝ] → ℂ) {q : ℍ[ℝ]} (h : q ≠ 0) :
    capA lam q (cylE 0 q) = 0 ∧ ∀ b : Fin 3, capA lam q (cylE b.succ q) = tamD b (lam q) := by
  constructor
  · rw [capA_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [cyl_dual h, dl_succ_zero, zero_smul]
  · intro b
    rw [capA_apply, Finset.sum_eq_single b]
    · rw [cyl_dual h, dl_succ, show dl b b = 1 from if_pos rfl, one_smul]
    · intro a _ hab
      rw [cyl_dual h, dl_succ, show dl a b = 0 from if_neg hab, zero_smul]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

/-! ### 枠の Dirac 作用素の計算 -/

/-- 補題（軽）：¼(−2i)x = −(i/2)x -/
theorem quarter (x : V4) : (1 / 4 : ℝ) • ((-2 * Complex.I) • x) = (-(Complex.I / 2)) • x := by
  funext i
  show (1 / 4 : ℝ) • (-2 * Complex.I * x i) = -(Complex.I / 2) * x i
  rw [Complex.real_smul]
  push_cast
  ring1

/-- 補題（重）：スピン接続の項 ¼ Σ_bk ω_abk γ^bγ^k = −(i/2)σ_a（2 成分のそれぞれ） -/
theorem cyl_spin {q : ℍ[ℝ]} (h : q ≠ 0) (a : Fin 3) (w : V4 × V4) :
    (1 / 4 : ℝ) • ∑ b, ∑ k, lconn sgn cylE cylT a.succ b k q • gam b (gam k w)
      = ((-(Complex.I / 2)) • (sgm a *ᵥ w.1), (-(Complex.I / 2)) • (sgm a *ᵥ w.2)) := by
  obtain ⟨_, z2, z3⟩ := cyl_conn_zero h
  have h1 : ∑ b, ∑ k, lconn sgn cylE cylT a.succ b k q • gam b (gam k w)
      = ∑ b : Fin 3, ∑ k : Fin 3, (-eps a b k) • ((sgm b *ᵥ (sgm k *ᵥ w.1), sgm b *ᵥ (sgm k *ᵥ w.2)) : V4 × V4) := by
    rw [Fin.sum_univ_succ]
    have r0 : ∑ k, lconn sgn cylE cylT a.succ 0 k q • gam 0 (gam k w) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [z2, zero_smul]
    rw [r0, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_succ, z3, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cyl_conn h]
    rfl
  have h2 : ∑ b : Fin 3, ∑ k : Fin 3, (-eps a b k) • ((sgm b *ᵥ (sgm k *ᵥ w.1), sgm b *ᵥ (sgm k *ᵥ w.2)) : V4 × V4)
      = (∑ b : Fin 3, ∑ k : Fin 3, (-eps a b k) • (sgm b *ᵥ (sgm k *ᵥ w.1)),
        ∑ b : Fin 3, ∑ k : Fin 3, (-eps a b k) • (sgm b *ᵥ (sgm k *ᵥ w.2))) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_mk]
    · simp only [Prod.snd_sum, Prod.smul_mk]
  rw [h1, h2, spin_term_act, spin_term_act, Prod.smul_mk, quarter, quarter]

/-- 定理（重）：ℝ × S³ の上の 4 次元の Dirac 作用素。U = Dχ(q)[E₀]、Y_a = Dχ(q)[E_a] とおくと
    Dχ = γ⁰U + Σ_a γ^a(Y_a + (i/2)σ_aχ + iλτ_aχ) -/
theorem cyl_ldirac (lam : ℍ[ℝ] → ℂ) (χ : ℍ[ℝ] → V4 × V4) {q : ℍ[ℝ]} (h : q ≠ 0) :
    ldirac sgn cylE cylT gam (capA lam) χ q
      = ((fderiv ℝ χ q q).2 + ∑ a, sgm a *ᵥ ((fderiv ℝ χ q (fld a q)).2 + (Complex.I / 2) • (sgm a *ᵥ (χ q).2)
            + (Complex.I * lam q) • (tam a *ᵥ (χ q).2)),
          -(fderiv ℝ χ q q).1 + ∑ a, sgm a *ᵥ ((fderiv ℝ χ q (fld a q)).1 + (Complex.I / 2) • (sgm a *ᵥ (χ q).1)
            + (Complex.I * lam q) • (tam a *ᵥ (χ q).1))) := by
  obtain ⟨z1, _, _⟩ := cyl_conn_zero h
  obtain ⟨g0, g1⟩ := capA_frame lam h
  have t0 : gam 0 (fderiv ℝ χ q (cylE 0 q) - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn sgn cylE cylT 0 b k q • gam b (gam k (χ q))
      + capA lam q (cylE 0 q) (χ q)) = ((fderiv ℝ χ q q).2, -(fderiv ℝ χ q q).1) := by
    have r0 : ∑ b, ∑ k, lconn sgn cylE cylT 0 b k q • gam b (gam k (χ q)) = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by rw [z1, zero_smul]
    rw [r0, g0, smul_zero, sub_zero, LinearMap.zero_apply, add_zero, gam_zero, cylE_zero]
  have t1 : ∀ a : Fin 3, gam a.succ (fderiv ℝ χ q (cylE a.succ q)
        - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn sgn cylE cylT a.succ b k q • gam b (gam k (χ q))
        + capA lam q (cylE a.succ q) (χ q))
      = (sgm a *ᵥ ((fderiv ℝ χ q (fld a q)).2 + (Complex.I / 2) • (sgm a *ᵥ (χ q).2)
            + (Complex.I * lam q) • (tam a *ᵥ (χ q).2)),
          sgm a *ᵥ ((fderiv ℝ χ q (fld a q)).1 + (Complex.I / 2) • (sgm a *ᵥ (χ q).1)
            + (Complex.I * lam q) • (tam a *ᵥ (χ q).1))) := by
    intro a
    rw [cyl_spin h, g1 a, tamD_apply, gam_succ, cylE_succ]
    refine Prod.ext ?_ ?_
    · show sgm a *ᵥ ((fderiv ℝ χ q (fld a q)).2 - (-(Complex.I / 2)) • (sgm a *ᵥ (χ q).2)
        + (Complex.I * lam q) • (tam a *ᵥ (χ q).2)) = _
      rw [neg_smul, sub_neg_eq_add]
    · show sgm a *ᵥ ((fderiv ℝ χ q (fld a q)).1 - (-(Complex.I / 2)) • (sgm a *ᵥ (χ q).1)
        + (Complex.I * lam q) • (tam a *ᵥ (χ q).1)) = _
      rw [neg_smul, sub_neg_eq_add]
  unfold ldirac
  rw [Fin.sum_univ_succ, t0, Finset.sum_congr rfl fun a _ => t1 a]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.snd_sum]

/-! ### S³ の上の関数の族として -/

/-- 補題（軽）：e^η p ≠ 0 -/
theorem ray_ne (η : ℝ) (p : S3) : Real.exp η • (p : ℍ[ℝ]) ≠ 0 :=
  smul_ne_zero (Real.exp_pos η).ne' (ne_zero_of_mem_unit_sphere p)

/-- 補題（中）：E₀ の方向の微分は ∂_η（実際の微分） -/
theorem ray_deriv {χ : ℍ[ℝ] → V4 × V4} {η : ℝ} {p : S3} (h : DifferentiableAt ℝ χ (Real.exp η • (p : ℍ[ℝ]))) :
    HasDerivAt (fun s : ℝ => χ (Real.exp s • (p : ℍ[ℝ])))
      (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ])) (Real.exp η • (p : ℍ[ℝ]))) η :=
  HasFDerivAt.comp_hasDerivAt η h.hasFDerivAt ((Real.hasDerivAt_exp η).smul_const (p : ℍ[ℝ]))

/-- 補題（中）：E_a の方向の微分は、S³ の上の X_a -/
theorem slice_deriv {χ : ℍ[ℝ] → V4 × V4} {η : ℝ} {p : S3} (h : DifferentiableAt ℝ χ (Real.exp η • (p : ℍ[ℝ])))
    (a : Fin 3) :
    HasDerivAt (fun t : ℝ => χ (Real.exp η • ((p * ex a t : S3) : ℍ[ℝ])))
      (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ])) (fld a (Real.exp η • (p : ℍ[ℝ])))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp η • ((p * ex a t : S3) : ℍ[ℝ])) (fld a (Real.exp η • (p : ℍ[ℝ]))) 0 := by
    have k := (ex_path a p 0).const_smul (Real.exp η)
    rw [ex_zero, mul_one, ← _root_.map_smul] at k
    exact k
  have h2 : HasFDerivAt χ (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ]))) (Real.exp η • ((p * ex a 0 : S3) : ℍ[ℝ])) := by
    rw [ex_zero, mul_one]
    exact h.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1

/-- 定理（重）：ℝ × S³（計量 −dη² + g_{S³}）の上の 4 次元の Dirac 作用素は、S³ の上の D_λ と ∂_η で書ける：
    D(χ₁, χ₂) = (∂_ηχ₂ + i D_λχ₂, −∂_ηχ₁ + i D_λχ₁) -/
theorem cyl_reduction (lam : ℍ[ℝ] → ℂ) {χ : ℍ[ℝ] → V4 × V4} {η : ℝ} {p : S3}
    (h : DifferentiableAt ℝ χ (Real.exp η • (p : ℍ[ℝ]))) :
    ldirac sgn cylE cylT gam (capA lam) χ (Real.exp η • (p : ℍ[ℝ]))
      = (deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).2) η
            + Complex.I • dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).2) p,
          -deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).1) η
            + Complex.I • dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).1) p) := by
  have r2 : deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).2) η
      = (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ])) (Real.exp η • (p : ℍ[ℝ]))).2 :=
    (HasFDerivAt.comp_hasDerivAt η (ContinuousLinearMap.snd ℝ V4 V4).hasFDerivAt (ray_deriv h)).deriv
  have r1 : deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).1) η
      = (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ])) (Real.exp η • (p : ℍ[ℝ]))).1 :=
    (HasFDerivAt.comp_hasDerivAt η (ContinuousLinearMap.fst ℝ V4 V4).hasFDerivAt (ray_deriv h)).deriv
  have x2 : ∀ a, Xd a (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).2) p
      = (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ])) (fld a (Real.exp η • (p : ℍ[ℝ])))).2 := fun a =>
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (ContinuousLinearMap.snd ℝ V4 V4).hasFDerivAt (slice_deriv h a)).deriv
  have x1 : ∀ a, Xd a (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).1) p
      = (fderiv ℝ χ (Real.exp η • (p : ℍ[ℝ])) (fld a (Real.exp η • (p : ℍ[ℝ])))).1 := fun a =>
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (ContinuousLinearMap.fst ℝ V4 V4).hasFDerivAt (slice_deriv h a)).deriv
  have hI : ∀ v : V4, Complex.I • ((-Complex.I) • v) = v := by
    intro v
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [cyl_ldirac lam χ (ray_ne η p), r1, r2]
  unfold dirac
  rw [hI, hI]
  refine Prod.ext ?_ ?_
  · show _ + _ = _ + _
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [x2 a]
  · show _ + _ = _ + _
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [x1 a]

/-- 定理（重）：計量 Ω²(−dη² + g_{S³}) の上の質量のない Dirac 作用素。ψ = Ω^{−3/2}χ とおくと
    Dψ = Ω^{−5/2}(∂_ηχ₂ + i D_λχ₂, −∂_ηχ₁ + i D_λχ₁)。
    仮定：点 q = e^η p で Ω > 0、Ω と χ は微分可能。枠は E_a/Ω、双対の枠は Ωθ^a、ゲージ場は同じ 1-形式 -/
theorem cap_conformal_reduction (lam : ℍ[ℝ] → ℂ) {Ω : ℍ[ℝ] → ℝ} {χ : ℍ[ℝ] → V4 × V4} {η : ℝ} {p : S3}
    (hΩ : DifferentiableAt ℝ Ω (Real.exp η • (p : ℍ[ℝ]))) (h0 : 0 < Ω (Real.exp η • (p : ℍ[ℝ])))
    (h : DifferentiableAt ℝ χ (Real.exp η • (p : ℍ[ℝ]))) :
    ldirac sgn (fun a y => (Ω y)⁻¹ • cylE a y) (fun k y => Ω y • cylT k y) gam (capA lam)
        (fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y) (Real.exp η • (p : ℍ[ℝ]))
      = Ω (Real.exp η • (p : ℍ[ℝ])) ^ (-(5 / 2) : ℝ)
        • (deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).2) η
            + Complex.I • dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).2) p,
          -deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).1) η
            + Complex.I • dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).1) p) := by
  have t := ldirac_conformal (s := sgn) sgn_sq (e := cylE) (θ := cylT) (γ := gam) (capA lam) (Ω := Ω) (ψ := χ)
    gam_clifford (fun k a => cyl_dual (ray_ne η p) k a) (fun a => (cylL a).differentiableAt) hΩ h0 h
  have c1 : (-(((Fintype.card (Fin 4) : ℝ) - 1) / 2) : ℝ) = -(3 / 2) := by
    rw [Fintype.card_fin]
    norm_num
  have c2 : (-(((Fintype.card (Fin 4) : ℝ) + 1) / 2) : ℝ) = -(5 / 2) := by
    rw [Fintype.card_fin]
    norm_num
  rw [c1, c2, cyl_reduction lam h] at t
  exact t

/-- 定理（重）：質量のない Dirac 方程式 Dψ = 0 ⇔ i∂_ηχ₂ = D_λχ₂ かつ i∂_ηχ₁ = −D_λχ₁（χ = Ω^{3/2}ψ、点 e^η p で） -/
theorem massless_dirac_iff (lam : ℍ[ℝ] → ℂ) {Ω : ℍ[ℝ] → ℝ} {χ : ℍ[ℝ] → V4 × V4} {η : ℝ} {p : S3}
    (hΩ : DifferentiableAt ℝ Ω (Real.exp η • (p : ℍ[ℝ]))) (h0 : 0 < Ω (Real.exp η • (p : ℍ[ℝ])))
    (h : DifferentiableAt ℝ χ (Real.exp η • (p : ℍ[ℝ]))) :
    ldirac sgn (fun a y => (Ω y)⁻¹ • cylE a y) (fun k y => Ω y • cylT k y) gam (capA lam)
        (fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y) (Real.exp η • (p : ℍ[ℝ])) = 0
      ↔ (Complex.I • deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).2) η
            = dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).2) p)
        ∧ Complex.I • deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).1) η
            = -dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).1) p := by
  rw [cap_conformal_reduction lam hΩ h0 h, smul_eq_zero, or_iff_right (Real.rpow_pos_of_pos h0 _).ne']
  generalize deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).2) η = d2
  generalize deriv (fun s : ℝ => (χ (Real.exp s • (p : ℍ[ℝ]))).1) η = d1
  generalize dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).2) p = D2
  generalize dirac (lam (Real.exp η • (p : ℍ[ℝ]))) (fun p' : S3 => (χ (Real.exp η • (p' : ℍ[ℝ]))).1) p = D1
  have hI : ∀ v : V4, Complex.I • (Complex.I • v) = -v := by
    intro v
    rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  constructor
  · intro k
    have k2 : d2 + Complex.I • D2 = 0 := congrArg Prod.fst k
    have k1 : -d1 + Complex.I • D1 = 0 := congrArg Prod.snd k
    constructor
    · rw [eq_neg_of_add_eq_zero_left k2, smul_neg, hI, neg_neg]
    · rw [neg_add_eq_zero.mp k1, hI]
  · rintro ⟨k2, k1⟩
    refine Prod.ext ?_ ?_
    · show d2 + Complex.I • D2 = 0
      rw [← k2, hI, add_neg_cancel]
    · show -d1 + Complex.I • D1 = 0
      have k3 : D1 = -(Complex.I • d1) := by rw [k1, neg_neg]
      rw [k3, smul_neg, hI, neg_neg, neg_add_cancel]

end CFT.S3Op
