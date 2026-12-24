/-
  鍵 K2（XV.21）：4 次元の Dirac 場の作用そのものを 2 次元へ縮約する。

  計量 g = Ω²(−dη² + F²Σdx_i²)、F = r/|x|（共形の枠 −dη² + dρ² + r²dΩ²）、√−g = Ω⁴F³（r > 0 のとき。`coframe_det`：双対の枠の行列式）。
  場 ψ = Ω^{−3/2}(χ₁, χ₂) の作用の密度を
    L = −√−g ψ†γ⁰(iDψ)（ψ̄ = −ψ†γ⁰、D は 4 次元の Dirac 作用素 `ldirac`、`dens4`）
  とする。
  1. L = F³[tr χ₁†i(∂_η − D_A)χ₁ + tr χ₂†i(∂_η + D_A)χ₂]。Ω によらない（`action_density_4d`）。
  2. χ₁ = (uε − v x̂σε)/r、χ₂ = (aε + b x̂σε)/r のとき、半径 s の球面の上の積分は
     ∫₀^π∫₀^{2π} s² sin θ L dφdθ = 8π(r/s)(L₂[u, v] + L₂[a, b])（`action_sphere_4d`）。
     L₂ は質量 m = W/r の 2 次元の Dirac 場の作用の密度。r/s = dρ/ds なので、動径の積分は ∫(…)(r/s)ds = ∫(…)dρ。
-/
import CFT.Quantum.TwistDiracAssembly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CFT.TwistDirac -- 4 次元の作用の縮約（XV.21、K2）

open CFT.FrameDirac CFT.BridgeTwist CFT.LorentzDirac
open CFT.S3Op (sgn)

/-! ### 1. 体積の密度 -/

/-- 座標 (η, x₀, x₁, x₂) の方向の基底（定義） -/
noncomputable def stB : Fin 4 → ℝ × (Fin 3 → ℝ) := Fin.cons (1, 0) fun j => (0, Pi.single j 1)

/-- 定理（中）：双対の枠 Ωθ^k の座標成分の行列式は Ω⁴F³（= √−g） -/
theorem coframe_det (w : ℝ) (F : (Fin 3 → ℝ) → ℝ) (X : ℝ × (Fin 3 → ℝ)) :
    (Matrix.of fun k j => (w • stT F k X) (stB j)).det = w ^ 4 * F X.2 ^ 3 := by
  have e : (Matrix.of fun k j => (w • stT F k X) (stB j))
      = Matrix.diagonal (Fin.cons w fun _ => w * F X.2 : Fin 4 → ℝ) := by
    ext k j
    refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Matrix.diagonal_apply_eq]
      show w * 1 = w
      rw [mul_one]
    · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
      show w * 0 = 0
      rw [mul_zero]
    · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero k')]
      show w * (F X.2 * 0) = 0
      rw [mul_zero, mul_zero]
    · have v : (Matrix.of fun k j => (w • stT F k X) (stB j)) k'.succ j'.succ
          = w * (F X.2 * (Pi.single j' (1 : ℝ) : Fin 3 → ℝ) k') := rfl
      rw [v]
      by_cases h : k' = j'
      · subst h
        rw [Matrix.diagonal_apply_eq, Pi.single_eq_same, mul_one]
        rfl
      · rw [Matrix.diagonal_apply_ne _ fun q => h (Fin.succ_injective _ q), Pi.single_eq_of_ne h, mul_zero, mul_zero]
  rw [e, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_three]
  show w * (w * F X.2 * (w * F X.2) * (w * F X.2)) = w ^ 4 * F X.2 ^ 3
  ring1

/-! ### 2. 作用の密度 -/

/-- 4 次元の作用の密度 −√−g ψ†γ⁰(iDψ)、ψ = Ω^{−3/2}χ（定義） -/
noncomputable def dens4 (r P W : ℝ → ℝ) (Ω : ℝ × (Fin 3 → ℝ) → ℝ) (χ : ℝ × (Fin 3 → ℝ) → V2 × V2) (X : ℝ × (Fin 3 → ℝ)) : ℂ :=
  ((Ω X ^ 4 * cf r P X.2 ^ 3 : ℝ) : ℂ) *
    -(trIn (Ω X ^ (-(3 / 2) : ℝ) • χ X).1 (gamW 0 (Complex.I • ldirac sgn (fun a y => (Ω y)⁻¹ • stE (cf r P) a y)
          (fun k y => Ω y • stT (cf r P) k y) gamW (hedA P W) (fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y) X)).1
      + trIn (Ω X ^ (-(3 / 2) : ℝ) • χ X).2 (gamW 0 (Complex.I • ldirac sgn (fun a y => (Ω y)⁻¹ • stE (cf r P) a y)
          (fun k y => Ω y • stT (cf r P) k y) gamW (hedA P W) (fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y) X)).2)

/-- 補題（軽）：tr((cM)†(I d N)) = cd tr(M†(I N))（c, d は実数） -/
theorem trIn_smul (c d : ℝ) (M N : V2) : trIn (c • M) (Complex.I • d • N) = ((c * d : ℝ) : ℂ) * trIn M (Complex.I • N) := by
  have a : ∀ i j, (c • M) i j = (c : ℂ) * M i j := fun i j => Complex.real_smul
  have b : ∀ i j, (Complex.I • d • N) i j = Complex.I * ((d : ℂ) * N i j) := fun i j => by
    show Complex.I * (d • N i j) = _
    rw [Complex.real_smul]
  have b' : ∀ i j, (Complex.I • N) i j = Complex.I * N i j := fun i j => rfl
  unfold trIn
  simp only [Fin.sum_univ_two, a, b, b', map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring1

/-- 補題（軽）：tr(M†(−N)) = −tr(M†N) -/
theorem trIn_neg (M N : V2) : trIn M (-N) = -trIn M N := by
  have b : ∀ i j, (-N) i j = -N i j := fun i j => rfl
  unfold trIn
  simp only [Fin.sum_univ_two, b]
  ring1

/-- 定理（重）：4 次元の作用の密度は F³[tr χ₁†i(∂_η − D_A)χ₁ + tr χ₂†i(∂_η + D_A)χ₂]。Ω によらない。
    仮定は `static_conformal` と同じ -/
theorem action_density_4d {r P W : ℝ → ℝ} {Ω : ℝ × (Fin 3 → ℝ) → ℝ} {χ : ℝ × (Fin 3 → ℝ) → V2 × V2} {η : ℝ}
    {x : Fin 3 → ℝ} (hF : cf r P x ≠ 0) (hd : DifferentiableAt ℝ (cf r P) x) (hΩ : DifferentiableAt ℝ Ω (η, x))
    (h0 : 0 < Ω (η, x)) (h : DifferentiableAt ℝ χ (η, x)) :
    dens4 r P W Ω χ (η, x) = ((cf r P x ^ 3 : ℝ) : ℂ) *
      (trIn (χ (η, x)).1 (Complex.I • (deriv (fun τ => (χ (τ, x)).1) η - DA r P W (fun y => (χ (η, y)).1) x))
        + trIn (χ (η, x)).2 (Complex.I • (deriv (fun τ => (χ (τ, x)).2) η + DA r P W (fun y => (χ (η, y)).2) x))) := by
  unfold dens4
  rw [static_conformal hF hd hΩ h0 h]
  have w1 : Ω (η, x) ^ (-(3 / 2) : ℝ) * Ω (η, x) ^ (-(5 / 2) : ℝ) * Ω (η, x) ^ 4 = 1 := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast, ← Real.rpow_add h0]
    norm_num
  generalize Ω (η, x) ^ (-(3 / 2) : ℝ) = p at w1 ⊢
  generalize Ω (η, x) ^ (-(5 / 2) : ℝ) = q at w1 ⊢
  generalize deriv (fun τ => (χ (τ, x)).1) η = d1
  generalize deriv (fun τ => (χ (τ, x)).2) η = d2
  generalize DA r P W (fun y => (χ (η, y)).1) x = D1
  generalize DA r P W (fun y => (χ (η, y)).2) x = D2
  generalize χ (η, x) = c
  have a1 : (gamW 0 (Complex.I • q • ((d2 + D2, -d1 + D1) : V2 × V2))).1 = -(Complex.I • q • (d1 - D1)) := by
    show Complex.I • q • (-d1 + D1) = -(Complex.I • q • (d1 - D1))
    rw [← smul_neg, ← smul_neg, neg_sub, neg_add_eq_sub]
  have a2 : (gamW 0 (Complex.I • q • ((d2 + D2, -d1 + D1) : V2 × V2))).2 = -(Complex.I • q • (d2 + D2)) := rfl
  have b1 : (p • c).1 = p • c.1 := rfl
  have b2 : (p • c).2 = p • c.2 := rfl
  rw [a1, a2, b1, b2, trIn_neg, trIn_neg, trIn_smul, trIn_smul]
  have w2 : ((p : ℝ) : ℂ) * ((q : ℝ) : ℂ) * ((Ω (η, x) : ℝ) : ℂ) ^ 4 = 1 := by exact_mod_cast w1
  push_cast
  linear_combination (((cf r P x : ℝ) : ℂ) ^ 3 * (trIn c.1 (Complex.I • (d1 - D1)) + trIn c.2 (Complex.I • (d2 + D2)))) * w2

/-! ### 3. 球対称な場 -/

/-- 質量 m の 2 次元の Dirac 場の作用の密度 L₂ = ū i(u_η + v_ρ + mv) + v̄ i(v_η + u_ρ − mu)（定義） -/
noncomputable def L2d (m : ℝ) (u v : ℝ → ℝ → ℂ) (η ρ : ℝ) : ℂ :=
  (starRingEnd ℂ) (u η ρ) * (Complex.I * (deriv (fun τ => u τ ρ) η + deriv (v η) ρ + (m : ℂ) * v η ρ))
    + (starRingEnd ℂ) (v η ρ) * (Complex.I * (deriv (fun τ => v τ ρ) η + deriv (u η) ρ - (m : ℂ) * u η ρ))

/-- 球対称な場 (χ₁, χ₂) = ((uε − v x̂σε)/r, (aε + b x̂σε)/r)（定義） -/
noncomputable def sphPair (r P : ℝ → ℝ) (u v a b : ℝ → ℝ → ℂ) (X : ℝ × (Fin 3 → ℝ)) : V2 × V2 :=
  (sph r P (u X.1) (fun ρ => -v X.1 ρ) X.2, sph r P (a X.1) (b X.1) X.2)

/-- 補題（中）：2 変数の微分可能性から偏微分 -/
theorem partials2 {w : ℝ → ℝ → ℂ} {η ρ : ℝ} (hw : DifferentiableAt ℝ (fun q : ℝ × ℝ => w q.1 q.2) (η, ρ)) :
    HasDerivAt (fun τ => w τ ρ) (deriv (fun τ => w τ ρ) η) η ∧ HasDerivAt (w η) (deriv (w η) ρ) ρ :=
  ⟨(DifferentiableAt.comp η (g := fun q : ℝ × ℝ => w q.1 q.2) (f := fun τ : ℝ => (τ, ρ)) hw
      (differentiableAt_id'.prod (differentiableAt_const _))).hasDerivAt,
    (DifferentiableAt.comp ρ (g := fun q : ℝ × ℝ => w q.1 q.2) (f := fun t : ℝ => (η, t)) hw
      ((differentiableAt_const _).prod differentiableAt_id')).hasDerivAt⟩

/-- 定理（重）：球対称な場の 4 次元の作用の密度は F³(2/r²)(L₂[u, v] + L₂[a, b])（m = W/r）。仮定は `spacetime_reduction` と同じ -/
theorem density_sph {r P W : ℝ → ℝ} {Ω : ℝ × (Fin 3 → ℝ) → ℝ} {u v a b : ℝ → ℝ → ℂ} {η : ℝ} {x : Fin 3 → ℝ} {r1 : ℝ}
    (hs : 0 < nr x) (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x))
    (hr : HasDerivAt r r1 (P (nr x))) (hΩ : DifferentiableAt ℝ Ω (η, x)) (h0 : 0 < Ω (η, x))
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) (η, P (nr x)))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) (η, P (nr x)))
    (ha : DifferentiableAt ℝ (fun q : ℝ × ℝ => a q.1 q.2) (η, P (nr x)))
    (hb : DifferentiableAt ℝ (fun q : ℝ × ℝ => b q.1 q.2) (η, P (nr x))) :
    dens4 r P W Ω (sphPair r P u v a b) (η, x)
      = ((cf r P x ^ 3 * (2 * ((r (P (nr x)))⁻¹) ^ 2) : ℝ) : ℂ)
        * (L2d (W (P (nr x)) / r (P (nr x))) u v η (P (nr x)) + L2d (W (P (nr x)) / r (P (nr x))) a b η (P (nr x))) := by
  obtain ⟨ut, us⟩ := partials2 hu
  obtain ⟨vt, vs⟩ := partials2 hv
  obtain ⟨at', as'⟩ := partials2 ha
  obtain ⟨bt, bs⟩ := partials2 hb
  have hv' : DifferentiableAt ℝ (fun q : ℝ × ℝ => (fun τ ρ => -v τ ρ) q.1 q.2) (η, P (nr x)) := hv.neg
  have hF : cf r P x ≠ 0 := div_ne_zero hr0 hs.ne'
  have dχ : DifferentiableAt ℝ (sphPair r P u v a b) (η, x) :=
    (sph_diff (v := fun τ ρ => -v τ ρ) hs hr0 hP hr hu hv').prod (sph_diff hs hr0 hP hr ha hb)
  rw [action_density_4d (W := W) hF (cf_diff hs hP hr) hΩ h0 dχ]
  have T1 := sph_time (r := r) (P := P) (v := fun τ ρ => -v τ ρ) ut vt.neg
  have T2 := sph_time (r := r) (P := P) at' bt
  have D1 := DA_reduced (W := W) hs hr0 hP hr us vs.neg
  have D2 := DA_reduced (W := W) hs hr0 hP hr as' bs
  have e1 : deriv (fun τ => sph r P (u τ) (fun ρ => -v τ ρ) x) η = _ := T1.deriv
  have e2' : deriv (fun τ => sph r P (a τ) (b τ) x) η = _ := T2.deriv
  show ((cf r P x ^ 3 : ℝ) : ℂ) *
      (trIn (sph r P (u η) (fun ρ => -v η ρ) x) (Complex.I • (deriv (fun τ => sph r P (u τ) (fun ρ => -v τ ρ) x) η
          - DA r P W (sph r P (u η) (fun ρ => -v η ρ)) x))
        + trIn (sph r P (a η) (b η) x) (Complex.I • (deriv (fun τ => sph r P (a τ) (b τ) x) η
          + DA r P W (sph r P (a η) (b η)) x))) = _
  rw [e1, e2', D1, D2]
  unfold sph L2d
  beta_reduce
  generalize ((W (P (nr x)) / r (P (nr x)) : ℝ) : ℂ) = m
  generalize deriv (fun τ => u τ (P (nr x))) η = Ut
  generalize deriv (fun τ => v τ (P (nr x))) η = Vt
  generalize deriv (fun τ => a τ (P (nr x))) η = At
  generalize deriv (fun τ => b τ (P (nr x))) η = Bt
  generalize deriv (u η) (P (nr x)) = Us
  generalize deriv (v η) (P (nr x)) = Vs
  generalize deriv (a η) (P (nr x)) = As
  generalize deriv (b η) (P (nr x)) = Bs
  generalize u η (P (nr x)) = U
  generalize v η (P (nr x)) = V
  generalize a η (P (nr x)) = A
  generalize b η (P (nr x)) = B
  rw [Complex.ofReal_mul (cf r P x ^ 3), Complex.ofReal_mul 2, Complex.ofReal_pow (r (P (nr x)))⁻¹]
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = (r (P (nr x)))⁻¹ := ⟨_, rfl⟩
  rw [← hi]
  have q1 : Complex.I • ((((i : ℝ) : ℂ) * Ut) • e2 + (((i : ℝ) : ℂ) * -Vt) • xe x
        - ((((i : ℝ) : ℂ) * (-Vs + m * -V)) • e2 + (((i : ℝ) : ℂ) * (Us - m * U)) • xe x))
      = (Complex.I * (((i : ℝ) : ℂ) * (Ut + Vs + m * V))) • e2 + (-(Complex.I * (((i : ℝ) : ℂ) * (Vt + Us - m * U)))) • xe x := by
    module
  have q2 : Complex.I • ((((i : ℝ) : ℂ) * At) • e2 + (((i : ℝ) : ℂ) * Bt) • xe x
        + ((((i : ℝ) : ℂ) * (Bs + m * B)) • e2 + (((i : ℝ) : ℂ) * (As - m * A)) • xe x))
      = (Complex.I * (((i : ℝ) : ℂ) * (At + Bs + m * B))) • e2 + (Complex.I * (((i : ℝ) : ℂ) * (Bt + As - m * A))) • xe x := by
    module
  rw [q1, q2, singlet_inner hs, singlet_inner hs]
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  push_cast
  ring1

/-- 定理（組立て・重）：4 次元の Dirac 場の作用の密度 −√−g ψ†γ⁰(iDψ) を半径 s の球面の上で積分すると
    8π(r/s)(L₂[u, v] + L₂[a, b])。L₂ は質量 m = W/r の 2 次元の Dirac 場の作用の密度、r/s = dP/ds。
    仮定：s > 0、r(P(s)) ≠ 0、dP/ds = r/s、球面の各点で Ω > 0、r, Ω, u, v, a, b は微分可能 -/
theorem action_sphere_4d {r P W : ℝ → ℝ} {Ω : ℝ × (Fin 3 → ℝ) → ℝ} {u v a b : ℝ → ℝ → ℂ} {η s r1 : ℝ} (hs : 0 < s)
    (hr0 : r (P s) ≠ 0) (hP : HasDerivAt P (r (P s) / s) s) (hr : HasDerivAt r r1 (P s))
    (hΩ : ∀ θ φ, DifferentiableAt ℝ Ω (η, pt s θ φ)) (h0 : ∀ θ φ, 0 < Ω (η, pt s θ φ))
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) (η, P s))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) (η, P s))
    (ha : DifferentiableAt ℝ (fun q : ℝ × ℝ => a q.1 q.2) (η, P s))
    (hb : DifferentiableAt ℝ (fun q : ℝ × ℝ => b q.1 q.2) (η, P s)) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((s ^ 2 * Real.sin θ : ℝ) : ℂ) * dens4 r P W Ω (sphPair r P u v a b) (η, pt s θ φ)
      = ((8 * Real.pi * (r (P s) / s) : ℝ) : ℂ) * (L2d (W (P s) / r (P s)) u v η (P s) + L2d (W (P s) / r (P s)) a b η (P s)) := by
  have e : ∀ θ φ : ℝ, ((s ^ 2 * Real.sin θ : ℝ) : ℂ) * dens4 r P W Ω (sphPair r P u v a b) (η, pt s θ φ)
      = ((Real.sin θ : ℝ) : ℂ) * (((2 * (r (P s) / s) : ℝ) : ℂ)
        * (L2d (W (P s) / r (P s)) u v η (P s) + L2d (W (P s) / r (P s)) a b η (P s))) := by
    intro θ φ
    have n := nr_pt hs.le θ φ
    have k := density_sph (r := r) (P := P) (W := W) (Ω := Ω) (u := u) (v := v) (a := a) (b := b) (η := η) (x := pt s θ φ)
      (r1 := r1) (by rw [n]; exact hs) (by rw [n]; exact hr0) (by rw [n]; exact hP) (by rw [n]; exact hr) (hΩ θ φ) (h0 θ φ)
      (by rw [n]; exact hu) (by rw [n]; exact hv) (by rw [n]; exact ha) (by rw [n]; exact hb)
    have c : cf r P (pt s θ φ) = r (P s) / s := by
      unfold cf
      rw [n]
    rw [n, c] at k
    have s0 := hs.ne'
    have q : s ^ 2 * Real.sin θ * ((r (P s) / s) ^ 3 * (2 * (r (P s))⁻¹ ^ 2)) = Real.sin θ * (2 * (r (P s) / s)) := by
      field_simp
      ring1
    have qC : ((s ^ 2 * Real.sin θ : ℝ) : ℂ) * (((r (P s) / s) ^ 3 * (2 * (r (P s))⁻¹ ^ 2) : ℝ) : ℂ)
        = ((Real.sin θ : ℝ) : ℂ) * ((2 * (r (P s) / s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, q, Complex.ofReal_mul]
    rw [k, ← mul_assoc, qC, mul_assoc]
  simp only [e]
  rw [sphere_const, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  ring1

end CFT.TwistDirac
