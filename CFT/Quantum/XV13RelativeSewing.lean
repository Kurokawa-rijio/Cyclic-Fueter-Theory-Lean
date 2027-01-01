/-
XV.13. Algebra of sewing at positive height.
All block identities hold for arbitrary modules (not only matrices).
No assertion of trace-classness of the physical Green operator is made here.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace CFT.XV13RelativeSewing

section Blocks
variable {R D T : Type*} [CommRing R]
  [AddCommGroup D] [Module R D] [AddCommGroup T] [Module R T]

/-- Schur complement on the seam. -/
def schur (b : T →ₗ[R] D) (c : D →ₗ[R] T) (d : T →ₗ[R] T)
    (g : D →ₗ[R] D) : T →ₗ[R] T :=
  d - c.comp (g.comp b)

/-- Harmonic lift from the seam into the total space. -/
def lift (b : T →ₗ[R] D) (g : D →ₗ[R] D) : T →ₗ[R] (D × T) :=
  (-(g.comp b)).prod LinearMap.id

/-- Source restriction to the seam after Dirichlet elimination. -/
def restrictSource (c : D →ₗ[R] T) (g : D →ₗ[R] D) : (D × T) →ₗ[R] T :=
  LinearMap.snd R D T - (c.comp g).comp (LinearMap.fst R D T)

/-- Full operator in the decomposition interior ⊕ seam. -/
def block (a : D →ₗ[R] D) (b : T →ₗ[R] D) (c : D →ₗ[R] T)
    (d : T →ₗ[R] T) : (D × T) →ₗ[R] (D × T) :=
  (a.comp (LinearMap.fst R D T) + b.comp (LinearMap.snd R D T)).prod
    (c.comp (LinearMap.fst R D T) + d.comp (LinearMap.snd R D T))

/-- Dirichlet Green operator extended by zero on the seam. -/
def dirichlet (g : D →ₗ[R] D) : (D × T) →ₗ[R] (D × T) :=
  (g.comp (LinearMap.fst R D T)).prod 0

/-- The exact sewing formula G = G_D + E N⁻¹ Eᵗ (restriction map on sources). -/
def sewn (b : T →ₗ[R] D) (c : D →ₗ[R] T) (g : D →ₗ[R] D)
    (s : T →ₗ[R] T) : (D × T) →ₗ[R] (D × T) :=
  dirichlet g + (lift b g).comp (s.comp (restrictSource c g))

theorem block_lift (a : D →ₗ[R] D) (b : T →ₗ[R] D)
    (c : D →ₗ[R] T) (d : T →ₗ[R] T) (g : D →ₗ[R] D)
    (hg : ∀ x, a (g x) = x) (t : T) :
    block a b c d (lift b g t) = (0, schur b c d g t) := by
  simp [block, lift, schur, hg, sub_eq_add_neg, add_comm]

theorem sewn_right_inverse (a : D →ₗ[R] D) (b : T →ₗ[R] D)
    (c : D →ₗ[R] T) (d : T →ₗ[R] T) (g : D →ₗ[R] D) (s : T →ₗ[R] T)
    (hg : ∀ x, a (g x) = x) (hs : ∀ t, schur b c d g (s t) = t)
    (v : D × T) : block a b c d (sewn b c g s v) = v := by
  rcases v with ⟨x,t⟩
  have h := hs (t - c (g x))
  simp [schur] at h
  apply Prod.ext
  · simp [block, sewn, dirichlet, lift, restrictSource, hg]
    abel
  · simp [block, sewn, dirichlet, lift, restrictSource]
    calc
      _ = c (g x) + (d (s t) - d (s (c (g x))) -
           (c (g (b (s t))) - c (g (b (s (c (g x))))))) := by abel
      _ = t := by rw [h]; abel

theorem sewn_left_inverse (a : D →ₗ[R] D) (b : T →ₗ[R] D)
    (c : D →ₗ[R] T) (d : T →ₗ[R] T) (g : D →ₗ[R] D) (s : T →ₗ[R] T)
    (hg : ∀ x, g (a x) = x) (hs : ∀ t, s (schur b c d g t) = t)
    (v : D × T) : sewn b c g s (block a b c d v) = v := by
  rcases v with ⟨x,t⟩
  have h := hs t
  simp [schur] at h
  have hh := congrArg (fun u => g (b u)) h
  simp only [map_sub] at hh
  apply Prod.ext
  · simp [sewn, block, lift, dirichlet, restrictSource, hg]
    calc
      _ = x + g (b t) - (g (b (s (d t))) - g (b (s (c (g (b t)))))) := by abel
      _ = x := by rw [hh]; abel
  · simpa [sewn, block, lift, dirichlet, restrictSource, hg] using h

/-- Two Dirichlet inverses on the same interior have the exact resolvent identity. -/
theorem dirichlet_resolvent (a₀ a₁ g₀ g₁ : D →ₗ[R] D)
    (h₀ : ∀ x, a₀ (g₀ x) = x) (h₁ : ∀ x, g₁ (a₁ x) = x) (x : D) :
    g₁ x - g₀ x = -g₁ ((a₁ - a₀) (g₀ x)) := by
  simp [h₀, h₁, neg_sub]

/-- Exact perturbation identity for the seam harmonic lift. -/
theorem lift_difference (a₀ a₁ g₀ g₁ : D →ₗ[R] D) (b₀ b₁ : T →ₗ[R] D)
    (h₀ : ∀ x, a₀ (g₀ x) = x) (h₁ : ∀ x, g₁ (a₁ x) = x) (t : T) :
    -(g₁ (b₁ t)) - (-(g₀ (b₀ t))) =
      -g₁ ((b₁ - b₀) t - (a₁ - a₀) (g₀ (b₀ t))) := by
  simp [h₀, h₁]
  abel

/-- Exact Schur-complement difference with mixed old/new lifts. This is
the algebra behind N₁−N₀ = E₀ᵗ(A₁−A₀)E₁. -/
theorem schur_difference
    (a₀ a₁ g₀ g₁ : D →ₗ[R] D) (b₀ b₁ : T →ₗ[R] D)
    (c₀ c₁ : D →ₗ[R] T) (d₀ d₁ : T →ₗ[R] T)
    (h₀ : ∀ x, g₀ (a₀ x) = x) (h₁ : ∀ x, a₁ (g₁ x) = x) (t : T) :
    schur b₁ c₁ d₁ g₁ t - schur b₀ c₀ d₀ g₀ t =
      restrictSource c₀ g₀ (block (a₁-a₀) (b₁-b₀) (c₁-c₀) (d₁-d₀) (lift b₁ g₁ t)) := by
  simp [schur, restrictSource, block, lift, h₀, h₁]
  abel

end Blocks

section Shear

/-- The quadratic density, with no conjugation (bilinear Green form). -/
def tiltedDensity (b X T : ℂ) : ℂ :=
  X^2 + 2 * Complex.I * b * X*T + (1-b^2)*T^2

/-- Exact smooth imaginary tilt, by the coordinate shear t=τ+∫v dx.
No asymptotic expansion in v or in the height is used. -/
theorem imaginary_tilt_shear (u v X T : ℂ) :
    tiltedDensity (u + Complex.I*v) (X+v*T) T = tiltedDensity u X T := by
  unfold tiltedDensity
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Coordinate-level bilinear version for distinct test functions. -/
theorem imaginary_tilt_bilinear (u v X T Y S : ℂ) :
    (X+v*T)*(Y+v*S) + Complex.I*(u+Complex.I*v)*
      ((X+v*T)*S+T*(Y+v*S)) + (1-(u+Complex.I*v)^2)*T*S =
      X*Y+Complex.I*u*(X*S+T*Y)+(1-u^2)*T*S := by
  ring_nf
  simp only [Complex.I_sq]
  ring

end Shear

section TransportEquation

variable {B V : Type*} [AddCommGroup B] [AddCommGroup V] [Module ℂ V]

/-- Discrete functional translation equation. The parameters i,j are arbitrary
increments; the theorem applies to smooth complex cut displacements and,
if an extension is constructed, to distributional increments. -/
def massEquation (F : B → V) (M : B → V →ₗ[ℂ] V) (i : B) : Prop :=
  ∀ b, F (b+i) = M b (F b)

/-- Exact compatibility of the two orders on every solution of both equations. -/
theorem transport_curvature_on_solution (F : B → V)
    (Mi Mj : B → V →ₗ[ℂ] V) (i j : B)
    (hi : massEquation F Mi i) (hj : massEquation F Mj j) (b : B) :
    Mj (b+i) (Mi b (F b)) = Mi (b+j) (Mj b (F b)) := by
  rw [← hi b, ← hj (b+i), ← hj b, ← hi (b+j)]
  congr 1
  abel

/-- Given an exact flat coefficient pair, the two ordered step maps commute
on every possible state at the initial parameter, not just on a solution. -/
theorem transport_square (Mi Mj : B → V →ₗ[ℂ] V) (i j b : B)
    (h : (Mj (b+i)).comp (Mi b) = (Mi (b+j)).comp (Mj b)) (v : V) :
    (b+i+j, Mj (b+i) (Mi b v)) = (b+j+i, Mi (b+j) (Mj b v)) := by
  apply Prod.ext
  · abel
  · exact DFunLike.congr_fun h v

/-- Flatness of the coefficient is equivalent to equality of the
two ordered steps on every possible initial vector. -/
theorem transport_square_iff (Mi Mj : B → V →ₗ[ℂ] V) (i j b : B) :
    (Mj (b+i)).comp (Mi b) = (Mi (b+j)).comp (Mj b) ↔
      ∀ v : V, (b+i+j, Mj (b+i) (Mi b v)) = (b+j+i, Mi (b+j) (Mj b v)) := by
  constructor
  · exact fun h v => transport_square Mi Mj i j b h v
  · intro h
    ext v
    exact congrArg Prod.snd (h v)

/-- Local square version: only the four states at the square's vertices
need to be defined and satisfy the relevant two-step equations. -/
theorem local_transport_curvature (Mi Mj : B → V →ₗ[ℂ] V) (i j b : B)
    (ψ ψi ψj ψij : V)
    (hi : ψi = Mi b ψ) (hj : ψj = Mj b ψ)
    (hij : ψij = Mj (b+i) ψi) (hji : ψij = Mi (b+j) ψj) :
    Mj (b+i) (Mi b ψ) = Mi (b+j) (Mj b ψ) := by
  rw [← hi, ← hj, ← hij, ← hji]

end TransportEquation

section ThinHeight
open Real Set MeasureTheory Filter intervalIntegral

/-- The subtracted height integral is absolutely integrable if its power
bound has any strictly positive exponent. The bound is formulated a.e.,
so no value is prescribed at the collapsed surface w=0. -/
theorem height_power_integrable {f : ℝ → ℝ} {w k C : ℝ}
    (hw : 0 < w) (hk : 0 < k)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 w)))
    (hb : ∀ᵐ x ∂volume.restrict (Ioc 0 w), |f x| ≤ C * x ^ (k-1)) :
    IntervalIntegrable f volume 0 w := by
  have h : IntervalIntegrable (fun x : ℝ => C * x ^ (k-1)) volume 0 w :=
    (intervalIntegral.intervalIntegrable_rpow' (r := k-1) (by linarith) (a := 0) (b := w)).const_mul C
  rw [← uIoc_of_le hw.le] at hm hb
  apply h.mono_fun' hm
  simpa [Real.norm_eq_abs] using hb

/-- Explicit modulus for the absolutely convergent height integral. -/
theorem height_power_bound {f : ℝ → ℝ} {w k C : ℝ}
    (hw : 0 < w) (hk : 0 < k)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 w)))
    (hb : ∀ᵐ x ∂volume.restrict (Ioc 0 w), |f x| ≤ C * x ^ (k-1)) :
    |∫ x in (0 : ℝ)..w, f x| ≤ C / k * w ^ k := by
  have hi := height_power_integrable hw hk hm hb
  have hg : IntervalIntegrable (fun x : ℝ => C * x ^ (k-1)) volume 0 w :=
    (intervalIntegral.intervalIntegrable_rpow' (r := k-1) (by linarith) (a := 0) (b := w)).const_mul C
  calc
    _ ≤ ∫ x in (0 : ℝ)..w, |f x| := intervalIntegral.abs_integral_le_integral_abs hw.le
    _ ≤ ∫ x in (0 : ℝ)..w, C * x ^ (k-1) := by
      rw [intervalIntegral.integral_of_le hw.le, intervalIntegral.integral_of_le hw.le]
      exact setIntegral_mono_ae_restrict hi.abs.1 hg.1 hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < k-1))]
      rw [show k-1+1=k by ring, zero_rpow hk.ne', sub_zero]
      ring

/-- Relative height transport for any integrable subtracted stresses. -/
theorem relative_height_integral (Ep Eq : ℝ → ℝ) {v w : ℝ}
    (hp : IntervalIntegrable Ep volume 0 v) (hp' : IntervalIntegrable Ep volume v w)
    (hq : IntervalIntegrable Eq volume 0 v) (hq' : IntervalIntegrable Eq volume v w) :
    (-(∫ x in (0 : ℝ)..w, Ep x) + (∫ x in (0 : ℝ)..w, Eq x)) -
      (-(∫ x in (0 : ℝ)..v, Ep x) + (∫ x in (0 : ℝ)..v, Eq x)) =
        -(∫ x in v..w, (Ep x-Eq x)) := by
  rw [intervalIntegral.integral_sub hp' hq',
    ← intervalIntegral.integral_add_adjacent_intervals hp hp',
    ← intervalIntegral.integral_add_adjacent_intervals hq hq']
  ring

/-- Mixed variation from a common differentiable relative determinant.
This is the exact FTC step, not a hypothesis that mixed derivatives commute. -/
theorem mixed_transport_of_relative_potential
    (L : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ) (dw : ℝ → ℝ → ℝ)
    (p v w : ℝ)
    (hheight : ∀ q u, u ∈ uIcc v w →
      HasDerivAt (L q) (dw q u) u)
    (hint : ∀ q, IntervalIntegrable (dw q) volume v w)
    (hpw : HasDerivAt (fun q => L q w) (V p w) p)
    (hpv : HasDerivAt (fun q => L q v) (V p v) p) :
    HasDerivAt (fun q => ∫ u in v..w, dw q u) (V p w - V p v) p := by
  have h : (fun q => ∫ u in v..w, dw q u) = fun q => L q w - L q v := by
    funext q
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hheight q) (hint q)
  rw [h]
  exact hpw.sub hpv

/-- The identity after subtracting two reference potentials. -/
theorem mixed_transport_subtract_reference
    (LS LR VS VR dS dR : ℝ → ℝ → ℝ) (p v w : ℝ)
    (hs : ∀ q u, u ∈ uIcc v w → HasDerivAt (LS q) (dS q u) u)
    (hr : ∀ q u, u ∈ uIcc v w → HasDerivAt (LR q) (dR q u) u)
    (his : ∀ q, IntervalIntegrable (dS q) volume v w)
    (hir : ∀ q, IntervalIntegrable (dR q) volume v w)
    (hspw : HasDerivAt (fun q => LS q w) (VS p w) p)
    (hspv : HasDerivAt (fun q => LS q v) (VS p v) p)
    (hrpw : HasDerivAt (fun q => LR q w) (VR p w) p)
    (hrpv : HasDerivAt (fun q => LR q v) (VR p v) p) :
    HasDerivAt (fun q => ∫ u in v..w, dS q u - dR q u)
      ((VS p w - VS p v) - (VR p w - VR p v)) p := by
  have h := (mixed_transport_of_relative_potential LS VS dS p v w hs his hspw hspv).sub
    (mixed_transport_of_relative_potential LR VR dR p v w hr hir hrpw hrpv)
  have he : (fun q => (∫ u in v..w, dS q u) - (∫ u in v..w, dR q u)) =
      fun q => ∫ u in v..w, dS q u-dR q u := by
    funext q
    exact (intervalIntegral.integral_sub (his q) (hir q)).symm
  rwa [he] at h

/-- The chosen scale exponent is positive and all three errors are bounded
by a positive power. This arithmetic is used in the thin-height comparison. -/
theorem thin_height_exponents {ν : ℝ} (hn : 0 < ν) (hn1 : ν ≤ 1) :
    let k := ν / (4*(ν+9))
    0 < k ∧ k ≤ 1/2-9*k ∧ k ≤ ν*(1/2-k)-9*k ∧
      ν*(1/2-k)-9*k = ν/4 := by
  dsimp
  have h : 0 < 4*(ν+9) := by positivity
  have hk : 0 < ν/(4*(ν+9)) := div_pos hn h
  have hk1 : ν/(4*(ν+9)) ≤ 1/40 := by
    apply (div_le_iff₀ h).2
    linarith
  have he : ν*(1/2-ν/(4*(ν+9)))-9*(ν/(4*(ν+9))) = ν/4 := by
    field_simp [h.ne']
    ring
  refine ⟨hk, by linarith, ?_, he⟩
  rw [he]
  apply (div_le_iff₀ h).2
  nlinarith [sq_nonneg ν]

end ThinHeight
end CFT.XV13RelativeSewing
