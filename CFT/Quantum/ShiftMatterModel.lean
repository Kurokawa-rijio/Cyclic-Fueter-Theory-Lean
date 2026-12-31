/-
  XV.13 の部品（B）：`ShiftMatter` の仮定（重みの式・微分可能性）を、実際の U でみたす。

  μ = ħ/48π（α = ħ/24π）、β = −ħ/(16πℓ²)、Y = X − ħρ/24π のとき、係数 `CU` は重みの式をみたし（`cu_weight`）、
  Y が負の実軸を除いた範囲で複素微分可能（`cu_diff`）。実の ρ, X（Y > 0）では、C₀ + C₁W² + C₂W⁴ は `ShiftPotential` の
  U の q 倍に等しい（`cu_real`）。κ = iħ, s = i/ħ なら、余分な項が消える条件 z = 2sμ は z = i/24π（`z_value`）。
-/
import CFT.Quantum.ShiftMatter
import CFT.Quantum.ShiftPotential

set_option maxHeartbeats 1000000

namespace CFT.ShiftMatter

open Filter Topology Set

/-- 補正した X（複素、定義） -/
noncomputable def Yc (hb : ℝ) (p : ℂ × ℂ) : ℂ := p.2 - hb / (24 * Real.pi) * p.1

/-- W² の補正 τ（複素、定義） -/
noncomputable def tc (hb l : ℝ) (p : ℂ × ℂ) : ℂ := hb / (4 * Real.pi * l ^ 2) * p.1

/-- 共通の因子 q e^{2ρ}/√(2Y)（定義） -/
noncomputable def Dc (hb : ℝ) (q : ℂ) (p : ℂ × ℂ) : ℂ := q * Complex.exp (2 * p.1) * Complex.exp (-(1 / 2) * Complex.log (2 * Yc hb p))

/-- U の係数（定義） -/
noncomputable def CU (hb l : ℝ) (q : ℂ) : Fin 3 → ℂ × ℂ → ℂ :=
  ![fun p => Dc hb q p * (-(1 / 2) + l ^ 2 / 4 * (Yc hb p)⁻¹ * (1 - 2 * tc hb l p + 3 * tc hb l p ^ 2)),
    fun p => Dc hb q p * (l ^ 2 / 4 * (Yc hb p)⁻¹ * (-2 + 6 * tc hb l p)), fun p => Dc hb q p * (l ^ 2 / 4 * (Yc hb p)⁻¹)]

/-- 定義域：Y が負の実軸（と 0）にない -/
def Om (hb : ℝ) : Set (ℂ × ℂ) := {p | Yc hb p ∈ Complex.slitPlane}

theorem om_open (hb : ℝ) : IsOpen (Om hb) := by
  have : Continuous (Yc hb) := by unfold Yc; fun_prop
  exact Complex.isOpen_slitPlane.preimage this

theorem two_slit {y : ℂ} (h : y ∈ Complex.slitPlane) : 2 * y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at h ⊢
  rcases h with h | h
  · left
    simpa using h
  · right
    simpa using h

theorem cu_diff (hb l : ℝ) (q : ℂ) (i : Fin 3) : ContDiffOn ℂ 1 (CU hb l q i) (Om hb) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have cY : ContDiffAt ℂ 1 (Yc hb) p := by unfold Yc; exact (contDiff_snd.sub (contDiff_const.mul contDiff_fst)).contDiffAt
  have cT : ContDiffAt ℂ 1 (tc hb l) p := by unfold tc; exact (contDiff_const.mul contDiff_fst).contDiffAt
  have cI : ContDiffAt ℂ 1 (fun p => (Yc hb p)⁻¹) p := cY.inv (Complex.slitPlane_ne_zero hp)
  have cL : ContDiffAt ℂ 1 (fun p => Complex.log (2 * Yc hb p)) p :=
    ContDiffAt.comp (g := Complex.log) (f := fun p => 2 * Yc hb p) p (Complex.contDiffAt_log (two_slit hp)) (contDiffAt_const.mul cY)
  have cD : ContDiffAt ℂ 1 (Dc hb q) p := by
    unfold Dc
    exact (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst).cexp).mul (contDiffAt_const.mul cL).cexp
  fin_cases i
  · exact cD.mul (contDiffAt_const.add ((contDiffAt_const.mul cI).mul ((contDiffAt_const.sub (contDiffAt_const.mul cT)).add (contDiffAt_const.mul (cT.pow 2)))))
  · exact cD.mul ((contDiffAt_const.mul cI).mul (contDiffAt_const.add (contDiffAt_const.mul cT)))
  · exact cD.mul (contDiffAt_const.mul cI)

/-- (½, α/2) の方向の微分 -/
theorem dir (F : ℂ × ℂ → ℂ) {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p) {μ d : ℂ} (h : HasDerivAt (fun e : ℂ => F (p.1 + e * (1 / 2), p.2 + e * μ)) d 0) :
    1 / 2 * fderiv ℂ F p (1, 0) + μ * fderiv ℂ F p (0, 1) = d := by
  have l1 : ∀ a b : ℂ, HasDerivAt (fun e : ℂ => a + e * b) b 0 := fun a b => by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a
    simpa using this
  have e0 : p = (p.1 + 0 * (1 / 2), p.2 + 0 * μ) := by simp
  have hF' : HasFDerivAt F (fderiv ℂ F p) (p.1 + 0 * (1 / 2), p.2 + 0 * μ) := by
    rw [← e0]
    exact hF.hasFDerivAt
  have k := hF'.comp_hasDerivAt (0 : ℂ) ((l1 p.1 (1 / 2)).prod (l1 p.2 μ))
  have u := k.unique h
  rw [← u, show ((1 / 2, μ) : ℂ × ℂ) = (1 / 2 : ℂ) • ((1 : ℂ), (0 : ℂ)) + μ • ((0 : ℂ), (1 : ℂ)) by simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- 実際の U の係数は、重みの式をみたす -/
theorem cu_weight {l : ℝ} (hl : l ≠ 0) (hb : ℝ) (q : ℂ) :
    Weight (hb / (48 * Real.pi)) (-(hb / (16 * Real.pi * l ^ 2))) (CU hb l q) (Om hb) := by
  intro p hp
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hy := Complex.slitPlane_ne_zero hp
  have df : ∀ i, DifferentiableAt ℂ (CU hb l q i) p := fun i =>
    ((cu_diff hb l q i).differentiableOn le_rfl).differentiableAt ((om_open hb).mem_nhds hp)
  have yY : ∀ e : ℂ, Yc hb (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))) = Yc hb p := fun e => by
    unfold Yc
    field_simp
    ring
  have tT : ∀ e : ℂ, tc hb l (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))) = tc hb l p + e * (hb / (8 * Real.pi * l ^ 2)) := fun e => by
    unfold tc
    field_simp
    ring
  have dD : ∀ e : ℂ, Dc hb q (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))) = Dc hb q p * Complex.exp e := fun e => by
    unfold Dc
    rw [yY]
    show q * Complex.exp (2 * (p.1 + e * (1 / 2))) * _ = _
    rw [show 2 * (p.1 + e * (1 / 2)) = 2 * p.1 + e by ring, Complex.exp_add]
    ring
  have ex : HasDerivAt (fun e : ℂ => Dc hb q p * Complex.exp e) (Dc hb q p) 0 := by
    have := (Complex.hasDerivAt_exp 0).const_mul (Dc hb q p)
    simpa using this
  have lt : HasDerivAt (fun e : ℂ => tc hb l p + e * (hb / (8 * Real.pi * l ^ 2))) ((hb : ℂ) / (8 * Real.pi * l ^ 2)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const ((hb : ℂ) / (8 * Real.pi * l ^ 2))).const_add (tc hb l p)
    simpa using this
  have ek : (hb : ℂ) / (16 * Real.pi * l ^ 2) = hb / (8 * Real.pi * l ^ 2) / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ e : ℂ, CU hb l q 0 (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))) = Dc hb q p * Complex.exp e * (-(1 / 2) + l ^ 2 / 4 * (Yc hb p)⁻¹ * (1 - 2 * (tc hb l p + e * (hb / (8 * Real.pi * l ^ 2))) + 3 * (tc hb l p + e * (hb / (8 * Real.pi * l ^ 2))) ^ 2)) := fun e => by
      show Dc hb q _ * (-(1 / 2) + l ^ 2 / 4 * (Yc hb _)⁻¹ * (1 - 2 * tc hb l _ + 3 * tc hb l _ ^ 2)) = _
      rw [yY, tT, dD]
    have h := HasDerivAt.congr_of_eventuallyEq (f₁ := fun e : ℂ => CU hb l q 0 (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))))
      (ex.mul (((((lt.const_mul 2).const_sub 1).add ((lt.pow 2).const_mul 3)).const_mul ((l : ℂ) ^ 2 / 4 * (Yc hb p)⁻¹)).const_add (-(1 / 2)))) (Eventually.of_forall h0)
    rw [dir _ (df 0) h]
    show _ + 2 * -((hb : ℂ) / (16 * Real.pi * l ^ 2)) * (Dc hb q p * (l ^ 2 / 4 * (Yc hb p)⁻¹ * (-2 + 6 * tc hb l p)))
      = Dc hb q p * (-(1 / 2) + l ^ 2 / 4 * (Yc hb p)⁻¹ * (1 - 2 * tc hb l p + 3 * tc hb l p ^ 2))
    rw [ek]
    simp only [zero_mul, add_zero, Complex.exp_zero, mul_one, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  · have h0 : ∀ e : ℂ, CU hb l q 1 (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))) = Dc hb q p * Complex.exp e * (l ^ 2 / 4 * (Yc hb p)⁻¹ * (-2 + 6 * (tc hb l p + e * (hb / (8 * Real.pi * l ^ 2))))) := fun e => by
      show Dc hb q _ * (l ^ 2 / 4 * (Yc hb _)⁻¹ * (-2 + 6 * tc hb l _)) = _
      rw [yY, tT, dD]
    have h := HasDerivAt.congr_of_eventuallyEq (f₁ := fun e : ℂ => CU hb l q 1 (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))))
      (ex.mul (((lt.const_mul 6).const_add (-2)).const_mul ((l : ℂ) ^ 2 / 4 * (Yc hb p)⁻¹))) (Eventually.of_forall h0)
    rw [dir _ (df 1) h]
    show _ + 12 * -((hb : ℂ) / (16 * Real.pi * l ^ 2)) * (Dc hb q p * (l ^ 2 / 4 * (Yc hb p)⁻¹))
      = Dc hb q p * (l ^ 2 / 4 * (Yc hb p)⁻¹ * (-2 + 6 * tc hb l p))
    rw [ek]
    simp only [zero_mul, add_zero, Complex.exp_zero, mul_one]
    ring
  · have h0 : ∀ e : ℂ, CU hb l q 2 (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))) = Dc hb q p * Complex.exp e * (l ^ 2 / 4 * (Yc hb p)⁻¹) := fun e => by
      show Dc hb q _ * (l ^ 2 / 4 * (Yc hb _)⁻¹) = _
      rw [yY, dD]
    have h := HasDerivAt.congr_of_eventuallyEq (f₁ := fun e : ℂ => CU hb l q 2 (p.1 + e * (1 / 2), p.2 + e * (hb / (48 * Real.pi))))
      (ex.mul_const (l ^ 2 / 4 * (Yc hb p)⁻¹)) (Eventually.of_forall h0)
    rw [dir _ (df 2) h]
    rfl

/-- 実の ρ, X では `ShiftPotential` の U（の q 倍）と一致 -/
theorem cu_real {l : ℝ} (hl : l ≠ 0) (hb : ℝ) (q : ℂ) (ρ X W : ℝ) (hY : 0 < ShiftPot.Y hb ρ X) :
    CU hb l q 0 (ρ, X) + CU hb l q 1 (ρ, X) * W ^ 2 + CU hb l q 2 (ρ, X) * W ^ 4 = q * (ShiftPot.Us hb l ρ X (√2 * l * W) : ℝ) := by
  have y : Yc hb ((ρ : ℂ), (X : ℂ)) = (ShiftPot.Y hb ρ X : ℝ) := by
    unfold Yc ShiftPot.Y
    push_cast
    ring
  have r : Complex.exp (-(1 / 2) * Complex.log (2 * (ShiftPot.Y hb ρ X : ℝ))) = ((√(2 * ShiftPot.Y hb ρ X))⁻¹ : ℝ) := by
    have h2 : (0 : ℝ) < 2 * ShiftPot.Y hb ρ X := by positivity
    rw [show (2 * (ShiftPot.Y hb ρ X : ℝ) : ℂ) = ((2 * ShiftPot.Y hb ρ X : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h2.le,
      show (-(1 / 2) * ((Real.log (2 * ShiftPot.Y hb ρ X) : ℝ) : ℂ)) = ((-(1 / 2) * Real.log (2 * ShiftPot.Y hb ρ X) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2.le, Real.rpow_def_of_pos h2]
    congr 1
    ring
  have t : (√2 * l * W) ^ 2 / (2 * l ^ 2) = W ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp
  show Dc hb q _ * _ + Dc hb q _ * _ * _ + Dc hb q _ * _ * _ = _
  unfold Dc tc ShiftPot.Us ShiftPot.Q
  rw [y, r, t]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- 余分な項が消える条件の値 -/
theorem z_value {hb : ℝ} (hh : hb ≠ 0) : 2 * (Complex.I / hb) * (hb / (48 * Real.pi)) = Complex.I / (24 * Real.pi) ∧ Complex.I / hb * (Complex.I * hb) = -1 := by
  have h1 : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination (hb : ℂ) * Complex.I_mul_I

end CFT.ShiftMatter
