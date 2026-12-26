/-
  XV.22（4）：首の上の Dirac 場の見出し。4 次元の質量のない Dirac 方程式は、球面のゼロモードの上で、
  等スピンの成分ごとに一つの、質量のない 2 次元の Dirac 方程式になる。XV.21 の縮約で W = 0（m = W/r = 0）とした式と一致する。
-/
import CFT.Quantum.NeckZeroModeHeadline

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real Set CFT.FrameDirac CFT.LorentzDirac CFT.TwistDirac
open CFT.MonopoleDirac hiding sgn
open CFT.S3Op (sgn)

/-- 2 次元の場 a^{−1/2}(u, v)（定義） -/
noncomputable def fS (a : ℝ → ℝ) (u v : ℝ → ℝ → ℂ) (y : ℝ × ℝ) : Fin 2 → ℂ :=
  fun i => (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * (![u y.1 y.2, v y.1 y.2] : Fin 2 → ℂ) i

/-- 補題（中）：2 変数関数の偏微分 -/
theorem partial_eq {u : ℝ → ℝ → ℂ} {y : ℝ × ℝ} (h : DifferentiableAt ℝ (fun z : ℝ × ℝ => u z.1 z.2) y) :
    fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) y (1, 0) = deriv (fun τ => u τ y.2) y.1 ∧
      fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) y (0, 1) = deriv (u y.1) y.2 := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ, y.2)) ((1 : ℝ), (0 : ℝ)) y.1 := (hasDerivAt_id' y.1).prod (hasDerivAt_const y.1 y.2)
  have h2 : HasDerivAt (fun σ : ℝ => (y.1, σ)) ((0 : ℝ), (1 : ℝ)) y.2 := (hasDerivAt_const y.2 y.1).prod (hasDerivAt_id' y.2)
  have H : HasFDerivAt (fun z : ℝ × ℝ => u z.1 z.2) (fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) y) (y.1, y.2) := h.hasFDerivAt
  exact ⟨(H.comp_hasDerivAt y.1 h1).deriv.symm, (H.comp_hasDerivAt y.2 h2).deriv.symm⟩

/-- 補題（中）：場 a^{−1/2}(u, v) の微分 -/
theorem fS_deriv {a : ℝ → ℝ} {y : ℝ × ℝ} (ha : DifferentiableAt ℝ a y.2) (h0 : 0 < a y.2) {u v : ℝ → ℝ → ℂ}
    (hu : DifferentiableAt ℝ (fun z : ℝ × ℝ => u z.1 z.2) y) (hv : DifferentiableAt ℝ (fun z : ℝ × ℝ => v z.1 z.2) y) :
    DifferentiableAt ℝ (fS a u v) y ∧ ∀ (w : ℝ × ℝ) (i : Fin 2), fderiv ℝ (fS a u v) y w i
      = (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
        * (![fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) y w, fderiv ℝ (fun z : ℝ × ℝ => v z.1 z.2) y w] : Fin 2 → ℂ) i
        + ((w.2 * (-(1 / 2) * (deriv a y.2 / a y.2) * (a y.2) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ) * (![u y.1 y.2, v y.1 y.2] : Fin 2 → ℂ) i := by
  have dw : HasDerivAt (fun t => (a t) ^ (-(1 / 2) : ℝ)) (-(1 / 2) * (deriv a y.2 / a y.2) * (a y.2) ^ (-(1 / 2) : ℝ)) y.2 := by
    refine (ha.hasDerivAt.rpow_const (Or.inl h0.ne')).congr_deriv ?_
    rw [rpow_sub_one h0.ne']
    ring
  have dc : HasDerivAt (fun t => (((a t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
      ((-(1 / 2) * (deriv a y.2 / a y.2) * (a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) y.2 := dw.ofReal_comp
  have dF : HasFDerivAt (fun z : ℝ × ℝ => (((a z.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) _ y :=
    dc.hasFDerivAt.comp y (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y))
  have hc : ∀ i : Fin 2, HasFDerivAt (fun z : ℝ × ℝ => (![u z.1 z.2, v z.1 z.2] : Fin 2 → ℂ) i)
      ((![fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) y, fderiv ℝ (fun z : ℝ × ℝ => v z.1 z.2) y] : Fin 2 → ℝ × ℝ →L[ℝ] ℂ) i) y := by
    intro i
    fin_cases i
    · exact hu.hasFDerivAt
    · exact hv.hasFDerivAt
  have H := hasFDerivAt_pi.2 fun i => dF.mul (hc i)
  have H' : HasFDerivAt (fS a u v) _ y := H
  refine ⟨H'.differentiableAt, fun w i => ?_⟩
  rw [H'.fderiv]
  fin_cases i
  · show (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) y w
      + u y.1 y.2 * (w.2 • ((-(1 / 2) * (deriv a y.2 / a y.2) * (a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) = _
    rw [Complex.real_smul]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    push_cast
    ring
  · show (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * fderiv ℝ (fun z : ℝ × ℝ => v z.1 z.2) y w
      + v y.1 y.2 * (w.2 • ((-(1 / 2) * (deriv a y.2 / a y.2) * (a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) = _
    rw [Complex.real_smul]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    ring

/-- 定理（重）：a^{−1/2}(u, v) が質量のない 2 次元の Dirac 方程式（曲がった計量）をみたす ⇔ (u, v) が `Dirac2 0` をみたす -/
theorem d2_iff {a : ℝ → ℝ} {y : ℝ × ℝ} (ha : DifferentiableAt ℝ a y.2) (h0 : 0 < a y.2) {u v : ℝ → ℝ → ℂ}
    (hu : DifferentiableAt ℝ (fun z : ℝ × ℝ => u z.1 z.2) y) (hv : DifferentiableAt ℝ (fun z : ℝ × ℝ => v z.1 z.2) y) :
    d2 a (fS a u v) y = 0 ↔ Dirac2 0 u v y.1 y.2 := by
  obtain ⟨-, D⟩ := fS_deriv ha h0 hu hv
  obtain ⟨u1, u2⟩ := partial_eq hu
  obtain ⟨v1, v2⟩ := partial_eq hv
  have hA : ((a y.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hw : (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (rpow_pos_of_pos h0 _).ne'
  have e0 : d2 a (fS a u v) y 0 = Complex.I * (((a y.2 : ℝ) : ℂ)⁻¹ * (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
      * (deriv (fun τ => u τ y.2) y.1 + deriv (v y.1) y.2) := by
    show Complex.I * ((a y.2)⁻¹ • fderiv ℝ (fS a u v) y (1, 0) 0
      + ((a y.2)⁻¹ • fderiv ℝ (fS a u v) y (0, 1) 1 + (deriv a y.2 / a y.2 ^ 2 / 2) • fS a u v y 1)) = _
    rw [D, D, ← u1, ← v2]
    simp only [fS, Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    generalize (a y.2) ^ (-(1 / 2) : ℝ) = w0
    generalize deriv a y.2 = a1
    generalize a y.2 = A at hA ⊢
    push_cast
    field_simp
    ring
  have e1 : d2 a (fS a u v) y 1 = -Complex.I * (((a y.2 : ℝ) : ℂ)⁻¹ * (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
      * (deriv (fun τ => v τ y.2) y.1 + deriv (u y.1) y.2) := by
    show -Complex.I * ((a y.2)⁻¹ • fderiv ℝ (fS a u v) y (1, 0) 1
      + ((a y.2)⁻¹ • fderiv ℝ (fS a u v) y (0, 1) 0 + (deriv a y.2 / a y.2 ^ 2 / 2) • fS a u v y 0)) = _
    rw [D, D, ← v1, ← u2]
    simp only [fS, Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    generalize (a y.2) ^ (-(1 / 2) : ℝ) = w0
    generalize deriv a y.2 = a1
    generalize a y.2 = A at hA ⊢
    push_cast
    field_simp
    ring
  have hk : Complex.I * (((a y.2 : ℝ) : ℂ)⁻¹ * (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (mul_ne_zero (inv_ne_zero hA) hw)
  have hk' : -Complex.I * (((a y.2 : ℝ) : ℂ)⁻¹ * (((a y.2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (mul_ne_zero (inv_ne_zero hA) hw)
  unfold Dirac2
  rw [Complex.ofReal_zero, zero_mul, zero_mul, add_zero, sub_zero, ← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    have k0 := congrFun h 0
    have k1 := congrFun h 1
    rw [e0] at k0
    rw [e1] at k1
    exact ⟨(mul_eq_zero.1 k0).resolve_left hk, (mul_eq_zero.1 k1).resolve_left hk'⟩
  · rintro ⟨h1, h2⟩
    funext i
    fin_cases i
    · show d2 a (fS a u v) y 0 = 0
      rw [e0, h1, mul_zero]
    · show d2 a (fS a u v) y 1 = 0
      rw [e1, h2, mul_zero]

/-- 見出し XV.22（定理・重）。首 ds² = (ℓ/sin ρ)²(−dη² + dρ²) + ℓ²dΩ²、ゲージ場 A³ = cos θ dφ、二重項の質量のない Dirac 場。
    (1) 4 次元の Dirac 作用素（接続は枠から計算）は、電荷 q = ±½ の成分ごとに分かれる。
    (2) 成分ごとに S² のゼロモードの空間は 1 次元（j = |q| − ½ = 0、縮退度 2|q| = 1）、カイラリティは sign q、指数は +1 と −1。
    (3) ζ がゼロモードのとき、a^{−1/2}(u, v) ⊗ ζ が 4 次元の Dirac 方程式をみたす（ζ ≠ 0 の点で）⇔ u, v が質量のない 2 次元の
        Dirac 方程式（XV.21 の `Dirac2` の m = 0）をみたす。
    (4) 球面の向きにゼロモードだけをもつ 4 次元の場は、ただ一つの 2 次元の場 f によって f ⊗ ζ と書ける：成分ごとに 2 次元の場が一つ。
    (5) XV.21 のヘッジホッグの縮約で W = 0 としたものも、質量 0 の 2 次元の Dirac 方程式二組（u, v）、（a, b）である -/
theorem xv22_headline {l : ℝ} (hl : 0 < l) :
    (∀ (Φ : X4 → Fin 2 → V4) (x : X4), DifferentiableAt ℝ Φ x → ∀ k,
      ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gD aD Φ x k
        = ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gN4 (aQ (qk k)) (fun y => Φ y k) x) ∧
    ((∀ k, Module.finrank ℂ (zeroModes (qk k)) = 1 ∧ |qk k| - 1 / 2 = 0 ∧ 2 * |qk k| = 1 ∧
      ∀ ψ ∈ zeroModes (qk k), ∀ x, pauliL 2 (ψ x) = Real.sign (qk k) • ψ x) ∧ sIndex (qk 0) = 1 ∧ sIndex (qk 1) = -1) ∧
    (∀ k, ∀ ζ ∈ zeroModes (qk k), ∀ x : X4, x.1.2 ∈ Ioo 0 π → x.2.1 ∈ Ioo 0 π → ζ x.2 ≠ 0 → ∀ u v : ℝ → ℝ → ℂ,
      DifferentiableAt ℝ (fun z : ℝ × ℝ => u z.1 z.2) x.1 → DifferentiableAt ℝ (fun z : ℝ × ℝ => v z.1 z.2) x.1 →
      (ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gN4 (aQ (qk k))
        (tens (fS (fun ρ => l / sin ρ) u v) ζ) x = 0 ↔ Dirac2 0 u v x.1.1 x.1.2)) ∧
    (∀ k, ∀ ζ ∈ zeroModes (qk k), ζ ≠ 0 → ∀ Ψ : X4 → V4, (∀ y i, (fun z => Ψ (y, z) i) ∈ zeroModes (qk k)) →
      ∃! f : ℝ × ℝ → Fin 2 → ℂ, Ψ = tens f ζ) ∧
    ∀ (r P : ℝ → ℝ) (Ω : ℝ × (Fin 3 → ℝ) → ℝ) (u v a b : ℝ → ℝ → ℂ) (η : ℝ) (x : Fin 3 → ℝ) (r1 : ℝ), 0 < nr x →
      r (P (nr x)) ≠ 0 → HasDerivAt P (r (P (nr x)) / nr x) (nr x) → HasDerivAt r r1 (P (nr x)) →
      DifferentiableAt ℝ Ω (η, x) → 0 < Ω (η, x) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) (η, P (nr x)) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) (η, P (nr x)) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => a q.1 q.2) (η, P (nr x)) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => b q.1 q.2) (η, P (nr x)) →
        (ldirac sgn (fun a y => (Ω y)⁻¹ • stE (cf r P) a y) (fun k y => Ω y • stT (cf r P) k y) gamW (hedA P fun _ => 0)
            (fun X => Ω X ^ (-(3 / 2) : ℝ) •
              ((sph r P (u X.1) (fun ρ => -v X.1 ρ) X.2, sph r P (a X.1) (b X.1) X.2) : V2 × V2)) (η, x) = 0
          ↔ Dirac2 0 u v η (P (nr x)) ∧ Dirac2 0 a b η (P (nr x))) := by
  refine ⟨fun Φ x h k => ldirac_doublet _ l h k, neck_index, fun k ζ hζ x hρ hθ hz u v hu hv => ?_, fun k ζ hζ hz Ψ hΨ => ?_,
    fun r P Ω u v a b η x r1 hs hr0 hP hr hΩ h0 hu hv ha hb => ?_⟩
  · have sρ := sin_pos_of_mem_Ioo hρ
    have sθ := sin_pos_of_mem_Ioo hθ
    have ha : DifferentiableAt ℝ (fun ρ => l / sin ρ) x.1.2 :=
      (differentiableAt_const l).div (hasDerivAt_sin x.1.2).differentiableAt sρ.ne'
    have h0 : 0 < l / sin x.1.2 := div_pos hl sρ
    have Z : IsZeroMode (qk k) ζ := hζ
    have hc := (neck_index.1 k).2.2.2 ζ hζ x.2
    have sg : Real.sign (qk k) ≠ 0 := by
      fin_cases k
      · show Real.sign (1 / 2) ≠ 0
        rw [Real.sign_of_pos (by norm_num)]
        norm_num
      · show Real.sign (-(1 / 2)) ≠ 0
        rw [Real.sign_of_neg (by norm_num)]
        norm_num
    have key : ∀ i, ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gN4 (aQ (qk k))
        (tens (fS (fun ρ => l / sin ρ) u v) ζ) x i = d2 (fun ρ => l / sin ρ) (fS (fun ρ => l / sin ρ) u v) x.1 i • (Real.sign (qk k) • ζ x.2) := by
      intro i
      rw [ldirac_split ha h0.ne' hl.ne' sθ.ne' (fS_deriv ha h0 hu hv).1 (Z.diff x.2 hθ) i, Z.eqn x.2 hθ, smul_zero, add_zero, hc]
    rw [← d2_iff ha h0 hu hv]
    constructor
    · intro h
      funext i
      have k1 := key i
      rw [h] at k1
      exact (smul_eq_zero.1 k1.symm).resolve_right (smul_ne_zero sg hz)
    · intro h
      funext i
      rw [key i, h]
      exact zero_smul ℂ _
  · have hf := (finrank_eq_one_iff_of_nonzero' (⟨ζ, hζ⟩ : zeroModes (qk k)) (fun h => hz (congrArg Subtype.val h))).1
      (neck_index.1 k).1
    have hc : ∀ y i, ∃ c : ℂ, ∀ z, Ψ (y, z) i = c • ζ z := fun y i => by
      obtain ⟨c, hc⟩ := hf ⟨_, hΨ y i⟩
      exact ⟨c, fun z => (congrFun (congrArg Subtype.val hc) z).symm⟩
    choose f hf' using hc
    obtain ⟨z0, h0⟩ := Function.ne_iff.1 hz
    refine ⟨f, funext fun x => funext fun i => hf' x.1 i x.2, fun g hg => funext fun y => funext fun i => ?_⟩
    have h1 : Ψ (y, z0) i = g y i • ζ z0 := congrFun (congrFun hg (y, z0)) i
    rw [hf' y i z0] at h1
    exact (smul_left_injective ℂ h0 h1).symm
  · have h := spacetime_reduction (W := fun _ => 0) hs hr0 hP hr hΩ h0 hu hv ha hb
    simpa only [zero_div] using h

end CFT.NeckDirac

