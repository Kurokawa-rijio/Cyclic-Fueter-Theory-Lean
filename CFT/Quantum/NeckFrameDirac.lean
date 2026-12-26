/-
  XV.22（1）：首の 4 次元の Dirac 作用素。

  座標 ((η, ρ), (θ, φ))、計量 a(ρ)²(−dη² + dρ²) + ℓ²(dθ² + sin²θ dφ²)（首は a = ℓ/sin ρ）。
  正規直交な枠 e₀ = a⁻¹∂_η、e₁ = a⁻¹∂_ρ、e₂ = ℓ⁻¹∂_θ、e₃ = (ℓ sin θ)⁻¹∂_φ の交換子から Levi-Civita のスピン接続を計算する：
    ω_{0 01} = −ω_{0 10} = a′/a²、ω_{3 23} = −ω_{3 32} = cot θ/ℓ、ほかは 0（`lconn_neck`）。
  Clifford の関係をみたす任意の γ について、4 次元の Dirac 作用素 `ldirac` は（`ldirac_neck`）
    γ⁰(e₀ + A₀) + γ¹(e₁ + a′/(2a²) + A₁) + γ²(e₂ + cot θ/(2ℓ) + A₂) + γ³(e₃ + A₃)。
-/
import CFT.Quantum.LorentzFrameDirac
import CFT.Quantum.S3DiracMatrices
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.FrameDirac CFT.LorentzDirac
open CFT.S3Op (sgn)

/-- 座標の空間（定義） -/
abbrev X4 := (ℝ × ℝ) × (ℝ × ℝ)

/-- 座標の基底（定義） -/
def bv : Fin 4 → X4 := ![((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]

/-- 座標の 1 形式（定義） -/
noncomputable def bf : Fin 4 → X4 →L[ℝ] ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))]

theorem bf_bv (i j : Fin 4) : bf i (bv j) = dl i j := by
  fin_cases i <;> fin_cases j <;> simp [bf, bv, dl]

/-- 枠の倍率（定義）：a⁻¹、a⁻¹、ℓ⁻¹、(ℓ sin θ)⁻¹ -/
noncomputable def gN (a : ℝ → ℝ) (l : ℝ) : Fin 4 → X4 → ℝ :=
  ![fun y => (a y.1.2)⁻¹, fun y => (a y.1.2)⁻¹, fun _ => l⁻¹, fun y => (l * sin y.2.1)⁻¹]

/-- 双対の枠の倍率（定義） -/
noncomputable def wN (a : ℝ → ℝ) (l : ℝ) : Fin 4 → X4 → ℝ :=
  ![fun y => a y.1.2, fun y => a y.1.2, fun _ => l, fun y => l * sin y.2.1]

/-- 首の枠（定義） -/
noncomputable def nE (a : ℝ → ℝ) (l : ℝ) (i : Fin 4) (y : X4) : X4 := gN a l i y • bv i

/-- 首の双対の枠（定義） -/
noncomputable def nT (a : ℝ → ℝ) (l : ℝ) (i : Fin 4) (y : X4) : X4 →L[ℝ] ℝ := wN a l i y • bf i

/-- 倍率の微分 dg_i(b_j)（定義） -/
noncomputable def dg (a1 A l θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -a1 / A ^ 2, 0, 0], ![0, -a1 / A ^ 2, 0, 0], ![0, 0, 0, 0], ![0, 0, -(l * cos θ) / (l * sin θ) ^ 2, 0]]

/-- 計算（中）：倍率の微分は実際の微分 -/
theorem gN_deriv {a : ℝ → ℝ} {a1 l : ℝ} {x : X4} (ha : HasDerivAt a a1 x.1.2) (h0 : a x.1.2 ≠ 0) (hl : l ≠ 0) (hs : sin x.2.1 ≠ 0)
    (i : Fin 4) : ∃ L : X4 →L[ℝ] ℝ, HasFDerivAt (gN a l i) L x ∧ ∀ j, L (bv j) = dg a1 (a x.1.2) l x.2.1 i j := by
  have b1 : HasFDerivAt (fun y : X4 => y.1.2) (bf 1) x := (bf 1).hasFDerivAt
  have b2 : HasFDerivAt (fun y : X4 => y.2.1) (bf 2) x := (bf 2).hasFDerivAt
  have i1 : HasDerivAt (fun t => (a t)⁻¹) (-a1 / a x.1.2 ^ 2) x.1.2 := ha.inv h0
  have i2 : HasDerivAt (fun t => (l * sin t)⁻¹) (-(l * cos x.2.1) / (l * sin x.2.1) ^ 2) x.2.1 :=
    ((hasDerivAt_sin x.2.1).const_mul l).inv (mul_ne_zero hl hs)
  have h1' := i1.comp_hasFDerivAt x b1
  have h2' := i2.comp_hasFDerivAt x b2
  have h1 : HasFDerivAt (fun y : X4 => (a y.1.2)⁻¹) ((-a1 / a x.1.2 ^ 2) • bf 1) x := h1'
  have h2 : HasFDerivAt (fun y : X4 => (l * sin y.2.1)⁻¹) ((-(l * cos x.2.1) / (l * sin x.2.1) ^ 2) • bf 2) x := h2'
  have hb : ∀ (c : ℝ) (i j : Fin 4), (c • bf i) (bv j) = c * dl i j := fun c i j => by
    rw [ContinuousLinearMap.smul_apply, bf_bv, smul_eq_mul]
  fin_cases i
  · refine ⟨_, h1, fun j => ?_⟩
    rw [hb]
    fin_cases j <;> simp [dl, dg]
  · refine ⟨_, h1, fun j => ?_⟩
    rw [hb]
    fin_cases j <;> simp [dl, dg]
  · refine ⟨0, hasFDerivAt_const _ _, fun j => ?_⟩
    fin_cases j <;> simp [dg]
  · refine ⟨_, h2, fun j => ?_⟩
    rw [hb]
    fin_cases j <;> simp [dl, dg]

/-- 計算（重）：枠の構造関数 -/
theorem strc_neck {a : ℝ → ℝ} {a1 l : ℝ} {x : X4} (ha : HasDerivAt a a1 x.1.2) (h0 : a x.1.2 ≠ 0) (hl : l ≠ 0) (hs : sin x.2.1 ≠ 0)
    (i j k : Fin 4) : strc (nE a l) (nT a l) i j k x = wN a l k x * (gN a l i x * dg a1 (a x.1.2) l x.2.1 j i * dl k j
      - gN a l j x * dg a1 (a x.1.2) l x.2.1 i j * dl k i) := by
  have hd : ∀ i j, fderiv ℝ (nE a l i) x (nE a l j x) = (gN a l j x * dg a1 (a x.1.2) l x.2.1 i j) • bv i := by
    intro i j
    obtain ⟨L, hL, hv⟩ := gN_deriv ha h0 hl hs i
    have h : HasFDerivAt (nE a l i) (L.smulRight (bv i)) x := hL.smul_const (bv i)
    rw [h.fderiv, ContinuousLinearMap.smulRight_apply]
    congr 1
    show L (gN a l j x • bv j) = _
    rw [L.map_smul, hv, smul_eq_mul]
  unfold strc bracket
  rw [hd, hd]
  show wN a l k x • bf k _ = _
  rw [map_sub, map_smul, map_smul, bf_bv, bf_bv]
  simp only [smul_eq_mul]

/-- 接続の表（定義） -/
noncomputable def cT (h c : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, h, 0, 0], ![-h, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], fun _ _ => 0, fun _ _ => 0,
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, c], ![0, 0, -c, 0]]]

/-- 計算（重）：首の枠のスピン接続 -/
theorem lconn_neck {a : ℝ → ℝ} {a1 l : ℝ} {x : X4} (ha : HasDerivAt a a1 x.1.2) (h0 : a x.1.2 ≠ 0) (hl : l ≠ 0) (hs : sin x.2.1 ≠ 0)
    (i j k : Fin 4) : lconn sgn (nE a l) (nT a l) i j k x = cT (a1 / a x.1.2 ^ 2) (cos x.2.1 / (l * sin x.2.1)) i j k := by
  have s0 : sgn 0 = -1 := rfl
  have s1 : sgn 1 = 1 := rfl
  have s2 : sgn 2 = 1 := rfl
  have s3 : sgn 3 = 1 := rfl
  unfold lconn
  rw [strc_neck ha h0 hl hs, strc_neck ha h0 hl hs, strc_neck ha h0 hl hs]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cT, wN, gN, dg, dl, s0, s1, s2, s3] <;> (try field_simp) <;> (try ring_nf)

end CFT.NeckDirac

