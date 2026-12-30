/-
  XV.13 の部品（A）：首 r = ℓ、W = 0、P_Λ = 0 での、古典の拘束と、x によらない部分の量子の解。

  * `neck_free_momentum`：首では、P_r がどんな C³ 級の関数でも拘束 H = H_x = 0 がみたされる。P_r は拘束から決まらない。
  * `neck_wave`：x によらない部分で W を定数 0 とした方程式（`HomogeneousWave`）の、質量 m = ℓ の解は
    Ψ = B(Λ²(r − ℓ)²/(4ħ²))（Λ, r > 0）で、首 r = ℓ での値は 1、r についての微分は 0。
  範囲：W の量子の揺れは落としてある。x による部分と、帽子は含まない。
-/
import CFT.Quantum.HomogeneousWave

namespace CFT.NeckWave -- 再

open CFT.Canon CFT.FreeField CFT.HomWave CFT.XV12CanonicalMass

/-- 首の場。P_r だけ任意の関数 f（定義） -/
def neckP (l : ℝ) (f : ℝ → ℝ) : Fld := fun k x => ![1, l, 0, 0, f x, 0] k

theorem neck_free_momentum {l : ℝ} (hl : l ≠ 0) {f : ℝ → ℝ} (hf : C3 f) :
    (∀ k, C3 (neckP l f k)) ∧ ∀ x, Hd l (neckP l f) x = 0 ∧ Kd (neckP l f) x = 0 := by
  have e0 : neckP l f 0 = fun _ => 1 := rfl
  have e1 : neckP l f 1 = fun _ => l := rfl
  have e2 : neckP l f 2 = fun _ => 0 := rfl
  have e3 : neckP l f 3 = fun _ => 0 := rfl
  have e4 : neckP l f 4 = f := rfl
  have e5 : neckP l f 5 = fun _ => 0 := rfl
  constructor
  · intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact hf
    · exact contDiff_const
  · intro x
    constructor
    · unfold Hd gravHamiltonianJet matterHamiltonianJet
      rw [e0, e1, e2, e3, e4, e5]
      simp only [deriv_const', deriv_const]
      field_simp
      ring
    · unfold Kd momentumConstraintJet
      rw [e0, e1, e2, e3, e4, e5]
      simp

theorem neck_wave {l h : ℝ} (hh : h ≠ 0) :
    (∀ {L r : ℝ}, 0 < L → 0 < r →
      psi l h l 0 (Real.log L + Real.log r / 2) (r ^ 2 / 2) = bB (L ^ 2 * (r - l) ^ 2 / (4 * h ^ 2))) ∧
    (∀ L : ℝ, bB (L ^ 2 * (l - l) ^ 2 / (4 * h ^ 2)) = 1 ∧
      HasDerivAt (fun r => bB (L ^ 2 * (r - l) ^ 2 / (4 * h ^ 2))) 0 l) := by
  refine ⟨fun {L r} hL hr => ?_, fun L => ⟨by simp [bB_zero], ?_⟩⟩
  · rw [(homogeneous_headline l l 0 hh).2.1 hL hr]
    congr 2
    ring
  · have a : HasDerivAt (fun r : ℝ => L ^ 2 * (r - l) ^ 2 / (4 * h ^ 2)) 0 l := by
      have := ((((hasDerivAt_id l).sub_const l).pow 2).const_mul (L ^ 2)).div_const (4 * h ^ 2)
      refine this.congr_deriv ?_
      simp
    have b := (bB_deriv (L ^ 2 * (l - l) ^ 2 / (4 * h ^ 2))).comp l a
    rw [mul_zero] at b
    exact b

end CFT.NeckWave
