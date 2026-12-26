import CFT.Quantum.NeckStressFields
import CFT.Quantum.CapStressHeadline
import CFT.Quantum.BetaNeckEllipsoidClassification
import CFT.Quantum.NeckQuantumStress

/-!
# V.7-N：首の上の量子応力と反作用（組立て）

共形結合のスカラー場 n_S 個、質量 0 の Dirac 場 n_D 個、背景の SU(2) に結合しない自由なゲージ場 n_V 本。α = n_S + 11n_D + 62n_V。
A はモードの和から、B は跡から（B = (跡 − 2A)/2、定義）。首 AdS₂(ℓ) × S²(ℓ) の不変な真空で T^μ_ν = ħα/(2880π²ℓ⁴)δ^μ_ν：負の宇宙定数 Λ = −8πG T と同じ働きをする。
反作用は ħ の 1 次だけ（T は元の首 ℓ での値。r ≠ L では共形平坦でなくなり T の形も変わるので、√(1+4ε) の ε² 以上に意味はない。
1 次の形は `first_order`：r = ℓ(1 − ε/2 + …)、L = ℓ(1 − 3ε/2 + …)）：AdS₂(L) × S²(r)、W = 0 の Einstein 方程式。
-/

open Real Filter Topology

namespace CFT.NeckQuantumHeadline

open CFT.NeckStress CFT.CapStress

/-- 量子応力 T = ħα/(2880π²ℓ⁴)（定義） -/
noncomputable def Tq (hb l : ℝ) (nS nD nV : ℕ) : ℝ := hb * al nS nD nV / (2880 * π ^ 2 * l ^ 4)

/-- AdS₂ の成分 A の和（σ、m を残したもの、定義） -/
noncomputable def Atot (hb l : ℝ) (nS nD nV : ℕ) (σ m : ℝ) : ℝ := hb / (16 * π ^ 2 * l ^ 4) * (nS * aS σ m + nD * aD σ m + nV * aV σ m)
/-- 跡 2A + 2B の和（定義） -/
noncomputable def Ttot (hb l : ℝ) (nS nD nV : ℕ) (σ m : ℝ) : ℝ := hb / (16 * π ^ 2 * l ^ 4) * (nS * tS σ m + nD * tD σ m + nV * tV σ m)
/-- S² の成分 B = (跡 − 2A)/2（定義） -/
noncomputable def Btot (hb l : ℝ) (nS nD nV : ℕ) (σ m : ℝ) : ℝ := (Ttot hb l nS nD nV σ m - 2 * Atot hb l nS nD nV σ m) / 2

/-- 定理（重・主）：A も B も T = ħα/(2880π²ℓ⁴) に収束する（m → +0、σ → +0 の順） -/
theorem neck_stress (hb : ℝ) {l : ℝ} (hl : l ≠ 0) (nS nD nV : ℕ) :
    (∃ R : ℝ → ℝ, (∀ σ, 0 < σ → Tendsto (Atot hb l nS nD nV σ) (𝓝[>] 0) (𝓝 (R σ))) ∧ Tendsto R (𝓝[>] 0) (𝓝 (Tq hb l nS nD nV))) ∧
    (∃ R : ℝ → ℝ, (∀ σ, 0 < σ → Tendsto (Btot hb l nS nD nV σ) (𝓝[>] 0) (𝓝 (R σ))) ∧ Tendsto R (𝓝[>] 0) (𝓝 (Tq hb l nS nD nV))) ∧
    ∀ σ, 0 < σ → Tendsto (Ttot hb l nS nD nV σ) (𝓝[>] 0) (𝓝 (4 * Tq hb l nS nD nV)) := by
  obtain ⟨⟨⟨RS, s1, s2⟩, s3⟩, ⟨⟨RD, d1, d2⟩, d3⟩, ⟨⟨RV, v1, v2⟩, v3⟩⟩ := three_fields
  have hp := pi_ne_zero
  have eT : hb / (16 * π ^ 2 * l ^ 4) * (nS * (1 / 180) + nD * (11 / 180) + nV * (62 / 180)) = Tq hb l nS nD nV := by
    unfold Tq al; field_simp; ring
  have a1 : ∀ σ, 0 < σ → Tendsto (Atot hb l nS nD nV σ) (𝓝[>] 0) (𝓝 (hb / (16 * π ^ 2 * l ^ 4) * (nS * RS σ + nD * RD σ + nV * RV σ))) := fun σ h =>
    ((((s1 σ h).const_mul _).add ((d1 σ h).const_mul _)).add ((v1 σ h).const_mul _)).const_mul _
  have a2 : Tendsto (fun σ => hb / (16 * π ^ 2 * l ^ 4) * (nS * RS σ + nD * RD σ + nV * RV σ)) (𝓝[>] 0) (𝓝 (Tq hb l nS nD nV)) := by
    rw [← eT]; exact ((((s2).const_mul _).add ((d2).const_mul _)).add ((v2).const_mul _)).const_mul _
  have t1 : ∀ σ, 0 < σ → Tendsto (Ttot hb l nS nD nV σ) (𝓝[>] 0) (𝓝 (4 * Tq hb l nS nD nV)) := fun σ h => by
    have := ((((s3 σ h).const_mul (nS : ℝ)).add ((d3 σ h).const_mul (nD : ℝ))).add ((v3 σ h).const_mul (nV : ℝ))).const_mul (hb / (16 * π ^ 2 * l ^ 4))
    convert this using 2
    rw [← eT]; ring
  refine ⟨⟨_, a1, a2⟩, ⟨_, fun σ h => ((t1 σ h).sub ((a1 σ h).const_mul 2)).div_const 2, ?_⟩, t1⟩
  have := ((tendsto_const_nhds (x := 4 * Tq hb l nS nD nV)).sub (a2.const_mul 2)).div_const 2
  convert this using 2
  ring

section curv
open CFT.S4
variable {S : Type*} [Field S] [CharZero S] (d : Fin 4 → Derivation ℤ S S)

set_option maxHeartbeats 0 in
/-- 定理（中・主）：AdS₂(1/k) × S²(r) の Ricci の混合成分（計量 −N²dt² + dx² + r²dΩ²、N″ = k²N）は (−k², −k², 1/r², 1/r²)。
    だから Einstein テンソルの混合成分は (−1/r², −1/r², k², k²) -/
theorem neck_einstein2 (N r k s c : S) (H : SphD d N 1 r s c) (hN0 : d 0 N = 0) (hNxx : d 1 (d 1 N) = N * k ^ 2) (hr0 : d 0 r = 0) (hr1 : d 1 r = 0) :
    (-(N⁻¹ ^ 2) * Ric d (GD d N 1 r s c) 0 0 = -(k ^ 2) ∧ (1 : S)⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 1 1 = -(k ^ 2) ∧
      r⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 2 2 = r⁻¹ ^ 2 ∧ r⁻¹ ^ 2 * s⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 3 3 = r⁻¹ ^ 2) ∧
    (let Rs := -(N⁻¹ ^ 2) * Ric d (GD d N 1 r s c) 0 0 + (1 : S)⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 1 1 + r⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 2 2
        + r⁻¹ ^ 2 * s⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 3 3;
      -(N⁻¹ ^ 2) * Ric d (GD d N 1 r s c) 0 0 - Rs / 2 = -(r⁻¹ ^ 2) ∧ (1 : S)⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 1 1 - Rs / 2 = -(r⁻¹ ^ 2) ∧
      r⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 2 2 - Rs / 2 = k ^ 2 ∧ r⁻¹ ^ 2 * s⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 3 3 - Rs / 2 = k ^ 2) := by
  have hN := H.hN
  have hs := H.hs
  have hl := H.hR
  have d1 : ∀ i, d i (1 : S) = 0 := fun i => (d i).map_one_eq_zero
  have h : -(N⁻¹ ^ 2) * Ric d (GD d N 1 r s c) 0 0 = -(k ^ 2) ∧ (1 : S)⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 1 1 = -(k ^ 2) ∧
      r⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 2 2 = r⁻¹ ^ 2 ∧ r⁻¹ ^ 2 * s⁻¹ ^ 2 * Ric d (GD d N 1 r s c) 3 3 = r⁻¹ ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ricD_00 d N 1 r s c H]
      simp [d1, hN0, hNxx, hr0, hr1]
      try field_simp
      try ring
    · rw [ricD_11 d N 1 r s c H]
      simp [d1, hN0, hNxx, hr0, hr1]
      try field_simp
      try ring
    · rw [ricD_22 d N 1 r s c H]
      simp [d1, hN0, hNxx, hr0, hr1]
    · rw [ricD_33 d N 1 r s c H]
      simp [d1, hN0, hNxx, hr0, hr1]
      try field_simp
      try ring
  refine ⟨h, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := h
  intro Rs
  have e : Rs = -(k ^ 2) + -(k ^ 2) + r⁻¹ ^ 2 + r⁻¹ ^ 2 := by simp only [Rs]; rw [h0, h1, h2, h3]
  rw [e, h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end curv

/-- 反作用の大きさ ε = 8πG T ℓ²（定義）= ħGα/(360πℓ²) -/
noncomputable def eps (hb G l : ℝ) (nS nD nV : ℕ) : ℝ := 8 * π * G * Tq hb l nS nD nV * l ^ 2

/-- V.7-N（定理・重）：首の反作用。
    AdS₂(L) × S²(r)、W = 0 の Einstein 方程式 G^μ_ν = 8πG(T_YM + T)^μ_ν の独立な 2 成分は、
      tt（= xx）：−1/r² = 8πG(−ρ + T)、θθ（= φφ）：1/L² = 8πG(ρ + T)、ρ = 1/(2g²r⁴)、ℓ² = 4πG/g²。
    (1) T は宇宙定数 Λ = −8πG T < 0 と同じ働きをする。ε = ħGα/(360πℓ²) > 0。
    (2) 解はただ一つ：1/r² = (1 + √(1+4ε))/(2ℓ²)、1/L² = 1/r² + 2ε/ℓ²。
    (3) S² の半径は縮み（r < ℓ）、AdS₂ の半径はもっと縮む（L < r）。だから R = 2/r² − 2/L² = −4ε/ℓ² = 4Λ < 0。
    (4) 場がなければ（T = 0）r = L = ℓ -/
theorem v7n_backreaction (hb G g l : ℝ) (nS nD nV : ℕ) (hhb : 0 < hb) (hG : 0 < G) (hg : g ≠ 0) (hl : 0 < l) (hlg : l ^ 2 = 4 * π * G / g ^ 2)
    (hn : 0 < nS + nD + nV) :
    (0 < eps hb G l nS nD nV ∧ eps hb G l nS nD nV = hb * G * al nS nD nV / (360 * π * l ^ 2) ∧ -(8 * π * G * Tq hb l nS nD nV) < 0) ∧
    ∀ r L : ℝ, 0 < r → 0 < L →
      ((-(1 / r ^ 2) = 8 * π * G * (-(1 / (2 * g ^ 2 * r ^ 4)) + Tq hb l nS nD nV) ∧ 1 / L ^ 2 = 8 * π * G * (1 / (2 * g ^ 2 * r ^ 4) + Tq hb l nS nD nV))
        ↔ (1 / r ^ 2 = (1 + √(1 + 4 * eps hb G l nS nD nV)) / (2 * l ^ 2) ∧ 1 / L ^ 2 = 1 / r ^ 2 + 2 * eps hb G l nS nD nV / l ^ 2)) ∧
      ((-(1 / r ^ 2) = 8 * π * G * (-(1 / (2 * g ^ 2 * r ^ 4)) + Tq hb l nS nD nV) ∧ 1 / L ^ 2 = 8 * π * G * (1 / (2 * g ^ 2 * r ^ 4) + Tq hb l nS nD nV))
        → r < l ∧ L < r ∧ 2 / r ^ 2 - 2 / L ^ 2 = 4 * -(8 * π * G * Tq hb l nS nD nV)) := by
  have hp := pi_pos
  have hal : 0 < al nS nD nV := by
    unfold al
    have h1 : (1 : ℝ) ≤ (nS : ℝ) + nD + nV := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ nD := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ nV := Nat.cast_nonneg _
    linarith
  have hT : 0 < Tq hb l nS nD nV := by unfold Tq; positivity
  have he : 0 < eps hb G l nS nD nV := by unfold eps; positivity
  have hee : 8 * π * G * Tq hb l nS nD nV = eps hb G l nS nD nV / l ^ 2 := by unfold eps; field_simp
  refine ⟨⟨he, ?_, by have : 0 < 8 * π * G * Tq hb l nS nD nV := by positivity
                      linarith⟩, fun r L hr hL => ?_⟩
  · unfold eps Tq; field_simp; ring
  set ε := eps hb G l nS nD nV with hε
  have hk : ∀ x : ℝ, 8 * π * G * (1 / (2 * g ^ 2 * x)) = l ^ 2 * (1 / x) := fun x => by rw [hlg]; field_simp; ring
  have hx : 0 < 1 / r ^ 2 := by positivity
  have h4 : 1 / r ^ 4 = (1 / r ^ 2) ^ 2 := by rw [div_pow, one_pow]; congr 1; ring
  have eq1 : (-(1 / r ^ 2) = 8 * π * G * (-(1 / (2 * g ^ 2 * r ^ 4)) + Tq hb l nS nD nV)) ↔ l ^ 2 * (1 / r ^ 2) ^ 2 - 1 / r ^ 2 - ε / l ^ 2 = 0 := by
    rw [mul_add, mul_neg, hk, h4, hee]; constructor <;> intro h <;> linarith
  have eq2 : (1 / L ^ 2 = 8 * π * G * (1 / (2 * g ^ 2 * r ^ 4) + Tq hb l nS nD nV)) ↔ 1 / L ^ 2 = l ^ 2 * (1 / r ^ 2) ^ 2 + ε / l ^ 2 := by
    rw [mul_add, hk, h4, hee]
  rw [eq1, eq2]
  have sol := CFT.NeckQuantum.neck_backreaction l ε hl.ne' he.le
  dsimp only at sol
  have hl2 : 0 < l ^ 2 := by positivity
  have iff1 : l ^ 2 * (1 / r ^ 2) ^ 2 - 1 / r ^ 2 - ε / l ^ 2 = 0 ↔ 1 / r ^ 2 = (1 + √(1 + 4 * ε)) / (2 * l ^ 2) := by
    constructor
    · intro h
      exact CFT.BetaNeckEllipsoidClassification.neck_backreaction_positive_unique l ε _ _ hl.ne' he hx (by positivity) h sol.1
    · intro h; rw [h]; exact sol.1
  constructor
  · rw [iff1]
    constructor
    · rintro ⟨a, b⟩
      refine ⟨a, ?_⟩
      have := iff1.mpr a
      rw [b]
      have e : 2 * ε / l ^ 2 = 2 * (ε / l ^ 2) := by ring
      linarith
    · rintro ⟨a, b⟩
      refine ⟨a, ?_⟩
      have := iff1.mpr a
      rw [b]
      have e : 2 * ε / l ^ 2 = 2 * (ε / l ^ 2) := by ring
      linarith
  · rintro ⟨a, b⟩
    have h1 := (CFT.BetaNeckEllipsoidClassification.neck_backreaction_sign l ε (1 / r ^ 2) (1 / L ^ 2) hl.ne' hx a b.symm).1 he
    refine ⟨?_, ?_, ?_⟩
    · have := h1.2.2
      rw [one_div_one_div] at this
      exact lt_of_pow_lt_pow_left₀ 2 hl.le this
    · have := h1.2.1
      have h5 : L ^ 2 < r ^ 2 := (one_div_lt_one_div (by positivity) (by positivity)).mp this
      exact lt_of_pow_lt_pow_left₀ 2 hr.le h5
    · rw [hee]
      have e1 : 2 / r ^ 2 = 2 * (1 / r ^ 2) := by ring
      have e2 : 2 / L ^ 2 = 2 * (1 / L ^ 2) := by ring
      rw [e1, e2, b]
      linarith

/-- 定理（中・主）：ħ の 1 次の形。`v7n_backreaction` の解 r(ε)、L(ε) は ε = 0 で r = L = ℓ、dr/dε = −ℓ/2、dL/dε = −3ℓ/2 -/
theorem first_order {l : ℝ} (hl : 0 < l) :
    (∀ r ε : ℝ, 0 < r → 0 ≤ ε → 1 / r ^ 2 = (1 + √(1 + 4 * ε)) / (2 * l ^ 2) → r = l * √(2 / (1 + √(1 + 4 * ε)))) ∧
    (∀ r L ε : ℝ, 0 < L → 0 ≤ ε → 1 / r ^ 2 = (1 + √(1 + 4 * ε)) / (2 * l ^ 2) → 1 / L ^ 2 = 1 / r ^ 2 + 2 * ε / l ^ 2 →
      L = l * √(2 / (1 + √(1 + 4 * ε) + 4 * ε))) ∧
    HasDerivAt (fun ε : ℝ => l * √(2 / (1 + √(1 + 4 * ε)))) (-(l / 2)) 0 ∧
    HasDerivAt (fun ε : ℝ => l * √(2 / (1 + √(1 + 4 * ε) + 4 * ε))) (-(3 * l / 2)) 0 := by
  have aux : ∀ y X : ℝ, 0 < y → 0 < X → 1 / y ^ 2 = X / (2 * l ^ 2) → y = l * √(2 / X) := fun y X hy hX h => by
    have h1 : y ^ 2 = l ^ 2 * (2 / X) := by
      have := hy.ne'; have := hX.ne'; have := hl.ne'
      field_simp at h ⊢
      linarith
    rw [← Real.sqrt_sq hy.le, h1, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  have d1 : HasDerivAt (fun ε : ℝ => 1 + √(1 + 4 * ε)) 2 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 4).const_add 1).sqrt (by norm_num)
    exact (this.const_add 1).congr_deriv (by norm_num)
  have key : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' 0 → f 0 = 2 → HasDerivAt (fun ε => l * √(2 / f ε)) (-(l * f' / 4)) 0 := fun f f' hf h0 => by
    have h2 : f 0 ≠ 0 := by rw [h0]; norm_num
    have := (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hf h2).sqrt (by simp only [Pi.div_apply]; rw [h0]; norm_num)).const_mul l
    refine this.congr_deriv ?_
    simp only [Pi.div_apply]
    rw [h0]
    norm_num
    ring
  refine ⟨fun r ε hr he h => aux r _ hr (by positivity) h, fun r L ε hL he h h' => aux L _ hL (by positivity) ?_, ?_, ?_⟩
  · rw [h', h]
    have := hl.ne'
    field_simp
    ring
  · exact (key _ 2 d1 (by norm_num)).congr_deriv (by ring)
  · have d2 : HasDerivAt (fun ε : ℝ => 1 + √(1 + 4 * ε) + 4 * ε) 6 0 :=
      (d1.add ((hasDerivAt_id (0 : ℝ)).const_mul 4)).congr_deriv (by norm_num)
    exact (key _ 6 d2 (by norm_num)).congr_deriv (by ring)

end CFT.NeckQuantumHeadline
