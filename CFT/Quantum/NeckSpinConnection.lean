/-
  鍵 K1（XII.4）：首は「回転（S²）× ブースト（AdS₂）」。

  首の計量 −dt² + cos²(t/ℓ)dz² + ℓ²(dθ² + sin²θ dφ²) の四脚 E = diag(1, cos(t/ℓ), ℓ, ℓ sin θ) について、
  * 計量と両立し、ねじれのない接続（Levi-Civita のスピン接続）を、四脚の実際の微分から解く。
    解はただ一つで、0 でない成分は
      ω^1_0 = ω^0_1 = −(1/ℓ) sin(t/ℓ) dz（ブースト、AdS₂ の向き）、 ω^3_2 = −ω^2_3 = cos θ dφ（回転、S² の向き）
    だけ（`neck_lc_iff`）。接続は so(1,1) ⊕ so(2) に値をとる。
  * 回転の部分は、首の Yang–Mills 場（W = 0、A³ = cos θ dφ、単極子）と同じ 1 形式。
  * ブーストの部分は外曲率 K_ij = ½∂_t h_ij で、K^z_z = −tan(t/ℓ)/ℓ だけ。ω^1_0z = K^z_z E^1_z。
  * 空間の計量 h の曲率（3 次元の Ricci テンソルから計算）は ³R = 2/ℓ²、K² − K_ij K^ij = 0 なので、
    ハミルトン拘束 ³R + K² − K_ij K^ij = 16πGρ ⇔ ³R = 16πGρ ⇔ ℓ² = 4πG/g²。
  比 K/Γ を位相 t/ℓ と読むのは解釈で、ここには含めない（台帳の見出しのとおり）。
-/
import CFT.Quantum.ReducedActionFourDim

namespace CFT.NeckSpin

open Real CFT.DiagonalMetricCurvature CFT.YMAnsatz CFT.ReducedAction

/-! ### 四脚と、ねじれのない接続 -/

/-- 首の四脚の対角成分 E^A_A（定義）。座標は (t, z, θ, φ) -/
noncomputable def neckDiag (l t θ : ℝ) : Fin 4 → ℝ :=
  ![1, cos (t / l), l, l * sin θ]

/-- 首の四脚 E^A_μ（定義） -/
noncomputable def neckE (l t θ : ℝ) (A μ : Fin 4) : ℝ := if A = μ then neckDiag l t θ A else 0

/-- 四脚の実際の偏微分 ∂_ν E^A_μ（定義）。四脚は z, φ によらない -/
noncomputable def dNeckE (l t θ : ℝ) (ν A μ : Fin 4) : ℝ :=
  (![deriv (fun s => neckE l s θ A μ) t, deriv (fun _ : ℝ => neckE l t θ A μ) 0,
    deriv (fun s => neckE l t s A μ) θ, deriv (fun _ : ℝ => neckE l t θ A μ) 0] : Fin 4 → ℝ) ν

/-- 平らな計量 η = diag(−1, 1, 1, 1)（定義） -/
def eta : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- ω^A_Bμ が四脚 E の Levi-Civita のスピン接続であること（定義）：
    計量との両立 η_A ω^A_B + η_B ω^B_A = 0 と、ねじれ dE^A + ω^A_B ∧ E^B = 0 -/
def IsLeviCivita (dE : Fin 4 → Fin 4 → Fin 4 → ℝ) (E : Fin 4 → Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ A B μ, eta A * ω A B μ + eta B * ω B A μ = 0) ∧
  ∀ A μ ν, dE μ A ν - dE ν A μ + ∑ B, (ω A B μ * E B ν - ω A B ν * E B μ) = 0

/-- 補題（軽）：はじめの 2 添字で反対称、あとの 2 添字で対称な量は 0 -/
theorem antisymm_symm_zero {S : Fin 4 → Fin 4 → Fin 4 → ℝ} (h1 : ∀ a b c, S a b c = -S b a c)
    (h2 : ∀ a b c, S a b c = S a c b) (a b c : Fin 4) : S a b c = 0 := by
  have e : S a b c = -S a b c := by
    calc S a b c = -S b a c := h1 a b c
      _ = -S b c a := by rw [h2 b a c]
      _ = S c b a := by rw [h1 b c a, neg_neg]
      _ = S c a b := h2 c b a
      _ = -S a c b := h1 c a b
      _ = -S a b c := by rw [h2 a c b]
  linarith

/-- 定理（中）：対角の四脚（成分は 0 でない）のねじれのない接続はただ一つ。仮定：e_A ≠ 0 -/
theorem lc_unique {dE : Fin 4 → Fin 4 → Fin 4 → ℝ} {e : Fin 4 → ℝ} (he : ∀ A, e A ≠ 0)
    {ω ω' : Fin 4 → Fin 4 → Fin 4 → ℝ} (h : IsLeviCivita dE (fun A μ => if A = μ then e A else 0) ω)
    (h' : IsLeviCivita dE (fun A μ => if A = μ then e A else 0) ω') : ω = ω' := by
  have heta : ∀ A, eta A ≠ 0 := by
    intro A
    fin_cases A
    · show (-1 : ℝ) ≠ 0
      norm_num
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  have hs : ∀ (w : Fin 4 → Fin 4 → Fin 4 → ℝ) (A μ ν : Fin 4),
      ∑ B, (w A B μ * (if B = ν then e B else 0) - w A B ν * (if B = μ then e B else 0))
        = w A ν μ * e ν - w A μ ν * e μ := by
    intro w A μ ν
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single ν]
      · rw [if_pos rfl]
      · intro B _ hB
        rw [if_neg hB, mul_zero]
      · intro hn
        exact absurd (Finset.mem_univ ν) hn
    · rw [Finset.sum_eq_single μ]
      · rw [if_pos rfl]
      · intro B _ hB
        rw [if_neg hB, mul_zero]
      · intro hn
        exact absurd (Finset.mem_univ μ) hn
  have key := antisymm_symm_zero (S := fun a b c => eta a * (ω a b c - ω' a b c) * (e a * e b * e c) * (e c)⁻¹)
    (by
      intro a b c
      have k1 := h.1 a b c
      have k2 := h'.1 a b c
      show eta a * (ω a b c - ω' a b c) * (e a * e b * e c) * (e c)⁻¹
        = -(eta b * (ω b a c - ω' b a c) * (e b * e a * e c) * (e c)⁻¹)
      linear_combination (e a * e b * e c * (e c)⁻¹) * k1 - (e a * e b * e c * (e c)⁻¹) * k2)
    (by
      intro a b c
      have k1 := h.2 a c b
      have k2 := h'.2 a c b
      rw [hs] at k1 k2
      have ib := mul_inv_cancel₀ (he b)
      have ic := mul_inv_cancel₀ (he c)
      show eta a * (ω a b c - ω' a b c) * (e a * e b * e c) * (e c)⁻¹
        = eta a * (ω a c b - ω' a c b) * (e a * e c * e b) * (e b)⁻¹
      linear_combination (eta a * e a) * k1 - (eta a * e a) * k2
        + (eta a * (ω a b c - ω' a b c) * e a * e b) * ic - (eta a * (ω a c b - ω' a c b) * e a * e c) * ib)
  funext a b c
  have k := key a b c
  have hne : eta a * (e a * e b * e c) * (e c)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (heta a) (mul_ne_zero (mul_ne_zero (he a) (he b)) (he c))) (inv_ne_zero (he c))
  have k3 : (eta a * (e a * e b * e c) * (e c)⁻¹) * (ω a b c - ω' a b c) = 0 := by linear_combination k
  exact sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_left hne)

/-! ### 首のスピン接続 -/

/-- 四脚の微分の表（定義）：∂_ν E^A_A -/
noncomputable def dDiag (l t θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -sin (t / l) * (1 / l), 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, l * cos θ],
    ![0, 0, 0, 0]]

/-- 計算（軽）：四脚の偏微分は表の値（実際の微分） -/
theorem dNeckE_eq (l t θ : ℝ) (ν A μ : Fin 4) :
    dNeckE l t θ ν A μ = if A = μ then dDiag l t θ ν A else 0 := by
  have hc : HasDerivAt (fun s : ℝ => cos (s / l)) (-sin (t / l) * (1 / l)) t :=
    ((hasDerivAt_id' t).div_const l).cos
  have ht : ∀ A, HasDerivAt (fun s => neckDiag l s θ A) (dDiag l t θ 0 A) t := by
    intro A
    fin_cases A
    · show HasDerivAt (fun s : ℝ => 1) (0) t
      exact hasDerivAt_const t _
    · show HasDerivAt (fun s : ℝ => cos (s / l)) (-sin (t / l) * (1 / l)) t
      exact hc
    · show HasDerivAt (fun s : ℝ => l) (0) t
      exact hasDerivAt_const t _
    · show HasDerivAt (fun s : ℝ => l * sin θ) (0) t
      exact hasDerivAt_const t _
  have hh : ∀ A, HasDerivAt (fun s => neckDiag l t s A) (dDiag l t θ 2 A) θ := by
    intro A
    fin_cases A
    · show HasDerivAt (fun s : ℝ => 1) (0) θ
      exact hasDerivAt_const θ _
    · show HasDerivAt (fun s : ℝ => cos (t / l)) (0) θ
      exact hasDerivAt_const θ _
    · show HasDerivAt (fun s : ℝ => l) (0) θ
      exact hasDerivAt_const θ _
    · show HasDerivAt (fun s : ℝ => l * sin s) (l * cos θ) θ
      exact (Real.hasDerivAt_sin θ).const_mul l
  have z : ∀ c x : ℝ, deriv (fun _ : ℝ => c) x = 0 := fun c x => deriv_const x c
  by_cases hA : A = μ
  · subst hA
    rw [if_pos rfl]
    have e0 : ∀ s u : ℝ, neckE l s u A A = neckDiag l s u A := fun s u => if_pos rfl
    unfold dNeckE
    simp only [e0]
    have z1 : dDiag l t θ 1 A = 0 := by fin_cases A <;> rfl
    have z3 : dDiag l t θ 3 A = 0 := by fin_cases A <;> rfl
    fin_cases ν
    · exact (ht A).deriv
    · exact (z _ _).trans z1.symm
    · exact (hh A).deriv
    · exact (z _ _).trans z3.symm
  · rw [if_neg hA]
    have e0 : ∀ s u : ℝ, neckE l s u A μ = 0 := fun s u => if_neg hA
    unfold dNeckE
    simp only [e0]
    fin_cases ν
    · exact z _ _
    · exact z _ _
    · exact z _ _
    · exact z _ _

/-- 首のスピン接続 ω^A_Bμ の表（定義）。0 でないのは ω^0_1z = ω^1_0z = −(1/ℓ) sin(t/ℓ)（ブースト）と
    ω^3_2φ = −ω^2_3φ = cos θ（回転）だけ -/
noncomputable def neckOm (l t θ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0],
      ![0, -sin (t / l) * (1 / l), 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, -sin (t / l) * (1 / l), 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, -cos θ]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, cos θ],
      ![0, 0, 0, 0]]]

set_option maxHeartbeats 800000 in
/-- 計算（中）：`neckOm` は計量と両立し、ねじれがない。仮定なし -/
theorem neckOm_lc (l t θ : ℝ) : IsLeviCivita (dNeckE l t θ) (neckE l t θ) (neckOm l t θ) := by
  constructor
  · intro A B μ
    fin_cases A <;> fin_cases B <;> fin_cases μ
    · show (-1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * (-sin (t / l) * (1 / l)) + (1) * (-sin (t / l) * (1 / l)) = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (-1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * (-sin (t / l) * (1 / l)) + (-1) * (-sin (t / l) * (1 / l)) = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * (-cos θ) + (1) * (cos θ) = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (-1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * (cos θ) + (1) * (-cos θ) = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
    · show (1 : ℝ) * 0 + (1) * 0 = 0
      ring1
  · intro A μ ν
    rw [dNeckE_eq, dNeckE_eq, Fin.sum_univ_four]
    fin_cases A <;> fin_cases μ <;> fin_cases ν
    · show 0 - 0 + ((0 * (1) - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * (cos (t / l)) - (-sin (t / l) * (1 / l)) * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + ((-sin (t / l) * (1 / l)) * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + ((-sin (t / l) * (1 / l)) * (cos (t / l)) - (-sin (t / l) * (1 / l)) * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + ((-sin (t / l) * (1 / l)) * 0 - 0 * (cos (t / l))) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + ((-sin (t / l) * (1 / l)) * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - (-sin (t / l) * (1 / l)) * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - (-sin (t / l) * (1 / l)) * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show (-sin (t / l) * (1 / l)) - 0 + ((0 * 0 - (-sin (t / l) * (1 / l)) * (1)) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - (-sin (t / l) * (1 / l)) + (((-sin (t / l) * (1 / l)) * (1) - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + (((-sin (t / l) * (1 / l)) * 0 - (-sin (t / l) * (1 / l)) * 0) + (0 * (cos (t / l)) - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + (((-sin (t / l) * (1 / l)) * 0 - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + (((-sin (t / l) * (1 / l)) * 0 - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - (-sin (t / l) * (1 / l)) * 0) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - (-sin (t / l) * (1 / l)) * 0) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - (-cos θ) * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * (l * sin θ) - (-cos θ) * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * (l * sin θ) - (-cos θ) * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + ((-cos θ) * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * 0) + ((-cos θ) * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + ((-cos θ) * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + ((-cos θ) * (l * sin θ) - (-cos θ) * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * (1)) + (0 * 0 - 0 * 0) + (0 * 0 - (cos θ) * 0) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - 0 * (cos (t / l))) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * (l) - 0 * 0) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * (cos (t / l))) + (0 * 0 - (cos θ) * 0) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - 0 * 0) + (0 * 0 - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (l) - 0 * (l)) + (0 * 0 - 0 * 0)) = 0
      ring1
    · show (l * cos θ) - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - (cos θ) * (l)) + (0 * (l * sin θ) - 0 * 0)) = 0
      ring1
    · show 0 - 0 + ((0 * (1) - 0 * 0) + (0 * 0 - 0 * 0) + ((cos θ) * 0 - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * (cos (t / l)) - 0 * 0) + ((cos θ) * 0 - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - (l * cos θ) + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + ((cos θ) * (l) - 0 * 0) + (0 * 0 - 0 * (l * sin θ))) = 0
      ring1
    · show 0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + ((cos θ) * 0 - (cos θ) * 0) + (0 * (l * sin θ) - 0 * (l * sin θ))) = 0
      ring1

/-- 定理（重）：首の Levi-Civita のスピン接続はただ一つで、`neckOm` に等しい。
    仮定：ℓ ≠ 0、cos(t/ℓ) ≠ 0、sin θ ≠ 0 -/
theorem neck_lc_iff (l t θ : ℝ) (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hs : sin θ ≠ 0)
    (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) : IsLeviCivita (dNeckE l t θ) (neckE l t θ) ω ↔ ω = neckOm l t θ := by
  have he : ∀ A, neckDiag l t θ A ≠ 0 := by
    intro A
    fin_cases A
    · exact one_ne_zero
    · exact hc
    · exact hl
    · exact mul_ne_zero hl hs
  constructor
  · intro h
    exact lc_unique he h (neckOm_lc l t θ)
  · intro h
    rw [h]
    exact neckOm_lc l t θ

/-! ### 外曲率と空間の曲率 -/

/-- 首の空間の計量 h_ij の対角成分（定義）。座標は (z, θ, φ) -/
noncomputable def neckH (l t θ : ℝ) : Fin 3 → ℝ := ![cos (t / l) ^ 2, l ^ 2, l ^ 2 * sin θ ^ 2]

/-- 外曲率 K_ij = ½∂_t h_ij（定義、実際の微分。ラプスは 1、シフトは 0） -/
noncomputable def neckK (l t θ : ℝ) (i j : Fin 3) : ℝ := 1 / 2 * deriv (fun s => diagMetric (neckH l s θ) i j) t

/-- K^i_j = h^ik K_kj（定義） -/
noncomputable def neckKup (l t θ : ℝ) (i j : Fin 3) : ℝ := ∑ k, diagInv (neckH l t θ) i k * neckK l t θ k j

/-- 定理（中）：K^i_j の 0 でない成分は K^z_z = −tan(t/ℓ)/ℓ だけ。仮定：cos(t/ℓ) ≠ 0 -/
theorem neckKup_eq (l t θ : ℝ) (hc : cos (t / l) ≠ 0) (i j : Fin 3) :
    neckKup l t θ i j = if i = 0 ∧ j = 0 then -tan (t / l) / l else 0 := by
  have hd : ∀ k, HasDerivAt (fun s => neckH l s θ k)
      ((![2 * cos (t / l) * (-sin (t / l) * (1 / l)), 0, 0] : Fin 3 → ℝ) k) t := by
    intro k
    fin_cases k
    · have h := (((hasDerivAt_id' t).div_const l).cos).mul (((hasDerivAt_id' t).div_const l).cos)
      have e : (fun s : ℝ => cos (s / l) ^ 2) = fun s => cos (s / l) * cos (s / l) := funext fun s => sq _
      show HasDerivAt (fun s : ℝ => cos (s / l) ^ 2) (2 * cos (t / l) * (-sin (t / l) * (1 / l))) t
      rw [e]
      exact h.congr_deriv (by ring1)
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
  have hK : ∀ i j, neckK l t θ i j
      = if i = j then 1 / 2 * (![2 * cos (t / l) * (-sin (t / l) * (1 / l)), 0, 0] : Fin 3 → ℝ) i else 0 := by
    intro i j
    unfold neckK
    by_cases hij : i = j
    · subst hij
      have e : (fun s => diagMetric (neckH l s θ) i i) = fun s => neckH l s θ i := funext fun s => if_pos rfl
      rw [e, (hd i).deriv, if_pos rfl]
    · have e : (fun s => diagMetric (neckH l s θ) i j) = fun _ => 0 := funext fun s => if_neg hij
      rw [e, deriv_const, if_neg hij, mul_zero]
  unfold neckKup
  rw [Finset.sum_eq_single i]
  · rw [diagInv_diag, hK]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      fin_cases i
      · have hi := mul_inv_cancel₀ hc
        show (cos (t / l) ^ 2)⁻¹ * (1 / 2 * (2 * cos (t / l) * (-sin (t / l) * (1 / l)))) = -tan (t / l) / l
        rw [tan_eq_sin_div_cos]
        linear_combination (-(sin (t / l) * l⁻¹ * (cos (t / l))⁻¹)) * hi
      · show (l ^ 2)⁻¹ * (1 / 2 * 0) = 0
        ring1
      · show (l ^ 2 * sin θ ^ 2)⁻¹ * (1 / 2 * 0) = 0
        ring1
    · rw [if_neg hij, mul_zero, if_neg]
      rintro ⟨h1, h2⟩
      exact hij (h1.trans h2.symm)
  · intro k _ hk
    rw [diagInv_offdiag _ (Ne.symm hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- 空間の計量 a²dz² + r²(dθ² + s²dφ²)（a, r は空間の定数）の jet（定義）。c = cos θ -/
noncomputable def jet3 (a r s c : ℝ) : CFT.Classical.MetricJet 3 :=
  diagJet ![a ^ 2, r ^ 2, r ^ 2 * s ^ 2] ![![0, 0, 0], ![0, 0, r ^ 2 * (2 * s * c)], ![0, 0, 0]]
    ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, r ^ 2 * (2 * (c ^ 2 - s ^ 2))], ![0, 0, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

/-- 計算（軽）：`jet3` の θ 微分の成分は sin²θ の実際の微分 -/
theorem jet3_realized (r θ : ℝ) :
    HasDerivAt (fun u : ℝ => r ^ 2 * sin u ^ 2) (r ^ 2 * (2 * sin θ * cos θ)) θ ∧
    HasDerivAt (fun u : ℝ => r ^ 2 * (2 * sin u * cos u)) (r ^ 2 * (2 * (cos θ ^ 2 - sin θ ^ 2))) θ := by
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  constructor
  · have e : (fun u : ℝ => r ^ 2 * sin u ^ 2) = fun u => r ^ 2 * (sin u * sin u) := funext fun u => by rw [sq (sin u)]
    rw [e]
    exact ((hs.mul hs).const_mul (r ^ 2)).congr_deriv (by ring1)
  · exact (((hs.const_mul 2).mul hc).const_mul (r ^ 2)).congr_deriv (by ring1)

set_option maxHeartbeats 1600000 in
/-- 計算（中）：a²dz² + r²dΩ² の Ricci テンソルは diag(0, 1, s²)。仮定：a, r, s ≠ 0 -/
theorem ricci3 (a r s c : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    ricciOf (jet3 a r s c).chr2 (jet3 a r s c).dchr2 = fun b d => if b = d then (![0, 1, s ^ 2] : Fin 3 → ℝ) b else 0 := by
  funext b d
  fin_cases b <;> fin_cases d <;>
    simp [ricciOf, jet3, CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.dchr1, diagJet, diagInv, diagDg, diagDdg, diagDginv,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] <;>
    field_simp <;> ring

/-- 定理（中）：首の空間のスカラー曲率 ³R = 2/ℓ²（3 次元の計量から計算）。仮定：ℓ, cos(t/ℓ), sin θ ≠ 0 -/
theorem neck_R3 (l t θ : ℝ) (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hs : sin θ ≠ 0) :
    scalarOf (diagInv (neckH l t θ))
        (ricciOf (jet3 (cos (t / l)) l (sin θ) (cos θ)).chr2 (jet3 (cos (t / l)) l (sin θ) (cos θ)).dchr2)
      = 2 / l ^ 2 := by
  have hi : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  have hsi : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [ricci3 _ _ _ _ hc hl hs, scalarOf_diagInv, Fin.sum_univ_three]
  show (cos (t / l) ^ 2)⁻¹ * 0 + (l ^ 2)⁻¹ * 1 + (l ^ 2 * sin θ ^ 2)⁻¹ * sin θ ^ 2 = 2 / l ^ 2
  linear_combination (l⁻¹ ^ 2 * (sin θ * (sin θ)⁻¹ + 1)) * hsi

/-! ### 組立て -/

/-- 首の Yang–Mills 場（W = 0）のエネルギー密度 ρ = T_tt/g²（定義）。T は 4 次元の応力 `tymSync` -/
noncomputable def neckRho (g l t θ : ℝ) : ℝ := tymSync (syncA l) (fun _ => l) (fun _ => 0) (t, 0) θ 0 0 / g ^ 2

/-- 計算（中）：ρ = 1/(2g²ℓ⁴)。仮定：ℓ, cos(t/ℓ), sin θ ≠ 0 -/
theorem neckRho_eq (g l t θ : ℝ) (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hs : sin θ ≠ 0) :
    neckRho g l t θ = 1 / (2 * g ^ 2 * l ^ 4) := by
  have h : tymSync (syncA l) (fun _ => l) (fun _ => 0) (t, 0) θ 0 0
      = tSync (cos (t / l)) l 0 (CFT.DAlembert.pE (fun _ : ℝ × ℝ => (0 : ℝ)) (t, 0))
          (CFT.DAlembert.pC (fun _ : ℝ × ℝ => (0 : ℝ)) (t, 0)) (sin θ) 0 0 :=
    ymT_sync (cos (t / l)) l 0 _ _ (sin θ) (cos θ) hc hl hs 0 0
  unfold neckRho
  rw [h, CFT.NeckIsometry.pE_const, CFT.NeckIsometry.pC_const]
  show ((0 ^ 2 + 0 ^ 2 * (cos (t / l))⁻¹ ^ 2) * l⁻¹ ^ 2 + (1 - 0 ^ 2) ^ 2 * l⁻¹ ^ 4 / 2) / g ^ 2 = 1 / (2 * g ^ 2 * l ^ 4)
  ring1

/-- 補題（中）：³R = 16πGρ ⇔ ℓ² = 4πG/g²。仮定：ℓ, g ≠ 0 -/
theorem constraint_iff (G g l : ℝ) (hl : l ≠ 0) (hg : g ≠ 0) :
    2 / l ^ 2 = 16 * π * G * (1 / (2 * g ^ 2 * l ^ 4)) ↔ l ^ 2 = 4 * π * G / g ^ 2 := by
  have h2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have g2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have il : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  have ig : g * g⁻¹ = 1 := mul_inv_cancel₀ hg
  rw [eq_div_iff g2]
  constructor
  · intro h
    have e : l ^ 4 * g ^ 2 * (2 / l ^ 2) = l ^ 4 * g ^ 2 * (16 * π * G * (1 / (2 * g ^ 2 * l ^ 4))) := by rw [h]
    have e1 : l ^ 4 * g ^ 2 * (2 / l ^ 2) = 2 * (l ^ 2 * g ^ 2) := by
      field_simp
      ring1
    have e2 : l ^ 4 * g ^ 2 * (16 * π * G * (1 / (2 * g ^ 2 * l ^ 4))) = 8 * π * G := by
      field_simp
      ring1
    rw [e1, e2] at e
    linarith
  · intro h
    have e : 16 * π * G * (1 / (2 * g ^ 2 * l ^ 4)) = 4 * (l ^ 2 * g ^ 2) * (1 / (2 * g ^ 2 * l ^ 4)) := by
      rw [h]
      ring1
    rw [e]
    field_simp
    ring1

/-- XII.4 の見出し（組立て・重）。首 −dt² + cos²(t/ℓ)dz² + ℓ²(dθ² + sin²θ dφ²) について、
    (1) Levi-Civita のスピン接続はただ一つ `neckOm`。ブースト ω^i_0 は AdS₂ の向き（z）だけ、
        回転 ω^i_j は S² の向き（φ）だけ。
    (2) 回転の部分 ω^3_2 = cos θ dφ は、首の Yang–Mills 場 A³（W = 0、単極子）と同じ 1 形式で、A¹ = A² = 0。
    (3) 外曲率は K^z_z = −tan(t/ℓ)/ℓ だけ（ブーストだけ）。ω^1_0z = K^z_z cos(t/ℓ)。
    (4) ³R = 2/ℓ²、K² − K^i_j K^j_i = 0、拘束 ³R + K² − K^i_j K^j_i = 16πGρ ⇔ ³R = 16πGρ ⇔ ℓ² = 4πG/g²。
    仮定：ℓ, g ≠ 0、cos(t/ℓ) ≠ 0、sin θ ≠ 0 -/
theorem xii4_headline (G g l t θ : ℝ) (hl : l ≠ 0) (hg : g ≠ 0) (hc : cos (t / l) ≠ 0) (hs : sin θ ≠ 0) :
    (∀ ω : Fin 4 → Fin 4 → Fin 4 → ℝ, IsLeviCivita (dNeckE l t θ) (neckE l t θ) ω ↔ ω = neckOm l t θ) ∧
    (neckOm l t θ 1 0 = ![0, -sin (t / l) * (1 / l), 0, 0] ∧ neckOm l t θ 2 0 = ![0, 0, 0, 0] ∧
      neckOm l t θ 3 0 = ![0, 0, 0, 0] ∧ neckOm l t θ 3 2 = ![0, 0, 0, cos θ] ∧
      neckOm l t θ 1 2 = ![0, 0, 0, 0] ∧ neckOm l t θ 1 3 = ![0, 0, 0, 0]) ∧
    (ymA 0 (sin θ) (cos θ) 2 = neckOm l t θ 3 2 ∧ (∀ μ, ymA 0 (sin θ) (cos θ) 0 μ = 0) ∧
      ∀ μ, ymA 0 (sin θ) (cos θ) 1 μ = 0) ∧
    ((∀ i j, neckKup l t θ i j = if i = 0 ∧ j = 0 then -tan (t / l) / l else 0) ∧
      neckOm l t θ 1 0 1 = neckKup l t θ 0 0 * neckE l t θ 1 1) ∧
    (scalarOf (diagInv (neckH l t θ)) (ricciOf (jet3 (cos (t / l)) l (sin θ) (cos θ)).chr2
        (jet3 (cos (t / l)) l (sin θ) (cos θ)).dchr2) = 2 / l ^ 2 ∧
      (∑ i, neckKup l t θ i i) ^ 2 - ∑ i, ∑ j, neckKup l t θ i j * neckKup l t θ j i = 0 ∧
      (2 / l ^ 2 + ((∑ i, neckKup l t θ i i) ^ 2 - ∑ i, ∑ j, neckKup l t θ i j * neckKup l t θ j i)
          = 16 * π * G * neckRho g l t θ ↔ 2 / l ^ 2 = 16 * π * G * neckRho g l t θ) ∧
      (2 / l ^ 2 = 16 * π * G * neckRho g l t θ ↔ l ^ 2 = 4 * π * G / g ^ 2)) := by
  have hK := neckKup_eq l t θ hc
  have k00 : neckKup l t θ 0 0 = -tan (t / l) / l := (hK 0 0).trans (if_pos ⟨rfl, rfl⟩)
  have kz : ∀ i j : Fin 3, ¬(i = 0 ∧ j = 0) → neckKup l t θ i j = 0 := fun i j h => (hK i j).trans (if_neg h)
  have k01 := kz 0 1 (by decide)
  have k02 := kz 0 2 (by decide)
  have k10 := kz 1 0 (by decide)
  have k11 := kz 1 1 (by decide)
  have k12 := kz 1 2 (by decide)
  have k20 := kz 2 0 (by decide)
  have k21 := kz 2 1 (by decide)
  have k22 := kz 2 2 (by decide)
  have hzero : (∑ i, neckKup l t θ i i) ^ 2 - ∑ i, ∑ j, neckKup l t θ i j * neckKup l t θ j i = 0 := by
    simp only [Fin.sum_univ_three]
    rw [k00, k01, k02, k10, k11, k12, k20, k21, k22]
    ring1
  refine ⟨neck_lc_iff l t θ hl hc hs, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, ?_, ?_⟩, ⟨hK, ?_⟩,
    neck_R3 l t θ hl hc hs, hzero, by rw [hzero, add_zero], ?_⟩
  · intro μ
    fin_cases μ <;> rfl
  · intro μ
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact zero_mul (sin θ)
  · have hi := mul_inv_cancel₀ hc
    rw [k00, tan_eq_sin_div_cos]
    show -sin (t / l) * (1 / l) = -(sin (t / l) / cos (t / l)) / l * cos (t / l)
    linear_combination (sin (t / l) * l⁻¹) * hi
  · rw [neckRho_eq g l t θ hl hc hs]
    exact constraint_iff G g l hl hg

end CFT.NeckSpin
