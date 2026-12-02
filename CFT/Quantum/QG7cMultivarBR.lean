/-
  QG7c 二つの鞍点の間の橋・第2段 (b-1) (2026-11-22): U_BR の多変数ラプラシアン = 0

  命題帳 QG7c-2b の前半: U_BR = ℓ/ρ (ρ² = x₀²+x₁²+x₂²、横断 3 次元で調和)
  の多変数ラプラシアン qg7bLap が 0 になることを示す。鍵は逆平方根切片
  s(t) = ℓ·((d+t)²+q)^(-1/2) の 2 階微分 s''(0) = ℓ(2d²-q)/(d²+q)^(5/2)
  と、3 方向の和 Σ(2dᵢ²-qᵢ) = 0 (qᵢ = ρ²-dᵢ²)。z 方向 (x₃) の切片は
  定数なので寄与 0。sympy で照合済み。
  橋 (QG7c-1) との組立ても付ける: 軸を外れた点 (各横断座標の 2 乗が
  ρ² より真に小さい) では U_BR の幾何のスカラー曲率とバルク密度は 0。
  鎖の有限部分和のラプラシアン = 0 は次の段 (QG7c-2b-2) に回す。
  定理 22 件、定義 2 件。
-/
import CFT.Quantum.QG7cMultivarHarmonic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7c

/-- 横断半径の 2 乗 ρ² = x₀²+x₁²+x₂² (z = x₃ は直線の源の方向)。 -/
noncomputable def qg7cRhoSq3 (x : Fin 4 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- ベルトッティ＝ロビンソン時空のプロファイル U_BR = ℓ/ρ (rpow 形)。 -/
noncomputable def qg7cUBR (ℓ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ℓ * (qg7cRhoSq3 x) ^ (-1/2 : ℝ)

/-- U_BR は本の形 ℓ/√ρ² と同じ。 -/
theorem qg7c_ubr_eq_div_sqrt {ℓ : ℝ} (x : Fin 4 → ℝ) :
    qg7cUBR ℓ x = ℓ / Real.sqrt (qg7cRhoSq3 x) := by
  have hnn : (0 : ℝ) ≤ qg7cRhoSq3 x := by
    simp only [qg7cRhoSq3]; positivity
  have hexp : (-1/2 : ℝ) = -(1/2 : ℝ) := by norm_num
  have key : (qg7cRhoSq3 x) ^ (-1/2 : ℝ) = (Real.sqrt (qg7cRhoSq3 x))⁻¹ := by
    rw [hexp, Real.sqrt_eq_rpow, ← Real.rpow_neg hnn]
  unfold qg7cUBR
  rw [key, div_eq_mul_inv]

/-- 逆平方根切片の 1 階微分: s(t) = ℓ·((d+t)²+q)^(-1/2) について
    s'(t) = -ℓ(d+t)·((d+t)²+q)^(-3/2) (分母 ≠ 0 のとき)。 -/
theorem qg7c_rpow_inv_sqrt_hasDerivAt {d q ℓ : ℝ} {t : ℝ} (ht : (d + t) ^ 2 + q ≠ 0) :
    HasDerivAt (fun t => ℓ * ((d + t) ^ 2 + q) ^ (-1/2 : ℝ))
      (-ℓ * (d + t) * ((d + t) ^ 2 + q) ^ (-3/2 : ℝ)) t := by
  have h1 : HasDerivAt (fun t => (d + t) ^ 2 + q) (2 * (d + t)) t := by
    have h2 := ((hasDerivAt_id t).const_add d).pow 2
    simpa using h2.add_const q
  have hexp : (-1/2 : ℝ) - 1 = -3/2 := by norm_num
  have h2 := h1.rpow_const (p := (-1/2 : ℝ)) (Or.inl ht)
  rw [hexp] at h2
  have h3 := h2.const_mul ℓ
  convert h3 using 1
  ring

/-- 逆平方根切片の 1 階微分の、0 での微分 (2 階微分の値):
    g(t) = -ℓ(d+t)·((d+t)²+q)^(-3/2) について
    g'(0) = ℓ(2d²-q)·(d²+q)^(-5/2)。 -/
theorem qg7c_rpow_inv_sqrt_deriv_hasDerivAt {d q ℓ : ℝ} (h : 0 < d ^ 2 + q) :
    HasDerivAt (fun t => -ℓ * (d + t) * ((d + t) ^ 2 + q) ^ (-3/2 : ℝ))
      (ℓ * (2 * d ^ 2 - q) * (d ^ 2 + q) ^ (-5/2 : ℝ)) 0 := by
  have h0 : (d + 0) ^ 2 + q ≠ 0 := by simpa using ne_of_gt h
  have hbase : HasDerivAt (fun t => (d + t) ^ 2 + q) (2 * d) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add d).pow 2).add_const q
  have hA : HasDerivAt (fun t => -ℓ * (d + t)) (-ℓ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add d).const_mul (-ℓ)
  have hexp : (-3/2 : ℝ) - 1 = -5/2 := by norm_num
  have hB := hbase.rpow_const (p := (-3/2 : ℝ)) (Or.inl h0)
  rw [hexp] at hB
  simp only [add_zero] at hB
  have hmul := hA.mul hB
  simp only [add_zero] at hmul
  have hrw : (d ^ 2 + q) ^ (-3/2 : ℝ) = (d ^ 2 + q) ^ (-5/2 : ℝ) * (d ^ 2 + q) := by
    have e : (-3/2 : ℝ) = -5/2 + 1 := by norm_num
    rw [e, Real.rpow_add h, Real.rpow_one]
  convert hmul using 1
  rw [hrw]
  ring

/-- 逆平方根切片の微分は、0 の近傍で 1 階微分の表示と一致する。 -/
theorem qg7c_rpow_inv_sqrt_deriv_eventuallyEq {d q ℓ : ℝ} (h : 0 < d ^ 2 + q) :
    deriv (fun t => ℓ * ((d + t) ^ 2 + q) ^ (-1/2 : ℝ))
      =ᶠ[𝓝 0] fun t => -ℓ * (d + t) * ((d + t) ^ 2 + q) ^ (-3/2 : ℝ) := by
  have hcont : ContinuousAt (fun t => (d + t) ^ 2 + q) 0 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 0, (d + t) ^ 2 + q ≠ 0 :=
    hcont.eventually_ne (by simpa using ne_of_gt h)
  exact hne.mono fun t ht => (qg7c_rpow_inv_sqrt_hasDerivAt ht).deriv

/-- 逆平方根切片の 2 階微分: s''(0) = ℓ(2d²-q)·(d²+q)^(-5/2)。 -/
theorem qg7c_rpow_inv_sqrt_iteratedDeriv_two {d q ℓ : ℝ} (h : 0 < d ^ 2 + q) :
    iteratedDeriv 2 (fun t => ℓ * ((d + t) ^ 2 + q) ^ (-1/2 : ℝ)) 0
      = ℓ * (2 * d ^ 2 - q) * (d ^ 2 + q) ^ (-5/2 : ℝ) := by
  have h2deriv : deriv (deriv (fun t => ℓ * ((d + t) ^ 2 + q) ^ (-1/2 : ℝ))) 0
      = deriv (fun t => -ℓ * (d + t) * ((d + t) ^ 2 + q) ^ (-3/2 : ℝ)) 0 :=
    (qg7c_rpow_inv_sqrt_deriv_eventuallyEq h).deriv_eq
  rw [CFT.QG7b.qg7b_iteratedDeriv_two, h2deriv]
  exact (qg7c_rpow_inv_sqrt_deriv_hasDerivAt h).deriv

/-- 逆平方根切片の微分は 0 で微分可能 (QG7c-1 の橋の h2 の入力)。 -/
theorem qg7c_rpow_inv_sqrt_deriv_differentiableAt {d q ℓ : ℝ} (h : 0 < d ^ 2 + q) :
    DifferentiableAt ℝ (deriv (fun t => ℓ * ((d + t) ^ 2 + q) ^ (-1/2 : ℝ))) 0 :=
  ((qg7c_rpow_inv_sqrt_deriv_eventuallyEq h).differentiableAt_iff).mpr
    (qg7c_rpow_inv_sqrt_deriv_hasDerivAt h).differentiableAt

/-- U_BR の 0 方向の切片は逆平方根切片 (q = ρ² - x₀²)。 -/
theorem qg7c_ubr_slice_zero {ℓ : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUBR ℓ (Function.update x 0 (x 0 + t)))
      = fun t => ℓ * ((x 0 + t) ^ 2 + (qg7cRhoSq3 x - (x 0) ^ 2)) ^ (-1/2 : ℝ) := by
  funext t
  have hbase : (x 0 + t) ^ 2 + (qg7cRhoSq3 x - (x 0) ^ 2)
      = (x 0 + t) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    simp only [qg7cRhoSq3]; ring
  rw [hbase]
  have e0 : (Function.update x 0 (x 0 + t)) 0 = x 0 + t := Function.update_self _ _ x
  have e1 : (Function.update x 0 (x 0 + t)) 1 = x 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0) _ _
  have e2 : (Function.update x 0 (x 0 + t)) 2 = x 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0) _ _
  simp only [qg7cUBR, qg7cRhoSq3]
  rw [e0, e1, e2]

/-- U_BR の 1 方向の切片は逆平方根切片 (q = ρ² - x₁²)。 -/
theorem qg7c_ubr_slice_one {ℓ : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUBR ℓ (Function.update x 1 (x 1 + t)))
      = fun t => ℓ * ((x 1 + t) ^ 2 + (qg7cRhoSq3 x - (x 1) ^ 2)) ^ (-1/2 : ℝ) := by
  funext t
  have hbase : (x 1 + t) ^ 2 + (qg7cRhoSq3 x - (x 1) ^ 2)
      = (x 1 + t) ^ 2 + (x 0) ^ 2 + (x 2) ^ 2 := by
    simp only [qg7cRhoSq3]; ring
  rw [hbase]
  have e0 : (Function.update x 1 (x 1 + t)) 0 = x 0 :=
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1) _ _
  have e1 : (Function.update x 1 (x 1 + t)) 1 = x 1 + t := Function.update_self _ _ x
  have e2 : (Function.update x 1 (x 1 + t)) 2 = x 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1) _ _
  simp only [qg7cUBR, qg7cRhoSq3]
  rw [e0, e1, e2]
  have hsum : (x 0) ^ 2 + (x 1 + t) ^ 2 + (x 2) ^ 2
      = (x 1 + t) ^ 2 + (x 0) ^ 2 + (x 2) ^ 2 := by ring
  rw [hsum]

/-- U_BR の 2 方向の切片は逆平方根切片 (q = ρ² - x₂²)。 -/
theorem qg7c_ubr_slice_two {ℓ : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUBR ℓ (Function.update x 2 (x 2 + t)))
      = fun t => ℓ * ((x 2 + t) ^ 2 + (qg7cRhoSq3 x - (x 2) ^ 2)) ^ (-1/2 : ℝ) := by
  funext t
  have hbase : (x 2 + t) ^ 2 + (qg7cRhoSq3 x - (x 2) ^ 2)
      = (x 2 + t) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
    simp only [qg7cRhoSq3]; ring
  rw [hbase]
  have e0 : (Function.update x 2 (x 2 + t)) 0 = x 0 :=
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) _ _
  have e1 : (Function.update x 2 (x 2 + t)) 1 = x 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) _ _
  have e2 : (Function.update x 2 (x 2 + t)) 2 = x 2 + t := Function.update_self _ _ x
  simp only [qg7cUBR, qg7cRhoSq3]
  rw [e0, e1, e2]
  have hsum : (x 0) ^ 2 + (x 1) ^ 2 + (x 2 + t) ^ 2
      = (x 2 + t) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by ring
  rw [hsum]

/-- U_BR の切片 (横断方向 0, 1, 2 の一般形)。 -/
theorem qg7c_ubr_slice_eq {ℓ : ℝ} {x : Fin 4 → ℝ} {i : Fin 4} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    (fun t => qg7cUBR ℓ (Function.update x i (x i + t)))
      = fun t => ℓ * ((x i + t) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2)) ^ (-1/2 : ℝ) := by
  rcases hi with rfl | rfl | rfl
  · exact qg7c_ubr_slice_zero x
  · exact qg7c_ubr_slice_one x
  · exact qg7c_ubr_slice_two x

/-- U_BR の 3 方向 (z) の切片は定数。 -/
theorem qg7c_ubr_slice_three {ℓ : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUBR ℓ (Function.update x 3 (x 3 + t)))
      = fun _ => qg7cUBR ℓ x := by
  funext t
  have e0 : (Function.update x 3 (x 3 + t)) 0 = x 0 :=
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) _ _
  have e1 : (Function.update x 3 (x 3 + t)) 1 = x 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) _ _
  have e2 : (Function.update x 3 (x 3 + t)) 2 = x 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) _ _
  simp only [qg7cUBR, qg7cRhoSq3]
  rw [e0, e1, e2]

/-- U_BR の方向微分 (2 階、横断方向 0, 1, 2)。 -/
theorem qg7c_ubr_dirDeriv2 {ℓ : ℝ} {x : Fin 4 → ℝ} {i : Fin 4} (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (hρ : 0 < qg7cRhoSq3 x) :
    CFT.QG7b.qg7bDirDeriv2 (qg7cUBR ℓ) x i
      = ℓ * (2 * (x i) ^ 2 - (qg7cRhoSq3 x - (x i) ^ 2)) * (qg7cRhoSq3 x) ^ (-5/2 : ℝ) := by
  have hsum : (x i) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2) = qg7cRhoSq3 x := by ring
  have hpos : 0 < (x i) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2) := by
    rw [hsum]; exact hρ
  have h := qg7c_rpow_inv_sqrt_iteratedDeriv_two (d := x i)
    (q := qg7cRhoSq3 x - (x i) ^ 2) (ℓ := ℓ) hpos
  rw [hsum] at h
  simp only [CFT.QG7b.qg7bDirDeriv2]
  rw [qg7c_ubr_slice_eq hi]
  exact h

/-- U_BR の方向微分 (2 階、z 方向) は 0。 -/
theorem qg7c_ubr_dirDeriv2_three {ℓ : ℝ} (x : Fin 4 → ℝ) :
    CFT.QG7b.qg7bDirDeriv2 (qg7cUBR ℓ) x 3 = 0 := by
  simp only [CFT.QG7b.qg7bDirDeriv2]
  rw [qg7c_ubr_slice_three, CFT.QG7b.qg7b_iteratedDeriv_two]
  simp

/-- 3 方向の和の恒等式: Σᵢ (2dᵢ² - qᵢ) = 0 (qᵢ = ρ² - dᵢ²)。 -/
theorem qg7c_ubr_sum_identity {x : Fin 4 → ℝ} :
    (2 * (x 0) ^ 2 - (qg7cRhoSq3 x - (x 0) ^ 2))
      + (2 * (x 1) ^ 2 - (qg7cRhoSq3 x - (x 1) ^ 2))
      + (2 * (x 2) ^ 2 - (qg7cRhoSq3 x - (x 2) ^ 2)) = 0 := by
  simp only [qg7cRhoSq3]; ring

/-- U_BR の多変数ラプラシアンは 0 (ρ ≠ 0)。 -/
theorem qg7c_ubr_lap_eq_zero {ℓ : ℝ} {x : Fin 4 → ℝ} (hρ : 0 < qg7cRhoSq3 x) :
    CFT.QG7b.qg7bLap (qg7cUBR ℓ) x = 0 := by
  simp only [CFT.QG7b.qg7bLap]
  rw [Fin.sum_univ_four,
    qg7c_ubr_dirDeriv2 (i := 0) (Or.inl rfl) hρ,
    qg7c_ubr_dirDeriv2 (i := 1) (Or.inr (Or.inl rfl)) hρ,
    qg7c_ubr_dirDeriv2 (i := 2) (Or.inr (Or.inr rfl)) hρ,
    qg7c_ubr_dirDeriv2_three]
  have hfactor : ℓ * (2 * (x 0) ^ 2 - (qg7cRhoSq3 x - (x 0) ^ 2)) * (qg7cRhoSq3 x) ^ (-5/2 : ℝ)
      + ℓ * (2 * (x 1) ^ 2 - (qg7cRhoSq3 x - (x 1) ^ 2)) * (qg7cRhoSq3 x) ^ (-5/2 : ℝ)
      + ℓ * (2 * (x 2) ^ 2 - (qg7cRhoSq3 x - (x 2) ^ 2)) * (qg7cRhoSq3 x) ^ (-5/2 : ℝ)
      = ℓ * (qg7cRhoSq3 x) ^ (-5/2 : ℝ)
        * ((2 * (x 0) ^ 2 - (qg7cRhoSq3 x - (x 0) ^ 2))
          + (2 * (x 1) ^ 2 - (qg7cRhoSq3 x - (x 1) ^ 2))
          + (2 * (x 2) ^ 2 - (qg7cRhoSq3 x - (x 2) ^ 2))) := by ring
  rw [hfactor, qg7c_ubr_sum_identity, mul_zero, add_zero]

/-- U_BR は ρ ≠ 0 かつ ℓ ≠ 0 なら 0 でない。 -/
theorem qg7c_ubr_ne_zero {ℓ : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0) (hρ : 0 < qg7cRhoSq3 x) :
    qg7cUBR ℓ x ≠ 0 := by
  simp only [qg7cUBR]
  exact mul_ne_zero hℓ (ne_of_gt (Real.rpow_pos_of_pos hρ _))

/-- U_BR の切片は、他の横断座標の 2 乗和が正なら全体で微分可能
    (QG7c-1 の橋の hdiff の入力)。 -/
theorem qg7c_ubr_slice_differentiable {ℓ : ℝ} {x : Fin 4 → ℝ} {i : Fin 4}
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hq : 0 < qg7cRhoSq3 x - (x i) ^ 2) :
    Differentiable ℝ (fun t => qg7cUBR ℓ (Function.update x i (x i + t))) := by
  rw [qg7c_ubr_slice_eq hi]
  intro t
  apply HasDerivAt.differentiableAt
  apply qg7c_rpow_inv_sqrt_hasDerivAt
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hq)

/-- U_BR の切片の微分は 0 で微分可能 (QG7c-1 の橋の h2 の入力)。 -/
theorem qg7c_ubr_slice_deriv_differentiableAt {ℓ : ℝ} {x : Fin 4 → ℝ} {i : Fin 4}
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hρ : 0 < qg7cRhoSq3 x) :
    DifferentiableAt ℝ (deriv (fun t => qg7cUBR ℓ (Function.update x i (x i + t)))) 0 := by
  rw [qg7c_ubr_slice_eq hi]
  exact qg7c_rpow_inv_sqrt_deriv_differentiableAt (d := x i)
    (q := qg7cRhoSq3 x - (x i) ^ 2) (ℓ := ℓ) (by
      have hsum : (x i) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2) = qg7cRhoSq3 x := by ring
      rw [hsum]; exact hρ)

/-- U_BR の全方向の切片は、軸を外れれば全体で微分可能。 -/
theorem qg7c_ubr_slice_differentiable_all {ℓ : ℝ} {x : Fin 4 → ℝ}
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    ∀ i, Differentiable ℝ (fun t => qg7cUBR ℓ (Function.update x i (x i + t))) := by
  intro i
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · exact qg7c_ubr_slice_differentiable (Or.inl rfl) (sub_pos.mpr hOff.1)
  · exact qg7c_ubr_slice_differentiable (Or.inr (Or.inl rfl)) (sub_pos.mpr hOff.2.1)
  · exact qg7c_ubr_slice_differentiable (Or.inr (Or.inr rfl)) (sub_pos.mpr hOff.2.2)
  · rw [qg7c_ubr_slice_three]
    exact differentiable_const _

/-- U_BR の全方向の切片の微分は 0 で微分可能。 -/
theorem qg7c_ubr_slice_deriv_differentiableAt_all {ℓ : ℝ} {x : Fin 4 → ℝ}
    (hρ : 0 < qg7cRhoSq3 x) :
    ∀ i, DifferentiableAt ℝ (deriv (fun t => qg7cUBR ℓ (Function.update x i (x i + t)))) 0 := by
  intro i
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · exact qg7c_ubr_slice_deriv_differentiableAt (Or.inl rfl) hρ
  · exact qg7c_ubr_slice_deriv_differentiableAt (Or.inr (Or.inl rfl)) hρ
  · exact qg7c_ubr_slice_deriv_differentiableAt (Or.inr (Or.inr rfl)) hρ
  · rw [qg7c_ubr_slice_three]
    simp

/-- U_BR の橋: ℓ ≠ 0 で軸を外れた点ではスカラー曲率は 0。
    (hOff: 各横断座標の 2 乗が ρ² より真に小さい。) -/
theorem qg7c_ubr_scalar_curv_zero {ℓ : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0)
    (hρ : 0 < qg7cRhoSq3 x)
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    qg7cScalarCurv (qg7cUBR ℓ) x = 0 :=
  qg7c_scalar_curv_zero_of_harmonic (qg7c_ubr_ne_zero hℓ hρ)
    (qg7c_ubr_slice_differentiable_all hOff)
    (qg7c_ubr_slice_deriv_differentiableAt_all hρ)
    (qg7c_ubr_lap_eq_zero hρ)

/-- U_BR の橋 (バルク密度): ℓ ≠ 0 で軸を外れた点ではバルク密度は 0。 -/
theorem qg7c_ubr_bulk_density_zero {ℓ : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0)
    (hρ : 0 < qg7cRhoSq3 x)
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    qg7cBulkDensity (qg7cUBR ℓ) x = 0 :=
  qg7c_bulk_density_zero_of_harmonic (qg7c_ubr_ne_zero hℓ hρ)
    (qg7c_ubr_slice_differentiable_all hOff)
    (qg7c_ubr_slice_deriv_differentiableAt_all hρ)
    (qg7c_ubr_lap_eq_zero hρ)

end CFT.QG7c
