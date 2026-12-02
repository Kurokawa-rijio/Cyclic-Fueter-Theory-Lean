/-
  QG7c 橋の幾何・第2段 (b-3d) (2026-11-22): U_β の橋への組立て

  【点検 2026-11-25】QG7b の問い（U_β の族が EYM の解になるか）の答えは否定的。
  計量 U_β²δ に 't Hooft 型の YM 場（u = U_β）を置くと、F は自己双対で
  エネルギー運動量は 0 だが、計量のトレースのないリッチ曲率は 0 でない。
  半分の 't Hooft 型（u = S_β）でも R_μν = 2ℓ²T_μν は成り立たない
  （トールマン宇宙 U_T² δ ＋ メロンで κ = 2.0000 と校正したうえでの数値）。
  したがって U_β は鞍点ではない。このファイルの数学（調和性・スカラー平坦性・
  自己双対性）はそのまま正しいが、「二つの解をつなぐ橋（鞍点）」としての
  解釈は成り立たない。

  命題帳 QG7c-2b-3d: QG7c-2b-3c で示した qg7bLap(U_β) = 0 を、QG7c-1 の橋の
  定理 (qg7c_bridge_bulk_vanishes) に接続し、軸を外れた点ではスカラー曲率 = 0・
  バルク密度 = 0 であることを示す。橋の入力は各方向の切片の全体での微分可能性
  (hdiff) と切片の微分の 0 での微分可能性 (h2)。横断方向の切片は動径切片
  t ↦ (ℓ/2)(1 + S(β, √((d+t)²+q), z)) で、q = ρ²-d² > 0 (軸を外れた仮定) なら
  √((d+t)²+q) > 0 がすべての t で成り立つため全体で微分可能。h2 は一般の f に
  対する合成の切片の微分の 0 での微分可能性 (qg7c_comp_sqrt_slice_deriv_diffAt)
  として証明する。z 方向の切片は ρ を変えず、S の z 微分は ρ > 0 の全体で使える。
  軸上の点では切片は t = -d で不連続 (S(β,0,z) = 0 だが ρ → 0⁺ での極限は
  (π/β)(2π/β)/(1-cos(2πz/β)) ≠ 0) なので、off-axis 仮定は本質的。
  数値で照合済み (/tmp/qg7c_2b3d_check.py): 軸を外れた点 (0.6,-0.9,1.3,0.4)、
  (ℓ,β) = (2,0.7) で切片の 1 階微分は ±h から同じ値 -0.5567379... に収束し、
  2 階微分は中心差分で -0.5775144... (解析式と一致)。軸上の点では切片の値は
  t → -d で 22.19... に収束するが t = -d では 1 (不連続)。
  定理 10 件。
-/
import CFT.Quantum.QG7cRadialLap
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7c

/-- 動径切片の微分の 0 での微分可能性: g(t) = √((d+t)²+q)、d²+q = ρ² > 0 で、
    f が正の点で微分可能、deriv f が ρ で微分可能なら、切片の微分
    deriv (fun t => f (g t)) は 0 で微分可能。
    (qg7c_comp_sqrt_slice_iteratedDeriv_two の値の計算を除いた版。) -/
theorem qg7c_comp_sqrt_slice_deriv_diffAt {f : ℝ → ℝ} {ρ d q : ℝ}
    (hρ : 0 < ρ) (hq : d ^ 2 + q = ρ ^ 2)
    (hf : ∀ t, 0 < t → HasDerivAt f (deriv f t) t)
    {f2 : ℝ} (hf2 : HasDerivAt (deriv f) f2 ρ) :
    DifferentiableAt ℝ (deriv (fun t => f (Real.sqrt ((d + t) ^ 2 + q)))) 0 := by
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hg0 : Real.sqrt ((d + 0) ^ 2 + q) = ρ := by
    simp only [add_zero]
    rw [hq, Real.sqrt_sq hρ.le]
  have hcont : Continuous (fun t => Real.sqrt ((d + t) ^ 2 + q)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hpos : ∀ᶠ t in 𝓝 0, 0 < Real.sqrt ((d + t) ^ 2 + q) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (Real.sqrt ((d + 0) ^ 2 + q)) := by
      rw [hg0]
      exact Ioi_mem_nhds hρ
    exact (hcont.continuousAt (x := 0)).eventually hmem
  have hne : ∀ᶠ t in 𝓝 0, 0 < (d + t) ^ 2 + q := by
    have hcont2 : ContinuousAt (fun t => (d + t) ^ 2 + q) 0 := by fun_prop
    exact hcont2.eventually
      (by simp only [add_zero]; rw [hq]; exact Ioi_mem_nhds (pow_pos hρ 2))
  have hderiv : deriv (fun t => f (Real.sqrt ((d + t) ^ 2 + q)))
      =ᶠ[𝓝 0] fun t => deriv f (Real.sqrt ((d + t) ^ 2 + q))
        * ((d + t) / Real.sqrt ((d + t) ^ 2 + q)) := by
    filter_upwards [hpos, hne] with t hgt ht
    exact ((hf _ hgt).comp t (qg7c_sqrt_slice_hasDerivAt ht)).deriv
  have hval : (d + 0) / Real.sqrt ((d + 0) ^ 2 + q) = d / ρ := by
    simp only [add_zero]
    rw [hq, Real.sqrt_sq hρ.le]
  have hA : HasDerivAt (fun t => deriv f (Real.sqrt ((d + t) ^ 2 + q)))
      (f2 * (d / ρ)) 0 := by
    have hf2' : HasDerivAt (deriv f) f2 (Real.sqrt ((d + 0) ^ 2 + q)) := by
      rw [hg0]
      exact hf2
    have h := hf2'.comp 0 (qg7c_sqrt_slice_hasDerivAt (d := d) (q := q) (t := 0)
      (by simp only [add_zero]; rw [hq]; exact pow_pos hρ 2))
    rw [hval] at h
    exact h
  have hB : HasDerivAt (fun t => (d + t) / Real.sqrt ((d + t) ^ 2 + q))
      (q / ρ ^ 3) 0 := by
    have h := qg7c_sqrt_slice_deriv_hasDerivAt (d := d) (q := q)
      (by rw [hq]; exact pow_pos hρ 2)
    rw [hq, Real.sqrt_sq hρ.le] at h
    exact h
  exact (hderiv.hasDerivAt_iff.mpr (hA.mul hB)).differentiableAt

/-- U_β の横断方向の切片は、軸を外れれば全体で微分可能
    (QG7c-1 の橋の hdiff の入力)。 -/
theorem qg7c_ubeta_slice_differentiable {ℓ β : ℝ} {x : Fin 4 → ℝ} {i : Fin 4}
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hβ : 0 < β)
    (hq : 0 < qg7cRhoSq3 x - (x i) ^ 2) :
    Differentiable ℝ (fun t => qg7cUbeta ℓ β (Function.update x i (x i + t))) := by
  rw [qg7c_ubeta_slice_eq hi]
  intro t
  have ht : 0 < (x i + t) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hq
  have hsqrt : 0 < Real.sqrt ((x i + t) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2)) :=
    Real.sqrt_pos.mpr ht
  have hS := qg7c_s_hasDerivAt_rho_self (β := β)
    (ρ := Real.sqrt ((x i + t) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2))) (z := x 3) hβ hsqrt
  have hcomp := HasDerivAt.comp t hS (qg7c_sqrt_slice_hasDerivAt
    (d := x i) (q := qg7cRhoSq3 x - (x i) ^ 2) (t := t) ht)
  exact ((hcomp.const_add 1).const_mul (ℓ / 2)).differentiableAt

/-- U_β の横断方向の切片の微分は 0 で微分可能 (QG7c-1 の橋の h2 の入力)。 -/
theorem qg7c_ubeta_slice_deriv_differentiableAt {ℓ β : ℝ} {x : Fin 4 → ℝ} {i : Fin 4}
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hβ : 0 < β)
    (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    DifferentiableAt ℝ (deriv (fun t => qg7cUbeta ℓ β (Function.update x i (x i + t)))) 0 := by
  rw [qg7c_ubeta_slice_eq hi]
  have hq : (x i) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2)
      = (Real.sqrt (qg7cRhoSq3 x)) ^ 2 := by
    rw [Real.sq_sqrt (by simp only [qg7cRhoSq3]; positivity)]
    ring
  have hf : ∀ t, 0 < t → HasDerivAt (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' (x 3)))
      (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' (x 3))) t) t := by
    intro t ht
    have h := ((qg7c_s_hasDerivAt_rho_self (β := β) (ρ := t) (z := x 3) hβ ht).const_add 1).const_mul (ℓ / 2)
    rw [h.deriv]
    exact h
  have hev : deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' (x 3)))
      =ᶠ[𝓝 (Real.sqrt (qg7cRhoSq3 x))]
        fun t => (ℓ / 2) * deriv (fun ρ' => qg7cS β ρ' (x 3)) t := by
    filter_upwards [eventually_gt_nhds hρ] with t ht
    have h := ((qg7c_s_hasDerivAt_rho_self (β := β) (ρ := t) (z := x 3) hβ ht).const_add 1).const_mul (ℓ / 2)
    exact h.deriv
  have hf2 : HasDerivAt (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' (x 3))))
      (deriv (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' (x 3)))) (Real.sqrt (qg7cRhoSq3 x)))
      (Real.sqrt (qg7cRhoSq3 x)) := by
    have h2 := (qg7c_s_deriv_hasDerivAt_rho (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x)) (z := x 3) hβ hρ).const_mul (ℓ / 2)
    have hder := hev.deriv_eq
    rw [hder, h2.deriv]
    exact hev.hasDerivAt_iff.mpr h2
  exact qg7c_comp_sqrt_slice_deriv_diffAt (f := fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' (x 3)))
    hρ hq hf hf2

/-- U_β の z 方向の切片は全体で微分可能 (QG7c-1 の橋の hdiff の入力)。
    ρ は変わらず > 0 のままなので、S の z 微分はすべての t で使える。 -/
theorem qg7c_ubeta_slice_three_differentiable {ℓ β : ℝ} {x : Fin 4 → ℝ}
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    Differentiable ℝ (fun t => qg7cUbeta ℓ β (Function.update x 3 (x 3 + t))) := by
  rw [qg7c_ubeta_slice_three]
  intro t
  have hS := qg7c_s_hasDerivAt_z_self (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x)) (z := x 3 + t) hβ hρ
  have hlin : HasDerivAt (fun t' => x 3 + t') 1 t := (hasDerivAt_id t).const_add (x 3)
  have hcomp := HasDerivAt.comp t hS hlin
  exact ((hcomp.const_add 1).const_mul (ℓ / 2)).differentiableAt

/-- U_β の z 方向の切片の微分は 0 で微分可能 (QG7c-1 の橋の h2 の入力)。 -/
theorem qg7c_ubeta_slice_three_deriv_differentiableAt {ℓ β : ℝ} {x : Fin 4 → ℝ}
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    DifferentiableAt ℝ (deriv (fun t => qg7cUbeta ℓ β (Function.update x 3 (x 3 + t)))) 0 := by
  rw [qg7c_ubeta_slice_three]
  have hev : deriv (fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3 + t)))
      =ᶠ[𝓝 0] fun t => (ℓ / 2) * deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t) := by
    filter_upwards with t
    have hlin : HasDerivAt (fun t' => x 3 + t') 1 t := (hasDerivAt_id t).const_add (x 3)
    have hcomp : HasDerivAt (fun t' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3 + t'))
        (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t) * 1) t :=
      HasDerivAt.comp t (qg7c_s_hasDerivAt_z_self (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x))
        (z := x 3 + t) hβ hρ) hlin
    have h := (hcomp.const_add 1).const_mul (ℓ / 2)
    have hd := h.deriv
    simpa using hd
  have h2 : HasDerivAt (fun t => (ℓ / 2) * deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t))
      ((ℓ / 2) * deriv (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z')) (x 3)) 0 := by
    have hz0 := qg7c_s_deriv_hasDerivAt_z (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x)) (z := x 3) hβ hρ
    rw [show x 3 = x 3 + 0 from (add_zero _).symm] at hz0
    have hlin : HasDerivAt (fun t' => x 3 + t') 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add (x 3)
    have hcomp : HasDerivAt (fun t' => deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t'))
        (deriv (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z')) (x 3 + 0) * 1) 0 :=
      HasDerivAt.comp 0 hz0 hlin
    have h := hcomp.const_mul (ℓ / 2)
    simpa using h
  exact (hev.hasDerivAt_iff.mpr h2).differentiableAt

/-- U_β の全方向の切片は、軸を外れれば全体で微分可能。 -/
theorem qg7c_ubeta_slice_differentiable_all {ℓ β : ℝ} {x : Fin 4 → ℝ}
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x))
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    ∀ i, Differentiable ℝ (fun t => qg7cUbeta ℓ β (Function.update x i (x i + t))) := by
  intro i
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · exact qg7c_ubeta_slice_differentiable (Or.inl rfl) hβ (sub_pos.mpr hOff.1)
  · exact qg7c_ubeta_slice_differentiable (Or.inr (Or.inl rfl)) hβ (sub_pos.mpr hOff.2.1)
  · exact qg7c_ubeta_slice_differentiable (Or.inr (Or.inr rfl)) hβ (sub_pos.mpr hOff.2.2)
  · exact qg7c_ubeta_slice_three_differentiable hβ hρ

/-- U_β の全方向の切片の微分は 0 で微分可能。 -/
theorem qg7c_ubeta_slice_deriv_differentiableAt_all {ℓ β : ℝ} {x : Fin 4 → ℝ}
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    ∀ i, DifferentiableAt ℝ (deriv (fun t => qg7cUbeta ℓ β (Function.update x i (x i + t)))) 0 := by
  intro i
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · exact qg7c_ubeta_slice_deriv_differentiableAt (Or.inl rfl) hβ hρ
  · exact qg7c_ubeta_slice_deriv_differentiableAt (Or.inr (Or.inl rfl)) hβ hρ
  · exact qg7c_ubeta_slice_deriv_differentiableAt (Or.inr (Or.inr rfl)) hβ hρ
  · exact qg7c_ubeta_slice_three_deriv_differentiableAt hβ hρ

/-- U_β の橋: ℓ ≠ 0 で軸を外れた点ではスカラー曲率は 0。
    (hOff: 各横断座標の 2 乗が ρ² より真に小さい。) -/
theorem qg7c_ubeta_scalar_curv_zero {ℓ β : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0)
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x))
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    qg7cScalarCurv (qg7cUbeta ℓ β) x = 0 :=
  qg7c_scalar_curv_zero_of_harmonic (qg7c_ubeta_ne_zero hℓ hβ hρ)
    (qg7c_ubeta_slice_differentiable_all hβ hρ hOff)
    (qg7c_ubeta_slice_deriv_differentiableAt_all hβ hρ)
    (qg7c_ubeta_lap_eq_zero hβ hρ)

/-- U_β の橋 (バルク密度): ℓ ≠ 0 で軸を外れた点ではバルク密度は 0。 -/
theorem qg7c_ubeta_bulk_density_zero {ℓ β : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0)
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x))
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    qg7cBulkDensity (qg7cUbeta ℓ β) x = 0 :=
  qg7c_bulk_density_zero_of_harmonic (qg7c_ubeta_ne_zero hℓ hβ hρ)
    (qg7c_ubeta_slice_differentiable_all hβ hρ hOff)
    (qg7c_ubeta_slice_deriv_differentiableAt_all hβ hρ)
    (qg7c_ubeta_lap_eq_zero hβ hρ)

/-- U_β の橋の結論: 軸を外れた点ではスカラー曲率とバルク密度はともに 0。
    すなわち無限の鎖 U_β の幾何は源を除いてスカラー平坦で、鞍点間の作用の
    差はバルクではなく境界項・源の寄与のみに帰着する (QG7c-1 経由)。 -/
theorem qg7c_ubeta_bridge {ℓ β : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0)
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x))
    (hOff : (x 0) ^ 2 < qg7cRhoSq3 x ∧ (x 1) ^ 2 < qg7cRhoSq3 x ∧ (x 2) ^ 2 < qg7cRhoSq3 x) :
    qg7cScalarCurv (qg7cUbeta ℓ β) x = 0 ∧ qg7cBulkDensity (qg7cUbeta ℓ β) x = 0 :=
  qg7c_bridge_bulk_vanishes (qg7c_ubeta_ne_zero hℓ hβ hρ)
    (qg7c_ubeta_slice_differentiable_all hβ hρ hOff)
    (qg7c_ubeta_slice_deriv_differentiableAt_all hβ hρ)
    (qg7c_ubeta_lap_eq_zero hβ hρ)

end CFT.QG7c
