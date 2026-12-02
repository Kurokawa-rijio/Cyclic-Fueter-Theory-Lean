/-
Q3:水素原子 ― Fock の立体射影、第7段(dA/dt = 0 の時間微分形)

命題帳 Q3 の残りだった「時間微分を含む dA/dt = 0 そのものの定式化」
(HasDerivAt による)を Lean で形式化する。第6段(Q3LRLConservation)
は a × L = k·d(r̂)/dt の代数核までだったが、ここでは実際に時間の
関数 r, v, a : ℝ → (Fin 3 → ℝ) を置き、

  r' = v, v' = a, a = −(k/s³) r (s = |r| = √(r·r)), r ≠ 0

のもとで、L(t) = r × v と A(t) = v × L − k r/s が

  L' = 0, A' = 0

をみたすことを示す。すなわち角運動量と LRL ベクトルが時間的に
一定である。系として A(t₁) = A(t₂) (∀t₁ t₂) を得る。

* 微分の核は成分ごとの積の法則(hasDerivAt_pi 経由):
  dot3・cross3 の微分公式を先に証明し、s' = (r·v)/s、
  d(r̂)/dt = v/s − (r·v)r/s³ (unitVecDeriv と一致)、
  L' = v × v + r × a = 0、A' = a × L − k·d(r̂)/dt = 0
  (第6段の lrl_deriv_eq_zero を再利用)を組み立てる。
* 具体例:円軌道 r(t) = (cos t, sin t, 0)、v(t) = (−sin t, cos t, 0)、
  a(t) = (−cos t, −sin t, 0)、k = 1 では s ≡ 1、a = −r で仮定を
  みたし、A(t) ≡ 0 (第6段の lrl_circular と一致)を確認する。
  すなわち円軌道の LRL ベクトルは時間的に恒等的に 0 である。

sympy による照合(2026-11-24):d(r̂)/dt の式は v/s − r·s'/s²
(s' = (r·v)/s)と一致、A' の各成分は s² = r·r のもとで 0。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):(i) 多様体レベルの Laplace–Beltrami
  の定義と ambient 表示の同一視の Lean での証明。(ii) 量子 LRL A'
  から古典 A への対称化極限(Weyl 対称化)。
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CFT.Quantum.Q3LRLConservation

namespace CFT.Q3

/-- |r|² = dot3 r r の非負性. -/
theorem dot3_self_nonneg (r : Fin 3 → ℝ) : 0 ≤ dot3 r r := by
  simp only [dot3]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _)

/-- r ≠ 0 なら |r|² > 0. -/
theorem dot3_self_pos {r : Fin 3 → ℝ} (h : r ≠ 0) : 0 < dot3 r r := by
  rcases (dot3_self_nonneg r).eq_or_lt with h0 | hpos
  · exfalso
    have h0' : dot3 r r = 0 := h0.symm
    have hsq : dot3 r r = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by simp [dot3]; ring
    rw [hsq] at h0'
    have h01 : r 0 ^ 2 + r 1 ^ 2 = 0 :=
      ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h0').1
    have h1 : r 1 ^ 2 = 0 :=
      ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h01).2
    have h0'' : r 0 ^ 2 = 0 :=
      ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h01).1
    have h2 : r 2 ^ 2 = 0 :=
      ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h0').2
    have e0 : r 0 = 0 := pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num) |>.mp h0''
    have e1 : r 1 = 0 := pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num) |>.mp h1
    have e2 : r 2 = 0 := pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num) |>.mp h2
    apply h
    funext i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
  · exact hpos

/-- 外積の右スカラー倍. -/
theorem cross3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    cross3 u (c • v) = c • cross3 u v := by
  funext i
  fin_cases i <;> simp [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- 外積の左スカラー倍. -/
theorem cross3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    cross3 (c • u) v = c • cross3 u v := by
  funext i
  fin_cases i <;> simp [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- 外積の右の 0. -/
theorem cross3_zero_right (u : Fin 3 → ℝ) : cross3 u 0 = 0 := by
  funext i
  fin_cases i <;> simp [cross3]

/-- 外積の左の 0. -/
theorem cross3_zero_left (v : Fin 3 → ℝ) : cross3 0 v = 0 := by
  funext i
  fin_cases i <;> simp [cross3]

/-- 内積の微分:積の法則. -/
theorem hasDerivAt_dot3 {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => dot3 (f t) (g t)) (dot3 f' (g t) + dot3 (f t) g') t := by
  have h := ((hasDerivAt_pi.1 hf 0).mul (hasDerivAt_pi.1 hg 0)).add
    (((hasDerivAt_pi.1 hf 1).mul (hasDerivAt_pi.1 hg 1)).add
      ((hasDerivAt_pi.1 hf 2).mul (hasDerivAt_pi.1 hg 2)))
  have hfun : (fun x => f x 0 * g x 0 + (f x 1 * g x 1 + f x 2 * g x 2))
      = fun t => dot3 (f t) (g t) := by
    funext x; simp only [dot3]; ring
  have hder : f' 0 * g t 0 + f t 0 * g' 0
      + (f' 1 * g t 1 + f t 1 * g' 1 + (f' 2 * g t 2 + f t 2 * g' 2))
      = dot3 f' (g t) + dot3 (f t) g' := by simp only [dot3]; ring
  rw [hfun, hder] at h
  exact h

/-- 外積の微分:積の法則. -/
theorem hasDerivAt_cross3 {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => cross3 (f t) (g t)) (cross3 f' (g t) + cross3 (f t) g') t := by
  have h0 : HasDerivAt (fun t => f t 1 * g t 2 - f t 2 * g t 1)
      (f' 1 * g t 2 + f t 1 * g' 2 - (f' 2 * g t 1 + f t 2 * g' 1)) t :=
    ((hasDerivAt_pi.1 hf 1).mul (hasDerivAt_pi.1 hg 2)).sub
      ((hasDerivAt_pi.1 hf 2).mul (hasDerivAt_pi.1 hg 1))
  have h1 : HasDerivAt (fun t => f t 2 * g t 0 - f t 0 * g t 2)
      (f' 2 * g t 0 + f t 2 * g' 0 - (f' 0 * g t 2 + f t 0 * g' 2)) t :=
    ((hasDerivAt_pi.1 hf 2).mul (hasDerivAt_pi.1 hg 0)).sub
      ((hasDerivAt_pi.1 hf 0).mul (hasDerivAt_pi.1 hg 2))
  have h2 : HasDerivAt (fun t => f t 0 * g t 1 - f t 1 * g t 0)
      (f' 0 * g t 1 + f t 0 * g' 1 - (f' 1 * g t 0 + f t 1 * g' 0)) t :=
    ((hasDerivAt_pi.1 hf 0).mul (hasDerivAt_pi.1 hg 1)).sub
      ((hasDerivAt_pi.1 hf 1).mul (hasDerivAt_pi.1 hg 0))
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · show HasDerivAt (fun x => cross3 (f x) (g x) 0)
        ((cross3 f' (g t) + cross3 (f t) g') 0) t
    rw [show (cross3 f' (g t) + cross3 (f t) g') 0
        = f' 1 * g t 2 + f t 1 * g' 2 - (f' 2 * g t 1 + f t 2 * g' 1) by
      simp [cross3, Pi.add_apply]; ring]
    exact h0
  · show HasDerivAt (fun x => cross3 (f x) (g x) 1)
        ((cross3 f' (g t) + cross3 (f t) g') 1) t
    rw [show (cross3 f' (g t) + cross3 (f t) g') 1
        = f' 2 * g t 0 + f t 2 * g' 0 - (f' 0 * g t 2 + f t 0 * g' 2) by
      simp [cross3, Pi.add_apply]; ring]
    exact h1
  · show HasDerivAt (fun x => cross3 (f x) (g x) 2)
        ((cross3 f' (g t) + cross3 (f t) g') 2) t
    rw [show (cross3 f' (g t) + cross3 (f t) g') 2
        = f' 0 * g t 1 + f t 0 * g' 1 - (f' 1 * g t 0 + f t 1 * g' 0) by
      simp [cross3, Pi.add_apply]; ring]
    exact h2

/-- 軌道の長さ s(t) = |r(t)|. -/
noncomputable def trajS (r : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (dot3 (r t) (r t))

/-- 軌道の角運動量 L(t) = r(t) × v(t). -/
noncomputable def trajL (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  cross3 (r t) (v t)

/-- 軌道の LRL ベクトル A(t) = v × L − k r/s. -/
noncomputable def trajA (k : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  lrlVec k (trajS r t) (r t) (v t)

/-- s' = (r·v)/s. -/
theorem hasDerivAt_trajS {r v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r (v t) t) (hne : r t ≠ 0) :
    HasDerivAt (trajS r) (dot3 (r t) (v t) / trajS r t) t := by
  have hpos : 0 < dot3 (r t) (r t) := dot3_self_pos hne
  have hsqrt : Real.sqrt (dot3 (r t) (r t)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have h := (hasDerivAt_dot3 hr hr).sqrt (ne_of_gt hpos)
  have hder : (dot3 (v t) (r t) + dot3 (r t) (v t)) / (2 * Real.sqrt (dot3 (r t) (r t)))
      = dot3 (r t) (v t) / trajS r t := by
    have hs : trajS r t = Real.sqrt (dot3 (r t) (r t)) := rfl
    rw [dot3_comm (v t) (r t), hs]
    field_simp
    ring
  rw [hder] at h
  exact h

/-- d(r̂)/dt = unitVecDeriv. -/
theorem hasDerivAt_unitVec {r v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r (v t) t) (hne : r t ≠ 0) :
    HasDerivAt (fun t => (1 / trajS r t) • r t)
      (unitVecDeriv (r t) (v t) (trajS r t)) t := by
  have hpos : 0 < dot3 (r t) (r t) := dot3_self_pos hne
  have hs0 : trajS r t ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hpos
  have hs := hasDerivAt_trajS hr hne
  have hc : HasDerivAt (fun t => 1 / trajS r t)
      ((0 * trajS r t - 1 * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div hs hs0
  have h := hc.smul hr
  have hcoef : (0 * trajS r t - 1 * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2
      = -(dot3 (r t) (v t) / (trajS r t) ^ 3) := by
    rw [zero_mul, one_mul, zero_sub, ← neg_div, div_div, ← pow_succ', ← neg_div]
  have hder : (1 / trajS r t) • v t
      + ((0 * trajS r t - 1 * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2) • r t
      = unitVecDeriv (r t) (v t) (trajS r t) := by
    rw [hcoef]
    simp only [unitVecDeriv]
    rw [neg_smul, sub_eq_add_neg]
  rw [hder] at h
  exact h

/-- 角運動量の保存:L' = 0. -/
theorem hasDerivAt_trajL {r v a : ℝ → Fin 3 → ℝ} {k t : ℝ}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (a t) t)
    (ha : a t = keplerAccel k (trajS r t) (r t)) :
    HasDerivAt (trajL r v) 0 t := by
  have h := hasDerivAt_cross3 hr hv
  have hder : cross3 (v t) (v t) + cross3 (r t) (a t) = 0 := by
    rw [ha]
    simp only [keplerAccel, cross3_self, cross3_smul_right, smul_zero, add_zero]
  rw [hder] at h
  exact h

/-- LRL ベクトルの保存:A' = 0. -/
theorem hasDerivAt_trajA {r v a : ℝ → Fin 3 → ℝ} {k t : ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (ha : ∀ t, a t = keplerAccel k (trajS r t) (r t)) (hne : ∀ t, r t ≠ 0) :
    HasDerivAt (trajA k r v) 0 t := by
  have hpos : 0 < dot3 (r t) (r t) := dot3_self_pos (hne t)
  have hs0 : trajS r t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hs : trajS r t ^ 2 = dot3 (r t) (r t) := Real.sq_sqrt (dot3_self_nonneg _)
  have hL := hasDerivAt_trajL (hr t) (hv t) (ha t)
  have h1 : HasDerivAt (fun t => cross3 (v t) (trajL r v t))
      (cross3 (a t) (trajL r v t) + cross3 (v t) 0) t :=
    hasDerivAt_cross3 (hv t) hL
  have hs' := hasDerivAt_trajS (hr t) (hne t)
  have hck : HasDerivAt (fun t => k / trajS r t)
      ((0 * trajS r t - k * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2) t :=
    (hasDerivAt_const t k).div hs' hs0
  have h2 : HasDerivAt (fun t => (k / trajS r t) • r t)
      ((k / trajS r t) • v t
        + ((0 * trajS r t - k * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2) • r t) t :=
    hck.smul (hr t)
  have h := h1.sub h2
  have hder : (cross3 (a t) (trajL r v t) + cross3 (v t) 0)
      - ((k / trajS r t) • v t
        + ((0 * trajS r t - k * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2) • r t)
      = 0 := by
    have hcoef : (0 * trajS r t - k * (dot3 (r t) (v t) / trajS r t)) / (trajS r t) ^ 2
        = -(k * dot3 (r t) (v t) / (trajS r t) ^ 3) := by
      rw [zero_mul, zero_sub, ← mul_div_assoc, ← neg_div, div_div, ← pow_succ',
        ← neg_div]
    rw [hcoef]
    have h2eq : (k / trajS r t) • v t
        + (-(k * dot3 (r t) (v t) / (trajS r t) ^ 3)) • r t
        = k • unitVecDeriv (r t) (v t) (trajS r t) := by
      simp only [unitVecDeriv]
      rw [smul_sub, smul_smul, smul_smul,
        show k * (1 / trajS r t) = k / trajS r t by rw [mul_one_div],
        show k * (dot3 (r t) (v t) / (trajS r t) ^ 3)
          = k * dot3 (r t) (v t) / (trajS r t) ^ 3 by rw [mul_div_assoc],
        neg_smul, sub_eq_add_neg]
    rw [h2eq, cross3_zero_right, add_zero, ha t]
    have hL' : trajL r v t = cross3 (r t) (v t) := rfl
    rw [hL']
    exact lrl_deriv_eq_zero (r t) (v t) k (trajS r t) hs0 hs
  rw [hder] at h
  exact h

/-- LRL ベクトルは時間的に一定. -/
theorem trajA_const {r v a : ℝ → Fin 3 → ℝ} {k : ℝ}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (ha : ∀ t, a t = keplerAccel k (trajS r t) (r t)) (hne : ∀ t, r t ≠ 0)
    (t₁ t₂ : ℝ) : trajA k r v t₁ = trajA k r v t₂ := by
  apply is_const_of_deriv_eq_zero
  · intro x
    exact (hasDerivAt_trajA hr hv ha hne (t := x)).differentiableAt
  · intro x
    exact (hasDerivAt_trajA hr hv ha hne (t := x)).deriv

/-- 円軌道の位置. -/
noncomputable def circR (t : ℝ) : Fin 3 → ℝ := ![Real.cos t, Real.sin t, 0]

/-- 円軌道の速度. -/
noncomputable def circV (t : ℝ) : Fin 3 → ℝ := ![-Real.sin t, Real.cos t, 0]

/-- 円軌道の加速度. -/
noncomputable def circA (t : ℝ) : Fin 3 → ℝ := ![-Real.cos t, -Real.sin t, 0]

/-- 円軌道の r' = v. -/
theorem circR_hasDerivAt (t : ℝ) : HasDerivAt circR (circV t) t := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t 0

/-- 円軌道の v' = a. -/
theorem circV_hasDerivAt (t : ℝ) : HasDerivAt circV (circA t) t := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin t).neg
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_const t 0

/-- 円軌道の |r|² = 1. -/
theorem circ_dot3 (t : ℝ) : dot3 (circR t) (circR t) = 1 := by
  have h := Real.cos_sq_add_sin_sq t
  show Real.cos t * Real.cos t + Real.sin t * Real.sin t + 0 * 0 = 1
  rw [mul_zero, add_zero]
  calc Real.cos t * Real.cos t + Real.sin t * Real.sin t
      = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
    _ = 1 := h

/-- 円軌道の s ≡ 1. -/
theorem circS_eq_one (t : ℝ) : trajS circR t = 1 := by
  show Real.sqrt (dot3 (circR t) (circR t)) = 1
  rw [circ_dot3]
  simp

/-- 円軌道の加速度はケプラー加速度(k = 1). -/
theorem circA_eq (t : ℝ) : circA t = keplerAccel 1 (trajS circR t) (circR t) := by
  rw [circS_eq_one]
  funext i
  fin_cases i <;>
    simp [circA, circR, keplerAccel, Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- 円軌道の r(t) ≠ 0. -/
theorem circR_ne_zero (t : ℝ) : circR t ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [circR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Pi.zero_apply] at h0 h1
  have hcs := Real.cos_sq_add_sin_sq t
  rw [h0, h1] at hcs
  norm_num at hcs

/-- 円軌道の LRL ベクトルは恒等的に 0. -/
theorem circ_lrlVec_eq_zero (t : ℝ) : trajA 1 circR circV t = 0 := by
  have hconst := trajA_const (r := circR) (v := circV) (a := circA) (k := 1)
    (fun t => circR_hasDerivAt t) (fun t => circV_hasDerivAt t)
    (fun t => circA_eq t) (fun t => circR_ne_zero t) t 0
  rw [hconst]
  show lrlVec 1 (trajS circR 0) (circR 0) (circV 0) = 0
  rw [circS_eq_one]
  have hR0 : circR 0 = ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp [circR]
  have hV0 : circV 0 = ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [circV]
  rw [hR0, hV0]
  exact lrl_circular

end CFT.Q3
