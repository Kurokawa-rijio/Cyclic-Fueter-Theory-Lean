/-
  QG7c 二つの鞍点の間の橋・第2段 (a) (2026-11-22): 多変数ラプラシアン = 0 の同定
  (4次元調和プロファイル)

  命題帳 QG7c-2 の前提: U_T・U_BR・U_β の多変数ラプラシアン = 0 の同定
  (QG7b-1 は動径ラプラシアン版)。この段では 4 次元の調和プロファイル
  (鎖の各項 1/|x-a|² と U_T = (ℓ/2)(1 + 1/r²)) について、座標方向の
  方向微分の和で定義した多変数ラプラシアン qg7bLap が 0 になることを示す。
  鍵はアフィンな逆 2 次切片 s(t) = c + k/((d+t)²+q) の 2 階微分
  s''(0) = k(6d²-2q)/(d²+q)³ と、4 方向の和 Σ(6dᵢ²-2Rᵢ²) = 0
  (Rᵢ² = r²-dᵢ²)。sympy で照合済み。
  注意: qg7c_scalar_curv_zero_of_harmonic (QG7c-1) は切片の全体での
  微分可能性を仮定するが、1/r² 型の切片は Rᵢ = 0 (x-a が座標軸に平行)
  のとき t = -d に極をもち全体では微分可能でない。したがって橋の
  スカラー曲率 = 0 は軸を外れた点 (各座標の 2 乗が全体より真に小さい)
  に対して示す。qg7bLap = 0 自体は局所的な計算なので全ての x ≠ a で成立。
  U_BR = ℓ/ρ (横断 3 次元で調和) と鎖の有限部分和は次の段 (QG7c-2b) に回す。
  定理 20 件、定義 3 件。
-/
import CFT.Quantum.QG7cScalarFlat
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7c

/-- アフィンな逆 2 次プロファイル: c + k/|y-a|²。1/|y-a|² (c = 0, k = 1) と
    U_T = (ℓ/2)(1 + 1/r²) (a = 0, c = k = ℓ/2) の共通の形。 -/
noncomputable def qg7cAffineInvSq (a : Fin 4 → ℝ) (c k : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  c + k * (∑ j, (y j - a j) ^ 2)⁻¹

/-- 鎖の項・U_T の 1/r² 部分のプロファイル: 1/|y-a|²。 -/
noncomputable def qg7cInvSq (a : Fin 4 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (∑ j, (y j - a j) ^ 2)⁻¹

/-- トールマン宇宙のプロファイル U_T = (ℓ/2)(1 + 1/r²) (r² = |y|²)。 -/
noncomputable def qg7cUTMultivar (ℓ : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (ℓ / 2) * (1 + (∑ j, (y j) ^ 2)⁻¹)

/-- アフィンな逆 2 次切片の 1 階微分: s(t) = c + k/((d+t)²+q) について
    s'(t) = -2k(d+t)/((d+t)²+q)² (分母 ≠ 0 のとき)。 -/
theorem qg7c_affine_invSq_hasDerivAt {d q c k : ℝ} {t : ℝ} (ht : (d + t) ^ 2 + q ≠ 0) :
    HasDerivAt (fun t => c + k * ((d + t) ^ 2 + q)⁻¹)
      (-2 * k * (d + t) / ((d + t) ^ 2 + q) ^ 2) t := by
  have h1 : HasDerivAt (fun t => (d + t) ^ 2 + q) (2 * (d + t)) t := by
    have h2 := ((hasDerivAt_id t).const_add d).pow 2
    simpa using h2.add_const q
  have h2 := h1.inv ht
  have h3 := h2.const_mul k
  have h4 := h3.const_add c
  convert h4 using 1
  ring

/-- アフィンな逆 2 次切片の 1 階微分の、0 での微分 (2 階微分の値):
    g(t) = -2k(d+t)/((d+t)²+q)² について g'(0) = k(6d²-2q)/(d²+q)³。 -/
theorem qg7c_affine_invSq_deriv_hasDerivAt {d q c k : ℝ} (h : d ^ 2 + q ≠ 0) :
    HasDerivAt (fun t => -2 * k * (d + t) / ((d + t) ^ 2 + q) ^ 2)
      (k * (6 * d ^ 2 - 2 * q) / (d ^ 2 + q) ^ 3) 0 := by
  have hn : HasDerivAt (fun t => -2 * k * (d + t)) (-2 * k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add d).const_mul (-2 * k)
  have hbase : HasDerivAt (fun t => (d + t) ^ 2 + q) (2 * d) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add d).pow 2).add_const q
  have hD : HasDerivAt (fun t => ((d + t) ^ 2 + q) ^ 2) (2 * (d ^ 2 + q) * (2 * d)) 0 := by
    simpa using hbase.pow 2
  have hD0 : ((d + 0) ^ 2 + q) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using h)
  have h0 : (d + 0) ^ 2 + q ≠ 0 := by simpa using h
  have hdiv := hn.div hD hD0
  simp only [add_zero] at hdiv
  convert hdiv using 1
  field_simp
  ring

/-- アフィンな逆 2 次切片の微分は、0 の近傍で 1 階微分の表示と一致する。 -/
theorem qg7c_affine_invSq_deriv_eventuallyEq {d q c k : ℝ} (h : d ^ 2 + q ≠ 0) :
    deriv (fun t => c + k * ((d + t) ^ 2 + q)⁻¹)
      =ᶠ[𝓝 0] fun t => -2 * k * (d + t) / ((d + t) ^ 2 + q) ^ 2 := by
  have hcont : ContinuousAt (fun t => (d + t) ^ 2 + q) 0 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 0, (d + t) ^ 2 + q ≠ 0 :=
    hcont.eventually_ne (by simpa using h)
  exact hne.mono fun t ht => (qg7c_affine_invSq_hasDerivAt ht).deriv

/-- アフィンな逆 2 次切片の 2 階微分: s''(0) = k(6d²-2q)/(d²+q)³。 -/
theorem qg7c_affine_invSq_iteratedDeriv_two {d q c k : ℝ} (h : d ^ 2 + q ≠ 0) :
    iteratedDeriv 2 (fun t => c + k * ((d + t) ^ 2 + q)⁻¹) 0
      = k * (6 * d ^ 2 - 2 * q) / (d ^ 2 + q) ^ 3 := by
  have h2deriv : deriv (deriv (fun t => c + k * ((d + t) ^ 2 + q)⁻¹)) 0
      = deriv (fun t => -2 * k * (d + t) / ((d + t) ^ 2 + q) ^ 2) 0 :=
    (qg7c_affine_invSq_deriv_eventuallyEq h).deriv_eq
  rw [CFT.QG7b.qg7b_iteratedDeriv_two, h2deriv]
  exact (qg7c_affine_invSq_deriv_hasDerivAt (c := c) h).deriv

/-- アフィンな逆 2 次切片の微分は 0 で微分可能 (qg7c-1 の橋の h2 の入力)。 -/
theorem qg7c_affine_invSq_deriv_differentiableAt {d q c k : ℝ} (h : d ^ 2 + q ≠ 0) :
    DifferentiableAt ℝ (deriv (fun t => c + k * ((d + t) ^ 2 + q)⁻¹)) 0 :=
  ((qg7c_affine_invSq_deriv_eventuallyEq h).differentiableAt_iff).mpr
    (qg7c_affine_invSq_deriv_hasDerivAt (c := c) h).differentiableAt

/-- dᵢ² + (他の座標の 2 乗和) = 全体の 2 乗和。 -/
theorem qg7c_sum_add_diff_singleton {d : Fin 4 → ℝ} (i : Fin 4) :
    (d i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (d j) ^ 2 = ∑ j, (d j) ^ 2 := by
  rw [← Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ i) (fun j => (d j) ^ 2)]

/-- 他の座標の 2 乗和 = 全体の 2 乗和 − dᵢ²。 -/
theorem qg7c_sum_diff_singleton {d : Fin 4 → ℝ} (i : Fin 4) :
    (∑ j ∈ Finset.univ \ {i}, (d j) ^ 2) = (∑ j, (d j) ^ 2) - (d i) ^ 2 := by
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ i) (fun j => (d j) ^ 2)]
  ring

/-- 4 方向の和の恒等式: Σᵢ (6dᵢ² - 2Rᵢ²) = 0 (Rᵢ² = r² - dᵢ²)。 -/
theorem qg7c_sum_identity {d : Fin 4 → ℝ} :
    (∑ i : Fin 4, (6 * (d i) ^ 2 - 2 * (∑ j ∈ Finset.univ \ {i}, (d j) ^ 2))) = 0 := by
  rw [Fin.sum_univ_four]
  rw [qg7c_sum_diff_singleton (d := d) 0, qg7c_sum_diff_singleton (d := d) 1,
    qg7c_sum_diff_singleton (d := d) 2, qg7c_sum_diff_singleton (d := d) 3]
  rw [Fin.sum_univ_four]
  ring

/-- x ≠ a なら 2 乗和は正。 -/
theorem qg7c_sum_sq_pos {a x : Fin 4 → ℝ} (hx : x ≠ a) :
    0 < ∑ j, (x j - a j) ^ 2 := by
  apply Finset.sum_pos'
  · intro j _
    exact sq_nonneg _
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ a j := by
      by_contra hcon
      push_neg at hcon
      exact hx (funext hcon)
    exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩

/-- アフィンな逆 2 次プロファイルの切片は (d+t)²+R² の逆数。 -/
theorem qg7c_affine_invSq_slice_eq {a x : Fin 4 → ℝ} {c k : ℝ} (i : Fin 4) :
    (fun t => qg7cAffineInvSq a c k (Function.update x i (x i + t)))
      = fun t => c + k * (((x i - a i) + t) ^ 2
        + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2)⁻¹ := by
  funext t
  have hsum : (∑ j, ((Function.update x i (x i + t)) j - a j) ^ 2)
      = (x i - a i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 := by
    rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ i)
      (fun j => ((Function.update x i (x i + t)) j - a j) ^ 2)]
    congr 1
    · rw [Function.update_self]
      ring
    · apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := by simpa using hj
      rw [Function.update_of_ne hji]
  simp only [qg7cAffineInvSq, hsum]

/-- アフィンな逆 2 次プロファイルの多変数ラプラシアンは 0 (x ≠ a)。 -/
theorem qg7c_affine_invSq_lap_eq_zero {a x : Fin 4 → ℝ} {c k : ℝ} (hx : x ≠ a) :
    CFT.QG7b.qg7bLap (qg7cAffineInvSq a c k) x = 0 := by
  have hr2 : 0 < ∑ j, (x j - a j) ^ 2 := qg7c_sum_sq_pos hx
  have hterm : ∀ i : Fin 4,
      CFT.QG7b.qg7bDirDeriv2 (qg7cAffineInvSq a c k) x i
        = k * (6 * (x i - a i) ^ 2 - 2 * (∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2))
          / (∑ j, (x j - a j) ^ 2) ^ 3 := by
    intro i
    have hRi := qg7c_sum_add_diff_singleton (d := fun j => x j - a j) i
    have hne : (x i - a i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 ≠ 0 := by
      rw [hRi]; exact ne_of_gt hr2
    have h := qg7c_affine_invSq_iteratedDeriv_two (d := x i - a i)
      (q := ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) (c := c) (k := k) hne
    rw [hRi] at h
    simp only [CFT.QG7b.qg7bDirDeriv2]
    rw [qg7c_affine_invSq_slice_eq i]
    exact h
  have hsum : (∑ i : Fin 4, CFT.QG7b.qg7bDirDeriv2 (qg7cAffineInvSq a c k) x i)
      = ∑ i : Fin 4, k * (6 * (x i - a i) ^ 2 - 2 * (∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2))
          / (∑ j, (x j - a j) ^ 2) ^ 3 :=
    Finset.sum_congr rfl fun i _ => hterm i
  simp only [CFT.QG7b.qg7bLap]
  rw [hsum, ← Finset.sum_div, ← Finset.mul_sum, qg7c_sum_identity]
  simp

/-- 1/|y-a|² はアフィン形 (c = 0, k = 1)。 -/
theorem qg7c_invSq_eq_affine (a : Fin 4 → ℝ) :
    qg7cInvSq a = qg7cAffineInvSq a 0 1 := by
  funext y
  simp [qg7cInvSq, qg7cAffineInvSq]

/-- U_T はアフィン形 (a = 0, c = k = ℓ/2)。 -/
theorem qg7c_ut_eq_affine (ℓ : ℝ) :
    qg7cUTMultivar ℓ = qg7cAffineInvSq 0 (ℓ / 2) (ℓ / 2) := by
  funext y
  simp only [qg7cUTMultivar, qg7cAffineInvSq, Pi.zero_apply, sub_zero]
  ring

/-- 1/|y-a|² の多変数ラプラシアンは 0 (x ≠ a)。 -/
theorem qg7c_invSq_lap_eq_zero {a x : Fin 4 → ℝ} (hx : x ≠ a) :
    CFT.QG7b.qg7bLap (qg7cInvSq a) x = 0 := by
  rw [qg7c_invSq_eq_affine]
  exact qg7c_affine_invSq_lap_eq_zero hx

/-- U_T の多変数ラプラシアンは 0 (x ≠ 0)。 -/
theorem qg7c_ut_lap_eq_zero {ℓ : ℝ} {x : Fin 4 → ℝ} (hx : x ≠ 0) :
    CFT.QG7b.qg7bLap (qg7cUTMultivar ℓ) x = 0 := by
  rw [qg7c_ut_eq_affine]
  exact qg7c_affine_invSq_lap_eq_zero hx

/-- アフィンな逆 2 次プロファイルの切片は、他の座標の 2 乗和が正なら
    全体で微分可能 (qg7c-1 の橋の hdiff の入力)。 -/
theorem qg7c_affine_invSq_slice_differentiable {a x : Fin 4 → ℝ} {c k : ℝ} {i : Fin 4}
    (hS : 0 < ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) :
    Differentiable ℝ (fun t => qg7cAffineInvSq a c k (Function.update x i (x i + t))) := by
  rw [qg7c_affine_invSq_slice_eq i]
  intro t
  apply (qg7c_affine_invSq_hasDerivAt (d := x i - a i)
    (q := ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) (c := c) (k := k) ?_).differentiableAt
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hS)

/-- アフィンな逆 2 次プロファイルの切片の微分は 0 で微分可能
    (qg7c-1 の橋の h2 の入力)。 -/
theorem qg7c_affine_invSq_slice_deriv_differentiableAt {a x : Fin 4 → ℝ} {c k : ℝ} {i : Fin 4}
    (hne : (x i - a i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 ≠ 0) :
    DifferentiableAt ℝ
      (deriv (fun t => qg7cAffineInvSq a c k (Function.update x i (x i + t)))) 0 := by
  rw [qg7c_affine_invSq_slice_eq i]
  exact qg7c_affine_invSq_deriv_differentiableAt (d := x i - a i)
    (q := ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) (c := c) (k := k) hne

/-- アフィンな逆 2 次プロファイルの橋: 軸を外れた点ではスカラー曲率は 0。
    (hOff: 各座標の 2 乗が全体より真に小さい。Rᵢ = 0 だと切片に極があり
    全体での微分可能性が崩れるため、この仮定が要る。) -/
theorem qg7c_affine_invSq_scalar_curv_zero {a x : Fin 4 → ℝ} {c k : ℝ} (hx : x ≠ a)
    (hu : qg7cAffineInvSq a c k x ≠ 0)
    (hOff : ∀ i, (x i - a i) ^ 2 < ∑ j, (x j - a j) ^ 2) :
    qg7cScalarCurv (qg7cAffineInvSq a c k) x = 0 := by
  have hr2 : 0 < ∑ j, (x j - a j) ^ 2 := qg7c_sum_sq_pos hx
  have hSpos : ∀ i, 0 < ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 := by
    intro i
    rw [qg7c_sum_diff_singleton (d := fun j => x j - a j) i]
    exact sub_pos.mpr (hOff i)
  have hRi : ∀ i, (x i - a i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 ≠ 0 := by
    intro i
    rw [qg7c_sum_add_diff_singleton (d := fun j => x j - a j) i]
    exact ne_of_gt hr2
  apply qg7c_scalar_curv_zero_of_harmonic hu
  · intro i
    exact qg7c_affine_invSq_slice_differentiable (hS := hSpos i)
  · intro i
    exact qg7c_affine_invSq_slice_deriv_differentiableAt (hne := hRi i)
  · exact qg7c_affine_invSq_lap_eq_zero hx

/-- 1/|y-a|² の橋: 軸を外れた点ではスカラー曲率は 0。 -/
theorem qg7c_invSq_scalar_curv_zero {a x : Fin 4 → ℝ} (hx : x ≠ a)
    (hOff : ∀ i, (x i - a i) ^ 2 < ∑ j, (x j - a j) ^ 2) :
    qg7cScalarCurv (qg7cInvSq a) x = 0 := by
  rw [qg7c_invSq_eq_affine]
  apply qg7c_affine_invSq_scalar_curv_zero hx
  · have hr2 : 0 < ∑ j, (x j - a j) ^ 2 := qg7c_sum_sq_pos hx
    have hval : (qg7cAffineInvSq a 0 1) x = (∑ j, (x j - a j) ^ 2)⁻¹ := by
      simp [qg7cAffineInvSq]
    rw [hval]
    exact inv_ne_zero (ne_of_gt hr2)
  · exact hOff

/-- U_T の橋: ℓ > 0 で軸を外れた点ではスカラー曲率は 0。 -/
theorem qg7c_ut_scalar_curv_zero {ℓ : ℝ} {x : Fin 4 → ℝ} (hℓ : 0 < ℓ) (hx : x ≠ 0)
    (hOff : ∀ i, (x i) ^ 2 < ∑ j, (x j) ^ 2) :
    qg7cScalarCurv (qg7cUTMultivar ℓ) x = 0 := by
  rw [qg7c_ut_eq_affine]
  apply qg7c_affine_invSq_scalar_curv_zero hx
  · have hr2 : 0 < ∑ j, (x j) ^ 2 := by
      have h := qg7c_sum_sq_pos (a := 0) hx
      simpa using h
    have hval : (qg7cAffineInvSq 0 (ℓ / 2) (ℓ / 2)) x
        = (ℓ / 2) * (1 + (∑ j, (x j) ^ 2)⁻¹) := by
      simp only [qg7cAffineInvSq, Pi.zero_apply, sub_zero]
      ring
    rw [hval]
    apply mul_ne_zero (by linarith : (ℓ : ℝ) / 2 ≠ 0)
    have h1 : (0 : ℝ) < (∑ j, (x j) ^ 2)⁻¹ := inv_pos.mpr hr2
    linarith
  · intro i
    have h := hOff i
    simpa using h

end CFT.QG7c
