/-
  鍵 K1（XI.2、前半）：L = −F²/4 + α(F²)² の応力を、作用の逆計量による変分から計算する。

  F² = g^{ij}g^{kl}F_ik F_jl、K_ij = g^{kl}F_ik F_jl、√(−g) = 1/√(−det g^{ij}) とする。
  逆計量を g^{ij} + εh^{ij}（h は対称）と動かすと
    d/dε [√(−g) L]₀ = −½ √(−g) h^{ij} T_ij、  T_ij = g_ij L + (1 − 8αF²) K_ij。
  磁荷の場 F_θφ = P sin θ（ポテンシャル A_φ = −P cos θ）を球対称の計量
  −N²dt² + A²dr² + r²dΩ² の上に置くと F² = 2P²/r⁴ で、応力は対角になる。
  場の方程式 ∂_i(√(−g)(1 − 8αF²)F^{ij}) = 0 は、括弧の中の零でない成分
  （θφ と φθ）が θ と φ によらないことから成り立つ（`maxwell_density`・`maxwell_divergence`）。
-/
import CFT.Geometry.DiagonalMetricCurvature
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace CFT.QuarticMaxwell

open CFT.DiagonalMetricCurvature Real

/-- K_ij = g^{kl}F_ik F_jl（定義） -/
def contr (gi F : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, ∑ l, gi k l * F i k * F j l

/-- 二つの逆計量についての縮約 g^{ij}h^{kl}F_ik F_jl（定義） -/
def bil (g h F : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, g i j * contr h F i j

/-- F² = g^{ij}g^{kl}F_ik F_jl（定義） -/
def Fsq (gi F : Fin 4 → Fin 4 → ℝ) : ℝ := bil gi gi F

/-- ラグランジアン L = −F²/4 + α(F²)²（定義）。X は F² の値 -/
noncomputable def lag (α X : ℝ) : ℝ := -(X / 4) + α * (X * X)

/-- 応力 T_ij = g_ij L + (1 − 8αF²)K_ij（定義）。作用の変分との一致は `stress_from_action` -/
noncomputable def stress (α : ℝ) (gm gi F : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  gm i j * lag α (Fsq gi F) + (1 - 8 * α * Fsq gi F) * contr gi F i j

/-- √(−g) を逆計量で書いたもの（定義）：1/√(−det g^{ij}) -/
noncomputable def vol (gi : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (√(-gi.det))⁻¹

/-- 補題（軽）：四重の和の順序の入れ替え -/
theorem sum4_swap (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, t i j k l = ∑ k, ∑ l, ∑ i, ∑ j, t i j k l := by
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, t i j k l
      = ∑ x : Fin 4 × Fin 4, ∑ y : Fin 4 × Fin 4, t x.1 x.2 y.1 y.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ k, ∑ l, ∑ i, ∑ j, t i j k l
      = ∑ y : Fin 4 × Fin 4, ∑ x : Fin 4 × Fin 4, t x.1 x.2 y.1 y.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- 補題（軽）：F が反対称なら縮約は二つの逆計量について対称 -/
theorem bil_symm (g h F : Fin 4 → Fin 4 → ℝ) (hF : ∀ i j, F i j = -F j i) :
    bil g h F = bil h g F := by
  have e1 : bil g h F = ∑ i, ∑ j, ∑ k, ∑ l, g i j * (h k l * F i k * F j l) := by
    simp only [bil, contr, Finset.mul_sum]
  have e2 : bil h g F = ∑ i, ∑ j, ∑ k, ∑ l, h i j * (g k l * F i k * F j l) := by
    simp only [bil, contr, Finset.mul_sum]
  rw [e1, e2, sum4_swap (fun i j k l => g i j * (h k l * F i k * F j l))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [hF z x, hF w y]
  ring1

/-- 補題（軽）：K_ij は逆計量について 1 次 -/
theorem contr_add (g h F : Fin 4 → Fin 4 → ℝ) (ε : ℝ) (i j : Fin 4) :
    contr (fun a b => g a b + ε * h a b) F i j = contr g F i j + ε * contr h F i j := by
  simp only [contr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring1

/-- 計算（軽）：F²(g + εh) = F²(g) + ε·2h^{ij}K_ij + ε²F²(h)。仮定：F は反対称 -/
theorem Fsq_add (g h F : Fin 4 → Fin 4 → ℝ) (hF : ∀ i j, F i j = -F j i) (ε : ℝ) :
    Fsq (fun a b => g a b + ε * h a b) F
      = Fsq g F + ε * (2 * bil h g F) + ε * ε * Fsq h F := by
  have e : Fsq (fun a b => g a b + ε * h a b) F
      = bil g g F + ε * bil g h F + ε * bil h g F + ε * ε * bil h h F := by
    simp only [Fsq, bil, contr_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring1
  rw [e, bil_symm g h F hF]
  simp only [Fsq]
  ring1

/-- 補題（軽）：1/√v の微分 -/
theorem inv_sqrt_deriv {v : ℝ → ℝ} {v' x : ℝ} (hv : HasDerivAt v v' x) (h0 : 0 < v x) :
    HasDerivAt (fun ε => (√(v ε))⁻¹) (-(v' / (2 * v x)) * (√(v x))⁻¹) x := by
  have hs : 0 < √(v x) := Real.sqrt_pos.2 h0
  refine ((hv.sqrt h0.ne').inv hs.ne').congr_deriv ?_
  show -(v' / (2 * √(v x))) / √(v x) ^ 2 = -(v' / (2 * v x)) * (√(v x))⁻¹
  rw [Real.sq_sqrt h0.le]
  ring1

/-- 補題（中）：√(−g) の変分は −½ √(−g) g_ij h^{ij}。gm は計量、gi は逆計量 -/
theorem vol_variation (gm gi h : Matrix (Fin 4) (Fin 4) ℝ) (hinv : gi * gm = 1)
    (hdet : gi.det < 0) :
    HasDerivAt (fun ε : ℝ => vol (gi + ε • h)) (-(1 / 2) * (gm * h).trace * vol gi) 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℝ, ∀ ε : ℝ,
      (1 + ε • (gm * h)).det = 1 + (gm * h).trace * ε + q.eval ε * ε ^ 2 :=
    ⟨_, fun ε => Matrix.det_one_add_smul ε (gm * h)⟩
  have hfac : ∀ ε : ℝ, (gi + ε • h).det
      = gi.det * (1 + (gm * h).trace * ε + q.eval ε * ε ^ 2) := by
    intro ε
    have e : gi + ε • h = gi * (1 + ε • (gm * h)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [e, Matrix.det_mul, hq ε]
  have h3 : HasDerivAt (fun ε : ℝ => 1 + (gm * h).trace * ε + q.eval ε * ε ^ 2)
      (gm * h).trace 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (gm * h).trace).const_add 1
    have h2 := (q.hasDerivAt (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ))
    refine (h1.add h2).congr_deriv ?_
    simp
  have h4 := (h3.const_mul gi.det).neg
  have h0 : -(gi.det * (1 + (gm * h).trace * 0 + q.eval 0 * 0 ^ 2)) = -gi.det := by
    ring1
  have hpos : 0 < -gi.det := by linarith
  have h5 := inv_sqrt_deriv h4 (by
    show 0 < -(gi.det * (1 + (gm * h).trace * 0 + q.eval 0 * 0 ^ 2))
    rw [h0]; exact hpos)
  have hfun : (fun ε : ℝ => vol (gi + ε • h))
      = fun ε : ℝ => (√(-(gi.det * (1 + (gm * h).trace * ε + q.eval ε * ε ^ 2))))⁻¹ := by
    funext ε
    simp only [vol, hfac ε]
  rw [hfun]
  refine h5.congr_deriv ?_
  show -(-(gi.det * (gm * h).trace)
      / (2 * -(gi.det * (1 + (gm * h).trace * 0 + q.eval 0 * 0 ^ 2))))
      * (√(-(gi.det * (1 + (gm * h).trace * 0 + q.eval 0 * 0 ^ 2))))⁻¹
    = -(1 / 2) * (gm * h).trace * (√(-gi.det))⁻¹
  rw [h0]
  have hd : gi.det ≠ 0 := hdet.ne
  have e : -(-(gi.det * (gm * h).trace) / (2 * -gi.det)) = -(1 / 2) * (gm * h).trace := by
    field_simp
    ring1
  rw [e]

/-- 補題（中）：L(F²) の変分。仮定：F は反対称 -/
theorem lag_variation (α : ℝ) (gi h : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ i j, F i j = -F j i) :
    HasDerivAt (fun ε : ℝ => lag α (Fsq (gi + ε • h) F))
      ((-(1 / 4) + 2 * α * Fsq gi F) * (2 * bil h gi F)) 0 := by
  have hfun : (fun ε : ℝ => lag α (Fsq (gi + ε • h) F))
      = fun ε : ℝ => lag α (Fsq gi F + ε * (2 * bil h gi F) + ε * ε * Fsq h F) := by
    funext ε
    exact congrArg (lag α) (Fsq_add gi h F hF ε)
  have h1 : HasDerivAt (fun ε : ℝ => Fsq gi F + ε * (2 * bil h gi F) + ε * ε * Fsq h F)
      (2 * bil h gi F) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * bil h gi F)).const_add (Fsq gi F)).add
      (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).mul_const (Fsq h F))).congr_deriv ?_
    ring1
  rw [hfun]
  refine (((h1.div_const 4).neg).add ((h1.mul h1).const_mul α)).congr_deriv ?_
  ring1

/-- 作用の変分（定理・重）：逆計量を対称な h の向きに動かすと、√(−g)L の変化率は
    −½ √(−g) h^{ij}T_ij。したがって `stress` は作用 ∫√(−g)L の応力そのもの。
    仮定：gi は計量 gm の逆行列で行列式が負、h は対称、F は反対称 -/
theorem stress_from_action (α : ℝ) (gm gi h : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ i j, F i j = -F j i) (hinv : gi * gm = 1) (hh : ∀ i j, h i j = h j i)
    (hdet : gi.det < 0) :
    HasDerivAt (fun ε : ℝ => vol (gi + ε • h) * lag α (Fsq (gi + ε • h) F))
      (-(1 / 2) * vol gi * ∑ i, ∑ j, h i j * stress α gm gi F i j) 0 := by
  have hz : gi + (0 : ℝ) • h = gi := by rw [zero_smul, add_zero]
  have htr : (gm * h).trace = ∑ i, ∑ j, gm i j * h i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hh j i]
  have hsum : ∑ i, ∑ j, h i j * stress α gm gi F i j
      = (gm * h).trace * lag α (Fsq gi F) + (1 - 8 * α * Fsq gi F) * bil h gi F := by
    rw [htr]
    simp only [bil, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [stress, Fsq, bil]
    ring1
  refine ((vol_variation gm gi h hinv hdet).mul (lag_variation α gi h F hF)).congr_deriv ?_
  show -(1 / 2) * (gm * h).trace * vol gi * lag α (Fsq (gi + (0 : ℝ) • h) F)
      + vol (gi + (0 : ℝ) • h) * ((-(1 / 4) + 2 * α * Fsq gi F) * (2 * bil h gi F)) = _
  rw [hz, hsum]
  ring1

/-- 磁荷 P の場の強さ F_θφ = P sin θ（定義）。座標は (t, r, θ, φ)、s = sin θ -/
def magF (P s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, P * s], ![0, 0, -(P * s), 0]]

/-- 補題（軽）：`magF` は反対称 -/
theorem magF_antisymm (P s : ℝ) (i j : Fin 4) : magF P s i j = -magF P s j i := by
  fin_cases i <;> fin_cases j <;> simp [magF]

/-- 計算（軽）：F_θφ = ∂_θA_φ、A_φ = −P cos θ -/
theorem magF_from_potential (P θ : ℝ) :
    HasDerivAt (fun x => -(P * cos x)) (magF P (sin θ) 2 3) θ := by
  refine (((hasDerivAt_cos θ).const_mul P).neg).congr_deriv ?_
  show -(P * -sin θ) = P * sin θ
  ring1

/-- 補題（軽）：対角計量では K_ij は一重の和 -/
theorem contr_diag (h : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    contr (diagInv h) F i j = ∑ k, (h k)⁻¹ * F i k * F j k := by
  unfold contr
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [diagInv, Finset.sum_ite_eq, ite_mul]

/-- 計算（中）：磁荷の場の K_ij は K_θθ = P²/r²、K_φφ = P² sin²θ/r² だけ。仮定：r, sin θ ≠ 0 -/
theorem contr_mag (N A r s P : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    contr (diagInv (sphH N A r s)) (magF P s)
      = ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, P ^ 2 / r ^ 2, 0],
          ![0, 0, 0, P ^ 2 * s ^ 2 / r ^ 2]] := by
  have e2 : (r ^ 2 * s ^ 2)⁻¹ * (P * s) * (P * s) = P ^ 2 / r ^ 2 := by
    have hs2 : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
    rw [mul_inv, div_eq_mul_inv]
    linear_combination (P ^ 2 * (r ^ 2)⁻¹) * hs2
  have e3 : (r ^ 2)⁻¹ * -(P * s) * -(P * s) = P ^ 2 * s ^ 2 / r ^ 2 := by
    rw [div_eq_mul_inv]; ring1
  have h22 : (-N ^ 2)⁻¹ * 0 * 0 + (A ^ 2)⁻¹ * 0 * 0 + (r ^ 2)⁻¹ * 0 * 0
      + (r ^ 2 * s ^ 2)⁻¹ * (P * s) * (P * s) = P ^ 2 / r ^ 2 := by
    rw [e2]; ring1
  have h33 : (-N ^ 2)⁻¹ * 0 * 0 + (A ^ 2)⁻¹ * 0 * 0 + (r ^ 2)⁻¹ * -(P * s) * -(P * s)
      + (r ^ 2 * s ^ 2)⁻¹ * 0 * 0 = P ^ 2 * s ^ 2 / r ^ 2 := by
    rw [e3]; ring1
  funext i j
  rw [contr_diag, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [magF, sphH]; done)
    | exact h22
    | exact h33

/-- 計算（中）：磁荷の場では F² = 2P²/r⁴。仮定：r, sin θ ≠ 0 -/
theorem Fsq_mag (N A r s P : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Fsq (diagInv (sphH N A r s)) (magF P s) = 2 * P ^ 2 / r ^ 4 := by
  have hd : ∀ i, ∑ j, diagInv (sphH N A r s) i j * contr (diagInv (sphH N A r s)) (magF P s) i j
      = (sphH N A r s i)⁻¹ * contr (diagInv (sphH N A r s)) (magF P s) i i := by
    intro i
    simp [diagInv, Finset.sum_ite_eq, ite_mul]
  unfold Fsq bil
  simp only [hd]
  rw [contr_mag N A r s P hr hs, Fin.sum_univ_four]
  show (-N ^ 2)⁻¹ * 0 + (A ^ 2)⁻¹ * 0 + (r ^ 2)⁻¹ * (P ^ 2 / r ^ 2)
    + (r ^ 2 * s ^ 2)⁻¹ * (P ^ 2 * s ^ 2 / r ^ 2) = 2 * P ^ 2 / r ^ 4
  have hs2 : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  have h4 : (r ^ 4)⁻¹ = (r ^ 2)⁻¹ * (r ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
  rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h4]
  linear_combination (P ^ 2 * (r ^ 2)⁻¹ * (r ^ 2)⁻¹) * hs2

/-- 計算（中）：磁荷の場の応力の成分（X = 2P²/r⁴ は F² の値）。仮定：r, sin θ ≠ 0 -/
theorem stress_mag (α N A r s P : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    stress α (diagMetric (sphH N A r s)) (diagInv (sphH N A r s)) (magF P s)
      = ![![-N ^ 2 * lag α (2 * P ^ 2 / r ^ 4), 0, 0, 0],
          ![0, A ^ 2 * lag α (2 * P ^ 2 / r ^ 4), 0, 0],
          ![0, 0, r ^ 2 * lag α (2 * P ^ 2 / r ^ 4)
            + (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * (P ^ 2 / r ^ 2), 0],
          ![0, 0, 0, r ^ 2 * s ^ 2 * lag α (2 * P ^ 2 / r ^ 4)
            + (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * (P ^ 2 * s ^ 2 / r ^ 2)]] := by
  funext i j
  unfold stress
  rw [Fsq_mag N A r s P hr hs, contr_mag N A r s P hr hs]
  generalize lag α (2 * P ^ 2 / r ^ 4) = L
  generalize 1 - 8 * α * (2 * P ^ 2 / r ^ 4) = c
  generalize P ^ 2 / r ^ 2 = a
  generalize P ^ 2 * s ^ 2 / r ^ 2 = b
  fin_cases i <;> fin_cases j <;> simp [diagMetric, sphH]

/-- 添字を上げた場 F^{ij} = g^{ik}g^{jl}F_kl（定義） -/
def upF (gi F : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ := ∑ k, ∑ l, gi i k * gi j l * F k l

/-- 場の方程式（計算・中）：√(−g)(1 − 8αF²)F^{ij} の零でない成分は θφ と φθ だけで、
    値 ±NA(1 − 16αP²/r⁴)P/r² は θ・φ によらない。よって ∂_i(√(−g)(1 − 8αF²)F^{ij}) = 0。
    √(−g) = NAr² sin θ。仮定：r, sin θ ≠ 0 -/
theorem maxwell_density (α N A r s P : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (i j : Fin 4) :
    N * A * r ^ 2 * s * ((1 - 8 * α * Fsq (diagInv (sphH N A r s)) (magF P s))
        * upF (diagInv (sphH N A r s)) (magF P s) i j)
      = magF (N * A * (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * P / r ^ 2) 1 i j := by
  rw [Fsq_mag N A r s P hr hs]
  generalize 1 - 8 * α * (2 * P ^ 2 / r ^ 4) = c
  have hu : upF (diagInv (sphH N A r s)) (magF P s) i j
      = (sphH N A r s i)⁻¹ * (sphH N A r s j)⁻¹ * magF P s i j := by
    unfold upF
    simp [diagInv, Finset.sum_ite_eq, ite_mul]
  rw [hu]
  have hs2 : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  have hr2 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr)
  have key : N * A * r ^ 2 * s * (c * ((r ^ 2)⁻¹ * (r ^ 2 * s ^ 2)⁻¹ * (P * s)))
      = N * A * c * P / r ^ 2 * 1 := by
    rw [mul_inv, div_eq_mul_inv]
    linear_combination (N * A * c * P * (r ^ 2)⁻¹ * (s ^ 2 * (s ^ 2)⁻¹)) * hr2
      + (N * A * c * P * (r ^ 2)⁻¹) * hs2
  have key' : N * A * r ^ 2 * s * (c * ((r ^ 2 * s ^ 2)⁻¹ * (r ^ 2)⁻¹ * -(P * s)))
      = -(N * A * c * P / r ^ 2 * 1) := by
    linear_combination -key
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [magF, sphH]; done)
    | exact key
    | exact key'

/-- 場の方程式（定理・中）：∂_i(√(−g)(1 − 8αF²)F^{ij}) = 0 を実際の微分で書いたもの。
    場は t, φ によらないので、r の向きの微分と θ の向きの微分がそれぞれ 0 であることを示す。
    仮定：r > 0、sin θ ≠ 0 -/
theorem maxwell_divergence (α P : ℝ) (N A : ℝ → ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : sin θ ≠ 0) (j : Fin 4) :
    deriv (fun y => N y * A y * y ^ 2 * sin θ
        * ((1 - 8 * α * Fsq (diagInv (sphH (N y) (A y) y (sin θ))) (magF P (sin θ)))
          * upF (diagInv (sphH (N y) (A y) y (sin θ))) (magF P (sin θ)) 1 j)) r = 0 ∧
    deriv (fun t => N r * A r * r ^ 2 * sin t
        * ((1 - 8 * α * Fsq (diagInv (sphH (N r) (A r) r (sin t))) (magF P (sin t)))
          * upF (diagInv (sphH (N r) (A r) r (sin t))) (magF P (sin t)) 2 j)) θ = 0 := by
  constructor
  · have hev : (fun y => N y * A y * y ^ 2 * sin θ
        * ((1 - 8 * α * Fsq (diagInv (sphH (N y) (A y) y (sin θ))) (magF P (sin θ)))
          * upF (diagInv (sphH (N y) (A y) y (sin θ))) (magF P (sin θ)) 1 j)) =ᶠ[nhds r]
        fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      rw [maxwell_density α (N y) (A y) y (sin θ) P (ne_of_gt hy) hθ 1 j]
      fin_cases j <;> rfl
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun t => N r * A r * r ^ 2 * sin t
        * ((1 - 8 * α * Fsq (diagInv (sphH (N r) (A r) r (sin t))) (magF P (sin t)))
          * upF (diagInv (sphH (N r) (A r) r (sin t))) (magF P (sin t)) 2 j)) =ᶠ[nhds θ]
        fun _ => magF (N r * A r * (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * P / r ^ 2) 1 2 j := by
      filter_upwards [continuous_sin.continuousAt.eventually_ne hθ] with t ht
      exact maxwell_density α (N r) (A r) r (sin t) P hr.ne' ht 2 j
    rw [hev.deriv_eq, deriv_const]

end CFT.QuarticMaxwell
