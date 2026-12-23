/-
  鍵 K1（XI.2、後半）：L = −F²/4 + α(F²)² の作用から、磁荷をもつ静的球対称解を厳密に解く。

  計量 −N(r)²dt² + A(r)²dr² + r²dΩ² と磁荷 P の場に対して、Einstein 方程式
  G_ij = 8πG T_ij（16 成分全部、T_ij は作用の変分から出した応力）は
    1/A² = 1 − 2m/r + p²/r² − k/r⁶、NA = 定数、
    p² = 4πGP²、k = (32/5)πGαP⁴ = 2αp⁴/(5πG)
  とちょうど同値。だから k の符号は α の符号と同じになる。
  極限（f = f′ = 0）の半径 h では p² = h² + 5k/h⁴、m = h + 2k/h⁵ で、
    f(r) = (r − h)² (h⁵r⁴ − k(4r³ + 3hr² + 2h²r + h³)) / (h⁵r⁶)
  と因数分解できる。27α < 8π²G²P² なら極限解が存在し、r > h で f > 0。
  この h は外側の極限点（h⁶ > 10k）で、ただ一つ（`outer_extremal_unique`）。
  そこでは m < p（穏やかな WGC）も h < p（首が細くなる）も α > 0 とちょうど同値。
  α > 0 では内側（h⁶ < 10k）にも f = f′ = 0 の点があるが、そのすぐ外で f < 0 なので
  外の地平線ではない。内側の点では h⁶ < 4k のとき m > p になる（`inner_extremal_heavier`）。

  m は長さの次元の質量（m = G × 遠方で読む質量）、p は長さの次元の磁荷。単位は c = 1。
-/
import CFT.Quantum.QuarticMaxwellStress
import CFT.Quantum.SchwarzianDensityEnsembles
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

namespace CFT.QuarticMaxwell

set_option maxHeartbeats 0

open CFT.DiagonalMetricCurvature Real Set Filter Topology

/-- 計量関数 f(r) = 1 − 2m/r + p²/r² − k/r⁶（定義）。p2 は p² の値 -/
noncomputable def prof (m p2 k r : ℝ) : ℝ := 1 - 2 * m / r + p2 / r ^ 2 - k / r ^ 6

/-- f′ の式（定義）。微分との一致は `prof_deriv` -/
noncomputable def prof1 (m p2 k r : ℝ) : ℝ := 2 * m / r ^ 2 - 2 * p2 / r ^ 3 + 6 * k / r ^ 7

/-- f″ の式（定義）。微分との一致は `prof1_deriv` -/
noncomputable def prof2 (m p2 k r : ℝ) : ℝ := -(4 * m / r ^ 3) + 6 * p2 / r ^ 4 - 42 * k / r ^ 8

/-- 長さの次元の磁荷の 2 乗 p² = 4πGP²（定義） -/
noncomputable def pSq (G P : ℝ) : ℝ := 4 * π * G * P ^ 2

/-- 補正の係数 k = (32/5)πGαP⁴（定義）。Einstein 方程式から決まる値（`einstein_iff`） -/
noncomputable def kOf (G α P : ℝ) : ℝ := 32 * π * G * α * P ^ 4 / 5

/-- 補題（軽）：a/x^(n) の微分 -/
theorem inv_pow_deriv (a : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => a / x ^ (n + 1)) (-((n + 1 : ℝ) * a / r ^ (n + 2))) r := by
  have h := ((hasDerivAt_pow (n + 1) r).inv (pow_ne_zero (n + 1) hr)).const_mul a
  have hf : (fun x : ℝ => a / x ^ (n + 1)) = fun x : ℝ => a * (x ^ (n + 1))⁻¹ := by
    funext x; exact div_eq_mul_inv _ _
  rw [hf]
  refine h.congr_deriv ?_
  have e : (n + 1 - 1 : ℕ) = n := rfl
  rw [e]
  push_cast
  have h1 : r ^ (n + 1) ≠ 0 := pow_ne_zero _ hr
  have h2 : r ^ (n + 2) ≠ 0 := pow_ne_zero _ hr
  rw [mul_div_assoc', ← neg_div, div_eq_div_iff (pow_ne_zero 2 h1) h2]
  ring1

/-- 計算（軽）：f′。仮定：r ≠ 0 -/
theorem prof_deriv (m p2 k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (prof m p2 k) (prof1 m p2 k r) r := by
  have h1 := inv_pow_deriv (2 * m) 0 hr
  have h2 := inv_pow_deriv p2 1 hr
  have h3 := inv_pow_deriv k 5 hr
  have h := ((h1.const_sub 1).add h2).sub h3
  have hf : prof m p2 k = fun x : ℝ => 1 - 2 * m / x ^ (0 + 1) + p2 / x ^ (1 + 1) - k / x ^ (5 + 1) := by
    funext x
    simp only [prof, zero_add, pow_one, Nat.reduceAdd]
  rw [hf]
  refine h.congr_deriv ?_
  unfold prof1
  norm_num
  ring1

/-- 計算（軽）：f″。仮定：r ≠ 0 -/
theorem prof1_deriv (m p2 k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (prof1 m p2 k) (prof2 m p2 k r) r := by
  have h1 := inv_pow_deriv (2 * m) 1 hr
  have h2 := inv_pow_deriv (2 * p2) 2 hr
  have h3 := inv_pow_deriv (6 * k) 6 hr
  refine ((h1.sub h2).add h3).congr_deriv ?_
  unfold prof2
  norm_num
  ring1

/-! ### Einstein 方程式の成分 -/

/-- 実際の関数 N(r)、A(r) の Einstein テンソル（定義）。微分は `deriv` で取る -/
noncomputable def einF (N A : ℝ → ℝ) (r s c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  einsteinOf (diagMetric (sphH (N r) (A r) r s)) (diagInv (sphH (N r) (A r) r s))
    (sphJet (N r) (A r) r s c 0 (deriv N r) 0 (deriv A r) 0 1
      0 0 (deriv (deriv N) r) 0 0 (deriv (deriv A) r) 0 0 0).chr2
    (sphJet (N r) (A r) r s c 0 (deriv N r) 0 (deriv A r) 0 1
      0 0 (deriv (deriv N) r) 0 0 (deriv (deriv A) r) 0 0 0).dchr2

/-- r > a での Einstein 方程式 G_ij = 8πG T_ij の全成分（定義） -/
def Solves (G α P : ℝ) (N A : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ r, a < r → ∀ θ : ℝ, sin θ ≠ 0 → ∀ i j : Fin 4,
    einF N A r (sin θ) (cos θ) i j
      = 8 * π * G * stress α (diagMetric (sphH (N r) (A r) r (sin θ)))
          (diagInv (sphH (N r) (A r) r (sin θ))) (magF P (sin θ)) i j

section Algebra

variable (G α P N A r s c N1 A1 N2 A2 φ φ1 φ2 : ℝ)

/-- 静的な場合の Einstein テンソルの表（定義） -/
noncomputable def einTab : Fin 4 → Fin 4 → ℝ :=
  ![![(A ^ 3 * N ^ 2 - A * N ^ 2 + 2 * A1 * N ^ 2 * r) / (A ^ 3 * r ^ 2), 0, 0, 0],
    ![0, -(A ^ 2 * N ^ 3 - N ^ 3 - 2 * N ^ 2 * N1 * r) / (N ^ 3 * r ^ 2), 0, 0],
    ![0, 0, r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
      / (A ^ 3 * N ^ 3), 0],
    ![0, 0, 0, s ^ 2 * (r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
      / (A ^ 3 * N ^ 3))]]

/-- 補題（中）：静的な場合の `einSph` は表 `einTab` -/
theorem einSph_static :
    einSph N A r s c 0 N1 0 A1 0 1 0 0 N2 0 0 A2 0 0 0 = einTab N A r s N1 A1 N2 := by
  have h00 : (A ^ 3 * N ^ 2 + A ^ 3 * 0 ^ 2 + 2 * A ^ 2 * 0 * r * 0 - 2 * A * N ^ 2 * r * 0
      - A * N ^ 2 * 1 ^ 2 + 2 * A1 * N ^ 2 * r * 1) / (A ^ 3 * r ^ 2)
      = (A ^ 3 * N ^ 2 - A * N ^ 2 + 2 * A1 * N ^ 2 * r) / (A ^ 3 * r ^ 2) := by ring1
  have h01 : -2 * (A * N * 0 - A * N1 * 0 - 0 * N * 1) / (A * N * r) = 0 := by ring1
  have h11 : -(A ^ 2 * N ^ 3 + 2 * A ^ 2 * N * r * 0 + A ^ 2 * N * 0 ^ 2
      - 2 * A ^ 2 * 0 * r * 0 - N ^ 3 * 1 ^ 2 - 2 * N ^ 2 * N1 * r * 1) / (N ^ 3 * r ^ 2)
      = -(A ^ 2 * N ^ 3 - N ^ 3 - 2 * N ^ 2 * N1 * r) / (N ^ 3 * r ^ 2) := by ring1
  have h22 : -r * (A ^ 3 * N * 0 - A ^ 3 * 0 * 0 + A ^ 2 * 0 * N * 0 - A ^ 2 * 0 * 0 * r
      + A ^ 2 * 0 * N * r - A * N ^ 3 * 0 - A * N ^ 2 * N1 * 1 - A * N ^ 2 * N2 * r
      + A1 * N ^ 3 * 1 + A1 * N ^ 2 * N1 * r) / (A ^ 3 * N ^ 3)
      = r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
        / (A ^ 3 * N ^ 3) := by ring1
  have h33 := congrArg (fun z => s ^ 2 * z) h22
  funext i j
  have hz : (0 : ℝ) = 0 := rfl
  fin_cases i <;> fin_cases j
  exacts [h00, h01, hz, hz, h01, h11, hz, hz, hz, hz, h22, hz, hz, hz, hz, h33]

/-- 補題（軽）：L(2P²/r⁴) = −P²/(2r⁴) + 4αP⁴/r⁸ -/
theorem lag_mag :
    lag α (2 * P ^ 2 / r ^ 4) = -(P ^ 2 / (2 * r ^ 4)) + 4 * α * P ^ 4 / r ^ 8 := by
  have h8 : (r ^ 8)⁻¹ = (r ^ 4)⁻¹ * (r ^ 4)⁻¹ := by rw [← mul_inv, ← pow_add]
  unfold lag
  rw [div_eq_mul_inv, div_eq_mul_inv (4 * α * P ^ 4), h8]
  ring1

/-- 計算（中）：tt 成分から出る式。仮定：N, A, r ≠ 0 -/
theorem tt_reduce (L : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hr : r ≠ 0)
    (h : (A ^ 3 * N ^ 2 - A * N ^ 2 + 2 * A1 * N ^ 2 * r) / (A ^ 3 * r ^ 2)
      = 8 * π * G * (-N ^ 2 * L)) :
    A ^ 3 - A + 2 * A1 * r = -(8 * π * G) * L * A ^ 3 * r ^ 2 := by
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 2 hr))] at h
  refine mul_left_cancel₀ (pow_ne_zero 2 hN) ?_
  linear_combination h

/-- 計算（中）：rr 成分から出る式。仮定：N, A, r ≠ 0 -/
theorem rr_reduce (L : ℝ) (hN : N ≠ 0) (hr : r ≠ 0)
    (h : -(A ^ 2 * N ^ 3 - N ^ 3 - 2 * N ^ 2 * N1 * r) / (N ^ 3 * r ^ 2)
      = 8 * π * G * (A ^ 2 * L)) :
    -(A ^ 2 * N) + N + 2 * N1 * r = 8 * π * G * A ^ 2 * L * N * r ^ 2 := by
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hN) (pow_ne_zero 2 hr))] at h
  refine mul_left_cancel₀ (pow_ne_zero 2 hN) ?_
  linear_combination h

/-- 計算（中）：tt と rr を合わせると (NA)′ = 0。仮定：r ≠ 0 -/
theorem lapse_reduce (L : ℝ) (hr : r ≠ 0)
    (h1 : A ^ 3 - A + 2 * A1 * r = -(8 * π * G) * L * A ^ 3 * r ^ 2)
    (h2 : -(A ^ 2 * N) + N + 2 * N1 * r = 8 * π * G * A ^ 2 * L * N * r ^ 2) :
    N1 * A + N * A1 = 0 := by
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hr) ?_
  linear_combination N * h1 + A * h2

/-- 計算（中）：f の微分の関係があれば、表 `einTab` の 4 成分は応力に等しい。
    仮定：N, A, r ≠ 0、A²φ = 1、N′ = NA²φ′/2、A′ = −A³φ′/2、N″ の式、f の 2 本の微分方程式 -/
theorem components_of_profile (L T : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hr : r ≠ 0)
    (hφ : A ^ 2 * φ = 1) (e1 : N1 = N * A ^ 2 * φ1 / 2) (eA : A1 = -(A ^ 3 * φ1) / 2)
    (e2 : N2 = N * A ^ 2 * φ2 / 2 - N * A ^ 4 * φ1 ^ 2 / 4)
    (ode : 1 - φ - r * φ1 = -(8 * π * G) * L * r ^ 2)
    (ang : r ^ 2 * φ2 / 2 + r * φ1 = 8 * π * G * T) :
    (A ^ 3 * N ^ 2 - A * N ^ 2 + 2 * A1 * N ^ 2 * r) / (A ^ 3 * r ^ 2)
      = 8 * π * G * (-N ^ 2 * L) ∧
    -(A ^ 2 * N ^ 3 - N ^ 3 - 2 * N ^ 2 * N1 * r) / (N ^ 3 * r ^ 2) = 8 * π * G * (A ^ 2 * L) ∧
    r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
      / (A ^ 3 * N ^ 3) = 8 * π * G * T := by
  subst e1 eA e2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 2 hr))]
    linear_combination (A ^ 3 * N ^ 2) * ode + (A * N ^ 2) * hφ
  · rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hN) (pow_ne_zero 2 hr))]
    linear_combination (-(A ^ 2 * N ^ 3)) * ode - N ^ 3 * hφ
  · rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 3 hN))]
    linear_combination (A ^ 3 * N ^ 3) * ang

end Algebra

/-- 計算（中）：1 − f − rf′ = −8πG L r²（tt 成分の微分方程式）。仮定：r ≠ 0 -/
theorem prof_ode (G α P m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    1 - prof m (pSq G P) (kOf G α P) r - r * prof1 m (pSq G P) (kOf G α P) r
      = -(8 * π * G) * lag α (2 * P ^ 2 / r ^ 4) * r ^ 2 := by
  rw [lag_mag]
  unfold prof prof1 pSq kOf
  field_simp
  ring1

/-- 計算（中）：r²f″/2 + rf′ = 8πG T_θθ（角度の成分の微分方程式）。仮定：r ≠ 0 -/
theorem prof_ang (G α P m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * prof2 m (pSq G P) (kOf G α P) r / 2 + r * prof1 m (pSq G P) (kOf G α P) r
      = 8 * π * G * (r ^ 2 * lag α (2 * P ^ 2 / r ^ 4)
          + (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * (P ^ 2 / r ^ 2)) := by
  rw [lag_mag]
  unfold prof1 prof2 pSq kOf
  field_simp
  ring1

/-- 補題（軽）：半直線の上で微分が 0 の関数は定数 -/
theorem const_on_Ioi {f : ℝ → ℝ} {a : ℝ} (h : ∀ r, a < r → HasDerivAt f 0 r) {x y : ℝ}
    (hx : a < x) (hy : a < y) : f x = f y := by
  have hb := (convex_Ioi a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (f' := fun _ => (0 : ℝ)) (C := 0) (x := y) (y := x)
    (fun r hr => (h r hr).hasDerivWithinAt) (fun r _ => by simp) hy hx
  rw [zero_mul] at hb
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hb)

/-- 方程式から解へ（定理・重）：Einstein 方程式の tt と rr だけで f と NA が決まる。
    仮定：a ≥ 0、r > a で N, A は微分できて零でない -/
theorem profile_of_solves (G α P a : ℝ) (ha : 0 ≤ a) (N A : ℝ → ℝ)
    (hN0 : ∀ r, a < r → N r ≠ 0) (hA0 : ∀ r, a < r → A r ≠ 0)
    (hN : ∀ r, a < r → DifferentiableAt ℝ N r) (hA : ∀ r, a < r → DifferentiableAt ℝ A r)
    (hS : Solves G α P N A a) :
    ∃ m C : ℝ, C ≠ 0 ∧ ∀ r, a < r →
      ((A r) ^ 2)⁻¹ = prof m (pSq G P) (kOf G α P) r ∧ N r * A r = C := by
  have hr0 : ∀ r, a < r → r ≠ 0 := fun r hr => (lt_of_le_of_lt ha hr).ne'
  have hsin : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  have hcomp : ∀ r, a < r → ∀ i j : Fin 4,
      einTab (N r) (A r) r (sin (π / 2)) (deriv N r) (deriv A r) (deriv (deriv N) r) i j
        = 8 * π * G * (![![-(N r) ^ 2 * lag α (2 * P ^ 2 / r ^ 4), 0, 0, 0],
          ![0, (A r) ^ 2 * lag α (2 * P ^ 2 / r ^ 4), 0, 0],
          ![0, 0, r ^ 2 * lag α (2 * P ^ 2 / r ^ 4)
            + (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * (P ^ 2 / r ^ 2), 0],
          ![0, 0, 0, r ^ 2 * sin (π / 2) ^ 2 * lag α (2 * P ^ 2 / r ^ 4)
            + (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * (P ^ 2 * sin (π / 2) ^ 2 / r ^ 2)]] :
              Fin 4 → Fin 4 → ℝ) i j := by
    intro r hr i j
    have h := hS r hr (π / 2) hsin i j
    unfold einF at h
    rw [einsteinOf_sphJet (hN := hN0 r hr) (hA := hA0 r hr) (hR := hr0 r hr) (hs := hsin),
      einSph_static, stress_mag α (N r) (A r) r _ P (hr0 r hr) hsin] at h
    exact h
  have htt : ∀ r, a < r → (A r) ^ 3 - A r + 2 * deriv A r * r
      = -(8 * π * G) * lag α (2 * P ^ 2 / r ^ 4) * (A r) ^ 3 * r ^ 2 := fun r hr =>
    tt_reduce G (N r) (A r) r (deriv A r) _ (hN0 r hr) (hA0 r hr) (hr0 r hr) (hcomp r hr 0 0)
  have hrr : ∀ r, a < r → -((A r) ^ 2 * N r) + N r + 2 * deriv N r * r
      = 8 * π * G * (A r) ^ 2 * lag α (2 * P ^ 2 / r ^ 4) * N r * r ^ 2 := fun r hr =>
    rr_reduce G (N r) (A r) r (deriv N r) _ (hN0 r hr) (hr0 r hr) (hcomp r hr 1 1)
  -- NA は定数
  have hNA : ∀ r, a < r → HasDerivAt (fun x => N x * A x) 0 r := fun r hr =>
    ((hN r hr).hasDerivAt.mul (hA r hr).hasDerivAt).congr_deriv
      (lapse_reduce G (N r) (A r) r (deriv N r) (deriv A r) _ (hr0 r hr) (htt r hr) (hrr r hr))
  -- r(1 − 1/A²) + p²/r − k/r⁵ は定数
  have hu : ∀ r, a < r → HasDerivAt
      (fun x => x * (1 - ((A x) ^ 2)⁻¹) + pSq G P / x ^ (0 + 1) - kOf G α P / x ^ (4 + 1)) 0 r := by
    intro r hr
    have hA2 := (hA r hr).hasDerivAt.mul (hA r hr).hasDerivAt
    have hf : (fun x => ((A x) ^ 2)⁻¹) = fun x => (A x * A x)⁻¹ := by
      funext x; rw [pow_two]
    have hAA : A r * A r ≠ 0 := mul_ne_zero (hA0 r hr) (hA0 r hr)
    have h1 : HasDerivAt (fun x => ((A x) ^ 2)⁻¹)
        (-(deriv A r * A r + A r * deriv A r) / (A r * A r) ^ 2) r := by
      rw [hf]; exact hA2.inv hAA
    have h2 := (((hasDerivAt_id' r).mul (h1.const_sub 1)).add
      (inv_pow_deriv (pSq G P) 0 (hr0 r hr))).sub (inv_pow_deriv (kOf G α P) 4 (hr0 r hr))
    refine h2.congr_deriv ?_
    have hode := prof_ode G α P 0 (hr0 r hr)
    have ht := htt r hr
    have hA3 : (A r) ^ 3 * ((A r) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 (hA0 r hr))
    have e1 : 1 * (1 - ((A r) ^ 2)⁻¹)
        + r * -(-(deriv A r * A r + A r * deriv A r) / (A r * A r) ^ 2)
        = ((A r) ^ 3 - A r + 2 * deriv A r * r) * ((A r) ^ 3)⁻¹ := by
      have hAr := hA0 r hr
      field_simp
      ring1
    have e2 : -(8 * π * G) * lag α (2 * P ^ 2 / r ^ 4) * (A r) ^ 3 * r ^ 2 * ((A r) ^ 3)⁻¹
        = -(8 * π * G) * lag α (2 * P ^ 2 / r ^ 4) * r ^ 2 := by
      linear_combination (-(8 * π * G) * lag α (2 * P ^ 2 / r ^ 4) * r ^ 2) * hA3
    have e3 : 1 - prof 0 (pSq G P) (kOf G α P) r - r * prof1 0 (pSq G P) (kOf G α P) r
        = pSq G P / r ^ 2 - 5 * kOf G α P / r ^ 6 := by
      have hr' := hr0 r hr
      unfold prof prof1
      field_simp
      ring1
    rw [ht, e2] at e1
    show 1 * (1 - ((A r) ^ 2)⁻¹) + r * -(-(deriv A r * A r + A r * deriv A r) / (A r * A r) ^ 2)
      + -(((0 : ℕ) + 1 : ℝ) * pSq G P / r ^ (0 + 2))
      - -(((4 : ℕ) + 1 : ℝ) * kOf G α P / r ^ (4 + 2)) = 0
    rw [e1, ← hode, e3]
    push_cast
    norm_num
    ring1
  have ha1 : a < a + 1 := by linarith
  refine ⟨((a + 1) * (1 - ((A (a + 1)) ^ 2)⁻¹) + pSq G P / (a + 1) ^ (0 + 1)
      - kOf G α P / (a + 1) ^ (4 + 1)) / 2, N (a + 1) * A (a + 1),
    mul_ne_zero (hN0 _ ha1) (hA0 _ ha1), fun r hr => ⟨?_, const_on_Ioi hNA hr ha1⟩⟩
  have hc := const_on_Ioi hu hr ha1
  simp only at hc
  rw [← hc]
  generalize ((A r) ^ 2)⁻¹ = x
  have hr' := hr0 r hr
  unfold prof
  field_simp
  ring1

/-- 解から方程式へ（定理・重）：1/A² = f、NA = 定数 なら Einstein 方程式の 16 成分がすべて成り立つ。
    仮定：a ≥ 0、r > a で N, A は微分できて零でなく、N は 2 回微分できる -/
theorem solves_of_profile (G α P a m C : ℝ) (ha : 0 ≤ a) (N A : ℝ → ℝ)
    (hN0 : ∀ r, a < r → N r ≠ 0) (hA0 : ∀ r, a < r → A r ≠ 0)
    (hN : ∀ r, a < r → DifferentiableAt ℝ N r) (hA : ∀ r, a < r → DifferentiableAt ℝ A r)
    (hN' : ∀ r, a < r → DifferentiableAt ℝ (deriv N) r)
    (hf : ∀ r, a < r → ((A r) ^ 2)⁻¹ = prof m (pSq G P) (kOf G α P) r ∧ N r * A r = C) :
    Solves G α P N A a := by
  have hr0 : ∀ r, a < r → r ≠ 0 := fun r hr => (lt_of_le_of_lt ha hr).ne'
  have hA2 : ∀ r, a < r → (A r) ^ 2 * prof m (pSq G P) (kOf G α P) r = 1 := fun r hr => by
    rw [← (hf r hr).1]; exact mul_inv_cancel₀ (pow_ne_zero 2 (hA0 r hr))
  have hNN : ∀ r, a < r → N r * N r = C ^ 2 * prof m (pSq G P) (kOf G α P) r := fun r hr => by
    rw [← (hf r hr).2]
    linear_combination (-(N r) ^ 2) * hA2 r hr
  have hev : ∀ r, a < r → ∀ᶠ x in 𝓝 r, a < x := fun r hr => Ioi_mem_nhds hr
  have hd1 : ∀ r, a < r → deriv N r * N r + N r * deriv N r
      = C ^ 2 * prof1 m (pSq G P) (kOf G α P) r := by
    intro r hr
    have h1 := (hN r hr).hasDerivAt.mul (hN r hr).hasDerivAt
    have h2 := ((prof_deriv m (pSq G P) (kOf G α P) (hr0 r hr)).const_mul (C ^ 2)).congr_of_eventuallyEq
      (f₁ := fun x => N x * N x) ((hev r hr).mono fun x hx => hNN x hx)
    exact h1.unique h2
  have hd2 : ∀ r, a < r → deriv N r * deriv N r + N r * deriv (deriv N) r
      = C ^ 2 * prof2 m (pSq G P) (kOf G α P) r / 2 := by
    intro r hr
    have h1 := (hN r hr).hasDerivAt.mul (hN' r hr).hasDerivAt
    have h2 := (((prof1_deriv m (pSq G P) (kOf G α P) (hr0 r hr)).const_mul (C ^ 2)).div_const 2).congr_of_eventuallyEq
      (f₁ := fun x => N x * deriv N x) ((hev r hr).mono fun x hx => by
        show N x * deriv N x = C ^ 2 * prof1 m (pSq G P) (kOf G α P) x / 2
        linear_combination (hd1 x hx) / 2)
    exact h1.unique h2
  have hdA : ∀ r, a < r → deriv N r * A r + N r * deriv A r = 0 := by
    intro r hr
    have h1 := (hN r hr).hasDerivAt.mul (hA r hr).hasDerivAt
    have h2 := (hasDerivAt_const r C).congr_of_eventuallyEq
      (f₁ := fun x => N x * A x) ((hev r hr).mono fun x hx => (hf x hx).2)
    exact h1.unique h2
  intro r hr θ hθ i j
  have hn := hN0 r hr
  have hC : C ^ 2 = (N r) ^ 2 * (A r) ^ 2 := by rw [← (hf r hr).2]; ring1
  have e1 : deriv N r = N r * (A r) ^ 2 * prof1 m (pSq G P) (kOf G α P) r / 2 := by
    refine mul_left_cancel₀ hn ?_
    have h := hd1 r hr
    rw [hC] at h
    linear_combination h / 2
  have eA : deriv A r = -((A r) ^ 3 * prof1 m (pSq G P) (kOf G α P) r) / 2 := by
    refine mul_left_cancel₀ hn ?_
    have h := hdA r hr
    rw [e1] at h
    linear_combination h
  have e2 : deriv (deriv N) r = N r * (A r) ^ 2 * prof2 m (pSq G P) (kOf G α P) r / 2
      - N r * (A r) ^ 4 * prof1 m (pSq G P) (kOf G α P) r ^ 2 / 4 := by
    refine mul_left_cancel₀ hn ?_
    have h := hd2 r hr
    rw [hC, e1] at h
    linear_combination h
  obtain ⟨c0, c1, c2⟩ := components_of_profile G (N r) (A r) r (deriv N r) (deriv A r)
    (deriv (deriv N) r) (prof m (pSq G P) (kOf G α P) r) (prof1 m (pSq G P) (kOf G α P) r)
    (prof2 m (pSq G P) (kOf G α P) r) (lag α (2 * P ^ 2 / r ^ 4)) _ hn (hA0 r hr) (hr0 r hr)
    (hA2 r hr) e1 eA e2 (prof_ode G α P m (hr0 r hr)) (prof_ang G α P m (hr0 r hr))
  have c3 : sin θ ^ 2 * (r * (A r * N r ^ 2 * deriv N r + A r * N r ^ 2 * deriv (deriv N) r * r
      - deriv A r * N r ^ 3 - deriv A r * N r ^ 2 * deriv N r * r) / (A r ^ 3 * N r ^ 3))
      = 8 * π * G * (r ^ 2 * sin θ ^ 2 * lag α (2 * P ^ 2 / r ^ 4)
          + (1 - 8 * α * (2 * P ^ 2 / r ^ 4)) * (P ^ 2 * sin θ ^ 2 / r ^ 2)) := by
    rw [c2]; ring1
  have c4 : (0 : ℝ) = 8 * π * G * 0 := (mul_zero _).symm
  unfold einF
  rw [einsteinOf_sphJet (hN := hn) (hA := hA0 r hr) (hR := hr0 r hr) (hs := hθ),
    einSph_static, stress_mag α (N r) (A r) r _ P (hr0 r hr) hθ]
  fin_cases i <;> fin_cases j
  exacts [c0, c4, c4, c4, c4, c1, c4, c4, c4, c4, c2, c4, c4, c4, c4, c3]

/-- 作用から計量関数へ（定理・重）：Einstein 方程式の 16 成分 ⇔ 1/A² = 1 − 2m/r + p²/r² − k/r⁶ と NA = 定数。
    p² = 4πGP²、k = (32/5)πGαP⁴。仮定：a ≥ 0、r > a で N, A は零でなく微分でき、N は 2 回微分できる -/
theorem einstein_iff (G α P a : ℝ) (ha : 0 ≤ a) (N A : ℝ → ℝ)
    (hN0 : ∀ r, a < r → N r ≠ 0) (hA0 : ∀ r, a < r → A r ≠ 0)
    (hN : ∀ r, a < r → DifferentiableAt ℝ N r) (hA : ∀ r, a < r → DifferentiableAt ℝ A r)
    (hN' : ∀ r, a < r → DifferentiableAt ℝ (deriv N) r) :
    Solves G α P N A a ↔ ∃ m C : ℝ, C ≠ 0 ∧ ∀ r, a < r →
      ((A r) ^ 2)⁻¹ = prof m (pSq G P) (kOf G α P) r ∧ N r * A r = C :=
  ⟨profile_of_solves G α P a ha N A hN0 hA0 hN hA,
    fun ⟨m, C, _, h⟩ => solves_of_profile G α P a m C ha N A hN0 hA0 hN hA hN' h⟩

/-! ### 極限解 -/

/-- 計算（中）：極限の計量関数の因数分解。仮定：h, r ≠ 0 -/
theorem prof_factor (k : ℝ) {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) :
    prof (h + 2 * k / h ^ 5) (h ^ 2 + 5 * k / h ^ 4) k r
      = (r - h) ^ 2 * ((h ^ 5 * r ^ 4 - k * (4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3))
          / (h ^ 5 * r ^ 6)) := by
  unfold prof
  field_simp
  ring1

/-- 補題（中）：10k < h⁶ なら、地平線の外 r > h で f > 0 -/
theorem prof_pos (k : ℝ) {h r : ℝ} (hh : 0 < h) (hk : 10 * k < h ^ 6) (hr : h < r) :
    0 < prof (h + 2 * k / h ^ 5) (h ^ 2 + 5 * k / h ^ 4) k r := by
  have hr0 : 0 < r := hh.trans hr
  rw [prof_factor k hh.ne' hr0.ne']
  refine mul_pos (pow_pos (sub_pos.2 hr) 2) (div_pos ?_ (by positivity))
  have hB : 0 < 4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3 := by positivity
  have hB2 : 4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3 ≤ 10 * r ^ 3 := by
    have a1 : h * r ^ 2 ≤ r ^ 3 := by nlinarith [mul_pos (pow_pos hr0 2) (sub_pos.2 hr)]
    have a2 : h ^ 2 * r ≤ r ^ 3 := by
      nlinarith [mul_pos (mul_pos hr0 (sub_pos.2 hr)) (add_pos hr0 hh)]
    have a3 : h ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hh.le hr.le 3
    linarith
  have hh6 : 0 < h ^ 6 := pow_pos hh 6
  have h1 : 10 * (k * (4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3))
      < h ^ 6 * (4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3) := by
    have := mul_lt_mul_of_pos_right hk hB
    linarith
  have h2 : h ^ 6 * (4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3) ≤ h ^ 6 * (10 * r ^ 3) :=
    mul_le_mul_of_nonneg_left hB2 hh6.le
  have h3 : h ^ 6 * r ^ 3 ≤ h ^ 5 * r ^ 4 := by
    have h4 : 0 < h ^ 5 * r ^ 3 * (r - h) :=
      mul_pos (mul_pos (pow_pos hh 5) (pow_pos hr0 3)) (sub_pos.2 hr)
    have e : h ^ 5 * r ^ 3 * (r - h) = h ^ 5 * r ^ 4 - h ^ 6 * r ^ 3 := by ring1
    linarith
  linarith

/-- 極限の半径の存在（定理・中）：135k < 4p⁶ なら p² = h² + 5k/h⁴、10k < h⁶ をみたす h > 0 がある。
    x³ − p²x² = −5k の x ≥ (2/3)p² の側の根を中間値の定理でとる -/
theorem exists_extremal_radius (p2 k : ℝ) (hp : 0 < p2) (hk : 135 * k < 4 * p2 ^ 3) :
    ∃ h : ℝ, 0 < h ∧ p2 = h ^ 2 + 5 * k / h ^ 4 ∧ 10 * k < h ^ 6 := by
  have hp2 : 0 < p2 ^ 2 := pow_pos hp 2
  have hq : 0 ≤ 5 * |k| / p2 ^ 2 := by positivity
  have hle : 2 * p2 / 3 ≤ p2 + 5 * |k| / p2 ^ 2 := by linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - p2 * x ^ 2)
      (Icc (2 * p2 / 3) (p2 + 5 * |k| / p2 ^ 2)) := by fun_prop
  have hlow : (2 * p2 / 3) ^ 3 - p2 * (2 * p2 / 3) ^ 2 ≤ -(5 * k) := by
    have e : (2 * p2 / 3) ^ 3 - p2 * (2 * p2 / 3) ^ 2 = -(4 * p2 ^ 3 / 27) := by ring1
    rw [e]; linarith
  have hhigh : -(5 * k) ≤ (p2 + 5 * |k| / p2 ^ 2) ^ 3 - p2 * (p2 + 5 * |k| / p2 ^ 2) ^ 2 := by
    have hq2 : p2 ^ 2 * (5 * |k| / p2 ^ 2) = 5 * |k| := mul_div_cancel₀ _ hp2.ne'
    generalize 5 * |k| / p2 ^ 2 = q at hq hq2
    have e : (p2 + q) ^ 3 - p2 * (p2 + q) ^ 2 = p2 ^ 2 * q + (2 * p2 * q ^ 2 + q ^ 3) := by ring1
    have h1 : 0 ≤ 2 * p2 * q ^ 2 + q ^ 3 := by positivity
    have h2 : -k ≤ |k| := neg_le_abs k
    rw [e, hq2]; linarith
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hle hcont ⟨hlow, hhigh⟩
  have hxe' : x ^ 3 - p2 * x ^ 2 = -(5 * k) := hxe
  have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
  have hs2 : √x ^ 2 = x := sq_sqrt hx0.le
  have hs4 : √x ^ 4 = x ^ 2 := by
    calc √x ^ 4 = (√x ^ 2) ^ 2 := by ring1
      _ = x ^ 2 := by rw [hs2]
  have hs6 : √x ^ 6 = x ^ 3 := by
    calc √x ^ 6 = (√x ^ 2) ^ 3 := by ring1
      _ = x ^ 3 := by rw [hs2]
  refine ⟨√x, sqrt_pos.2 hx0, ?_, ?_⟩
  · rw [hs2, hs4]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have e : 5 * k / x ^ 2 = p2 - x := by
      rw [div_eq_iff hx2]; linear_combination hxe'
    rw [e]; ring1
  · rw [hs6]
    have h1 : (2 * p2 / 3) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hx.1 3
    have e : (2 * p2 / 3) ^ 3 = 8 * p2 ^ 3 / 27 := by ring1
    rw [e] at h1; linarith

/-- 符号の判定（定理・中）：極限解では m < p ⇔ k > 0、m = p ⇔ k = 0、h < p ⇔ k > 0。
    仮定：h, p > 0、10k < h⁶、p² = h² + 5k/h⁴ -/
theorem extremal_signs (p k : ℝ) {h : ℝ} (hh : 0 < h) (hp : 0 < p) (hk : 10 * k < h ^ 6)
    (hcrit : p ^ 2 = h ^ 2 + 5 * k / h ^ 4) :
    0 < h + 2 * k / h ^ 5 ∧ (h + 2 * k / h ^ 5 < p ↔ 0 < k) ∧ (h + 2 * k / h ^ 5 = p ↔ k = 0) ∧
      (h < p ↔ 0 < k) := by
  have h4 : 0 < h ^ 4 := pow_pos hh 4
  have h5 : 0 < h ^ 5 := pow_pos hh 5
  have h6 : 0 < h ^ 6 := pow_pos hh 6
  have h10 : 0 < h ^ 10 := pow_pos hh 10
  have hlow : 0 < h ^ 6 + 5 * k := by
    have e : h ^ 6 + 5 * k = h ^ 4 * (h ^ 2 + 5 * k / h ^ 4) := by
      rw [mul_add, mul_div_cancel₀ _ h4.ne']; ring1
    rw [e, ← hcrit]; positivity
  have hm : 0 < h + 2 * k / h ^ 5 := by
    have e : h + 2 * k / h ^ 5 = (h ^ 6 + 2 * k) / h ^ 5 := by
      rw [eq_div_iff h5.ne', add_mul, div_mul_cancel₀ _ h5.ne']; ring1
    rw [e]; exact div_pos (by linarith) h5
  have hD : 0 < (h ^ 6 - 4 * k) / h ^ 10 := div_pos (by linarith) h10
  have hsq : p ^ 2 - (h + 2 * k / h ^ 5) ^ 2 = k * ((h ^ 6 - 4 * k) / h ^ 10) := by
    rw [hcrit]
    have := hh.ne'
    field_simp
    ring1
  have hsq2 : p ^ 2 - h ^ 2 = k * (5 / h ^ 4) := by rw [hcrit]; ring1
  have hE : 0 < 5 / h ^ 4 := by positivity
  have lt_iff : ∀ x : ℝ, 0 < x → (x < p ↔ 0 < p ^ 2 - x ^ 2) := by
    intro x hx
    have e : p ^ 2 - x ^ 2 = (p - x) * (p + x) := by ring1
    rw [e]
    constructor
    · intro hl; exact mul_pos (sub_pos.2 hl) (add_pos hp hx)
    · intro hl; exact sub_pos.1 ((mul_pos_iff_of_pos_right (add_pos hp hx)).1 hl)
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [lt_iff _ hm, hsq]; exact mul_pos_iff_of_pos_right hD
  · constructor
    · intro he
      rw [he, sub_self] at hsq
      exact (mul_eq_zero.1 hsq.symm).resolve_right hD.ne'
    · intro h0
      rw [h0, zero_mul] at hsq
      have e : (p - (h + 2 * k / h ^ 5)) * (p + (h + 2 * k / h ^ 5)) = 0 := by
        rw [h0]; linear_combination hsq
      have := (mul_eq_zero.1 e).resolve_right (add_pos hp hm).ne'
      linarith
  · rw [lt_iff _ hh, hsq2]; exact mul_pos_iff_of_pos_right hE

/-- 補題（中）：f > 0 の範囲では N = √f、A = 1/√f が実際に Einstein 方程式の解。仮定：a ≥ 0 -/
theorem sqrt_solves (G α P a m : ℝ) (ha : 0 ≤ a)
    (hpos : ∀ r, a < r → 0 < prof m (pSq G P) (kOf G α P) r) :
    Solves G α P (fun r => √(prof m (pSq G P) (kOf G α P) r))
      (fun r => (√(prof m (pSq G P) (kOf G α P) r))⁻¹) a := by
  have hr0 : ∀ r, a < r → r ≠ 0 := fun r hr => (lt_of_le_of_lt ha hr).ne'
  have hs0 : ∀ r, a < r → √(prof m (pSq G P) (kOf G α P) r) ≠ 0 := fun r hr =>
    (sqrt_pos.2 (hpos r hr)).ne'
  have hd : ∀ r, a < r → HasDerivAt (fun r => √(prof m (pSq G P) (kOf G α P) r))
      (prof1 m (pSq G P) (kOf G α P) r / (2 * √(prof m (pSq G P) (kOf G α P) r))) r := fun r hr =>
    (prof_deriv m (pSq G P) (kOf G α P) (hr0 r hr)).sqrt (hpos r hr).ne'
  refine solves_of_profile G α P a m 1 ha _ _ hs0 (fun r hr => inv_ne_zero (hs0 r hr))
    (fun r hr => (hd r hr).differentiableAt)
    (fun r hr => ((hd r hr).inv (hs0 r hr)).differentiableAt) ?_ ?_
  · intro r hr
    have hq := (prof1_deriv m (pSq G P) (kOf G α P) (hr0 r hr)).div ((hd r hr).const_mul 2)
      (mul_ne_zero two_ne_zero (hs0 r hr))
    have hev : (deriv fun r => √(prof m (pSq G P) (kOf G α P) r)) =ᶠ[𝓝 r]
        fun r => prof1 m (pSq G P) (kOf G α P) r / (2 * √(prof m (pSq G P) (kOf G α P) r)) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact (hd x hx).deriv
    exact (hq.congr_of_eventuallyEq hev).differentiableAt
  · intro r hr
    refine ⟨?_, mul_inv_cancel₀ (hs0 r hr)⟩
    show ((√(prof m (pSq G P) (kOf G α P) r))⁻¹ ^ 2)⁻¹ = _
    rw [inv_pow, inv_inv, sq_sqrt (hpos r hr).le]

/-- 計算（軽）：r(1 − f)/2 → m（r → ∞）。m は遠方で読む質量（G × ADM 質量） -/
theorem mass_at_infinity (m p2 k : ℝ) :
    Tendsto (fun r : ℝ => r * (1 - prof m p2 k r) / 2) atTop (𝓝 m) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun r : ℝ => m - p2 / 2 * r⁻¹ + k / 2 * r⁻¹ ^ 5) atTop
      (𝓝 (m - p2 / 2 * 0 + k / 2 * 0 ^ 5)) :=
    (tendsto_const_nhds.sub (hi.const_mul (p2 / 2))).add ((hi.pow 5).const_mul (k / 2))
  have e : m - p2 / 2 * 0 + k / 2 * 0 ^ 5 = m := by norm_num
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hr' := hr.ne'
  unfold prof
  field_simp
  ring1

/-- 計算（中）：極限の地平線の近くで f/(r − h)² → (h⁶ − 10k)/h⁸。
    首は半径 h の球面と、曲率 −(h⁶ − 10k)/h⁸ の AdS₂ の積になる -/
theorem near_horizon (k : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun r : ℝ => prof (h + 2 * k / h ^ 5) (h ^ 2 + 5 * k / h ^ 4) k r / (r - h) ^ 2)
      (𝓝[≠] h) (𝓝 ((h ^ 6 - 10 * k) / h ^ 8)) := by
  have hc : ContinuousAt (fun r : ℝ =>
      (h ^ 5 * r ^ 4 - k * (4 * r ^ 3 + 3 * h * r ^ 2 + 2 * h ^ 2 * r + h ^ 3))
        / (h ^ 5 * r ^ 6)) h := by
    refine ContinuousAt.div ?_ ?_ (by positivity)
    · fun_prop
    · fun_prop
  have hv : (h ^ 5 * h ^ 4 - k * (4 * h ^ 3 + 3 * h * h ^ 2 + 2 * h ^ 2 * h + h ^ 3))
        / (h ^ 5 * h ^ 6) = (h ^ 6 - 10 * k) / h ^ 8 := by
    have := hh.ne'
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring1
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {h}ᶜ))
  rw [hv] at ht
  refine ht.congr' ?_
  have h1 : ∀ᶠ r in 𝓝[≠] h, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds hh)
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hne
  have hne' : (r - h) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hne)
  rw [prof_factor k hh.ne' (ne_of_gt hr), mul_div_cancel_left₀ _ hne']

/-- XI.2 の組立て（定理・重）：L = −F²/4 + α(F²)² と Einstein 方程式から、見出しの全節が出る。
    (1) 磁荷 P の静的球対称解は f = 1 − 2m/r + p²/r² − k/r⁶ だけ（p² = 4πGP²、k = 2αp⁴/(5πG)）。
    (2) 27α < 8π²G²P² なら極限解が存在する：f(h) = f′(h) = 0（⇔ m = M(r) の臨界点）、
        p² = h² + 5k/h⁴、m = h + 2k/h⁵、r > h で f > 0、N = √f・A = 1/√f は実際の解、
        遠方の質量は m、f/(r − h)² → (h⁶ − 10k)/h⁸ > 0（この極限から首の AdS₂ の曲率を読む）。
    (3) その外側の極限解で m < p ⇔ α > 0、h < p ⇔ α > 0、m = p ⇔ α = 0。
    仮定：G, P > 0。応力が作用の変分であることは `stress_from_action` -/
theorem xi2_headline (G P α : ℝ) (hG : 0 < G) (hP : 0 < P)
    (hα : 27 * α < 8 * π ^ 2 * G ^ 2 * P ^ 2) :
    (∀ (a : ℝ), 0 ≤ a → ∀ N A : ℝ → ℝ, (∀ r, a < r → N r ≠ 0) → (∀ r, a < r → A r ≠ 0) →
      (∀ r, a < r → DifferentiableAt ℝ N r) → (∀ r, a < r → DifferentiableAt ℝ A r) →
      (∀ r, a < r → DifferentiableAt ℝ (deriv N) r) →
      (Solves G α P N A a ↔ ∃ m C : ℝ, C ≠ 0 ∧ ∀ r, a < r →
        ((A r) ^ 2)⁻¹ = prof m (pSq G P) (kOf G α P) r ∧ N r * A r = C)) ∧
    ∃ p k m h : ℝ, 0 < p ∧ p ^ 2 = 4 * π * G * P ^ 2 ∧ k = 2 * α * p ^ 4 / (5 * π * G) ∧
      p ^ 2 = pSq G P ∧ k = kOf G α P ∧ 0 < h ∧
      prof m (p ^ 2) k h = 0 ∧ HasDerivAt (prof m (p ^ 2) k) 0 h ∧
      (m = h / 2 * (1 + p ^ 2 / h ^ 2 - k / h ^ 6) ∧
        1 / 2 - p ^ 2 / (2 * h ^ 2) + 5 * k / (2 * h ^ 6) = 0) ∧
      p ^ 2 = h ^ 2 + 5 * k / h ^ 4 ∧ m = h + 2 * k / h ^ 5 ∧
      (∀ r, h < r → 0 < prof m (p ^ 2) k r) ∧
      Solves G α P (fun r => √(prof m (p ^ 2) k r)) (fun r => (√(prof m (p ^ 2) k r))⁻¹) h ∧
      Tendsto (fun r : ℝ => r * (1 - prof m (p ^ 2) k r) / 2) atTop (𝓝 m) ∧
      Tendsto (fun r : ℝ => prof m (p ^ 2) k r / (r - h) ^ 2) (𝓝[≠] h)
        (𝓝 ((h ^ 6 - 10 * k) / h ^ 8)) ∧ 0 < (h ^ 6 - 10 * k) / h ^ 8 ∧
      (m < p ↔ 0 < α) ∧ (h < p ↔ 0 < α) ∧ (m = p ↔ α = 0) := by
  have hπ := pi_pos
  refine ⟨fun a ha N A h1 h2 h3 h4 h5 => einstein_iff G α P a ha N A h1 h2 h3 h4 h5, ?_⟩
  have hp2 : 0 < pSq G P := by unfold pSq; positivity
  have hk : 135 * kOf G α P < 4 * pSq G P ^ 3 := by
    have hc : 0 < 32 * π * G * P ^ 4 := by positivity
    have h := mul_lt_mul_of_pos_left hα hc
    have e1 : 135 * kOf G α P = 32 * π * G * P ^ 4 * (27 * α) := by unfold kOf; ring1
    have e2 : 4 * pSq G P ^ 3 = 32 * π * G * P ^ 4 * (8 * π ^ 2 * G ^ 2 * P ^ 2) := by
      unfold pSq; ring1
    rw [e1, e2]; exact h
  obtain ⟨h, hh, hcrit, hk10⟩ := exists_extremal_radius (pSq G P) (kOf G α P) hp2 hk
  have hpp : √(pSq G P) ^ 2 = pSq G P := sq_sqrt hp2.le
  have hp : 0 < √(pSq G P) := sqrt_pos.2 hp2
  have hkα : 0 < kOf G α P ↔ 0 < α := by
    have e : kOf G α P = α * (32 * π * G * P ^ 4 / 5) := by unfold kOf; ring1
    rw [e]; exact mul_pos_iff_of_pos_right (by positivity)
  have hkα0 : kOf G α P = 0 ↔ α = 0 := by
    have e : kOf G α P = α * (32 * π * G * P ^ 4 / 5) := by unfold kOf; ring1
    rw [e, mul_eq_zero]
    exact or_iff_left (by positivity : (0 : ℝ) < 32 * π * G * P ^ 4 / 5).ne'
  have hsg := extremal_signs (√(pSq G P)) (kOf G α P) hh hp hk10 (by rw [hpp]; exact hcrit)
  have hpos : ∀ r, h < r → 0 < prof (h + 2 * kOf G α P / h ^ 5) (pSq G P) (kOf G α P) r := by
    intro r hr
    rw [hcrit]; exact prof_pos (kOf G α P) hh hk10 hr
  have hfac := prof_factor (kOf G α P) hh.ne' hh.ne'
  rw [← hcrit, sub_self] at hfac
  have h0 : prof (h + 2 * kOf G α P / h ^ 5) (pSq G P) (kOf G α P) h = 0 := by
    rw [hfac]; ring1
  have h1 : prof1 (h + 2 * kOf G α P / h ^ 5) (pSq G P) (kOf G α P) h = 0 := by
    have := hh.ne'
    rw [hcrit]
    unfold prof1
    field_simp
    ring1
  refine ⟨√(pSq G P), kOf G α P, h + 2 * kOf G α P / h ^ 5, h, hp, hpp, ?_, hpp, rfl, hh, ?_⟩
  · have e : √(pSq G P) ^ 4 = pSq G P ^ 2 := by
      calc √(pSq G P) ^ 4 = (√(pSq G P) ^ 2) ^ 2 := by ring1
        _ = pSq G P ^ 2 := by rw [hpp]
    rw [e, eq_div_iff (by positivity)]
    unfold kOf pSq
    ring1
  · rw [hpp]
    refine ⟨h0, ?_, ?_, hcrit, rfl, hpos, sqrt_solves G α P h _ hh.le hpos,
      mass_at_infinity _ _ _, ?_, div_pos (by linarith) (pow_pos hh 8),
      hsg.2.1.trans hkα, hsg.2.2.2.trans hkα, hsg.2.2.1.trans hkα0⟩
    · have hd := prof_deriv (h + 2 * kOf G α P / h ^ 5) (pSq G P) (kOf G α P) hh.ne'
      rwa [h1] at hd
    · have hx := (CFT.FixDyn.extremal_iff_critical (h + 2 * kOf G α P / h ^ 5) (√(pSq G P))
        (kOf G α P) h hh.ne').mp (by rw [hpp]; exact ⟨h0, h1⟩)
      rwa [hpp] at hx
    · have hn := near_horizon (kOf G α P) hh
      rwa [← hcrit] at hn

/-- 外側の極限点の一意性（定理・中）：同じ p² と k に対して、p² = h² + 5k/h⁴ かつ 10k < h⁶ をみたす
    h > 0 はただ一つ。x = h² の関数 x³ − p²x² が x > (2/3)p² で増えることによる -/
theorem outer_extremal_unique (p2 k h h' : ℝ) (hh : 0 < h) (hh' : 0 < h')
    (e : p2 = h ^ 2 + 5 * k / h ^ 4) (e' : p2 = h' ^ 2 + 5 * k / h' ^ 4)
    (hk : 10 * k < h ^ 6) (hk' : 10 * k < h' ^ 6) : h = h' := by
  have hx : 0 < h ^ 2 := pow_pos hh 2
  have hy : 0 < h' ^ 2 := pow_pos hh' 2
  have c : p2 * h ^ 4 = h ^ 6 + 5 * k := by
    rw [e, add_mul, div_mul_cancel₀ _ (pow_pos hh 4).ne']; ring1
  have c' : p2 * h' ^ 4 = h' ^ 6 + 5 * k := by
    rw [e', add_mul, div_mul_cancel₀ _ (pow_pos hh' 4).ne']; ring1
  have b : 2 * p2 < 3 * h ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ (pow_pos hh 4).le
    have e1 : 2 * p2 * h ^ 4 = 2 * h ^ 6 + 10 * k := by linear_combination 2 * c
    have e2 : 3 * h ^ 2 * h ^ 4 = 3 * h ^ 6 := by ring1
    rw [e1, e2]; linarith
  have b' : 2 * p2 < 3 * h' ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ (pow_pos hh' 4).le
    have e1 : 2 * p2 * h' ^ 4 = 2 * h' ^ 6 + 10 * k := by linear_combination 2 * c'
    have e2 : 3 * h' ^ 2 * h' ^ 4 = 3 * h' ^ 6 := by ring1
    rw [e1, e2]; linarith
  have hfac : (h ^ 2 - h' ^ 2)
      * (h ^ 4 + h ^ 2 * h' ^ 2 + h' ^ 4 - p2 * (h ^ 2 + h' ^ 2)) = 0 := by
    linear_combination c' - c
  have hpos : 0 < h ^ 4 + h ^ 2 * h' ^ 2 + h' ^ 4 - p2 * (h ^ 2 + h' ^ 2) := by
    have q1 := mul_pos hx (sub_pos.2 b)
    have q2 := mul_pos hy (sub_pos.2 b')
    have q3 := mul_pos hx (sub_pos.2 b')
    have q4 := mul_pos hy (sub_pos.2 b)
    have id : 4 * (h ^ 4 + h ^ 2 * h' ^ 2 + h' ^ 4 - p2 * (h ^ 2 + h' ^ 2))
        = h ^ 2 * (3 * h ^ 2 - 2 * p2) + h' ^ 2 * (3 * h' ^ 2 - 2 * p2)
          + h ^ 2 * (3 * h' ^ 2 - 2 * p2) + h' ^ 2 * (3 * h ^ 2 - 2 * p2)
          + (h ^ 2 - h' ^ 2) ^ 2 := by ring1
    have q5 := sq_nonneg (h ^ 2 - h' ^ 2)
    linarith
  have h2 : h ^ 2 = h' ^ 2 := sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hpos.ne')
  have h3 : (h - h') * (h + h') = 0 := by linear_combination h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (add_pos hh hh').ne')

/-- 内側の極限点（定理・中）：k > 0 で h⁶ < 4k の極限点では m > p。
    見出しの m < p は外側の極限点（10k < h⁶）の主張であることを示す。仮定：h, p > 0 -/
theorem inner_extremal_heavier (p k h : ℝ) (hh : 0 < h) (hp : 0 < p) (hk : 0 < k) (hin : h ^ 6 < 4 * k)
    (hcrit : p ^ 2 = h ^ 2 + 5 * k / h ^ 4) : p < h + 2 * k / h ^ 5 := by
  have hm : 0 < h + 2 * k / h ^ 5 := by positivity
  have hsq : (h + 2 * k / h ^ 5) ^ 2 - p ^ 2 = k * ((4 * k - h ^ 6) / h ^ 10) := by
    rw [hcrit]
    have := hh.ne'
    field_simp
    ring1
  have hpos : 0 < k * ((4 * k - h ^ 6) / h ^ 10) :=
    mul_pos hk (div_pos (by linarith) (pow_pos hh 10))
  rw [← hsq] at hpos
  have e : (h + 2 * k / h ^ 5) ^ 2 - p ^ 2
      = (h + 2 * k / h ^ 5 - p) * (h + 2 * k / h ^ 5 + p) := by ring1
  rw [e] at hpos
  exact sub_pos.1 ((mul_pos_iff_of_pos_right (add_pos hm hp)).1 hpos)

end CFT.QuarticMaxwell
