/-
  近似の固有ベクトルから、最低固有値を下から押さえる補題（VII.4 の道具）。

  B は半正定値の対称な双線形形式、K は B について対称な線形作用素。
  φ = u + χ と分ける。u は近似の固有ベクトル（Ku ≈ λv、Kv ≈ λw、残りの大きさは c 倍）、χ は v・w・u と直交し、‖Kχ‖ ≥ g‖χ‖。
  このとき ‖Kφ‖² ≥ (λ² − δ − O(c²))‖φ‖²。残りが c = O(t²) なら、固有値の下からの評価の誤差は t⁴ になる。
  Kato の摂動論も、固有値の存在も使わない。
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CFT.QuasiMode

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {K : V →ₗ[ℝ] V}

/-- 補題（軽）：半正定値の形の Cauchy–Schwarz の不等式 -/
theorem cs (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) (x y : V) : B x y ^ 2 ≤ B x x * B y y := by
  have h : ∀ s : ℝ, 0 ≤ B y y * (s * s) + 2 * B x y * s + B x x := fun s => by
    have := hp (x + s • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [hs y x] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  linarith

/-- 補題（軽）：B(x, y) ≤ ab（B(x, x) ≤ a²、B(y, y) ≤ b²） -/
theorem cs_le (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) {x y : V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : B x x ≤ a ^ 2) (hy : B y y ≤ b ^ 2) : |B x y| ≤ a * b := by
  refine abs_le_of_sq_le_sq ((cs hs hp x y).trans ?_) (mul_nonneg ha hb)
  rw [mul_pow]
  exact mul_le_mul hx hy (hp y) (sq_nonneg a)

/-- 定理（中・主）：近似の固有ベクトルからの下からの評価 -/
theorem lower_bound (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) {u v w χ : V} {l c d g θ : ℝ}
    (hK : B (K v) χ = B v (K χ)) (hl : 0 ≤ l) (hc : 0 ≤ c) (hg : 0 < g) (hθ : 0 < θ)
    (huχ : B u χ = 0) (hwχ : B w χ = 0)
    (hu : B (K u - l • v) (K u - l • v) ≤ c ^ 2 * B u u) (hv : B (K v - l • w) (K v - l • w) ≤ c ^ 2 * B u u)
    (hlow : (l ^ 2 - d) * B u u ≤ B (K u) (K u)) (hgap : g ^ 2 * B χ χ ≤ B (K χ) (K χ))
    (hθg : l ^ 2 ≤ (1 - θ) * g ^ 2) (hd : 0 ≤ d) (hθ1 : θ ≤ 1) :
    (l ^ 2 - d - (l / g + 1) ^ 2 * c ^ 2 / θ) * B (u + χ) (u + χ) ≤ B (K (u + χ)) (K (u + χ)) := by
  set U := √(B u u)
  set X := √(B χ χ)
  set Y := √(B (K χ) (K χ))
  have eU : U ^ 2 = B u u := Real.sq_sqrt (hp u)
  have eX : X ^ 2 = B χ χ := Real.sq_sqrt (hp χ)
  have eY : Y ^ 2 = B (K χ) (K χ) := Real.sq_sqrt (hp _)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have gX : g * X ≤ Y := abs_le_of_sq_le_sq' (by rw [mul_pow, eX, eY]; exact hgap) hY |>.2
  have k1 : |B (K v - l • w) χ| ≤ (c * U) * X :=
    cs_le hs hp (mul_nonneg hc hU) hX (by rw [mul_pow, eU]; exact hv) eX.ge
  have k2 : |B (K u - l • v) (K χ)| ≤ (c * U) * Y :=
    cs_le hs hp (mul_nonneg hc hU) hY (by rw [mul_pow, eU]; exact hu) eY.ge
  have cross : B (K u) (K χ) = l * B (K v - l • w) χ + B (K u - l • v) (K χ) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hwχ, hK]
    ring
  have hXY : X ≤ Y / g := by rw [le_div_iff₀ hg]; linarith
  have hcr : -((l / g + 1) * c * U * Y) ≤ B (K u) (K χ) := by
    have a1 : l * ((c * U) * X) ≤ l / g * c * U * Y := by
      calc l * ((c * U) * X) ≤ l * ((c * U) * (Y / g)) := by gcongr
        _ = l / g * c * U * Y := by ring
    have a2 : l * |B (K v - l • w) χ| ≤ l * ((c * U) * X) := mul_le_mul_of_nonneg_left k1 hl
    have a3 : -(l * |B (K v - l • w) χ|) ≤ l * B (K v - l • w) χ := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (B (K v - l • w) χ)) hl
      linarith
    have a4 := neg_abs_le (B (K u - l • v) (K χ))
    rw [cross]
    nlinarith
  have e1 : B (u + χ) (u + χ) = U ^ 2 + X ^ 2 := by
    simp only [map_add, LinearMap.add_apply, hs χ u, huχ, eU, eX]
    ring
  have e2 : B (K (u + χ)) (K (u + χ)) = B (K u) (K u) + 2 * B (K u) (K χ) + Y ^ 2 := by
    simp only [map_add, LinearMap.add_apply, hs (K χ) (K u), eY]
    ring
  set M := (l / g + 1) * c
  have hM : (l / g + 1) ^ 2 * c ^ 2 / θ = M ^ 2 / θ := by simp only [M]; ring
  have young : 2 * (M * U * Y) ≤ θ * Y ^ 2 + M ^ 2 / θ * U ^ 2 := by
    have h : θ * Y ^ 2 + M ^ 2 / θ * U ^ 2 - 2 * (M * U * Y) = (θ * Y - M * U) ^ 2 / θ := by
      field_simp
      ring
    have : 0 ≤ (θ * Y - M * U) ^ 2 / θ := by positivity
    linarith
  have gY : (1 - θ) * (g ^ 2 * X ^ 2) ≤ (1 - θ) * Y ^ 2 :=
    mul_le_mul_of_nonneg_left (by rw [eX, eY]; exact hgap) (by linarith)
  have hX2 : (l ^ 2 - d - M ^ 2 / θ) * X ^ 2 ≤ (1 - θ) * g ^ 2 * X ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg X)
    have : 0 ≤ M ^ 2 / θ := by positivity
    linarith
  rw [e1, e2, hM]
  rw [← eU] at hlow
  have hcr' : -(M * U * Y) ≤ B (K u) (K χ) := hcr
  nlinarith

end CFT.QuasiMode
