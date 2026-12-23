/-
  鍵 K1（XI.5、前半）：dyon のゲージ場から、場の強さ・Yang–Mills 方程式・ディラトンの方程式を計算する。

  SU(2) のゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = u dt + cos θ dφ（W, u は x だけの関数）を、
  静的な計量 −N²dt² + A²dx² + R²dΩ² の上に置く。作用は
    ∫√(−g)[ (∂φ)² の項 −(1/8πG)(∂φ)² − (1/4g²)e^{−2φ}F² ]、l² = 4πG/g²。
  * Yang–Mills 方程式 D_i(√(−g)e^{−2φ}F^{a ij}) = 0 の 12 成分 ⇔ W の式と u の式（Gauss の法則）。
  * W = 0 では、ディラトンの方程式は (NR²φ′/A)′ = (NA/2R²) dV/dφ、
    V = p²/x + q²x、x = e^{2φ}、p = l、q = lQ（Q は保存する電荷）。同じ V が応力の全成分にも出る。
  * E·B に当たる量は l²E·B = x·pq/R⁴。
-/
import CFT.Quantum.YangMillsAnsatzStress
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.DyonNeck

set_option maxHeartbeats 0

open CFT.DiagonalMetricCurvature CFT.YMAnsatz Real Filter Topology

/-- dyon のゲージ場 A^a_i（定義）。座標は (t, x, θ, φ)、s = sin θ、c = cos θ -/
def dyA (W u s c : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, W, 0], ![0, 0, 0, W * s], ![u, 0, 0, c]]

/-- ∂_iA^a_j の表（定義）。実際の偏微分であることは `dydA_realized` -/
def dydA (W Wx ux s c : ℝ) : Fin 4 → Fin 3 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, Wx, 0], ![0, 0, 0, Wx * s], ![ux, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, W * c], ![0, 0, 0, -s]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- 計算（軽）：`dydA` は実際の偏微分（x と θ の向き。t と φ にはよらない） -/
theorem dydA_realized {W u : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x)
    (hu : DifferentiableAt ℝ u x) (θ : ℝ) (a : Fin 3) (j : Fin 4) :
    HasDerivAt (fun y => dyA (W y) (u y) (sin θ) (cos θ) a j)
      (dydA (W x) (deriv W x) (deriv u x) (sin θ) (cos θ) 1 a j) x ∧
    HasDerivAt (fun t => dyA (W x) (u x) (sin t) (cos t) a j)
      (dydA (W x) (deriv W x) (deriv u x) (sin θ) (cos θ) 2 a j) θ := by
  have z : ∀ c y : ℝ, HasDerivAt (fun _ : ℝ => c) 0 y := fun c y => hasDerivAt_const y c
  constructor
  · fin_cases a <;> fin_cases j
    exacts [z _ _, z _ _, hW.hasDerivAt, z _ _, z _ _, z _ _, z _ _,
      hW.hasDerivAt.mul_const (sin θ), hu.hasDerivAt, z _ _, z _ _, z _ _]
  · fin_cases a <;> fin_cases j
    exacts [z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _,
      (hasDerivAt_sin θ).const_mul (W x), z _ _, z _ _, z _ _, hasDerivAt_cos θ]

/-- 場の強さ F^a_ij = ∂_iA^a_j − ∂_jA^a_i + ε_abc A^b_i A^c_j（定義） -/
def dyF (W Wx u ux s c : ℝ) (a : Fin 3) (i j : Fin 4) : ℝ :=
  dydA W Wx ux s c i a j - dydA W Wx ux s c j a i
    + ∑ b, ∑ d, eps a b d * dyA W u s c b i * dyA W u s c d j

/-- 場の強さの表（定義） -/
def dyFt (W Wx u ux s : ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, -(W * u * s)], ![0, 0, Wx, 0], ![0, -Wx, 0, 0], ![W * u * s, 0, 0, 0]],
    ![![0, 0, W * u, 0], ![0, 0, 0, Wx * s], ![-(W * u), 0, 0, 0], ![0, -(Wx * s), 0, 0]],
    ![![0, -ux, 0, 0], ![ux, 0, 0, 0], ![0, 0, 0, -((1 - W ^ 2) * s)], ![0, 0, (1 - W ^ 2) * s, 0]]]

/-- 計算（中）：場の強さは表 `dyFt` に等しい -/
theorem dyF_eq (W Wx u ux s c : ℝ) : dyF W Wx u ux s c = dyFt W Wx u ux s := by
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [dyF, dyFt, dydA, dyA, eps, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -neg_inj] <;> ring1

/-! ### Yang–Mills 方程式 -/

/-- 密度 √(−g)e^{−2φ}F^{a ij}（定義）。√(−g) = NAR² sin θ、e = e^{−2φ} の値 -/
noncomputable def dyD (N A R e W Wx u ux s c : ℝ) (a : Fin 3) (i j : Fin 4) : ℝ :=
  N * A * R ^ 2 * s * e
    * ((sphH N A R s i)⁻¹ * (sphH N A R s j)⁻¹ * dyF W Wx u ux s c a i j)

/-- 密度の表（定義）。P = eNW′/A、E = eAWu/N、U = eR²u′/(NA)、M = eNA(1 − W²)/R² -/
def dyDt (P E U M s : ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, E], ![0, 0, P * s, 0], ![0, -(P * s), 0, 0], ![-E, 0, 0, 0]],
    ![![0, 0, -(E * s), 0], ![0, 0, 0, P], ![E * s, 0, 0, 0], ![0, -P, 0, 0]],
    ![![0, U * s, 0, 0], ![-(U * s), 0, 0, 0], ![0, 0, 0, -M], ![0, 0, M, 0]]]

/-- 計算（中）：密度は表 `dyDt` に等しい。仮定：N, A, R, sin θ ≠ 0 -/
theorem dyD_eq (N A R e W Wx u ux s c : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) :
    dyD N A R e W Wx u ux s c
      = dyDt (e * N * Wx / A) (e * A * W * u / N) (e * R ^ 2 * ux / (N * A))
          (e * N * A * (1 - W ^ 2) / R ^ 2) s := by
  funext a i j
  unfold dyD
  rw [dyF_eq]
  have z : ∀ a b : ℝ, a * (b * 0) = 0 := fun a b => by ring1
  have k1 : N * A * R ^ 2 * s * e * ((-N ^ 2)⁻¹ * (R ^ 2 * s ^ 2)⁻¹ * -(W * u * s))
      = e * A * W * u / N := by field_simp; ring1
  have k2 : N * A * R ^ 2 * s * e * ((A ^ 2)⁻¹ * (R ^ 2)⁻¹ * Wx) = e * N * Wx / A * s := by
    field_simp; ring1
  have k3 : N * A * R ^ 2 * s * e * ((-N ^ 2)⁻¹ * (R ^ 2)⁻¹ * (W * u)) = -(e * A * W * u / N * s) := by
    field_simp; ring1
  have k4 : N * A * R ^ 2 * s * e * ((A ^ 2)⁻¹ * (R ^ 2 * s ^ 2)⁻¹ * (Wx * s)) = e * N * Wx / A := by
    field_simp; ring1
  have k5 : N * A * R ^ 2 * s * e * ((-N ^ 2)⁻¹ * (A ^ 2)⁻¹ * -ux) = e * R ^ 2 * ux / (N * A) * s := by
    field_simp; ring1
  have k6 : N * A * R ^ 2 * s * e * ((R ^ 2)⁻¹ * (R ^ 2 * s ^ 2)⁻¹ * -((1 - W ^ 2) * s))
      = -(e * N * A * (1 - W ^ 2) / R ^ 2) := by field_simp; ring1
  have flip : ∀ {v a b F X : ℝ}, v * (a * b * F) = X → v * (b * a * -F) = -X := by
    intro v a b F X h; rw [← h]; ring1
  have flip' : ∀ {v a b F X : ℝ}, v * (a * b * -F) = X → v * (b * a * F) = -X := by
    intro v a b F X h; rw [← h]; ring1
  have flip2 : ∀ {v a b F X : ℝ}, v * (a * b * -F) = -X → v * (b * a * F) = X := by
    intro v a b F X h; have := flip' h; rwa [neg_neg] at this
  have flip3 : ∀ {v a b F X : ℝ}, v * (a * b * F) = -X → v * (b * a * -F) = X := by
    intro v a b F X h; have := flip h; rwa [neg_neg] at this
  fin_cases a
  · fin_cases i <;> fin_cases j
    exacts [z _ _, z _ _, z _ _, k1, z _ _, z _ _, k2, z _ _, z _ _, flip k2, z _ _, z _ _,
      flip' k1, z _ _, z _ _, z _ _]
  · fin_cases i <;> fin_cases j
    exacts [z _ _, z _ _, k3, z _ _, z _ _, z _ _, z _ _, k4, flip3 k3, z _ _, z _ _, z _ _,
      z _ _, flip k4, z _ _, z _ _]
  · fin_cases i <;> fin_cases j
    exacts [z _ _, k5, z _ _, z _ _, flip' k5, z _ _, z _ _, z _ _, z _ _, z _ _, z _ _, k6,
      z _ _, z _ _, flip2 k6, z _ _]

/-- 実際の関数の密度（定義）。φ は `f` と書く -/
noncomputable def dyDf (N A R W u f : ℝ → ℝ) (x θ : ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  dyD (N x) (A x) (R x) (exp (-(2 * f x))) (W x) (deriv W x) (u x) (deriv u x) (sin θ) (cos θ)

/-- Yang–Mills 方程式の左辺 ∂_i(√(−g)e^{−2φ}F^{a ij}) + ε_abc A^b_i √(−g)e^{−2φ}F^{c ij}（定義）。
    場は t と φ によらないので、微分は x と θ の向きだけ -/
noncomputable def ymRes (N A R W u f : ℝ → ℝ) (x θ : ℝ) (a : Fin 3) (j : Fin 4) : ℝ :=
  deriv (fun y => dyDf N A R W u f y θ a 1 j) x + deriv (fun t => dyDf N A R W u f x t a 2 j) θ
    + ∑ i, ∑ b, ∑ d, eps a b d * dyA (W x) (u x) (sin θ) (cos θ) b i * dyDf N A R W u f x θ d i j

/-- P = e^{−2φ}NW′/A（定義） -/
noncomputable def pW (N A W f : ℝ → ℝ) (y : ℝ) : ℝ := exp (-(2 * f y)) * N y * deriv W y / A y

/-- U = e^{−2φ}R²u′/(NA)：電荷の密度（定義） -/
noncomputable def pU (N A R u f : ℝ → ℝ) (y : ℝ) : ℝ :=
  exp (-(2 * f y)) * R y ^ 2 * deriv u y / (N y * A y)

/-- W の方程式の左辺（定義） -/
noncomputable def resW (N A R W u f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (pW N A W f) x + exp (-(2 * f x)) * A x * W x * u x / N x * u x
    + exp (-(2 * f x)) * N x * A x * (1 - W x ^ 2) / R x ^ 2 * W x

/-- Gauss の法則の左辺（定義） -/
noncomputable def resU (N A R W u f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (exp (-(2 * f x)) * A x * W x * u x / N x) * W x - deriv (pU N A R u f) x

/-- Yang–Mills の成分（定理・重）：12 成分は W の式と Gauss の法則だけ。ほかの 9 成分は恒等的に 0。
    仮定：S は開集合で、その上で N, A, R ≠ 0、sin θ ≠ 0 -/
theorem ymRes_table {S : Set ℝ} (hS : IsOpen S) {N A R : ℝ → ℝ} (W u f : ℝ → ℝ)
    (hN : ∀ y ∈ S, N y ≠ 0) (hA : ∀ y ∈ S, A y ≠ 0) (hR : ∀ y ∈ S, R y ≠ 0)
    {x θ : ℝ} (hx : x ∈ S) (hθ : sin θ ≠ 0) (a : Fin 3) (j : Fin 4) :
    ymRes N A R W u f x θ a j
      = (![![0, 0, resW N A R W u f x * sin θ, 0], ![0, 0, 0, resW N A R W u f x],
          ![resU N A R W u f x * sin θ, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a j := by
  have hD : ∀ y ∈ S, ∀ t, sin t ≠ 0 → dyDf N A R W u f y t
      = dyDt (pW N A W f y) (exp (-(2 * f y)) * A y * W y * u y / N y) (pU N A R u f y)
          (exp (-(2 * f y)) * N y * A y * (1 - W y ^ 2) / R y ^ 2) (sin t) := fun y hy t ht =>
    dyD_eq _ _ _ _ _ _ _ _ _ _ (hN y hy) (hA y hy) (hR y hy) ht
  have hx1 : deriv (fun y => dyDf N A R W u f y θ a 1 j) x
      = (![![0, 0, deriv (pW N A W f) x * sin θ, 0], ![0, 0, 0, deriv (pW N A W f) x],
          ![-(deriv (pU N A R u f) x * sin θ), 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a j := by
    have hev : (fun y => dyDf N A R W u f y θ a 1 j) =ᶠ[𝓝 x] fun y =>
        dyDt (pW N A W f y) (exp (-(2 * f y)) * A y * W y * u y / N y) (pU N A R u f y)
          (exp (-(2 * f y)) * N y * A y * (1 - W y ^ 2) / R y ^ 2) (sin θ) a 1 j := by
      filter_upwards [hS.mem_nhds hx] with y hy
      rw [hD y hy θ hθ]
    rw [hev.deriv_eq]
    have z : deriv (fun _ : ℝ => (0 : ℝ)) x = 0 := deriv_const x 0
    have e1 : deriv (fun y => pW N A W f y * sin θ) x = deriv (pW N A W f) x * sin θ :=
      deriv_mul_const_field (sin θ)
    have e2 : deriv (fun y => -(pU N A R u f y * sin θ)) x = -(deriv (pU N A R u f) x * sin θ) := by
      rw [deriv.neg]; exact congrArg Neg.neg (deriv_mul_const_field (sin θ))
    fin_cases a <;> fin_cases j
    exacts [z, z, e1, z, z, z, z, rfl, e2, z, z, z]
  have hθ1 : deriv (fun t => dyDf N A R W u f x t a 2 j) θ
      = (![![0, -(pW N A W f x * cos θ), 0, 0],
          ![exp (-(2 * f x)) * A x * W x * u x / N x * cos θ, 0, 0, 0],
          ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a j := by
    have hev : (fun t => dyDf N A R W u f x t a 2 j) =ᶠ[𝓝 θ] fun t =>
        dyDt (pW N A W f x) (exp (-(2 * f x)) * A x * W x * u x / N x) (pU N A R u f x)
          (exp (-(2 * f x)) * N x * A x * (1 - W x ^ 2) / R x ^ 2) (sin t) a 2 j := by
      filter_upwards [continuous_sin.continuousAt.eventually_ne hθ] with t ht
      rw [hD x hx t ht]
    rw [hev.deriv_eq]
    have z : ∀ c : ℝ, deriv (fun _ : ℝ => c) θ = 0 := fun c => deriv_const θ c
    have e1 : ∀ c : ℝ, deriv (fun t => c * sin t) θ = c * cos θ := fun c =>
      ((hasDerivAt_sin θ).const_mul c).deriv
    have e2 : ∀ c : ℝ, deriv (fun t => -(c * sin t)) θ = -(c * cos θ) := fun c =>
      (((hasDerivAt_sin θ).const_mul c).neg).deriv
    fin_cases a <;> fin_cases j
    exacts [z _, e2 _, z _, z _, e1 _, z _, z _, z _, z _, z _, z _, z _]
  unfold ymRes
  rw [hx1, hθ1, hD x hx θ hθ]
  unfold resW resU
  generalize deriv (pW N A W f) x = P'
  generalize deriv (pU N A R u f) x = U'
  generalize pW N A W f x = P
  generalize pU N A R u f x = U
  generalize exp (-(2 * f x)) * A x * W x * u x / N x = E
  generalize exp (-(2 * f x)) * N x * A x * (1 - W x ^ 2) / R x ^ 2 = M
  generalize sin θ = s
  generalize cos θ = c
  generalize W x = w
  generalize u x = v
  fin_cases a <;> fin_cases j <;>
    simp [dyA, dyDt, eps, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -neg_inj] <;> ring1

/-- Yang–Mills 方程式（定理・中）：すべての角度・すべての成分 ⇔ W の式と Gauss の法則。
    仮定：S は開集合で、その上で N, A, R ≠ 0。微分は `deriv` なので、滑らかな場に対して意味をもつ -/
theorem ym_iff {S : Set ℝ} (hS : IsOpen S) {N A R : ℝ → ℝ} (W u f : ℝ → ℝ)
    (hN : ∀ y ∈ S, N y ≠ 0) (hA : ∀ y ∈ S, A y ≠ 0) (hR : ∀ y ∈ S, R y ≠ 0) {x : ℝ} (hx : x ∈ S) :
    (∀ θ, sin θ ≠ 0 → ∀ a j, ymRes N A R W u f x θ a j = 0) ↔
      resW N A R W u f x = 0 ∧ resU N A R W u f x = 0 := by
  have h2 : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  constructor
  · intro h
    have a1 := h _ h2 1 3
    have a2 := h _ h2 2 0
    rw [ymRes_table hS W u f hN hA hR hx h2] at a1 a2
    exact ⟨a1, (mul_eq_zero.1 (show resU N A R W u f x * sin (π / 2) = 0 from a2)).resolve_right h2⟩
  · rintro ⟨h1, h3⟩ θ hθ a j
    rw [ymRes_table hS W u f hN hA hR hx hθ, h1, h3, zero_mul]
    fin_cases a <;> fin_cases j <;> rfl

/-! ### W = 0 の応力と F² -/

/-- 計算（中）：W = 0 の dyon の K_ij の表。仮定：R, sin θ ≠ 0 -/
theorem dyK_zero (N A R ux u s c : ℝ) (hR : R ≠ 0) (hs : s ≠ 0) :
    ymK (diagInv (sphH N A R s)) (dyF 0 0 u ux s c)
      = ![![ux ^ 2 / A ^ 2, 0, 0, 0], ![0, -(ux ^ 2 / N ^ 2), 0, 0], ![0, 0, 1 / R ^ 2, 0],
          ![0, 0, 0, s ^ 2 / R ^ 2]] := by
  have hF : dyF 0 0 u ux s c = ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, -ux, 0, 0], ![ux, 0, 0, 0], ![0, 0, 0, -s], ![0, 0, s, 0]]] := by
    rw [dyF_eq]
    funext a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [dyFt]
  rw [hF]
  funext i j
  rw [ymK_diag, Fin.sum_univ_three]
  simp only [Fin.sum_univ_four]
  have z4 : ∀ a b c d : ℝ, (a * 0 * 0 + b * 0 * 0 + c * 0 * 0 + d * 0 * 0)
      + (a * 0 * 0 + b * 0 * 0 + c * 0 * 0 + d * 0 * 0) = 0 := by intros; ring1
  have hs2 : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  have k0 : ∀ a c d : ℝ, (a * 0 * 0 + (A ^ 2)⁻¹ * 0 * 0 + c * 0 * 0 + d * 0 * 0)
      + (a * 0 * 0 + (A ^ 2)⁻¹ * 0 * 0 + c * 0 * 0 + d * 0 * 0)
      + (a * 0 * 0 + (A ^ 2)⁻¹ * -ux * -ux + c * 0 * 0 + d * 0 * 0) = ux ^ 2 / A ^ 2 := by
    intros; rw [div_eq_mul_inv]; ring1
  have k1 : ∀ b c d : ℝ, ((-N ^ 2)⁻¹ * 0 * 0 + b * 0 * 0 + c * 0 * 0 + d * 0 * 0)
      + ((-N ^ 2)⁻¹ * 0 * 0 + b * 0 * 0 + c * 0 * 0 + d * 0 * 0)
      + ((-N ^ 2)⁻¹ * ux * ux + b * 0 * 0 + c * 0 * 0 + d * 0 * 0) = -(ux ^ 2 / N ^ 2) := by
    intros; rw [div_eq_mul_inv, inv_neg]; ring1
  have k2 : ∀ a b c : ℝ, (a * 0 * 0 + b * 0 * 0 + c * 0 * 0 + (R ^ 2 * s ^ 2)⁻¹ * 0 * 0)
      + (a * 0 * 0 + b * 0 * 0 + c * 0 * 0 + (R ^ 2 * s ^ 2)⁻¹ * 0 * 0)
      + (a * 0 * 0 + b * 0 * 0 + c * 0 * 0 + (R ^ 2 * s ^ 2)⁻¹ * -s * -s) = 1 / R ^ 2 := by
    intros; rw [mul_inv, one_div]; linear_combination (R ^ 2)⁻¹ * hs2
  have k3 : ∀ a b d : ℝ, (a * 0 * 0 + b * 0 * 0 + (R ^ 2)⁻¹ * 0 * 0 + d * 0 * 0)
      + (a * 0 * 0 + b * 0 * 0 + (R ^ 2)⁻¹ * 0 * 0 + d * 0 * 0)
      + (a * 0 * 0 + b * 0 * 0 + (R ^ 2)⁻¹ * s * s + d * 0 * 0) = s ^ 2 / R ^ 2 := by
    intros; rw [div_eq_mul_inv]; ring1
  fin_cases i <;> fin_cases j <;>
    first
    | (simp; done)
    | exact k0 _ _ _
    | exact k1 _ _ _
    | exact k2 _ _ _
    | exact k3 _ _ _

/-- 計算（中）：W = 0 では F² = 2/R⁴ − 2u′²/(N²A²)。仮定：R, sin θ ≠ 0 -/
theorem dyFsq_zero (N A R ux u s c : ℝ) (hR : R ≠ 0) (hs : s ≠ 0) :
    ymFsq (diagInv (sphH N A R s)) (dyF 0 0 u ux s c)
      = 2 / R ^ 4 - 2 * ux ^ 2 / (N ^ 2 * A ^ 2) := by
  have hd : ∀ i, ∑ j, diagInv (sphH N A R s) i j * ymK (diagInv (sphH N A R s)) (dyF 0 0 u ux s c) i j
      = (sphH N A R s i)⁻¹ * ymK (diagInv (sphH N A R s)) (dyF 0 0 u ux s c) i i := by
    intro i
    simp [diagInv, Finset.sum_ite_eq, ite_mul]
  unfold ymFsq
  simp only [hd]
  rw [dyK_zero N A R ux u s c hR hs, Fin.sum_univ_four]
  show (-N ^ 2)⁻¹ * (ux ^ 2 / A ^ 2) + (A ^ 2)⁻¹ * -(ux ^ 2 / N ^ 2) + (R ^ 2)⁻¹ * (1 / R ^ 2)
    + (R ^ 2 * s ^ 2)⁻¹ * (s ^ 2 / R ^ 2) = _
  have hs2 : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs)
  have h4 : (R ^ 4)⁻¹ = (R ^ 2)⁻¹ * (R ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, h4]
  linear_combination ((R ^ 2)⁻¹ * (R ^ 2)⁻¹) * hs2

/-- 計算（中）：W = 0 の応力は対角で、(N², −A², R², R² sin²θ) × ½(1/R⁴ + u′²/(N²A²))。
    仮定：N, A, R, sin θ ≠ 0 -/
theorem dyT_zero (N A R ux u s c : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) :
    ymT (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) (dyF 0 0 u ux s c)
      = ![![N ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2), 0, 0, 0],
          ![0, -A ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2), 0, 0],
          ![0, 0, R ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2), 0],
          ![0, 0, 0, R ^ 2 * s ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2)]] := by
  funext i j
  unfold ymT
  rw [dyFsq_zero N A R ux u s c hR hs, dyK_zero N A R ux u s c hR hs]
  have z : ∀ q : ℝ, 0 - 1 / 4 * 0 * q = 0 := fun q => by ring1
  have k0 : ux ^ 2 / A ^ 2 - 1 / 4 * -N ^ 2 * (2 / R ^ 4 - 2 * ux ^ 2 / (N ^ 2 * A ^ 2))
      = N ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2) := by field_simp; ring1
  have k1 : -(ux ^ 2 / N ^ 2) - 1 / 4 * A ^ 2 * (2 / R ^ 4 - 2 * ux ^ 2 / (N ^ 2 * A ^ 2))
      = -A ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2) := by field_simp; ring1
  have k2 : 1 / R ^ 2 - 1 / 4 * R ^ 2 * (2 / R ^ 4 - 2 * ux ^ 2 / (N ^ 2 * A ^ 2))
      = R ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2) := by field_simp; ring1
  have k3 : s ^ 2 / R ^ 2 - 1 / 4 * (R ^ 2 * s ^ 2) * (2 / R ^ 4 - 2 * ux ^ 2 / (N ^ 2 * A ^ 2))
      = R ^ 2 * s ^ 2 * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2) := by field_simp; ring1
  fin_cases i <;> fin_cases j
  exacts [k0, z _, z _, z _, z _, k1, z _, z _, z _, z _, k2, z _, z _, z _, z _, k3]

/-! ### ディラトンの方程式と有効ポテンシャル -/

/-- φ の入る部分のラグランジアン（8πG 倍、sin θ で割ったもの、定義）：
    −(NR²/A)φ′² − (l²/2)NAR² e^{−2φ}F²。v は φ′ の値、Fs は F² の値 -/
noncomputable def dilL (l N A R Fs φ v : ℝ) : ℝ :=
  -(N * R ^ 2 / A) * v ^ 2 - l ^ 2 / 2 * (N * A * R ^ 2) * exp (-(2 * φ)) * Fs

/-- 計算（軽）：∂L/∂φ′ と ∂L/∂φ -/
theorem dilL_partials (l N A R Fs φ v : ℝ) :
    HasDerivAt (fun w => dilL l N A R Fs φ w) (-2 * (N * R ^ 2 / A * v)) v ∧
    HasDerivAt (fun ψ => dilL l N A R Fs ψ v) (l ^ 2 * (N * A * R ^ 2) * exp (-(2 * φ)) * Fs) φ := by
  constructor
  · refine (((hasDerivAt_pow 2 v).const_mul (-(N * R ^ 2 / A))).sub_const _).congr_deriv ?_
    norm_num
    ring1
  · have h1 : HasDerivAt (fun ψ : ℝ => exp (-(2 * ψ))) (exp (-(2 * φ)) * -(2 * 1)) φ :=
      (((hasDerivAt_id' φ).const_mul 2).neg).exp
    refine (((h1.const_mul (l ^ 2 / 2 * (N * A * R ^ 2))).mul_const Fs).const_sub _).congr_deriv ?_
    ring1

/-- ディラトンの方程式（定義）：Euler–Lagrange の式 (∂L/∂φ′)′ = ∂L/∂φ。
    偏微分の式は `dilL_partials`。F² はゲージ場から計算した値（sin θ = 1 で代表） -/
def DilEq (l : ℝ) (N A R W u f : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv (fun y => -2 * (N y * R y ^ 2 / A y * deriv f y)) x
    = l ^ 2 * (N x * A x * R x ^ 2) * exp (-(2 * f x))
        * ymFsq (diagInv (sphH (N x) (A x) (R x) 1)) (dyF (W x) (deriv W x) (u x) (deriv u x) 1 0)

/-- 有効ポテンシャル V(φ) = p²/x + q²x、x = e^{2φ}（定義） -/
noncomputable def Veff (p q φ : ℝ) : ℝ := p ^ 2 / exp (2 * φ) + q ^ 2 * exp (2 * φ)

/-- 計算（軽）：dV/dφ = 2(q²x − p²/x) -/
theorem Veff_deriv (p q φ : ℝ) :
    HasDerivAt (Veff p q) (2 * (q ^ 2 * exp (2 * φ) - p ^ 2 / exp (2 * φ))) φ := by
  have hE : ∀ ψ : ℝ, p ^ 2 / exp (2 * ψ) = p ^ 2 * exp (-(2 * ψ)) := fun ψ => by
    rw [exp_neg, div_eq_mul_inv]
  have h1 : HasDerivAt (fun ψ : ℝ => exp (-(2 * ψ))) (exp (-(2 * φ)) * -(2 * 1)) φ :=
    (((hasDerivAt_id' φ).const_mul 2).neg).exp
  have h2 : HasDerivAt (fun ψ : ℝ => exp (2 * ψ)) (exp (2 * φ) * (2 * 1)) φ :=
    ((hasDerivAt_id' φ).const_mul 2).exp
  have hf : Veff p q = fun ψ => p ^ 2 * exp (-(2 * ψ)) + q ^ 2 * exp (2 * ψ) := by
    funext ψ; unfold Veff; rw [hE]
  rw [hf, hE]
  refine ((h1.const_mul (p ^ 2)).add (h2.const_mul (q ^ 2))).congr_deriv ?_
  ring1

/-- 有効ポテンシャルの導出（定理・中）：W = 0 で電荷が Q（`pU` の値）のとき、
    ディラトンの方程式 ⇔ (NR²φ′/A)′ = (NA/2R²) dV/dφ、p = l、q = lQ。仮定：N, A, R ≠ 0（点 x） -/
theorem dilaton_effective_potential (l Q : ℝ) {N A R W u f : ℝ → ℝ} {x : ℝ}
    (hN : N x ≠ 0) (hA : A x ≠ 0) (hR : R x ≠ 0) (hW : W x = 0) (hW' : deriv W x = 0)
    (hQ : pU N A R u f x = Q) :
    DilEq l N A R W u f x ↔
      deriv (fun y => N y * R y ^ 2 / A y * deriv f y) x
        = N x * A x / (2 * R x ^ 2) * deriv (Veff l (l * Q)) (f x) := by
  unfold DilEq
  rw [hW, hW', dyFsq_zero _ _ _ _ _ _ _ hR one_ne_zero, deriv_const_mul_field, (Veff_deriv l (l * Q) (f x)).deriv]
  have hX : exp (2 * f x) ≠ 0 := (exp_pos _).ne'
  have hu : deriv u x = Q * exp (2 * f x) * (N x * A x) / R x ^ 2 := by
    rw [← hQ]
    unfold pU
    rw [exp_neg]
    field_simp
    ring1
  have e : l ^ 2 * (N x * A x * R x ^ 2) * exp (-(2 * f x))
        * (2 / R x ^ 4 - 2 * deriv u x ^ 2 / (N x ^ 2 * A x ^ 2))
      = -2 * (N x * A x / (2 * R x ^ 2)
          * (2 * ((l * Q) ^ 2 * exp (2 * f x) - l ^ 2 / exp (2 * f x)))) := by
    rw [hu, exp_neg]
    field_simp
    ring1
  rw [e]
  constructor
  · intro h; linarith
  · intro h; rw [h]

/-- 応力も同じポテンシャル（定理・中）：W = 0 で電荷 Q のとき、Einstein 方程式の右辺 2l²e^{−2φ}T_ij は
    V/R⁴ × diag(N², −A², R², R² sin²θ)。仮定：N, A, R, sin θ ≠ 0 -/
theorem source_effective_potential (l Q N A R φ u ux s c : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) (hQ : exp (-(2 * φ)) * R ^ 2 * ux / (N * A) = Q) (i j : Fin 4) :
    2 * l ^ 2 * exp (-(2 * φ))
        * ymT (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) (dyF 0 0 u ux s c) i j
      = Veff l (l * Q) φ / R ^ 4
        * (![![N ^ 2, 0, 0, 0], ![0, -A ^ 2, 0, 0], ![0, 0, R ^ 2, 0], ![0, 0, 0, R ^ 2 * s ^ 2]]
            : Fin 4 → Fin 4 → ℝ) i j := by
  have hX : exp (2 * φ) ≠ 0 := (exp_pos _).ne'
  have key : 2 * l ^ 2 * exp (-(2 * φ)) * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2)
      = Veff l (l * Q) φ / R ^ 4 := by
    unfold Veff
    rw [← hQ, exp_neg]
    field_simp
    ring1
  rw [dyT_zero N A R ux u s c hN hA hR hs]
  have z : ∀ a b : ℝ, a * 0 = b * 0 := fun a b => by ring1
  have k : ∀ g : ℝ, 2 * l ^ 2 * exp (-(2 * φ)) * (g * ((1 / R ^ 4 + ux ^ 2 / (N ^ 2 * A ^ 2)) / 2))
      = Veff l (l * Q) φ / R ^ 4 * g := fun g => by rw [← key]; ring1
  fin_cases i <;> fin_cases j
  exacts [k _, z _ _, z _ _, z _ _, z _ _, k _, z _ _, z _ _, z _ _, z _ _, k _, z _ _,
    z _ _, z _ _, z _ _, k _]

/-! ### E·B -/

/-- (1/8)ε^{ijkl}F^a_ij F^a_kl（定義）：F_01F_23 − F_02F_13 + F_03F_12 の a についての和 -/
def pontryagin (F : Fin 3 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a, (F a 0 1 * F a 2 3 - F a 0 2 * F a 1 3 + F a 0 3 * F a 1 2)

/-- 計算（中）：W があるときも含めて (1/8)εFF = sin θ((1 − W²)u′ − 2WuW′) -/
theorem pontryagin_dyon (W Wx u ux s c : ℝ) :
    pontryagin (dyF W Wx u ux s c) = s * ((1 - W ^ 2) * ux - 2 * W * u * Wx) := by
  rw [dyF_eq]
  unfold pontryagin
  rw [Fin.sum_univ_three]
  show (0 * 0 - 0 * 0 + -(W * u * s) * Wx) + (0 * 0 - W * u * (Wx * s) + 0 * 0)
    + (-ux * -((1 - W ^ 2) * s) - 0 * 0 + 0 * 0) = _
  ring1

/-- E·B の係数（定理・中）：W = 0 で電荷 Q のとき、l²E·B = x·pq/R⁴（x = e^{2φ}、p = l、q = lQ）。
    ここでは E·B を (1/8)εFF/√(−g)（E_i = F_{0i} の約束）と書く。E_i = F_{i0} の約束では符号が逆になる。仮定：N, A, R, sin θ ≠ 0 -/
theorem dyon_EB (l Q N A R φ u ux s c : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0)
    (hQ : exp (-(2 * φ)) * R ^ 2 * ux / (N * A) = Q) :
    l ^ 2 * (pontryagin (dyF 0 0 u ux s c) / (N * A * R ^ 2 * s))
      = exp (2 * φ) * (l * (l * Q) / R ^ 4) := by
  have hX : exp (2 * φ) ≠ 0 := (exp_pos _).ne'
  rw [pontryagin_dyon, ← hQ, exp_neg]
  field_simp
  ring1

end CFT.DyonNeck
