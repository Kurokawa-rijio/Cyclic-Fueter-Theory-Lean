/-
  鍵 K1（X.11-B・X.11）：S³ の左不変な枠 e^a を、超球座標 (χ, θ, φ) の実際の関数として作る。

  U = cos χ + sin χ n·(iσ)、n = (sin θ cos φ, sin θ sin φ, cos θ) のとき、dU U⁻¹ = iσ^a e^a で（四元数の単位 −iσ^a で書けば U⁻¹dU の形。向きの取り方だけの違い）
    e_χ = n、 e_θ = sin χ cos χ ∂_θn − sin²χ n × ∂_θn、 e_φ = sin χ cos χ ∂_φn − sin²χ n × ∂_φn。
  示すこと（微分はすべて実際の微分）：
  * 微分の表 ∂_i e^a_j（`frame_chi`・`frame_theta`・`frame_phi`）
  * de^a = −ε_abc e^b ∧ e^c、つまり ∂_i e^a_j − ∂_j e^a_i = −2 (e_i × e_j)^a（`frame_curl`）
  * Σ_a e^a_i e^a_j = diag(1, sin²χ, sin²χ sin²θ)（`frame_orth`）：S³ の計量
  * e_i × e_j は残りの枠に比例（`frame_cof_*`）、余閉 ∂_i(√h h^ij e^a_j) = 0（`frame_div`、sin θ を掛けた形）
  文献との対応：左不変形式の構造方程式（Maurer–Cartan）。ここでは座標の計算だけで示し、群の一般論は使わない。
-/
import CFT.Quantum.YangMillsAnsatzStress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.UniformEYM -- 一様な Einstein–Yang–Mills

open Real CFT.YMAnsatz

/-- 3 次元の外積 (u × v)^a = ε_abc u^b v^c（定義） -/
def cr (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- 補題（軽）：ε_abc u^b v^c = (u × v)^a -/
theorem eps_sum (u v : Fin 3 → ℝ) (a : Fin 3) : ∑ b, ∑ d, eps a b d * u b * v d = cr u v a := by
  simp only [Fin.sum_univ_three]
  fin_cases a
  · show 0 * u 0 * v 0 + 0 * u 0 * v 1 + 0 * u 0 * v 2 + (0 * u 1 * v 0 + 0 * u 1 * v 1 + 1 * u 1 * v 2)
      + (0 * u 2 * v 0 + -1 * u 2 * v 1 + 0 * u 2 * v 2) = u 1 * v 2 - u 2 * v 1
    ring1
  · show 0 * u 0 * v 0 + 0 * u 0 * v 1 + -1 * u 0 * v 2 + (0 * u 1 * v 0 + 0 * u 1 * v 1 + 0 * u 1 * v 2)
      + (1 * u 2 * v 0 + 0 * u 2 * v 1 + 0 * u 2 * v 2) = u 2 * v 0 - u 0 * v 2
    ring1
  · show 0 * u 0 * v 0 + 1 * u 0 * v 1 + 0 * u 0 * v 2 + (-1 * u 1 * v 0 + 0 * u 1 * v 1 + 0 * u 1 * v 2)
      + (0 * u 2 * v 0 + 0 * u 2 * v 1 + 0 * u 2 * v 2) = u 0 * v 1 - u 1 * v 0
    ring1

/-- 補題（軽）：外積の双線形性 (k u) × (m v) = k m (u × v) -/
theorem cr_smul (k m : ℝ) (u v : Fin 3 → ℝ) (a : Fin 3) :
    cr (fun b => k * u b) (fun d => m * v d) a = k * m * cr u v a := by
  fin_cases a
  · show k * u 1 * (m * v 2) - k * u 2 * (m * v 1) = k * m * (u 1 * v 2 - u 2 * v 1)
    ring1
  · show k * u 2 * (m * v 0) - k * u 0 * (m * v 2) = k * m * (u 2 * v 0 - u 0 * v 2)
    ring1
  · show k * u 0 * (m * v 1) - k * u 1 * (m * v 0) = k * m * (u 0 * v 1 - u 1 * v 0)
    ring1

/-- 補題（軽）：v × u = −(u × v) -/
theorem cr_anti (u v : Fin 3 → ℝ) (a : Fin 3) : cr v u a = -cr u v a := by
  fin_cases a
  · show v 1 * u 2 - v 2 * u 1 = -(u 1 * v 2 - u 2 * v 1)
    ring1
  · show v 2 * u 0 - v 0 * u 2 = -(u 2 * v 0 - u 0 * v 2)
    ring1
  · show v 0 * u 1 - v 1 * u 0 = -(u 0 * v 1 - u 1 * v 0)
    ring1

/-- 補題（軽）：u × u = 0 -/
theorem cr_self (u : Fin 3 → ℝ) (a : Fin 3) : cr u u a = 0 := by
  have h := cr_anti u u a
  linarith

/-- 補題（軽）：0 × v = 0 -/
theorem cr_zero_left (v : Fin 3 → ℝ) (a : Fin 3) : cr (fun _ => 0) v a = 0 := by
  fin_cases a
  · show 0 * v 2 - 0 * v 1 = 0
    ring1
  · show 0 * v 0 - 0 * v 2 = 0
    ring1
  · show 0 * v 1 - 0 * v 0 = 0
    ring1

/-- 補題（軽）：u × 0 = 0 -/
theorem cr_zero_right (u : Fin 3 → ℝ) (a : Fin 3) : cr u (fun _ => 0) a = 0 := by
  rw [cr_anti, cr_zero_left, neg_zero]

/-! ### 枠とその微分 -/

/-- 枠の表 e_i^a（定義）。S = sin χ、C = cos χ、s = sin θ、c = cos θ、p = sin φ、q = cos φ -/
def frameT (S C s c p q : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![s * q, s * p, c],
    ![S * S * p + S * C * c * q, -(S * S * q) + S * C * c * p, -(S * C * s)],
    ![S * S * s * c * q - S * C * s * p, S * C * s * q + S * S * s * c * p, -(S * S * s * s)]]

/-- 枠の微分の表 ∂_k e_i^a（定義） -/
def dframeT (S C s c p q : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0],
    ![C * C * c * q - S * S * c * q + 2 * S * C * p, C * C * c * p - S * S * c * p - 2 * S * C * q, S * S * s - C * C * s],
    ![S * S * s * p - C * C * s * p + 2 * S * C * s * c * q, C * C * s * q - S * S * s * q + 2 * S * C * s * c * p, -(2 * S * C * s * s)]],
   ![![c * q, c * p, -(s)],
    ![-(S * C * s * q), -(S * C * s * p), -(S * C * c)],
    ![S * S * c * c * q - S * S * s * s * q - S * C * c * p, S * S * c * c * p - S * S * s * s * p + S * C * c * q, -(2 * S * S * s * c)]],
   ![![-(s * p), s * q, 0],
    ![S * S * q - S * C * c * p, S * S * p + S * C * c * q, 0],
    ![-(S * C * s * q) - S * S * s * c * p, S * S * s * c * q - S * C * s * p, 0]]]

/-- S³ の左不変な枠 e_i^a(χ, θ, φ)（定義） -/
noncomputable def frame (i a : Fin 3) (χ θ φ : ℝ) : ℝ :=
  frameT (sin χ) (cos χ) (sin θ) (cos θ) (sin φ) (cos φ) i a

/-- 微分の表（定義）。実際の微分であることは `frame_chi`・`frame_theta`・`frame_phi` -/
noncomputable def dframe (k i a : Fin 3) (χ θ φ : ℝ) : ℝ :=
  dframeT (sin χ) (cos χ) (sin θ) (cos θ) (sin φ) (cos φ) k i a

/-- 計算（中）：∂_χ e^a_i は表 `dframe` の値（実際の微分） -/
theorem frame_chi (i a : Fin 3) (χ θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => frame i a t θ φ) (dframe 0 i a χ θ φ) χ := by
  have hs := Real.hasDerivAt_sin χ
  have hc := Real.hasDerivAt_cos χ
  have k := fun c : ℝ => hasDerivAt_const χ c
  fin_cases i <;> fin_cases a
  · show HasDerivAt (fun t : ℝ => (sin θ) * (cos φ))
      (0) χ
    exact ((k (sin θ)).mul (k (cos φ))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin θ) * (sin φ))
      (0) χ
    exact ((k (sin θ)).mul (k (sin φ))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (cos θ))
      (0) χ
    exact (k (cos θ)).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin t) * (sin t) * (sin φ) + (sin t) * (cos t) * (cos θ) * (cos φ))
      ((cos χ) * (cos χ) * (cos θ) * (cos φ) - (sin χ) * (sin χ) * (cos θ) * (cos φ) + 2 * (sin χ) * (cos χ) * (sin φ)) χ
    exact (((hs.mul hs).mul (k (sin φ))).add (((hs.mul hc).mul (k (cos θ))).mul (k (cos φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin t) * (sin t) * (cos φ)) + (sin t) * (cos t) * (cos θ) * (sin φ))
      ((cos χ) * (cos χ) * (cos θ) * (sin φ) - (sin χ) * (sin χ) * (cos θ) * (sin φ) - 2 * (sin χ) * (cos χ) * (cos φ)) χ
    exact ((((hs.mul hs).mul (k (cos φ))).neg).add (((hs.mul hc).mul (k (cos θ))).mul (k (sin φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin t) * (cos t) * (sin θ)))
      ((sin χ) * (sin χ) * (sin θ) - (cos χ) * (cos χ) * (sin θ)) χ
    exact (((hs.mul hc).mul (k (sin θ))).neg).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin t) * (sin t) * (sin θ) * (cos θ) * (cos φ) - (sin t) * (cos t) * (sin θ) * (sin φ))
      ((sin χ) * (sin χ) * (sin θ) * (sin φ) - (cos χ) * (cos χ) * (sin θ) * (sin φ) + 2 * (sin χ) * (cos χ) * (sin θ) * (cos θ) * (cos φ)) χ
    exact (((((hs.mul hs).mul (k (sin θ))).mul (k (cos θ))).mul (k (cos φ))).sub (((hs.mul hc).mul (k (sin θ))).mul (k (sin φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin t) * (cos t) * (sin θ) * (cos φ) + (sin t) * (sin t) * (sin θ) * (cos θ) * (sin φ))
      ((cos χ) * (cos χ) * (sin θ) * (cos φ) - (sin χ) * (sin χ) * (sin θ) * (cos φ) + 2 * (sin χ) * (cos χ) * (sin θ) * (cos θ) * (sin φ)) χ
    exact ((((hs.mul hc).mul (k (sin θ))).mul (k (cos φ))).add ((((hs.mul hs).mul (k (sin θ))).mul (k (cos θ))).mul (k (sin φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin t) * (sin t) * (sin θ) * (sin θ)))
      (-(2 * (sin χ) * (cos χ) * (sin θ) * (sin θ))) χ
    exact ((((hs.mul hs).mul (k (sin θ))).mul (k (sin θ))).neg).congr_deriv (by (try beta_reduce); ring1)

/-- 計算（中）：∂_θ e^a_i は表 `dframe` の値（実際の微分） -/
theorem frame_theta (i a : Fin 3) (χ θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => frame i a χ t φ) (dframe 1 i a χ θ φ) θ := by
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have k := fun c : ℝ => hasDerivAt_const θ c
  fin_cases i <;> fin_cases a
  · show HasDerivAt (fun t : ℝ => (sin t) * (cos φ))
      ((cos θ) * (cos φ)) θ
    exact (hs.mul (k (cos φ))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin t) * (sin φ))
      ((cos θ) * (sin φ)) θ
    exact (hs.mul (k (sin φ))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (cos t))
      (-((sin θ))) θ
    exact hc.congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin χ) * (sin χ) * (sin φ) + (sin χ) * (cos χ) * (cos t) * (cos φ))
      (-((sin χ) * (cos χ) * (sin θ) * (cos φ))) θ
    exact ((((k (sin χ)).mul (k (sin χ))).mul (k (sin φ))).add ((((k (sin χ)).mul (k (cos χ))).mul hc).mul (k (cos φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin χ) * (sin χ) * (cos φ)) + (sin χ) * (cos χ) * (cos t) * (sin φ))
      (-((sin χ) * (cos χ) * (sin θ) * (sin φ))) θ
    exact (((((k (sin χ)).mul (k (sin χ))).mul (k (cos φ))).neg).add ((((k (sin χ)).mul (k (cos χ))).mul hc).mul (k (sin φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin χ) * (cos χ) * (sin t)))
      (-((sin χ) * (cos χ) * (cos θ))) θ
    exact ((((k (sin χ)).mul (k (cos χ))).mul hs).neg).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin χ) * (sin χ) * (sin t) * (cos t) * (cos φ) - (sin χ) * (cos χ) * (sin t) * (sin φ))
      ((sin χ) * (sin χ) * (cos θ) * (cos θ) * (cos φ) - (sin χ) * (sin χ) * (sin θ) * (sin θ) * (cos φ) - (sin χ) * (cos χ) * (cos θ) * (sin φ)) θ
    exact ((((((k (sin χ)).mul (k (sin χ))).mul hs).mul hc).mul (k (cos φ))).sub ((((k (sin χ)).mul (k (cos χ))).mul hs).mul (k (sin φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin χ) * (cos χ) * (sin t) * (cos φ) + (sin χ) * (sin χ) * (sin t) * (cos t) * (sin φ))
      ((sin χ) * (sin χ) * (cos θ) * (cos θ) * (sin φ) - (sin χ) * (sin χ) * (sin θ) * (sin θ) * (sin φ) + (sin χ) * (cos χ) * (cos θ) * (cos φ)) θ
    exact (((((k (sin χ)).mul (k (cos χ))).mul hs).mul (k (cos φ))).add (((((k (sin χ)).mul (k (sin χ))).mul hs).mul hc).mul (k (sin φ)))).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin χ) * (sin χ) * (sin t) * (sin t)))
      (-(2 * (sin χ) * (sin χ) * (sin θ) * (cos θ))) θ
    exact (((((k (sin χ)).mul (k (sin χ))).mul hs).mul hs).neg).congr_deriv (by (try beta_reduce); ring1)

/-- 計算（中）：∂_φ e^a_i は表 `dframe` の値（実際の微分） -/
theorem frame_phi (i a : Fin 3) (χ θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => frame i a χ θ t) (dframe 2 i a χ θ φ) φ := by
  have hs := Real.hasDerivAt_sin φ
  have hc := Real.hasDerivAt_cos φ
  have k := fun c : ℝ => hasDerivAt_const φ c
  fin_cases i <;> fin_cases a
  · show HasDerivAt (fun t : ℝ => (sin θ) * (cos t))
      (-((sin θ) * (sin φ))) φ
    exact ((k (sin θ)).mul hc).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin θ) * (sin t))
      ((sin θ) * (cos φ)) φ
    exact ((k (sin θ)).mul hs).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (cos θ))
      (0) φ
    exact (k (cos θ)).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin χ) * (sin χ) * (sin t) + (sin χ) * (cos χ) * (cos θ) * (cos t))
      ((sin χ) * (sin χ) * (cos φ) - (sin χ) * (cos χ) * (cos θ) * (sin φ)) φ
    exact ((((k (sin χ)).mul (k (sin χ))).mul hs).add ((((k (sin χ)).mul (k (cos χ))).mul (k (cos θ))).mul hc)).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin χ) * (sin χ) * (cos t)) + (sin χ) * (cos χ) * (cos θ) * (sin t))
      ((sin χ) * (sin χ) * (sin φ) + (sin χ) * (cos χ) * (cos θ) * (cos φ)) φ
    exact (((((k (sin χ)).mul (k (sin χ))).mul hc).neg).add ((((k (sin χ)).mul (k (cos χ))).mul (k (cos θ))).mul hs)).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin χ) * (cos χ) * (sin θ)))
      (0) φ
    exact ((((k (sin χ)).mul (k (cos χ))).mul (k (sin θ))).neg).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin χ) * (sin χ) * (sin θ) * (cos θ) * (cos t) - (sin χ) * (cos χ) * (sin θ) * (sin t))
      (-((sin χ) * (cos χ) * (sin θ) * (cos φ)) - (sin χ) * (sin χ) * (sin θ) * (cos θ) * (sin φ)) φ
    exact ((((((k (sin χ)).mul (k (sin χ))).mul (k (sin θ))).mul (k (cos θ))).mul hc).sub ((((k (sin χ)).mul (k (cos χ))).mul (k (sin θ))).mul hs)).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => (sin χ) * (cos χ) * (sin θ) * (cos t) + (sin χ) * (sin χ) * (sin θ) * (cos θ) * (sin t))
      ((sin χ) * (sin χ) * (sin θ) * (cos θ) * (cos φ) - (sin χ) * (cos χ) * (sin θ) * (sin φ)) φ
    exact (((((k (sin χ)).mul (k (cos χ))).mul (k (sin θ))).mul hc).add (((((k (sin χ)).mul (k (sin χ))).mul (k (sin θ))).mul (k (cos θ))).mul hs)).congr_deriv (by (try beta_reduce); ring1)
  · show HasDerivAt (fun t : ℝ => -((sin χ) * (sin χ) * (sin θ) * (sin θ)))
      (0) φ
    exact (((((k (sin χ)).mul (k (sin χ))).mul (k (sin θ))).mul (k (sin θ))).neg).congr_deriv (by (try beta_reduce); ring1)

/-! ### 構造方程式と計量 -/

/-- 計算（重）：∂_i e_j − ∂_j e_i = −2 e_i × e_j（表） -/
theorem curlT {S C s c p q : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (h2 : s ^ 2 + c ^ 2 = 1)
    (h3 : p ^ 2 + q ^ 2 = 1) (i j a : Fin 3) :
    dframeT S C s c p q i j a - dframeT S C s c p q j i a
      = -2 * cr (frameT S C s c p q i) (frameT S C s c p q j) a := by
  fin_cases i <;> fin_cases j <;> fin_cases a
  · show (0) - (0) = -2 * ((s * p) * (c) - (c) * (s * p))
    ring1
  · show (0) - (0) = -2 * ((c) * (s * q) - (s * q) * (c))
    ring1
  · show (0) - (0) = -2 * ((s * q) * (s * p) - (s * p) * (s * q))
    ring1
  · show (C * C * c * q - S * S * c * q + 2 * S * C * p) - (c * q) = -2 * ((s * p) * (-(S * C * s)) - (c) * (-(S * S * q) + S * C * c * p))
    linear_combination (c*q) * h1 + (-2*C*S*p) * h2
  · show (C * C * c * p - S * S * c * p - 2 * S * C * q) - (c * p) = -2 * ((c) * (S * S * p + S * C * c * q) - (s * q) * (-(S * C * s)))
    linear_combination (c*p) * h1 + (2*C*S*q) * h2
  · show (S * S * s - C * C * s) - (-(s)) = -2 * ((s * q) * (-(S * S * q) + S * C * c * p) - (s * p) * (S * S * p + S * C * c * q))
    linear_combination (-s) * h1 + (-2*S ^ 2*s) * h3
  · show (S * S * s * p - C * C * s * p + 2 * S * C * s * c * q) - (-(s * p)) = -2 * ((s * p) * (-(S * S * s * s)) - (c) * (S * C * s * q + S * S * s * c * p))
    linear_combination (-p*s) * h1 + (-2*S ^ 2*p*s) * h2
  · show (C * C * s * q - S * S * s * q + 2 * S * C * s * c * p) - (s * q) = -2 * ((c) * (S * S * s * c * q - S * C * s * p) - (s * q) * (-(S * S * s * s)))
    linear_combination (q*s) * h1 + (2*S ^ 2*q*s) * h2
  · show (-(2 * S * C * s * s)) - (0) = -2 * ((s * q) * (S * C * s * q + S * S * s * c * p) - (s * p) * (S * S * s * c * q - S * C * s * p))
    linear_combination (2*C*S*s ^ 2) * h3
  · show (c * q) - (C * C * c * q - S * S * c * q + 2 * S * C * p) = -2 * ((-(S * S * q) + S * C * c * p) * (c) - (-(S * C * s)) * (s * p))
    linear_combination (-c*q) * h1 + (2*C*S*p) * h2
  · show (c * p) - (C * C * c * p - S * S * c * p - 2 * S * C * q) = -2 * ((-(S * C * s)) * (s * q) - (S * S * p + S * C * c * q) * (c))
    linear_combination (-c*p) * h1 + (-2*C*S*q) * h2
  · show (-(s)) - (S * S * s - C * C * s) = -2 * ((S * S * p + S * C * c * q) * (s * p) - (-(S * S * q) + S * C * c * p) * (s * q))
    linear_combination (s) * h1 + (2*S ^ 2*s) * h3
  · show (-(S * C * s * q)) - (-(S * C * s * q)) = -2 * ((-(S * S * q) + S * C * c * p) * (-(S * C * s)) - (-(S * C * s)) * (-(S * S * q) + S * C * c * p))
    ring1
  · show (-(S * C * s * p)) - (-(S * C * s * p)) = -2 * ((-(S * C * s)) * (S * S * p + S * C * c * q) - (S * S * p + S * C * c * q) * (-(S * C * s)))
    ring1
  · show (-(S * C * c)) - (-(S * C * c)) = -2 * ((S * S * p + S * C * c * q) * (-(S * S * q) + S * C * c * p) - (-(S * S * q) + S * C * c * p) * (S * S * p + S * C * c * q))
    ring1
  · show (S * S * c * c * q - S * S * s * s * q - S * C * c * p) - (S * S * q - S * C * c * p) = -2 * ((-(S * S * q) + S * C * c * p) * (-(S * S * s * s)) - (-(S * C * s)) * (S * C * s * q + S * S * s * c * p))
    linear_combination (2*S ^ 2*q*s ^ 2) * h1 + (S ^ 2*q) * h2
  · show (S * S * c * c * p - S * S * s * s * p + S * C * c * q) - (S * S * p + S * C * c * q) = -2 * ((-(S * C * s)) * (S * S * s * c * q - S * C * s * p) - (S * S * p + S * C * c * q) * (-(S * S * s * s)))
    linear_combination (2*S ^ 2*p*s ^ 2) * h1 + (S ^ 2*p) * h2
  · show (-(2 * S * S * s * c)) - (0) = -2 * ((S * S * p + S * C * c * q) * (S * C * s * q + S * S * s * c * p) - (-(S * S * q) + S * C * c * p) * (S * S * s * c * q - S * C * s * p))
    linear_combination (2*S ^ 2*c*s*(p ^ 2 + q ^ 2)) * h1 + (2*S ^ 2*c*s) * h3
  · show (-(s * p)) - (S * S * s * p - C * C * s * p + 2 * S * C * s * c * q) = -2 * ((S * C * s * q + S * S * s * c * p) * (c) - (-(S * S * s * s)) * (s * p))
    linear_combination (p*s) * h1 + (2*S ^ 2*p*s) * h2
  · show (s * q) - (C * C * s * q - S * S * s * q + 2 * S * C * s * c * p) = -2 * ((-(S * S * s * s)) * (s * q) - (S * S * s * c * q - S * C * s * p) * (c))
    linear_combination (-q*s) * h1 + (-2*S ^ 2*q*s) * h2
  · show (0) - (-(2 * S * C * s * s)) = -2 * ((S * S * s * c * q - S * C * s * p) * (s * p) - (S * C * s * q + S * S * s * c * p) * (s * q))
    linear_combination (-2*C*S*s ^ 2) * h3
  · show (S * S * q - S * C * c * p) - (S * S * c * c * q - S * S * s * s * q - S * C * c * p) = -2 * ((S * C * s * q + S * S * s * c * p) * (-(S * C * s)) - (-(S * S * s * s)) * (-(S * S * q) + S * C * c * p))
    linear_combination (-2*S ^ 2*q*s ^ 2) * h1 + (-S ^ 2*q) * h2
  · show (S * S * p + S * C * c * q) - (S * S * c * c * p - S * S * s * s * p + S * C * c * q) = -2 * ((-(S * S * s * s)) * (S * S * p + S * C * c * q) - (S * S * s * c * q - S * C * s * p) * (-(S * C * s)))
    linear_combination (-2*S ^ 2*p*s ^ 2) * h1 + (-S ^ 2*p) * h2
  · show (0) - (-(2 * S * S * s * c)) = -2 * ((S * S * s * c * q - S * C * s * p) * (-(S * S * q) + S * C * c * p) - (S * C * s * q + S * S * s * c * p) * (S * S * p + S * C * c * q))
    linear_combination (-2*S ^ 2*c*s*(p ^ 2 + q ^ 2)) * h1 + (-2*S ^ 2*c*s) * h3
  · show (-(S * C * s * q) - S * S * s * c * p) - (-(S * C * s * q) - S * S * s * c * p) = -2 * ((S * C * s * q + S * S * s * c * p) * (-(S * S * s * s)) - (-(S * S * s * s)) * (S * C * s * q + S * S * s * c * p))
    ring1
  · show (S * S * s * c * q - S * C * s * p) - (S * S * s * c * q - S * C * s * p) = -2 * ((-(S * S * s * s)) * (S * S * s * c * q - S * C * s * p) - (S * S * s * c * q - S * C * s * p) * (-(S * S * s * s)))
    ring1
  · show (0) - (0) = -2 * ((S * S * s * c * q - S * C * s * p) * (S * C * s * q + S * S * s * c * p) - (S * C * s * q + S * S * s * c * p) * (S * S * s * c * q - S * C * s * p))
    ring1

/-- 計算（中）：Σ_a e_i^a e_j^a = diag(1, S², S²s²)（表） -/
theorem orthT {S C s c p q : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (h2 : s ^ 2 + c ^ 2 = 1)
    (h3 : p ^ 2 + q ^ 2 = 1) (i j : Fin 3) :
    ∑ a, frameT S C s c p q i a * frameT S C s c p q j a
      = if i = j then (![1, S * S, S * S * s * s] : Fin 3 → ℝ) i else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · show (s * q) * (s * q) + (s * p) * (s * p) + (c) * (c) = 1
    linear_combination (1) * h2 + (s ^ 2) * h3
  · show (s * q) * (S * S * p + S * C * c * q) + (s * p) * (-(S * S * q) + S * C * c * p) + (c) * (-(S * C * s)) = 0
    linear_combination (C*S*c*s) * h3
  · show (s * q) * (S * S * s * c * q - S * C * s * p) + (s * p) * (S * C * s * q + S * S * s * c * p) + (c) * (-(S * S * s * s)) = 0
    linear_combination (S ^ 2*c*s ^ 2) * h3
  · show (S * S * p + S * C * c * q) * (s * q) + (-(S * S * q) + S * C * c * p) * (s * p) + (-(S * C * s)) * (c) = 0
    linear_combination (C*S*c*s) * h3
  · show (S * S * p + S * C * c * q) * (S * S * p + S * C * c * q) + (-(S * S * q) + S * C * c * p) * (-(S * S * q) + S * C * c * p) + (-(S * C * s)) * (-(S * C * s)) = S * S
    linear_combination (S ^ 2*(c ^ 2*p ^ 2 + c ^ 2*q ^ 2 + s ^ 2)) * h1 + (-S ^ 2*(S - 1)*(S + 1)*(p ^ 2 + q ^ 2)) * h2 + (S ^ 2*(S ^ 2*s ^ 2 - s ^ 2 + 1)) * h3
  · show (S * S * p + S * C * c * q) * (S * S * s * c * q - S * C * s * p) + (-(S * S * q) + S * C * c * p) * (S * C * s * q + S * S * s * c * p) + (-(S * C * s)) * (-(S * S * s * s)) = 0
    linear_combination (C*S ^ 3*s*(p ^ 2 + q ^ 2)) * h2 + (-C*S ^ 3*s ^ 3) * h3
  · show (S * S * s * c * q - S * C * s * p) * (s * q) + (S * C * s * q + S * S * s * c * p) * (s * p) + (-(S * S * s * s)) * (c) = 0
    linear_combination (S ^ 2*c*s ^ 2) * h3
  · show (S * S * s * c * q - S * C * s * p) * (S * S * p + S * C * c * q) + (S * C * s * q + S * S * s * c * p) * (-(S * S * q) + S * C * c * p) + (-(S * S * s * s)) * (-(S * C * s)) = 0
    linear_combination (C*S ^ 3*s*(p ^ 2 + q ^ 2)) * h2 + (-C*S ^ 3*s ^ 3) * h3
  · show (S * S * s * c * q - S * C * s * p) * (S * S * s * c * q - S * C * s * p) + (S * C * s * q + S * S * s * c * p) * (S * C * s * q + S * S * s * c * p) + (-(S * S * s * s)) * (-(S * S * s * s)) = S * S * s * s
    linear_combination (S ^ 2*s ^ 2*(p ^ 2 + q ^ 2)) * h1 + (S ^ 4*s ^ 2*(p ^ 2 + q ^ 2)) * h2 + (-S ^ 2*s ^ 2*(S*s - 1)*(S*s + 1)) * h3

/-- 計算（中）：sin θ e_χ × e_θ = e_φ（表） -/
theorem cof01T {S C s c p q : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (h2 : s ^ 2 + c ^ 2 = 1)
    (h3 : p ^ 2 + q ^ 2 = 1) (a : Fin 3) :
    s * cr (frameT S C s c p q 0) (frameT S C s c p q 1) a = 1 * frameT S C s c p q 2 a := by
  fin_cases a
  · show (s) * ((s * p) * (-(S * C * s)) - (c) * (-(S * S * q) + S * C * c * p)) = (1) * (S * S * s * c * q - S * C * s * p)
    linear_combination (-C*S*p*s) * h2
  · show (s) * ((c) * (S * S * p + S * C * c * q) - (s * q) * (-(S * C * s))) = (1) * (S * C * s * q + S * S * s * c * p)
    linear_combination (C*S*q*s) * h2
  · show (s) * ((s * q) * (-(S * S * q) + S * C * c * p) - (s * p) * (S * S * p + S * C * c * q)) = (1) * (-(S * S * s * s))
    linear_combination (-S ^ 2*s ^ 2) * h3

/-- 計算（中）：e_θ × e_φ = sin²χ sin θ e_χ（表） -/
theorem cof12T {S C s c p q : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (h2 : s ^ 2 + c ^ 2 = 1)
    (h3 : p ^ 2 + q ^ 2 = 1) (a : Fin 3) :
    1 * cr (frameT S C s c p q 1) (frameT S C s c p q 2) a = S * S * s * frameT S C s c p q 0 a := by
  fin_cases a
  · show (1) * ((-(S * S * q) + S * C * c * p) * (-(S * S * s * s)) - (-(S * C * s)) * (S * C * s * q + S * S * s * c * p)) = (S * S * s) * (s * q)
    linear_combination (S ^ 2*q*s ^ 2) * h1
  · show (1) * ((-(S * C * s)) * (S * S * s * c * q - S * C * s * p) - (S * S * p + S * C * c * q) * (-(S * S * s * s))) = (S * S * s) * (s * p)
    linear_combination (S ^ 2*p*s ^ 2) * h1
  · show (1) * ((S * S * p + S * C * c * q) * (S * C * s * q + S * S * s * c * p) - (-(S * S * q) + S * C * c * p) * (S * S * s * c * q - S * C * s * p)) = (S * S * s) * (c)
    linear_combination (S ^ 2*c*s*(p ^ 2 + q ^ 2)) * h1 + (S ^ 2*c*s) * h3

/-- 計算（中）：e_φ × e_χ = sin θ e_θ（表） -/
theorem cof20T {S C s c p q : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (h2 : s ^ 2 + c ^ 2 = 1)
    (h3 : p ^ 2 + q ^ 2 = 1) (a : Fin 3) :
    1 * cr (frameT S C s c p q 2) (frameT S C s c p q 0) a = s * frameT S C s c p q 1 a := by
  fin_cases a
  · show (1) * ((S * C * s * q + S * S * s * c * p) * (c) - (-(S * S * s * s)) * (s * p)) = (s) * (S * S * p + S * C * c * q)
    linear_combination (S ^ 2*p*s) * h2
  · show (1) * ((-(S * S * s * s)) * (s * q) - (S * S * s * c * q - S * C * s * p) * (c)) = (s) * (-(S * S * q) + S * C * c * p)
    linear_combination (-S ^ 2*q*s) * h2
  · show (1) * ((S * S * s * c * q - S * C * s * p) * (s * p) - (S * C * s * q + S * S * s * c * p) * (s * q)) = (s) * (-(S * C * s))
    linear_combination (-C*S*s ^ 2) * h3

/-- 計算（中）：余閉 ∂_i(√h h^ij e_j^a) = 0 に sin θ を掛けた形（表） -/
theorem divT {S C s c p q : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (h2 : s ^ 2 + c ^ 2 = 1)
    (h3 : p ^ 2 + q ^ 2 = 1) (a : Fin 3) :
    2 * S * C * s * s * frameT S C s c p q 0 a + S * S * s * s * dframeT S C s c p q 0 0 a
      + s * c * frameT S C s c p q 1 a + s * s * dframeT S C s c p q 1 1 a + dframeT S C s c p q 2 2 a = 0 := by
  fin_cases a
  · show 2 * S * C * s * s * (s * q) + S * S * s * s * (0) + s * c * (S * S * p + S * C * c * q) + s * s * (-(S * C * s * q)) + (-(S * C * s * q) - S * S * s * c * p) = 0
    linear_combination (C*S*q*s) * h2
  · show 2 * S * C * s * s * (s * p) + S * S * s * s * (0) + s * c * (-(S * S * q) + S * C * c * p) + s * s * (-(S * C * s * p)) + (S * S * s * c * q - S * C * s * p) = 0
    linear_combination (C*S*p*s) * h2
  · show 2 * S * C * s * s * (c) + S * S * s * s * (0) + s * c * (-(S * C * s)) + s * s * (-(S * C * c)) + (0) = 0
    ring1

variable (χ θ φ : ℝ)

/-- 定理（重）：Maurer–Cartan の構造方程式 ∂_i e_j − ∂_j e_i = −2 e_i × e_j。仮定なし -/
theorem frame_curl (i j a : Fin 3) : dframe i j a χ θ φ - dframe j i a χ θ φ
    = -2 * cr (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) a :=
  curlT (sin_sq_add_cos_sq χ) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ) i j a

/-- 定理（中）：枠は S³ の計量の正規直交枠。Σ_a e_i^a e_j^a = diag(1, sin²χ, sin²χ sin²θ)。仮定なし -/
theorem frame_orth (i j : Fin 3) : ∑ a, frame i a χ θ φ * frame j a χ θ φ
    = if i = j then (![1, sin χ * sin χ, sin χ * sin χ * sin θ * sin θ] : Fin 3 → ℝ) i else 0 :=
  orthT (sin_sq_add_cos_sq χ) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ) i j

/-- 定理（中）：sin θ e_χ × e_θ = e_φ -/
theorem frame_cof01 (a : Fin 3) :
    sin θ * cr (fun b => frame 0 b χ θ φ) (fun b => frame 1 b χ θ φ) a = 1 * frame 2 a χ θ φ :=
  cof01T (sin_sq_add_cos_sq χ) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ) a

/-- 定理（中）：e_θ × e_φ = sin²χ sin θ e_χ -/
theorem frame_cof12 (a : Fin 3) :
    1 * cr (fun b => frame 1 b χ θ φ) (fun b => frame 2 b χ θ φ) a = sin χ * sin χ * sin θ * frame 0 a χ θ φ :=
  cof12T (sin_sq_add_cos_sq χ) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ) a

/-- 定理（中）：e_φ × e_χ = sin θ e_θ -/
theorem frame_cof20 (a : Fin 3) :
    1 * cr (fun b => frame 2 b χ θ φ) (fun b => frame 0 b χ θ φ) a = sin θ * frame 1 a χ θ φ :=
  cof20T (sin_sq_add_cos_sq χ) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ) a

/-- 定理（中）：余閉 ∂_i(√h h^ij e_j^a) = 0（sin θ を掛けた形） -/
theorem frame_div (a : Fin 3) :
    2 * sin χ * cos χ * sin θ * sin θ * frame 0 a χ θ φ + sin χ * sin χ * sin θ * sin θ * dframe 0 0 a χ θ φ
      + sin θ * cos θ * frame 1 a χ θ φ + sin θ * sin θ * dframe 1 1 a χ θ φ + dframe 2 2 a χ θ φ = 0 :=
  divT (sin_sq_add_cos_sq χ) (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq φ) a

end CFT.UniformEYM
