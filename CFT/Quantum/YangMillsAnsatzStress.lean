/-
  鍵 K1（XV.1、段 c）：磁気の ansatz の場の強さ・応力・密度を、ゲージ場から計算する。

  SU(2) のゲージ場（結合定数は作用の前の 1/g² に置く）
    A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ（W = W(η, χ)）
  の場の強さ F^a_ij = ∂_iA^a_j − ∂_jA^a_i + ε_abc A^b_i A^c_j を成分で計算する。零でないのは
    F¹_ηθ = W_η、F¹_χθ = W_χ、F²_ηφ = W_η sin θ、F²_χφ = W_χ sin θ、F³_θφ = −(1 − W²) sin θ
  とその反対称の成分だけ。計量 −N²dη² + N²dχ² + r²dΩ₂² の上の応力（g² 倍したもの）
    T_ij = Σ_a F^a_ik F^a_j^k − ¼ g_ij F²、F² = Σ_a F^a_ij F^{a ij}
  の成分は
    T_ηη = (W_η² + W_χ²)/r² + N²(1 − W²)²/(2r⁴)、T_χχ = (W_η² + W_χ²)/r² − N²(1 − W²)²/(2r⁴)、
    T_ηχ = 2W_ηW_χ/r²、T_θθ = (1 − W²)²/(2r²)、T_φφ = sin²θ T_θθ、ほかは 0。
  8πG/g² = 2ℓ² を掛けると、段 a・b で使った応力になる。
  また r = Ns（s = sin χ）では √(−det g) F² = s² sin θ (4(W_χ² − W_η²)/s² + 2(1 − W²)²/s⁴) で、
  共形因子 N = Ω によらない（Yang–Mills の共形不変性、4 次元）。

  変数は一点での値。A の微分の表 `ymdA` は sin θ、cos θ の微分と W の偏微分を入れたもの。
-/
import CFT.Geometry.DiagonalMetricCurvature

namespace CFT.YMAnsatz

open CFT.DiagonalMetricCurvature

/-- 完全反対称の記号 ε_abc（定義） -/
def eps : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- ゲージ場の成分 A^a_i（定義）。座標は (η, χ, θ, φ)、u = sin θ、v = cos θ -/
def ymA (W u v : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, W, 0], ![0, 0, 0, W * u], ![0, 0, 0, v]]

/-- ゲージ場の微分の成分 ∂_iA^a_j（定義）。We, Wc は W_η, W_χ -/
def ymdA (W We Wc u v : ℝ) : Fin 4 → Fin 3 → Fin 4 → ℝ :=
  ![![![0, 0, We, 0], ![0, 0, 0, We * u], ![0, 0, 0, 0]],
    ![![0, 0, Wc, 0], ![0, 0, 0, Wc * u], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, W * v], ![0, 0, 0, -u]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- 場の強さ F^a_ij = ∂_iA^a_j − ∂_jA^a_i + ε_abc A^b_i A^c_j（定義） -/
def ymF (W We Wc u v : ℝ) (a : Fin 3) (i j : Fin 4) : ℝ :=
  ymdA W We Wc u v i a j - ymdA W We Wc u v j a i
    + ∑ b, ∑ d, eps a b d * ymA W u v b i * ymA W u v d j

/-- 場の強さの表（定義） -/
def ymFt (W We Wc u : ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, We, 0], ![0, 0, Wc, 0], ![-We, -Wc, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, We * u], ![0, 0, 0, Wc * u], ![0, 0, 0, 0], ![-(We * u), -(Wc * u), 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -((1 - W ^ 2) * u)], ![0, 0, (1 - W ^ 2) * u, 0]]]

/-- 計算（中）：場の強さは表 `ymFt` に等しい。cos θ の項は相殺する。仮定なし -/
theorem ymF_eq (W We Wc u v : ℝ) (a : Fin 3) (i j : Fin 4) :
    ymF W We Wc u v a i j = ymFt W We Wc u a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [ymF, ymFt, ymdA, ymA, eps, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;> ring1

/-- F^a_ik F^a_j^k の a についての和（定義）。gi は逆計量 -/
def ymK (gi : Fin 4 → Fin 4 → ℝ) (F : Fin 3 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ k, ∑ l, gi k l * F a i k * F a j l

/-- F² = Σ_a F^a_ij F^{a ij}（定義） -/
def ymFsq (gi : Fin 4 → Fin 4 → ℝ) (F : Fin 3 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, gi i j * ymK gi F i j

/-- Yang–Mills の応力（g² 倍）T_ij = F^a_ik F^a_j^k − ¼ g_ij F²（定義） -/
noncomputable def ymT (gm gi : Fin 4 → Fin 4 → ℝ) (F : Fin 3 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ymK gi F i j - 1 / 4 * gm i j * ymFsq gi F

/-- 補題（軽）：対角計量では F^a_ik F^a_j^k は対角成分の和 -/
theorem ymK_diag (h : Fin 4 → ℝ) (F : Fin 3 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    ymK (diagInv h) F i j = ∑ a, ∑ k, (h k)⁻¹ * F a i k * F a j k := by
  unfold ymK
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  simp [diagInv, Finset.sum_ite_eq, ite_mul]

/-- K_ij の表（定義）：K_ηη = 2W_η²/r²、K_ηχ = 2W_ηW_χ/r²、K_χχ = 2W_χ²/r²、
    K_θθ = (W_χ² − W_η²)/N² + (1 − W²)²/r²、K_φφ = sin²θ K_θθ -/
noncomputable def kTab (N r W We Wc u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![2 * We ^ 2 / r ^ 2, 2 * We * Wc / r ^ 2, 0, 0],
    ![2 * We * Wc / r ^ 2, 2 * Wc ^ 2 / r ^ 2, 0, 0],
    ![0, 0, (Wc ^ 2 - We ^ 2) / N ^ 2 + (1 - W ^ 2) ^ 2 / r ^ 2, 0],
    ![0, 0, 0, u ^ 2 * ((Wc ^ 2 - We ^ 2) / N ^ 2 + (1 - W ^ 2) ^ 2 / r ^ 2)]]

/-- 計算（中）：F^a_ik F^a_j^k は表 `kTab`。仮定：N, r, sin θ ≠ 0 -/
theorem ymK_ansatz (N r W We Wc u v : ℝ) (hN : N ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0) (i j : Fin 4) :
    ymK (diagInv (sphH N N r u)) (ymF W We Wc u v) i j = kTab N r W We Wc u i j := by
  have hF : ymF W We Wc u v = ymFt W We Wc u := by
    funext a i j
    exact ymF_eq W We Wc u v a i j
  rw [hF, ymK_diag]
  have hh : ∀ z : ℝ, kTab N r W We Wc u i j = z →
      ∑ a, ∑ k, (sphH N N r u k)⁻¹ * ymFt W We Wc u a i k * ymFt W We Wc u a j k = z := by
    intro z hz
    rw [← hz]
    fin_cases i <;> fin_cases j <;>
      simp [kTab, ymFt, sphH, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      first | (field_simp; ring1) | (field_simp; done) | ring1
  exact hh _ rfl

/-- 計算（中）：F² = 4(W_χ² − W_η²)/(N²r²) + 2(1 − W²)²/r⁴。仮定：N, r, sin θ ≠ 0 -/
theorem ymFsq_ansatz (N r W We Wc u v : ℝ) (hN : N ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0) :
    ymFsq (diagInv (sphH N N r u)) (ymF W We Wc u v)
      = 4 * (Wc ^ 2 - We ^ 2) / (N ^ 2 * r ^ 2) + 2 * (1 - W ^ 2) ^ 2 / r ^ 4 := by
  have e : ymFsq (diagInv (sphH N N r u)) (ymF W We Wc u v)
      = (-N ^ 2)⁻¹ * (2 * We ^ 2 / r ^ 2) + (N ^ 2)⁻¹ * (2 * Wc ^ 2 / r ^ 2)
        + (r ^ 2)⁻¹ * ((Wc ^ 2 - We ^ 2) / N ^ 2 + (1 - W ^ 2) ^ 2 / r ^ 2)
        + (r ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * ((Wc ^ 2 - We ^ 2) / N ^ 2 + (1 - W ^ 2) ^ 2 / r ^ 2)) := by
    unfold ymFsq
    have h1 : ∀ i, ∑ j, diagInv (sphH N N r u) i j * ymK (diagInv (sphH N N r u)) (ymF W We Wc u v) i j
        = (sphH N N r u i)⁻¹ * kTab N r W We Wc u i i := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [ymK_ansatz N r W We Wc u v hN hr hu, diagInv_diag]
      · intro j _ hj
        rw [diagInv_offdiag _ (Ne.symm hj), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_four]
    rfl
  have hu2 : (r ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * ((Wc ^ 2 - We ^ 2) / N ^ 2 + (1 - W ^ 2) ^ 2 / r ^ 2))
      = (r ^ 2)⁻¹ * ((Wc ^ 2 - We ^ 2) / N ^ 2 + (1 - W ^ 2) ^ 2 / r ^ 2) := by
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]
  rw [e, hu2, inv_neg]
  first | ring1 | (field_simp; ring1)

/-- 応力の表（定義） -/
noncomputable def tTab (N r W We Wc u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![(We ^ 2 + Wc ^ 2) / r ^ 2 + N ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 4), 2 * (We * Wc) / r ^ 2, 0, 0],
    ![2 * (We * Wc) / r ^ 2, (We ^ 2 + Wc ^ 2) / r ^ 2 - N ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 4), 0, 0],
    ![0, 0, (1 - W ^ 2) ^ 2 / (2 * r ^ 2), 0],
    ![0, 0, 0, u ^ 2 * ((1 - W ^ 2) ^ 2 / (2 * r ^ 2))]]

/-- 定理（中）：磁気の ansatz の Yang–Mills の応力の 16 成分。ゲージ場 A から計算したもの。
    仮定：N, r, sin θ ≠ 0 -/
theorem ymT_ansatz (N r W We Wc u v : ℝ) (hN : N ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0) (i j : Fin 4) :
    ymT (diagMetric (sphH N N r u)) (diagInv (sphH N N r u)) (ymF W We Wc u v) i j
      = tTab N r W We Wc u i j := by
  unfold ymT
  rw [ymK_ansatz N r W We Wc u v hN hr hu, ymFsq_ansatz N r W We Wc u v hN hr hu]
  have hh : ∀ z : ℝ, tTab N r W We Wc u i j = z →
      kTab N r W We Wc u i j - 1 / 4 * diagMetric (sphH N N r u) i j
        * (4 * (Wc ^ 2 - We ^ 2) / (N ^ 2 * r ^ 2) + 2 * (1 - W ^ 2) ^ 2 / r ^ 4) = z := by
    intro z hz
    rw [← hz]
    fin_cases i <;> fin_cases j <;>
      simp [kTab, tTab, diagMetric, sphH, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      first | (field_simp; ring1) | (field_simp; done) | ring1
  exact hh _ rfl

/-- 定理（中）：Yang–Mills の密度の共形不変性。体積要素 N⁴s²sin θ（r = Ns）を掛けた F² は N によらない。
    √(−det g) F² = s² sin θ (4(W_χ² − W_η²)/s² + 2(1 − W²)²/s⁴)。仮定：N, s, sin θ ≠ 0 -/
theorem ym_density_no_conformal_factor (N s W We Wc u v : ℝ) (hN : N ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    N ^ 4 * s ^ 2 * u * ymFsq (diagInv (sphH N N (N * s) u)) (ymF W We Wc u v)
      = s ^ 2 * u * (4 * (Wc ^ 2 - We ^ 2) / s ^ 2 + 2 * (1 - W ^ 2) ^ 2 / s ^ 4) := by
  rw [ymFsq_ansatz N (N * s) W We Wc u v hN (mul_ne_zero hN hs) hu]
  have h1 : 4 * (Wc ^ 2 - We ^ 2) / (N ^ 2 * (N * s) ^ 2) = (4 * (Wc ^ 2 - We ^ 2) / s ^ 2) / N ^ 4 := by
    rw [div_div]
    congr 1
    ring1
  have h2 : 2 * (1 - W ^ 2) ^ 2 / (N * s) ^ 4 = (2 * (1 - W ^ 2) ^ 2 / s ^ 4) / N ^ 4 := by
    rw [div_div]
    congr 1
    ring1
  rw [h1, h2, ← add_div]
  have h3 : ∀ X : ℝ, N ^ 4 * s ^ 2 * u * (X / N ^ 4) = s ^ 2 * u * X := by
    intro X
    rw [show N ^ 4 * s ^ 2 * u * (X / N ^ 4) = s ^ 2 * u * (N ^ 4 * (X / N ^ 4)) by ring1,
      mul_div_cancel₀ _ (pow_ne_zero 4 hN)]
  exact h3 _

end CFT.YMAnsatz
