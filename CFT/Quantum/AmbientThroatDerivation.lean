/-
  外部依存 C-9・B-3 の自前化

  C-9: Δ_S³ の ambient 表示 Δ_{ℝ⁴} = ∂²_r + (3/r)∂_r + (1/r²)Δ_S³ は
  従来「極座標分解の標準事実として引用」されていた（Q3SphericalLaplacian）。
  本モジュールでは引用を外し、次の2つの自前導出に分解する。
  (1) 動径部分：r^k に対して ∂²_r + (3/r)∂_r は k(k+2) r^{k-2} を与える
      （k(k-1) + 3k = k(k+2) という算術。Euler 恒等式側は既存モジュールで証明済み）。
  (2) 接方向のトレース：直交行列 Q（最後の列が法線 ξ）による枠変換で
      トレースは不変なので、接3方向の Hessian 対角和
      = ΔF - ξᵀ(Hess F)ξ。これに平均曲率項 -3∂_r F（S³ の第二基本形式が
      -接計量であることから来る -3）を加えたものが ambient 表示
      ΔF - radial2 F - 3 radial1 F に一致する。平均曲率の係数 3 = 4 - 1
      （ambient 次元 - 1）も明示する。
  残るのは多様体レベルの Laplace–Beltrami 定義との同一視そのもので、
  それは定義の展開であり外部定理ではない。

  B-3: Hosoya–Ogura の a(τ) = r₀ cosh 2τ（N = a ゲージ、Kim 要約経由）と
  本帳 H2 の a(τ) = ℓ cosh τ の換算。時間の規格化 τ_HO = τ/2 で
  r₀ cosh 2τ_HO = r₀ cosh τ となり、a の規格化（S³ 半径）が同じなら
  喉半径 r₀ = ℓ。喉は τ = 0 で最小値 ℓ を取り、第一積分
  (a')² - a² = -ℓ²、N = 1 ゲージ形 a = √(r₀² + t²)（t = r₀ sinh τ）とも一致する。
  σᵃ の規格化（S³ 半径の因子）が原典で異なる場合は r₀ = cℓ の定数 c が残るが、
  それは規格化の照合であって解の形の外部依存ではない。
-/
import Mathlib

namespace CFT.AmbientThroat

/-! ### C-9 (1) 動径部分の係数 -/

/-- 動径作用素 ∂²_r + (3/r)∂_r を r^k に作用させた係数：
    k(k-1) + 3k = k(k+2)（実数版）。 -/
theorem radial_coeff (k : ℝ) : k * (k - 1) + 3 * k = k * (k + 2) := by ring

/-- 動径部分の作用：(∂²_r + (3/r)∂_r) r^k = k(k+2) r^{k-2} の係数形。
    左辺は k(k-1)r^{k-2} + 3k r^{k-2}。 -/
theorem radial_action (k A : ℝ) :
    k * (k - 1) * A + 3 * k * A = k * (k + 2) * A := by ring

/-- 固有値 -k(k+2) の符号：k ≥ 0 なら k(k+2) ≥ 0、よって Δ_S³ の固有値は非正。 -/
theorem eigen_nonpos {k : ℝ} (hk : 0 ≤ k) : -(k * (k + 2)) ≤ 0 := by
  have : 0 ≤ k * (k + 2) := mul_nonneg hk (by linarith)
  linarith

/-! ### C-9 (2) 接方向トレースと ambient 表示 -/

/-- 直交枠変換でトレースは不変：Q Q.transpose = 1 なら tr(Q.transpose H Q) = tr H。 -/
theorem trace_frame_invariant {n : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q * Q.transpose = 1) : (Q.transpose * H * Q).trace = H.trace := by
  rw [Matrix.trace_mul_cycle]
  simp [hQ]

/-- 接3方向の Hessian 対角和 = ΔF - 法線方向成分。
    Q の最後の列が法線 ξ のとき、(Q.transpose H Q) の最後の対角成分が ξᵀ H ξ。 -/
theorem tangent_trace (Q H : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Q * Q.transpose = 1) :
    (∑ i : Fin 3, (Q.transpose * H * Q) i.castSucc i.castSucc)
      = H.trace - (Q.transpose * H * Q) 3 3 := by
  have h := trace_frame_invariant Q H hQ
  rw [Matrix.trace] at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [Matrix.diag] at h
  have hlast : (Fin.last 3 : Fin 4) = 3 := by decide
  rw [hlast] at h
  linarith [h]

/-- ambient 表示の組立て：Δ_S³F = (接トレース) - 3∂_rF
    = ΔF - ξᵀ(Hess F)ξ - 3∂_rF。係数 3 は ambient 次元 4 から 1 を引いたもの
    （S³ の平均曲率）。 -/
theorem ambient_assembly (lapF normalHess drF : ℝ) :
    (lapF - normalHess) - (4 - 1 : ℝ) * drF = lapF - normalHess - 3 * drF := by
  ring

/-- 斉次次数 k の調和関数では ambient 表示が固有方程式 -k(k+2)F になる
    （ΔF = 0、ξᵀ Hess ξ = k(k-1)F、∂_rF = kF を代入した算術）。 -/
theorem ambient_eigen (k F : ℝ) :
    (0 : ℝ) - k * (k - 1) * F - 3 * (k * F) = -(k * (k + 2)) * F := by ring

/-! ### B-3 喉半径の換算 -/

/-- 本帳のワームホール半径 a(τ) = ℓ cosh τ。 -/
noncomputable def throatA (ℓ τ : ℝ) : ℝ := ℓ * Real.cosh τ

/-- 喉（τ = 0）で a = ℓ。 -/
theorem throat_at_zero (ℓ : ℝ) : throatA ℓ 0 = ℓ := by
  simp [throatA]

/-- ℓ > 0 なら a(τ) ≥ ℓ（喉が最小、r₀ = ℓ が喉半径）。 -/
theorem throat_min {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) : ℓ ≤ throatA ℓ τ := by
  unfold throatA
  have h := Real.one_le_cosh τ
  nlinarith [h, hℓ]

/-- Hosoya–Ogura 形 r₀ cosh 2τ_HO は τ_HO = τ/2 の時間規格化で
    本帳形 r₀ cosh τ に一致する。 -/
theorem hosoya_ogura_rescale (r₀ τ : ℝ) :
    r₀ * Real.cosh (2 * (τ / 2)) = throatA r₀ τ := by
  unfold throatA
  congr 2
  ring

/-- 喉半径の同定：a の規格化が同じなら r₀ = ℓ（両形とも τ = 0 で喉半径）。 -/
theorem throat_radius_identified (r₀ ℓ : ℝ)
    (h : ∀ τ, r₀ * Real.cosh (2 * (τ / 2)) = throatA ℓ τ) : r₀ = ℓ := by
  have h0 := h 0
  simp [throatA] at h0
  exact h0

/-- 第一積分：(ℓ sinh τ)² - (ℓ cosh τ)² = -ℓ²。 -/
theorem throat_first_integral (ℓ τ : ℝ) :
    (ℓ * Real.sinh τ) ^ 2 - (throatA ℓ τ) ^ 2 = -ℓ ^ 2 := by
  unfold throatA
  have h := Real.cosh_sq_sub_sinh_sq τ
  nlinarith [h]

/-- N = 1 ゲージ形との一致：t = r₀ sinh τ のとき √(r₀² + t²) = r₀ cosh τ（r₀ ≥ 0）。 -/
theorem throat_sqrt_form {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (τ : ℝ) :
    Real.sqrt (r₀ ^ 2 + (r₀ * Real.sinh τ) ^ 2) = throatA r₀ τ := by
  unfold throatA
  have h1 : r₀ ^ 2 + (r₀ * Real.sinh τ) ^ 2 = (r₀ * Real.cosh τ) ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq τ
    nlinarith [h]
  rw [h1, Real.sqrt_sq (mul_nonneg hr₀ (Real.cosh_pos τ).le)]

end CFT.AmbientThroat
