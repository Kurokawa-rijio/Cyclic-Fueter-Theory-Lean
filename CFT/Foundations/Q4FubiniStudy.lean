/-
  Q4: 量子計量 g_Q が Fubini–Study 計量であること、重ね合わせ・射影の幾何
  (2026-11-24、GQFR 並行作業の草稿。統合・ビルドはコーディネータが行う)

  命題帳 Q4 の内容: 量子状態の空間(射影ヒルベルト空間)の自然な計量が
  Fubini–Study(FS)計量であり、距離は状態の重なりで決まる:
    cos²(d(ψ, φ)) = |⟨ψ|φ⟩|² / (‖ψ‖² ‖φ‖²)。
  位相・Berry 接続との関係は足場側にある(下記棚卸し参照)。

  ## 足場の棚卸し(2026-11-24 実読)
  * `CFT/Foundations/RealFormsQuantumMetric.lean`(namespace CFT.AlphaCompleteB)
    - `quantum_metric`: 正エネルギー射影 P = ½(1 + H/E) に対する量子計量
      ½tr(∂ᵢP ∂ⱼP) = ½(δᵢⱼ/E² − pᵢpⱼ/E⁴)(α-I.4)。
    - `pullback_metric`: Q = (m, p)/E ∈ S³ の引き戻し計量
      Σ_μ ∂ᵢQ_μ ∂ⱼQ_μ = δᵢⱼ/E² − pᵢpⱼ/E⁴(α-I.5)。
      結論として g^Q = ½ × (単位 S³ の計量)、量子球面の半径 1/√2。
    - `frame_metric`, `frame_eq`, `maurer_cartan`: A_F = ½e がその
      Levi-Civita スピン接続であること(α-V.1)。
    つまり足場の g_Q は「運動量空間の正エネルギー状態族」に対する FS 型計量で、
    一般の射影空間 CPⁿ の FS 計量(重なり・位相不変性・Cauchy–Schwarz)は無い。
  * `CFT/Foundations/BerryWignerConnections.lean`(namespace CFT.AlphaI_AW)
    - Berry 接続 A_B = +iσ·(p×dp)/(2E(E+m))、Wigner 接続 A_W、A_F の明示式、
      曲率の一般形 `curv_formula`、Gram 不変量 `gram_trace` とそのゲージ不変性
      `gram_gauge`、結論 `berry_not_gauge_wigner`(A_B と A_W はゲージ同値でない)。
    Berry 側(量子幾何テンソルの虚部)は足場にある。本草稿は計量側(実部)を
    有限次元モデルで補う。

  ## 本草稿の分解と状態
  - Q4-1 [定義] ℂ² の内積 ip2、ノルム二乗 normSq2、重なり overlapNorm
    (= cos² d)。ip2 ψ ψ = ↑‖ψ‖²、共役対称性。…… 本ファイルで閉じた
  - Q4-2 [射影の well-defined 性] 位相 u(|u| = 1、すなわち star u * u = 1)で
    状態を回しても ip2 の絶対値・normSq2・overlapNorm は不変。
    よって overlapNorm は射影空間 CP¹ の点の関数として well-defined。…… 閉じた
  - Q4-3 [Cauchy–Schwarz / 距離の範囲] Gram 行列式の恒等式
    ‖ψ‖²‖φ‖² = |⟨ψ|φ⟩|² + |ψ₀φ₁ − ψ₁φ₀|²(恒等式は sympy で照合:
    当初案の |⟨ψ̄|·⟩ 型の行列式では誤りで、補正済み)から
    |⟨ψ|φ⟩|² ≤ ‖ψ‖²‖φ‖²、すなわち 0 ≤ overlapNorm ≤ 1。…… 閉じた
  - Q4-4 [射影子の形] P_ψ = ψψ† はエルミート・冪等(単位ベクトル)、tr P_ψ = ⟨ψ|ψ⟩。
    足場の量子計量 ½tr(∂P ∂P) の有限次元モデル側の土台。…… 閉じた
  - Q4-5 [アフィン座標の FS 計量] CP¹ の座標 z の状態 w(z) = (1, z) に対し
    overlapNorm の明示式(自己重なり = 1 は Q4-3 の一般論)、
    FS 係数 fsCoeff z = 1/(1+|z|²)² の正値性・チャート変換 z ↦ z⁻¹ で
    fsCoeff z⁻¹ = |z|⁴ fsCoeff z(ds² の変換則。向きは sympy で照合し補正)。…… 閉じた
  - Q4-6 [重ね合わせの幾何] 直交基底の重ね合わせの弧 ψ(t) = (cos t, sin t) は
    単位ベクトルで、overlapNorm(ψ(s), ψ(t)) = cos²(t − s):
    FS 距離が弧のパラメータ差そのもの(直線 = 測地線の代数的影)。…… 閉じた
  - Q4-7 [Born 規則の入口、Q5 への橋] 重ね合わせ (a, b) と基底状態 e₁ の
    overlapNorm = |a|²/(|a|² + |b|²)(単位の場合は分母 = 1 を代入)。…… 閉じた
  - Q4-8 [足場との橋] 足場の成分 1/E² − pᵢ²/E⁴(E² = m² + |p|²)の代数形:
    対角成分 = m²/E⁴、トレース = (3m² + 2|p|²)/E⁴(実数恒等式、sympy 照合)。…… 閉じた
  - 残り(レポート参照): 一般の ℂⁿ・CPⁿ の微分幾何としての FS 計量
    (接空間・量子幾何テンソルの実部 = FS、虚部 = Berry 曲率の同一視)、
    arccos による距離関数の三角不等式、測地線方程式そのもの。
-/
import CFT.Foundations.RealFormsQuantumMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace CFT.Q4

/-! ### Q4-1 内積・ノルム・重なりの定義 -/

/-- ℂ² の内積 ⟨ψ|φ⟩ = ψ̄₀φ₀ + ψ̄₁φ₁ -/
def ip2 (ψ φ : Fin 2 → ℂ) : ℂ :=
  star (ψ 0) * φ 0 + star (ψ 1) * φ 1

/-- ノルム二乗 ‖ψ‖² = |ψ₀|² + |ψ₁|² -/
def normSq2 (ψ : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (ψ 0) + Complex.normSq (ψ 1)

/-- 重なり(= cos²(FS 距離)): |⟨ψ|φ⟩|² / (‖ψ‖²‖φ‖²)。
    Born 規則の確率そのものでもある(Q5 への橋) -/
noncomputable def overlapNorm (ψ φ : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (ip2 ψ φ) / (normSq2 ψ * normSq2 φ)

/-- 位相作用: 状態に位相因子 u を掛ける -/
def phaseAct (u : ℂ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => u * ψ i

/-- 補題: star z * z = ↑(normSq z) -/
theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply] <;> ring

/-- 補題: normSq (star z) = normSq z -/
theorem normSq_star_eq (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  rw [Complex.star_def, Complex.normSq_conj]

/-- ⟨ψ|ψ⟩ = ↑‖ψ‖² -/
theorem ip2_self (ψ : Fin 2 → ℂ) : ip2 ψ ψ = (normSq2 ψ : ℂ) := by
  simp only [ip2, normSq2, star_mul_self_eq_normSq, Complex.ofReal_add]

/-- 共役対称性: ⟨φ|ψ⟩ = ⟨ψ|φ⟩ の共役 -/
theorem ip2_conj_symm (ψ φ : Fin 2 → ℂ) : ip2 φ ψ = star (ip2 ψ φ) := by
  simp only [ip2, star_add, star_mul, star_star]

/-- ‖ψ‖² ≥ 0 -/
theorem normSq2_nonneg (ψ : Fin 2 → ℂ) : 0 ≤ normSq2 ψ :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-! ### Q4-2 射影の well-defined 性(位相不変性) -/

/-- 位相の打ち消し: star (u*a) * (u*b) = star a * b(star u * u = 1 のとき) -/
theorem star_phase_cancel (u a b : ℂ) (hu : star u * u = 1) :
    star (u * a) * (u * b) = star a * b := by
  rw [star_mul]
  linear_combination (star a * b) * hu

/-- 左からの位相: ⟨uψ|φ⟩ = ū ⟨ψ|φ⟩ -/
theorem ip2_phase_left (u : ℂ) (ψ φ : Fin 2 → ℂ) :
    ip2 (phaseAct u ψ) φ = star u * ip2 ψ φ := by
  simp only [ip2, phaseAct, star_mul]
  ring

/-- 両側の位相: ⟨uψ|uφ⟩ = ⟨ψ|φ⟩ -/
theorem ip2_phase_both (u : ℂ) (hu : star u * u = 1) (ψ φ : Fin 2 → ℂ) :
    ip2 (phaseAct u ψ) (phaseAct u φ) = ip2 ψ φ := by
  simp only [ip2, phaseAct]
  rw [star_phase_cancel u (ψ 0) (φ 0) hu, star_phase_cancel u (ψ 1) (φ 1) hu]

/-- 位相因子のノルムは 1 -/
theorem normSq_phase_factor (u : ℂ) (hu : star u * u = 1) : Complex.normSq u = 1 := by
  have h : (Complex.normSq u : ℂ) = (1 : ℂ) := by
    rw [← star_mul_self_eq_normSq, hu]
  exact Complex.ofReal_inj.1 (by rw [Complex.ofReal_one]; exact h)

/-- ‖uψ‖² = ‖ψ‖² -/
theorem normSq2_phase (u : ℂ) (hu : star u * u = 1) (ψ : Fin 2 → ℂ) :
    normSq2 (phaseAct u ψ) = normSq2 ψ := by
  simp only [normSq2, phaseAct, Complex.normSq_mul, normSq_phase_factor u hu, one_mul]

/-- 重なりの位相不変性: overlapNorm は CP¹ の点の関数として well-defined。
    左右で独立な位相 u, v を掛けても変わらない -/
theorem overlapNorm_phase (u v : ℂ) (hu : star u * u = 1) (hv : star v * v = 1)
    (ψ φ : Fin 2 → ℂ) :
    overlapNorm (phaseAct u ψ) (phaseAct v φ) = overlapNorm ψ φ := by
  have hright : ip2 ψ (phaseAct v φ) = v * ip2 ψ φ := by
    simp only [ip2, phaseAct]
    ring
  have hip : ip2 (phaseAct u ψ) (phaseAct v φ) = star u * v * ip2 ψ φ := by
    rw [ip2_phase_left, hright]
    ring
  simp only [overlapNorm, hip, normSq2_phase u hu, normSq2_phase v hv,
    Complex.normSq_mul, normSq_star_eq, normSq_phase_factor u hu,
    normSq_phase_factor v hv, one_mul, mul_one]

/-! ### Q4-3 Gram 行列式と Cauchy–Schwarz -/

/-- Gram 行列式の恒等式(純粋な環恒等式、sympy 照合済み):
    ‖ψ‖²‖φ‖² = |⟨ψ|φ⟩|² + |ψ₀φ₁ − ψ₁φ₀|² の ℂ 版 -/
theorem gram_det_identity (ψ φ : Fin 2 → ℂ) :
    (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1) * (star (φ 0) * φ 0 + star (φ 1) * φ 1)
      = (star (ψ 0) * φ 0 + star (ψ 1) * φ 1) * (ψ 0 * star (φ 0) + ψ 1 * star (φ 1))
        + (ψ 0 * φ 1 - ψ 1 * φ 0)
          * (star (ψ 0) * star (φ 1) - star (ψ 1) * star (φ 0)) := by
  ring

/-- Cauchy–Schwarz: |⟨ψ|φ⟩|² ≤ ‖ψ‖² ‖φ‖² -/
theorem cauchy_schwarz2 (ψ φ : Fin 2 → ℂ) :
    Complex.normSq (ip2 ψ φ) ≤ normSq2 ψ * normSq2 φ := by
  have hdet : (0 : ℝ) ≤ Complex.normSq (ψ 0 * φ 1 - ψ 1 * φ 0) :=
    Complex.normSq_nonneg _
  have hreal : normSq2 ψ * normSq2 φ
      = Complex.normSq (ip2 ψ φ) + Complex.normSq (ψ 0 * φ 1 - ψ 1 * φ 0) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, ← ip2_self ψ, ← ip2_self φ,
      ← star_mul_self_eq_normSq (ip2 ψ φ),
      ← star_mul_self_eq_normSq (ψ 0 * φ 1 - ψ 1 * φ 0)]
    have h1 : star (ip2 ψ φ) = ψ 0 * star (φ 0) + ψ 1 * star (φ 1) := by
      rw [(ip2_conj_symm ψ φ).symm]
      simp only [ip2]
      ring
    have h2 : star (ψ 0 * φ 1 - ψ 1 * φ 0)
        = star (φ 1) * star (ψ 0) - star (φ 0) * star (ψ 1) := by
      simp [star_sub, star_mul]
    rw [h1, h2]
    simp only [ip2]
    linear_combination gram_det_identity ψ φ
  rw [hreal]
  linarith

/-- 0 ≤ overlapNorm -/
theorem overlapNorm_nonneg (ψ φ : Fin 2 → ℂ) : 0 ≤ overlapNorm ψ φ :=
  div_nonneg (Complex.normSq_nonneg _)
    (mul_nonneg (normSq2_nonneg ψ) (normSq2_nonneg φ))

/-- overlapNorm ≤ 1(零でない状態)— FS 距離の cos² が [0, 1] に入る -/
theorem overlapNorm_le_one (ψ φ : Fin 2 → ℂ)
    (hψ : normSq2 ψ ≠ 0) (hφ : normSq2 φ ≠ 0) : overlapNorm ψ φ ≤ 1 := by
  have hψ' : 0 < normSq2 ψ := lt_of_le_of_ne' (normSq2_nonneg ψ) hψ
  have hφ' : 0 < normSq2 φ := lt_of_le_of_ne' (normSq2_nonneg φ) hφ
  rw [overlapNorm, div_le_one (mul_pos hψ' hφ')]
  exact cauchy_schwarz2 ψ φ

/-- 自己重なりは 1 -/
theorem overlapNorm_self_of_ne (ψ : Fin 2 → ℂ) (h : normSq2 ψ ≠ 0) :
    overlapNorm ψ ψ = 1 := by
  simp only [overlapNorm, ip2_self, Complex.normSq_ofReal]
  exact div_self (mul_ne_zero h h)

/-! ### Q4-4 射影子 P_ψ = ψψ† -/

/-- 射影子(ランク1): (P_ψ)ᵢⱼ = ψᵢ ψ̄ⱼ -/
def proj2 (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ψ i * star (ψ j)

/-- P_ψ はエルミート -/
theorem proj2_hermitian (ψ : Fin 2 → ℂ) : Matrix.conjTranspose (proj2 ψ) = proj2 ψ := by
  ext i j
  simp [proj2, Matrix.conjTranspose_apply, star_mul, star_star]

/-- 単位ベクトルでは冪等: P_ψ² = P_ψ -/
theorem proj2_mul_self (ψ : Fin 2 → ℂ) (h : ip2 ψ ψ = 1) :
    proj2 ψ * proj2 ψ = proj2 ψ := by
  have h' : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := h
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [proj2]
  linear_combination (ψ i * star (ψ j)) * h'

/-- tr P_ψ = ⟨ψ|ψ⟩ -/
theorem proj2_trace (ψ : Fin 2 → ℂ) : Matrix.trace (proj2 ψ) = ip2 ψ ψ := by
  simp only [Matrix.trace_fin_two, proj2, ip2]
  ring

/-! ### Q4-5 CP¹ のアフィン座標と FS 係数 -/

/-- アフィン座標 z の(未正規化)状態 w(z) = (1, z) -/
def wst (z : ℂ) : Fin 2 → ℂ := ![1, z]

/-- ‖w(z)‖² = 1 + |z|² -/
theorem wst_normSq (z : ℂ) : normSq2 (wst z) = 1 + Complex.normSq z := by
  simp [normSq2, wst, Complex.normSq_one]

/-- ⟨w(z)|w(w)⟩ = 1 + z̄ w -/
theorem wst_ip (z w : ℂ) : ip2 (wst z) (wst w) = 1 + star z * w := by
  simp [ip2, wst]

/-- 重なりの明示式 -/
theorem wst_overlap (z w : ℂ) :
    overlapNorm (wst z) (wst w)
      = Complex.normSq (1 + star z * w) / ((1 + Complex.normSq z) * (1 + Complex.normSq w)) := by
  simp only [overlapNorm, wst_ip, wst_normSq]

/-- FS 係数: ds² = fsCoeff z · dz dz̄、fsCoeff z = 1/(1 + |z|²)² -/
noncomputable def fsCoeff (z : ℂ) : ℝ := 1 / (1 + Complex.normSq z) ^ 2

/-- fsCoeff > 0 -/
theorem fsCoeff_pos (z : ℂ) : 0 < fsCoeff z := by
  have h : (0 : ℝ) < 1 + Complex.normSq z := by
    have h0 := Complex.normSq_nonneg z
    linarith
  unfold fsCoeff
  exact div_pos one_pos (pow_pos h 2)

/-- チャート変換 z ↦ z⁻¹: fsCoeff z⁻¹ = |z|⁴ fsCoeff z
    (ds² = |dz|²/(1+|z|²)² が他のアフィン座標でも同形になる変換則。
    恒等式の向きは sympy で照合して補正した) -/
theorem fsCoeff_inv_chart (z : ℂ) (hz : z ≠ 0) :
    fsCoeff z⁻¹ = (Complex.normSq z) ^ 2 * fsCoeff z := by
  have hn : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.2 hz
  have hn0 : Complex.normSq z ≠ 0 := hn.ne'
  have h1 : (1 : ℝ) + Complex.normSq z ≠ 0 := by
    have h0 := Complex.normSq_nonneg z
    positivity
  unfold fsCoeff
  rw [Complex.normSq_inv]
  field_simp
  ring

/-! ### Q4-6/Q4-7 重ね合わせの幾何と Born 規則の入口 -/

/-- 基底状態 e₁ = (1, 0), e₂ = (0, 1) -/
def e1 : Fin 2 → ℂ := ![1, 0]

def e2 : Fin 2 → ℂ := ![0, 1]

/-- 重ね合わせの弧 ψ(t) = (cos t, sin t) — 直交基底の実重ね合わせ -/
noncomputable def arc (t : ℝ) : Fin 2 → ℂ := ![(Real.cos t : ℂ), (Real.sin t : ℂ)]

/-- 弧は単位ベクトル -/
theorem arc_unit (t : ℝ) : normSq2 (arc t) = 1 := by
  simp only [normSq2, arc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.normSq_ofReal]
  rw [← pow_two, ← pow_two]
  exact Real.cos_sq_add_sin_sq t

/-- 弧の内積 ⟨ψ(s)|ψ(t)⟩ = ↑(cos (s − t)) -/
theorem arc_ip (s t : ℝ) : ip2 (arc s) (arc t) = (Real.cos (s - t) : ℂ) := by
  have h1 : Real.cos s * Real.cos t + Real.sin s * Real.sin t = Real.cos (s - t) :=
    (Real.cos_sub s t).symm
  simp only [ip2, arc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [h1]

/-- 弧の重なり: overlapNorm(ψ(s), ψ(t)) = cos²(t − s)。
    FS 距離がパラメータ差そのもの — 重ね合わせの直線が CP¹ の測地線に
    対応することの代数的影 -/
theorem arc_overlap (s t : ℝ) : overlapNorm (arc s) (arc t) = Real.cos (t - s) ^ 2 := by
  have h2 : Real.cos (s - t) = Real.cos (t - s) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  simp only [overlapNorm, arc_ip, arc_unit, mul_one, div_one, Complex.normSq_ofReal, h2]
  ring

/-- Born 規則の入口: 重ね合わせ (a, b) が e₁ に落ちる重なり
    = |a|² / (|a|² + |b|²) -/
theorem born_prob (a b : ℂ) :
    overlapNorm ![a, b] e1
      = Complex.normSq a / (Complex.normSq a + Complex.normSq b) := by
  simp [overlapNorm, ip2, normSq2, e1, normSq_star_eq]

/-! ### Q4-8 足場の量子計量との橋(実数恒等式) -/

/-- 足場 `quantum_metric`/`pullback_metric` の対角成分:
    E² = m² + p² のとき 1/E² − p²/E⁴ = m²/E⁴ -/
theorem scaffold_diag_component (m p : ℝ) :
    1 / (m ^ 2 + p ^ 2) - p ^ 2 / (m ^ 2 + p ^ 2) ^ 2 = m ^ 2 / (m ^ 2 + p ^ 2) ^ 2 := by
  by_cases h : m ^ 2 + p ^ 2 = 0
  · rw [h]
    simp
  · field_simp
    ring

/-- 足場の量子計量のトレース: Σᵢ (1/E² − pᵢ²/E⁴) = (3m² + 2|p|²)/E⁴
    (E² = m² + |p|² のもとで。足場の g^Q = ½ × S³ 計量のトレース側の照合) -/
theorem scaffold_trace (m : ℝ) (p : Fin 3 → ℝ) (E2 : ℝ)
    (hE : E2 = m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) (hE0 : E2 ≠ 0) :
    (1 / E2 - p 0 ^ 2 / E2 ^ 2) + (1 / E2 - p 1 ^ 2 / E2 ^ 2) + (1 / E2 - p 2 ^ 2 / E2 ^ 2)
      = (3 * m ^ 2 + 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) / E2 ^ 2 := by
  have hcomp : ∀ x : ℝ, 1 / E2 - x / E2 ^ 2 = (E2 - x) / E2 ^ 2 := by
    intro x
    field_simp
    ring
  rw [hcomp (p 0 ^ 2), hcomp (p 1 ^ 2), hcomp (p 2 ^ 2), ← add_div, ← add_div]
  congr 1
  rw [hE]
  ring

end CFT.Q4
