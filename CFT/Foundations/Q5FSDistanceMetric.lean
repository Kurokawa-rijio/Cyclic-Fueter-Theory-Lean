/-
  Q5 第2段: FS 距離の三角不等式と測地距離の同一視 (CP¹・Bloch 球経由)
  (2026-11-24、qg-propositions-25min 18:56 の回)

  命題帳 Q5 の残り「FS 距離と測地距離の同一視」のうち、Bloch 球モデルでの
  部分を形式化する。Q4-3 で FS 距離は Bloch 角の半分 d = γ/2 であること
  (bloch_fsDist) と、子午線に沿う FS 弧長が θ/2 であることまで示された。
  本段では任意の二つの Bloch 状態の間の FS 距離について、以下を示す。

  ## 主結果
  - `sphAngle_triangle`: 単位球面 S² 上の角の三角不等式
    γ(u,w) ≤ γ(u,v) + γ(v,w)。証明の核心は射影の恒等式
    (u−(u·v)v)·(w−(v·w)v) = u·w − (u·v)(v·w) と Cauchy–Schwarz
    (3 次元 Lagrange 恒等式) から cos γ(u,w) ≥ cos(γ(u,v)+γ(v,w)) を
    得て、cos の [0,π] での狭義単調減少で角に移すこと。
  - `fsDist_triangle_bloch`: Bloch 状態の FS 距離の三角不等式。
  - `fsDist_eq_blochGeoDist`: FS 距離 = Bloch 測地距離 γ/2。
    FS 計量は round 計量の 1/4 倍 (Q4-3) なので、測地距離は大円距離の
    1/2 であり、FS 距離と一致する。これが Q5 の「FS 距離と測地距離の
    同一視」の Bloch 球モデルでの形。
  - `fsDist_bloch_metric`: Bloch 状態に制限した FS 距離は計量の公理
    (非負・対称・三角不等式) を満たす。`fsDist_eq_zero_iff_bloch` も
    併せて、d = 0 ⟺ Bloch ベクトルが等しい。
  - 副産物として Q4 の残り「距離の三角不等式」も CP¹ (Bloch 状態) の
    範囲で閉じる。

  ## 検証
  - 射影の恒等式・ノルム恒等式・3 次元 Lagrange 恒等式は sympy で照合済み。
  - 三角不等式の核心の不等式 cos a ≥ cos(b+c) は乱数 5 組で数値確認済み。
  - フロートの桁は証明に使わず、Lean の定理が本体。

  ## 残り
  - 一般の CPⁿ (n ≥ 2): Gram 行列式のランク論法が要るため未着手。
  - 測地距離の経路長 (inf) としての定義と、その FS 距離との同一視:
    本段は Bloch 球モデルで大円距離を測地距離の定義として採用した。
    一般の曲線の長さの下限としての定式化は未着手。
  - 一般の測地線方程式。
  - Gleason の定理 (dim ≥ 3) は OPEN として範囲外 (Q5-1 と同じ)。
-/
import CFT.Foundations.Q4BlochSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace CFT.Q5

/-! ### ℝ³ のドット積 (Q4 の dot3) の補題 -/

/-- ドット積の対称性 -/
theorem dot3_comm (v w : Fin 3 → ℝ) :
    CFT.Q4.dot3 v w = CFT.Q4.dot3 w v := by
  show v 0 * w 0 + v 1 * w 1 + v 2 * w 2
      = w 0 * v 0 + w 1 * v 1 + w 2 * v 2
  ring

/-- ノルムの二乗は非負 -/
theorem dot3_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ CFT.Q4.dot3 v v := by
  show 0 ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _)

/-- ノルム 0 のベクトルは零ベクトル -/
theorem dot3_self_eq_zero (v : Fin 3 → ℝ) (h : CFT.Q4.dot3 v v = 0) : v = 0 := by
  have h0 : v 0 = 0 := by
    have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := h
    have ha : 0 ≤ v 0 * v 0 := mul_self_nonneg _
    have hb : 0 ≤ v 1 * v 1 := mul_self_nonneg _
    have hc : 0 ≤ v 2 * v 2 := mul_self_nonneg _
    have hz : v 0 * v 0 = 0 := by linarith
    exact mul_self_eq_zero.mp hz
  have h1 : v 1 = 0 := by
    have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := h
    have ha : 0 ≤ v 0 * v 0 := mul_self_nonneg _
    have hb : 0 ≤ v 1 * v 1 := mul_self_nonneg _
    have hc : 0 ≤ v 2 * v 2 := mul_self_nonneg _
    have hz : v 1 * v 1 = 0 := by linarith
    exact mul_self_eq_zero.mp hz
  have h2 : v 2 = 0 := by
    have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := h
    have ha : 0 ≤ v 0 * v 0 := mul_self_nonneg _
    have hb : 0 ≤ v 1 * v 1 := mul_self_nonneg _
    have hc : 0 ≤ v 2 * v 2 := mul_self_nonneg _
    have hz : v 2 * v 2 = 0 := by linarith
    exact mul_self_eq_zero.mp hz
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- スカラー倍の左への出し入れ -/
theorem dot3_smul_left (a : ℝ) (v w : Fin 3 → ℝ) :
    CFT.Q4.dot3 (a • v) w = a * CFT.Q4.dot3 v w := by
  show (a * v 0) * w 0 + (a * v 1) * w 1 + (a * v 2) * w 2
      = a * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)
  ring

/-- スカラー倍の右への出し入れ -/
theorem dot3_smul_right (a : ℝ) (v w : Fin 3 → ℝ) :
    CFT.Q4.dot3 v (a • w) = a * CFT.Q4.dot3 v w := by
  show v 0 * (a * w 0) + v 1 * (a * w 1) + v 2 * (a * w 2)
      = a * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)
  ring

/-- 差の左への分配 -/
theorem dot3_sub_left (u v w : Fin 3 → ℝ) :
    CFT.Q4.dot3 (u - v) w = CFT.Q4.dot3 u w - CFT.Q4.dot3 v w := by
  show (u 0 - v 0) * w 0 + (u 1 - v 1) * w 1 + (u 2 - v 2) * w 2
      = (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)
        - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)
  ring

/-- 差の右への分配 -/
theorem dot3_sub_right (u v w : Fin 3 → ℝ) :
    CFT.Q4.dot3 u (v - w) = CFT.Q4.dot3 u v - CFT.Q4.dot3 u w := by
  show u 0 * (v 0 - w 0) + u 1 * (v 1 - w 1) + u 2 * (v 2 - w 2)
      = (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
        - (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)
  ring

/-- 3 次元 Cauchy–Schwarz (Lagrange 恒等式による) -/
theorem dot3_sq_le (x y : Fin 3 → ℝ) :
    (CFT.Q4.dot3 x y) ^ 2 ≤ CFT.Q4.dot3 x x * CFT.Q4.dot3 y y := by
  have hlag : CFT.Q4.dot3 x x * CFT.Q4.dot3 y y - (CFT.Q4.dot3 x y) ^ 2
      = (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2
        + (x 1 * y 2 - x 2 * y 1) ^ 2 := by
    show (x 0 * x 0 + x 1 * x 1 + x 2 * x 2)
          * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)
        - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2
        = (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2
          + (x 1 * y 2 - x 2 * y 1) ^ 2
    ring
  have hnn : 0 ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2
      + (x 1 * y 2 - x 2 * y 1) ^ 2 := by positivity
  linarith

/-- Cauchy–Schwarz の絶対値形 -/
theorem dot3_abs_le (x y : Fin 3 → ℝ) :
    |CFT.Q4.dot3 x y|
      ≤ Real.sqrt (CFT.Q4.dot3 x x) * Real.sqrt (CFT.Q4.dot3 y y) := by
  have h := dot3_sq_le x y
  have hnn : 0 ≤ CFT.Q4.dot3 x x := dot3_self_nonneg x
  calc |CFT.Q4.dot3 x y| = Real.sqrt ((CFT.Q4.dot3 x y) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (CFT.Q4.dot3 x x * CFT.Q4.dot3 y y) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (CFT.Q4.dot3 x x) * Real.sqrt (CFT.Q4.dot3 y y) :=
        Real.sqrt_mul hnn _

/-- 単位ベクトル同士の内積は絶対値 1 以下 -/
theorem dot3_abs_le_one_of_unit {u v : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1) :
    |CFT.Q4.dot3 u v| ≤ 1 := by
  have h := dot3_abs_le u v
  rw [hu, hv, Real.sqrt_one, mul_one] at h
  exact h

/-- 単位ベクトル同士の内積は 1 以下 -/
theorem dot3_le_one_of_unit {u v : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1) :
    CFT.Q4.dot3 u v ≤ 1 :=
  le_of_abs_le (dot3_abs_le_one_of_unit hu hv)

/-- 単位ベクトル同士の内積は −1 以上 -/
theorem dot3_ge_neg_one_of_unit {u v : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1) :
    -1 ≤ CFT.Q4.dot3 u v :=
  neg_le_of_abs_le (dot3_abs_le_one_of_unit hu hv)

/-! ### 射影の恒等式 -/

/-- 射影の恒等式: (u−(u·v)v)·(w−(v·w)v) = u·w − (u·v)(v·w) (v が単位のとき) -/
theorem dot3_sub_smul_proj (u v w : Fin 3 → ℝ) (hv : CFT.Q4.dot3 v v = 1) :
    CFT.Q4.dot3 (u - CFT.Q4.dot3 u v • v) (w - CFT.Q4.dot3 w v • v)
      = CFT.Q4.dot3 u w - CFT.Q4.dot3 u v * CFT.Q4.dot3 w v := by
  have key : CFT.Q4.dot3 (u - CFT.Q4.dot3 u v • v) (w - CFT.Q4.dot3 w v • v)
      = CFT.Q4.dot3 u w - CFT.Q4.dot3 u v * CFT.Q4.dot3 w v
        + CFT.Q4.dot3 u v * CFT.Q4.dot3 w v * (CFT.Q4.dot3 v v - 1) := by
    simp only [CFT.Q4.dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv, sub_self, mul_zero, add_zero] at key
  exact key

/-- 射影したベクトルのノルムの二乗 = 1 − (u·v)² (u, v が単位のとき) -/
theorem dot3_self_sub_smul_proj (u v : Fin 3 → ℝ)
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1) :
    CFT.Q4.dot3 (u - CFT.Q4.dot3 u v • v) (u - CFT.Q4.dot3 u v • v)
      = 1 - (CFT.Q4.dot3 u v) ^ 2 := by
  have key : CFT.Q4.dot3 (u - CFT.Q4.dot3 u v • v) (u - CFT.Q4.dot3 u v • v)
      = 1 - (CFT.Q4.dot3 u v) ^ 2 + (CFT.Q4.dot3 u u - 1)
        + (CFT.Q4.dot3 u v) ^ 2 * (CFT.Q4.dot3 v v - 1) := by
    simp only [CFT.Q4.dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hu, hv] at key
  simpa using key

/-! ### 球面角とその三角不等式 -/

/-- 二つのベクトルのなす角 γ ∈ [0,π] -/
noncomputable def sphAngle (u v : Fin 3 → ℝ) : ℝ :=
  Real.arccos (CFT.Q4.dot3 u v)

/-- 角は非負 -/
theorem sphAngle_nonneg (u v : Fin 3 → ℝ) : 0 ≤ sphAngle u v :=
  Real.arccos_nonneg _

/-- 角は π 以下 -/
theorem sphAngle_le_pi (u v : Fin 3 → ℝ) : sphAngle u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- 角の対称性 -/
theorem sphAngle_comm (u v : Fin 3 → ℝ) : sphAngle u v = sphAngle v u := by
  show Real.arccos (CFT.Q4.dot3 u v) = Real.arccos (CFT.Q4.dot3 v u)
  rw [dot3_comm]

/-- 自分自身との角は 0 -/
theorem sphAngle_self (u : Fin 3 → ℝ) (h : CFT.Q4.dot3 u u = 1) :
    sphAngle u u = 0 := by
  show Real.arccos (CFT.Q4.dot3 u u) = 0
  rw [h]
  exact Real.arccos_one

/-- 角の cos は内積 -/
theorem sphAngle_cos {u v : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1) :
    Real.cos (sphAngle u v) = CFT.Q4.dot3 u v :=
  Real.cos_arccos (dot3_ge_neg_one_of_unit hu hv) (dot3_le_one_of_unit hu hv)

/-- 角の sin は √(1 − 内積²) -/
theorem sphAngle_sin (u v : Fin 3 → ℝ) :
    Real.sin (sphAngle u v) = Real.sqrt (1 - (CFT.Q4.dot3 u v) ^ 2) :=
  Real.sin_arccos _

/-- 角が 0 ⟺ 二つの単位ベクトルが等しい -/
theorem sphAngle_eq_zero_iff {u v : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1) :
    sphAngle u v = 0 ↔ u = v := by
  constructor
  · intro h
    have h1 : 1 ≤ CFT.Q4.dot3 u v := by
      have h' : Real.arccos (CFT.Q4.dot3 u v) = 0 := h
      exact (Real.arccos_eq_zero).mp h'
    have h1' : CFT.Q4.dot3 u v = 1 := le_antisymm (dot3_le_one_of_unit hu hv) h1
    have h2 : CFT.Q4.dot3 (u - v) (u - v) = 0 := by
      have e1 : CFT.Q4.dot3 (u - v) (u - v)
          = CFT.Q4.dot3 u u - CFT.Q4.dot3 u v
            - (CFT.Q4.dot3 v u - CFT.Q4.dot3 v v) := by
        rw [dot3_sub_left, dot3_sub_right, dot3_sub_right]
      rw [e1, dot3_comm v u, hu, hv, h1']
      norm_num
    have h3 : u - v = 0 := dot3_self_eq_zero _ h2
    exact sub_eq_zero.mp h3
  · intro h
    subst h
    exact sphAngle_self u hu

/-- 球面角の三角不等式 -/
theorem sphAngle_triangle {u v w : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1)
    (hw : CFT.Q4.dot3 w w = 1) :
    sphAngle u w ≤ sphAngle u v + sphAngle v w := by
  have ha0 : 0 ≤ sphAngle u w := sphAngle_nonneg _ _
  have haπ : sphAngle u w ≤ Real.pi := sphAngle_le_pi _ _
  have hb0 : 0 ≤ sphAngle u v := sphAngle_nonneg _ _
  have hbπ : sphAngle u v ≤ Real.pi := sphAngle_le_pi _ _
  have hc0 : 0 ≤ sphAngle v w := sphAngle_nonneg _ _
  have hcπ : sphAngle v w ≤ Real.pi := sphAngle_le_pi _ _
  -- 射影の恒等式と Cauchy–Schwarz から cos の評価
  have hproj := dot3_sub_smul_proj u v w hv
  rw [dot3_comm w v] at hproj
  have hcs := neg_le_of_abs_le
    (dot3_abs_le (u - CFT.Q4.dot3 u v • v) (w - CFT.Q4.dot3 v w • v))
  have hnorm1 : Real.sqrt
      (CFT.Q4.dot3 (u - CFT.Q4.dot3 u v • v) (u - CFT.Q4.dot3 u v • v))
      = Real.sin (sphAngle u v) := by
    rw [dot3_self_sub_smul_proj u v hu hv]
    exact (sphAngle_sin u v).symm
  have hnorm2 : Real.sqrt
      (CFT.Q4.dot3 (w - CFT.Q4.dot3 v w • v) (w - CFT.Q4.dot3 v w • v))
      = Real.sin (sphAngle v w) := by
    have h := dot3_self_sub_smul_proj w v hw hv
    rw [dot3_comm w v] at h
    rw [h]
    exact (sphAngle_sin v w).symm
  rw [hnorm1, hnorm2] at hcs
  have hmain : Real.cos (sphAngle u v) * Real.cos (sphAngle v w)
      - Real.sin (sphAngle u v) * Real.sin (sphAngle v w)
      ≤ CFT.Q4.dot3 u w := by
    rw [sphAngle_cos hu hv, sphAngle_cos hv hw]
    linarith
  have hcos : Real.cos (sphAngle u v + sphAngle v w)
      ≤ Real.cos (sphAngle u w) := by
    rw [Real.cos_add, sphAngle_cos hu hw]
    exact hmain
  by_cases hbc : sphAngle u v + sphAngle v w ≤ Real.pi
  · by_contra hlt
    push_neg at hlt
    have hcoslt : Real.cos (sphAngle u w)
        < Real.cos (sphAngle u v + sphAngle v w) :=
      Real.strictAntiOn_cos ⟨by linarith, hbc⟩ ⟨ha0, haπ⟩ hlt
    linarith
  · push_neg at hbc
    linarith

/-! ### FS 距離への橋 -/

/-- FS 距離は非負 -/
theorem fsDist_nonneg (ψ φ : Fin 2 → ℂ) : 0 ≤ fsDist ψ φ :=
  Real.arccos_nonneg _

/-- FS 距離は対称 -/
theorem fsDist_comm (ψ φ : Fin 2 → ℂ) : fsDist ψ φ = fsDist φ ψ := by
  show Real.arccos (Complex.abs (innC ψ φ))
      = Real.arccos (Complex.abs (innC φ ψ))
  rw [innC_conj_symm, Complex.abs_conj]

/-- FS 距離は π/2 以下 -/
theorem fsDist_le_pi_div_two (ψ φ : Fin 2 → ℂ) : fsDist ψ φ ≤ Real.pi / 2 := by
  show Real.arccos (Complex.abs (innC ψ φ)) ≤ Real.pi / 2
  rw [Real.arccos_le_pi_div_two, Complex.abs_apply]
  exact Real.sqrt_nonneg _

/-- 球面角は Bloch 角と一致 -/
theorem sphAngle_bloch (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    sphAngle (CFT.Q4.blochVec θ₁ φ₁) (CFT.Q4.blochVec θ₂ φ₂)
      = CFT.Q4.blochAngle θ₁ φ₁ θ₂ φ₂ :=
  rfl

/-- FS 距離は Bloch 角の半分 -/
theorem fsDist_eq_half_sphAngle_bloch (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂)
      = sphAngle (CFT.Q4.blochVec θ₁ φ₁) (CFT.Q4.blochVec θ₂ φ₂) / 2 := by
  rw [sphAngle_bloch]
  exact CFT.Q4.bloch_fsDist θ₁ φ₁ θ₂ φ₂

/-- Bloch 状態の FS 距離の三角不等式 -/
theorem fsDist_triangle_bloch (θ₁ φ₁ θ₂ φ₂ θ₃ φ₃ : ℝ) :
    fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₃ φ₃)
      ≤ fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂)
        + fsDist (CFT.Q4.blochState θ₂ φ₂) (CFT.Q4.blochState θ₃ φ₃) := by
  rw [fsDist_eq_half_sphAngle_bloch, fsDist_eq_half_sphAngle_bloch,
    fsDist_eq_half_sphAngle_bloch]
  have h := sphAngle_triangle (CFT.Q4.blochVec_dot_self θ₁ φ₁)
    (CFT.Q4.blochVec_dot_self θ₂ φ₂) (CFT.Q4.blochVec_dot_self θ₃ φ₃)
  linarith

/-- FS 距離が 0 ⟺ Bloch ベクトルが等しい -/
theorem fsDist_eq_zero_iff_bloch (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂) = 0
      ↔ CFT.Q4.blochVec θ₁ φ₁ = CFT.Q4.blochVec θ₂ φ₂ := by
  rw [fsDist_eq_half_sphAngle_bloch]
  constructor
  · intro h
    have h0 : sphAngle (CFT.Q4.blochVec θ₁ φ₁) (CFT.Q4.blochVec θ₂ φ₂) = 0 := by
      linarith
    exact (sphAngle_eq_zero_iff (CFT.Q4.blochVec_dot_self θ₁ φ₁)
      (CFT.Q4.blochVec_dot_self θ₂ φ₂)).mp h0
  · intro h
    rw [h]
    have hs := sphAngle_self (CFT.Q4.blochVec θ₂ φ₂)
      (CFT.Q4.blochVec_dot_self θ₂ φ₂)
    rw [hs]
    norm_num

/-! ### Bloch 測地距離 -/

/-- Bloch 球上の FS 測地距離: FS 計量は round 計量の 1/4 倍 (Q4-3) なので、
    測地距離は大円距離 (Bloch 角 γ) の 1/2。 -/
noncomputable def blochGeoDist (u v : Fin 3 → ℝ) : ℝ := sphAngle u v / 2

/-- 測地距離は非負 -/
theorem blochGeoDist_nonneg (u v : Fin 3 → ℝ) : 0 ≤ blochGeoDist u v := by
  unfold blochGeoDist
  have h := sphAngle_nonneg u v
  linarith

/-- 自分自身との測地距離は 0 -/
theorem blochGeoDist_self (u : Fin 3 → ℝ) (h : CFT.Q4.dot3 u u = 1) :
    blochGeoDist u u = 0 := by
  unfold blochGeoDist
  rw [sphAngle_self u h]
  norm_num

/-- 測地距離は対称 -/
theorem blochGeoDist_comm (u v : Fin 3 → ℝ) :
    blochGeoDist u v = blochGeoDist v u := by
  unfold blochGeoDist
  rw [sphAngle_comm]

/-- 測地距離の三角不等式 -/
theorem blochGeoDist_triangle {u v w : Fin 3 → ℝ}
    (hu : CFT.Q4.dot3 u u = 1) (hv : CFT.Q4.dot3 v v = 1)
    (hw : CFT.Q4.dot3 w w = 1) :
    blochGeoDist u w ≤ blochGeoDist u v + blochGeoDist v w := by
  unfold blochGeoDist
  have h := sphAngle_triangle hu hv hw
  linarith

/-- FS 距離は Bloch 測地距離に等しい -/
theorem fsDist_eq_blochGeoDist (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂)
      = blochGeoDist (CFT.Q4.blochVec θ₁ φ₁) (CFT.Q4.blochVec θ₂ φ₂) := by
  unfold blochGeoDist
  exact fsDist_eq_half_sphAngle_bloch θ₁ φ₁ θ₂ φ₂

/-- Bloch 状態に制限した FS 距離は計量の公理を満たす -/
theorem fsDist_bloch_metric (θ₁ φ₁ θ₂ φ₂ θ₃ φ₃ : ℝ) :
    0 ≤ fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂)
      ∧ fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂)
        = fsDist (CFT.Q4.blochState θ₂ φ₂) (CFT.Q4.blochState θ₁ φ₁)
      ∧ fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₃ φ₃)
        ≤ fsDist (CFT.Q4.blochState θ₁ φ₁) (CFT.Q4.blochState θ₂ φ₂)
          + fsDist (CFT.Q4.blochState θ₂ φ₂) (CFT.Q4.blochState θ₃ φ₃) :=
  ⟨fsDist_nonneg _ _, fsDist_comm _ _, fsDist_triangle_bloch θ₁ φ₁ θ₂ φ₂ θ₃ φ₃⟩

end CFT.Q5
