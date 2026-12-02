/-
  Q4 第2段: 量子幾何テンソルと Fubini–Study 計量の同一視(CP¹)
  (2026-11-24、qg-propositions-25min 16:56 の回)

  命題帳 Q4 の残り(第1段 Q4FubiniStudy.lean の後)のうち、
  「量子幾何テンソルの実部 = FS 計量、虚部 = Berry 曲率」の CP¹ での同一視を
  形式化する。量子幾何テンソル(Provost–Vallee 1980)
    Q_μν = ⟨∂_μψ|∂_νψ⟩ − ⟨∂_μψ|ψ⟩⟨ψ|∂_νψ⟩
  について、以下を示す。

  ## 方法: 非正規化切断による表示
  アフィン切断 w(z) = (1, z) に対し、規格化状態 ψ = w/‖w‖ の QGT は
  非正規化表示
    Q(u, v) = (⟨u|v⟩⟨w|w⟩ − ⟨u|w⟩⟨w|v⟩) / ⟨w|w⟩²
  (u, v は w の微分ベクトル)に等しい。等しいことは sympy で照合済み
  (規格化版の直接計算: Q_zz = 1/(1+|z|²)²、Q_z z̄ = 0)。
  本ファイルではこの表示を `qgtPair` として定義し、その成分を計算する。
  規格化版との同値性の Lean 証明は後半(Q4-2b)で与える。

  ## 主結果
  - `qgt_zz`, `qgt_xx`, `qgt_yy`: Q の対角成分 = fsCoeff z = 1/(1+|z|²)²。
    すなわち Re Q = FS 計量。
  - `qgt_zzbar`: Q_{z z̄} = 0(正則切断の帰結)。
  - `qgt_xy`, `qgt_yx`: Q_xy = i·fsCoeff z、Q_yx = −i·fsCoeff z。
    すなわち Im Q_xy = fsCoeff z、Berry 曲率 F_xy = −2 Im Q_xy = −2 fsCoeff z。
  - `qgt_hermitian`: Q はエルミート(Q_νμ = Q̄_μν)。

  ## 規格化版との同値性(Q4-2b)
  - `psiN_unit`: 規格化状態 ψ(z) = w(z)/√(1+|z|²) は単位ベクトル。
  - `qgt_norm_zz`: 規格化状態の直接の定義による Q_zz も fsCoeff z に等しい。
    すなわち非正規化表示 `qgtPair` は規格化定義と一致する。
  - `qgt_norm_zzbar`: 規格化版でも Q_{z z̄} = 0。

  ## 残り
  - 一般の CPⁿ(n ≥ 2): Gram 行列式のランク論法が要るため未着手。
    まず n = 3 で同じ形が通るか試すのが次の一手。
  - 距離 d = arccos √overlapNorm の三角不等式・測地線方程式。
  - Bloch 球との対応(立体射影での fsCoeff と単位球面計量の定数倍関係)。
  - 足場の Berry 接続 A_B(運動量空間の正エネルギー状態族)との直接の接続は
    別系のため本段では扱わない。虚部が Berry 曲率であることは本ファイルの
    Q_xy の形で示した。
-/
import CFT.Foundations.Q4FubiniStudy

namespace CFT.Q4

/-! ### Q4-2a 非正規化切断による量子幾何テンソル -/

/-- w(z) = (1, z) の z 微分 ∂_z w = (0, 1) -/
def dwDz : Fin 2 → ℂ := ![0, 1]

/-- w(z) = (1, z) の z̄ 微分 ∂_z̄ w = (0, 0)(w は z の正則関数) -/
def dwDzb : Fin 2 → ℂ := ![0, 0]

/-- w(z) = (1, z) の x 微分 ∂_x w = (0, 1)(z = x + iy) -/
def dwDx : Fin 2 → ℂ := ![0, 1]

/-- w(z) = (1, z) の y 微分 ∂_y w = (0, i)(z = x + iy) -/
def dwDy : Fin 2 → ℂ := ![0, Complex.I]

/-- 非正規化切断による量子幾何テンソル:
    Q(u, v) = (⟨u|v⟩⟨w|w⟩ − ⟨u|w⟩⟨w|v⟩) / ⟨w|w⟩² -/
noncomputable def qgtPair (u v : Fin 2 → ℂ) (z : ℂ) : ℂ :=
  (ip2 u v * (normSq2 (wst z) : ℂ) - ip2 u (wst z) * ip2 (wst z) v)
    / (normSq2 (wst z) : ℂ) ^ 2

/-- ⟨∂_z w|∂_z w⟩ = 1 -/
theorem ip2_dwDz_self : ip2 dwDz dwDz = 1 := by
  simp [ip2, dwDz]

/-- ⟨∂_z w|w⟩ = z -/
theorem ip2_dwDz_wst (z : ℂ) : ip2 dwDz (wst z) = z := by
  simp [ip2, dwDz, wst]

/-- ⟨w|∂_z w⟩ = z̄ -/
theorem ip2_wst_dwDz (z : ℂ) : ip2 (wst z) dwDz = star z := by
  simp [ip2, dwDz, wst]

/-- ⟨∂_x w|∂_x w⟩ = 1 -/
theorem ip2_dwDx_self : ip2 dwDx dwDx = 1 := by
  simp [ip2, dwDx]

/-- ⟨∂_x w|w⟩ = z -/
theorem ip2_dwDx_wst (z : ℂ) : ip2 dwDx (wst z) = z := by
  simp [ip2, dwDx, wst]

/-- ⟨w|∂_x w⟩ = z̄ -/
theorem ip2_wst_dwDx (z : ℂ) : ip2 (wst z) dwDx = star z := by
  simp [ip2, dwDx, wst]

/-- ⟨∂_y w|∂_y w⟩ = 1 -/
theorem ip2_dwDy_self : ip2 dwDy dwDy = 1 := by
  simp [ip2, dwDy]

/-- ⟨∂_y w|w⟩ = −i z -/
theorem ip2_dwDy_wst (z : ℂ) : ip2 dwDy (wst z) = -Complex.I * z := by
  simp [ip2, dwDy, wst]

/-- ⟨w|∂_y w⟩ = i z̄ -/
theorem ip2_wst_dwDy (z : ℂ) : ip2 (wst z) dwDy = Complex.I * star z := by
  have h : ip2 (wst z) dwDy = star z * Complex.I := by simp [ip2, dwDy, wst]
  rw [h, mul_comm]

/-- ⟨∂_x w|∂_y w⟩ = i -/
theorem ip2_dwDx_dwDy : ip2 dwDx dwDy = Complex.I := by
  simp [ip2, dwDx, dwDy]

/-- ⟨∂_y w|∂_x w⟩ = −i -/
theorem ip2_dwDy_dwDx : ip2 dwDy dwDx = -Complex.I := by
  simp [ip2, dwDy, dwDx]

/-- ⟨∂_z w|∂_z̄ w⟩ = 0 -/
theorem ip2_dwDz_dwDzb : ip2 dwDz dwDzb = 0 := by
  simp [ip2, dwDz, dwDzb]

/-- ⟨∂_z̄ w|w⟩ = 0 -/
theorem ip2_dwDzb_wst (z : ℂ) : ip2 dwDzb (wst z) = 0 := by
  simp [ip2, dwDzb, wst]

private theorem qgt_ne_zero (z : ℂ) : (1 + Complex.normSq z : ℝ) ≠ 0 := by
  have h0 := Complex.normSq_nonneg z
  positivity

private theorem star_ofReal_cast (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp

/-- Q_zz = fsCoeff z。量子幾何テンソルの正則-正則成分が FS 係数に等しい -/
theorem qgt_zz (z : ℂ) : qgtPair dwDz dwDz z = (fsCoeff z : ℂ) := by
  have hS := qgt_ne_zero z
  simp only [qgtPair, ip2_dwDz_self, ip2_dwDz_wst, ip2_wst_dwDz, wst_normSq]
  rw [mul_comm z (star z), star_mul_self_eq_normSq]
  unfold fsCoeff
  push_cast
  field_simp

/-- ⟨w|∂_z̄ w⟩ = 0 -/
theorem ip2_wst_dwDzb (z : ℂ) : ip2 (wst z) dwDzb = 0 := by
  simp [ip2, dwDzb, wst]

/-- Q_{z z̄} = 0。正則切断では混合成分は消える -/
theorem qgt_zzbar (z : ℂ) : qgtPair dwDz dwDzb z = 0 := by
  simp only [qgtPair, ip2_dwDz_dwDzb, ip2_dwDz_wst, ip2_wst_dwDzb, wst_normSq]
  simp

/-- Q_xx = fsCoeff z。実部が FS 計量の xx 成分 -/
theorem qgt_xx (z : ℂ) : qgtPair dwDx dwDx z = (fsCoeff z : ℂ) := by
  have hS := qgt_ne_zero z
  simp only [qgtPair, ip2_dwDx_self, ip2_dwDx_wst, ip2_wst_dwDx, wst_normSq]
  rw [mul_comm z (star z), star_mul_self_eq_normSq]
  unfold fsCoeff
  push_cast
  field_simp

/-- Q_yy = fsCoeff z。実部が FS 計量の yy 成分 -/
theorem qgt_yy (z : ℂ) : qgtPair dwDy dwDy z = (fsCoeff z : ℂ) := by
  have hS := qgt_ne_zero z
  simp only [qgtPair, ip2_dwDy_self, ip2_dwDy_wst, ip2_wst_dwDy, wst_normSq]
  have h1 : (-Complex.I * z) * (Complex.I * star z)
      = (Complex.normSq z : ℂ) := by
    rw [show (-Complex.I * z) * (Complex.I * star z)
        = -(Complex.I * Complex.I) * (z * star z) by ring,
      Complex.I_mul_I, mul_comm z (star z), star_mul_self_eq_normSq]
    simp
  rw [h1]
  unfold fsCoeff
  push_cast
  field_simp

/-- Q_xy = i · fsCoeff z。虚部が Berry 曲率の種 -/
theorem qgt_xy (z : ℂ) : qgtPair dwDx dwDy z = Complex.I * (fsCoeff z : ℂ) := by
  have hS := qgt_ne_zero z
  simp only [qgtPair, ip2_dwDx_dwDy, ip2_dwDx_wst, ip2_wst_dwDy, wst_normSq]
  have h1 : z * (Complex.I * star z) = (Complex.normSq z : ℂ) * Complex.I := by
    rw [show z * (Complex.I * star z) = Complex.I * (z * star z) by ring,
      mul_comm z (star z), star_mul_self_eq_normSq]
    exact mul_comm _ _
  rw [h1]
  unfold fsCoeff
  push_cast
  field_simp
  ring

/-- Q_yx = −i · fsCoeff z -/
theorem qgt_yx (z : ℂ) : qgtPair dwDy dwDx z = -Complex.I * (fsCoeff z : ℂ) := by
  have hS := qgt_ne_zero z
  simp only [qgtPair, ip2_dwDy_dwDx, ip2_dwDy_wst, ip2_wst_dwDx, wst_normSq]
  have h1 : (-Complex.I * z) * star z = -((Complex.normSq z : ℂ) * Complex.I) := by
    rw [show (-Complex.I * z) * star z = -Complex.I * (z * star z) by ring,
      mul_comm z (star z), star_mul_self_eq_normSq]
    ring
  rw [h1]
  unfold fsCoeff
  push_cast
  field_simp
  ring

/-- Re Q_xx = fsCoeff z。量子幾何テンソルの実部 = FS 計量 -/
theorem qgt_re_xx (z : ℂ) : (qgtPair dwDx dwDx z).re = fsCoeff z := by
  rw [qgt_xx]
  simp [Complex.ofReal_re]

/-- Re Q_zz = fsCoeff z -/
theorem qgt_re_zz (z : ℂ) : (qgtPair dwDz dwDz z).re = fsCoeff z := by
  rw [qgt_zz]
  simp [Complex.ofReal_re]

/-- Im Q_xy = fsCoeff z。虚部が FS 係数に等しい -/
theorem qgt_im_xy (z : ℂ) : (qgtPair dwDx dwDy z).im = fsCoeff z := by
  rw [qgt_xy]
  simp [Complex.mul_I_im, Complex.ofReal_re]

/-- Berry 曲率の係数 F_xy = −2 Im Q_xy = −2 fsCoeff z -/
theorem qgt_berry_curv_xy (z : ℂ) :
    -2 * (qgtPair dwDx dwDy z).im = -2 * fsCoeff z := by
  rw [qgt_im_xy]

/-- Q はエルミート: Q(v, u) = Q(u, v) の共役 -/
theorem qgt_hermitian (u v : Fin 2 → ℂ) (z : ℂ) :
    star (qgtPair u v z) = qgtPair v u z := by
  have hconj : ∀ ψ φ : Fin 2 → ℂ, (starRingEnd ℂ) (ip2 ψ φ) = ip2 φ ψ :=
    fun ψ φ => (ip2_conj_symm ψ φ).symm
  have hS2 : ((normSq2 (wst z) : ℂ) ^ 2) ≠ 0 := by
    rw [wst_normSq]
    have h : (0 : ℝ) < 1 + Complex.normSq z := by
      have h0 := Complex.normSq_nonneg z
      linarith
    exact pow_ne_zero 2 (by exact_mod_cast h.ne')
  show (starRingEnd ℂ) (qgtPair u v z) = qgtPair v u z
  unfold qgtPair
  rw [map_div₀, map_sub, map_mul, map_mul, hconj, hconj, hconj, map_pow,
    Complex.conj_ofReal]
  ring

/-! ### Q4-2b 規格化状態による直接の定義との同値性 -/

/-- 規格化状態 ψ(z) = w(z)/√(1+|z|²) -/
noncomputable def psiN (z : ℂ) : Fin 2 → ℂ :=
  ![((Real.sqrt (1 + Complex.normSq z))⁻¹ : ℂ),
    z * ((Real.sqrt (1 + Complex.normSq z))⁻¹ : ℂ)]

/-- 共通の実スカラー cN = 1/(2r³)、r = √(1+|z|²)、r³ = r(1+|z|²) -/
noncomputable def cN (z : ℂ) : ℝ :=
  (2 * Real.sqrt (1 + Complex.normSq z) * (1 + Complex.normSq z))⁻¹

/-- ψ(z) の z 微分 ∂_z ψ = (−z̄/(2r³), (2+|z|²)/(2r³)) -/
noncomputable def dpsiNdz (z : ℂ) : Fin 2 → ℂ :=
  ![-(star z) * ((cN z : ℂ)),
    (((2 + Complex.normSq z) * cN z : ℝ) : ℂ)]

/-- ψ(z) の z̄ 微分 ∂_z̄ ψ = (−z/(2r³), −z²/(2r³)) -/
noncomputable def dpsiNdzb (z : ℂ) : Fin 2 → ℂ :=
  ![-(z) * ((cN z : ℂ)),
    (-(z ^ 2) * ((cN z : ℂ)))]

private theorem sqrt_sq (z : ℂ) :
    (Real.sqrt (1 + Complex.normSq z)) ^ 2 = 1 + Complex.normSq z :=
  Real.sq_sqrt (by
    have h0 := Complex.normSq_nonneg z
    linarith)

private theorem sqrt_pos (z : ℂ) :
    0 < Real.sqrt (1 + Complex.normSq z) :=
  Real.sqrt_pos.2 (by
    have h0 := Complex.normSq_nonneg z
    linarith)

/-- cN² = 1/(4(1+|z|²)³) -/
theorem cN_sq (z : ℂ) : (cN z) ^ 2 = (4 * (1 + Complex.normSq z) ^ 3)⁻¹ := by
  have hS := qgt_ne_zero z
  unfold cN
  rw [inv_pow]
  congr 1
  rw [mul_pow, mul_pow, sqrt_sq z]
  ring

/-- (2(1+|z|²))⁻¹ の二乗 -/
theorem inv_two_mul_sq (z : ℂ) :
    ((2 * (1 + Complex.normSq z))⁻¹ : ℝ) ^ 2
      = (4 * (1 + Complex.normSq z) ^ 2)⁻¹ := by
  have hS := qgt_ne_zero z
  field_simp
  ring

/-- 規格化状態は単位ベクトル -/
theorem psiN_unit (z : ℂ) : normSq2 (psiN z) = 1 := by
  have hr2 := sqrt_sq z
  have hS := qgt_ne_zero z
  simp only [normSq2, psiN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
  rw [← sq, hr2]
  field_simp

/-- dpsiNdz の第 0 成分 -/
theorem dpsiNdz_zero (z : ℂ) : (dpsiNdz z) 0 = -(star z) * ((cN z : ℂ)) := by
  simp [dpsiNdz]

/-- dpsiNdz の第 1 成分 -/
theorem dpsiNdz_one (z : ℂ) :
    (dpsiNdz z) 1 = (((2 + Complex.normSq z) * cN z : ℝ) : ℂ) := by
  simp [dpsiNdz]

/-- dpsiNdzb の第 0 成分 -/
theorem dpsiNdzb_zero (z : ℂ) : (dpsiNdzb z) 0 = -(z) * ((cN z : ℂ)) := by
  simp [dpsiNdzb]

/-- dpsiNdzb の第 1 成分 -/
theorem dpsiNdzb_one (z : ℂ) :
    (dpsiNdzb z) 1 = (-(z ^ 2) * ((cN z : ℂ))) := by
  simp [dpsiNdzb]

/-- psiN の第 0 成分 -/
theorem psiN_zero (z : ℂ) :
    (psiN z) 0 = (((Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ) := by
  simp [psiN, Complex.ofReal_inv]

/-- psiN の第 1 成分 -/
theorem psiN_one (z : ℂ) :
    (psiN z) 1 = z * (((Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ) := by
  simp [psiN, Complex.ofReal_inv]

/-- cN · r⁻¹ · (1+|z|²) = (2(1+|z|²))⁻¹ -/
theorem cN_mul_inv_sqrt (z : ℂ) :
    cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ * (1 + Complex.normSq z)
      = (2 * (1 + Complex.normSq z))⁻¹ := by
  have hr2 := sqrt_sq z
  have hr0 := sqrt_pos z
  have hS := qgt_ne_zero z
  calc cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ * (1 + Complex.normSq z)
      = ((2 * Real.sqrt (1 + Complex.normSq z) * (1 + Complex.normSq z))
          * Real.sqrt (1 + Complex.normSq z))⁻¹ * (1 + Complex.normSq z) := by
        unfold cN
        rw [← mul_inv]
    _ = (2 * (1 + Complex.normSq z) ^ 2)⁻¹ * (1 + Complex.normSq z) := by
        congr 1
        rw [inv_inj]
        linear_combination (2 * (1 + Complex.normSq z)) * hr2
    _ = (2 * (1 + Complex.normSq z))⁻¹ := by
        rw [show (2 * (1 + Complex.normSq z) ^ 2 : ℝ)
            = (2 * (1 + Complex.normSq z)) * (1 + Complex.normSq z) by ring,
          mul_inv, mul_assoc, inv_mul_cancel₀ hS, mul_one]

/-- z̄ z² = |z|² z -/
theorem star_z_mul_z_sq (z : ℂ) : star z * z ^ 2 = (Complex.normSq z : ℂ) * z := by
  rw [pow_two, ← mul_assoc, star_mul_self_eq_normSq]

/-- ⟨∂_zψ|∂_zψ⟩ = (4 + 5|z|² + |z|⁴)/(4(1+|z|²)³) -/
theorem ip2_dpsiN_self (z : ℂ) :
    ip2 (dpsiNdz z) (dpsiNdz z)
      = (((4 + 5 * Complex.normSq z + (Complex.normSq z) ^ 2)
          / (4 * (1 + Complex.normSq z) ^ 3) : ℝ) : ℂ) := by
  have hc := cN_sq z
  have hS := qgt_ne_zero z
  have e0 : star ((dpsiNdz z) 0) * (dpsiNdz z) 0
      = (Complex.normSq z : ℂ) * ((cN z : ℂ)) ^ 2 := by
    rw [dpsiNdz_zero]
    simp only [star_mul, star_neg, star_star, star_ofReal_cast]
    rw [show (↑(cN z) * -z) * (-(star z) * ↑(cN z))
        = (z * star z) * (↑(cN z) * ↑(cN z)) by ring,
      mul_comm z (star z), star_mul_self_eq_normSq]
    ring
  have e1 : star ((dpsiNdz z) 1) * (dpsiNdz z) 1
      = (((2 + Complex.normSq z) ^ 2 * (cN z) ^ 2 : ℝ) : ℂ) := by
    rw [dpsiNdz_one]
    simp only [star_ofReal_cast]
    push_cast
    ring
  unfold ip2
  rw [e0, e1]
  rw [show (Complex.normSq z : ℂ) * ((cN z : ℂ)) ^ 2
        + (((2 + Complex.normSq z) ^ 2 * (cN z) ^ 2 : ℝ) : ℂ)
      = ((((Complex.normSq z + (2 + Complex.normSq z) ^ 2) * (cN z) ^ 2 : ℝ)) : ℂ) by
    push_cast
    ring,
    hc]
  congr 1
  field_simp
  ring

/-- ⟨∂_zψ|ψ⟩ = z/(2(1+|z|²)) -/
theorem ip2_dpsiN_psiN (z : ℂ) :
    ip2 (dpsiNdz z) (psiN z)
      = z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ) := by
  have hcr := cN_mul_inv_sqrt z
  have e0 : star ((dpsiNdz z) 0) * (psiN z) 0
      = -(z * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) := by
    rw [dpsiNdz_zero, psiN_zero]
    simp only [star_mul, star_neg, star_star, star_ofReal_cast]
    push_cast
    ring
  have e1 : star ((dpsiNdz z) 1) * (psiN z) 1
      = z * (((2 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ) := by
    rw [dpsiNdz_one, psiN_one]
    simp only [star_ofReal_cast]
    push_cast
    ring
  unfold ip2
  rw [e0, e1]
  rw [show -(z * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        + z * (((2 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ)
      = z * (((1 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ) by
    push_cast
    ring,
    show ((1 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ)
      = cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ * (1 + Complex.normSq z) by ring,
    hcr]

/-- ⟨ψ|∂_zψ⟩ = z̄/(2(1+|z|²)) -/
theorem ip2_psiN_dpsiN (z : ℂ) :
    ip2 (psiN z) (dpsiNdz z)
      = star z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ) := by
  have hcr := cN_mul_inv_sqrt z
  have e0 : star ((psiN z) 0) * (dpsiNdz z) 0
      = -(star z * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) := by
    rw [psiN_zero, dpsiNdz_zero]
    simp only [star_ofReal_cast]
    push_cast
    ring
  have e1 : star ((psiN z) 1) * (dpsiNdz z) 1
      = star z * (((2 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ) := by
    rw [psiN_one, dpsiNdz_one]
    simp only [star_mul, star_ofReal_cast]
    push_cast
    ring
  unfold ip2
  rw [e0, e1]
  rw [show -(star z * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        + star z * (((2 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ)
      = star z * (((1 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ) by
    push_cast
    ring,
    show ((1 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ)
      = cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ * (1 + Complex.normSq z) by ring,
    hcr]

/-- 規格化版の Q_zz も fsCoeff z に等しい。非正規化表示との同値性 -/
theorem qgt_norm_zz (z : ℂ) :
    ip2 (dpsiNdz z) (dpsiNdz z)
      - ip2 (dpsiNdz z) (psiN z) * ip2 (psiN z) (dpsiNdz z)
      = (fsCoeff z : ℂ) := by
  have hS := qgt_ne_zero z
  have hreal := inv_two_mul_sq z
  have hprod : (z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        * (star z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        = ((Complex.normSq z / (4 * (1 + Complex.normSq z) ^ 2) : ℝ) : ℂ) := by
    rw [show (z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
          * (star z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        = (z * star z) * ((((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) ^ 2 by ring,
      mul_comm z (star z), star_mul_self_eq_normSq, ← Complex.ofReal_pow, hreal]
    push_cast
    rw [div_eq_mul_inv]
  rw [ip2_dpsiN_self, ip2_dpsiN_psiN, ip2_psiN_dpsiN, hprod, ← Complex.ofReal_sub]
  unfold fsCoeff
  rw [show ((4 + 5 * Complex.normSq z + (Complex.normSq z) ^ 2)
          / (4 * (1 + Complex.normSq z) ^ 3)
        - Complex.normSq z / (4 * (1 + Complex.normSq z) ^ 2) : ℝ)
      = 1 / (1 + Complex.normSq z) ^ 2 by
    field_simp
    ring]

/-- ⟨∂_zψ|∂_z̄ψ⟩ = −z²/(4(1+|z|²)²) -/
theorem ip2_dpsiN_dpsiNdzb (z : ℂ) :
    ip2 (dpsiNdz z) (dpsiNdzb z)
      = (-(z ^ 2) * (((4 * (1 + Complex.normSq z) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have hc := cN_sq z
  have hS := qgt_ne_zero z
  have e0 : star ((dpsiNdz z) 0) * (dpsiNdzb z) 0
      = (z ^ 2 : ℂ) * ((cN z : ℂ)) ^ 2 := by
    rw [dpsiNdz_zero, dpsiNdzb_zero]
    simp only [star_mul, star_neg, star_star, star_ofReal_cast]
    ring
  have e1 : star ((dpsiNdz z) 1) * (dpsiNdzb z) 1
      = -(((2 + Complex.normSq z) * (z ^ 2) : ℂ)) * ((cN z : ℂ)) ^ 2 := by
    rw [dpsiNdz_one, dpsiNdzb_one]
    simp only [star_ofReal_cast]
    push_cast
    ring
  unfold ip2
  rw [e0, e1]
  rw [show (z ^ 2 : ℂ) * ((cN z : ℂ)) ^ 2
        + -((2 + (Complex.normSq z : ℂ)) * z ^ 2) * ((cN z : ℂ)) ^ 2
      = -((z ^ 2 : ℂ)) * (((1 + Complex.normSq z) * (cN z) ^ 2 : ℝ) : ℂ) by
    push_cast
    ring,
    hc]
  rw [show ((1 + Complex.normSq z) * (4 * (1 + Complex.normSq z) ^ 3)⁻¹ : ℝ)
      = (4 * (1 + Complex.normSq z) ^ 2)⁻¹ by
    field_simp
    ring]

/-- ⟨ψ|∂_z̄ψ⟩ = −z/(2(1+|z|²)) -/
theorem ip2_psiN_dpsiNdzb (z : ℂ) :
    ip2 (psiN z) (dpsiNdzb z)
      = -(z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) := by
  have hcr := cN_mul_inv_sqrt z
  have e0 : star ((psiN z) 0) * (dpsiNdzb z) 0
      = -(z * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) := by
    rw [psiN_zero, dpsiNdzb_zero]
    simp only [star_ofReal_cast]
    push_cast
    ring
  have e1 : star ((psiN z) 1) * (dpsiNdzb z) 1
      = -(z * (((Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ)) := by
    rw [psiN_one, dpsiNdzb_one]
    simp only [star_mul, star_ofReal_cast]
    rw [show ((((Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ) * star z)
          * (-(z ^ 2) * ((cN z : ℂ)))
        = -((star z * z ^ 2) * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) by
      push_cast
      ring,
      star_z_mul_z_sq]
    push_cast
    ring
  unfold ip2
  rw [e0, e1]
  rw [show -(z * ((cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        + -(z * (((Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ))
      = -(z * (((1 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ) : ℂ)) by
    push_cast
    ring,
    show ((1 + Complex.normSq z) * (cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹) : ℝ)
      = cN z * (Real.sqrt (1 + Complex.normSq z))⁻¹ * (1 + Complex.normSq z) by ring,
    hcr]

/-- 規格化版でも Q_{z z̄} = 0 -/
theorem qgt_norm_zzbar (z : ℂ) :
    ip2 (dpsiNdz z) (dpsiNdzb z)
      - ip2 (dpsiNdz z) (psiN z) * ip2 (psiN z) (dpsiNdzb z)
      = 0 := by
  have hreal := inv_two_mul_sq z
  have hprod : (z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
        * (-(z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)))
        = (-(z ^ 2) * (((4 * (1 + Complex.normSq z) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    rw [show (z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ))
          * (-(z * (((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)))
        = -(z ^ 2) * ((((2 * (1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)) ^ 2 by ring,
      ← Complex.ofReal_pow, hreal]
  rw [ip2_dpsiN_dpsiNdzb, ip2_dpsiN_psiN, ip2_psiN_dpsiNdzb, hprod]
  ring

end CFT.Q4
