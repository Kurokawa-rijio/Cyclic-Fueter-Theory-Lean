/-
  Q4 第4段（計画の段5）：一般の CPⁿ（任意の複素内積空間の射影空間）の
  量子幾何テンソルと Fubini–Study 計量

  これまでの Q4 は CP¹（`Q4FubiniStudy`・`Q4QuantumGeometricTensor`）と CP²
  （`Q4FubiniStudyCP2`）を成分で扱った。この段では任意の複素内積空間 E で
      Q_ψ(u, v) = ⟨u, v⟩/⟨ψ, ψ⟩ − ⟨u, ψ⟩⟨ψ, v⟩/⟨ψ, ψ⟩²
  （内積は第1引数について共役線形）を定義し、次を示す。E = ℂⁿ⁺¹ で一般の CPⁿ、
  E が無限次元なら射影ヒルベルト空間になる。

  * 射影空間の上で定義できること：
      - ファイバー方向に退化：Q_ψ(ψ, v) = 0
      - u ↦ u + aψ、v ↦ v + aψ で不変（接ベクトルは E/ℂψ の元として効く）
      - ψ ↦ cψ（c ≠ 0）と接ベクトルの同時の拡大 u ↦ cu, v ↦ cv で不変
  * エルミート性：conj Q_ψ(u, v) = Q_ψ(v, u)。
    したがって実部 g = Re Q は対称（Fubini–Study 計量）、虚部 Im Q は反対称
    （Berry 曲率の 2 形式。½ をかけたものが標準の規格化）。
  * 正値性：Re Q_ψ(u, u) = (‖u‖²‖ψ‖² − |⟨u, ψ⟩|²)/‖ψ‖⁴ ≥ 0（コーシー–シュワルツ）。
  * 測地線：正規直交な ψ, φ について γ(t) = cos t·ψ + sin t·φ は
      - 速さ 1：Q_γ(γ′, γ′) = 1（γ′(t) = −sin t·ψ + cos t·φ、導関数であることも証明）
      - |⟨ψ, γ(t)⟩| = |cos t|、FS 距離 arccos|⟨ψ, γ(t)⟩| = t（0 ≤ t ≤ π/2）
    ただし任意の曲線の長さとの比較による最短性はここでは主張しない。
-/
import Mathlib

namespace CFT.Q4Gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ E _ x y

open ComplexConjugate

/-- 量子幾何テンソル Q_ψ(u, v) -/
noncomputable def qgt (ψ u v : E) : ℂ :=
  ⟪u, v⟫ / ⟪ψ, ψ⟫ - ⟪u, ψ⟫ * ⟪ψ, v⟫ / ⟪ψ, ψ⟫ ^ 2

/-- 【Q4G-1】ファイバー方向の退化：Q_ψ(ψ, v) = 0 -/
theorem qgt_fiber (ψ v : E) (hψ : ψ ≠ 0) : qgt ψ ψ v = 0 := by
  have hN : ⟪ψ, ψ⟫ ≠ 0 := inner_self_ne_zero.mpr hψ
  unfold qgt
  field_simp
  ring

/-- 【Q4G-2】左の接ベクトルを ψ 方向にずらしても不変 -/
theorem qgt_shift_left (ψ u v : E) (a : ℂ) (hψ : ψ ≠ 0) :
    qgt ψ (u + a • ψ) v = qgt ψ u v := by
  have hN : ⟪ψ, ψ⟫ ≠ 0 := inner_self_ne_zero.mpr hψ
  unfold qgt
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
  field_simp
  ring

/-- 【Q4G-3】右の接ベクトルを ψ 方向にずらしても不変 -/
theorem qgt_shift_right (ψ u v : E) (a : ℂ) (hψ : ψ ≠ 0) :
    qgt ψ u (v + a • ψ) = qgt ψ u v := by
  have hN : ⟪ψ, ψ⟫ ≠ 0 := inner_self_ne_zero.mpr hψ
  unfold qgt
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  field_simp
  ring

/-- 【Q4G-4】代表元の取り替え ψ ↦ cψ（接ベクトルも cu, cv）で不変 -/
theorem qgt_rescale (ψ u v : E) (c : ℂ) (hc : c ≠ 0) (hψ : ψ ≠ 0) :
    qgt (c • ψ) (c • u) (c • v) = qgt ψ u v := by
  have hN : ⟪ψ, ψ⟫ ≠ 0 := inner_self_ne_zero.mpr hψ
  have hc' : conj c ≠ 0 := (map_ne_zero _).mpr hc
  unfold qgt
  simp only [inner_smul_left, inner_smul_right]
  field_simp
  ring

/-- 【Q4G-5】エルミート性：conj Q_ψ(u, v) = Q_ψ(v, u) -/
theorem qgt_conj (ψ u v : E) : conj (qgt ψ u v) = qgt ψ v u := by
  unfold qgt
  simp only [map_sub, map_div₀, map_mul, map_pow, inner_conj_symm]
  all_goals ring

/-- 【Q4G-6】実部（FS 計量）は対称 -/
theorem qgt_re_symm (ψ u v : E) : (qgt ψ v u).re = (qgt ψ u v).re := by
  rw [← qgt_conj, Complex.conj_re]

/-- 【Q4G-7】虚部（Berry 曲率）は反対称 -/
theorem qgt_im_antisymm (ψ u v : E) : (qgt ψ v u).im = -(qgt ψ u v).im := by
  rw [← qgt_conj, Complex.conj_im]

/-- 【Q4G-8】Q_ψ(u, u) は実数 (‖u‖²/‖ψ‖² − |⟨u, ψ⟩|²/‖ψ‖⁴) -/
theorem qgt_self_eq (ψ u : E) :
    qgt ψ u u = ((‖u‖ ^ 2 / ‖ψ‖ ^ 2 - ‖⟪u, ψ⟫‖ ^ 2 / (‖ψ‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hN : ⟪ψ, ψ⟫ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hU : ⟪u, u⟫ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hC : ⟪u, ψ⟫ * ⟪ψ, u⟫ = ((‖⟪u, ψ⟫‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm ψ u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold qgt
  rw [hU, hC, hN]
  first
  | (push_cast; ring)
  | push_cast

/-- 【Q4G-9】正値性：Re Q_ψ(u, u) ≥ 0（コーシー–シュワルツ） -/
theorem qgt_self_re_nonneg (ψ u : E) (hψ : ψ ≠ 0) : 0 ≤ (qgt ψ u u).re := by
  rw [qgt_self_eq, Complex.ofReal_re]
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hB : 0 < ‖ψ‖ ^ 2 := pow_pos hpos 2
  have hcs : ‖⟪u, ψ⟫‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) u ψ
    have h0 : 0 ≤ ‖⟪u, ψ⟫‖ := norm_nonneg _
    calc ‖⟪u, ψ⟫‖ ^ 2 ≤ (‖u‖ * ‖ψ‖) ^ 2 := by gcongr
      _ = ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by ring
  rw [div_sub_div _ _ hB.ne' (pow_pos hB 2).ne']
  refine div_nonneg ?_ (by positivity)
  nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hcs)]

/-! ### 測地線 -/

/-- 大円 γ(t) = cos t·ψ + sin t·φ -/
noncomputable def geo (ψ φ : E) (t : ℝ) : E := (Real.cos t : ℂ) • ψ + (Real.sin t : ℂ) • φ

/-- 速度 γ′(t) = −sin t·ψ + cos t·φ -/
noncomputable def geoVel (ψ φ : E) (t : ℝ) : E :=
  ((-Real.sin t : ℝ) : ℂ) • ψ + (Real.cos t : ℂ) • φ

/-- 【Q4G-10】γ′ は γ の導関数 -/
theorem geo_hasDerivAt (ψ φ : E) (t : ℝ) : HasDerivAt (geo ψ φ) (geoVel ψ φ t) t := by
  have hc := ((Real.hasDerivAt_cos t).ofReal_comp).smul_const ψ
  have hs := ((Real.hasDerivAt_sin t).ofReal_comp).smul_const φ
  exact hc.add hs

/-- 正規直交の仮定 -/
structure Orthonormal2 (ψ φ : E) : Prop where
  nψ : ⟪ψ, ψ⟫ = 1
  nφ : ⟪φ, φ⟫ = 1
  o1 : ⟪ψ, φ⟫ = 0
  o2 : ⟪φ, ψ⟫ = 0

/-- 実数のスカラーの共役は自分自身 -/
theorem conj_ofReal' (x : ℝ) : conj (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x

/-- 【Q4G-11】⟨γ, γ⟩ = 1 -/
theorem geo_norm (ψ φ : E) (h : Orthonormal2 ψ φ) (t : ℝ) : ⟪geo ψ φ t, geo ψ φ t⟫ = 1 := by
  unfold geo
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_ofReal', h.nψ, h.nφ, h.o1, h.o2]
  have : ((Real.cos t : ℂ)) ^ 2 + ((Real.sin t : ℂ)) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  linear_combination this

/-- 【Q4G-12】⟨γ′, γ′⟩ = 1 -/
theorem geoVel_norm (ψ φ : E) (h : Orthonormal2 ψ φ) (t : ℝ) :
    ⟪geoVel ψ φ t, geoVel ψ φ t⟫ = 1 := by
  unfold geoVel
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_ofReal', h.nψ, h.nφ, h.o1, h.o2]
  have : ((Real.cos t : ℂ)) ^ 2 + ((Real.sin t : ℂ)) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  simp only [Complex.ofReal_neg]
  linear_combination this

/-- 【Q4G-13】⟨γ′, γ⟩ = 0（速度は γ に直交） -/
theorem geoVel_orth (ψ φ : E) (h : Orthonormal2 ψ φ) (t : ℝ) :
    ⟪geoVel ψ φ t, geo ψ φ t⟫ = 0 := by
  unfold geo geoVel
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_ofReal', h.nψ, h.nφ, h.o1, h.o2]
  simp only [Complex.ofReal_neg]
  ring

/-- 【Q4G-14】速さ 1：Q_γ(γ′, γ′) = 1 -/
theorem geo_unit_speed (ψ φ : E) (h : Orthonormal2 ψ φ) (t : ℝ) :
    qgt (geo ψ φ t) (geoVel ψ φ t) (geoVel ψ φ t) = 1 := by
  have hv := geoVel_orth ψ φ h t
  have hv' : ⟪geo ψ φ t, geoVel ψ φ t⟫ = 0 := by
    rw [← inner_conj_symm, hv, map_zero]
  unfold qgt
  rw [geo_norm ψ φ h t, geoVel_norm ψ φ h t, hv, hv']
  norm_num

/-- 【Q4G-15】重なり ⟨ψ, γ(t)⟩ = cos t -/
theorem geo_overlap (ψ φ : E) (h : Orthonormal2 ψ φ) (t : ℝ) :
    ⟪ψ, geo ψ φ t⟫ = (Real.cos t : ℂ) := by
  unfold geo
  simp only [inner_add_right, inner_smul_right, h.nψ, h.o1]
  ring

/-- 【Q4G-16】arccos の値の計算：arccos|⟨ψ, γ(t)⟩| = t
    （0 ≤ t ≤ π/2）。これは関数 arccos|⟨ψ, ·⟩| の γ(t) における
    値の計算であり、任意の曲線の長さとの比較による最短性は
    主張しない。
    種類: 計算（arccos の値）／
    強さ: 等式のみ、最短線であることの証明ではない ／
    仮定: ψ, φ が正規直交、0 ≤ t ≤ π/2 -/
theorem geo_distance (ψ φ : E) (h : Orthonormal2 ψ φ) (t : ℝ) (h0 : 0 ≤ t)
    (h1 : t ≤ Real.pi / 2) :
    Real.arccos ‖⟪ψ, geo ψ φ t⟫‖ = t := by
  rw [geo_overlap ψ φ h t, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)]
  exact Real.arccos_cos h0 (by linarith [Real.pi_pos])

/-! ### 一般の CPⁿ -/

/-- CPⁿ の模型 ℂⁿ⁺¹ -/
abbrev CPnModel (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- 【Q4G-17】一般の CPⁿ で FS 計量は非負 -/
theorem cpn_fs_nonneg (n : ℕ) (ψ u : CPnModel n) (hψ : ψ ≠ 0) : 0 ≤ (qgt ψ u u).re :=
  qgt_self_re_nonneg ψ u hψ

end CFT.Q4Gen
