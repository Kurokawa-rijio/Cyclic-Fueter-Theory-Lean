/-
  Berry 枠と Wigner ブースト枠の特徴付け条件の、Lorentz 群の作用からの導出。

  `SL(2, ℂ)` の元 `Λ` はエルミート行列 `X` に `Λ X Λ†` と作用する。
  運動量 `q`（質量 `m > 0`、`E = √(m² + |q|²)`）の運動量行列を
  `P(q) = E + σ·q`、静止運動量行列を `P(0) = m` とする。

  * Wigner 枠：標準ブースト枠 `H(q)` はエルミートで `det H(q) = 1` であり、
    静止運動量を `P(q)` に移す。逆に静止運動量を `P(q)` に移す `Λ` は
    ちょうど `Λ = H(q) U`（`U` ユニタリ）の形であり、`det Λ = 1` の
    ときは `det U = 1`、すなわち `U` は小群 `SU(2)` の元である。
    したがって純ブースト形で正値な代表元は一意であり、一般の `Λ` との
    差は右からの小群の作用だけである。さらに `Λ` が `P(q)` を `P(q')` に
    移せば、Wigner 回転 `H(q')⁻¹ Λ H(q)` はユニタリで `det = 1` である。
  * Berry 枠：Dirac 表示のブーストのブロックは、標準ブースト枠とその
    逆元を用いて `C = (H(q) + H(q)⁻¹)/2`、`S = (H(q) - H(q)⁻¹)/2` と
    書け、実際 `C = c(E+m)`（単位行列のスカラー倍）、`S = c σ·q`
    （`c = (2m(E+m))^{-1/2}`）である。静止系の正エネルギー枠
    （上成分がユニタリな `g`、下成分 `0`）にブロック行列 `[[C, S], [S, C]]`
    を作用させ、`√(m/E)` で規格化すると、Berry 枠の明示式に `g` を
    右から掛けたものになる。逆に正規直交な正エネルギー固有枠はすべて
    この形である。

  ここで入力として残るのは、エルミート行列への作用 `Λ X Λ†` と
  Lorentz 群との同定（核 `{±1}` を含む被覆の段）、運動量行列
  `P(q) = E + σ·q` の同定、および Dirac 表示のブーストのブロックが
  `(H(q) ± H(q)⁻¹)/2` であることの同定である。これらの同定のもとでは、
  特徴付け条件（固有枠であること、純ブースト形・正値性・二乗の式）は
  作用から導かれる。
-/
import CFT.Quantum.BerryWignerFrameCharacterization

namespace CFT.BerryWignerLorentz

open Matrix CFT.AlphaI_AW CFT.BerryWignerSmooth CFT.Wigner
  CFT.BerryWignerDerivation CFT.BerryWignerFrameChar

/-! ### 運動量行列と Lorentz 作用 -/

/-- 運動量行列 `P(q) = E + σ·q` -/
noncomputable def momentumMat (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (energy m q : ℂ) • 1 + sd (qc q)

/-- 静止運動量行列 `P(0) = m` -/
def restMat (m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (m : ℂ) • 1

/-- `SL(2, ℂ)` のエルミート行列への作用 `Λ X Λ†` -/
noncomputable def lorentzAction (Λ X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Λ * X * Λᴴ

/-- Dirac 表示のブーストの対角ブロック `C = (H(q) + H(q)⁻¹)/2` -/
noncomputable def diracBoostBlockUpper (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (boostFrame m q + boostFrameInv m q)

/-- Dirac 表示のブーストの非対角ブロック `S = (H(q) - H(q)⁻¹)/2` -/
noncomputable def diracBoostBlockLower (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (boostFrame m q - boostFrameInv m q)

/-! ### 基本関係 -/

private theorem s_nonneg'' (q : Fin 3 → ℝ) : 0 ≤ s q := by
  unfold s
  positivity

private theorem energy_pos'' {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < energy m q :=
  Real.sqrt_pos.2 (by have := s_nonneg'' q; positivity)

private theorem sd_qc_herm'' (q : Fin 3 → ℝ) : (sd (qc q))ᴴ = sd (qc q) :=
  sd_herm q

/-- 標準ブースト枠はエルミートである。仮定：`0 < m` -/
theorem boostFrame_hermitian {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (boostFrame m q)ᴴ = boostFrame m q := by
  obtain ⟨-, hform, -, -⟩ := boostFrame_sq_and_form hm q
  rw [hform]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, sd_qc_herm'', Complex.star_def,
    Complex.conj_ofReal]

/-- 標準ブースト枠の逆元はエルミートである -/
theorem boostFrameInv_hermitian (m : ℝ) (q : Fin 3 → ℝ) :
    (boostFrameInv m q)ᴴ = boostFrameInv m q := by
  unfold boostFrameInv boostInv
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, sd_qc_herm'']

/-- 標準ブースト枠の行列式は `1` である。仮定：`0 < m` -/
theorem boostFrame_det {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (boostFrame m q).det = 1 := by
  have hE := energy_pos'' hm q
  have hs0 : (0 : ℝ) < Real.sqrt (2 * m * (energy m q + m)) :=
    Real.sqrt_pos.2 (by positivity)
  have hE' : (energy m q : ℂ) ^ 2 = (m : ℂ) ^ 2 + dotc (qc q) (qc q) := by
    have hdot : dotc (qc q) (qc q) = (s q : ℂ) := by
      simp only [dotc, qc, s, Complex.ofReal_add, Complex.ofReal_pow]
      ring
    rw [hdot]
    have h : energy m q ^ 2 = m ^ 2 + s q :=
      Real.sq_sqrt (by have := s_nonneg'' q; positivity)
    exact_mod_cast h
  have hs' : ((Real.sqrt (2 * m * (energy m q + m)) : ℝ) : ℂ) ^ 2
      = 2 * (m : ℂ) * ((energy m q : ℂ) + (m : ℂ)) := by
    have h : Real.sqrt (2 * m * (energy m q + m)) ^ 2
        = 2 * m * (energy m q + m) :=
      Real.sq_sqrt (by positivity)
    exact_mod_cast h
  have hsi' : ((Real.sqrt (2 * m * (energy m q + m)) : ℝ) : ℂ)
      * ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast hs0.ne')
  exact boost_det (m : ℂ) (energy m q : ℂ)
    ((Real.sqrt (2 * m * (energy m q + m)) : ℝ) : ℂ)
    ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ) (qc q) hE' hs' hsi'

/-- 標準ブースト枠の逆元の行列式は `1` である。仮定：`0 < m` -/
theorem boostFrameInv_det {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (boostFrameInv m q).det = 1 := by
  have h := congrArg Matrix.det (boostFrame_inv hm q).1
  rw [Matrix.det_mul, boostFrame_det hm q, Matrix.det_one, mul_one] at h
  exact h

/-- 運動量行列はエルミートである -/
theorem momentumMat_hermitian (m : ℝ) (q : Fin 3 → ℝ) :
    (momentumMat m q)ᴴ = momentumMat m q := by
  unfold momentumMat
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, sd_qc_herm'', Complex.star_def,
    Complex.conj_ofReal]

/-- Lorentz 作用は恒等変換で自明である -/
theorem lorentzAction_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzAction 1 X = X := by
  simp [lorentzAction]

/-- Lorentz 作用は合成と両立する -/
theorem lorentzAction_mul (Λ₁ Λ₂ X : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzAction (Λ₂ * Λ₁) X
      = lorentzAction Λ₂ (lorentzAction Λ₁ X) := by
  unfold lorentzAction
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

/-- Lorentz 作用はエルミート性を保つ -/
theorem lorentzAction_hermitian (Λ X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) : (lorentzAction Λ X)ᴴ = lorentzAction Λ X := by
  unfold lorentzAction
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX]
  noncomm_ring

/-- `det Λ = 1` ならば Lorentz 作用は行列式を保つ -/
theorem det_lorentzAction_of_det_one (Λ X : Matrix (Fin 2) (Fin 2) ℂ)
    (hΛ : Λ.det = 1) : (lorentzAction Λ X).det = X.det := by
  unfold lorentzAction
  simp [Matrix.det_mul, Matrix.det_conjTranspose, hΛ]

/-- 静止運動量行列の行列式は `m²` である -/
theorem restMat_det (m : ℝ) : (restMat m).det = (m : ℂ) ^ 2 := by
  simp [restMat, Matrix.det_smul]

private theorem lorentzAction_restMat (m : ℝ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzAction Λ (restMat m) = (m : ℂ) • (Λ * Λᴴ) := by
  simp [lorentzAction, restMat, Matrix.mul_smul, Matrix.smul_mul]

private theorem boostFrame_mul_self {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    boostFrame m q * boostFrame m q
      = ((m⁻¹ : ℝ) : ℂ) • momentumMat m q :=
  (boostFrame_sq_and_form hm q).1

/-- 標準ブースト枠は静止運動量を運動量 `q` に移す。仮定：`0 < m` -/
theorem lorentzAction_boostFrame_rest {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) :
    lorentzAction (boostFrame m q) (restMat m) = momentumMat m q := by
  rw [lorentzAction_restMat, boostFrame_hermitian hm q,
    boostFrame_mul_self hm q, smul_smul,
    show (m : ℂ) * ((m⁻¹ : ℝ) : ℂ) = 1 by
      exact_mod_cast mul_inv_cancel₀ hm.ne',
    one_smul]

/-- 運動量行列の行列式は `m²` である（質量殻）。仮定：`0 < m` -/
theorem momentumMat_det {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (momentumMat m q).det = (m : ℂ) ^ 2 := by
  rw [← lorentzAction_boostFrame_rest hm q,
    det_lorentzAction_of_det_one _ _ (boostFrame_det hm q), restMat_det]

/-- 静止運動量を `P(q)` に移すことは `ΛΛ† = P(q)/m` と同値である。
    仮定：`0 < m` -/
theorem lorentzAction_rest_eq_iff {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzAction Λ (restMat m) = momentumMat m q
      ↔ Λ * Λᴴ = ((m⁻¹ : ℝ) : ℂ) • momentumMat m q := by
  rw [lorentzAction_restMat]
  constructor
  · intro h
    have h' := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ =>
      ((m⁻¹ : ℝ) : ℂ) • X) h
    dsimp only at h'
    rw [smul_smul,
      show ((m⁻¹ : ℝ) : ℂ) * (m : ℂ) = 1 by
        exact_mod_cast inv_mul_cancel₀ hm.ne',
      one_smul] at h'
    exact h'
  · intro h
    rw [h, smul_smul,
      show (m : ℂ) * ((m⁻¹ : ℝ) : ℂ) = 1 by
        exact_mod_cast mul_inv_cancel₀ hm.ne',
      one_smul]

/-! ### Wigner 枠：小群を除く一意性と Wigner 回転 -/

private theorem unitary_boostFrameInv_mul {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℂ)
    (h : lorentzAction Λ (restMat m) = momentumMat m q) :
    (boostFrameInv m q * Λ)ᴴ * (boostFrameInv m q * Λ) = 1
      ∧ Λ = boostFrame m q * (boostFrameInv m q * Λ) := by
  have hΛ : Λ * Λᴴ = boostFrame m q * boostFrame m q := by
    rw [(lorentzAction_rest_eq_iff hm q Λ).mp h,
      boostFrame_mul_self hm q]
  have hUU : (boostFrameInv m q * Λ) * (boostFrameInv m q * Λ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, boostFrameInv_hermitian]
    calc (boostFrameInv m q * Λ) * (Λᴴ * boostFrameInv m q)
        = boostFrameInv m q * (Λ * Λᴴ) * boostFrameInv m q := by
          noncomm_ring
      _ = (boostFrameInv m q * boostFrame m q)
            * (boostFrame m q * boostFrameInv m q) := by
          rw [hΛ]; noncomm_ring
      _ = 1 := by
          rw [(boostFrame_inv hm q).1, (boostFrame_inv hm q).2,
            Matrix.one_mul]
  refine ⟨Matrix.mul_eq_one_comm.mp hUU, ?_⟩
  calc Λ = 1 * Λ := (Matrix.one_mul Λ).symm
    _ = boostFrame m q * (boostFrameInv m q * Λ) := by
        rw [← (boostFrame_inv hm q).2]; noncomm_ring

/-- 静止運動量を `P(q)` に移す変換は、標準ブースト枠に右から
    ユニタリな変換を掛けたものに限る。仮定：`0 < m` -/
theorem lorentzAction_rest_eq_iff_exists_unitary {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzAction Λ (restMat m) = momentumMat m q
      ↔ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1
        ∧ Λ = boostFrame m q * U := by
  constructor
  · intro h
    obtain ⟨hU, hΛ⟩ := unitary_boostFrameInv_mul hm q Λ h
    exact ⟨boostFrameInv m q * Λ, hU, hΛ⟩
  · rintro ⟨U, hU, rfl⟩
    rw [lorentzAction_rest_eq_iff hm q]
    have hUU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
    calc (boostFrame m q * U) * (boostFrame m q * U)ᴴ
        = boostFrame m q * (U * Uᴴ) * boostFrame m q := by
          rw [Matrix.conjTranspose_mul, boostFrame_hermitian hm q]
          noncomm_ring
      _ = ((m⁻¹ : ℝ) : ℂ) • momentumMat m q := by
          rw [hUU, Matrix.mul_one, boostFrame_mul_self hm q]

/-- 静止運動量を `P(q)` に移す `det = 1` の変換は、標準ブースト枠に
    右から小群 `SU(2)` の元を掛けたものに限る。仮定：`0 < m` -/
theorem lorentzAction_rest_and_det_eq_iff {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℂ) :
    (lorentzAction Λ (restMat m) = momentumMat m q ∧ Λ.det = 1)
      ↔ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ U.det = 1
        ∧ Λ = boostFrame m q * U := by
  constructor
  · rintro ⟨h, hdet⟩
    obtain ⟨hU, hΛ⟩ := unitary_boostFrameInv_mul hm q Λ h
    refine ⟨boostFrameInv m q * Λ, hU, ?_, hΛ⟩
    rw [Matrix.det_mul, boostFrameInv_det hm q, hdet, mul_one]
  · rintro ⟨U, hU, hdetU, hΛ⟩
    refine ⟨?_, ?_⟩
    · exact (lorentzAction_rest_eq_iff_exists_unitary hm q Λ).mpr
        ⟨U, hU, hΛ⟩
    · rw [hΛ, Matrix.det_mul, boostFrame_det hm q, hdetU, mul_one]

/-- 純ブースト形で正値であり静止運動量を `P(q)` に移す変換は、
    標準ブースト枠そのものである。仮定：`0 < m`、`0 < a`、`|v|² < a²` -/
theorem eq_boostFrame_of_pure_boost_lorentzAction {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (a : ℝ) (v : Fin 3 → ℝ) (ha : 0 < a)
    (hpos : s v < a ^ 2)
    (h : lorentzAction ((a : ℂ) • 1 + sd (qc v)) (restMat m)
      = momentumMat m q) :
    (a : ℂ) • 1 + sd (qc v) = boostFrame m q := by
  have hherm : ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + sd (qc v))ᴴ = (a : ℂ) • 1 + sd (qc v) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, sd_qc_herm'', Complex.star_def,
      Complex.conj_ofReal]
  have hsq : ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
        * ((a : ℂ) • 1 + sd (qc v))
      = ((m⁻¹ : ℝ) : ℂ)
        • ((energy m q : ℂ) • 1 + sd (qc q)) := by
    have h' := (lorentzAction_rest_eq_iff hm q _).mp h
    rwa [hherm] at h'
  exact (boost_frame_eq_of_sq hm q a v ha hpos hsq).1

/-- Wigner 回転：`det Λ = 1` の変換が `P(q)` を `P(q')` に移せば、
    `H(q')⁻¹ Λ H(q)` はユニタリで `det = 1` であり、
    `Λ H(q) = H(q') (H(q')⁻¹ Λ H(q))` である。仮定：`0 < m` -/
theorem wigner_rotation_of_lorentzAction {m : ℝ} (hm : 0 < m)
    (q q' : Fin 3 → ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℂ) (hdet : Λ.det = 1)
    (h : lorentzAction Λ (momentumMat m q) = momentumMat m q') :
    (boostFrameInv m q' * Λ * boostFrame m q)ᴴ
        * (boostFrameInv m q' * Λ * boostFrame m q) = 1
      ∧ (boostFrameInv m q' * Λ * boostFrame m q).det = 1
      ∧ Λ * boostFrame m q
        = boostFrame m q' * (boostFrameInv m q' * Λ * boostFrame m q) := by
  have h' : lorentzAction (Λ * boostFrame m q) (restMat m)
      = momentumMat m q' := by
    rw [lorentzAction_mul, lorentzAction_boostFrame_rest hm q]
    exact h
  obtain ⟨hU, hΛ⟩ := unitary_boostFrameInv_mul hm q' (Λ * boostFrame m q) h'
  have hUeq : boostFrameInv m q' * (Λ * boostFrame m q)
      = boostFrameInv m q' * Λ * boostFrame m q := (mul_assoc _ _ _).symm
  rw [hUeq] at hU hΛ
  refine ⟨hU, ?_, hΛ⟩
  rw [Matrix.det_mul, Matrix.det_mul, boostFrameInv_det hm q', hdet,
    boostFrame_det hm q]
  norm_num

/-! ### Berry 枠：Dirac 表示のブーストによる静止枠の変換 -/

private theorem diracBoostBlockUpper_eq {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) :
    diracBoostBlockUpper m q
      = ((((Real.sqrt (2 * m * (energy m q + m)))⁻¹
            * (energy m q + m) : ℝ)) : ℂ) • 1 := by
  have hE := energy_pos'' hm q
  unfold diracBoostBlockUpper boostFrame boostFrameInv boost boostInv
  rw [show ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ)
        = (((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℝ) : ℂ) by
      push_cast; ring]
  push_cast
  module

private theorem diracBoostBlockLower_eq (m : ℝ) (q : Fin 3 → ℝ) :
    diracBoostBlockLower m q
      = (((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℝ) : ℂ)
        • sd (qc q) := by
  unfold diracBoostBlockLower boostFrame boostFrameInv boost boostInv
  rw [show ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ)
        = (((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℝ) : ℂ) by
      push_cast; ring]
  module

private theorem sqrt_div_mul_inv_sqrt_eq_beta {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) :
    Real.sqrt (m / energy m q)
        * (Real.sqrt (2 * m * (energy m q + m)))⁻¹
      = berryBeta m q := by
  have hE := energy_pos'' hm q
  have hEm : (0 : ℝ) < energy m q + m := by linarith
  have hpos1 : 0 ≤ Real.sqrt (m / energy m q)
      * (Real.sqrt (2 * m * (energy m q + m)))⁻¹ := by positivity
  have hpos2 : 0 ≤ berryBeta m q := by
    unfold berryBeta
    positivity
  apply (sq_eq_sq₀ hpos1 hpos2).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow,
    Real.sq_sqrt (by positivity)]
  unfold berryBeta
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp [hm.ne', hE.ne', hEm.ne']
  ring

/-- 規格化した対角ブロックは Berry 枠の上成分である。仮定：`0 < m` -/
theorem normalized_diracBoostBlockUpper {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) :
    (Real.sqrt (m / energy m q) : ℂ) • diracBoostBlockUpper m q
      = berryUpper m q := by
  rw [diracBoostBlockUpper_eq hm q, smul_smul]
  unfold berryUpper berryAlpha
  congr 1
  have h := sqrt_div_mul_inv_sqrt_eq_beta hm q
  have hreal : Real.sqrt (m / energy m q)
        * ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ * (energy m q + m))
      = (energy m q + m) * berryBeta m q := by
    rw [← mul_assoc, h]; ring
  exact_mod_cast hreal

/-- 規格化した非対角ブロックは Berry 枠の下成分である。仮定：`0 < m` -/
theorem normalized_diracBoostBlockLower {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) :
    (Real.sqrt (m / energy m q) : ℂ) • diracBoostBlockLower m q
      = berryLower m q := by
  rw [diracBoostBlockLower_eq, smul_smul]
  unfold berryLower
  congr 1
  exact_mod_cast sqrt_div_mul_inv_sqrt_eq_beta hm q

/-- 静止系の正エネルギー枠（上成分 `g`、下成分 `0`）を Dirac 表示の
    ブーストで変換し規格化したものは、正規直交な正エネルギー固有枠で
    ある。仮定：`0 < m`、`g†g = 1` -/
theorem dirac_orthonormal_of_diracBoost_rest_frame {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : gᴴ * g = 1) :
    (m : ℂ) • ((Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockUpper m q * g))
        + sd (qc q) * ((Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockLower m q * g))
        = (energy m q : ℂ) • ((Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockUpper m q * g))
      ∧ sd (qc q) * ((Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockUpper m q * g))
        - (m : ℂ) • ((Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockLower m q * g))
        = (energy m q : ℂ) • ((Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockLower m q * g))
      ∧ ((Real.sqrt (m / energy m q) : ℂ)
            • (diracBoostBlockUpper m q * g))ᴴ
          * ((Real.sqrt (m / energy m q) : ℂ)
            • (diracBoostBlockUpper m q * g))
        + ((Real.sqrt (m / energy m q) : ℂ)
            • (diracBoostBlockLower m q * g))ᴴ
          * ((Real.sqrt (m / energy m q) : ℂ)
            • (diracBoostBlockLower m q * g)) = 1 := by
  have hU : (Real.sqrt (m / energy m q) : ℂ)
        • (diracBoostBlockUpper m q * g)
      = berryUpper m q * g := by
    rw [← smul_mul_assoc, normalized_diracBoostBlockUpper hm q]
  have hL : (Real.sqrt (m / energy m q) : ℂ)
        • (diracBoostBlockLower m q * g)
      = berryLower m q * g := by
    rw [← smul_mul_assoc, normalized_diracBoostBlockLower hm q]
  rw [hU, hL]
  exact dirac_orthonormal_of_berry_frame_mul hm q g hg

/-- 正規直交な正エネルギー固有枠であることと、静止系の正エネルギー枠を
    Dirac 表示のブーストで変換し規格化したものであることは同値である。
    仮定：`0 < m` -/
theorem berry_frame_characterization_of_diracBoost {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (U L : Matrix (Fin 2) (Fin 2) ℂ) :
    ((m : ℂ) • U + sd (qc q) * L = (energy m q : ℂ) • U
      ∧ sd (qc q) * U - (m : ℂ) • L = (energy m q : ℂ) • L
      ∧ Uᴴ * U + Lᴴ * L = 1)
    ↔ ∃ g : Matrix (Fin 2) (Fin 2) ℂ, gᴴ * g = 1
      ∧ U = (Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockUpper m q * g)
      ∧ L = (Real.sqrt (m / energy m q) : ℂ)
          • (diracBoostBlockLower m q * g) := by
  constructor
  · intro h
    obtain ⟨g, hg, hU, hL⟩ := (berry_frame_characterization hm q U L).mp h
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hU, ← normalized_diracBoostBlockUpper hm q, smul_mul_assoc]
    · rw [hL, ← normalized_diracBoostBlockLower hm q, smul_mul_assoc]
  · rintro ⟨g, hg, rfl, rfl⟩
    exact dirac_orthonormal_of_diracBoost_rest_frame hm q g hg

end CFT.BerryWignerLorentz
