/-
  Berry 枠と Wigner ブースト枠の特徴付け：条件から明示式へ。

  運動量 `q : Fin 3 → ℝ`、質量 `m > 0`、`E = √(m² + |q|²)` とする。
  二つの枠の明示式が、次に述べる条件から一意に決まることを示す。

  * Berry 枠：上成分 `U`、下成分 `L`（ともに `2 × 2` 複素行列）が
    Dirac ハミルトニアン `[[m, σ·q], [σ·q, -m]]` の固有値 `E` の
    固有枠であり、正規直交 `U†U + L†L = 1` を満たすならば、
    ユニタリな `g`（`g†g = 1`）が存在して
    `U = α·g`、`L = β·(σ·q)·g` となる。ただし
    `β = (2E(E+m))^{-1/2}`、`α = (E+m)β` である。逆にこの形の枠は
    固有枠であり正規直交である。したがって正エネルギー固有枠は
    右からのユニタリなゲージ自由度を除いて一意であり、任意の二つの
    正規直交固有枠はユニタリなゲージ変換で移り合う。
    証明では下成分の固有方程式から `L = (σ·q)U/(E+m)` を得て、
    正規直交性から `U†U = α²` を導く（上成分の固有方程式は
    この二つから従うため、特徴付けには下成分の式と正規直交性で足りる）。
  * Wigner ブースト枠：実数 `a > 0` と実ベクトル `v` に対する
    純ブースト形 `H = a + σ·v` が正値性 `|v|² < a²` を満たし、
    その二乗が `H² = (E + σ·q)/m` であるならば、
    `a = (E+m)/√(2m(E+m))`、`v = q/√(2m(E+m))`、すなわち
    `H = ((E+m) + σ·q)/√(2m(E+m))` である。標準ブースト枠自身が
    この条件を満たすので、条件を満たす枠は一意である。
    正値性を落とすと `2ma² = E - m` の枝が残るため、正値性は本質的である。

  ここで条件そのもの（正エネルギー固有枠であること、純ブースト形と
  正値性、二乗が `(E + σ·q)/m` であること）は入力として置く。
  Lorentz 群の作用からこれらの条件を導く段は含まない。
-/
import CFT.Quantum.BerryWignerConnectionDerivation

namespace CFT.BerryWignerFrameChar

open Matrix CFT.AlphaI_AW CFT.BerryWignerSmooth CFT.Wigner
  CFT.BerryWignerDerivation

/-! ### スカラーと Pauli 行列の基本関係 -/

private theorem s_nonneg' (q : Fin 3 → ℝ) : 0 ≤ s q := by
  unfold s
  positivity

private theorem energy_pos' {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < energy m q :=
  Real.sqrt_pos.2 (by have := s_nonneg' q; positivity)

private theorem energy_sq' (m : ℝ) (q : Fin 3 → ℝ) :
    energy m q ^ 2 = m ^ 2 + s q :=
  Real.sq_sqrt (by have := s_nonneg' q; positivity)

private theorem s_eq_energy_sq_sub {m : ℝ} (q : Fin 3 → ℝ) :
    s q = energy m q ^ 2 - m ^ 2 := by
  have h := energy_sq' m q
  linarith

private theorem beta_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < berryBeta m q := by
  have hE := energy_pos' hm q
  unfold berryBeta
  exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

private theorem alpha_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < berryAlpha m q := by
  have hE := energy_pos' hm q
  unfold berryAlpha
  exact mul_pos (by linarith) (beta_pos hm q)

private theorem beta_sq' {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    berryBeta m q ^ 2 = 1 / (2 * energy m q * (energy m q + m)) := by
  have hE := energy_pos' hm q
  unfold berryBeta
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

private theorem alpha_sq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    berryAlpha m q ^ 2 = (energy m q + m) / (2 * energy m q) := by
  have hE := energy_pos' hm q
  have hEm : energy m q + m ≠ 0 := by positivity
  unfold berryAlpha
  rw [mul_pow, beta_sq' hm q]
  calc (energy m q + m) ^ 2 * (1 / (2 * energy m q * (energy m q + m)))
      = ((energy m q + m) * (energy m q + m))
        / ((2 * energy m q) * (energy m q + m)) := by ring
    _ = (energy m q + m) / (2 * energy m q) :=
        mul_div_mul_right _ _ hEm

private theorem dotc_qc_qc' (q : Fin 3 → ℝ) :
    dotc (qc q) (qc q) = (s q : ℂ) := by
  simp only [dotc, qc, s, Complex.ofReal_add, Complex.ofReal_pow]
  ring

private theorem sd_qc_herm' (q : Fin 3 → ℝ) : (sd (qc q))ᴴ = sd (qc q) :=
  sd_herm q

private theorem sd_qc_mul_self' (q : Fin 3 → ℝ) :
    sd (qc q) * sd (qc q) = (s q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sd_mul_sd, dotc_qc_qc', cross_self, sd_zero, smul_zero, add_zero]

private theorem sd_qc_smul (c : ℝ) (v : Fin 3 → ℝ) :
    sd (qc (c • v)) = (c : ℂ) • sd (qc v) := by
  have hqc : qc (c • v) = (c : ℂ) • qc v := by
    ext k
    simp [qc, Pi.smul_apply, smul_eq_mul]
  rw [hqc]
  simp [sd, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

private theorem qc_injective {x y : Fin 3 → ℝ} (h : qc x = qc y) : x = y := by
  ext k
  have hk := congrFun h k
  simp only [qc] at hk
  exact_mod_cast hk

private theorem s_smul (c : ℝ) (v : Fin 3 → ℝ) : s (c • v) = c ^ 2 * s v := by
  simp only [s, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pauli 分解の一意性：`a + σ·v = b + σ·w` ならば `a = b` かつ `v = w` -/
theorem pauli_decomp_injective {a b : ℂ} {v w : Fin 3 → ℂ}
    (h : a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd v
      = b • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd w) :
    a = b ∧ v = w := by
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have e11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  have e01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [sd, σ, σ1, σ2, σ3, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at e00 e11 e01 e10
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨by linear_combination e00 / 2 + e11 / 2, ?_⟩
  funext k
  fin_cases k
  · change v 0 = w 0
    linear_combination e01 / 2 + e10 / 2
  · change v 1 = w 1
    linear_combination (-Complex.I / 2) * e10 + (Complex.I / 2) * e01
      + (v 1 - w 1) * hI
  · change v 2 = w 2
    linear_combination e00 / 2 - e11 / 2

/-! ### Berry 枠の特徴付け -/

/-- 正規直交な正エネルギー固有枠は、明示式の枠に右からユニタリな
    ゲージ変換を施したものに限る。
    仮定：`0 < m`；`U`、`L` は固有値 `E` の固有枠の上成分と下成分で、
    正規直交である -/
theorem berry_frame_eq_of_dirac_orthonormal {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (U L : Matrix (Fin 2) (Fin 2) ℂ)
    (_hupper : (m : ℂ) • U + sd (qc q) * L = (energy m q : ℂ) • U)
    (hlower : sd (qc q) * U - (m : ℂ) • L = (energy m q : ℂ) • L)
    (hortho : Uᴴ * U + Lᴴ * L = 1) :
    ∃ g : Matrix (Fin 2) (Fin 2) ℂ, gᴴ * g = 1
      ∧ U = berryUpper m q * g ∧ L = berryLower m q * g := by
  have hE := energy_pos' hm q
  have hEm : (0 : ℝ) < energy m q + m := by linarith
  have hα := alpha_pos hm q
  -- 下成分は上成分で決まる：L = (σ·q)U/(E+m)
  have hL : L = (((energy m q + m)⁻¹ : ℝ) : ℂ) • (sd (qc q) * U) := by
    have hsum : (((energy m q + m : ℝ)) : ℂ) • L = sd (qc q) * U := by
      push_cast
      rw [add_smul]
      linear_combination (norm := module) -hlower
    have h := congrArg
      (fun X : Matrix (Fin 2) (Fin 2) ℂ =>
        (((energy m q + m)⁻¹ : ℝ) : ℂ) • X) hsum
    dsimp only at h
    have hcoef : (((energy m q + m)⁻¹ : ℝ) : ℂ)
        * (((energy m q + m : ℝ)) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hEm.ne'
    rw [smul_smul, hcoef, one_smul] at h
    exact h
  -- 正規直交性から U†U の係数が決まる
  have hLnorm : Lᴴ * L
      = ((((energy m q + m)⁻¹ ^ 2 * s q : ℝ)) : ℂ) • (Uᴴ * U) := by
    rw [hL]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      sd_qc_herm', Complex.star_def, Complex.conj_ofReal]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmid : (Uᴴ * sd (qc q)) * (sd (qc q) * U)
        = (s q : ℂ) • (Uᴴ * U) := by
      calc (Uᴴ * sd (qc q)) * (sd (qc q) * U)
          = Uᴴ * ((sd (qc q) * sd (qc q)) * U) := by noncomm_ring
        _ = (s q : ℂ) • (Uᴴ * U) := by
            rw [sd_qc_mul_self', smul_mul_assoc, Matrix.one_mul,
              mul_smul_comm]
    rw [hmid]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    module
  have hX : (((1 + (energy m q + m)⁻¹ ^ 2 * s q : ℝ)) : ℂ) • (Uᴴ * U)
      = 1 := by
    have h := hortho
    rw [hLnorm] at h
    push_cast at h
    push_cast
    rw [add_smul, one_smul]
    exact h
  have hkey : (berryAlpha m q)⁻¹ ^ 2
      = 1 + (energy m q + m)⁻¹ ^ 2 * s q := by
    rw [inv_pow, alpha_sq hm q, s_eq_energy_sq_sub q]
    field_simp [hE.ne', hEm.ne'] <;> ring
  refine ⟨((berryAlpha m q)⁻¹ : ℂ) • U, ?_, ?_, ?_⟩
  · -- ゲージ変換はユニタリである
    simp only [Matrix.conjTranspose_smul, Complex.star_def,
      ← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      show (((berryAlpha m q)⁻¹ : ℝ) : ℂ)
            * (((berryAlpha m q)⁻¹ : ℝ) : ℂ)
          = ((((berryAlpha m q)⁻¹ ^ 2 : ℝ)) : ℂ) by push_cast; ring,
      hkey]
    exact hX
  · -- 上成分の明示式
    simp only [berryUpper]
    rw [smul_mul_assoc, Matrix.one_mul, smul_smul,
      show (berryAlpha m q : ℂ) * ((berryAlpha m q)⁻¹ : ℂ) = 1 by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hα.ne', Complex.ofReal_one],
      one_smul]
  · -- 下成分の明示式
    have hcoef : berryBeta m q * (berryAlpha m q)⁻¹
        = (energy m q + m)⁻¹ := by
      have hαeq : berryAlpha m q = (energy m q + m) * berryBeta m q := rfl
      rw [hαeq]
      field_simp [(beta_pos hm q).ne', hEm.ne']
      ring
    rw [hL]
    simp only [berryLower]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      show (((energy m q + m)⁻¹ : ℝ) : ℂ)
          = (berryBeta m q : ℂ) * ((berryAlpha m q)⁻¹ : ℂ) by
        exact_mod_cast hcoef.symm]

/-- 明示式の枠に右からユニタリなゲージ変換を施したものは、
    正規直交な正エネルギー固有枠である。仮定：`0 < m`、`g†g = 1` -/
theorem dirac_orthonormal_of_berry_frame_mul {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : gᴴ * g = 1) :
    (m : ℂ) • (berryUpper m q * g) + sd (qc q) * (berryLower m q * g)
        = (energy m q : ℂ) • (berryUpper m q * g)
      ∧ sd (qc q) * (berryUpper m q * g) - (m : ℂ) • (berryLower m q * g)
        = (energy m q : ℂ) • (berryLower m q * g)
      ∧ (berryUpper m q * g)ᴴ * (berryUpper m q * g)
        + (berryLower m q * g)ᴴ * (berryLower m q * g) = 1 := by
  obtain ⟨hd1, hd2⟩ := berry_frame_dirac hm q
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (· * g) hd1
    simpa [add_mul, smul_mul_assoc, mul_assoc] using h
  · have h := congrArg (· * g) hd2
    simpa [sub_mul, smul_mul_assoc, mul_assoc] using h
  · have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => gᴴ * X * g)
      (berry_frame_orthonormal hm q)
    simpa [Matrix.conjTranspose_mul, mul_add, add_mul, mul_assoc, hg]
      using h

/-- Berry 枠の特徴付け：正規直交な正エネルギー固有枠であることと、
    明示式の枠のユニタリなゲージ変換であることは同値である。
    仮定：`0 < m` -/
theorem berry_frame_characterization {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (U L : Matrix (Fin 2) (Fin 2) ℂ) :
    ((m : ℂ) • U + sd (qc q) * L = (energy m q : ℂ) • U
      ∧ sd (qc q) * U - (m : ℂ) • L = (energy m q : ℂ) • L
      ∧ Uᴴ * U + Lᴴ * L = 1)
    ↔ ∃ g : Matrix (Fin 2) (Fin 2) ℂ, gᴴ * g = 1
      ∧ U = berryUpper m q * g ∧ L = berryLower m q * g := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact berry_frame_eq_of_dirac_orthonormal hm q U L h1 h2 h3
  · rintro ⟨g, hg, rfl, rfl⟩
    exact dirac_orthonormal_of_berry_frame_mul hm q g hg

/-- 任意の二つの正規直交な正エネルギー固有枠は、ユニタリな
    ゲージ変換で移り合う。仮定：`0 < m` -/
theorem berry_frame_gauge_unique {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ)
    (U L U' L' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : (m : ℂ) • U + sd (qc q) * L = (energy m q : ℂ) • U
      ∧ sd (qc q) * U - (m : ℂ) • L = (energy m q : ℂ) • L
      ∧ Uᴴ * U + Lᴴ * L = 1)
    (h' : (m : ℂ) • U' + sd (qc q) * L' = (energy m q : ℂ) • U'
      ∧ sd (qc q) * U' - (m : ℂ) • L' = (energy m q : ℂ) • L'
      ∧ U'ᴴ * U' + L'ᴴ * L' = 1) :
    ∃ g : Matrix (Fin 2) (Fin 2) ℂ, gᴴ * g = 1 ∧ U' = U * g ∧ L' = L * g := by
  obtain ⟨g1, hg1, rfl, rfl⟩ :=
    (berry_frame_characterization hm q U L).mp h
  obtain ⟨g2, hg2, rfl, rfl⟩ :=
    (berry_frame_characterization hm q U' L').mp h'
  have hg1' : g1 * g1ᴴ = 1 := Matrix.mul_eq_one_comm.mp hg1
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (X * g1) * (g1ᴴ * g2) = X * g2 := by
    intro X
    calc (X * g1) * (g1ᴴ * g2) = X * ((g1 * g1ᴴ) * g2) := by
          noncomm_ring
      _ = X * g2 := by rw [hg1', Matrix.one_mul]
  refine ⟨g1ᴴ * g2, ?_, (key _).symm, (key _).symm⟩
  have hgg : (g1ᴴ * g2)ᴴ * (g1ᴴ * g2) = g2ᴴ * g2 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (g2ᴴ * g1) * (g1ᴴ * g2) = g2ᴴ * ((g1 * g1ᴴ) * g2) := by
          noncomm_ring
      _ = g2ᴴ * g2 := by rw [hg1', Matrix.one_mul]
  rw [hgg]
  exact hg2

/-! ### Wigner ブースト枠の特徴付け -/

/-- 純ブースト形で正値な枠は、その二乗が `(E + σ·q)/m` であれば
    標準ブースト枠の明示式に一致する。
    仮定：`0 < m`、`0 < a`、`|v|² < a²` -/
theorem boost_frame_eq_of_sq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ)
    (a : ℝ) (v : Fin 3 → ℝ) (ha : 0 < a) (hpos : s v < a ^ 2)
    (hsq : ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
        * ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
      = ((m⁻¹ : ℝ) : ℂ)
        • ((energy m q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          + sd (qc q))) :
    (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v)
        = boostFrame m q
      ∧ a = (Real.sqrt (2 * m * (energy m q + m)))⁻¹ * (energy m q + m)
      ∧ v = (Real.sqrt (2 * m * (energy m q + m)))⁻¹ • q := by
  have hE := energy_pos' hm q
  have hEm : (0 : ℝ) < energy m q + m := by linarith
  set si := (Real.sqrt (2 * m * (energy m q + m)))⁻¹ with hsidef
  have hsi_pos : 0 < si :=
    inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hsi_sq : si ^ 2 = 1 / (2 * m * (energy m q + m)) := by
    rw [hsidef, inv_pow, Real.sq_sqrt (by positivity), one_div]
  -- 二乗の Pauli 分解と係数の比較
  have hexpand : ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
        * ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
      = (((a ^ 2 + s v : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + sd (qc ((2 * a) • v)) := by
    rw [sd_qc_smul, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one,
      Matrix.one_mul, sd_qc_mul_self']
    push_cast
    module
  have hrhs : ((m⁻¹ : ℝ) : ℂ)
        • ((energy m q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          + sd (qc q))
      = (((m⁻¹ * energy m q : ℝ)) : ℂ)
          • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + sd (qc (m⁻¹ • q)) := by
    rw [sd_qc_smul, smul_add, smul_smul,
      show ((m⁻¹ : ℝ) : ℂ) * (energy m q : ℂ)
          = (((m⁻¹ * energy m q : ℝ)) : ℂ) by push_cast; ring]
  obtain ⟨hscalarC, hvecC⟩ := pauli_decomp_injective
    (hexpand.symm.trans (hsq.trans hrhs))
  have hscalar : a ^ 2 + s v = m⁻¹ * energy m q := by
    exact_mod_cast hscalarC
  have hvec : (2 * a) • v = m⁻¹ • q := qc_injective hvecC
  -- 係数の方程式から a の枝を決める
  have hmS : m * s v = energy m q - m * a ^ 2 := by
    have h := congrArg (fun x : ℝ => m * x) hscalar
    dsimp only at h
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at h
    linarith
  have hvecm : (2 * m * a) • v = q := by
    have h := congrArg (fun x : Fin 3 → ℝ => m • x) hvec
    dsimp only at h
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hm.ne', one_smul] at h
    rw [show 2 * m * a = m * (2 * a) by ring]
    exact h
  have hI2 : (2 * m * a) ^ 2 * s v = s q := by
    have h := congrArg s hvecm
    rwa [s_smul] at h
  have hA2 : s q = 4 * energy m q * m * a ^ 2 - 4 * m ^ 2 * a ^ 4 := by
    linear_combination -hI2 + 4 * m * a ^ 2 * hmS
  have hfactor : (2 * m * a ^ 2 - (energy m q + m))
      * (2 * m * a ^ 2 - (energy m q - m)) = 0 := by
    linear_combination hA2 - s_eq_energy_sq_sub q
  have hbranch : 2 * m * a ^ 2 = energy m q + m := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hlt : m * s v < m * a ^ 2 := mul_lt_mul_of_pos_left hpos hm
      have h' := sub_eq_zero.mp h
      linarith
  -- a と v の明示式
  have ha_eq : a = si * (energy m q + m) := by
    have hsq1 : a ^ 2 = (energy m q + m) / (2 * m) :=
      (eq_div_iff (mul_ne_zero two_ne_zero hm.ne')).mpr
        (by linear_combination hbranch)
    have hsq2 : (si * (energy m q + m)) ^ 2
        = (energy m q + m) / (2 * m) := by
      calc (si * (energy m q + m)) ^ 2
          = ((energy m q + m) * (energy m q + m))
            / ((2 * m) * (energy m q + m)) := by
            rw [mul_pow, hsi_sq]
            ring
        _ = (energy m q + m) / (2 * m) :=
            mul_div_mul_right _ _ hEm.ne'
    have hdiff : (a - si * (energy m q + m))
        * (a + si * (energy m q + m)) = 0 := by
      linear_combination hsq1.trans hsq2.symm
    rcases mul_eq_zero.mp hdiff with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hsum : 0 < a + si * (energy m q + m) :=
        add_pos ha (mul_pos hsi_pos hEm)
      linarith
  have hv_eq : v = si • q := by
    have hai : a * si = 1 / (2 * m) := by
      have h1 : a * si = si ^ 2 * (energy m q + m) := by
        rw [ha_eq]; ring
      rw [h1, hsi_sq]
      field_simp [hm.ne', hEm.ne'] <;> ring
    ext k
    have hk := congrFun hvec k
    simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
    have h2 : 2 * (a * si) = m⁻¹ := by
      rw [hai]
      field_simp [hm.ne'] <;> ring
    have key : (2 * a) * v k = (2 * a) * (si * q k) := by
      rw [hk]
      linear_combination -(q k) * h2
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne') key
  refine ⟨?_, ha_eq, hv_eq⟩
  rw [hv_eq, sd_qc_smul]
  unfold boostFrame boost
  have hsiC : ((Real.sqrt (2 * m * (energy m q + m)) : ℂ))⁻¹
      = (si : ℂ) := by
    rw [hsidef]; push_cast; ring
  rw [hsiC, smul_add, smul_smul, ha_eq,
    show (((si * (energy m q + m) : ℝ)) : ℂ)
        = (si : ℂ) * ((energy m q : ℂ) + (m : ℂ)) by
      push_cast; ring]

/-- 標準ブースト枠自身は、純ブースト形・正値性・二乗の条件を
    満たす。仮定：`0 < m` -/
theorem boostFrame_sq_and_form {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    boostFrame m q * boostFrame m q
        = ((m⁻¹ : ℝ) : ℂ)
          • ((energy m q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
            + sd (qc q))
      ∧ boostFrame m q
        = ((((Real.sqrt (2 * m * (energy m q + m)))⁻¹
              * (energy m q + m) : ℝ)) : ℂ)
            • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          + sd (qc ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ • q))
      ∧ 0 < (Real.sqrt (2 * m * (energy m q + m)))⁻¹
          * (energy m q + m)
      ∧ s ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ • q)
        < ((Real.sqrt (2 * m * (energy m q + m)))⁻¹
          * (energy m q + m)) ^ 2 := by
  have hE := energy_pos' hm q
  have hEm : (0 : ℝ) < energy m q + m := by linarith
  set si := (Real.sqrt (2 * m * (energy m q + m)))⁻¹ with hsidef
  have hsi_pos : 0 < si :=
    inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hsi_sq : si ^ 2 = 1 / (2 * m * (energy m q + m)) := by
    rw [hsidef, inv_pow, Real.sq_sqrt (by positivity), one_div]
  refine ⟨?_, ?_, mul_pos hsi_pos hEm, ?_⟩
  · -- 二乗の条件
    have hE' : (energy m q : ℂ) ^ 2
        = (m : ℂ) ^ 2 + dotc (qc q) (qc q) := by
      rw [dotc_qc_qc']
      exact_mod_cast energy_sq' m q
    have hcoeff : 2 * ((energy m q : ℂ) + (m : ℂ)) * (si : ℂ) ^ 2
        = ((m⁻¹ : ℝ) : ℂ) := by
      have hreal : 2 * (energy m q + m) * si ^ 2 = m⁻¹ := by
        rw [hsi_sq]
        field_simp [hm.ne', hEm.ne'] <;> ring
      exact_mod_cast hreal
    unfold boostFrame
    have hsiC : ((Real.sqrt (2 * m * (energy m q + m)) : ℂ))⁻¹
        = (si : ℂ) := by
      rw [hsidef]; push_cast; ring
    rw [hsiC, boost_sq (m : ℂ) (energy m q : ℂ) (si : ℂ) (qc q) hE',
      hcoeff]
  · -- 純ブースト形
    rw [sd_qc_smul]
    unfold boostFrame boost
    have hsiC : ((Real.sqrt (2 * m * (energy m q + m)) : ℂ))⁻¹
        = (si : ℂ) := by
      rw [hsidef]; push_cast; ring
    rw [hsiC, smul_add, smul_smul,
      show (((si * (energy m q + m) : ℝ)) : ℂ)
          = (si : ℂ) * ((energy m q : ℂ) + (m : ℂ)) by
        push_cast; ring]
  · -- 正値性
    rw [s_smul, mul_pow]
    exact mul_lt_mul_of_pos_left
      (by rw [s_eq_energy_sq_sub q]; nlinarith [mul_pos hE hm, mul_pos hm hm])
      (pow_pos hsi_pos 2)

/-- 純ブースト形で正値であり二乗の条件を満たす枠は一意である。
    仮定：`0 < m` -/
theorem boost_frame_unique {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ)
    (a a' : ℝ) (v v' : Fin 3 → ℝ) (ha : 0 < a) (ha' : 0 < a')
    (hpos : s v < a ^ 2) (hpos' : s v' < a' ^ 2)
    (hsq : ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
        * ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v))
      = ((m⁻¹ : ℝ) : ℂ)
        • ((energy m q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          + sd (qc q)))
    (hsq' : ((a' : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v'))
        * ((a' : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v'))
      = ((m⁻¹ : ℝ) : ℂ)
        • ((energy m q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          + sd (qc q))) :
    (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v)
        = (a' : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sd (qc v')
      ∧ a = a' ∧ v = v' := by
  obtain ⟨h1, h2, h3⟩ := boost_frame_eq_of_sq hm q a v ha hpos hsq
  obtain ⟨h1', h2', h3'⟩ := boost_frame_eq_of_sq hm q a' v' ha' hpos' hsq'
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm, h3.trans h3'.symm⟩

end CFT.BerryWignerFrameChar
