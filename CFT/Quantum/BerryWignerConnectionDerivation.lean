/-
  Berry 接続と Wigner 接続の形の導出：枠から接続係数へ。

  運動量 `q : Fin 3 → ℝ`、質量 `m > 0` に対し
  `E = √(m² + |q|²)` と置く。二つの枠を次で定める。

  * 正エネルギー Dirac スピノルの枠：上成分 `α·1`、下成分
    `β·σ·q`。ただし `β = (2E(E+m))^{-1/2}`、`α = (E+m)β`
    （すなわち `α² = (E+m)/(2E)`）。この枠は正規直交
    （上†上 + 下†下 = 1）であり、Dirac ハミルトニアン
    `[[m, σ·q], [σ·q, -m]]` の固有値 `E` の固有枠である。
    座標方向 `eᵢ` への Berry 接続 `上†∂ᵢ上 + 下†∂ᵢ下` は、
    座標直線に沿う実際の微分を用いて
    `Aconn (aB m) i q`（係数 `1/(2E(E+m))`）に一致する。
    計算の要点は、規格化 `α² + β²|q|² = 1` を微分した関係により
    単位行列の係数が消え、`β² iσ·(q×eᵢ)` が残ることである。
  * Wigner の標準ブースト枠
    `L(q) = (2m(E+m))^{-1/2} ((E+m) + σ·q)` とその逆元。
    座標直線に沿う実際の微分 `∂ᵢL` を用いると、
    `L⁻¹∂ᵢL` の反エルミート部分は `Aconn (aW m) i q`
    （係数 `-1/(2m(E+m))`）に一致する。

  したがって、質量殻 `|q|² = E'² - m²`（`E' > m > 0`）の点では、
  枠から導かれた二つの接続の間にも、運動量に依存する滑らかな
  ゲージ変換は存在しない。

  ここで枠の形そのもの（正エネルギー固有枠と標準ブーストの
  明示式）は定義として置く。枠が Dirac 方程式と規格化を満たす
  ことは定理として示すが、Lorentz 群の作用や Wigner 回転の
  定義から枠の明示式を導く段は含まない。
-/
import CFT.Foundations.BerryWignerGaugeExclusion
import CFT.Quantum.WignerRotationHolonomy

namespace CFT.BerryWignerDerivation

open Matrix CFT.AlphaI_AW CFT.BerryWignerSmooth CFT.Wigner
  CFT.BerryWignerGaugeSmooth CFT.BerryWignerExclusion

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

noncomputable local instance : NormedSpace ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

/-- エネルギー `E = √(m² + |q|²)` -/
noncomputable def energy (m : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + s q)

/-- Berry 枠の下成分の係数 `β = (2E(E+m))^{-1/2}` -/
noncomputable def berryBeta (m : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (2 * energy m q * (energy m q + m)))⁻¹

/-- Berry 枠の上成分の係数 `α = (E+m)β` -/
noncomputable def berryAlpha (m : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (energy m q + m) * berryBeta m q

/-- 正エネルギー Dirac スピノル枠の上成分 `α·1` -/
noncomputable def berryUpper (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (berryAlpha m q : ℂ) • 1

/-- 正エネルギー Dirac スピノル枠の下成分 `β·σ·q` -/
noncomputable def berryLower (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (berryBeta m q : ℂ) • sd (qc q)

/-- Wigner の標準ブースト枠
    `L(q) = (2m(E+m))^{-1/2} ((E+m) + σ·q)` -/
noncomputable def boostFrame (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  boost (m : ℂ) (energy m q : ℂ)
    ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ) (qc q)

/-- 標準ブースト枠の逆元 `(2m(E+m))^{-1/2} ((E+m) - σ·q)` -/
noncomputable def boostFrameInv (m : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  boostInv (m : ℂ) (energy m q : ℂ)
    ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ) (qc q)

/-! ### スカラーの関係 -/

private theorem s_nonneg (q : Fin 3 → ℝ) : 0 ≤ s q := by
  unfold s
  positivity

private theorem energy_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    0 < energy m q :=
  Real.sqrt_pos.2 (by have := s_nonneg q; positivity)

private theorem energy_sq (m : ℝ) (q : Fin 3 → ℝ) :
    energy m q ^ 2 = m ^ 2 + s q :=
  Real.sq_sqrt (by have := s_nonneg q; positivity)

private theorem beta_sq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    berryBeta m q ^ 2 = 1 / (2 * energy m q * (energy m q + m)) := by
  have hE := energy_pos hm q
  unfold berryBeta
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

private theorem alpha_sq_add {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    berryAlpha m q ^ 2 + berryBeta m q ^ 2 * s q = 1 := by
  have hE := energy_pos hm q
  have hEsq := energy_sq m q
  have hβ := beta_sq hm q
  unfold berryAlpha
  rw [mul_pow, hβ]
  have h1 : energy m q ≠ 0 := hE.ne'
  have h2 : energy m q + m ≠ 0 := by positivity
  field_simp
  linear_combination -hEsq

private theorem qc_eq_ofR (q : Fin 3 → ℝ) : qc q = ofR q := rfl

private theorem dotc_qc_qc (q : Fin 3 → ℝ) :
    dotc (qc q) (qc q) = (s q : ℂ) := by
  simp only [dotc, qc, s, Complex.ofReal_add, Complex.ofReal_pow]
  ring

private theorem dotc_qc_ev (q : Fin 3 → ℝ) (i : Fin 3) :
    dotc (qc q) (ev i) = (q i : ℂ) := by
  fin_cases i <;> simp [dotc, qc, ev, Pi.single_apply]

private theorem sd_qc_herm (q : Fin 3 → ℝ) : (sd (qc q))ᴴ = sd (qc q) := by
  rw [qc_eq_ofR]
  exact sd_herm q

private theorem sd_qc_mul_self (q : Fin 3 → ℝ) :
    sd (qc q) * sd (qc q) = (s q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sd_mul_sd, dotc_qc_qc, cross_self, sd_zero, smul_zero, add_zero]

private theorem sd_qc_mul_sigma (q : Fin 3 → ℝ) (i : Fin 3) :
    sd (qc q) * σ i
      = (q i : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + Complex.I • sd (crossv (qc q) (ev i)) := by
  rw [← sd_ev i, sd_mul_sd, dotc_qc_ev]

/-! ### Berry 枠の規格化と Dirac 方程式 -/

/-- Berry 枠は正規直交である：上†上 + 下†下 = 1。
    仮定：`0 < m` -/
theorem berry_frame_orthonormal {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (berryUpper m q)ᴴ * berryUpper m q
      + (berryLower m q)ᴴ * berryLower m q = 1 := by
  have hnorm : (berryAlpha m q : ℂ) ^ 2
      + (berryBeta m q : ℂ) ^ 2 * (s q : ℂ) = 1 := by
    exact_mod_cast alpha_sq_add hm q
  simp only [berryUpper, berryLower, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, sd_qc_herm, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, sd_qc_mul_self, smul_smul, Complex.star_def,
    Complex.conj_ofReal]
  linear_combination (norm := module) hnorm • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Berry 枠は Dirac ハミルトニアン `[[m, σ·q], [σ·q, -m]]` の
    固有値 `E` の固有枠である。
    仮定：`0 < m` -/
theorem berry_frame_dirac {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (m : ℂ) • berryUpper m q + sd (qc q) * berryLower m q
        = (energy m q : ℂ) • berryUpper m q
      ∧ sd (qc q) * berryUpper m q - (m : ℂ) • berryLower m q
        = (energy m q : ℂ) • berryLower m q := by
  have hEsq : s q = energy m q ^ 2 - m ^ 2 := by
    have h := energy_sq m q
    linarith
  have hα : berryAlpha m q = (energy m q + m) * berryBeta m q := rfl
  have h1 : (m : ℂ) * (berryAlpha m q : ℂ)
      + (berryBeta m q : ℂ) * (s q : ℂ)
      = (energy m q : ℂ) * (berryAlpha m q : ℂ) := by
    have h : m * berryAlpha m q + berryBeta m q * s q
        = energy m q * berryAlpha m q := by
      rw [hα, hEsq]
      ring
    exact_mod_cast h
  have h2 : (berryAlpha m q : ℂ) - (m : ℂ) * (berryBeta m q : ℂ)
      = (energy m q : ℂ) * (berryBeta m q : ℂ) := by
    have h : berryAlpha m q - m * berryBeta m q
        = energy m q * berryBeta m q := by
      rw [hα]
      ring
    exact_mod_cast h
  constructor
  · simp only [berryUpper, berryLower, Matrix.mul_smul, sd_qc_mul_self,
      smul_smul, smul_add]
    linear_combination (norm := module)
      h1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · simp only [berryUpper, berryLower, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_smul, smul_sub]
    linear_combination (norm := module) h2 • sd (qc q)

/-! ### 座標直線に沿うスカラーの微分 -/

private theorem s_line (q : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    s (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
      = s q + 2 * t * q i + t ^ 2 := by
  fin_cases i <;> simp [s, Pi.single_apply] <;> ring

private theorem hasDerivAt_s_line (q : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => s (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      (2 * q i) 0 := by
  have hfun : (fun t : ℝ => s (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      = fun t : ℝ => s q + 2 * t * q i + t ^ 2 :=
    funext fun t => s_line q i t
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * q i) (2 * q i) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).const_mul (2 * q i) using 1
    · funext t; simp only [id_eq]; ring
    · ring
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).pow 2
  simpa using ((hasDerivAt_const (0 : ℝ) (s q)).add h1).add h2

private theorem hasDerivAt_energy_line {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt
      (fun t : ℝ => energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      (q i / energy m q) 0 := by
  have hpos : 0 < m ^ 2 + s q := by
    have := s_nonneg q
    positivity
  have h := (E_deriv m
    (fun t : ℝ => s (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
    (2 * q i) 0 (hasDerivAt_s_line q i) (by simpa using hpos)).1
  have hE : energy m q ≠ 0 := (energy_pos hm q).ne'
  convert h using 1
  simp only [zero_smul, add_zero]
  exact (mul_div_mul_left (q i) (energy m q) (two_ne_zero)).symm

private theorem exists_hasDerivAt_beta_line {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (i : Fin 3) :
    ∃ b' : ℝ, HasDerivAt
      (fun t : ℝ => berryBeta m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      b' 0 := by
  have hE := energy_pos hm q
  have hpos : 0 < 2 * energy m q * (energy m q + m) := by positivity
  have h := n_deriv m
    (fun t : ℝ => energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
    (q i / energy m q) 0 (hasDerivAt_energy_line hm q i) (by simpa using hpos)
  exact ⟨_, by simpa only [berryBeta] using h⟩

private theorem exists_hasDerivAt_alpha_line {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (i : Fin 3) :
    ∃ a' : ℝ, HasDerivAt
      (fun t : ℝ => berryAlpha m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      a' 0 := by
  obtain ⟨b', hb⟩ := exists_hasDerivAt_beta_line hm q i
  have h := ((hasDerivAt_energy_line hm q i).add_const m).mul hb
  exact ⟨_, by simpa only [berryAlpha] using h⟩

/-- 規格化 `α² + β²|q|² = 1` を座標方向に微分した関係。
    仮定：`0 < m`；`a'`、`b'` は `α`、`β` の座標直線に沿う微分 -/
private theorem normalization_deriv {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (i : Fin 3) {a' b' : ℝ}
    (ha : HasDerivAt
      (fun t : ℝ => berryAlpha m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      a' 0)
    (hb : HasDerivAt
      (fun t : ℝ => berryBeta m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      b' 0) :
    berryAlpha m q * a' + berryBeta m q * b' * s q
      + berryBeta m q ^ 2 * q i = 0 := by
  have hident : (fun t : ℝ =>
        berryAlpha m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) ^ 2
          + berryBeta m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) ^ 2
            * s (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      = fun _ => (1 : ℝ) :=
    funext fun t => alpha_sq_add hm _
  have hderiv := (ha.pow 2).add ((hb.pow 2).mul (hasDerivAt_s_line q i))
  rw [hident] at hderiv
  have hzero := hderiv.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp only [zero_smul, add_zero, zero_add] at hzero
  norm_num at hzero
  linear_combination hzero / 2

/-! ### Berry 接続の導出 -/

private theorem sd_add' (u v : Fin 3 → ℂ) : sd (u + v) = sd u + sd v := by
  simp [sd, add_smul, Finset.sum_add_distrib]

private theorem sd_smul' (c : ℂ) (v : Fin 3 → ℂ) : sd (c • v) = c • sd v := by
  simp [sd, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

private theorem sd_qc_line (q : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    sd (qc (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      = sd (qc q) + (t : ℂ) • σ i := by
  have hqc : qc (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
      = qc q + (t : ℂ) • ev i := by
    ext k
    by_cases h : k = i
    · subst h
      simp [qc, ev]
    · simp [qc, ev, Pi.single_apply, h]
  rw [hqc, sd_add', sd_smul', sd_ev]

private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) 0 := by
  simpa [Function.comp_def] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hf

/-- Berry 接続の導出：正エネルギー枠の上†∂ᵢ上 + 下†∂ᵢ下 は
    係数 `1/(2E(E+m))` の接続 `Aconn (aB m) i q` に一致する。
    微分は座標直線に沿う実際の微分である。仮定：`0 < m` -/
theorem berry_connection_eq_Aconn {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (i : Fin 3) :
    (berryUpper m q)ᴴ
        * deriv (fun t : ℝ =>
            berryUpper m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0
      + (berryLower m q)ᴴ
        * deriv (fun t : ℝ =>
            berryLower m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0
      = Aconn (aB m) i q := by
  obtain ⟨a', ha⟩ := exists_hasDerivAt_alpha_line hm q i
  obtain ⟨b', hb⟩ := exists_hasDerivAt_beta_line hm q i
  have hnorm := normalization_deriv hm q i ha hb
  have hupper : HasDerivAt
      (fun t : ℝ => berryUpper m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      ((a' : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
    (hasDerivAt_ofReal_comp ha).smul_const 1
  have hlower : HasDerivAt
      (fun t : ℝ => berryLower m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      ((b' : ℂ) • sd (qc q) + (berryBeta m q : ℂ) • σ i) 0 := by
    have hfun : (fun t : ℝ =>
          berryLower m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
        = fun t : ℝ =>
            (berryBeta m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) : ℂ)
              • sd (qc q)
            + ((t : ℂ)
                * (berryBeta m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                    : ℂ)) • σ i := by
      funext t
      unfold berryLower
      rw [sd_qc_line, smul_add, smul_smul]
      simp only [mul_comm]
    rw [hfun]
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
    have h1 := (hasDerivAt_ofReal_comp hb).smul_const (sd (qc q))
    have h2 := (hid.mul (hasDerivAt_ofReal_comp hb)).smul_const (σ i)
    simpa using h1.add h2
  rw [hupper.deriv, hlower.deriv]
  have hβaB : berryBeta m q ^ 2 = aB m (s q) := by
    rw [beta_sq hm q]
    unfold aB energy
    ring_nf
  have hnormC : (berryAlpha m q : ℂ) * (a' : ℂ)
      + (berryBeta m q : ℂ) * (b' : ℂ) * (s q : ℂ)
      + (berryBeta m q : ℂ) ^ 2 * (q i : ℂ) = 0 := by
    exact_mod_cast hnorm
  have hcoeff : (berryBeta m q : ℂ) ^ 2 = ((aB m (s q) : ℝ) : ℂ) := by
    exact_mod_cast hβaB
  simp only [berryUpper, berryLower, Aconn, V, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, sd_qc_herm, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, mul_add, smul_add, smul_smul,
    sd_qc_mul_self, sd_qc_mul_sigma, Complex.star_def, Complex.conj_ofReal]
  linear_combination (norm := module)
    hnormC • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    + (hcoeff * Complex.I) • sd (crossv (qc q) (ev i))

/-! ### Wigner 接続の導出 -/

/-- 標準ブースト枠とその逆元は互いに逆である。仮定：`0 < m` -/
theorem boostFrame_inv {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    boostFrameInv m q * boostFrame m q = 1
      ∧ boostFrame m q * boostFrameInv m q = 1 := by
  have hE := energy_pos hm q
  have hs0 : (0:ℝ) < Real.sqrt (2 * m * (energy m q + m)) :=
    Real.sqrt_pos.2 (by positivity)
  have hE' : (energy m q : ℂ) ^ 2 = (m : ℂ) ^ 2 + dotc (qc q) (qc q) := by
    rw [dotc_qc_qc]
    have h := energy_sq m q
    exact_mod_cast h
  have hs' : ((Real.sqrt (2 * m * (energy m q + m)) : ℝ) : ℂ) ^ 2
      = 2 * (m : ℂ) * ((energy m q : ℂ) + (m : ℂ)) := by
    have h : Real.sqrt (2 * m * (energy m q + m)) ^ 2
        = 2 * m * (energy m q + m) :=
      Real.sq_sqrt (by positivity)
    exact_mod_cast h
  have hsi' : ((Real.sqrt (2 * m * (energy m q + m)) : ℝ) : ℂ)
      * ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ) = 1 := by
    exact mul_inv_cancel₀ (by exact_mod_cast hs0.ne')
  exact boost_inv (m : ℂ) (energy m q : ℂ)
    ((Real.sqrt (2 * m * (energy m q + m)) : ℝ) : ℂ)
    ((Real.sqrt (2 * m * (energy m q + m)))⁻¹ : ℂ) (qc q) hE' hs' hsi'

/-- Wigner 接続の導出：標準ブースト枠について
    `L⁻¹∂ᵢL` の反エルミート部分は係数 `-1/(2m(E+m))` の接続
    `Aconn (aW m) i q` に一致する。微分は座標直線に沿う実際の
    微分である。仮定：`0 < m` -/
theorem wigner_connection_eq_Aconn {m : ℝ} (hm : 0 < m)
    (q : Fin 3 → ℝ) (i : Fin 3) :
    antiH (boostFrameInv m q
      * deriv (fun t : ℝ =>
          boostFrame m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0)
      = Aconn (aW m) i q := by
  set E := energy m q with hEdef
  set s0 := Real.sqrt (2 * m * (E + m)) with hs0def
  set si := s0⁻¹ with hsidef
  set dE := q i / E with hdEdef
  have hE : 0 < E := energy_pos hm q
  have hs0 : 0 < s0 := Real.sqrt_pos.2 (by positivity)
  -- スカラー E(t), s0(t), si(t) の微分
  have hEline := hasDerivAt_energy_line hm q i
  have hsline := s_deriv m
    (fun t : ℝ => energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
    dE 0 hEline (by simpa [hEdef] using (by positivity :
      (0:ℝ) < 2 * m * (E + m)))
  set ds := 2 * m * dE / (2 * s0) with hdsdef
  have hs0deriv : HasDerivAt
      (fun t : ℝ => Real.sqrt (2 * m
        * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) + m)))
      ds 0 := by
    simpa [hEdef, hs0def, hdsdef] using hsline.1
  have hs0ds : s0 * ds = m * dE := by
    have h := hsline.2
    simpa [hEdef, hs0def, hdsdef] using h
  have hsi_deriv : HasDerivAt
      (fun t : ℝ => (Real.sqrt (2 * m
        * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) + m)))⁻¹)
      (-(ds * si ^ 2)) 0 := by
    have hs0' : s0 ≠ 0 := hs0.ne'
    have hsqrt0 : Real.sqrt (2 * m
          * (energy m (q + 0 • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) + m)) = s0 := by
      simp [hs0def, hEdef]
    have h := hs0deriv.inv (by simpa [hs0def, hEdef] using hs0')
    convert h using 1
    simp only [zero_smul, add_zero, ← hEdef, ← hs0def, hsidef]
    field_simp
  -- 枠の微分はジェット boostD に一致する
  have hframe : HasDerivAt
      (fun t : ℝ => boostFrame m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      (boostD (m : ℂ) (E : ℂ) (si : ℂ) (dE : ℂ) (ds : ℂ) (qc q) (ev i)) 0 := by
    have hfun : (fun t : ℝ =>
          boostFrame m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
        = fun t : ℝ =>
            (((Real.sqrt (2 * m
                * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                    + m)))⁻¹
              * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) + m)
              : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
            + (((Real.sqrt (2 * m
                * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                    + m)))⁻¹ : ℝ) : ℂ) • sd (qc q)
            + ((t * (Real.sqrt (2 * m
                * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                    + m)))⁻¹ : ℝ) : ℂ) • σ i := by
      funext t
      unfold boostFrame boost
      rw [sd_qc_line]
      simp only [smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_add]
      module
    rw [hfun]
    have hc1 : HasDerivAt (fun t : ℝ =>
          (((Real.sqrt (2 * m
              * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                  + m)))⁻¹
            * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) + m)
            : ℝ) : ℂ))
        (((-(ds * si ^ 2)) * (E + m) + si * dE : ℝ) : ℂ) 0 := by
      have h := hasDerivAt_ofReal_comp (hsi_deriv.mul (hEline.add_const m))
      simpa [hEdef, hs0def, hsidef, hdEdef] using h
    have hc2 : HasDerivAt (fun t : ℝ =>
          (((Real.sqrt (2 * m
              * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                  + m)))⁻¹ : ℝ) : ℂ))
        ((-(ds * si ^ 2) : ℝ) : ℂ) 0 :=
      hasDerivAt_ofReal_comp hsi_deriv
    have hc3 : HasDerivAt (fun t : ℝ =>
          ((t * (Real.sqrt (2 * m
              * (energy m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
                  + m)))⁻¹ : ℝ) : ℂ))
        (si : ℂ) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul hsi_deriv
      simpa [hsidef] using hasDerivAt_ofReal_comp h
    have hsum := ((hc1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add
      (hc2.smul_const (sd (qc q)))).add (hc3.smul_const (σ i))
    convert hsum using 1
    simp only [boostD, sd_ev]
    push_cast
    module
  rw [hframe.deriv]
  -- 反エルミート部分の計算と Aconn への同定
  have hEreal : E ^ 2 = m ^ 2 + (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) := by
    have h := energy_sq m q
    simp only [hEdef, s] at h ⊢
    linarith
  have hsreal : s0 ^ 2 = 2 * m * (E + m) :=
    Real.sq_sqrt (by positivity)
  have hsireal : s0 * si = 1 := mul_inv_cancel₀ hs0.ne'
  have hdEreal : E * dE
      = q 0 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0
        + q 1 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 1
        + q 2 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2 := by
    rw [hdEdef, mul_div_cancel₀ _ hE.ne']
    fin_cases i <;> simp [Pi.single_apply]
  have hAW := wigner_AW m E s0 si dE ds q (Pi.single i (1 : ℝ))
    hEreal hsreal hsireal hdEreal hs0ds
  have hofRw : ofR (Pi.single i (1 : ℝ)) = ev i := by
    ext k
    by_cases h : k = i
    · subst h
      simp [ofR, ev]
    · simp [ofR, ev, Pi.single_apply, h]
  rw [qc_eq_ofR]
  rw [hofRw] at hAW
  have hframeInv : boostFrameInv m q
      = boostInv (m : ℂ) (E : ℂ) (si : ℂ) (ofR q) := by
    unfold boostFrameInv
    rw [qc_eq_ofR]
    simp [hEdef, hs0def, hsidef]
  rw [hframeInv, hAW, Av_ev, ← qc_eq_ofR, Aconn_eq_A]
  have haWval : aW m (s q) = -1 / (2 * m * (E + m)) := by
    unfold aW
    have hsqrt : Real.sqrt (m ^ 2 + s q) = E := rfl
    rw [hsqrt]
  have hsi2 : si ^ 2 = 1 / (2 * m * (E + m)) := by
    rw [hsidef, inv_pow, hsreal, one_div]
  have hcoeff : (-(si ^ 2 : ℝ) : ℂ) = ((aW m (s q) : ℝ) : ℂ) := by
    rw [haWval, hsi2]
    push_cast
    ring
  rw [show (-(si ^ 2 : ℂ)) = ((-(si ^ 2 : ℝ)) : ℂ) by push_cast; ring,
    hcoeff]

/-! ### 組立て：枠から導かれた接続の非ゲージ同値性 -/

/-- Berry 枠から導かれる接続の成分 -/
noncomputable def berryFrameConn (m : ℝ) (i : Fin 3) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (berryUpper m q)ᴴ
      * deriv (fun t : ℝ =>
          berryUpper m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0
    + (berryLower m q)ᴴ
      * deriv (fun t : ℝ =>
          berryLower m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0

/-- Wigner ブースト枠から導かれる接続の成分 -/
noncomputable def wignerFrameConn (m : ℝ) (i : Fin 3) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  antiH (boostFrameInv m q
    * deriv (fun t : ℝ =>
        boostFrame m (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0)

/-- 枠から導かれた Berry 接続は `Aconn (aB m)` に一致する。
    仮定：`0 < m` -/
theorem berryFrameConn_eq {m : ℝ} (hm : 0 < m) (i : Fin 3) (q : Fin 3 → ℝ) :
    berryFrameConn m i q = Aconn (aB m) i q :=
  berry_connection_eq_Aconn hm q i

/-- 枠から導かれた Wigner 接続は `Aconn (aW m)` に一致する。
    仮定：`0 < m` -/
theorem wignerFrameConn_eq {m : ℝ} (hm : 0 < m) (i : Fin 3) (q : Fin 3 → ℝ) :
    wignerFrameConn m i q = Aconn (aW m) i q :=
  wigner_connection_eq_Aconn hm q i

/-- 枠から導かれた Wigner 接続を Berry 接続に移す、運動量に依存する
    滑らかなゲージ変換は存在しない。
    仮定：`0 < m < E'`、質量殻の点 `q`（`|q|² = E'² - m²`）。
    変換は `A'_l = e A_l g + e (∂ₗg)`、`g` は `C²`、`e` は `C¹` で
    各点で `g` の逆元である。 -/
theorem not_gaugeTransform_wignerFrame_berryFrame {m E' : ℝ}
    (hm : 0 < m) (hEm : m < E') (q : Fin 3 → ℝ)
    (hsq : s q = E' ^ 2 - m ^ 2) :
    ¬ ∃ e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiff ℝ 2 g ∧ ContDiff ℝ 1 e
        ∧ (∀ q', e q' * g q' = 1) ∧ (∀ q', g q' * e q' = 1)
        ∧ gaugeTransformFun e g (pdFunMat g)
            (fun l q' => wignerFrameConn m l q')
            = fun l q' => berryFrameConn m l q' := by
  have hW : (fun l q' => wignerFrameConn m l q')
      = fun l q' => Aconn (aW m) l q' :=
    funext fun l => funext fun q' => wignerFrameConn_eq hm l q'
  have hB : (fun l q' => berryFrameConn m l q')
      = fun l q' => Aconn (aB m) l q' :=
    funext fun l => funext fun q' => berryFrameConn_eq hm l q'
  rw [hW, hB]
  exact not_gaugeTransform_wigner_berry m E' hm hEm q hsq

end CFT.BerryWignerDerivation
