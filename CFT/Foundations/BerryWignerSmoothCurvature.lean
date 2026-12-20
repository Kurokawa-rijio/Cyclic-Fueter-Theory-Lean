/-
  Berry 接続と Wigner 接続を運動量の関数として与えたときの曲率。

  運動量 `q : Fin 3 → ℝ` に対し `s q = q₀² + q₁² + q₂²` とし、係数関数
  `a : ℝ → ℝ` から接続の成分を
  `Aconn a i q = (a (s q)) i σ·(q × eᵢ)`（行列値関数）で定める。
  偏微分は座標直線に沿う微分 `pdFun`、曲率は
  `curvFun a i j q = ∂ᵢ(Aconn a j) − ∂ⱼ(Aconn a i) + [Aconn a i, Aconn a j]`
  とする。係数が `s q` で微分可能なら、偏微分はジェット `dA` に一致し、
  曲率はジェット曲率 `F` に一致する。

  Wigner 係数 `aW m s = −1/(2m(√(m²+s)+m))` と
  Berry 係数 `aB m s = 1/(2√(m²+s)(√(m²+s)+m))` については、
  質量殻 `s q = E² − m²`（`E > m > 0`）の点で曲率の三成分が
  閉じた形 `FWc m E q`、`FBc m E q` に一致する。したがってこの点では、
  Berry 曲率は Wigner 曲率の定数行列による共役にはならない。

  ここで扱う偏微分は座標直線に沿う微分である。Fréchet 微分による偏微分や、
  滑らかな関数の環の成分ごとの偏微分との同定は含まない。また、運動量に
  依存するゲージ変換のもとで曲率が共役に変わることは、ここでは示さない。
-/
import CFT.Foundations.BerryWignerCurvatureJet
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix

namespace CFT.BerryWignerSmooth

open CFT.AlphaI_AW CFT.BerryWignerGauge CFT.BerryWignerJet

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

noncomputable local instance : NormedSpace ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

/-- 運動量の二乗 `s q = q₀² + q₁² + q₂²` -/
def s (q : Fin 3 → ℝ) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2

/-- 実運動量の複素化 -/
def qc (q : Fin 3 → ℝ) : Fin 3 → ℂ := fun k => (q k : ℂ)

/-- 接続の方向部分 `σ·(q × eᵢ)` -/
noncomputable def V (i : Fin 3) (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sd (crossv (qc q) (ev i))

/-- 係数関数 `a` に対する接続の成分（運動量の関数）：
    `Aconn a i q = (a (s q)) i σ·(q × eᵢ)` -/
noncomputable def Aconn (a : ℝ → ℝ) (i : Fin 3) (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((a (s q) : ℝ) : ℂ) * Complex.I) • V i q

/-- 座標直線に沿う偏微分 `∂ⱼ`（点 `q` での値） -/
noncomputable def pdFun (a : ℝ → ℝ) (j i : Fin 3) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  deriv (fun t : ℝ => Aconn a i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) 0

/-- 関数として与えた接続の曲率
    `F_ij = ∂ᵢA_j − ∂ⱼA_i + [A_i, A_j]`（点 `q` での値） -/
noncomputable def curvFun (a : ℝ → ℝ) (i j : Fin 3) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  pdFun a i j q - pdFun a j i q
    + (Aconn a i q * Aconn a j q - Aconn a j q * Aconn a i q)

/-- Wigner 係数関数 `aW m s = −1/(2m(√(m²+s)+m))` -/
noncomputable def aW (m : ℝ) : ℝ → ℝ :=
  fun t => -1 / (2 * m * (Real.sqrt (m ^ 2 + t) + m))

/-- Berry 係数関数 `aB m s = 1/(2√(m²+s)(√(m²+s)+m))` -/
noncomputable def aB (m : ℝ) : ℝ → ℝ :=
  fun t => 1 / (2 * Real.sqrt (m ^ 2 + t) * (Real.sqrt (m ^ 2 + t) + m))

theorem Aconn_eq_A (a : ℝ → ℝ) (i : Fin 3) (q : Fin 3 → ℝ) :
    Aconn a i q = A (qc q) ((a (s q) : ℝ) : ℂ) 0 i := by
  simp [Aconn, V, A]

private theorem qc_add_smul (q : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    qc (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) = qc q + (t : ℂ) • ev j := by
  ext k
  by_cases h : k = j
  · subst h
    simp [qc, ev]
  · simp [qc, ev, Pi.single_apply, h]

private theorem crossv_add_left (u u' v : Fin 3 → ℂ) :
    crossv (u + u') v = crossv u v + crossv u' v := by
  ext k
  fin_cases k <;> simp [crossv] <;> ring

private theorem crossv_smul_left (c : ℂ) (u v : Fin 3 → ℂ) :
    crossv (c • u) v = c • crossv u v := by
  ext k
  fin_cases k <;> simp [crossv] <;> ring

private theorem sd_add (u v : Fin 3 → ℂ) : sd (u + v) = sd u + sd v := by
  simp [sd, add_smul, Finset.sum_add_distrib]

private theorem sd_smul (c : ℂ) (v : Fin 3 → ℂ) : sd (c • v) = c • sd v := by
  simp [sd, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem V_line (i j : Fin 3) (q : Fin 3 → ℝ) (t : ℝ) :
    V i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
      = V i q + (t : ℂ) • sd (crossv (ev j) (ev i)) := by
  unfold V
  rw [qc_add_smul, crossv_add_left, crossv_smul_left, sd_add, sd_smul]

private theorem s_line (q : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) = s q + 2 * t * q j + t ^ 2 := by
  fin_cases j <;> simp [s, Pi.single_apply] <;> ring

/-- 係数が `s q` で微分可能なら、接続の座標直線に沿う微分は
    ジェット `dA` に一致する。 -/
theorem hasDerivAt_Aconn_line (a : ℝ → ℝ) (a' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a a' (s q)) (j i : Fin 3) :
    HasDerivAt (fun t : ℝ => Aconn a i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
      (dA (qc q) ((a (s q) : ℝ) : ℂ) (a' : ℂ) 0 j i) 0 := by
  have hsline : HasDerivAt (fun t : ℝ => s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) (2 * q j) 0 := by
    have hfun : (fun t : ℝ => s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
        = fun t : ℝ => s q + 2 * t * q j + t ^ 2 :=
      funext fun t => s_line q j t
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => 2 * t * q j) (2 * q j) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).const_mul (2 * q j) using 1
      · funext t; simp only [id_eq]; ring
      · ring
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).pow 2
    simpa using ((hasDerivAt_const (0 : ℝ) (s q)).add h1).add h2
  have hc : HasDerivAt
      (fun t : ℝ => ((a (s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) : ℝ) : ℂ) * Complex.I)
      (((a' * (2 * q j) : ℝ) : ℂ) * Complex.I) 0 := by
    have ha0 : HasDerivAt a a'
        (s (q + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) := by
      simpa using ha
    have hcomp := ha0.comp 0 hsline
    have hreal : HasDerivAt
        (fun t : ℝ => ((a (s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) : ℝ) : ℂ))
        ((a' * (2 * q j) : ℝ) : ℂ) 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
    exact hreal.mul_const Complex.I
  have hfun : (fun t : ℝ => Aconn a i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
      = fun t : ℝ =>
          (((a (s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) : ℝ) : ℂ) * Complex.I) • V i q
            + (t * (((a (s (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) : ℝ) : ℂ) * Complex.I))
              • sd (crossv (ev j) (ev i)) := by
    funext t
    unfold Aconn
    rw [V_line, smul_add, mul_smul]
    congr 1
    rw [smul_smul, mul_comm]
  rw [hfun]
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  have hderiv := (hc.smul_const (V i q)).add
    ((hid.mul hc).smul_const (sd (crossv (ev j) (ev i))))
  have hscalar : 2 * qc q j * (a' : ℂ) * Complex.I
      = ((a' * (2 * q j) : ℝ) : ℂ) * Complex.I := by
    simp only [qc]
    push_cast
    ring
  convert hderiv using 1
  simp only [zero_smul, add_zero, zero_add, one_mul, zero_mul]
  unfold dA V
  simp only [mul_zero, zero_mul, zero_smul, add_zero]
  rw [hscalar]
  simp

/-- 偏微分の値はジェット `dA` に一致する。 -/
theorem pdFun_eq_dA (a : ℝ → ℝ) (a' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a a' (s q)) (j i : Fin 3) :
    pdFun a j i q = dA (qc q) ((a (s q) : ℝ) : ℂ) (a' : ℂ) 0 j i :=
  (hasDerivAt_Aconn_line a a' q ha j i).deriv

/-- 関数として与えた接続の曲率は、ジェット曲率 `F` に一致する。 -/
theorem curvFun_eq_F (a : ℝ → ℝ) (a' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a a' (s q)) (i j : Fin 3) :
    curvFun a i j q = F (qc q) ((a (s q) : ℝ) : ℂ) (a' : ℂ) 0 0 i j := by
  unfold curvFun F
  rw [pdFun_eq_dA a a' q ha i j, pdFun_eq_dA a a' q ha j i,
    Aconn_eq_A a i q, Aconn_eq_A a j q]
  abel

private theorem sqrt_mass_shell (m E : ℝ) (hE : 0 < E) (q : Fin 3 → ℝ)
    (hsq : s q = E ^ 2 - m ^ 2) : Real.sqrt (m ^ 2 + s q) = E := by
  have h : m ^ 2 + s q = E ^ 2 := by rw [hsq]; ring
  rw [h, Real.sqrt_sq hE.le]

private theorem shell_complex (m E : ℝ) (q : Fin 3 → ℝ)
    (hsq : s q = E ^ 2 - m ^ 2) :
    qc q 0 ^ 2 + qc q 1 ^ 2 + qc q 2 ^ 2 = ((E ^ 2 - m ^ 2 : ℝ) : ℂ) := by
  have h : qc q 0 ^ 2 + qc q 1 ^ 2 + qc q 2 ^ 2 = ((s q : ℝ) : ℂ) := by
    simp only [qc, s, Complex.ofReal_add, Complex.ofReal_pow]
  rw [h, hsq]

/-- Wigner 接続を運動量の関数として与えたとき、質量殻の点での曲率の
    三成分は閉じた形 `FWc` に一致する。仮定：`0 < m < E`、`s q = E² − m²` -/
theorem wigner_curvFun_eq_FWc (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) (k : Fin 3) :
    curvFun (aW m) (k + 1) (k + 2) q = FWc m E (qc q) k := by
  have hE : 0 < E := lt_trans hm hEm
  have hsqrt : Real.sqrt (m ^ 2 + s q) = E := sqrt_mass_shell m E hE q hsq
  have hpos : 0 < m ^ 2 + s q := by
    rw [hsq]
    nlinarith [mul_pos hE hE]
  have hderiv : HasDerivAt (aW m) (1 / (4 * m * E * (E + m) ^ 2)) (s q) := by
    have h := wigner_deriv m (s q) hm hpos
    rw [hsqrt] at h
    exact h
  have hval : aW m (s q) = -1 / (2 * m * (E + m)) := by
    unfold aW
    rw [hsqrt]
  obtain ⟨h1, h2, h3⟩ :=
    wigner_curvature_jet m E hm hEm (qc q) (shell_complex m E q hsq)
  fin_cases k
  · show curvFun (aW m) 1 2 q = FWc m E (qc q) 0
    rw [curvFun_eq_F (aW m) _ q hderiv 1 2, hval]
    exact h1
  · show curvFun (aW m) 2 0 q = FWc m E (qc q) 1
    rw [curvFun_eq_F (aW m) _ q hderiv 2 0, hval]
    exact h2
  · show curvFun (aW m) 0 1 q = FWc m E (qc q) 2
    rw [curvFun_eq_F (aW m) _ q hderiv 0 1, hval]
    exact h3

/-- Berry 接続を運動量の関数として与えたとき、質量殻の点での曲率の
    三成分は閉じた形 `FBc` に一致する。仮定：`0 < m < E`、`s q = E² − m²` -/
theorem berry_curvFun_eq_FBc (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) (k : Fin 3) :
    curvFun (aB m) (k + 1) (k + 2) q = FBc m E (qc q) k := by
  have hE : 0 < E := lt_trans hm hEm
  have hsqrt : Real.sqrt (m ^ 2 + s q) = E := sqrt_mass_shell m E hE q hsq
  have hpos : 0 < m ^ 2 + s q := by
    rw [hsq]
    nlinarith [mul_pos hE hE]
  have hderiv : HasDerivAt (aB m) (-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2)) (s q) := by
    have h := berry_deriv m (s q) hm hpos
    rw [hsqrt] at h
    exact h
  have hval : aB m (s q) = 1 / (2 * E * (E + m)) := by
    unfold aB
    rw [hsqrt]
  obtain ⟨h1, h2, h3⟩ :=
    berry_curvature_jet m E hm hEm (qc q) (shell_complex m E q hsq)
  fin_cases k
  · show curvFun (aB m) 1 2 q = FBc m E (qc q) 0
    rw [curvFun_eq_F (aB m) _ q hderiv 1 2, hval]
    exact h1
  · show curvFun (aB m) 2 0 q = FBc m E (qc q) 1
    rw [curvFun_eq_F (aB m) _ q hderiv 2 0, hval]
    exact h2
  · show curvFun (aB m) 0 1 q = FBc m E (qc q) 2
    rw [curvFun_eq_F (aB m) _ q hderiv 0 1, hval]
    exact h3

/-- 質量殻の点では、関数として与えた Berry 接続の曲率は
    Wigner 接続の曲率の定数行列による共役にはならない。
    仮定：`0 < m < E`、`s q = E² − m²` -/
theorem berry_wigner_curvFun_not_conjugate (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) ℂ, IsUnit g.det ∧
      ∀ k : Fin 3, curvFun (aB m) (k + 1) (k + 2) q
        = g * curvFun (aW m) (k + 1) (k + 2) q * g⁻¹ := by
  rintro ⟨g, hg, hk⟩
  exact berry_not_gauge_wigner m E hm hEm (qc q) (shell_complex m E q hsq)
    ⟨g, hg, fun k => by
      have h := hk k
      rw [berry_curvFun_eq_FBc m E hm hEm q hsq k,
        wigner_curvFun_eq_FWc m E hm hEm q hsq k] at h
      exact h⟩

end CFT.BerryWignerSmooth
