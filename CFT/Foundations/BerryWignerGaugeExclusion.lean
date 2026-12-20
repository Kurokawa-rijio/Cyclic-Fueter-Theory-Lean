/-
  Berry 接続と Wigner 接続の非ゲージ同値性：運動量に依存する
  滑らかなゲージ変換の排除と、偏微分の同定。

  接続は係数関数 `a` に対する `Aconn a i q = (a (s q)) i σ·(q × eᵢ)`
  （`s q = |q|²`）として運動量 `q : Fin 3 → ℝ` の関数で与える。
  Wigner 係数 `aW m`、Berry 係数 `aB m` については、質量殻
  `s q = E² − m²`（`E > m > 0`）の点 `q` で次が成り立つ。

  * 座標直線に沿う偏微分は、滑らかな関数の環 `Sm 3` の偏微分
    `CFT.SmoothBridge.pd` の点 `q` での値に一致する。行列値の
    滑らかな関数（成分が `Sm 3` の元）についても、成分ごとの
    偏微分 `CFT.GaugeCovSmooth.dMat` の評価は座標直線に沿う
    微分 `pdFunMat` に一致する。
  * 質量殻上では係数が `aB m (s q) = −(m/E) aW m (s q)` を満たし、
    接続そのものが `Aconn (aB m) i q = −(m/E) • Aconn (aW m) i q`
    と比例する。
  * `C²` の行列値関数 `g` と `C¹` の逆元 `e`（各点で
    `e q' * g q' = g q' * e q' = 1`）によるゲージ変換
    `A'_l = e A_l g + e (∂ₗg)` は、Wigner 接続を Berry 接続にも、
    Berry 接続を Wigner 接続にも移さない。変換された接続の曲率は
    もとの曲率の共役 `e q * F * g q` であり、質量殻の点では
    Berry 曲率が Wigner 曲率の共役にならないためである。

  ここで接続の形 `Aconn` 自体は定義として置く。Wigner 回転の
  枠や正エネルギー Dirac スピノルの枠からこの形を導く段は
  含まない。
-/
import CFT.Foundations.BerryWignerGaugeCovarianceSmooth
import CFT.Foundations.GaugeCovarianceSmooth

namespace CFT.BerryWignerExclusion

open CFT.BerryWignerSmooth CFT.BerryWignerGaugeSmooth

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

/-- 滑らかな関数の座標直線に沿う微分は、滑らかな関数の環の
    偏微分 `pd` の値に一致する。 -/
theorem deriv_line_eq_pd (f : CFT.SmoothBridge.Sm 3) (j : Fin 3)
    (q : Fin 3 → ℝ) :
    deriv (fun t : ℝ => (f : (Fin 3 → ℝ) → ℝ)
        (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) 0
      = ((CFT.SmoothBridge.pd 3 j f : CFT.SmoothBridge.Sm 3)
          : (Fin 3 → ℝ) → ℝ) q := by
  rw [CFT.SmoothBridge.pd_apply]
  exact (hasDerivAt_line (f : (Fin 3 → ℝ) → ℝ) q
    (CFT.SmoothBridge.diffAt 3 f q) j).deriv

/-- 成分が滑らかな関数の行列の評価：成分を点 `q` で評価し、
    複素化した行列。 -/
noncomputable def evalSmMat
    (M : Matrix (Fin 2) (Fin 2) (CFT.SmoothBridge.Sm 3)) (q : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (((M a b : CFT.SmoothBridge.Sm 3) : (Fin 3 → ℝ) → ℝ) q : ℂ)

/-- 成分ごとの偏微分 `dMat` の評価は、評価した行列値関数の
    座標直線に沿う微分 `pdFunMat` に一致する。 -/
theorem pdFunMat_evalSmMat
    (M : Matrix (Fin 2) (Fin 2) (CFT.SmoothBridge.Sm 3)) (j : Fin 3)
    (q : Fin 3 → ℝ) :
    pdFunMat (evalSmMat M) j q
      = evalSmMat (CFT.GaugeCovSmooth.dMat 3 2 j M) q := by
  have hderiv : HasDerivAt
      (fun t : ℝ => evalSmMat M (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
      (evalSmMat (CFT.GaugeCovSmooth.dMat 3 2 j M) q) 0 := by
    apply hasDerivAt_pi.2
    intro a
    apply hasDerivAt_pi.2
    intro b
    have hline := hasDerivAt_line
      ((M a b : CFT.SmoothBridge.Sm 3) : (Fin 3 → ℝ) → ℝ) q
      (CFT.SmoothBridge.diffAt 3 (M a b) q) j
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hline
    have hval : evalSmMat (CFT.GaugeCovSmooth.dMat 3 2 j M) q a b
        = ((fderiv ℝ ((M a b : CFT.SmoothBridge.Sm 3) : (Fin 3 → ℝ) → ℝ) q
            (Pi.single j (1 : ℝ) : Fin 3 → ℝ) : ℝ) : ℂ) := by
      show (((CFT.GaugeCovSmooth.dMat 3 2 j M a b : CFT.SmoothBridge.Sm 3)
          : (Fin 3 → ℝ) → ℝ) q : ℂ) = _
      rw [CFT.GaugeCovSmooth.dMat_apply, CFT.SmoothBridge.pd_apply]
    rw [hval]
    simpa only [evalSmMat, Function.comp_apply, Complex.ofRealCLM_apply]
      using h
  exact hderiv.deriv

/-- 質量殻の点では Wigner 係数は `s q` で微分可能である。
    仮定：`0 < m < E`、`s q = E² − m²` -/
theorem hasDerivAt_aW_shell (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) :
    ∃ a' : ℝ, HasDerivAt (aW m) a' (s q) := by
  have hE : 0 < E := lt_trans hm hEm
  have hpos : 0 < m ^ 2 + s q := by
    rw [hsq]
    nlinarith [mul_pos hE hE]
  exact ⟨_, CFT.AlphaI_AW.wigner_deriv m (s q) hm hpos⟩

/-- 質量殻の点では Berry 係数は `s q` で微分可能である。
    仮定：`0 < m < E`、`s q = E² − m²` -/
theorem hasDerivAt_aB_shell (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) :
    ∃ a' : ℝ, HasDerivAt (aB m) a' (s q) := by
  have hE : 0 < E := lt_trans hm hEm
  have hpos : 0 < m ^ 2 + s q := by
    rw [hsq]
    nlinarith [mul_pos hE hE]
  exact ⟨_, CFT.AlphaI_AW.berry_deriv m (s q) hm hpos⟩

private theorem sqrt_shell (m E : ℝ) (hE : 0 < E) (q : Fin 3 → ℝ)
    (hsq : s q = E ^ 2 - m ^ 2) : Real.sqrt (m ^ 2 + s q) = E := by
  have h : m ^ 2 + s q = E ^ 2 := by rw [hsq]; ring
  rw [h, Real.sqrt_sq hE.le]

/-- 質量殻上では Berry 係数は Wigner 係数の `−(m/E)` 倍である。
    仮定：`0 < m < E`、`s q = E² − m²` -/
theorem aB_eq_neg_mul_aW_shell (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) :
    aB m (s q) = -(m / E) * aW m (s q) := by
  have hE : 0 < E := lt_trans hm hEm
  have hsqrt : Real.sqrt (m ^ 2 + s q) = E := sqrt_shell m E hE q hsq
  have hW : aW m (s q) = -1 / (2 * m * (E + m)) := by
    unfold aW
    rw [hsqrt]
  have hB : aB m (s q) = 1 / (2 * E * (E + m)) := by
    unfold aB
    rw [hsqrt]
  rw [hW, hB]
  have hm' : m ≠ 0 := ne_of_gt hm
  have hE' : E ≠ 0 := ne_of_gt hE
  have hEm' : E + m ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- 質量殻の点では Berry 接続は Wigner 接続の `−(m/E)` 倍である。
    仮定：`0 < m < E`、`s q = E² − m²` -/
theorem Aconn_aB_eq_smul_Aconn_aW_shell (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) (i : Fin 3) :
    Aconn (aB m) i q = (-(m / E) : ℂ) • Aconn (aW m) i q := by
  have hcoeff := aB_eq_neg_mul_aW_shell m E hm hEm q hsq
  unfold Aconn
  rw [smul_smul]
  congr 1
  rw [hcoeff]
  push_cast
  ring

/-- ゲージ変換された接続が別の係数の接続に一致すれば、後者の
    曲率は前者の曲率の共役 `e q * F * g q` である。
    仮定：係数 `a₁` が `s q` で微分可能；`g` は `C²`、`e` は `C¹`；
    各点で `e q' * g q' = 1` かつ `g q' * e q' = 1`；
    変換された接続と `Aconn a₂` が関数として一致する。 -/
theorem curvFun_gaugeTransform_eq (a₁ a₂ : ℝ → ℝ) (a₁' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a₁ a₁' (s q))
    (e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ContDiff ℝ 2 g) (he : ContDiff ℝ 1 e)
    (heg : ∀ q', e q' * g q' = 1) (hge : ∀ q', g q' * e q' = 1)
    (hEq : gaugeTransformFun e g (pdFunMat g) (fun l q' => Aconn a₁ l q')
      = fun l q' => Aconn a₂ l q')
    (i j : Fin 3) :
    curvFun a₂ i j q = e q * curvFun a₁ i j q * g q := by
  have h1 := curvFun_gaugeTransformFun_smooth a₁ a₁' q ha e g hg he heg hge i j
  rw [hEq, curvGen_Aconn] at h1
  exact h1

/-- 運動量に依存する滑らかなゲージ変換は Wigner 接続を
    Berry 接続に移さない。
    仮定：`0 < m < E`、質量殻の点 `q`（`s q = E² − m²`）。
    変換は `A'_l = e A_l g + e (∂ₗg)`、`g` は `C²`、`e` は `C¹` で
    各点で `g` の逆元である。 -/
theorem not_gaugeTransform_wigner_berry (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) :
    ¬ ∃ e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiff ℝ 2 g ∧ ContDiff ℝ 1 e
        ∧ (∀ q', e q' * g q' = 1) ∧ (∀ q', g q' * e q' = 1)
        ∧ gaugeTransformFun e g (pdFunMat g) (fun l q' => Aconn (aW m) l q')
            = fun l q' => Aconn (aB m) l q' := by
  rintro ⟨e, g, hg, he, heg, hge, hEq⟩
  obtain ⟨a', ha⟩ := hasDerivAt_aW_shell m E hm hEm q hsq
  exact berry_wigner_curvFun_not_conjugate m E hm hEm q hsq
    ⟨e q, Matrix.isUnit_det_of_right_inverse (heg q), fun k => by
      have h := curvFun_gaugeTransform_eq (aW m) (aB m) a' q ha e g hg he
        heg hge hEq (k + 1) (k + 2)
      rw [Matrix.inv_eq_right_inv (heg q)]
      exact h⟩

/-- 運動量に依存する滑らかなゲージ変換は Berry 接続を
    Wigner 接続にも移さない。
    仮定：`0 < m < E`、質量殻の点 `q`（`s q = E² − m²`）。
    変換は `A'_l = e A_l g + e (∂ₗg)`、`g` は `C²`、`e` は `C¹` で
    各点で `g` の逆元である。 -/
theorem not_gaugeTransform_berry_wigner (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (q : Fin 3 → ℝ) (hsq : s q = E ^ 2 - m ^ 2) :
    ¬ ∃ e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiff ℝ 2 g ∧ ContDiff ℝ 1 e
        ∧ (∀ q', e q' * g q' = 1) ∧ (∀ q', g q' * e q' = 1)
        ∧ gaugeTransformFun e g (pdFunMat g) (fun l q' => Aconn (aB m) l q')
            = fun l q' => Aconn (aW m) l q' := by
  rintro ⟨e, g, hg, he, heg, hge, hEq⟩
  obtain ⟨a', ha⟩ := hasDerivAt_aB_shell m E hm hEm q hsq
  exact berry_wigner_curvFun_not_conjugate m E hm hEm q hsq
    ⟨g q, Matrix.isUnit_det_of_right_inverse (hge q), fun k => by
      have h := curvFun_gaugeTransform_eq (aB m) (aW m) a' q ha e g hg he
        heg hge hEq (k + 1) (k + 2)
      rw [Matrix.inv_eq_right_inv (hge q), h]
      symm
      calc g q * (e q * curvFun (aB m) (k + 1) (k + 2) q * g q) * e q
          = (g q * e q) * curvFun (aB m) (k + 1) (k + 2) q * (g q * e q) := by
            simp only [mul_assoc]
        _ = curvFun (aB m) (k + 1) (k + 2) q := by
            rw [hge q, one_mul, mul_one]⟩

end CFT.BerryWignerExclusion
