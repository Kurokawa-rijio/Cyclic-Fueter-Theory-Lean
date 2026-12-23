/-
  Hamilton–Jacobi の位相と WKB 波動関数の関数レベルの同定。

  σ を b の実関数として、位相 S(a, b) = aσ(b) と波動関数
  Ψ(a, b) = e^{iaσ(b)} / σ(b) を関数として定義する。σ が点 b で
  微分可能で微分の値が σ′、関係式 σ(b)² = Cb − 4c²(b² + ℓ²) と
  σ(b)σ′ = (C − 8c²b)/2 をみたせば、S の偏微分の値は
  (∂_a S, ∂_b S) = (σ(b), aσ′) で Hamilton–Jacobi 方程式
  H(a, b, ∂_a S, ∂_b S) = 0 をみたし、Ψ の偏微分の値は実際に
  Ψ_a = iσΨ、Ψ_aa = −σ²Ψ、Ψ_b = (iaσ′ − σ′/σ)Ψ、
  Ψ_ab = iσ′Ψ + iσΨ_b であって、Wheeler–DeWitt 作用素の式を
  みたす。偏微分は座標直線に沿う実際の微分として示す。

  ここで証明しないこと: 関係式をみたす σ の存在（平方根による構成と
  その微分可能性）、および Wheeler–DeWitt 作用素の順序付けの選択は、
  仮定として型に明示する。
-/
import CFT.Spherical.HjWkbAssembly

namespace CFT.HjWkbFunction

/-- 位相 S(a, b) = aσ(b)。 -/
def phase (σ : ℝ → ℝ) (a b : ℝ) : ℝ := a * σ b

/-- WKB 波動関数 Ψ(a, b) = e^{iaσ(b)} / σ(b)。 -/
noncomputable def psi (σ : ℝ → ℝ) (a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (σ b : ℂ)) / (σ b : ℂ)

/-- Ψ は位相 S の指数関数である: Ψ = e^{iS} / σ(b)。 -/
theorem psi_eq_exp_phase (σ : ℝ → ℝ) (a b : ℝ) :
    psi σ a b = Complex.exp (Complex.I * (phase σ a b : ℂ)) / (σ b : ℂ) := by
  have h : Complex.I * (phase σ a b : ℂ)
      = Complex.I * (a : ℂ) * (σ b : ℂ) := by
    simp only [phase]
    push_cast
    ring
  rw [h]
  rfl

/-- 位相の偏微分: ∂_a S = σ(b)、∂_b S = aσ′。
    種類: 定理（微分の計算）／ 強さ: σ が b で微分可能な点 ／
    仮定: `HasDerivAt σ σ′ b` -/
theorem phase_partials (σ : ℝ → ℝ) (a b σ' : ℝ)
    (hσ : HasDerivAt σ σ' b) :
    HasDerivAt (fun x : ℝ => phase σ x b) (σ b) a ∧
    HasDerivAt (fun y : ℝ => phase σ a y) (a * σ') b := by
  constructor
  · have h := (hasDerivAt_id a).mul_const (σ b)
    have hf : (fun x : ℝ => phase σ x b) = fun x : ℝ => x * σ b := rfl
    rw [hf]
    exact h.congr_deriv (by ring)
  · have h := hσ.const_mul a
    have hf : (fun y : ℝ => phase σ a y) = fun y : ℝ => a * σ y := rfl
    rw [hf]
    exact h

/-- Ψ の a 微分: Ψ_a = iσ(b)Ψ。
    種類: 定理（微分の計算）／ 強さ: 任意の点 ／ 仮定: なし -/
theorem psi_deriv_a (σ : ℝ → ℝ) (a b : ℝ) :
    HasDerivAt (fun x : ℝ => psi σ x b)
      (Complex.I * (σ b : ℂ) * psi σ a b) a := by
  have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 a :=
    (hasDerivAt_id (a : ℂ)).comp_ofReal
  have hinner : HasDerivAt
      (fun x : ℝ => Complex.I * (x : ℂ) * (σ b : ℂ))
      (Complex.I * (σ b : ℂ)) a := by
    have h := (hof.const_mul Complex.I).mul_const (σ b : ℂ)
    exact h.congr_deriv (by ring)
  have h := hinner.cexp.div_const (σ b : ℂ)
  have hf : (fun x : ℝ => psi σ x b)
      = fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (σ b : ℂ)) / (σ b : ℂ) := rfl
  rw [hf]
  exact h.congr_deriv (by simp only [psi]; ring)

/-- Ψ の a 2 階微分: (Ψ_a)_a = −σ(b)²Ψ。
    種類: 定理（微分の計算）／ 強さ: 任意の点 ／ 仮定: なし -/
theorem psi_deriv_aa (σ : ℝ → ℝ) (a b : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.I * (σ b : ℂ) * psi σ x b)
      (-((σ b : ℂ) ^ 2) * psi σ a b) a := by
  have h := (psi_deriv_a σ a b).const_mul (Complex.I * (σ b : ℂ))
  refine h.congr_deriv ?_
  linear_combination ((σ b : ℂ) ^ 2 * psi σ a b) * Complex.I_sq

/-- σ の複素化の微分。 -/
theorem sigma_complex_deriv (σ : ℝ → ℝ) (b σ' : ℝ)
    (hσ : HasDerivAt σ σ' b) :
    HasDerivAt (fun y : ℝ => (σ y : ℂ)) (σ' : ℂ) b := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt b hσ

/-- Ψ の b 微分: Ψ_b = (iaσ′ − σ′/σ(b))Ψ。
    種類: 定理（微分の計算）／ 強さ: σ が b で微分可能で σ(b) ≠ 0 の点 ／
    仮定: `HasDerivAt σ σ′ b`、σ(b) ≠ 0 -/
theorem psi_deriv_b (σ : ℝ → ℝ) (a b σ' : ℝ)
    (hσ : HasDerivAt σ σ' b) (hσ0 : σ b ≠ 0) :
    HasDerivAt (fun y : ℝ => psi σ a y)
      ((Complex.I * (a : ℂ) * (σ' : ℂ) - (σ' : ℂ) / (σ b : ℂ)) * psi σ a b) b := by
  have hσc := sigma_complex_deriv σ b σ' hσ
  have hσ0c : (σ b : ℂ) ≠ 0 := by exact_mod_cast hσ0
  have hinner : HasDerivAt
      (fun y : ℝ => Complex.I * (a : ℂ) * (σ y : ℂ))
      (Complex.I * (a : ℂ) * (σ' : ℂ)) b := by
    have h := hσc.const_mul (Complex.I * (a : ℂ))
    exact h.congr_deriv (by ring)
  have h := hinner.cexp.div hσc hσ0c
  have hf : (fun y : ℝ => psi σ a y)
      = fun y : ℝ => Complex.exp (Complex.I * (a : ℂ) * (σ y : ℂ)) / (σ y : ℂ) := rfl
  rw [hf]
  refine h.congr_deriv ?_
  simp only [psi]
  field_simp
  ring

/-- Ψ の混合微分: (Ψ_a)_b = iσ′Ψ + iσ(b)Ψ_b。
    種類: 定理（微分の計算）／ 強さ: σ が b で微分可能で σ(b) ≠ 0 の点 ／
    仮定: `HasDerivAt σ σ′ b`、σ(b) ≠ 0 -/
theorem psi_deriv_ab (σ : ℝ → ℝ) (a b σ' : ℝ)
    (hσ : HasDerivAt σ σ' b) (hσ0 : σ b ≠ 0) :
    HasDerivAt (fun y : ℝ => Complex.I * (σ y : ℂ) * psi σ a y)
      (Complex.I * (σ' : ℂ) * psi σ a b
        + Complex.I * (σ b : ℂ)
          * ((Complex.I * (a : ℂ) * (σ' : ℂ) - (σ' : ℂ) / (σ b : ℂ))
            * psi σ a b)) b := by
  have hσc := sigma_complex_deriv σ b σ' hσ
  have h := (hσc.const_mul Complex.I).mul (psi_deriv_b σ a b σ' hσ hσ0)
  exact h.congr_deriv (by ring)

/-- 組立て: 位相 S = aσ(b) の偏微分が Hamilton–Jacobi 方程式をみたし、
    その位相をもつ波動関数 Ψ = e^{iS}/σ(b) の実際の偏微分が
    Wheeler–DeWitt 作用素の式をみたす。
    種類: 組立て定理（関数レベル）／
    強さ: σ が b で微分可能で、関係式二つをみたす点 ／
    仮定: b ≠ 0、c ≠ 0、σ(b) ≠ 0、`HasDerivAt σ σ′ b`、
    σ(b)² = Cb − 4c²(b² + ℓ²)、σ(b)σ′ = (C − 8c²b)/2。
    σ の存在と作用素の順序付けは含めない -/
theorem hj_wkb_wdw_function (σ : ℝ → ℝ) (a b c l C σ' : ℝ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hσ0 : σ b ≠ 0)
    (hσ : HasDerivAt σ σ' b)
    (hs2 : σ b ^ 2 = C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2))
    (hss : σ b * σ' = (C - 8 * c ^ 2 * b) / 2) :
    HasDerivAt (fun x : ℝ => phase σ x b) (σ b) a ∧
    HasDerivAt (fun y : ℝ => phase σ a y) (a * σ') b ∧
    CFT.AlphaCompleteA.Hfun a b (σ b) (a * σ') c l = 0 ∧
    HasDerivAt (fun x : ℝ => psi σ x b)
      (Complex.I * (σ b : ℂ) * psi σ a b) a ∧
    HasDerivAt (fun x : ℝ => Complex.I * (σ b : ℂ) * psi σ x b)
      (-((σ b : ℂ) ^ 2) * psi σ a b) a ∧
    HasDerivAt (fun y : ℝ => psi σ a y)
      ((Complex.I * (a : ℂ) * (σ' : ℂ) - (σ' : ℂ) / (σ b : ℂ))
        * psi σ a b) b ∧
    HasDerivAt (fun y : ℝ => Complex.I * (σ y : ℂ) * psi σ a y)
      (Complex.I * (σ' : ℂ) * psi σ a b
        + Complex.I * (σ b : ℂ)
          * ((Complex.I * (a : ℂ) * (σ' : ℂ) - (σ' : ℂ) / (σ b : ℂ))
            * psi σ a b)) b ∧
    -(1 / (4 * (c : ℂ)))
        * ((a : ℂ) * (-((σ b : ℂ) ^ 2) * psi σ a b)
          - 2 * (b : ℂ)
            * (Complex.I * (σ' : ℂ) * psi σ a b
              + Complex.I * (σ b : ℂ)
                * ((Complex.I * (a : ℂ) * (σ' : ℂ) - (σ' : ℂ) / (σ b : ℂ))
                  * psi σ a b)))
      - (c : ℂ) * (a : ℂ) * ((b : ℂ) ^ 2 - (l : ℂ) ^ 2) * psi σ a b = 0 := by
  have hj := CFT.HjWkb.hj_wkb_wdw_exact a b c l C (σ b) σ' hb hc hσ0 hs2 hss
  obtain ⟨hSa, hSb⟩ := phase_partials σ a b σ' hσ
  exact ⟨hSa, hSb, hj.1, psi_deriv_a σ a b, psi_deriv_aa σ a b,
    psi_deriv_b σ a b σ' hσ hσ0, psi_deriv_ab σ a b σ' hσ hσ0, hj.2⟩

end CFT.HjWkbFunction
