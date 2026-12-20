/-
  首の W モードの無次元質量とスケーリング次元

  首（AdS₂ × S²、S² の半径 ℓ）の W = 0 のまわりでは、Yang–Mills
  方程式の非線形項 W(1 − W²) の傾きは 1 である。線形化した方程式を
  □_{AdS₂}W = m²W と読む同定のもとでは、無次元質量は傾きの符号を
  変えたもの m²ℓ² = −1 になり、AdS₂ の Breitenlohner–Freedman
  限界 −1/4 を下回る。スケーリング次元 Δ の関係 Δ(Δ − 1) = m²ℓ²
  の複素の解は Δ = ½ ± i√3/2 の二つに限られ、実の解はない。
  負のモードの方向のガウス積分 ∫e^{a x²}dx（a ≥ 0）は収束しない。
-/
import CFT.Quantum.NeckDensityPhaseDegreeAssembly
import CFT.Quantum.JTFromReduction

namespace CFT.NeckWModeAssembly

/-- 種類：組立て（傾き・BF 限界・根の特徴付け・負のモードの
    ガウス積分の発散の接続）。
    強さ：無次元質量 m²ℓ² が傾きの符号を変えたものに等しいという
    同定のもとで、m²ℓ² = −1 < −1/4、Δ(Δ − 1) = m²ℓ² の複素の解が
    Δ = ½ ± i√3/2 の二つに限ること、実の指数 α の不存在、
    負のモードのガウス積分の発散までを示す。線形化した
    Yang–Mills 方程式から □_{AdS₂}W = −W/ℓ² を導く段と、
    1 ループ行列式そのものの計算は型には入っていない。
    仮定：μ = m²ℓ²（無次元質量の定義）と
    μ = −(W(1 − W²) の W = 0 での微分)（線形化した方程式を
    AdS₂ の質量の形に読む同定）。 -/
theorem neck_w_mode_mass_dimension (m2 l μ : ℝ)
    (hμ : μ = m2 * l ^ 2)
    (hid : μ = -deriv (fun W : ℝ => W * (1 - W ^ 2)) 0) :
    HasDerivAt (fun W : ℝ => W * (1 - W ^ 2)) 1 0 ∧
    m2 * l ^ 2 = -1 ∧
    m2 * l ^ 2 < -(1 / 4 : ℝ) ∧
    (∀ Δ : ℂ, Δ * (Δ - 1) = ((m2 * l ^ 2 : ℝ) : ℂ) ↔
      Δ = 1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2 ∨
      Δ = 1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) ∧
    (¬ ∃ α : ℝ, α ^ 2 - 1 * α - m2 * l ^ 2 = 0) ∧
    ∀ a : ℝ, 0 ≤ a →
      ¬ MeasureTheory.Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) := by
  obtain ⟨hslope, hbf, hroots, hreal⟩ :=
    CFT.IXAssembly.ix15_neck_mode_dimension_characterization
  have hderiv : deriv (fun W : ℝ => W * (1 - W ^ 2)) 0 = 1 :=
    hslope.deriv
  have hmass : m2 * l ^ 2 = -1 := by
    rw [← hμ, hid, hderiv]
  refine ⟨hslope, hmass, ?_, ?_, ?_,
    fun a ha => CFT.JT.gaussian_negative_mode a ha⟩
  · rw [hmass]; exact hbf
  · intro Δ
    rw [hmass]
    simpa using hroots Δ
  · rw [hmass]; exact hreal

end CFT.NeckWModeAssembly
