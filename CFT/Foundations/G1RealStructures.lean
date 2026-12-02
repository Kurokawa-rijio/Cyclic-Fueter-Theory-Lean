/-
  G1（命題帳 G 土台）: M₂(ℂ) = ℍ_ℂ と二つの実構造 τ₁・τ₂ = τ₁∘κ（2026-11-24）

  命題帳 G1:「M₂(ℂ) = ℍ_ℂ と二つの実構造 τ₁（四元数）・τ₂ = τ₁∘κ（エルミート）を
  公理に置き、時空と量子状態、ユークリッドとローレンツの実条件を同時に導く」。
  QG3 で τ₂ = τ₁∘κ（κ = 四元数の共役）が実条件の本体だと分かったので、
  G1 はその形で書く（命題帳 G の節の背景文）。

  物理の入力（足場から）:
  * `CFT.RootDuality.M z₀ z₁ z₂ z₃ = !![z₀ + Iz₃, Iz₁ + z₂; Iz₁ − z₂, z₀ − Iz₃]`
    （SphereHyperboloidDuality）: det M(z) = z₀² + z₁² + z₂² + z₃²。
    実の切り口は SU(2)（量子のスピン、S³）、虚の切り口は Hermite 行列で
    det = x₀² − |y|²（Minkowski）。
  * `CFT.AlphaI.rho : ℍ[ℝ] → M₂(ℂ)`（QuaternionBasics）: Euclid 実形の埋め込み。

  定義（このファイル）: J = !![0, 1; −1, 0] として
  * κ (kappa): 四元数共役の ℂ 線形延長。成分では随伴行列（adjugate）
    κ(A) = !![A₁₁, −A₀₁; −A₁₀, A₀₀] = J Aᵀ J⁻¹。M(z) 座標では
    κ(M(z₀,z₁,z₂,z₃)) = M(z₀, −z₁, −z₂, −z₃)（空間成分の符号反転）。
  * τ₁ (tau1): 四元数実構造 τ₁(A) = J (成分wise共役 A) J⁻¹、成分では
    τ₁(A) = !![conj A₁₁, −conj A₁₀; −conj A₀₁, conj A₀₀]。
    M(z) 座標では τ₁(M(z)) = M(conj z₀, …, conj z₃)（ただの成分共役）。
  * τ₂ (tau2): τ₂ := τ₁ ∘ κ（QG3 の形そのまま）。

  主結果:
  * τ₂(A) = Aᴴ（共役転置）for 全ての A（`g1_tau2_eq_conjTranspose`）。
    すなわち QG3 の τ₂ = τ₁∘κ はエルミート共役そのものである。
  * τ₁ の固定点 ⟺ 四元数形 !![a, b; −conj b, conj a] ⟺ 実パラメータで
    M(x₀,x₁,x₂,x₃)（ユークリッド実形、det = Σxᵢ² ≥ 0、S³ = SU(2) の側）。
    とくに rho(q) は τ₁ 固定（`g1_tau1_rho`）。
  * τ₂ の固定点 ⟺ Hermite 行列 ⟺ 虚の切り口の形
    M(x₀, −iy₁, −iy₂, −iy₃) で det = x₀² − |y|²（ローレンツ実形／時空の側、
    det = 1 の正の部分が質量殻 H³）。
  * κ・τ₁・τ₂ はすべて対合。κ と τ₂ は積の順序を反転し、τ₁ は積を保つ
    （反線形の代数自己同型）。det は κ で不変、τᵢ で共役される。

  sympy による照合（2×2 複素行列の記号計算、成分と共役を独立記号として）:
  κ の対合性・det κ = det・κ(AB) = κ(B)κ(A)、τ₁(AB) = τ₁(A)τ₁(B)、
  τ₁(M(z)) = M(conj z)、κ(M(z)) = M(z₀,−z₁,−z₂,−z₃)、
  τ₂(M(z)) = M(z)ᴴ および一般の A で τ₂(A) = Matrix.conjTranspose A、固定点の成分条件。

  正直な残り:
  * 「時空と量子状態を同時に導く」の物理側の帰結（内積・Born 則・時間の出現）は
    G1 の代数部分ではなく Q4/Q5・QG4/QG5 の担当。ここでは実条件の代数
    （二つの実形とその固定点・符号）までを閉じた。
  * Wick 回転による二つの実形の接続は足場 `wick_path` に既存。本ファイルでは
    引用に留め、τ の言葉での再定式化（τ_t の族）はしていない。
  * rho と M の埋め込みの違い（成分の置換）越しの κ と ℍ[ℝ] の star の
    完全な対応表は未作成。tau1(rho q) = rho q のみ示した。
-/
import CFT.Foundations.SphereHyperboloidDuality
import CFT.Foundations.QuaternionBasics

open Complex Quaternion

namespace CFT.G1

/-- 四元数共役 κ の ℂ 線形延長: 随伴行列 !![A₁₁, −A₀₁; −A₁₀, A₀₀] -/
def kappa (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

/-- 四元数実構造 τ₁(A) = !![conj A₁₁, −conj A₁₀; −conj A₀₁, conj A₀₀] -/
def tau1 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (A 1 1), -star (A 1 0); -star (A 0 1), star (A 0 0)]

/-- エルミート実構造 τ₂ := τ₁ ∘ κ（QG3 の形） -/
def tau2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tau1 (kappa A)

/-! ### κ の性質 -/

/-- κ は M(z) 座標で空間成分の符号を反転する（四元数共役） -/
theorem g1_kappa_M (z0 z1 z2 z3 : ℂ) :
    kappa (CFT.RootDuality.M z0 z1 z2 z3)
      = CFT.RootDuality.M z0 (-z1) (-z2) (-z3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappa, CFT.RootDuality.M] <;> ring

/-- κ は対合 -/
theorem g1_kappa_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    kappa (kappa A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappa]

/-- κ は加法と ℂ スカラー倍を保つ（ℂ 線形） -/
theorem g1_kappa_add_smul (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    kappa (A + B) = kappa A + kappa B ∧ kappa (c • A) = c • kappa A := by
  constructor <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [kappa] <;> ring

/-- κ は積の順序を反転する: κ(AB) = κ(B)κ(A) -/
theorem g1_kappa_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kappa (A * B) = kappa B * kappa A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappa, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- κ は単位行列を保つ -/
theorem g1_kappa_one : kappa (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappa]

/-- det は κ で不変 -/
theorem g1_det_kappa (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (kappa A).det = A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [kappa]
  ring

/-! ### τ₁ の性質 -/

/-- τ₁ は M(z) 座標で成分共役そのもの -/
theorem g1_tau1_M (z0 z1 z2 z3 : ℂ) :
    tau1 (CFT.RootDuality.M z0 z1 z2 z3)
      = CFT.RootDuality.M (star z0) (star z1) (star z2) (star z3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau1, CFT.RootDuality.M, Complex.star_def, map_sub, map_add, map_mul,
      Complex.conj_I] <;> ring

/-- τ₁ は対合 -/
theorem g1_tau1_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tau1 (tau1 A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tau1]

/-- τ₁ は積を保つ（反線形の代数自己同型） -/
theorem g1_tau1_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tau1 (A * B) = tau1 A * tau1 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau1, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul] <;> ring

/-- τ₁ は反線形: τ₁(c•A) = conj(c) • τ₁(A)、τ₁(A + B) = τ₁A + τ₁B -/
theorem g1_tau1_add_smul (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    tau1 (A + B) = tau1 A + tau1 B ∧ tau1 (c • A) = star c • tau1 A := by
  constructor <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [tau1, star_add, star_mul] <;> ring

/-- det は τ₁ で共役される -/
theorem g1_det_tau1 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (tau1 A).det = star A.det := by
  simp [tau1, Matrix.det_fin_two, star_sub, star_mul] <;> ring

/-- Euclid 実形の埋め込み rho(q) は τ₁ で固定される -/
theorem g1_tau1_rho (q : ℍ[ℝ]) : tau1 (CFT.AlphaI.rho q) = CFT.AlphaI.rho q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau1, CFT.AlphaI.rho, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_add, map_sub, map_mul] <;> ring

/-! ### τ₂ = τ₁∘κ は共役転置 -/

/-- 【G1 主定理】τ₂ = τ₁∘κ は共役転置（エルミート共役）そのもの -/
theorem g1_tau2_eq_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tau2 A = Matrix.conjTranspose A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau2, tau1, kappa, Matrix.conjTranspose_apply]

/-- τ₂ は対合 -/
theorem g1_tau2_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tau2 (tau2 A) = A := by
  rw [g1_tau2_eq_conjTranspose, g1_tau2_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- τ₂ は積の順序を反転する: τ₂(AB) = τ₂(B)τ₂(A) -/
theorem g1_tau2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tau2 (A * B) = tau2 B * tau2 A := by
  rw [g1_tau2_eq_conjTranspose, g1_tau2_eq_conjTranspose, g1_tau2_eq_conjTranspose,
    Matrix.conjTranspose_mul]

/-- κ は τ₁ と τ₂ から戻せる: κ = τ₁∘τ₂ -/
theorem g1_kappa_eq_tau1_tau2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    kappa A = tau1 (tau2 A) := by
  have h : tau1 (tau2 A) = tau1 (tau1 (kappa A)) := rfl
  rw [h, g1_tau1_involutive]

/-- det は τ₂ で共役される -/
theorem g1_det_tau2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (tau2 A).det = star A.det := by
  rw [g1_tau2_eq_conjTranspose, Matrix.det_conjTranspose]

/-! ### τ₁ の固定点 = ユークリッド実形（四元数） -/

/-- τ₁ 固定の成分条件 -/
theorem g1_tau1_fixed_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tau1 A = A ↔ A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) := by
  constructor
  · intro h
    have h00 : star (A 1 1) = A 0 0 := by
      have t := congrFun (congrFun h 0) 0
      simpa [tau1] using t
    have h10 : -star (A 0 1) = A 1 0 := by
      have t := congrFun (congrFun h 1) 0
      simpa [tau1] using t
    exact ⟨by rw [← h00]; simp [star_star], h10.symm⟩
  · rintro ⟨h1, h2⟩
    have s1 : star (A 1 1) = A 0 0 := by
      have t := congrArg star h1
      simpa using t
    have s2 : -star (A 1 0) = A 0 1 := by
      have t : star (A 1 0) = -A 0 1 := by
        rw [h2]
        simp [star_neg, star_star]
      rw [t, neg_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tau1, s1, s2, h1, h2]

/-- τ₁ 固定点は実パラメータの M(x)（四元数）の形に書ける -/
theorem g1_tau1_fixed_exists (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : tau1 A = A) :
    ∃ x0 x1 x2 x3 : ℝ, A = CFT.RootDuality.M x0 x1 x2 x3 := by
  obtain ⟨h1, h2⟩ := (g1_tau1_fixed_iff A).mp hA
  have e1 : (A 1 1).re = (A 0 0).re := by
    have e := congrArg Complex.re h1
    simpa [Complex.star_def, Complex.conj_re] using e
  have e2 : (A 1 1).im = -(A 0 0).im := by
    have e := congrArg Complex.im h1
    simpa [Complex.star_def, Complex.conj_im] using e
  have e3 : (A 1 0).re = -(A 0 1).re := by
    have e := congrArg Complex.re h2
    simpa [Complex.star_def, Complex.conj_re] using e
  have e4 : (A 1 0).im = (A 0 1).im := by
    have e := congrArg Complex.im h2
    simpa [Complex.star_def, Complex.conj_im] using e
  refine ⟨(A 0 0).re, (A 0 1).im, (A 0 1).re, (A 0 0).im, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CFT.RootDuality.M, Complex.ext_iff] <;> first | exact ⟨by linarith, by linarith⟩ | linarith

/-- 実パラメータの M(x) は τ₁ 固定（S³ = SU(2) の切り口） -/
theorem g1_tau1_M_real (x0 x1 x2 x3 : ℝ) :
    tau1 (CFT.RootDuality.M x0 x1 x2 x3) = CFT.RootDuality.M x0 x1 x2 x3 := by
  rw [g1_tau1_M]
  simp

/-- τ₁ 固定点の行列式はユークリッド符号: det = Σxᵢ² ≥ 0 -/
theorem g1_tau1_fixed_det (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : tau1 A = A) :
    ∃ x0 x1 x2 x3 : ℝ, A.det = ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ)
      ∧ 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  obtain ⟨x0, x1, x2, x3, hx⟩ := g1_tau1_fixed_exists A hA
  refine ⟨x0, x1, x2, x3, ?_, by positivity⟩
  rw [hx, CFT.RootDuality.det_M]
  push_cast
  ring

/-! ### τ₂ の固定点 = ローレンツ実形（エルミート行列） -/

/-- τ₂ 固定 ⟺ Hermite（Aᴴ = A） -/
theorem g1_tau2_fixed_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tau2 A = A ↔ Matrix.conjTranspose A = A := by
  rw [g1_tau2_eq_conjTranspose]

/-- τ₂ 固定点は虚の切り口 M(x₀, −iy₁, −iy₂, −iy₃) の形で、det は Minkowski 符号 -/
theorem g1_tau2_fixed_lorentz (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : tau2 A = A) :
    ∃ x0 y1 y2 y3 : ℝ, A = CFT.RootDuality.M x0 (-Complex.I * y1) (-Complex.I * y2)
        (-Complex.I * y3)
      ∧ A.det = ((x0 ^ 2 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2 : ℝ) : ℂ) := by
  have hH : Matrix.conjTranspose A = A := (g1_tau2_fixed_iff A).mp hA
  have h00 : star (A 0 0) = A 0 0 := by
    have h := congrFun (congrFun hH 0) 0
    simpa [Matrix.conjTranspose_apply] using h
  have h11 : star (A 1 1) = A 1 1 := by
    have h := congrFun (congrFun hH 1) 1
    simpa [Matrix.conjTranspose_apply] using h
  have h10 : star (A 0 1) = A 1 0 := by
    have h := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using h
  have him00 : (A 0 0).im = 0 := by
    have e := congrArg Complex.im h00
    simp [Complex.star_def, Complex.conj_im] at e
    linarith
  have him11 : (A 1 1).im = 0 := by
    have e := congrArg Complex.im h11
    simp [Complex.star_def, Complex.conj_im] at e
    linarith
  have hre10 : (A 1 0).re = (A 0 1).re := by
    have e := congrArg Complex.re h10
    simp [Complex.star_def, Complex.conj_re] at e
    linarith
  have him10 : (A 1 0).im = -(A 0 1).im := by
    have e := congrArg Complex.im h10
    simp [Complex.star_def, Complex.conj_im] at e
    linarith
  have hform : A = CFT.RootDuality.M ((((A 0 0).re + (A 1 1).re) / 2 : ℝ) : ℂ)
      (-Complex.I * (A 0 1).re) (-Complex.I * ((-(A 0 1).im : ℝ) : ℂ))
      (-Complex.I * ((((A 0 0).re - (A 1 1).re) / 2 : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CFT.RootDuality.M, Complex.ext_iff] <;> first | exact ⟨by linarith, by linarith⟩ | linarith
  refine ⟨((A 0 0).re + (A 1 1).re) / 2, (A 0 1).re, -(A 0 1).im,
    ((A 0 0).re - (A 1 1).re) / 2, hform, ?_⟩
  conv_lhs => rw [hform]
  exact (CFT.RootDuality.imag_slice_hermitian _ _ _ _).2

end CFT.G1
