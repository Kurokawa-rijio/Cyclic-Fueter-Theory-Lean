/-
  巡回 Fueter 係数、四元数の二つの実形、正エネルギー射影の組立て。

  巡回係数行列 C_{ra} = e_{r+a}（e = (1, i, j, k)）の右核は
  γ(−k) = (1, −k, −1, k) の右倍、左核は γ(i) の左倍であり、
  列階数は 3（実数化した階数は 12）である。

  四元数の Euclid 実形 ρ : ℍ → M₂(ℂ) は単射な代数準同型で
  det ρ(q) = |q|² をみたし、単位四元数を SU(2) に写す。
  Lorentz 実形 X = tI + x·σ の行列式は t² − |x|² で、
  det A = 1 の A ∈ SL(2, ℂ) は X ↦ AXA† によりエルミート性と
  行列式を保つ。M₂(ℂ) の二つの実構造 τ₁（四元数）と
  τ₂ = τ₁ ∘ κ（エルミート）の固定点はそれぞれ Euclid 符号と
  Minkowski 符号の行列式を持つ。

  Clifford 関係のもとで Dirac ハミルトニアンは H² = E²
  （E² = m² + p₁² + p₂² + p₃²、質量殻）をみたし、正エネルギー
  射影 P = ½(1 + H/E) は冪等で、相補射影との和は 1 である。
  量子計量は ½tr(∂ᵢP ∂ⱼP) = ½(δᵢⱼ/E² − pᵢpⱼ/E⁴) で、
  Q = (m, p)/E の引き戻し計量の半分に一致する。
-/
import CFT.Foundations.CyclicMatrixKernels
import CFT.Foundations.QuaternionBasics
import CFT.Foundations.RealFormsQuantumMetric
import CFT.Foundations.G1RealStructures

open Matrix Quaternion

namespace CFT.HeadlineAssemblyI234

/-! ### 巡回 Fueter 係数行列の核と階数 -/

/-- 右核の parametrize は一意である: 第 0 成分 γ(−k)₀ = 1 から
    係数は y₀ と回収できる。 -/
theorem right_kernel_unique (y : Fin 4 → ℍ[ℝ]) :
    (∀ r, ∑ a, CFT.FueterC.C r a * y a = 0)
      ↔ ∃! q : ℍ[ℝ], ∀ a, y a = CFT.FueterC.gam (-CFT.FueterC.qk) a * q := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (CFT.FueterC.right_kernel y).mp h
    refine ⟨q, hq, fun q' hq' => ?_⟩
    have e0 := hq 0
    have e0' := hq' 0
    simp only [CFT.FueterC.gam, Matrix.cons_val_zero, one_mul] at e0 e0'
    rw [← e0, ← e0']
  · rintro ⟨q, hq, -⟩
    exact (CFT.FueterC.right_kernel y).mpr ⟨q, hq⟩

/-- 左核の parametrize は一意である: 第 0 成分 γ(i)₀ = 1 から
    係数は x₀ と回収できる。 -/
theorem left_kernel_unique (x : Fin 4 → ℍ[ℝ]) :
    (∀ a, ∑ r, x r * CFT.FueterC.C r a = 0)
      ↔ ∃! q : ℍ[ℝ], ∀ r, x r = q * CFT.FueterC.gam CFT.FueterC.qi r := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (CFT.FueterC.left_kernel x).mp h
    refine ⟨q, hq, fun q' hq' => ?_⟩
    have e0 := hq 0
    have e0' := hq' 0
    simp only [CFT.FueterC.gam, Matrix.cons_val_zero, mul_one] at e0 e0'
    rw [← e0, ← e0']
  · rintro ⟨q, hq, -⟩
    exact (CFT.FueterC.left_kernel x).mpr ⟨q, hq⟩

/-- 巡回 Fueter 係数行列 C の右核・左核の一意な parametrize、
    核ベクトル γ(−k) = (1, −k, −1, k)、列階数 3（列 0, 1, 2 は
    右一次独立で列 3 はその右一次結合）、特異性、実数化した
    階数 12。 -/
theorem i2_cyclic_fueter_kernel_rank :
    (∀ y : Fin 4 → ℍ[ℝ], (∀ r, ∑ a, CFT.FueterC.C r a * y a = 0)
        ↔ ∃! q : ℍ[ℝ], ∀ a, y a = CFT.FueterC.gam (-CFT.FueterC.qk) a * q)
      ∧ (∀ x : Fin 4 → ℍ[ℝ], (∀ a, ∑ r, x r * CFT.FueterC.C r a = 0)
        ↔ ∃! q : ℍ[ℝ], ∀ r, x r = q * CFT.FueterC.gam CFT.FueterC.qi r)
      ∧ (CFT.FueterC.gam (-CFT.FueterC.qk) 0, CFT.FueterC.gam (-CFT.FueterC.qk) 1,
          CFT.FueterC.gam (-CFT.FueterC.qk) 2, CFT.FueterC.gam (-CFT.FueterC.qk) 3)
        = (1, -CFT.FueterC.qk, -1, CFT.FueterC.qk)
      ∧ ((∀ y : Fin 3 → ℍ[ℝ],
            (∀ r, CFT.FueterC.C r 0 * y 0 + CFT.FueterC.C r 1 * y 1
              + CFT.FueterC.C r 2 * y 2 = 0) → y = 0)
          ∧ (∀ r, CFT.FueterC.C r 3
            = CFT.FueterC.C r 0 * CFT.FueterC.qk + CFT.FueterC.C r 1
              - CFT.FueterC.C r 2 * CFT.FueterC.qk))
      ∧ (∃ y : Fin 4 → ℍ[ℝ], y ≠ 0 ∧ ∀ r, ∑ a, CFT.FueterC.C r a * y a = 0)
      ∧ Module.finrank ℝ (LinearMap.range CFT.FueterC.Cmap) = 12 :=
  ⟨right_kernel_unique, left_kernel_unique, CFT.FueterC.gam_mk,
    CFT.FueterC.rank_three, CFT.FueterC.singular,
    CFT.FueterC.real_rank_twelve⟩

/-! ### 四元数の二つの実形 -/

/-- ρ は加法を保つ。 -/
theorem rho_add (p q : ℍ[ℝ]) :
    CFT.AlphaI.rho (p + q) = CFT.AlphaI.rho p + CFT.AlphaI.rho q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CFT.AlphaI.rho, Matrix.add_apply, Quaternion.add_re, Quaternion.add_imI,
      Quaternion.add_imJ, Quaternion.add_imK] <;> push_cast <;> ring

/-- ρ は減法を保つ。 -/
theorem rho_sub (p q : ℍ[ℝ]) :
    CFT.AlphaI.rho (p - q) = CFT.AlphaI.rho p - CFT.AlphaI.rho q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CFT.AlphaI.rho, Matrix.sub_apply, Quaternion.sub_re, Quaternion.sub_imI,
      Quaternion.sub_imJ, Quaternion.sub_imK] <;> push_cast <;> ring

/-- ρ は単射である: ρ(p) = ρ(q) なら ρ(p − q) = 0 となり p = q。 -/
theorem rho_injective' : Function.Injective CFT.AlphaI.rho := by
  intro p q h
  have h0 : CFT.AlphaI.rho (p - q) = 0 := by rw [rho_sub, h, sub_self]
  exact sub_eq_zero.mp (CFT.AlphaCompleteB.rho_injective (p - q) h0)

/-- Euclid 実形 ρ : ℍ → M₂(ℂ) は加法・積・単位を保つ単射で
    det ρ(q) = |q|²、単位四元数は SU(2)（ρρ† = 1、det = 1）に
    写り、単位四元数の積も行列式 1 である。Lorentz 実形
    X = tI + x·σ の行列式は t² − |x|² で、SL(2, ℂ) の作用
    X ↦ AXA† はエルミート性と行列式を保つ。二つの実構造
    τ₁・τ₂ = τ₁ ∘ κ は対合で、τ₂ は共役転置そのもの、
    ρ の像は τ₁ で固定され、τ₁ 固定点は Euclid 符号
    det = Σxᵢ² ≥ 0、τ₂ 固定点は Minkowski 符号
    det = x₀² − |y|² の形を持つ。 -/
theorem i3_rho_su2_lorentz_real_structures :
    (∀ p q : ℍ[ℝ], CFT.AlphaI.rho (p + q)
        = CFT.AlphaI.rho p + CFT.AlphaI.rho q)
      ∧ (∀ p q : ℍ[ℝ], CFT.AlphaI.rho (p * q)
        = CFT.AlphaI.rho p * CFT.AlphaI.rho q)
      ∧ CFT.AlphaI.rho 1 = 1
      ∧ Function.Injective CFT.AlphaI.rho
      ∧ (∀ q : ℍ[ℝ], (CFT.AlphaI.rho q).det
        = ((Quaternion.normSq q : ℝ) : ℂ))
      ∧ (∀ q : ℍ[ℝ], Quaternion.normSq q = 1 →
          CFT.AlphaI.rho q * (CFT.AlphaI.rho q).conjTranspose = 1
            ∧ (CFT.AlphaI.rho q).det = 1)
      ∧ (∀ p q : ℍ[ℝ], Quaternion.normSq p = 1 → Quaternion.normSq q = 1 →
          (CFT.AlphaI.rho (p * q)).det = 1
            ∧ CFT.AlphaI.rho (p * q) = CFT.AlphaI.rho p * CFT.AlphaI.rho q)
      ∧ (∀ t x y z : ℝ,
          (!![(t : ℂ) + z, (x : ℂ) - y * Complex.I;
              (x : ℂ) + y * Complex.I, (t : ℂ) - z] :
            Matrix (Fin 2) (Fin 2) ℂ).det
            = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ))
      ∧ (∀ A X : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 →
          X.conjTranspose = X →
          (A * X * A.conjTranspose).conjTranspose = A * X * A.conjTranspose
            ∧ (A * X * A.conjTranspose).det = X.det)
      ∧ (∀ q : ℍ[ℝ], CFT.G1.tau1 (CFT.AlphaI.rho q) = CFT.AlphaI.rho q)
      ∧ (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
          CFT.G1.tau2 A = Matrix.conjTranspose A)
      ∧ (∀ A : Matrix (Fin 2) (Fin 2) ℂ, CFT.G1.tau1 (CFT.G1.tau1 A) = A)
      ∧ (∀ A : Matrix (Fin 2) (Fin 2) ℂ, CFT.G1.tau2 (CFT.G1.tau2 A) = A)
      ∧ (∀ A : Matrix (Fin 2) (Fin 2) ℂ, CFT.G1.tau1 A = A →
          ∃ x0 x1 x2 x3 : ℝ, A = CFT.RootDuality.M x0 x1 x2 x3
            ∧ A.det = ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ)
            ∧ 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
      ∧ (∀ A : Matrix (Fin 2) (Fin 2) ℂ, CFT.G1.tau2 A = A →
          ∃ x0 y1 y2 y3 : ℝ,
            A = CFT.RootDuality.M x0 (-Complex.I * y1) (-Complex.I * y2)
                (-Complex.I * y3)
              ∧ A.det = ((x0 ^ 2 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2 : ℝ) : ℂ)) := by
  refine ⟨rho_add, CFT.AlphaI.rho_mul, CFT.AlphaCompleteB.rho_one,
    rho_injective', CFT.AlphaI.det_rho, CFT.AlphaCompleteB.rho_SU2, ?_,
    CFT.AlphaI.det_lorentz, CFT.AlphaCompleteB.lorentz_action,
    CFT.G1.g1_tau1_rho, CFT.G1.g1_tau2_eq_conjTranspose,
    CFT.G1.g1_tau1_involutive, CFT.G1.g1_tau2_involutive, ?_,
    CFT.G1.g1_tau2_fixed_lorentz⟩
  · intro p q hp hq
    refine ⟨?_, CFT.AlphaI.rho_mul p q⟩
    rw [CFT.AlphaI.rho_mul, Matrix.det_mul, CFT.AlphaI.det_rho,
      CFT.AlphaI.det_rho, hp, hq]
    norm_num
  · intro A hA
    obtain ⟨y0, y1, y2, y3, hA'⟩ := CFT.G1.g1_tau1_fixed_exists A hA
    refine ⟨y0, y1, y2, y3, hA', ?_, ?_⟩
    · rw [hA', CFT.RootDuality.det_M]
      push_cast
      ring
    · positivity

/-! ### 正エネルギー射影と量子計量 -/

/-- 正エネルギー射影と相補射影の和は 1 である。 -/
theorem proj_add_compl {A : Type*} [Ring A] [Algebra ℝ A] (H : A) (E : ℝ) :
    (1 / 2 : ℝ) • (1 + E⁻¹ • H) + (1 / 2 : ℝ) • (1 - E⁻¹ • H) = 1 := by
  rw [← smul_add]
  have h : (1 + E⁻¹ • H) + (1 - E⁻¹ • H) = (2 : ℝ) • (1 : A) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- Clifford 関係（β² = αᵢ² = 1、相異なる生成子は反可換）のもとで
    H = mβ + Σ pᵢαᵢ は H² = (m² + |p|²)·1 をみたし、質量殻
    E² = m² + |p|²（E ≠ 0）のもとで H² = E²·1、正エネルギー射影
    P = ½(1 + H/E) は冪等で相補射影との和は 1 である。
    具体的な Dirac 行列では、(m² + |p|²)/E² = 1 のもとで量子計量
    ½tr(∂ᵢP ∂ⱼP) = ½(δᵢⱼ/E² − pᵢpⱼ/E⁴) であり、これは
    Q = (m, p)/E の引き戻し計量 Σ_μ ∂ᵢQ_μ ∂ⱼQ_μ の半分に一致する。
    ∂ᵢP・∂ᵢQ は連鎖律の形で与えられた微分である。 -/
theorem i4_dirac_projector_quantum_metric :
    (∀ {A : Type*} [Ring A] [Algebra ℝ A] (β a1 a2 a3 : A)
        (m p1 p2 p3 E : ℝ),
        β * β = 1 → a1 * a1 = 1 → a2 * a2 = 1 → a3 * a3 = 1 →
        a1 * β = -(β * a1) → a2 * β = -(β * a2) → a3 * β = -(β * a3) →
        a2 * a1 = -(a1 * a2) → a3 * a1 = -(a1 * a3) → a3 * a2 = -(a2 * a3) →
        E ≠ 0 → E ^ 2 = m ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 →
        (m • β + p1 • a1 + p2 • a2 + p3 • a3)
            * (m • β + p1 • a1 + p2 • a2 + p3 • a3)
          = (m ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2) • (1 : A)
        ∧ (m • β + p1 • a1 + p2 • a2 + p3 • a3)
            * (m • β + p1 • a1 + p2 • a2 + p3 • a3)
          = (E ^ 2) • (1 : A)
        ∧ ((1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3)))
            * ((1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3)))
          = (1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3))
        ∧ (1 / 2 : ℝ) • (1 + E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3))
            + (1 / 2 : ℝ) • (1 - E⁻¹ • (m • β + p1 • a1 + p2 • a2 + p3 • a3))
          = 1)
      ∧ (∀ (m iE : ℂ) (p : Fin 3 → ℂ),
          (m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * iE ^ 2 = 1 →
          ∀ i j : Fin 3,
            (1 / 2) * Matrix.trace
                (CFT.AlphaCompleteB.dP m iE p i * CFT.AlphaCompleteB.dP m iE p j)
              = (1 / 2) * ((if i = j then iE ^ 2 else 0) - p i * p j * iE ^ 4)
            ∧ (1 / 2) * Matrix.trace
                (CFT.AlphaCompleteB.dP m iE p i * CFT.AlphaCompleteB.dP m iE p j)
              = (1 / 2) * ∑ μ, CFT.AlphaCompleteB.dQ m iE p i μ
                  * CFT.AlphaCompleteB.dQ m iE p j μ) := by
  constructor
  · intro A _ _ β a1 a2 a3 m p1 p2 p3 E hb h1 h2 h3 hb1 hb2 hb3 h12 h13 h23
      hE hE2
    have hsq := CFT.AlphaI.dirac_sq β a1 a2 a3 m p1 p2 p3 hb h1 h2 h3 hb1 hb2
      hb3 h12 h13 h23
    have hsqE : (m • β + p1 • a1 + p2 • a2 + p3 • a3)
        * (m • β + p1 • a1 + p2 • a2 + p3 • a3) = (E ^ 2) • (1 : A) := by
      rw [hsq, ← hE2]
    exact ⟨hsq, hsqE, CFT.AlphaI.proj_idem _ E hE hsqE, proj_add_compl _ E⟩
  · intro m iE p hiE i j
    refine ⟨CFT.AlphaCompleteB.quantum_metric m iE p hiE i j, ?_⟩
    rw [CFT.AlphaCompleteB.quantum_metric m iE p hiE i j,
      CFT.AlphaCompleteB.pullback_metric m iE p hiE i j]

end CFT.HeadlineAssemblyI234
