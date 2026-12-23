/-
  磁荷の量子化、S³ 上の一様な Yang–Mills 場、't Hooft 分解の組立て

  遷移関数の巻き数と磁荷の同定 `N = 2q` のもとで、遷移関数の
  一価性は磁荷の半整数性・Chern 数・接続の差・曲率の形と同値
  である。一様な場 `A = λ·(Maurer–Cartan)` が Yang–Mills
  方程式を満たすのは `λ = 0, 1/2, 1` のときに限る。単位の
  方向場 `n` については、't Hooft テンソルが U(1) の場と
  モノポールの項の和に分解し、`D_μ n = 0` のもとで接続も
  `n` の方向の部分と `−n × ∂_μ n` の部分に分解する。
-/
import CFT.Unification.MagneticWindingAssembly
import CFT.Unification.THooftTensor

open Real

namespace CFT.VII1Assembly

/-- 種類：組立て定理（磁荷の量子化・一様な YM 場・'t Hooft 分解の連言）。
    強さ：接続は北・南の座標表示、一様な場は左不変枠での表示、
    方向場は単位条件 `n·n = 1` を満たす随伴表現の元として述べる
    範囲まで。束の大域的な構成、方向場の出どころの同定、
    't Hooft テンソルのゲージ不変性は含めない。
    仮定：巻き数と磁荷の同定 `N = 2 * q`、単位条件
    `CFT.Thooft.dot n n = 1`。
    結論：遷移関数の一価性と量子化された磁荷・Chern 数・接続の
    差・曲率の同値、一様な場の解の分類 `λ = 0, 1/2, 1`、
    't Hooft テンソルの分解、共変定数な方向場のもとでの接続の
    分解がすべて成り立つ。 -/
theorem magnetic_ym_thooft_assembly {R : Type*} [CommRing R] [Algebra ℚ R]
    (q N lam : ℝ) (hident : N = 2 * q)
    (d : Fin 4 → Derivation ℚ R R) (g : R)
    (A : Fin 4 → Fin 3 → R) (n : Fin 3 → R)
    (hn : CFT.Thooft.dot n n = 1) :
    ((∀ φ : ℝ, Complex.exp (Complex.I * N * (φ + 2 * π))
        = Complex.exp (Complex.I * N * φ))
      ↔ ∃ k : ℤ, q = k / 2 ∧ N = k
          ∧ (1 / (2 * π))
              * ((2 * π) * ∫ θ in (0 : ℝ)..π, (2 * q) / 2 * sin θ) = k
          ∧ (∀ θ : ℝ, CFT.Bundle.aN N θ - CFT.Bundle.aS N θ = k)
          ∧ (∀ θ : ℝ, HasDerivAt (CFT.Bundle.aN N)
              ((k : ℝ) / 2 * sin θ) θ)
          ∧ (∀ θ : ℝ, HasDerivAt (CFT.Bundle.aS N)
              ((k : ℝ) / 2 * sin θ) θ))
    ∧ ((∀ b, CFT.Bundle.YM lam b = 0)
        ↔ lam = 0 ∨ lam = 1 / 2 ∨ lam = 1)
    ∧ (∀ μ ν : Fin 4,
        g * CFT.Thooft.dot n (CFT.Thooft.Fcurv d g A μ ν)
          - CFT.Thooft.dot n
              (CFT.Thooft.cross (CFT.Thooft.Dcov d g A μ n)
                (CFT.Thooft.Dcov d g A ν n))
          = g * (d μ (CFT.Thooft.dot n (A ν))
              - d ν (CFT.Thooft.dot n (A μ)))
            - CFT.Thooft.dot n
                (CFT.Thooft.cross (fun j => d μ (n j))
                  (fun j => d ν (n j))))
    ∧ (∀ μ : Fin 4, (∀ i, CFT.Thooft.Dcov d g A μ n i = 0) →
        ∀ i, g * A μ i
          = g * CFT.Thooft.dot (A μ) n * n i
            - CFT.Thooft.cross n (fun j => d μ (n j)) i) :=
  ⟨CFT.MagneticWinding.magnetic_charge_from_winding q N hident,
    CFT.Bundle.ym_roots lam,
    fun μ ν => CFT.Thooft.thooft_identity d g A n hn μ ν,
    fun μ hD i => CFT.Thooft.connection_decomp d g A n hn μ hD i⟩

end CFT.VII1Assembly
