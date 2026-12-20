/-
  磁荷の量子化と Chern 数の組立て

  単極子の電荷を q、遷移関数の巻き数を N = 2q とする。遷移関数
  e^{iNφ} が一価であることは N ∈ ℤ と同値であり、そのとき
  q は半整数で、曲率の積分で与えられる Chern 数 c₁ = 2q は
  その整数に等しい。
-/
import CFT.Unification.MonopoleBundleChern

open Real

namespace CFT.MagneticChargeAssembly

/-- 種類：組立て定理（Dirac 量子化と Chern 数の合成）。
    強さ：接続は北・南の座標表示 a_N = q(1 − cos θ)dφ、
    a_S = −q(1 + cos θ)dφ の形を前提とし、Chern 数は
    (1/2π)∫₀^{2π}∫₀^π q sin θ dθdφ の座標積分で表す。
    束の大域的な構成そのものは主張に含めない。
    仮定：なし（q は任意の実数）。
    結論：遷移関数 e^{i(2q)φ} の一価性は、ある整数 n について
    q = n/2 かつ c₁ = n であることと同値。 -/
theorem magnetic_charge_quantization (q : ℝ) :
    Complex.exp (Complex.I * (2 * q) * (2 * π)) = 1 ↔
      ∃ n : ℤ, q = n / 2 ∧
        (1 / (2 * π)) * ((2 * π) * ∫ θ in (0 : ℝ)..π, (2 * q) / 2 * sin θ) = n := by
  constructor
  · intro h
    have h' : Complex.exp (Complex.I * ((2 * q : ℝ) : ℂ) * (2 * π)) = 1 := by
      push_cast
      exact h
    obtain ⟨n, hn⟩ := (CFT.Bundle.dirac_quantization (2 * q)).1 h'
    refine ⟨n, by linarith, ?_⟩
    rw [CFT.Bundle.chern_eq_two_q]
    exact hn
  · rintro ⟨n, hq, -⟩
    have h' : Complex.exp (Complex.I * ((2 * q : ℝ) : ℂ) * (2 * π)) = 1 :=
      (CFT.Bundle.dirac_quantization (2 * q)).2
        ⟨n, by rw [hq]; push_cast; ring⟩
    push_cast at h'
    exact h'

end CFT.MagneticChargeAssembly
