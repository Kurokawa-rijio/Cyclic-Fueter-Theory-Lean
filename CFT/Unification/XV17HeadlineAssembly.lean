/-
  熱力学の照合の見出しの連言（G = 1）。

  F(r) = (r − r₊)(r − ℓ²/r₊)/r²、M = (r₊ + ℓ²/r₊)/2、
  S = πr₊²、温度 T = F′(r₊)/(4π) と置く。周期の規則から
  この温度が出ること、S をエントロピーと読む同定、F を計量の
  関数と読む同定は主張の外に置く。地平線での傾き、第一法則
  dM/dr₊ = T·dS/dr₊（M と S の微分の値の等式として）、
  面積則 S = A/4（A = 4πr₊²）、Schwarzschild の場合の
  T = 1/(8πM)、二つの根が一致する極限での T = 0 を一つの
  連言として述べる。
-/
import CFT.Unification.XV17ThermodynamicsAssembly

open Real

namespace CFT.XV17Headline

/-- 種類：組立て定理（熱力学の照合の見出しの連言）。
    強さ：温度は T = F′(r₊)/(4π) と定義して置く。周期の規則
    自体、S のエントロピー同定、F の計量同定は主張の外。
    仮定：r₊ ≠ 0、M ≠ 0。
    結論：F′(r₊) = (r₊ − ℓ²/r₊)/r₊²（微分の値として）、
    dM/dr₊ = (1 − ℓ²/r₊²)/2、dS/dr₊ = 2πr₊、
    dM/dr₊ = T·dS/dr₊、S = (4πr₊²)/4、Schwarzschild の
    温度は 1/(8πM)、極限 ℓ²/r₊ = r₊ では F′(r₊) = 0 かつ
    T = 0 -/
theorem xv17_headline_assembly (rp l M : ℝ) (hrp : rp ≠ 0)
    (hM : M ≠ 0) :
    (HasDerivAt (fun r => (r - rp) * (r - l ^ 2 / rp) / (r * r))
        ((rp - l ^ 2 / rp) / (rp * rp)) rp
      ∧ HasDerivAt (fun x : ℝ => (x + l ^ 2 / x) / 2)
          ((1 - l ^ 2 / rp ^ 2) / 2) rp
      ∧ HasDerivAt (fun x : ℝ => π * x ^ 2) (2 * π * rp) rp
      ∧ (1 - l ^ 2 / rp ^ 2) / 2
          = (((rp - l ^ 2 / rp) / (rp * rp)) / (4 * π)) * (2 * π * rp)
      ∧ π * rp ^ 2 = (4 * π * rp ^ 2) / 4)
    ∧ ((2 * M - 0) / ((2 * M) * (2 * M))) / (4 * π)
        = 1 / (8 * π * M)
    ∧ (l ^ 2 / rp = rp →
        HasDerivAt (fun r => (r - rp) * (r - l ^ 2 / rp) / (r * r))
            0 rp
          ∧ ((rp - l ^ 2 / rp) / (rp * rp)) / (4 * π) = 0) :=
  ⟨CFT.XV17Assembly.xv17_first_law_deriv_assembly rp l hrp,
    CFT.FAM.fam_schw_T M hM,
    fun hext => CFT.XV17Assembly.xv17_extremal_temperature rp l hrp hext⟩

end CFT.XV17Headline
