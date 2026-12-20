/-
  熱力学の照合の組立て（G = 1）。

  地平線での傾き（`fam_hawking_slope`）と代数形の第一法則
  （`fam_first_law`）を、M(r₊) と S(r₊) = πr₊² の微分そのもの、
  面積則 S = A/4（A = 4πr₊²）、極限での温度 0、F の因数分解へ
  つなぐ。温度は T = F′(r₊)/(4π) と定義して置く。周期の規則から
  この温度が出ること、S をエントロピーと読む同定、F を計量の関数と
  読む同定は主張の外に置く。
-/
import CFT.Unification.CanonicalQuantumFamousAssembly

open Real

namespace CFT.XV17Assembly

/-- 種類：小命題（F の因数分解）。
    強さ：M = (r₊ + ℓ²/r₊)/2 のとき、F = 1 − 2M/r + ℓ²/r² が
    (r − r₊)(r − ℓ²/r₊)/r² に等しいという点ごとの代数。もう一方の
    根が ℓ²/r₊ であることは M の形として組み込まれている。
    仮定：r ≠ 0、r₊ ≠ 0。
    結論：1 − 2M/r + ℓ²/r² = (r − r₊)(r − ℓ²/r₊)/r² -/
theorem xv17_F_factorization (r rp l : ℝ) (hr : r ≠ 0) (hrp : rp ≠ 0) :
    1 - 2 * ((rp + l ^ 2 / rp) / 2) / r + l ^ 2 / r ^ 2
      = (r - rp) * (r - l ^ 2 / rp) / (r * r) := by
  field_simp <;> ring

/-- 種類：小命題（質量の微分）。
    強さ：M(r₊) = (r₊ + ℓ²/r₊)/2 の r₊ についての微分の値が
    (1 − ℓ²/r₊²)/2 であること。第一法則の左辺を代数の式ではなく
    微分の値として与える。
    仮定：r₊ ≠ 0。
    結論：M は r₊ で微分可能で微分の値は (1 − ℓ²/r₊²)/2 -/
theorem xv17_mass_hasDerivAt (rp l : ℝ) (hrp : rp ≠ 0) :
    HasDerivAt (fun x : ℝ => (x + l ^ 2 / x) / 2)
      ((1 - l ^ 2 / rp ^ 2) / 2) rp := by
  have h := ((hasDerivAt_id' rp).add
    ((hasDerivAt_const rp (l ^ 2)).div (hasDerivAt_id' rp) hrp)).div_const 2
  convert h using 1
  field_simp <;> ring

/-- 種類：小命題（面積則の量の微分）。
    強さ：S(r₊) = πr₊² の r₊ についての微分の値が 2πr₊ であること。
    S をエントロピーと読む同定は主張の外。
    仮定：なし。
    結論：S は r₊ で微分可能で微分の値は 2πr₊ -/
theorem xv17_entropy_hasDerivAt (rp : ℝ) :
    HasDerivAt (fun x : ℝ => π * x ^ 2) (2 * π * rp) rp := by
  have h := ((hasDerivAt_id' rp).pow 2).const_mul π
  convert h using 1
  ring

/-- 種類：組立て定理（傾きから第一法則と面積則へ）。
    強さ：温度は T = F′(r₊)/(4π) と定義して置く。周期の規則から
    この温度が出ること、S = πr₊² をエントロピーと読む同定は主張の
    外。第一法則は M と S の微分の値の等式 dM/dr₊ = T·dS/dr₊ の形で
    述べ、S = A/4（A = 4πr₊²）を併せる。
    仮定：r₊ ≠ 0。F(r) = (r − r₊)(r − ℓ²/r₊)/r²、
    M = (r₊ + ℓ²/r₊)/2、S = πr₊²。
    結論：F′(r₊) = (r₊ − ℓ²/r₊)/r₊²（微分の値として）、
    dM/dr₊ = (1 − ℓ²/r₊²)/2、dS/dr₊ = 2πr₊、
    dM/dr₊ = T·dS/dr₊、かつ S = (4πr₊²)/4 -/
theorem xv17_first_law_deriv_assembly (rp l : ℝ) (hrp : rp ≠ 0) :
    HasDerivAt (fun r => (r - rp) * (r - l ^ 2 / rp) / (r * r))
        ((rp - l ^ 2 / rp) / (rp * rp)) rp
    ∧ HasDerivAt (fun x : ℝ => (x + l ^ 2 / x) / 2)
        ((1 - l ^ 2 / rp ^ 2) / 2) rp
    ∧ HasDerivAt (fun x : ℝ => π * x ^ 2) (2 * π * rp) rp
    ∧ (1 - l ^ 2 / rp ^ 2) / 2
        = (((rp - l ^ 2 / rp) / (rp * rp)) / (4 * π)) * (2 * π * rp)
    ∧ π * rp ^ 2 = (4 * π * rp ^ 2) / 4 :=
  ⟨CFT.FAM.fam_hawking_slope rp (l ^ 2 / rp) hrp,
    xv17_mass_hasDerivAt rp l hrp,
    xv17_entropy_hasDerivAt rp,
    CFT.FAM.fam_first_law rp l hrp,
    by ring⟩

/-- 種類：組立て定理（極限では温度 0）。
    強さ：温度は T = F′(r₊)/(4π) と定義して置く。二つの根が一致する
    こと（ℓ²/r₊ = r₊）を仮定として明示し、傾きが消えて T = 0 に
    なることまでを述べる。根の一致を首の同定と読むことは主張の外。
    仮定：r₊ ≠ 0、ℓ²/r₊ = r₊。F(r) = (r − r₊)(r − ℓ²/r₊)/r²。
    結論：F′(r₊) = 0（微分の値として）、かつ T = 0 -/
theorem xv17_extremal_temperature (rp l : ℝ) (hrp : rp ≠ 0)
    (hext : l ^ 2 / rp = rp) :
    HasDerivAt (fun r => (r - rp) * (r - l ^ 2 / rp) / (r * r)) 0 rp
    ∧ ((rp - l ^ 2 / rp) / (rp * rp)) / (4 * π) = 0 := by
  have hslope := CFT.FAM.fam_hawking_slope rp (l ^ 2 / rp) hrp
  rw [hext] at hslope ⊢
  refine ⟨?_, by simp⟩
  convert hslope using 1
  simp

/-- 種類：組立て定理（Schwarzschild の第一法則）。
    強さ：ℓ = 0、r₊ = 2M の場合に、温度 T = 1/(8πM) と
    dS/dr₊ = 2πr₊ = 4πM から dM/dr₊ = 1/2 = T·dS/dr₊ が出ること。
    温度の規則自体は主張の外。
    仮定：M ≠ 0。
    結論：(1 : ℝ)/2 = (1/(8πM))·(4πM) -/
theorem xv17_schwarzschild_first_law (M : ℝ) (hM : M ≠ 0) :
    (1 : ℝ) / 2 = (1 / (8 * π * M)) * (4 * π * M) := by
  have hp := Real.pi_ne_zero
  field_simp <;> ring

end CFT.XV17Assembly
