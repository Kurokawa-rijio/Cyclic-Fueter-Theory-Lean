/-
  アトラクターの有効ポテンシャル、Hawking–Page 型の自由エネルギーと
  温度、高階補正を受けた極限の質量関数についての初等的な核

  * 有効ポテンシャル `V(x) = p²/x + q²x`（`x > 0`）は
    `V(x) − 2pq = (p − qx)²/x` と平方完成され、大域最小値は
    `x = p/q` での `2pq` で、最小点は一意である。微分は
    `V′(x) = q² − p²/x²` で、その符号は `x` と `p/q` の大小で
    決まる。二階微分は `2p²/x³ > 0`（`p ≠ 0`）であり、`V` は
    `x > 0` で狭義凸である。電場による有効質量のずれ `−y²` は
    0 以下で、BF 限界を下回る状態を保つ。`E·B` に比例する量
    `c·pq/r⁴` の符号は `c·pq` の符号に一致する。
  * 自由エネルギーの差 `F(r) = (r/4G)(1 − r²/L²)` の微分は
    `F′(r) = (1 − 3r²/L²)/(4G)` で、臨界点は `r = L/√3` のみで
    あり、そこが `r ≥ 0` での大域最大点、最大値は `L/(6√3 G)`
    である。符号の三分類（`r < L` で正、`r = L` で零、`r > L`
    で負）と転移温度 `T(L) = 1/(πL)` を合わせると相の入れ替わり
    が述べられる。温度 `T(r) = (1 + 3r²/L²)/(4πr)` の微分は
    `(3r² − L²)/(4πr²L²)` で、符号は `r` と `L/√3` の大小で
    決まる。
  * 補正を受けた質量関数 `M(r) = (r/2)(1 + p²/r² − k/r⁶)` に
    ついて、極限の二条件は `M` の臨界点の条件と同値であり、
    臨界点の条件は `p² = r² + 5k/r⁴` である。臨界点での
    二階微分は `(r⁶ − 10k)/r⁷` であり、極値の型は補正係数
    `k` の符号だけでは決まらない。`k ≤ 0` なら臨界点は
    `r > 0` 全体での狭義大域最小点であり、`r⁶ > 10k` なら
    局所最小点、`r⁶ < 10k` なら局所最大点である。`k > 0`
    かつ `4k < r⁶` の範囲でも両方の型が現れる。補正による
    質量のずれは `−k/(2r⁵)` で、`k > 0` かつ `4k < r⁶` では
    極限の質量は電荷より軽く `M/p < 1` で、首の半径も細くなる。

  有効ポテンシャル、自由エネルギー、温度、計量関数の表示そのものの
  導出、補正係数の符号から `k` の符号を読む同定、`E·B` の係数と
  アノマリーの式、電場によるずれの公式は、ここでは入力として残る。
  それらは各定理の仮定と結論の型に明示される範囲でのみ扱う。
-/
import CFT.Quantum.XISignEqualityClassification
import CFT.Unification.DyonHiggsQuantizationAssembly
import CFT.Unification.SelfDualPhaseClassification

open Real Set Filter
open scoped Topology

namespace CFT.AttractorHawkingPageCore

/-- 分母が正のとき、商が負であることは分子が負であることと同値である。 -/
theorem div_neg_iff_of_pos_den {a b : ℝ} (hb : 0 < b) : a / b < 0 ↔ a < 0 := by
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h, hb⟩

/-! ### 臨界点の一般論 -/

/-- 種類：一般の推論段（Fermat の定理）。
    強さ：局所極値で微分可能なら微分は零であることまで示す。
    逆は一般には成り立たない。微分が零であることは臨界点の
    定義であり、極値であることとは別の主張である。
    仮定：`f` は `x` で局所極値を取り、`f′` を微分係数とする。
    結論：`f′ = 0`。 -/
theorem localExtr_deriv_eq_zero {f : ℝ → ℝ} {f' x : ℝ}
    (hextr : IsLocalExtr f x) (hderiv : HasDerivAt f f' x) : f' = 0 :=
  hextr.hasDerivAt_eq_zero hderiv

/-! ### dyon の首の有効ポテンシャル -/

/-- 有効ポテンシャル `V(x) = p²/x + q²x`（`x = e^{2φ} > 0`）。 -/
noncomputable def veff (p q x : ℝ) : ℝ := p ^ 2 / x + q ^ 2 * x

/-- 種類：推論段（平方完成の恒等式）。
    強さ：有効ポテンシャルの表示を入力とする代数的な主張。
    表示の導出は型に含めない。
    仮定：`x ≠ 0`。
    結論：`V(x) − 2pq = (p − qx)²/x`。 -/
theorem veff_sub_min_identity (p q x : ℝ) (hx : x ≠ 0) :
    veff p q x - 2 * p * q = (p - q * x) ^ 2 / x := by
  simp only [veff]
  field_simp
  ring

/-- 種類：推論段（大域最小値と等号条件）。
    強さ：有効ポテンシャルの表示を入力とする主張。`p` の符号は
    問わない。等号条件には `q ≠ 0` が要る。
    仮定：`x > 0`（等号条件では `q ≠ 0`）。
    結論：`2pq ≤ V(x)` であり、`q ≠ 0` なら等号は `x = p/q`
    のときに限る。 -/
theorem veff_ge_and_eq_iff (p q x : ℝ) (hx : 0 < x) :
    2 * p * q ≤ veff p q x ∧
      (q ≠ 0 → (veff p q x = 2 * p * q ↔ x = p / q)) := by
  have hid := veff_sub_min_identity p q x hx.ne'
  have hnn : 0 ≤ (p - q * x) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
  refine ⟨by linarith, fun hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (p - q * x) ^ 2 / x = 0 := by linarith
    have h1 : (p - q * x) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hx.ne'
    have h2 : p - q * x = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
    rw [eq_div_iff hq]
    linear_combination -h2
  · have h2 : p - q * x = 0 := by
      rw [h]
      field_simp
    have h0 : (p - q * x) ^ 2 / x = 0 := by rw [h2]; simp
    linarith

/-- 種類：組立て（アトラクター点での値と最小点の一意性）。
    強さ：有効ポテンシャルの表示を入力とする主張。
    仮定：`p > 0`、`q > 0`。
    結論：`V(p/q) = 2pq` であり、`x > 0` のすべての `x` で
    `V(p/q) ≤ V(x)`、`x ≠ p/q` なら狭義に小さい。すなわち
    大域最小点は `x = p/q` のみである。 -/
theorem veff_attractor_unique_min (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    veff p q (p / q) = 2 * p * q ∧
      ∀ x : ℝ, 0 < x → veff p q (p / q) ≤ veff p q x ∧
        (x ≠ p / q → veff p q (p / q) < veff p q x) := by
  have hval : veff p q (p / q) = 2 * p * q := by
    simp only [veff]
    field_simp
    ring
  refine ⟨hval, fun x hx => ?_⟩
  obtain ⟨hge, heq⟩ := veff_ge_and_eq_iff p q x hx
  refine ⟨by rw [hval]; exact hge, fun hne => ?_⟩
  rw [hval]
  rcases hge.lt_or_eq with h | h
  · exact h
  · exact absurd ((heq hq.ne').mp h.symm) hne

/-- 種類：推論段（有効ポテンシャルの微分）。
    強さ：表示を入力とする微分の計算。
    仮定：`x ≠ 0`。
    結論：`V′(x) = q² − p²/x²`。 -/
theorem veff_hasDerivAt (p q x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (veff p q) (q ^ 2 - p ^ 2 / x ^ 2) x := by
  have heq : veff p q = fun x => p ^ 2 * x⁻¹ + q ^ 2 * x := by
    funext y
    simp [veff, div_eq_mul_inv]
  rw [heq]
  have h := ((hasDerivAt_inv hx).const_mul (p ^ 2)).add
    ((hasDerivAt_id' x).const_mul (q ^ 2))
  convert h using 1
  field_simp
  ring

/-- 種類：推論段（臨界点の一意性）。
    強さ：微分の表示を入力とする主張。臨界点は微分が零になる点
    として述べる。
    仮定：`p > 0`、`q > 0`、`x > 0`。
    結論：`V′(x) = 0` は `x = p/q` と同値である。 -/
theorem veff_deriv_eq_zero_iff (p q x : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    q ^ 2 - p ^ 2 / x ^ 2 = 0 ↔ x = p / q := by
  have hfact : q ^ 2 - p ^ 2 / x ^ 2
      = (q * x - p) * (q * x + p) / x ^ 2 := by
    field_simp
    ring
  constructor
  · intro h
    rw [hfact] at h
    have hnum : (q * x - p) * (q * x + p) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hx.ne')
    rcases mul_eq_zero.mp hnum with h1 | h1
    · rw [eq_div_iff hq.ne']
      linear_combination (sub_eq_zero.mp h1)
    · have : 0 < q * x + p := by positivity
      linarith [h1]
  · intro h
    rw [h]
    field_simp

/-- 種類：推論段（微分の符号の三分類）。
    強さ：微分の表示を入力とする主張。
    仮定：`p > 0`、`q > 0`、`x > 0`。
    結論：`V′(x) < 0`、`V′(x) = 0`、`V′(x) > 0` はそれぞれ
    `x < p/q`、`x = p/q`、`x > p/q` と同値である。 -/
theorem veff_deriv_sign (p q x : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    (q ^ 2 - p ^ 2 / x ^ 2 < 0 ↔ x < p / q) ∧
    (q ^ 2 - p ^ 2 / x ^ 2 = 0 ↔ x = p / q) ∧
    (0 < q ^ 2 - p ^ 2 / x ^ 2 ↔ p / q < x) := by
  have hfact : q ^ 2 - p ^ 2 / x ^ 2
      = (q * x - p) * (q * x + p) / x ^ 2 := by
    field_simp
    ring
  have hden : (0 : ℝ) < x ^ 2 := pow_pos hx 2
  have hsum : (0 : ℝ) < q * x + p := by positivity
  have hlt : q * x - p < 0 ↔ x < p / q := by
    constructor
    · intro h
      rw [lt_div_iff₀ hq]
      linarith
    · intro h
      rw [lt_div_iff₀ hq] at h
      linarith
  have hgt : 0 < q * x - p ↔ p / q < x := by
    constructor
    · intro h
      rw [div_lt_iff₀ hq]
      linarith
    · intro h
      rw [div_lt_iff₀ hq] at h
      linarith
  refine ⟨⟨fun h => hlt.mp ?_, fun h => ?_⟩,
    veff_deriv_eq_zero_iff p q x hp hq hx,
    ⟨fun h => hgt.mp ?_, fun h => ?_⟩⟩
  · rw [hfact] at h
    have hnum : (q * x - p) * (q * x + p) < 0 :=
      (div_neg_iff_of_pos_den hden).mp h
    by_contra hcon
    push_neg at hcon
    have := mul_nonneg hcon hsum.le
    linarith
  · rw [hfact]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (hlt.mpr h) hsum) hden
  · rw [hfact] at h
    have hnum : 0 < (q * x - p) * (q * x + p) :=
      (div_pos_iff_of_pos_right hden).mp h
    by_contra hcon
    push_neg at hcon
    have := mul_nonpos_of_nonpos_of_nonneg hcon hsum.le
    linarith
  · rw [hfact]
    exact div_pos (mul_pos (hgt.mpr h) hsum) hden

/-- 種類：推論段（差の因数分解）。
    強さ：表示を入力とする代数的な主張。
    仮定：`x ≠ 0`、`y ≠ 0`。
    結論：`V(y) − V(x) = (y − x)(q² − p²/(xy))`。 -/
theorem veff_sub_factor (p q x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    veff p q y - veff p q x = (y - x) * (q ^ 2 - p ^ 2 / (x * y)) := by
  simp only [veff]
  field_simp
  ring

/-- 種類：推論段（両枝の狭義単調性）。
    強さ：差の因数分解からの帰結。表示の導出は型に含めない。
    仮定：`p > 0`、`q > 0`。
    結論：`V` は `0 < x ≤ p/q` で狭義単調減少、
    `x ≥ p/q` で狭義単調増加である。 -/
theorem veff_strictAntiOn_strictMonoOn (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) :
    StrictAntiOn (veff p q) (Ioc 0 (p / q)) ∧
      StrictMonoOn (veff p q) (Ici (p / q)) := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨hx0, hxpq⟩ := hx
    obtain ⟨hy0, hypq⟩ := hy
    have hqy : q * y ≤ p := by
      rw [le_div_iff₀ hq] at hypq
      linarith [hypq]
    have hqx : q * x < p := by
      have : q * x < q * y := mul_lt_mul_of_pos_left hxy hq
      linarith
    have hkey : q ^ 2 * (x * y) < p ^ 2 := by
      have h1 : (q * x) * (q * y) < p * (q * y) :=
        mul_lt_mul_of_pos_right hqx (by positivity)
      have h2 : p * (q * y) ≤ p * p :=
        mul_le_mul_of_nonneg_left hqy hp.le
      nlinarith
    have hsign : q ^ 2 - p ^ 2 / (x * y) < 0 := by
      rw [sub_neg, lt_div_iff₀ (by positivity : (0 : ℝ) < x * y)]
      nlinarith [hkey]
    have hdiff := veff_sub_factor p q x y hx0.ne' hy0.ne'
    have : veff p q y - veff p q x < 0 := by
      rw [hdiff]
      exact mul_neg_of_pos_of_neg (by linarith) hsign
    linarith
  · intro x hx y hy hxy
    have hxpq : p / q ≤ x := hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxpq
    have hy0 : 0 < y := lt_trans hx0 hxy
    have hqx : p ≤ q * x := by
      rw [div_le_iff₀ hq] at hxpq
      linarith [hxpq]
    have hqy : p < q * y := by
      have : q * x < q * y := mul_lt_mul_of_pos_left hxy hq
      linarith
    have hkey : p ^ 2 < q ^ 2 * (x * y) := by
      have h1 : p * p ≤ (q * x) * p :=
        mul_le_mul_of_nonneg_right hqx hp.le
      have h2 : (q * x) * p < (q * x) * (q * y) :=
        mul_lt_mul_of_pos_left hqy (by positivity)
      nlinarith
    have hsign : 0 < q ^ 2 - p ^ 2 / (x * y) := by
      rw [sub_pos, div_lt_iff₀ (by positivity : (0 : ℝ) < x * y)]
      nlinarith [hkey]
    have hdiff := veff_sub_factor p q x y hx0.ne' hy0.ne'
    have : 0 < veff p q y - veff p q x := by
      rw [hdiff]
      exact mul_pos (by linarith) hsign
    linarith

/-- 種類：推論段（二階微分とその符号）。
    強さ：微分の表示を入力とする主張。
    仮定：`x > 0`（符号の結論では `p ≠ 0`）。
    結論：`V′` の微分は `2p²/x³` であり、`p ≠ 0` なら正である。
    最小点は非退化である。 -/
theorem veff_second_hasDerivAt (p q x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x => q ^ 2 - p ^ 2 / x ^ 2) (2 * p ^ 2 / x ^ 3) x ∧
      (p ≠ 0 → 0 < 2 * p ^ 2 / x ^ 3) := by
  have heq : (fun x => q ^ 2 - p ^ 2 / x ^ 2)
      = fun x => q ^ 2 - p ^ 2 * (x ^ 2)⁻¹ := by
    funext y
    rw [div_eq_mul_inv]
  refine ⟨?_, fun hp => by positivity⟩
  rw [heq]
  have h := (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).const_mul
    (p ^ 2)).const_sub (q ^ 2)
  convert h using 1
  field_simp
  ring

/-- 種類：推論段（狭義凸性）。
    強さ：表示を入力とする主張。線形の項 `q²x` は凸性の不等式に
    等号で寄与し、狭義性は `p²/x` の項から来る。
    仮定：`p ≠ 0`。
    結論：`V` は `x > 0` の範囲で狭義凸である。 -/
theorem veff_strictConvexOn (p q : ℝ) (hp : p ≠ 0) :
    StrictConvexOn ℝ (Ioi 0) (veff p q) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hmid : 0 < a * x + (1 - a) * y := by positivity
  have hid : a * veff p q x + (1 - a) * veff p q y
        - veff p q (a * x + (1 - a) * y)
      = p ^ 2 * (a * (1 - a) * (x - y) ^ 2 / (x * y * (a * x + (1 - a) * y))) := by
    simp only [veff]
    field_simp
    ring
  have hpos : 0 < p ^ 2 * (a * (1 - a) * (x - y) ^ 2
      / (x * y * (a * x + (1 - a) * y))) := by
    apply mul_pos (by positivity)
    apply div_pos _ (by positivity)
    apply mul_pos (mul_pos ha hb)
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  simp only [smul_eq_mul]
  linarith [hid ▸ hpos]

/-- 種類：推論段（電場による有効質量のずれの符号）。
    強さ：ずれが `−y²` の形であることを入力とする主張。
    ずれの公式そのものの導出は型に含めない。
    仮定：なし（BF 限界の結論では元の値が `−1/4` 未満）。
    結論：ずれた値は元の値以下で、等号は `y = 0` のときに限る。
    元の値が BF 限界 `−1/4` を下回れば、ずれた後も下回る。
    とくに `−1 − y² < −1/4` で、その差は `3/4` 以上である。 -/
theorem electric_shift_sign (m0 y : ℝ) :
    m0 - y ^ 2 ≤ m0 ∧ (m0 - y ^ 2 = m0 ↔ y = 0) ∧
      (m0 < -1 / 4 → m0 - y ^ 2 < -1 / 4) ∧
      (-1 : ℝ) - y ^ 2 < -1 / 4 ∧
      3 / 4 ≤ (-1 / 4 : ℝ) - ((-1 : ℝ) - y ^ 2) := by
  refine ⟨by nlinarith [sq_nonneg y], ⟨fun h => ?_, fun h => by simp [h]⟩,
    fun h => by nlinarith [sq_nonneg y],
    by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  have : y ^ 2 = 0 := by linarith
  exact (pow_eq_zero_iff two_ne_zero).mp this

/-- 種類：推論段（`E·B` に比例する量の符号の分類）。
    強さ：`E·B` が係数 `c` を介して `pq/r⁴` に比例することを
    入力とする主張。係数の同定とアノマリーの式は型に含めない。
    仮定：`r ≠ 0`。
    結論：`c·pq/r⁴` の正・零・負はそれぞれ `c·pq` の正・零・負
    と同値である。とくに `c ≠ 0`、`p ≠ 0`、`q ≠ 0` なら
    アノマリーの源は消えない。 -/
theorem eb_sign_classification (c p q r : ℝ) (hr : r ≠ 0) :
    (0 < c * (p * q / r ^ 4) ↔ 0 < c * (p * q)) ∧
    (c * (p * q / r ^ 4) = 0 ↔ c * (p * q) = 0) ∧
    (c * (p * q / r ^ 4) < 0 ↔ c * (p * q) < 0) := by
  have hden : (0 : ℝ) < r ^ 4 := by positivity
  have heq : c * (p * q / r ^ 4) = (c * (p * q)) / r ^ 4 := by ring
  rw [heq]
  exact ⟨div_pos_iff_of_pos_right hden,
    ⟨fun h => (div_eq_zero_iff.mp h).resolve_right hden.ne',
      fun h => by rw [h]; simp⟩,
    div_neg_iff_of_pos_den hden⟩

/-- 種類：組立て（dyon の首のアトラクターと不安定性の持続）。
    強さ：有効ポテンシャルの表示 `p²/x + q²x`、`E·B` が係数
    `c ≠ 0` を介して `pq/r⁴` に比例すること、電場による有効質量
    のずれが `−1` から `−1 − y²` へのずれであることを入力とする。
    ディラトンの方程式からの有効ポテンシャルの導出、係数の同定と
    アノマリーの式、ずれの公式の導出は型に含めない。
    仮定：`p > 0`、`q > 0`、`r ≠ 0`、`c ≠ 0`。
    結論：大域最小点は `x = p/q` のみで最小値は `2pq`、`V` は
    狭義凸、微分の符号は `x` と `p/q` の大小で決まり、
    `c·pq/r⁴ ≠ 0`、ずれた有効質量は BF 限界を `3/4` 以上
    下回る。 -/
theorem xi5_attractor_headline (p q r c y : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : r ≠ 0) (hc : c ≠ 0) :
    veff p q (p / q) = 2 * p * q ∧
    (∀ x : ℝ, 0 < x → veff p q (p / q) ≤ veff p q x ∧
      (x ≠ p / q → veff p q (p / q) < veff p q x)) ∧
    StrictConvexOn ℝ (Ioi 0) (veff p q) ∧
    (∀ x : ℝ, 0 < x →
      (q ^ 2 - p ^ 2 / x ^ 2 < 0 ↔ x < p / q) ∧
      (q ^ 2 - p ^ 2 / x ^ 2 = 0 ↔ x = p / q) ∧
      (0 < q ^ 2 - p ^ 2 / x ^ 2 ↔ p / q < x)) ∧
    c * (p * q / r ^ 4) ≠ 0 ∧
    (-1 : ℝ) - y ^ 2 < -1 / 4 ∧
    3 / 4 ≤ (-1 / 4 : ℝ) - ((-1 : ℝ) - y ^ 2) := by
  obtain ⟨hval, hmin⟩ := veff_attractor_unique_min p q hp hq
  obtain ⟨-, -, -, hbf, hgap⟩ := electric_shift_sign (-1) y
  refine ⟨hval, hmin, veff_strictConvexOn p q hp.ne',
    fun x hx => veff_deriv_sign p q x hp hq hx, ?_, hbf, hgap⟩
  exact mul_ne_zero hc (CFT.OC.oc_EB p q r hp.ne' hq.ne' hr)

/-! ### Hawking–Page 型の自由エネルギーと温度 -/

/-- 自由エネルギーの差 `F(r) = (r/4G)(1 − r²/L²)`。 -/
noncomputable def hpFreeEnergy (L G r : ℝ) : ℝ := r / (4 * G) * (1 - r ^ 2 / L ^ 2)

/-- 温度 `T(r) = (1 + 3r²/L²)/(4πr)`。 -/
noncomputable def hpTemperature (L r : ℝ) : ℝ := (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)

/-- 種類：推論段（自由エネルギーの微分）。
    強さ：`F` の式を入力とする微分の計算。式の導出は型に含めない。
    仮定：`L ≠ 0`、`G ≠ 0`。
    結論：`F′(r) = (1 − 3r²/L²)/(4G)`。 -/
theorem hpFreeEnergy_hasDerivAt (L G r : ℝ) (hL : L ≠ 0) (hG : G ≠ 0) :
    HasDerivAt (hpFreeEnergy L G) ((1 - 3 * r ^ 2 / L ^ 2) / (4 * G)) r := by
  have heq : hpFreeEnergy L G = fun r => r / (4 * G) - r ^ 3 / (4 * G * L ^ 2) := by
    funext s
    simp only [hpFreeEnergy]
    field_simp
    ring
  rw [heq]
  have h := ((hasDerivAt_id' r).div_const (4 * G)).sub
    ((hasDerivAt_pow 3 r).div_const (4 * G * L ^ 2))
  convert h using 1
  field_simp [hL, hG]
  left
  ring

/-- 種類：推論段（自由エネルギーの微分の符号の三分類）。
    強さ：`F` の式を入力とする主張。
    仮定：`r > 0`、`L > 0`、`G > 0`。
    結論：`F′(r)` の正・零・負はそれぞれ `r < L/√3`、`r = L/√3`、
    `r > L/√3` と同値である。臨界点は `r = L/√3` のみである。 -/
theorem hpFreeEnergy_deriv_sign (L G r : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G) :
    (0 < (1 - 3 * r ^ 2 / L ^ 2) / (4 * G) ↔ r < L / Real.sqrt 3) ∧
    ((1 - 3 * r ^ 2 / L ^ 2) / (4 * G) = 0 ↔ r = L / Real.sqrt 3) ∧
    ((1 - 3 * r ^ 2 / L ^ 2) / (4 * G) < 0 ↔ L / Real.sqrt 3 < r) := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : 0 < L / Real.sqrt 3 := by positivity
  have hasq : (L / Real.sqrt 3) ^ 2 = L ^ 2 / 3 := by
    rw [div_pow, hs2]
  have hsign : (1 - 3 * r ^ 2 / L ^ 2) / (4 * G)
      = (L ^ 2 - 3 * r ^ 2) / (4 * G * L ^ 2) := by
    field_simp [hL.ne', hG.ne']
    left
    ring
  have hden : (0 : ℝ) < 4 * G * L ^ 2 := by positivity
  have hlt : r < L / Real.sqrt 3 ↔ 3 * r ^ 2 < L ^ 2 := by
    constructor
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < L / Real.sqrt 3 + r by positivity),
        hasq]
    · intro h
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_nonneg (sub_nonneg.mpr hcon)
        (show (0 : ℝ) ≤ r + L / Real.sqrt 3 by positivity), hasq]
  have hgt : L / Real.sqrt 3 < r ↔ L ^ 2 < 3 * r ^ 2 := by
    constructor
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < r + L / Real.sqrt 3 by positivity),
        hasq]
    · intro h
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_nonneg (sub_nonneg.mpr hcon)
        (show (0 : ℝ) ≤ L / Real.sqrt 3 + r by positivity), hasq]
  rw [hsign]
  refine ⟨⟨fun h => hlt.mpr ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => hgt.mpr ?_, fun h => ?_⟩⟩
  · have := (div_pos_iff_of_pos_right hden).mp h
    linarith
  · exact div_pos (by linarith [hlt.mp h]) hden
  · have hnum : L ^ 2 - 3 * r ^ 2 = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hden.ne'
    have hsq : r ^ 2 = (L / Real.sqrt 3) ^ 2 := by
      rw [hasq]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact h1
    · linarith
  · have hnum : L ^ 2 - 3 * r ^ 2 = 0 := by
      rw [h, hasq]
      ring
    rw [hnum]
    simp
  · have := (div_neg_iff_of_pos_den hden).mp h
    linarith
  · exact div_neg_of_neg_of_pos (by linarith [hgt.mp h]) hden

/-- 種類：推論段（自由エネルギーの差の因数分解と両枝の単調性）。
    強さ：`F` の式を入力とする主張。
    仮定：`L > 0`、`G > 0`。
    結論：`F(y) − F(x) = (y − x)(1 − (x² + xy + y²)/L²)/(4G)`
    であり、`F` は `0 ≤ r < L/√3` の範囲で狭義単調増加、
    `r > L/√3` の範囲で狭義単調減少である。 -/
theorem hpFreeEnergy_sub_factor_and_branches (L G : ℝ)
    (hL : 0 < L) (hG : 0 < G) :
    (∀ x y : ℝ, hpFreeEnergy L G y - hpFreeEnergy L G x
      = (y - x) * (1 - (x ^ 2 + x * y + y ^ 2) / L ^ 2) / (4 * G)) ∧
    StrictMonoOn (hpFreeEnergy L G) (Ico 0 (L / Real.sqrt 3)) ∧
    StrictAntiOn (hpFreeEnergy L G) (Ioi (L / Real.sqrt 3)) := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hasq : (L / Real.sqrt 3) ^ 2 = L ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hfactor : ∀ x y : ℝ, hpFreeEnergy L G y - hpFreeEnergy L G x
      = (y - x) * (1 - (x ^ 2 + x * y + y ^ 2) / L ^ 2) / (4 * G) := by
    intro x y
    simp only [hpFreeEnergy]
    field_simp
    ring
  refine ⟨hfactor, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨hx0, -⟩ := hx
    obtain ⟨hy0, hya⟩ := hy
    have hsum : x ^ 2 + x * y + y ^ 2 < L ^ 2 := by
      have h1 : x ^ 2 < y ^ 2 := by nlinarith
      have h2 : x * y < y ^ 2 := by nlinarith
      have h3 : y ^ 2 < L ^ 2 / 3 := by
        nlinarith [mul_pos (sub_pos.mpr hya)
          (show (0 : ℝ) < L / Real.sqrt 3 + y by positivity), hasq]
      nlinarith
    have hsign : 0 < 1 - (x ^ 2 + x * y + y ^ 2) / L ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < L ^ 2)]
      exact hsum
    have hdiff : 0 < hpFreeEnergy L G y - hpFreeEnergy L G x := by
      rw [hfactor x y]
      exact div_pos (mul_pos (by linarith) hsign) (by positivity)
    linarith
  · intro x hx y hy hxy
    have hxa : L / Real.sqrt 3 < x := hx
    have hx0 : 0 < x := lt_trans (by positivity) hxa
    have hsum : L ^ 2 < x ^ 2 + x * y + y ^ 2 := by
      have h1 : x ^ 2 < x * y := by nlinarith
      have h2 : x ^ 2 < y ^ 2 := by nlinarith
      have h3 : L ^ 2 / 3 < x ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hxa)
          (show (0 : ℝ) < x + L / Real.sqrt 3 by positivity), hasq]
      nlinarith
    have hsign : 1 - (x ^ 2 + x * y + y ^ 2) / L ^ 2 < 0 := by
      rw [sub_neg, one_lt_div (by positivity : (0 : ℝ) < L ^ 2)]
      exact hsum
    have hdiff : hpFreeEnergy L G y - hpFreeEnergy L G x < 0 := by
      rw [hfactor x y]
      have : (y - x) * (1 - (x ^ 2 + x * y + y ^ 2) / L ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hsign
      exact div_neg_of_neg_of_pos this (by positivity)
    linarith

/-- 種類：推論段（自由エネルギーの大域最大値）。
    強さ：`F` の式を入力とする主張。恒等式
    `F(a) − F(r) = (r − a)²(r + 2a)/(4GL²)`（ただし `3a² = L²`）
    から従う。
    仮定：`L > 0`、`G > 0`。
    結論：`r ≥ 0` のすべての `r` で `F(r) ≤ F(L/√3)` であり、
    等号は `r = L/√3` のときに限る。最大値は `L/(6√3 G)`。 -/
theorem hpFreeEnergy_global_max (L G : ℝ) (hL : 0 < L) (hG : 0 < G) :
    (∀ r : ℝ, 0 ≤ r → hpFreeEnergy L G r ≤ hpFreeEnergy L G (L / Real.sqrt 3) ∧
      (hpFreeEnergy L G r = hpFreeEnergy L G (L / Real.sqrt 3)
        ↔ r = L / Real.sqrt 3)) ∧
    hpFreeEnergy L G (L / Real.sqrt 3) = L / (6 * Real.sqrt 3 * G) := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := L / Real.sqrt 3 with ha_def
  have ha : 0 < a := by positivity
  have ha2 : 3 * a ^ 2 = L ^ 2 := by
    rw [ha_def, div_pow, hs2]
    field_simp
  have hid : ∀ r : ℝ, hpFreeEnergy L G a - hpFreeEnergy L G r
      = (r - a) ^ 2 * (r + 2 * a) / (4 * G * L ^ 2) := by
    intro r
    have hrem : hpFreeEnergy L G a - hpFreeEnergy L G r
        - (r - a) ^ 2 * (r + 2 * a) / (4 * G * L ^ 2)
        = (3 * a ^ 2 - L ^ 2) * (r - a) / (4 * G * L ^ 2) := by
      simp only [hpFreeEnergy]
      field_simp
      ring
    have hzero : (3 * a ^ 2 - L ^ 2) * (r - a) / (4 * G * L ^ 2) = 0 := by
      rw [ha2]
      simp
    linarith [hrem ▸ hzero]
  refine ⟨fun r hr => ?_, ?_⟩
  · have hnn : 0 ≤ (r - a) ^ 2 * (r + 2 * a) / (4 * G * L ^ 2) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (sq_nonneg _) (by linarith)
    refine ⟨by have := hid r; linarith, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
    have h0 : (r - a) ^ 2 * (r + 2 * a) / (4 * G * L ^ 2) = 0 := by
      rw [← hid r, h, sub_self]
    have hnum : (r - a) ^ 2 * (r + 2 * a) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    rcases mul_eq_zero.mp hnum with h1 | h1
    · have : r - a = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
      linarith
    · linarith
  · simp only [hpFreeEnergy, ha_def]
    field_simp
    ring_nf

/-- 種類：推論段（自由エネルギーの二階微分とその符号）。
    強さ：`F` の式を入力とする主張。
    仮定：`L ≠ 0`、`G ≠ 0`（符号の結論では `r > 0`、`G > 0`）。
    結論：`F′` の微分は `−3r/(2GL²)` であり、`r > 0`、`G > 0`
    では負である。`F` は正の半径の範囲で凹である。 -/
theorem hpFreeEnergy_second_hasDerivAt (L G r : ℝ)
    (hL : L ≠ 0) (hG : G ≠ 0) :
    HasDerivAt (fun r => (1 - 3 * r ^ 2 / L ^ 2) / (4 * G))
        (-3 * r / (2 * G * L ^ 2)) r ∧
      (0 < r → 0 < G → -3 * r / (2 * G * L ^ 2) < 0) := by
  have heq : (fun r => (1 - 3 * r ^ 2 / L ^ 2) / (4 * G))
      = fun r => 1 / (4 * G) - (3 / (4 * G * L ^ 2)) * r ^ 2 := by
    funext s
    field_simp [hL, hG]
    left
    ring
  refine ⟨?_, fun hr hG' => by
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith⟩
  rw [heq]
  have h := ((hasDerivAt_pow 2 r).const_mul (3 / (4 * G * L ^ 2))).const_sub
    (1 / (4 * G))
  convert h using 1
  field_simp
  ring

/-- 種類：推論段（温度の微分とその符号）。
    強さ：温度の式を入力とする主張。式の導出は型に含めない。
    仮定：`r > 0`、`L > 0`。
    結論：`T′(r) = (3r² − L²)/(4πr²L²)` であり、その正・零・負は
    それぞれ `r > L/√3`、`r = L/√3`、`r < L/√3` と同値である。
    温度の最小点は自由エネルギーの最大点と同じ半径にある。 -/
theorem hpTemperature_hasDerivAt_and_sign (L r : ℝ)
    (hr : 0 < r) (hL : 0 < L) :
    HasDerivAt (hpTemperature L) ((3 * r ^ 2 - L ^ 2) / (4 * π * r ^ 2 * L ^ 2)) r ∧
    (0 < (3 * r ^ 2 - L ^ 2) / (4 * π * r ^ 2 * L ^ 2) ↔ L / Real.sqrt 3 < r) ∧
    ((3 * r ^ 2 - L ^ 2) / (4 * π * r ^ 2 * L ^ 2) = 0 ↔ r = L / Real.sqrt 3) ∧
    ((3 * r ^ 2 - L ^ 2) / (4 * π * r ^ 2 * L ^ 2) < 0 ↔ r < L / Real.sqrt 3) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hasq : (L / Real.sqrt 3) ^ 2 = L ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hderiv : HasDerivAt (hpTemperature L)
      ((3 * r ^ 2 - L ^ 2) / (4 * π * r ^ 2 * L ^ 2)) r := by
    have heq : hpTemperature L
        =ᶠ[𝓝 r] fun s => (1 / (4 * π)) * s⁻¹ + (3 / (4 * π * L ^ 2)) * s := by
      filter_upwards [isOpen_ne.mem_nhds hr.ne'] with s hs0
      simp only [hpTemperature]
      field_simp [hπ, hL.ne', hs0]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have h := ((hasDerivAt_inv hr.ne').const_mul (1 / (4 * π))).add
      ((hasDerivAt_id' r).const_mul (3 / (4 * π * L ^ 2)))
    convert h using 1
    field_simp [hπ, hL.ne', hr.ne']
    ring
  have hden : (0 : ℝ) < 4 * π * r ^ 2 * L ^ 2 := by positivity
  have hlt : r < L / Real.sqrt 3 ↔ 3 * r ^ 2 < L ^ 2 := by
    constructor
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h)
        (show (0 : ℝ) < L / Real.sqrt 3 + r by positivity), hasq]
    · intro h
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_nonneg (sub_nonneg.mpr hcon)
        (show (0 : ℝ) ≤ r + L / Real.sqrt 3 by positivity), hasq]
  have hgt : L / Real.sqrt 3 < r ↔ L ^ 2 < 3 * r ^ 2 := by
    constructor
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h)
        (show (0 : ℝ) < r + L / Real.sqrt 3 by positivity), hasq]
    · intro h
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_nonneg (sub_nonneg.mpr hcon)
        (show (0 : ℝ) ≤ L / Real.sqrt 3 + r by positivity), hasq]
  refine ⟨hderiv, ⟨fun h => hgt.mpr ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => hlt.mpr ?_, fun h => ?_⟩⟩
  · have := (div_pos_iff_of_pos_right hden).mp h
    linarith
  · exact div_pos (by linarith [hgt.mp h]) hden
  · have hnum : 3 * r ^ 2 - L ^ 2 = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hden.ne'
    have hsq : r ^ 2 = (L / Real.sqrt 3) ^ 2 := by
      rw [hasq]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact h1
    · have : 0 < L / Real.sqrt 3 := by positivity
      linarith
  · have hnum : 3 * r ^ 2 - L ^ 2 = 0 := by
      rw [h, hasq]
      ring
    rw [hnum]
    simp
  · have := (div_neg_iff_of_pos_den hden).mp h
    linarith
  · exact div_neg_of_neg_of_pos (by linarith [hlt.mp h]) hden

/-- 種類：組立て（Hawking–Page 型の相の入れ替わり）。
    強さ：自由エネルギーと温度の式を入力とする主張。式そのものの
    導出と、実効的な負の宇宙定数の同定は型に含めない。
    仮定：`r > 0`、`L > 0`、`G > 0`。
    結論：`F` の符号の三分類（`r > L` で負、`r = L` で零、
    `r < L` で正）、転移温度 `T(L) = 1/(πL)`、`F` の大域最大点
    `r = L/√3` と最大値、温度の最小値との関係がそろう。 -/
theorem xi6_hawking_page_headline (r L G : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G) :
    (hpFreeEnergy L G r < 0 ↔ L < r) ∧
    (hpFreeEnergy L G r = 0 ↔ r = L) ∧
    (0 < hpFreeEnergy L G r ↔ r < L) ∧
    hpTemperature L L = 1 / (π * L) ∧
    (∀ s : ℝ, 0 ≤ s → hpFreeEnergy L G s
      ≤ hpFreeEnergy L G (L / Real.sqrt 3)) ∧
    hpFreeEnergy L G (L / Real.sqrt 3) = L / (6 * Real.sqrt 3 * G) ∧
    Real.sqrt 3 / (2 * π * L) ≤ hpTemperature L r := by
  have hdiagram := CFT.XIAssembly.xi6_hawking_page_phase_diagram r L G hr hL hG
  obtain ⟨hmax, hval⟩ := hpFreeEnergy_global_max L G hL hG
  have htemp := (CFT.XI6Lambda.xi6_temperature_min r L hr hL).2.1
  exact ⟨hdiagram.1, hdiagram.2.1, hdiagram.2.2.1, hdiagram.2.2.2,
    fun s hs => (hmax s hs).1, hval, htemp⟩

/-! ### 高階補正を受けた極限の質量関数 -/

/-- 質量関数 `M(r) = (r/2)(1 + p²/r² − k/r⁶)`。`k` は `F⁴` 補正の
    係数から決まる量で、その符号の同定は入力として残る。 -/
noncomputable def extremalMass (p k r : ℝ) : ℝ := r / 2 * (1 + p ^ 2 / r ^ 2 - k / r ^ 6)

/-- 種類：推論段（質量関数の微分と臨界点の条件）。
    強さ：計量関数の形を入力とする主張。補正係数から `k` の符号を
    読む同定は型に含めない。
    仮定：`r ≠ 0`。
    結論：`M′(r) = 1/2 − p²/(2r²) + 5k/(2r⁶)` であり、
    `M′(r) = 0` は `p² = r² + 5k/r⁴` と同値である。 -/
theorem extremalMass_hasDerivAt_and_critical (p k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (extremalMass p k)
        (1 / 2 - p ^ 2 / (2 * r ^ 2) + 5 * k / (2 * r ^ 6)) r ∧
      (1 / 2 - p ^ 2 / (2 * r ^ 2) + 5 * k / (2 * r ^ 6) = 0
        ↔ p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :=
  ⟨CFT.FixDyn.mass_deriv p k r hr, CFT.FixDyn.critical_radius p k r hr⟩

/-- 種類：推論段（質量関数の二階微分）。
    強さ：計量関数の形を入力とする主張。
    仮定：`r ≠ 0`。
    結論：`M′` の微分は `p²/r³ − 15k/r⁷` である。 -/
theorem extremalMass_second_hasDerivAt (p k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => 1 / 2 - p ^ 2 / (2 * x ^ 2) + 5 * k / (2 * x ^ 6))
      (p ^ 2 / r ^ 3 - 15 * k / r ^ 7) r := by
  have heq : (fun x => 1 / 2 - p ^ 2 / (2 * x ^ 2) + 5 * k / (2 * x ^ 6))
      = fun x => 1 / 2 - (p ^ 2 / 2) * (x ^ 2)⁻¹ + (5 * k / 2) * (x ^ 6)⁻¹ := by
    funext y
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [heq]
  have h1 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (p ^ 2 / 2)
  have h2 := ((hasDerivAt_pow 6 r).inv (pow_ne_zero 6 hr)).const_mul (5 * k / 2)
  have h := (h1.const_sub (1 / 2)).add h2
  convert h using 1
  field_simp
  ring

/-- 種類：推論段（臨界点での二階微分）。
    強さ：臨界点の条件 `p² = r² + 5k/r⁴` を入力とする主張。
    仮定：`r ≠ 0`、臨界点の条件。
    結論：二階微分は `(r⁶ − 10k)/r⁷` である。極値の型は
    `r⁶` と `10k` の大小で決まり、`k` の符号だけでは決まらない。 -/
theorem extremalMass_second_at_critical (p k r : ℝ) (hr : r ≠ 0)
    (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    p ^ 2 / r ^ 3 - 15 * k / r ^ 7 = (r ^ 6 - 10 * k) / r ^ 7 := by
  rw [hcrit]
  field_simp
  ring

/-- 種類：推論段（臨界点からの差の因数分解）。
    強さ：臨界点の条件を入力とする代数的な主張。
    仮定：`r ≠ 0`、`x ≠ 0`、臨界点の条件。
    結論：`M(x) − M(r) = (x − r)²(r⁵x⁴ − k(r³ + 2r²x + 3rx² + 4x³))
    /(2r⁵x⁵)`。括弧の中は `x = r` で `r³(r⁶ − 10k)` になる。 -/
theorem extremalMass_sub_at_critical_factor (p k r x : ℝ)
    (hr : r ≠ 0) (hx : x ≠ 0) (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    extremalMass p k x - extremalMass p k r
      = (x - r) ^ 2 * (r ^ 5 * x ^ 4
          - k * (r ^ 3 + 2 * r ^ 2 * x + 3 * r * x ^ 2 + 4 * x ^ 3))
        / (2 * r ^ 5 * x ^ 5) := by
  have hrem : p ^ 2 * r ^ 4 = r ^ 6 + 5 * k := by
    rw [hcrit]
    field_simp
    ring
  have hid : extremalMass p k x - extremalMass p k r
        - (x - r) ^ 2 * (r ^ 5 * x ^ 4
            - k * (r ^ 3 + 2 * r ^ 2 * x + 3 * r * x ^ 2 + 4 * x ^ 3))
          / (2 * r ^ 5 * x ^ 5)
      = -(x - r) * (p ^ 2 * r ^ 4 - r ^ 6 - 5 * k) / (2 * r ^ 5 * x) := by
    simp only [extremalMass]
    field_simp
    ring
  have hzero : -(x - r) * (p ^ 2 * r ^ 4 - r ^ 6 - 5 * k)
      / (2 * r ^ 5 * x) = 0 := by
    have : p ^ 2 * r ^ 4 - r ^ 6 - 5 * k = 0 := by linarith [hrem]
    rw [this]
    simp
  linarith [hid ▸ hzero]

/-- 種類：推論段（補正が負の側では臨界点が大域最小点）。
    強さ：臨界点の条件を入力とする主張。差の因数分解から従う。
    仮定：`r > 0`、`k ≤ 0`、臨界点の条件。
    結論：`x > 0` のすべての `x` で `M(r) ≤ M(x)` であり、
    `x ≠ r` なら狭義に小さい。大域最小点は一意である。 -/
theorem extremalMass_global_min_of_nonpos_k (p k r : ℝ)
    (hr : 0 < r) (hk : k ≤ 0) (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    ∀ x : ℝ, 0 < x → extremalMass p k r ≤ extremalMass p k x ∧
      (x ≠ r → extremalMass p k r < extremalMass p k x) := by
  intro x hx
  have hfactor := extremalMass_sub_at_critical_factor p k r x hr.ne' hx.ne' hcrit
  have hbracket : 0 < r ^ 5 * x ^ 4
      - k * (r ^ 3 + 2 * r ^ 2 * x + 3 * r * x ^ 2 + 4 * x ^ 3) := by
    have h1 : (0 : ℝ) < r ^ 5 * x ^ 4 := by positivity
    have h2 : k * (r ^ 3 + 2 * r ^ 2 * x + 3 * r * x ^ 2 + 4 * x ^ 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hk (by positivity)
    linarith
  have hden : (0 : ℝ) < 2 * r ^ 5 * x ^ 5 := by positivity
  refine ⟨?_, fun hne => ?_⟩
  · have hnn : 0 ≤ extremalMass p k x - extremalMass p k r := by
      rw [hfactor]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hbracket.le) hden.le
    linarith
  · have hpos : 0 < extremalMass p k x - extremalMass p k r := by
      rw [hfactor]
      exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hbracket) hden
    linarith

/-- 種類：推論段（臨界点の局所的な型の分類）。
    強さ：臨界点の条件を入力とする主張。差の因数分解と括弧の中の
    連続性から従う。
    仮定：`r > 0`、臨界点の条件。
    結論：`10k < r⁶` なら局所最小点、`r⁶ < 10k` なら局所最大点、
    `r⁶ = 10k` なら二階微分は零である。型は `k` の符号だけでは
    決まらない。 -/
theorem extremalMass_local_extremum_type (p k r : ℝ)
    (hr : 0 < r) (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    (10 * k < r ^ 6 → IsLocalMin (extremalMass p k) r) ∧
    (r ^ 6 < 10 * k → IsLocalMax (extremalMass p k) r) ∧
    (r ^ 6 = 10 * k → p ^ 2 / r ^ 3 - 15 * k / r ^ 7 = 0) := by
  set h : ℝ → ℝ := fun x => r ^ 5 * x ^ 4
    - k * (r ^ 3 + 2 * r ^ 2 * x + 3 * r * x ^ 2 + 4 * x ^ 3) with hh_def
  have hcont : Continuous h := by
    rw [hh_def]
    continuity
  have hval : h r = r ^ 3 * (r ^ 6 - 10 * k) := by
    simp only [hh_def]
    ring
  have hfactor : ∀ x : ℝ, x ≠ 0 → extremalMass p k x - extremalMass p k r
      = (x - r) ^ 2 * h x / (2 * r ^ 5 * x ^ 5) :=
    fun x hx => extremalMass_sub_at_critical_factor p k r x hr.ne' hx hcrit
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
  · have hpos : 0 < h r := by
      rw [hval]
      exact mul_pos (by positivity) (by linarith)
    have hev : ∀ᶠ x in 𝓝 r, 0 < h x :=
      ContinuousAt.eventually_lt continuousAt_const hcont.continuousAt hpos
    filter_upwards [hev, Ioi_mem_nhds hr] with x hxsign hxpos
    have hx0 : (0 : ℝ) < x := hxpos
    have hnn : 0 ≤ extremalMass p k x - extremalMass p k r := by
      rw [hfactor x hx0.ne']
      exact div_nonneg (mul_nonneg (sq_nonneg _) hxsign.le) (by positivity)
    linarith
  · have hneg : h r < 0 := by
      rw [hval]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hev : ∀ᶠ x in 𝓝 r, h x < 0 :=
      ContinuousAt.eventually_lt hcont.continuousAt continuousAt_const hneg
    filter_upwards [hev, Ioi_mem_nhds hr] with x hxsign hxpos
    have hx0 : (0 : ℝ) < x := hxpos
    have hnn : extremalMass p k x - extremalMass p k r ≤ 0 := by
      rw [hfactor x hx0.ne']
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hxsign.le) (by positivity)
    linarith
  · rw [extremalMass_second_at_critical p k r hr.ne' hcrit]
    rw [show r ^ 6 - 10 * k = 0 by linarith]
    simp

/-- 種類：推論段（補正の符号だけでは型が決まらないこと）。
    強さ：臨界点の条件をみたす具体例による主張。`r = 1`、
    `k = 1/20` では局所最小点、`k = 1/5` では局所最大点であり、
    どちらも `k > 0` かつ `4k < r⁶` をみたす。
    仮定：なし。
    結論：`k > 0` かつ摂動の範囲 `4k < r⁶` でも、臨界点の型は
    両方現れる。 -/
theorem extremalMass_k_sign_does_not_determine_type :
    (∃ p k : ℝ, 0 < p ∧ 0 < k ∧ 4 * k < (1 : ℝ) ^ 6 ∧
      p ^ 2 = (1 : ℝ) ^ 2 + 5 * k / (1 : ℝ) ^ 4 ∧
      IsLocalMin (extremalMass p k) 1) ∧
    (∃ p k : ℝ, 0 < p ∧ 0 < k ∧ 4 * k < (1 : ℝ) ^ 6 ∧
      p ^ 2 = (1 : ℝ) ^ 2 + 5 * k / (1 : ℝ) ^ 4 ∧
      IsLocalMax (extremalMass p k) 1) := by
  refine ⟨⟨Real.sqrt (5 / 4), 1 / 20, by positivity, by norm_num,
      by norm_num, ?_, ?_⟩,
    ⟨Real.sqrt 2, 1 / 5, by positivity, by norm_num, by norm_num, ?_, ?_⟩⟩
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    norm_num
  · apply (extremalMass_local_extremum_type (Real.sqrt (5 / 4)) (1 / 20) 1
      one_pos ?_).1
    · norm_num
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      norm_num
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · apply (extremalMass_local_extremum_type (Real.sqrt 2) (1 / 5) 1
      one_pos ?_).2.1
    · norm_num
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- 種類：推論段（補正による質量のずれの符号）。
    強さ：計量関数の形を入力とする主張。補正係数から `k` の符号を
    読む同定は型に含めない。
    仮定：`r > 0`。
    結論：補正のある質量とない質量の差は `−k/(2r⁵)` であり、
    その正・零・負はそれぞれ `k` の負・零・正と同値である。 -/
theorem extremalMass_correction_sign (p k r : ℝ) (hr : 0 < r) :
    extremalMass p k r - extremalMass p 0 r = -k / (2 * r ^ 5) ∧
    (0 < extremalMass p k r - extremalMass p 0 r ↔ k < 0) ∧
    (extremalMass p k r - extremalMass p 0 r = 0 ↔ k = 0) ∧
    (extremalMass p k r - extremalMass p 0 r < 0 ↔ 0 < k) := by
  have hid : extremalMass p k r - extremalMass p 0 r = -k / (2 * r ^ 5) := by
    simp only [extremalMass]
    field_simp
    ring
  have hden : (0 : ℝ) < 2 * r ^ 5 := by positivity
  rw [hid]
  refine ⟨rfl, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (div_pos_iff_of_pos_right hden).mp h
    linarith
  · exact div_pos (by linarith) hden
  · have hnum : -k = 0 := (div_eq_zero_iff.mp h).resolve_right hden.ne'
    linarith
  · rw [h]
    simp
  · have := (div_neg_iff_of_pos_den hden).mp h
    linarith
  · exact div_neg_of_neg_of_pos (by linarith) hden

/-- 種類：推論段（穏やかな弱重力条件の比の形と係数の符号の入力）。
    強さ：補正係数 `α` と `k` の関係 `k = cα`（`c > 0`）を
    仮定として明示した主張。関係そのものの導出は型に含めない。
    仮定：`r > 0`、`p > 0`、`c > 0`、`α > 0`、`k = c * α`、
    `4k < r⁶`、臨界点の条件。
    結論：極限の質量 `M = r + 2k/r⁵` は `M < p`、比の形では
    `M/p < 1` であり、首の半径は `r < p` と細くなる。 -/
theorem mild_wgc_ratio_of_alpha_sign (p k r c α : ℝ)
    (hr : 0 < r) (hp : 0 < p) (hc : 0 < c) (hα : 0 < α)
    (hk_eq : k = c * α) (hsmall : 4 * k < r ^ 6)
    (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    0 < k ∧ r + 2 * k / r ^ 5 < p ∧ (r + 2 * k / r ^ 5) / p < 1 ∧ r < p := by
  have hk : 0 < k := by rw [hk_eq]; positivity
  have hM : r + 2 * k / r ^ 5 < p :=
    CFT.FixDyn.extremal_lighter p k r hr hp hk hsmall hcrit
  exact ⟨hk, hM, (div_lt_one hp).mpr hM,
    CFT.FixDyn.neck_shrinks p k r hr hp hk hcrit⟩

/-- 種類：組立て（極限は質量関数の臨界点であり、補正の符号の分類）。
    強さ：計量関数 `f = 1 − 2M/r + p²/r² − k/r⁶` の形を入力と
    する主張。`F⁴` 補正の係数から `k` の符号を読む同定、極限解の
    存在、Wald のエントロピーの補正は型に含めない。
    仮定：`r > 0`、`p > 0`。
    結論：極限の二条件は `M = M(r)` かつ `M′(r) = 0` と同値で
    あり、臨界点では `p² = r² + 5k/r⁴`、`M(r) = r + 2k/r⁵`。
    質量と電荷の大小、首の半径の大小は `k` の符号で完全に
    分類され、臨界点の局所的な型は `r⁶` と `10k` の大小で
    決まる。`k > 0` かつ `4k < r⁶` では `M/p < 1` かつ `r < p`
    である。 -/
theorem xi2_extremal_attractor_headline (M p k r : ℝ)
    (hr : 0 < r) (hp : 0 < p) :
    ((1 - 2 * M / r + p ^ 2 / r ^ 2 - k / r ^ 6 = 0 ∧
        2 * M / r ^ 2 - 2 * p ^ 2 / r ^ 3 + 6 * k / r ^ 7 = 0)
      ↔ (M = extremalMass p k r ∧
        1 / 2 - p ^ 2 / (2 * r ^ 2) + 5 * k / (2 * r ^ 6) = 0)) ∧
    (p ^ 2 = r ^ 2 + 5 * k / r ^ 4 →
      extremalMass p k r = r + 2 * k / r ^ 5 ∧
      (r < p ↔ 0 < k) ∧ (r = p ↔ k = 0) ∧ (p < r ↔ k < 0) ∧
      (10 * k < r ^ 6 → IsLocalMin (extremalMass p k) r) ∧
      (r ^ 6 < 10 * k → IsLocalMax (extremalMass p k) r) ∧
      (0 < k → 4 * k < r ^ 6 →
        (r + 2 * k / r ^ 5) / p < 1 ∧ r < p)) := by
  refine ⟨CFT.FixDyn.extremal_iff_critical M p k r hr.ne', fun hcrit => ?_⟩
  obtain ⟨h1, h2, h3⟩ :=
    CFT.XISignEquality.xi2_neck_radius_sign_classification p k r hr hp hcrit
  obtain ⟨hmin, hmax, -⟩ := extremalMass_local_extremum_type p k r hr hcrit
  refine ⟨CFT.FixDyn.extremal_mass p k r hr.ne' hcrit, h1, h2, h3, hmin, hmax,
    fun hk hsmall => ?_⟩
  have hM : r + 2 * k / r ^ 5 < p :=
    CFT.FixDyn.extremal_lighter p k r hr hp hk hsmall hcrit
  exact ⟨(div_lt_one hp).mpr hM, CFT.FixDyn.neck_shrinks p k r hr hp hk hcrit⟩

end CFT.AttractorHawkingPageCore
