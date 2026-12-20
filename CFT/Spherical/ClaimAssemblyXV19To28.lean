/-
  体積一定、帽子と首の Dirac 場、断面の形、球対称な
  Einstein–Yang–Mills–Dirac 系、球対称な熱力学の組立て

  体積については、帽子の断面積の積分を全体の体積の式へ代入し、
  体積が首の長さを一意に決めることを示す。静的な帽子の二つの
  式からは乗数の値を消去して決め、その値では首の式に実の解が
  ないことを示す。

  Dirac 場については、ヘッジホッグの固有値が消える条件と符号、
  自由な場合の正負の対、j = 1/2 の行列の固有値を、固有値の
  公式から同値の形で取り出す。2 次元への縮約の側では、帽子の
  相方のポテンシャルが −1 であることを塔の固有値へ代入し、
  ゼロモードになる波数を決める。

  断面の形については、抽象的な量で書かれた行列式、跡、ずれの
  公式へ cosh、sinh、cos、sin の恒等式を代入して楕円率と向きの
  式にし、拘束で等号が成り立つ場合には形とゲージ場の変化が
  消えることを示す。回転する首については面積の公式から下限と
  等号条件を取り出す。

  球対称な Dirac 場については、双線形の微分、τ の微分、
  保存則、物質によらない拘束伝播をこの順につなぎ、Dirac 場を
  含めた拘束の伝播を示す。熱力学については、滑らかさの条件と
  周期の同値、地平線近くの計量係数、面積の変化の符号を示す。

  ここでは、Dirac 作用素の構成とスペクトルの完全性、4 次元から
  2 次元への縮約、2+2 分解と Raychaudhuri の式の導出、回転する
  首の存在と剛性、地平線近くの展開の導出は扱わない。それらは
  仮定として残るか、この組立ての外にある。
-/
import CFT.Quantum.FermionDiracSpectrum
import CFT.Spherical.GeneralShapeModes
import CFT.Spherical.SphericalDiracThermoClose
import Mathlib.Tactic

open Real

namespace CFT.ClaimAssemblyXV19

/-- 種類：組立て定理（体積は首の長さを一意に決める）。
    強さ：帽子の寄与を断面積の積分 `4πℓ³∫₀^π sin²χ dχ` と置いた
    体積の式に対する主張。時間対称な切り口の幾何からこの体積の
    式が出ること、接合の断面積が固定されることは含まない。
    仮定：`ℓ ≠ 0`。
    結論：任意の体積 `V` に対して、体積の式をみたす首の長さ `L`
    がただ一つ存在し、それは `(V − 2π²ℓ³)/(4πℓ²)` である -/
theorem xv19_volume_determines_neck_length_unique (V l : ℝ) (hl : l ≠ 0) :
    ∃! L, 4 * π * l ^ 3 * (∫ x in (0 : ℝ)..π, sin x ^ 2)
        + 4 * π * l ^ 2 * L = V := by
  refine ⟨(V - 2 * π ^ 2 * l ^ 3) / (4 * π * l ^ 2), ?_, ?_⟩
  · dsimp only
    rw [CFT.FER.vol_cap, CFT.FER.vol_total]
    exact CFT.FER.vol_neck_length V l hl
  · intro L hL
    rw [CFT.FER.vol_cap, CFT.FER.vol_total] at hL
    have hcoef : 4 * π * l ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 hl)
    rw [eq_div_iff hcoef]
    linear_combination hL

/-- 種類：組立て定理（静的な帽子の乗数と首の不存在）。
    強さ：静的な帽子の二つの代数式を仮定し、そこから乗数 `Λ` と
    `Ω²` の値を消去する主張。体積を固定する乗数が宇宙定数と
    同じ形の項になること、体積が時間発展で保たれないことは
    含まない。候補 `Ω² = 2ℓ²`、`Λ = 3/(4ℓ²)` が二式をみたす
    ことは部品の公式が与える。
    仮定：`ℓ ≠ 0`、`r ≠ 0`、`Ω² = ℓ² + (Λ/3)(Ω²)²`、
    `2 = (4Λ/3)Ω²`。ここで `Om2` は `Ω²` の値を表す実数である。
    結論：`Λ = 3/(4ℓ²)` であり、首の式 `1/r² = Λ + ℓ²/r⁴` は
    成り立たない -/
theorem xv19_static_multiplier_no_neck (l r Om2 Lam : ℝ)
    (hl : l ≠ 0) (hr : r ≠ 0)
    (h1 : Om2 = l ^ 2 + Lam / 3 * Om2 ^ 2)
    (h2 : 2 = 4 * Lam / 3 * Om2) :
    Lam = 3 / (4 * l ^ 2) ∧ 1 / r ^ 2 ≠ Lam + l ^ 2 / r ^ 4 := by
  have hLO : Lam * Om2 = 3 / 2 := by linarith [h2]
  have hpot : Lam / 3 * Om2 ^ 2 = Om2 / 2 := by
    linear_combination (Om2 / 3) * hLO
  have hOm : Om2 = 2 * l ^ 2 := by linarith [h1, hpot]
  have hLam : Lam = 3 / (4 * l ^ 2) := by
    have hLO2 : Lam * (2 * l ^ 2) = 3 / 2 := by
      rw [← hOm]
      exact hLO
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl))]
    linear_combination 2 * hLO2
  refine ⟨hLam, ?_⟩
  intro hneck
  rw [hLam] at hneck
  have heq : 3 * r ^ 4 - 4 * l ^ 2 * r ^ 2 + 4 * l ^ 4 = 0 := by
    field_simp at hneck
    have hfact : r ^ 2 * (3 * r ^ 4 - 4 * l ^ 2 * r ^ 2 + 4 * l ^ 4) = 0 := by
      linear_combination -hneck
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h) hr
    · exact h
  have hpos := CFT.FER.vol_no_neck (r ^ 2 / l ^ 2)
  have hl4 : 0 < l ^ 4 := by
    have h : 0 < l ^ 2 := sq_pos_of_ne_zero hl
    nlinarith [h]
  have hscale : l ^ 4 * (3 * (r ^ 2 / l ^ 2) ^ 2 - 4 * (r ^ 2 / l ^ 2) + 4)
      = 3 * r ^ 4 - 4 * l ^ 2 * r ^ 2 + 4 * l ^ 4 := by
    field_simp; ring
  have hmul : 0 < l ^ 4 * (3 * (r ^ 2 / l ^ 2) ^ 2 - 4 * (r ^ 2 / l ^ 2) + 4) :=
    mul_pos hl4 hpos
  linarith [hmul, hscale, heq]

/-- 種類：組立て定理（ヘッジホッグのゼロモードの条件と符号）。
    強さ：固有値の公式 `3/2 − 3λ` が与えられた上での主張。
    Dirac 作用素の構成、共形不変性、ゼロモードの重複度は
    含まない。
    仮定：なし。`λ` は実数である。
    結論：固有値の式が消えるのは `λ = 1/2` のときに限られ、
    `λ < 1/2` では正、`1/2 < λ` では負である -/
theorem xv20_hedgehog_zero_iff_and_sign (lam : ℝ) :
    (2 * lam * (0 - 3 / 4 - 3 / 4) + 3 / 2 = 0 ↔ lam = 1 / 2)
      ∧ (lam < 1 / 2 → 0 < 2 * lam * (0 - 3 / 4 - 3 / 4) + 3 / 2)
      ∧ (1 / 2 < lam → 2 * lam * (0 - 3 / 4 - 3 / 4) + 3 / 2 < 0) := by
  rw [CFT.FER.fer_hedgehog]
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    fun h => by linarith, fun h => by linarith⟩

/-- 種類：組立て定理（自由な場合の正負の対）。
    強さ：二つの固有値の公式の対付けである。モードの数え方と
    スペクトルの完全性は含まない。
    仮定：なし。`j` は実数である。
    結論：正の側の式と、引数を `1/2` ずらした負の側の式は
    互いに符号を変えたものになる -/
theorem xv20_free_spectrum_pair (j : ℝ) :
    (2 * ((j + 1 / 2) * (j + 3 / 2) - j * (j + 1) - 3 / 4) + 3 / 2)
      + (2 * (((j + 1 / 2) - 1 / 2) * ((j + 1 / 2) + 1 / 2)
          - (j + 1 / 2) * ((j + 1 / 2) + 1) - 3 / 4) + 3 / 2) = 0 := by
  rw [CFT.FER.fer_free_plus, CFT.FER.fer_free_minus]
  ring

/-- 種類：組立て定理（j = 1/2 の固有値）。
    強さ：2 行 2 列の行列の特性式が与えられた上での主張。
    その行列が Dirac 作用素の制限であることの導出は含まない。
    仮定：なし。`x` は実数である。
    結論：特性式が消えるのは `x = √3` または `x = −√3` の
    ときに限られる -/
theorem xv20_j_half_eigenvalues (x : ℝ) :
    (0 - x) * (0 - x) - Real.sqrt 3 * Real.sqrt 3 = 0
      ↔ x = Real.sqrt 3 ∨ x = -Real.sqrt 3 := by
  rw [CFT.FER.fer_j_half]
  constructor
  · intro h
    have hsq : x ^ 2 = Real.sqrt 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      linarith [h]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · intro h
    have hsq : x ^ 2 = 3 := by
      rcases h with rfl | rfl
      · exact Real.sq_sqrt (by norm_num)
      · rw [neg_sq]
        exact Real.sq_sqrt (by norm_num)
    linarith [hsq]

/-- 種類：組立て定理（帽子の相方と塔の固有値）。
    強さ：点ごとの微分の値の主張である。質量 `m = cot χ` をもつ
    2 次元の Dirac 場への縮約、その規格化、ゼロモードの局在は
    含まない。相方のポテンシャルは `m² + m′` の形で書き、
    `m′ = −1/sin²χ` と置く。
    仮定：`sin χ ≠ 0`。
    結論：`sin(kχ)` の一階と二階の微分の値は通常の式で与えられ、
    相方の作用素の点ごとの値は `(k² − 1) sin(kχ)` になる -/
theorem xv21_cap_partner_tower (k χ : ℝ) (hs : sin χ ≠ 0) :
    HasDerivAt (fun t => sin (k * t)) (k * cos (k * χ)) χ
      ∧ HasDerivAt (fun t => k * cos (k * t)) (-(k ^ 2) * sin (k * χ)) χ
      ∧ -(-(k ^ 2) * sin (k * χ))
          + ((cos χ / sin χ) ^ 2 + (-(1 / sin χ ^ 2))) * sin (k * χ)
        = (k ^ 2 - 1) * sin (k * χ) := by
  have hpartner : (cos χ / sin χ) ^ 2 + (-(1 / sin χ ^ 2)) = -1 := by
    have h := CFT.FER.fer_cap_partner (sin χ) (cos χ) hs
      (sin_sq_add_cos_sq χ)
    rw [div_pow]
    linarith [h]
  refine ⟨CFT.FER.fer_tower_d1 k χ, CFT.FER.fer_tower_d2 k χ, ?_⟩
  rw [hpartner]
  linear_combination CFT.FER.fer_tower k (sin (k * χ))

/-- 種類：組立て定理（塔のゼロモードの波数）。
    強さ：固有値の公式 `(k² − 1)s` が与えられた上での主張。
    境界条件による `k` の量子化は含まない。
    仮定：モードの値 `s ≠ 0`。
    結論：固有値の式が消えるのは `k = 1` または `k = −1` の
    ときに限られる -/
theorem xv21_tower_zero_iff (k s : ℝ) (hs : s ≠ 0) :
    -(-(k ^ 2) * s) - s = 0 ↔ k = 1 ∨ k = -1 := by
  rw [CFT.FER.fer_tower]
  constructor
  · intro h
    have hk : k ^ 2 - 1 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact h1
      · exact absurd h1 hs
    have hsq : k ^ 2 = (1 : ℝ) ^ 2 := by linarith [hk]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · intro h
    rcases h with rfl | rfl <;> norm_num

/-- 種類：組立て定理（断面の形の行列式とずれ）。
    強さ：楕円率 `β` と向き `θ` で書かれた形の行列に対する
    主張である。面積を変えない形がすべてこの形に書けること、
    2+2 分解そのものは含まない。
    仮定：なし。`β`、`θ`、変化率 `bd`、`td` は実数である。
    結論：形の行列の行列式は `1` で、ずれの 2 乗の式は
    `bd² + sinh²(2β) td²` になる -/
theorem xv24_shape_unimodular_shear (β θ bd td : ℝ) :
    (cosh (2 * β) + sinh (2 * β) * cos (2 * θ))
        * (cosh (2 * β) - sinh (2 * β) * cos (2 * θ))
        - (sinh (2 * β) * sin (2 * θ)) ^ 2 = 1
      ∧ -((2 * bd * (sinh (2 * β) + cosh (2 * β) * cos (2 * θ))
            - 2 * td * sinh (2 * β) * sin (2 * θ))
          * (2 * bd * (sinh (2 * β) - cosh (2 * β) * cos (2 * θ))
            + 2 * td * sinh (2 * β) * sin (2 * θ))
          - (2 * bd * cosh (2 * β) * sin (2 * θ)
            + 2 * td * sinh (2 * β) * cos (2 * θ)) ^ 2) / 4
        = bd ^ 2 + sinh (2 * β) ^ 2 * td ^ 2 := by
  exact ⟨CFT.GEN.gen_unimodular _ _ _ _
      (Real.cosh_sq_sub_sinh_sq (2 * β)) (Real.cos_sq_add_sin_sq (2 * θ)),
    CFT.GEN.gen_shear _ _ _ _ _ _
      (Real.cosh_sq_sub_sinh_sq (2 * β)) (Real.cos_sq_add_sin_sq (2 * θ))⟩

/-- 種類：組立て定理（断面の形の跡）。
    強さ：楕円率 `β` と向き `θ` で書かれた形の行列に対する
    主張である。面積を変えない形がすべてこの形に書けることは
    含まない。
    仮定：なし。`β`、`θ`、変化率 `bd`、`td` は実数である。
    結論：逆行列と変化率の積の跡の式は `0` になる -/
theorem xv24_shape_trace_free (β θ bd td : ℝ) :
    (cosh (2 * β) - sinh (2 * β) * cos (2 * θ))
        * (2 * bd * (sinh (2 * β) + cosh (2 * β) * cos (2 * θ))
          - 2 * td * sinh (2 * β) * sin (2 * θ))
      + (cosh (2 * β) + sinh (2 * β) * cos (2 * θ))
        * (2 * bd * (sinh (2 * β) - cosh (2 * β) * cos (2 * θ))
          + 2 * td * sinh (2 * β) * sin (2 * θ))
      - 2 * (sinh (2 * β) * sin (2 * θ))
        * (2 * bd * cosh (2 * β) * sin (2 * θ)
          + 2 * td * sinh (2 * β) * cos (2 * θ)) = 0 :=
  CFT.GEN.gen_trace_free _ _ _ _ _ _ (Real.cos_sq_add_sin_sq (2 * θ))

/-- 種類：組立て定理（拘束の等号条件）。
    強さ：拘束の式が形の変化とゲージ場の変化の 2 乗の和を含む
    形で与えられた上での主張である。Raychaudhuri の式から
    拘束のこの形が出ることは含まない。
    仮定：`0 < r`、`ℓ ≠ 0`、拘束
    `r_uu − ω_u r_u + (r(β_u² + sinh²(2β)θ_u²) + 2ℓ²W_u²/r) = 0`、
    および `r_uu − ω_u r_u = 0`。
    結論：`β_u = 0`、`sinh(2β)θ_u = 0`、`W_u = 0` である -/
theorem xv24_focusing_equality (r ru ruu w β bu tu Wu l : ℝ)
    (hr : 0 < r) (hl : l ≠ 0)
    (hC : ruu - w * ru
      + (r * (bu ^ 2 + sinh (2 * β) ^ 2 * tu ^ 2) + 2 * l ^ 2 * Wu ^ 2 / r) = 0)
    (heq : ruu - w * ru = 0) :
    bu = 0 ∧ sinh (2 * β) * tu = 0 ∧ Wu = 0 := by
  have hB : r * (bu ^ 2 + sinh (2 * β) ^ 2 * tu ^ 2)
      + 2 * l ^ 2 * Wu ^ 2 / r = 0 := by linarith [hC, heq]
  have h1 : 0 ≤ r * (bu ^ 2 + sinh (2 * β) ^ 2 * tu ^ 2) :=
    mul_nonneg hr.le
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h2 : 0 ≤ 2 * l ^ 2 * Wu ^ 2 / r :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sq_nonneg _)) hr.le
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp hB
  have eshape : bu ^ 2 + sinh (2 * β) ^ 2 * tu ^ 2 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h (ne_of_gt hr)
    · exact h
  obtain ⟨ebu, etu⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg bu)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp eshape
  have hbu : bu = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp ebu
  have htu : sinh (2 * β) * tu = 0 := by
    have h : (sinh (2 * β) * tu) ^ 2 = 0 := by
      rw [mul_pow]
      exact etu
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h
  have hWu : Wu = 0 := by
    have hnum : 2 * l ^ 2 * Wu ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp e2 with h | h
      · exact h
      · exact absurd h (ne_of_gt hr)
    have hsq : Wu ^ 2 = 0 := by
      rcases mul_eq_zero.mp hnum with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact absurd (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h') hl
      · exact h
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
  exact ⟨hbu, htu, hWu⟩

/-- 種類：組立て定理（回転する首の面積の下限）。
    強さ：面積の公式 `4π(M² + a²)` と極限条件 `M² = a² + Q²` が
    与えられた上での主張である。回転する首の存在、軸対称でない
    断面に対する剛性は含まない。
    仮定：`M² = a² + Q²`。
    結論：面積は `4πQ²` 以上で、等号は `a = 0` のときに限られる -/
theorem xv24_kn_area_minimum (a Q M : ℝ) (h : M ^ 2 = a ^ 2 + Q ^ 2) :
    4 * π * Q ^ 2 ≤ 4 * π * (M ^ 2 + a ^ 2)
      ∧ (4 * π * (M ^ 2 + a ^ 2) = 4 * π * Q ^ 2 ↔ a = 0) := by
  rw [CFT.GEN.gen_kn_area a Q M h]
  exact ⟨CFT.GEN.gen_kn_area_ge a Q, CFT.GEN.gen_kn_round_iff a Q⟩

/-- 種類：組立て定理（フェルミオン数の保存）。
    強さ：成分の運動方程式が点ごとの微分の値として与えられた
    上での主張である。4 次元から 2 次元の作用への縮約は含まない。
    仮定：`a₁_v = μb₂`、`a₂_v = −μb₁`、`b₁_u = μa₂`、
    `b₂_u = −μa₁`。
    結論：`|a|²` の `v` 微分の式と `|b|²` の `u` 微分の式の和は
    `0` である -/
theorem xv27_fermion_number_conservation
    (a1 a2 b1 b2 a1v a2v b1u b2u mu : ℝ)
    (h1 : a1v = mu * b2) (h2 : a2v = -(mu * b1))
    (h3 : b1u = mu * a2) (h4 : b2u = -(mu * a1)) :
    2 * (a1 * a1v + a2 * a2v) + 2 * (b1 * b1u + b2 * b2u) = 0 := by
  rw [h1, h2, h3, h4]
  exact CFT.SC.sc_number a1 a2 b1 b2 mu

/-- 種類：組立て定理（Dirac 場を含めた拘束の伝播）。
    強さ：点ごとの微分の値の主張である。双線形
    `B = 2(a₁b₁ + a₂b₂)` の微分は成分の運動方程式で消去され、
    `τ` の微分はその式から得られ、源の保存則を経て拘束の
    伝播が得られる。4 次元から 2 次元の作用への縮約、場の
    方程式そのものの導出、`τ` の係数の一意性は含まない。
    仮定：`r ≠ 0`、`Ω ≠ 0`、`ℓ ≠ 0`、`μ = Wν`、`μ_u` と
    `W_uv` の式、成分の運動方程式とその微分、源 `A` の式と
    その微分、源 `D` を含む `ω` の式、拘束の式。
    結論：拘束の `v` 微分の式が `0` になる。すなわち拘束は
    時間発展で保たれる -/
theorem xv27_dirac_constraint_propagation
    (r ru rv ruu ruv ruuv Om Omu wuv W Wu Wuv l nu tau : ℝ)
    (a1 a2 b1 b2 a1u a2u b1u b2u a1v a2v a1uv a2uv mu muu : ℝ)
    (hr : r ≠ 0) (hO : Om ≠ 0) (hl : l ≠ 0)
    (hmu : mu = W * nu)
    (hmuu : muu = Wu * nu + W * (nu * (Omu / Om / 2 - ru / r)))
    (hWuv : Wuv = Om * W * (1 - W ^ 2) / (2 * r ^ 2)
      - nu * (2 * (a1 * b1 + a2 * b2)) / (8 * l ^ 2))
    (ha1v : a1v = mu * b2) (ha2v : a2v = -(mu * b1))
    (hb1u : b1u = mu * a2) (hb2u : b2u = -(mu * a1))
    (ha1uv : a1uv = muu * b2 - mu ^ 2 * a1)
    (ha2uv : a2uv = -(muu * b1) - mu ^ 2 * a2)
    (h1 : r * ruv + ru * rv + Om / 2
      = Om * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
        + W * nu * (2 * (a1 * b1 + a2 * b2)) / 4)
    (h1u : 2 * ru * ruv + r * ruuv + ruu * rv + Omu / 2
      = Omu * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
        - 2 * Om * l ^ 2 * W * Wu * (1 - W ^ 2) / r ^ 2
        - Om * l ^ 2 * (1 - W ^ 2) ^ 2 * ru / r ^ 3
        + (muu * (2 * (a1 * b1 + a2 * b2))
          + W * nu * (2 * (a1u * b1 + a1 * b1u + a2u * b2 + a2 * b2u))) / 4)
    (h3 : r * wuv + 2 * ruv
      + r * (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
        + W * nu * (2 * (a1 * b1 + a2 * b2)) / (2 * r ^ 2)) = 0)
    (hC : ruu - Omu / Om * ru + (2 * l ^ 2 * Wu ^ 2 / r + tau / r) = 0) :
    ruuv - wuv * ru - Omu / Om * ruv
      + (4 * l ^ 2 * Wu * Wuv / r - 2 * l ^ 2 * Wu ^ 2 * rv / r ^ 2
        + ((a2v * a1u + a2 * a1uv - a1v * a2u - a1 * a2uv) / 2) / r
        - tau * rv / r ^ 2) = 0 := by
  have hBu := CFT.SC.sc_B_u a1 a2 b1 b2 a1u a2u b1u b2u mu hb1u hb2u
  have htv0 := CFT.SC.sc_tau_v a1 a2 b1 b2 a1u a2u a1v a2v a1uv a2uv
    mu muu ha1v ha2v ha1uv ha2uv
  have htv : (a2v * a1u + a2 * a1uv - a1v * a2u - a1 * a2uv) / 2
      = (muu * (2 * (a1 * b1 + a2 * b2))
        - W * nu * (2 * (a1u * b1 + a1 * b1u + a2u * b2 + a2 * b2u))) / 4 := by
    rw [htv0, ← hBu, ← hmu]
  have hcons := CFT.SC.sc_conservation r ru rv Om Omu W Wu Wuv l nu
    (2 * (a1 * b1 + a2 * b2))
    (2 * (a1u * b1 + a1 * b1u + a2u * b2 + a2 * b2u)) tau
    ((a2v * a1u + a2 * a1uv - a1v * a2u - a1 * a2uv) / 2) muu
    hr hO hl hmuu hWuv htv
  have hw : Omu / Om * Om = Omu := by field_simp
  exact CFT.FER.fer_constraint_prop r ru rv ruu ruv ruuv Om Omu (Omu / Om)
    wuv
    (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
      + W * nu * (2 * (a1 * b1 + a2 * b2)) / 4)
    (Omu * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
      - 2 * Om * l ^ 2 * W * Wu * (1 - W ^ 2) / r ^ 2
      - Om * l ^ 2 * (1 - W ^ 2) ^ 2 * ru / r ^ 3
      + (muu * (2 * (a1 * b1 + a2 * b2))
        + W * nu * (2 * (a1u * b1 + a1 * b1u + a2u * b2 + a2 * b2u))) / 4)
    (2 * l ^ 2 * Wu ^ 2 / r + tau / r)
    (4 * l ^ 2 * Wu * Wuv / r - 2 * l ^ 2 * Wu ^ 2 * rv / r ^ 2
      + ((a2v * a1u + a2 * a1uv - a1v * a2u - a1 * a2uv) / 2) / r
      - tau * rv / r ^ 2)
    (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
      + W * nu * (2 * (a1 * b1 + a2 * b2)) / (2 * r ^ 2))
    hr h1 h1u h3 hC hw hcons

/-- 種類：組立て定理（地平線近くの計量係数）。
    強さ：地平線近くの近似 `F = 2κ(r − r₊)` と座標の置き方
    `r − r₊ = κρ²/2` が与えられた上での主張である。近似の
    導出と滑らかさの要請は含まない。
    仮定：`κ ≠ 0`、`ρ ≠ 0`、`F = 2κ(r − r₊)`、
    `r − r₊ = κρ²/2`。
    結論：`F = (κρ)²` であり、動径方向の係数の比
    `(κρ)²/F` は `1` である -/
theorem xv28_cone_coefficients (F k ρ r rp : ℝ)
    (hk : k ≠ 0) (hρ : ρ ≠ 0)
    (hF : F = 2 * k * (r - rp)) (hr : r - rp = k * ρ ^ 2 / 2) :
    F = (k * ρ) ^ 2 ∧ (k * ρ) ^ 2 / F = 1 := by
  rw [hF, hr]
  exact ⟨CFT.SC.sc_cone k ρ, CFT.SC.sc_cone_flat k ρ hk hρ⟩

/-- 種類：組立て定理（滑らかさの条件と温度）。
    強さ：表面重力 `κ = F′/2` と滑らかさの条件 `κβ = 2π` が
    与えられた上での主張である。滑らかさを要請すること自体と
    第一法則、第三法則は含まない。
    仮定：`F′ ≠ 0`。
    結論：滑らかさの条件は周期 `β = 4π/F′` と同値であり、
    その周期では温度 `1/β` は `F′/(4π)` になる -/
theorem xv28_temperature_iff (F' β : ℝ) (hF : F' ≠ 0) :
    ((F' / 2) * β = 2 * π ↔ β = 4 * π / F')
      ∧ (β = 4 * π / F' → 1 / β = F' / (4 * π)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [eq_div_iff hF]
    linarith [h]
  · rw [h]
    exact CFT.SC.sc_temperature F' hF
  · rw [h, one_div, inv_div]

/-- 種類：組立て定理（第二法則の面積の形）。
    強さ：見かけの地平線に沿った半径の変化率の式
    `(B/r_uv)r_u` が与えられた上での主張である。その式の導出は
    含まない。
    仮定：エネルギーの流入 `B ≥ 0`、`r_uv < 0`、`r_u < 0`、
    半径 `r ≥ 0`。
    結論：面積 `4πr²` の変化率の式 `8πr(B/r_uv)r_u` は
    負にならない -/
theorem xv28_second_law_area (B ruv ru r : ℝ)
    (hB : 0 ≤ B) (hruv : ruv < 0) (hru : ru < 0) (hr : 0 ≤ r) :
    0 ≤ 8 * π * r * (B / ruv * ru) := by
  have h := CFT.SC.sc_second_law B ruv ru hB hruv hru
  exact mul_nonneg (mul_nonneg (by positivity) hr) h

end CFT.ClaimAssemblyXV19
