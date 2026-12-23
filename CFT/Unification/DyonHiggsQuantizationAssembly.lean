/-
  dyon の首、Higgs 場のある帽子と首、縮約した作用とゲージの数え方の組立て

  磁荷と電荷をともに持つ首では、有効ポテンシャルはアトラクターで
  最小値 `2pq` を取り、`E·B` に比例する量は消えず、電場による
  有効質量の負のずれを入れても BF 限界との差は `3/4` 以上に保たれる。
  Higgs 場については、帽子の解 `W = cos χ` の残差が消えるのは
  対称な相 `h = 0` のときに限る一方、`W = 0` の首は真空の値
  `h = v` の一様な Higgs 場の方程式をみたし、そのポテンシャルは
  消える。対称な相ではポテンシャル `λv⁴/4` が残る。
  球対称に縮約した作用の密度は半径の波動の形 `6r(r_ηη − r_χχ)` で
  あり、その消滅と符号は波動方程式の側で決まる。ゲージの摂動
  `cos χ sin χ` は `k = 2` のモード `½ sin 2χ` で、三つの生成子が
  除く位相空間の次元は三つの振動子の分に一致する。

  有効ポテンシャルと `E·B` の表示、電場による有効質量のずれの公式、
  Higgs 質量項を含む場の方程式の導出、拘束による局所自由度の排除と
  量子論の状態の一意性、Wheeler–DeWitt 方程式の解の形は、ここでは
  扱わない。それらは入力として残るか、この組立ての外にある。
-/
import CFT.Junction.RealFunctionClosings
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.OmegaLastItems

open Real

namespace CFT.DyonHiggsQuantization

/-- 種類：組立て定理（dyon の首のアトラクター、`E·B` の非消滅、
    BF 限界の破れの持続）。
    強さ：有効ポテンシャルの表示 `p²/x + q²x`（`x = e^{2φ}`）、
    `E·B` が係数 `c ≠ 0` を介して `pq/r⁴` に比例すること、
    電場による有効質量のずれが `m²ℓ² = −1` から `−1 − y²` への
    ずれであることは入力とする。ディラトンの方程式からの
    有効ポテンシャルの導出、カイラルアノマリーの式、ずれの公式
    そのものの導出は型に含めない。
    仮定：`0 < p`、`0 < q`、`r ≠ 0`、`c ≠ 0`。
    結論：有効ポテンシャルは `x > 0` で `2pq` 以上であり、等号は
    アトラクター `x = p/q` のときに限る。`c · pq/r⁴ ≠ 0`。
    ずれた有効質量 `−1 − y²` は BF 限界 `−1/4` を下回り、その差は
    `3/4` 以上である。 -/
theorem xi5_dyon_neck_assembly (p q r c y : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : r ≠ 0) (hc : c ≠ 0) :
    (∀ x : ℝ, 0 < x →
        2 * p * q ≤ p ^ 2 / x + q ^ 2 * x
          ∧ (p ^ 2 / x + q ^ 2 * x = 2 * p * q ↔ x = p / q))
      ∧ c * (p * q / r ^ 4) ≠ 0
      ∧ (-1 : ℝ) - y ^ 2 < -1 / 4
      ∧ 3 / 4 ≤ (-1 / 4 : ℝ) - ((-1 : ℝ) - y ^ 2) := by
  refine ⟨fun x hx => CFT.OC.oc_attractor p q x hq hx, ?_,
    CFT.RR.rr_dyon_bf y, by nlinarith [sq_nonneg y]⟩
  exact mul_ne_zero hc (CFT.OC.oc_EB p q r hp.ne' hq.ne' hr)

/-- 種類：組立て定理（Higgs 質量項のある帽子の排他と、首の両立）。
    強さ：共形の枠の Yang–Mills 方程式の残差の式と、一様な
    Higgs 場の方程式の式を入力とする代数的な主張。場の方程式
    そのものの導出、首が重力を含めて厳密な解であること、
    ポテンシャルが宇宙定数として働くことの同定は型に含めない。
    仮定：`sin χ ≠ 0`、`Ω ≠ 0`、`m ≠ 0`、`cos χ ≠ 0`、`v ≠ 0`、
    `r ≠ 0`、`0 < lam`。
    結論：`W = cos χ` の残差が `0` になるのは `h = 0` のときに
    限る。`W = 0` は真空の値 `h = v` の一様な Higgs 場の方程式を
    みたし、`W = cos χ` はみたさない。ポテンシャルは `h = v` で
    消え、`h = 0` では正の値 `λv⁴/4` を取る。 -/
theorem xi7_higgs_cap_neck_assembly (Ω m h χ lam v r : ℝ)
    (hS : sin χ ≠ 0) (hΩ : Ω ≠ 0) (hm : m ≠ 0) (hc : cos χ ≠ 0)
    (hv : v ≠ 0) (hr : r ≠ 0) (hlam : 0 < lam) :
    (-0 + -cos χ + cos χ * (1 - cos χ ^ 2) / sin χ ^ 2
        - Ω ^ 2 * m ^ 2 * h ^ 2 * cos χ = 0 ↔ h = 0)
      ∧ (-2 * (0 : ℝ) ^ 2 * v / r ^ 2 - lam * (v ^ 2 - v ^ 2) * v = 0)
      ∧ (-2 * cos χ ^ 2 * v / r ^ 2 - lam * (v ^ 2 - v ^ 2) * v ≠ 0)
      ∧ lam / 4 * (v ^ 2 - v ^ 2) ^ 2 = 0
      ∧ lam / 4 * ((0 : ℝ) ^ 2 - v ^ 2) ^ 2 = lam * v ^ 4 / 4
      ∧ 0 < lam * v ^ 4 / 4 := by
  have hres := CFT.RR.rr_higgs_cap_residual Ω m h χ hS
  refine ⟨⟨fun h0 => by
      by_contra hh
      exact CFT.RR.rr_higgs_cap_nonzero Ω m h χ hΩ hm hh hc
        (by rw [← hres]; exact h0),
    fun hh => by rw [hres, hh]; simp⟩, by simp,
    fun heq => hc (CFT.OC.oc_higgs_vev (cos χ) v r lam hv hr heq),
    by simp, CFT.OC.oc_higgs_sym lam v, ?_⟩
  have hv4 : 0 < v ^ 4 := by positivity
  linarith [mul_pos hlam hv4]

/-- 種類：組立て定理（縮約した作用の密度、ゲージのモードと数え方）。
    強さ：点ごとの代数的な恒等式。`S = sin χ`、`C = cos χ` とし、
    `□̂Ω` の値は `−Ω_ηη + Ω_χχ + 2(C/S)Ω_χ`、半径の二階微分は
    `r_ηη = Ω_ηη S`、`r_χχ = Ω_χχ S + 2Ω_χ C − Ω S` と置く。
    作用の積分表示、拘束による局所自由度の排除、量子論の状態の
    一意性、Wheeler–DeWitt 方程式の解の形、結合定数の量子化の
    有無は型に含めない。
    仮定：`S ≠ 0`、`0 < Ω₀ · S`（半径 `r = Ω₀ sin χ` が正）。
    結論：密度 `sin²χ(6Ω² − 6Ω□̂Ω)` は `6r(r_ηη − r_χχ)` に等しく、
    その消滅は波動方程式 `r_ηη − r_χχ = 0` と、非正であることは
    `r_ηη − r_χχ ≤ 0` と同値である。ゲージの摂動 `cos χ sin χ` は
    `½ sin 2χ` で、三つの生成子が除く次元 `2 · 3` は三つの
    振動子の `2 + 2 + 2` に一致する。 -/
theorem xv8_reduced_gauge_assembly (S C Ω0 Ωc Ωcc Ωee χ : ℝ)
    (hS : S ≠ 0) (hr : 0 < Ω0 * S) :
    S ^ 2 * (6 * Ω0 ^ 2 - 6 * Ω0 * (-Ωee + Ωcc + 2 * (C / S) * Ωc))
        = 6 * (Ω0 * S) * ((Ωee * S) - (Ωcc * S + 2 * Ωc * C - Ω0 * S))
      ∧ (S ^ 2 * (6 * Ω0 ^ 2 - 6 * Ω0 * (-Ωee + Ωcc + 2 * (C / S) * Ωc)) = 0
          ↔ (Ωee * S) - (Ωcc * S + 2 * Ωc * C - Ω0 * S) = 0)
      ∧ (S ^ 2 * (6 * Ω0 ^ 2 - 6 * Ω0 * (-Ωee + Ωcc + 2 * (C / S) * Ωc)) ≤ 0
          ↔ (Ωee * S) - (Ωcc * S + 2 * Ωc * C - Ω0 * S) ≤ 0)
      ∧ cos χ * sin χ = sin (2 * χ) / 2
      ∧ 2 * 3 = 2 + 2 + 2 := by
  have hden : S ^ 2 * (6 * Ω0 ^ 2 - 6 * Ω0 * (-Ωee + Ωcc + 2 * (C / S) * Ωc))
      = 6 * (Ω0 * S) * ((Ωee * S) - (Ωcc * S + 2 * Ωc * C - Ω0 * S)) :=
    CFT.OL.ol_reduced_action S Ω0 (-Ωee + Ωcc + 2 * (C / S) * Ωc)
      (Ωee * S) (Ωcc * S + 2 * Ωc * C - Ω0 * S)
      (CFT.OQ.oq_radius_wave S C Ω0 Ωc Ωcc Ωee hS)
  have hcoeff : (0 : ℝ) < 6 * (Ω0 * S) := by positivity
  refine ⟨hden, ?_, ?_, CFT.OL.ol_gauge_k2 χ, CFT.OL.ol_gauge_count⟩
  · rw [hden]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hcoeff.ne'
    · intro h
      rw [h, mul_zero]
  · rw [hden]
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      exact absurd h (not_le.mpr (mul_pos hcoeff hcon))
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff.le h
end CFT.DyonHiggsQuantization
