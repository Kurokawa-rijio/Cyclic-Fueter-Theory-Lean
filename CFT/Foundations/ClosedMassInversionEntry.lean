/-
  閉じた空間の質量、反転対称性の正確な範囲、球対称な理論の入口

  ADM 質量は空間的無限遠での極限として定義される。その構成への入力は、
  面積半径 `R` が無限大へ行く列（空間的無限遠への端）である。閉じた
  空間的切り口では連続な面積半径は最大値を持ち、そのような端は存在
  しない。したがって ADM 質量の構成は入力を持たず、質量は
  Misner–Sharp 質量で述べる。帽子では `m = (4π/3)ρR³`、第一法則は
  `dm/dt = -p dV/dt`、首では `m = ℓ/2`、弱い不連続では質量は跳ばない。

  Kantowski–Sachs 型ミニ超空間の作用密度
  `[-aṙ² - 2rȧṙ + 2ℓ²aẆ²]/N + Na[1 - ℓ²(1 - W²)²/r²]` に対する反転
  `r → ℓ²/r`、`a → ar/ℓ`、ラプスの取り直し `N → Nℓ³/r³` のずれは
  `a[2Ẇ²(ℓ⁴ + r⁴)/(Nℓ²) + N(ℓ² + r²)W²(2 - W²)/r²]` と正確に書ける。
  符号反転が成り立つのはずれが零のときに限る。定数部門 `W = c`、
  `Ẇ = 0` では符号反転は `c = 0` または `c² = 2` と同値である。
  `W² = 2` はポテンシャル単体の例外であり、`Ẇ ≠ 0` では全密度の
  符号反転は成り立たない。さらに `W` の方程式の源 `W(1 - W²)` が
  消える定数部門は `c = 0` と `c² = 1` であり、符号反転の定数部門と
  共通するのは `c = 0` だけである。`0 < W² < 2` では `a > 0`、`N > 0`
  のもとでずれは正であり、`W² > 2` では運動項とポテンシャルのずれが
  打ち消し合う点も存在する。

  球対称な理論の入口については、部門を作用・正準形式・量子の方程式・
  有名な方程式・Dirac 場・熱力学・ダンベル・接合の八つに分け、各部門の
  代表式を部門ごとの命題として定義し、全部門で成り立つことと、部門の
  列挙が尽きていることを述べる。モジュールをまとめて読み込む構成自体は
  import の形であり、定理の主張ではない。
-/
import Mathlib.Tactic
import CFT.Foundations.HeadlineAssemblyYangMillsMassBackreaction
import CFT.Quantum.XV9KIXV23XV29Assembly

open Real Filter

namespace CFT.ClosedMassInversionEntry

/-! ### 空間的無限遠への端と閉じた切り口 -/

/-- 面積半径が無限大へ行く列の存在。空間的無限遠への端の必要条件である。 -/
noncomputable def HasSpatialInfinityEnd {S : Type*} (R : S → ℝ) : Prop :=
  ∃ u : ℕ → S, Tendsto (fun n => R (u n)) atTop atTop

/-- 面積半径が上に有界でないこと。 -/
noncomputable def HasUnboundedAreaRadius {S : Type*} (R : S → ℝ) : Prop :=
  ∀ M : ℝ, ∃ x : S, M < R x

/-- 空間的無限遠への端があれば面積半径は上に有界でない。 -/
theorem unbounded_of_hasSpatialInfinityEnd {S : Type*} {R : S → ℝ}
    (h : HasSpatialInfinityEnd R) : HasUnboundedAreaRadius R := by
  obtain ⟨u, hu⟩ := h
  intro M
  obtain ⟨n, hn⟩ := (hu.eventually_gt_atTop M).exists
  exact ⟨u n, hn⟩

/-- 上に有界な面積半径には空間的無限遠への端はない。 -/
theorem no_end_of_bounded {S : Type*} {R : S → ℝ} {B : ℝ}
    (hB : ∀ x : S, R x ≤ B) : ¬ HasSpatialInfinityEnd R := by
  intro h
  obtain ⟨y, hy⟩ := unbounded_of_hasSpatialInfinityEnd h B
  exact absurd (hB y) (not_le_of_gt hy)

/-- 閉じた切り口では連続な面積半径は最大値を持ち、上に有界でないことはない。 -/
theorem not_unbounded_of_compact {S : Type*} [TopologicalSpace S] [Nonempty S]
    {R : S → ℝ} (hcomp : IsCompact (Set.univ : Set S))
    (hR : Continuous R) : ¬ HasUnboundedAreaRadius R := by
  intro hunb
  obtain ⟨x, -, hxmax⟩ := hcomp.exists_isMaxOn Set.univ_nonempty hR.continuousOn
  obtain ⟨y, hy⟩ := hunb (R x)
  have hle : R y ≤ R x := isMaxOn_iff.mp hxmax y (Set.mem_univ y)
  linarith

/-- 閉じた切り口には空間的無限遠への端はない。ADM 質量の構成は
    無限遠での極限を入力とするため、その入力が存在しない。 -/
theorem no_spatial_infinity_end_of_compact {S : Type*} [TopologicalSpace S]
    [Nonempty S] {R : S → ℝ} (hcomp : IsCompact (Set.univ : Set S))
    (hR : Continuous R) : ¬ HasSpatialInfinityEnd R :=
  fun h => not_unbounded_of_compact hcomp hR
    (unbounded_of_hasSpatialInfinityEnd h)

/-- 帽子の面積半径の形 `ℓ sin(x/ℓ)` は上に有界であり、無限遠への端を持たない。 -/
theorem no_end_cap_profile (l : ℝ) :
    ¬ HasSpatialInfinityEnd (fun x : ℝ => l * sin (x / l)) := by
  apply no_end_of_bounded (B := |l|)
  intro x
  calc l * sin (x / l) ≤ |l * sin (x / l)| := le_abs_self _
    _ = |l| * |sin (x / l)| := abs_mul _ _
    _ ≤ |l| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg l)
    _ = |l| := mul_one _

/-- 質量の組立て：帽子の Misner–Sharp 質量と第一法則、首の質量 `ℓ/2`、
    弱い不連続での質量の連続に加え、閉じた切り口には空間的無限遠への
    端がなく面積半径は上に有界でないこと、帽子の半径の形にも端がない
    ことを述べる。閉じた切り口であることと面積半径の連続性は同定として
    型に明示する。ADM 質量そのものの定義との対応は、無限遠での極限と
    いう定義の読みであり、ここでは端の不存在として述べる。 -/
theorem x4_closed_mass_assembly {S : Type*} [TopologicalSpace S] [Nonempty S]
    (R : S → ℝ) (hcomp : IsCompact (Set.univ : Set S)) (hR : Continuous R)
    (a : ℝ → ℝ) (ad C χ t ρ l : ℝ)
    (r ru rv Om r' ru' rv' Om' : ℝ)
    (ha : HasDerivAt a ad t) (h0 : a t ≠ 0)
    (hF : ad ^ 2 + 1 = 8 * π / 3 * ρ * a t ^ 2)
    (h1 : r = r') (h2 : ru = ru') (h3 : rv = rv') (h4 : Om = Om') :
    (a t * sin χ / 2 * (1 - (-(ad ^ 2 * sin χ ^ 2) + cos χ ^ 2))
        = 4 * π / 3 * ρ * (a t * sin χ) ^ 3
      ∧ HasDerivAt (fun s => 4 * π / 3 * (C / a s ^ 4) * (a s * sin χ) ^ 3)
          (-((C / a t ^ 4) / 3)
            * (4 * π * (a t * sin χ) ^ 2 * (ad * sin χ))) t
      ∧ HasDerivAt (fun s => 4 * π / 3 * (a s * sin χ) ^ 3)
          (4 * π * (a t * sin χ) ^ 2 * (ad * sin χ)) t
      ∧ CFT.Unify.msMass l 0 rv Om = l / 2
      ∧ CFT.Unify.msMass l ru 0 Om = l / 2
      ∧ CFT.Unify.msMass r ru rv Om - CFT.Unify.msMass r' ru' rv' Om' = 0)
    ∧ ¬ HasSpatialInfinityEnd R
    ∧ ¬ HasUnboundedAreaRadius R
    ∧ ¬ HasSpatialInfinityEnd (fun x : ℝ => l * sin (x / l)) :=
  ⟨CFT.HeadlineAssemblyYangMillsMassBackreaction.x4_mass_assembly
      a ad C χ t ρ l r ru rv Om r' ru' rv' Om' ha h0 hF h1 h2 h3 h4,
    no_spatial_infinity_end_of_compact hcomp hR,
    not_unbounded_of_compact hcomp hR,
    no_end_cap_profile l⟩

/-! ### 反転のずれの正確な形 -/

/-- Kantowski–Sachs 型ミニ超空間の運動項。 -/
noncomputable def ksKinetic (a r ad rd Wd l : ℝ) : ℝ :=
  -a * rd ^ 2 - 2 * r * ad * rd + 2 * l ^ 2 * a * Wd ^ 2

/-- Kantowski–Sachs 型ミニ超空間のポテンシャル。 -/
noncomputable def ksPotential (a r W l : ℝ) : ℝ :=
  a * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)

/-- 作用密度 `運動項 / N + N · ポテンシャル`。 -/
noncomputable def ksDensity (a r ad rd W Wd l N : ℝ) : ℝ :=
  ksKinetic a r ad rd Wd l / N + N * ksPotential a r W l

/-- 反転 `r → ℓ²/r`、`a → ar/ℓ` とラプスの取り直し `N → Nℓ³/r³` の後の密度。
    `W` は変えず、微分は `ȧ → (ȧr + aṙ)/ℓ`、`ṙ → -ℓ²ṙ/r²` と移る。 -/
noncomputable def invertedDensity (a r ad rd W Wd l N : ℝ) : ℝ :=
  ksDensity (a * r / l) (l ^ 2 / r) ((ad * r + a * rd) / l)
    (-(l ^ 2 * rd / r ^ 2)) W Wd l (N * l ^ 3 / r ^ 3)

/-- 反転による符号反転からのずれの正確な形。ずれは `Ẇ` の運動項からの
    部分と、`W²(2 - W²)` に比例するポテンシャルからの部分の和である。 -/
theorem ks_inversion_defect (a r ad rd W Wd l N : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (hN : N ≠ 0) :
    invertedDensity a r ad rd W Wd l N + ksDensity a r ad rd W Wd l N
      = a * (2 * Wd ^ 2 * (l ^ 4 + r ^ 4) / (N * l ^ 2)
          + N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) / r ^ 2) := by
  unfold invertedDensity ksDensity ksKinetic ksPotential
  field_simp
  ring

/-- `Ẇ = 0` で `W = 0` または `W² = 2` なら、反転で密度は符号だけ変わる。 -/
theorem ks_inversion_sign_flip (a r ad rd W l N : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (hN : N ≠ 0)
    (hW : W = 0 ∨ W ^ 2 = 2) :
    invertedDensity a r ad rd W 0 l N = -ksDensity a r ad rd W 0 l N := by
  have h := ks_inversion_defect a r ad rd W 0 l N hr hl hN
  rcases hW with hW | hW
  · rw [hW] at h ⊢
    simp at h
    linarith
  · have hzero : W ^ 2 * (2 - W ^ 2) = 0 := by rw [hW]; norm_num
    have hz : N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) / r ^ 2 = 0 := by
      have hz' : N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) = 0 := by
        linear_combination (N * (l ^ 2 + r ^ 2)) * hzero
      rw [hz', zero_div]
    simp [hz] at h
    linarith

/-- `0 < W² < 2`、`a > 0`、`N > 0` ではずれは正であり、符号反転は
    `Ẇ` の値によらず成り立たない。 -/
theorem ks_inversion_defect_pos (a r ad rd W Wd l N : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (ha : 0 < a) (hN : 0 < N)
    (hW : W ≠ 0) (hW2 : W ^ 2 < 2) :
    0 < invertedDensity a r ad rd W Wd l N + ksDensity a r ad rd W Wd l N := by
  rw [ks_inversion_defect a r ad rd W Wd l N hr hl hN.ne']
  have hkin : 0 ≤ 2 * Wd ^ 2 * (l ^ 4 + r ^ 4) / (N * l ^ 2) := by
    apply div_nonneg _ (mul_nonneg hN.le (sq_nonneg l))
    positivity
  have hpot : 0 < N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) / r ^ 2 := by
    apply div_pos _ (sq_pos_of_ne_zero hr)
    exact mul_pos (mul_pos (mul_pos hN
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hl) (sq_nonneg r)))
      (sq_pos_of_ne_zero hW)) (by linarith)
  exact mul_pos ha (add_pos_of_nonneg_of_pos hkin hpot)

/-- `W² = 2` でも `Ẇ ≠ 0` なら全密度の符号反転は成り立たない。
    ポテンシャル単体の例外は運動項には及ばない。 -/
theorem ks_inversion_sqrt_two_wd_ne_zero (a r ad rd W Wd l N : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (ha : 0 < a) (hN : 0 < N)
    (hW : W ^ 2 = 2) (hWd : Wd ≠ 0) :
    invertedDensity a r ad rd W Wd l N ≠ -ksDensity a r ad rd W Wd l N := by
  have h := ks_inversion_defect a r ad rd W Wd l N hr hl hN.ne'
  have hzero : W ^ 2 * (2 - W ^ 2) = 0 := by rw [hW]; norm_num
  have hpos : 0 < a * (2 * Wd ^ 2 * (l ^ 4 + r ^ 4) / (N * l ^ 2)
      + N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) / r ^ 2) := by
    have hz : N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) / r ^ 2 = 0 := by
      have hz' : N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) = 0 := by
        linear_combination (N * (l ^ 2 + r ^ 2)) * hzero
      rw [hz', zero_div]
    rw [hz, add_zero]
    apply mul_pos ha
    apply div_pos _ (mul_pos hN (sq_pos_of_ne_zero hl))
    have hl4 : 0 < l ^ 4 := by
      have h := sq_pos_of_ne_zero (pow_ne_zero 2 hl)
      have e : (l ^ 2) ^ 2 = l ^ 4 := by ring
      linarith
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hWd))
      (add_pos_of_pos_of_nonneg hl4 (by positivity))
  intro hflip
  rw [hflip] at h
  simp at h
  rcases h with rfl | h2
  · exact lt_irrefl 0 ha
  · rw [h2, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- 字面の「`W ≠ 0` では成り立たない」への反例：`W = √2`、`Ẇ = 0` では
    符号反転が成り立つ。 -/
theorem ks_inversion_sqrt_two_counterexample (a r ad rd l N : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (hN : N ≠ 0) :
    invertedDensity a r ad rd (Real.sqrt 2) 0 l N
      = -ksDensity a r ad rd (Real.sqrt 2) 0 l N :=
  ks_inversion_sign_flip a r ad rd (Real.sqrt 2) l N hr hl hN
    (Or.inr (Real.sq_sqrt (by norm_num)))

/-- `W² > 2` では運動項とポテンシャルのずれが打ち消し合う点がある。
    `a = r = ℓ = N = 1`、`W = 2`、`Ẇ = 2` では符号反転が偶然に成り立つ。 -/
theorem ks_inversion_cancellation_example :
    invertedDensity 1 1 0 0 2 2 1 1 = -ksDensity 1 1 0 0 2 2 1 1 := by
  linear_combination ks_inversion_defect 1 1 0 0 2 2 1 1
    (by norm_num) (by norm_num) (by norm_num)

/-- 定数部門 `W = c`、`Ẇ = 0` で符号反転が全ての `a, r, N` に対して
    成り立つのは `c = 0` または `c² = 2` のときに限る。 -/
theorem ks_constant_sector_sign_flip_iff (c : ℝ) :
    (∀ a r N : ℝ, r ≠ 0 → N ≠ 0 →
        invertedDensity a r 0 0 c 0 1 N = -ksDensity a r 0 0 c 0 1 N)
      ↔ c = 0 ∨ c ^ 2 = 2 := by
  constructor
  · intro h
    have hflip := h 1 1 1 (by norm_num) (by norm_num)
    have hdef := ks_inversion_defect 1 1 0 0 c 0 1 1
      (by norm_num) (by norm_num) (by norm_num)
    have key : (2 : ℝ) * c ^ 2 * (2 - c ^ 2) = 0 := by
      linear_combination hflip - hdef
    rcases mul_eq_zero.mp key with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · norm_num at h2
      · exact Or.inl ((pow_eq_zero_iff two_ne_zero).mp h2)
    · exact Or.inr (by linarith)
  · intro hc a r N hr hN
    exact ks_inversion_sign_flip a r 0 0 c 1 N hr (by norm_num) hN hc

/-- `W` が定数 `c` のとき運動方程式 `Ẅ` の源の因子は `c(1 - c²)` であり、
    これが消えるのは `c = 0` または `c² = 1` のときに限る。 -/
theorem w_source_zero_iff (c : ℝ) :
    c * (1 - c ^ 2) = 0 ↔ c = 0 ∨ c ^ 2 = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (rfl | h)
    · simp
    · rw [h]; norm_num

/-- 定数部門が符号反転と `W` の方程式の源の消滅をともにみたすのは
    `c = 0` のときに限る。`c² = 2` の部門は作用の符号反転だけの例外で、
    力学的に不変な部門ではない。 -/
theorem ks_constant_sector_flip_and_source (c : ℝ) :
    (c = 0 ∨ c ^ 2 = 2) ∧ c * (1 - c ^ 2) = 0 ↔ c = 0 := by
  constructor
  · rintro ⟨hflip, hsource⟩
    rw [w_source_zero_iff] at hsource
    rcases hflip with rfl | h2
    · rfl
    · rcases hsource with rfl | h1
      · norm_num at h2
      · linarith
  · rintro rfl
    exact ⟨Or.inl rfl, by simp⟩

/-- 反転の正確な範囲の組立て：ずれの公式、符号反転が成り立つ定数部門の
    分類、`0 < W² < 2` での不成立、`W = √2` の反例と `Ẇ ≠ 0` での
    不成立、打ち消しの例、力学的に不変な定数部門が `W = 0` だけである
    こと、および運動項・ポテンシャルのスケーリングと地平線の入れ替えを
    述べる。`sl(2, ℝ)` との関係は問いとして立たないという判断であり、
    定理の主張には含めない。 -/
theorem xv9i_inversion_exact_range (a r ad rd l W : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) :
    (∀ Wd N : ℝ, N ≠ 0 →
        invertedDensity a r ad rd W Wd l N + ksDensity a r ad rd W Wd l N
          = a * (2 * Wd ^ 2 * (l ^ 4 + r ^ 4) / (N * l ^ 2)
              + N * (l ^ 2 + r ^ 2) * W ^ 2 * (2 - W ^ 2) / r ^ 2))
    ∧ (∀ c : ℝ,
        (∀ a' r' N : ℝ, r' ≠ 0 → N ≠ 0 →
            invertedDensity a' r' 0 0 c 0 1 N
              = -ksDensity a' r' 0 0 c 0 1 N)
          ↔ c = 0 ∨ c ^ 2 = 2)
    ∧ (∀ c : ℝ, (c = 0 ∨ c ^ 2 = 2) ∧ c * (1 - c ^ 2) = 0 ↔ c = 0)
    ∧ (0 < a → ∀ N : ℝ, 0 < N → W ≠ 0 → W ^ 2 < 2 → ∀ Wd : ℝ,
        invertedDensity a r ad rd W Wd l N
          ≠ -ksDensity a r ad rd W Wd l N)
    ∧ (∀ N : ℝ, N ≠ 0 →
        invertedDensity a r ad rd (Real.sqrt 2) 0 l N
          = -ksDensity a r ad rd (Real.sqrt 2) 0 l N)
    ∧ (0 < a → ∀ N Wd : ℝ, 0 < N → Wd ≠ 0 →
        invertedDensity a r ad rd (Real.sqrt 2) Wd l N
          ≠ -ksDensity a r ad rd (Real.sqrt 2) Wd l N)
    ∧ invertedDensity 1 1 0 0 2 2 1 1 = -ksDensity 1 1 0 0 2 2 1 1
    ∧ ((- (a * r / l) * (-(l ^ 2 * rd / r ^ 2)) ^ 2
          - 2 * (l ^ 2 / r) * ((ad * r + a * rd) / l)
            * (-(l ^ 2 * rd / r ^ 2))
        = -(l ^ 3 / r ^ 3) * (-a * rd ^ 2 - 2 * r * ad * rd))
      ∧ ((a * r / l) * (1 - l ^ 2 / (l ^ 2 / r) ^ 2)
        = -(r ^ 3 / l ^ 3) * (a * (1 - l ^ 2 / r ^ 2)))
      ∧ (∀ M : ℝ,
          (1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2)
            = (r ^ 2 / l ^ 2) * (1 - 2 * M / r + l ^ 2 / r ^ 2)
          ∧ ((1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2) = 0
            ↔ (1 - 2 * M / r + l ^ 2 / r ^ 2) = 0))) := by
  have hxv := CFT.XV9KIXV23XV29Assembly.xv9i_inversion_action a r ad rd l W hr hl
  refine ⟨fun Wd N hN => ks_inversion_defect a r ad rd W Wd l N hr hl hN,
    fun c => ks_constant_sector_sign_flip_iff c,
    fun c => ks_constant_sector_flip_and_source c, ?_, ?_, ?_,
    ks_inversion_cancellation_example,
    ⟨hxv.1, hxv.2.1, hxv.2.2.2.2.2.1⟩⟩
  · intro ha N hN hW hW2 Wd hflip
    have hpos := ks_inversion_defect_pos a r ad rd W Wd l N hr hl ha hN hW hW2
    rw [hflip] at hpos
    simp at hpos
  · intro N hN
    exact ks_inversion_sqrt_two_counterexample a r ad rd l N hr hl hN
  · intro ha N Wd hN hWd
    exact ks_inversion_sqrt_two_wd_ne_zero a r ad rd (Real.sqrt 2) Wd l N
      hr hl ha hN (Real.sq_sqrt (by norm_num)) hWd

/-! ### 球対称な理論の入口の部門 -/

/-- 球対称な理論の部門：作用、正準形式、量子の方程式、有名な方程式、
    Dirac 場、熱力学、ダンベル、接合。 -/
inductive SphericalDepartment where
  | action
  | canonical
  | quantum
  | famous
  | dirac
  | thermo
  | dumbbell
  | junction
deriving DecidableEq

/-- 入口の代表式に現れる量と、三つの運動方程式の形という同定。 -/
structure SphericalEntryParams where
  r : ℝ
  ru : ℝ
  rv : ℝ
  ruv : ℝ
  Om : ℝ
  Omu : ℝ
  Omv : ℝ
  Omuv : ℝ
  W : ℝ
  Wuv : ℝ
  l : ℝ
  a : ℝ
  ad : ℝ
  rd : ℝ
  Wd : ℝ
  c : ℝ
  r1 : ℝ
  r2 : ℝ
  L : ℝ
  L1 : ℝ
  PL : ℝ
  PL1 : ℝ
  Pr : ℝ
  a1 : ℝ
  a2 : ℝ
  b1 : ℝ
  b2 : ℝ
  mu : ℝ
  Fp : ℝ
  x : ℝ
  rS : ℝ
  WS : ℝ
  hr : r ≠ 0
  hO : Om ≠ 0
  ha : a ≠ 0
  hl : 0 < l
  hL : L ≠ 0
  hFp : Fp ≠ 0
  hx0 : 0 < x
  hx1 : x < π * l
  h1 : ruv = 2⁻¹ * Om * (l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r
  h2 : Wuv = 2⁻¹ * Om * W * (1 - W ^ 2) / r ^ 2
  h3 : Omuv = Omu * Omv / Om - 2 * Om * ruv / r
    - Om ^ 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4

/-- 各部門の代表式。 -/
noncomputable def sphericalRepresentative (p : SphericalEntryParams) :
    SphericalDepartment → Prop
  | .action =>
      2 * (2 * p.r * p.ruv + 2 * p.ru * p.rv) + 2 * p.Om
          - 2 * p.l ^ 2 * p.Om * (1 - p.W ^ 2) ^ 2 / p.r ^ 2 = 0
        ∧ -16 * p.l ^ 2 * p.Wuv
          + 8 * p.l ^ 2 * p.Om * p.W * (1 - p.W ^ 2) / p.r ^ 2 = 0
        ∧ 4 * p.r * (p.Omuv / p.Om - p.Omu * p.Omv / p.Om ^ 2) + 8 * p.ruv
            + 4 * p.l ^ 2 * p.Om * (1 - p.W ^ 2) ^ 2 / p.r ^ 3 = 0
  | .canonical =>
      p.PL * p.PL1 / p.r - p.PL ^ 2 * p.r1 / (2 * p.r ^ 2)
          + p.r1 / 2 * (1 - p.r1 ^ 2 / p.L ^ 2)
          - p.r * p.r1 * p.r2 / p.L ^ 2 + p.r * p.r1 ^ 2 * p.L1 / p.L ^ 3
        = -(p.r1 / p.L) * (-p.Pr * p.PL / p.r + p.L * p.PL ^ 2 / (2 * p.r ^ 2)
            + p.r * p.r2 / p.L - p.r * p.r1 * p.L1 / p.L ^ 2
            + p.r1 ^ 2 / (2 * p.L) - p.L / 2)
          - (p.PL / (p.r * p.L)) * (p.Pr * p.r1 - p.L * p.PL1)
  | .quantum =>
      -(-2 * p.c * p.r * p.rd) * (-2 * p.c * (p.a * p.rd + p.r * p.ad))
          / (2 * p.r)
        + p.a * (-2 * p.c * p.r * p.rd) ^ 2 / (4 * p.r ^ 2)
        + (4 * p.c * p.l ^ 2 * p.a * p.Wd) ^ 2 / (8 * p.l ^ 2 * p.a)
      = p.c ^ 2 * (-p.a * p.rd ^ 2 - 2 * p.r * p.ad * p.rd
          + 2 * p.l ^ 2 * p.a * p.Wd ^ 2)
  | .famous =>
      ∀ M : ℝ, (1 - 2 * M / p.r + p.l ^ 2 / p.r ^ 2)
        + p.r * (2 * M / p.r ^ 2 - 2 * p.l ^ 2 / p.r ^ 3) = 1 - p.l ^ 2 / p.r ^ 2
  | .dirac =>
      2 * (p.a1 * (p.mu * p.b2) + p.a2 * (-(p.mu * p.b1)))
        + 2 * (p.b1 * (p.mu * p.a2) + p.b2 * (-(p.mu * p.a1))) = 0
  | .thermo => p.Fp / 2 * (4 * π / p.Fp) = 2 * π
  | .dumbbell =>
      p.rS * (p.r * p.rS * p.WS ^ 2 + 2 * p.W * p.WS * (1 - p.W ^ 2)
          + (1 - p.W ^ 2) ^ 2 * p.rS / p.r)
        = ((p.r * p.rS * p.WS + p.W * (1 - p.W ^ 2)) ^ 2
          + (1 - p.W ^ 2) ^ 2 * (p.rS ^ 2 - p.W ^ 2)) / p.r
  | .junction => p.l * sin (p.x / p.l) = p.l ↔ p.x = π * p.l / 2

/-- 部門の列挙は尽きている。 -/
theorem sphericalDepartment_cases (d : SphericalDepartment) :
    d = .action ∨ d = .canonical ∨ d = .quantum ∨ d = .famous
      ∨ d = .dirac ∨ d = .thermo ∨ d = .dumbbell ∨ d = .junction := by
  cases d <;> simp

/-- 全部門の代表式が成り立つ。 -/
theorem spherical_entry_all_departments (p : SphericalEntryParams) :
    ∀ d : SphericalDepartment, sphericalRepresentative p d := by
  have h := CFT.XV9KIXV23XV29Assembly.xv29_spherical_theory_entry
    p.r p.ru p.rv p.ruv p.Om p.Omu p.Omv p.Omuv p.W p.Wuv p.l
    p.a p.ad p.rd p.Wd p.c p.r1 p.r2 p.L p.L1 p.PL p.PL1 p.Pr
    p.a1 p.a2 p.b1 p.b2 p.mu p.Fp p.x p.rS p.WS
    p.hr p.hO p.ha p.hl p.hL p.hFp p.hx0 p.hx1 p.h1 p.h2 p.h3
  intro d
  cases d
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

/-- 全部門で成り立つことは、八部門の代表式の連言と同値である。 -/
theorem spherical_entry_iff_conjunction (p : SphericalEntryParams) :
    (∀ d : SphericalDepartment, sphericalRepresentative p d)
      ↔ sphericalRepresentative p .action
        ∧ sphericalRepresentative p .canonical
        ∧ sphericalRepresentative p .quantum
        ∧ sphericalRepresentative p .famous
        ∧ sphericalRepresentative p .dirac
        ∧ sphericalRepresentative p .thermo
        ∧ sphericalRepresentative p .dumbbell
        ∧ sphericalRepresentative p .junction := by
  constructor
  · intro h
    exact ⟨h .action, h .canonical, h .quantum, h .famous, h .dirac,
      h .thermo, h .dumbbell, h .junction⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ d
    cases d
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8

/-- 入口の組立て：全部門の代表式、部門の列挙が尽きていること、全部門で
    成り立つことと連言の同値を述べる。部門の分け方と代表式の選択は
    定義として置き、モジュールをまとめて読み込む構成自体は定理の主張に
    含めない。残る入力は三つの運動方程式の形という同定である。 -/
theorem xv29_spherical_entry_assembly (p : SphericalEntryParams) :
    (∀ d : SphericalDepartment, sphericalRepresentative p d)
    ∧ (∀ d : SphericalDepartment,
        d = .action ∨ d = .canonical ∨ d = .quantum ∨ d = .famous
          ∨ d = .dirac ∨ d = .thermo ∨ d = .dumbbell ∨ d = .junction)
    ∧ ((∀ d : SphericalDepartment, sphericalRepresentative p d)
        ↔ sphericalRepresentative p .action
          ∧ sphericalRepresentative p .canonical
          ∧ sphericalRepresentative p .quantum
          ∧ sphericalRepresentative p .famous
          ∧ sphericalRepresentative p .dirac
          ∧ sphericalRepresentative p .thermo
          ∧ sphericalRepresentative p .dumbbell
          ∧ sphericalRepresentative p .junction) :=
  ⟨spherical_entry_all_departments p, sphericalDepartment_cases,
    spherical_entry_iff_conjunction p⟩

end CFT.ClosedMassInversionEntry
