/-
  β 関数の項の密度の分類、帽子の反作用の比の閾値、首の反作用の
  符号の分類と正の解の一意性、楕円体変形の厳密な局所最小

  背景場の項では、跡を与えた保存則の解が定数 `κ` を用いた
  `(κ - 6 * c * log a) / a ^ 4` の形に限ることと、その `κ` が
  一意であることを示す。帽子では、反作用の比の大きさが古典の
  輻射と等しくなる閾値を、比が 1 より大きい場合・等しい場合・
  小さい場合に分けて与える。
  首では、反作用の方程式について、摂動の符号に応じて球の半径が
  縮む・変わらない・広がるという三分法、負の摂動が大きすぎる
  場合に解が存在しないこと、正の摂動では正の解が一意である
  ことを示す。
  楕円体変形では、2 次の係数の符号が厳密な局所最小・局所最大を
  決めることを一般の係数について示し、係数 `99 / 250` の場合に
  定量的な下界つきの厳密な局所最小を得る。

  ここで示さない段：トレースアノマリーそのものの導出、状態の項の
  分類、第一変分の公式、楕円体族と共形族の 1 次の方向の一致、
  摂動展開の存在、スペクトルの微分同相不変性。いずれも入力として
  型に明示する。
-/
import CFT.Quantum.FwBetaNeckAssembly
import CFT.Geometry.EllipsoidSecondOrderAssembly

open Real Set Filter Topology

namespace CFT.BetaNeckEllipsoidClassification

/-! ### β 関数の項：密度の分類と帽子の比の閾値 -/

/-- 種類：組立て定理（保存則の解の分類の完全性と定数の一意性）。
    強さ：跡の係数 `c` を入力として置く範囲まで。トレース
    アノマリーそのものの導出は含まない。保存則を満たす密度は
    すべて、ただ一つの定数 `κ` による
    `(κ - 6 * c * log a) / a ^ 4` の形である。
    仮定：区間が空でないこと、区間で `a` が微分可能で正である
    こと、密度 `ρ` が跡 `6 * c / a ^ 4` の保存則を満たすこと。
    結論：`ρ` を区間上でその形に表す定数 `κ` がただ一つ存在する。 -/
theorem beta_density_exists_unique (c : ℝ) (a ad ρ : ℝ → ℝ) (t0 t1 : ℝ)
    (hne : ∃ t, t ∈ Icc t0 t1)
    (ha : ∀ t ∈ Icc t0 t1, HasDerivAt a (ad t) t)
    (hpos : ∀ t ∈ Icc t0 t1, 0 < a t)
    (hρ : ∀ t ∈ Icc t0 t1,
      HasDerivAt ρ (-(ad t / a t) * (4 * ρ t + 6 * c / a t ^ 4)) t) :
    ∃! κ, ∀ t ∈ Icc t0 t1, ρ t = CFT.NeckQuantum.rhoB κ c a t := by
  set κ : ℝ := a t0 ^ 4 * (ρ t0 - CFT.NeckQuantum.rhoB 0 c a t0) with hκ
  have hex : ∀ t ∈ Icc t0 t1, ρ t = CFT.NeckQuantum.rhoB κ c a t := by
    intro t ht
    have huniq := CFT.NeckQuantum.rho_beta_unique 0 c a ad ρ t0 t1
      ha hpos hρ t ht
    have hat : a t ≠ 0 := (hpos t ht).ne'
    have hdiff : ρ t - CFT.NeckQuantum.rhoB 0 c a t = κ / a t ^ 4 := by
      rw [eq_div_iff (pow_ne_zero 4 hat), mul_comm]
      exact huniq
    have hsplit : CFT.NeckQuantum.rhoB κ c a t
        = CFT.NeckQuantum.rhoB 0 c a t + κ / a t ^ 4 := by
      simp only [CFT.NeckQuantum.rhoB]
      rw [← add_div]
      congr 1
      ring
    rw [hsplit]
    linarith
  refine ⟨κ, hex, ?_⟩
  intro κ' hκ'
  obtain ⟨t, ht⟩ := hne
  have hat : a t ≠ 0 := (hpos t ht).ne'
  have heq : CFT.NeckQuantum.rhoB κ' c a t = CFT.NeckQuantum.rhoB κ c a t := by
    rw [← hκ' t ht, ← hex t ht]
  simp only [CFT.NeckQuantum.rhoB] at heq
  have hcross := (div_eq_div_iff (pow_ne_zero 4 hat)
    (pow_ne_zero 4 hat)).mp heq
  have hnum := mul_right_cancel₀ (pow_ne_zero 4 hat) hcross
  linarith

/-- 種類：組立て定理（帽子の反作用の比の閾値の三分法）。
    強さ：帽子の尺度 `a` での比の大きさに対する代数的な主張。
    反作用の比の式そのものの導出は入力として使う。
    仮定：`0 < βg`、`g ≠ 0`、`l ≠ 0`、`0 < a`。
    結論：比の大きさが 1 より大きいのは
    `a ^ 4 < 2 * g ^ 2 * βg * l ^ 4` のときに限り、1 に等しいのは
    `a ^ 4 = 2 * g ^ 2 * βg * l ^ 4` のときに限り、1 より小さいのは
    `2 * g ^ 2 * βg * l ^ 4 < a ^ 4` のときに限る。 -/
theorem cap_ratio_abs_threshold (βg g l a : ℝ)
    (hβg : 0 < βg) (hg : g ≠ 0) (hl : l ≠ 0) (ha : 0 < a) :
    (1 < |(βg * (-3 * ((l ^ 2 / a ^ 4) * (l ^ 2 / a ^ 4))))
        / (3 / (2 * g ^ 2 * a ^ 4))|
      ↔ a ^ 4 < 2 * g ^ 2 * βg * l ^ 4)
    ∧ (|(βg * (-3 * ((l ^ 2 / a ^ 4) * (l ^ 2 / a ^ 4))))
        / (3 / (2 * g ^ 2 * a ^ 4))| = 1
      ↔ a ^ 4 = 2 * g ^ 2 * βg * l ^ 4)
    ∧ (|(βg * (-3 * ((l ^ 2 / a ^ 4) * (l ^ 2 / a ^ 4))))
        / (3 / (2 * g ^ 2 * a ^ 4))| < 1
      ↔ 2 * g ^ 2 * βg * l ^ 4 < a ^ 4) := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  have hl2 : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  have hl4 : 0 < l ^ 4 := by nlinarith [hl2]
  have hN : 0 < 2 * g ^ 2 * βg * l ^ 4 :=
      mul_pos (mul_pos (mul_pos (by norm_num) hg2) hβg) hl4
  have ha4 : 0 < a ^ 4 := pow_pos ha 4
  have hdivpos : 0 < (2 * g ^ 2 * βg * l ^ 4) / a ^ 4 := div_pos hN ha4
  rw [CFT.FixDyn.cap_backreaction_ratio βg g l a hg ha.ne',
    abs_neg, abs_of_pos hdivpos]
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ ha4, one_mul]
  · rw [div_eq_iff ha4.ne', one_mul, eq_comm]
  · rw [div_lt_iff₀ ha4, one_mul]

/-! ### 首の量子応力：反作用の符号の分類 -/

/-- 種類：組立て定理（首の反作用の符号の三分法）。
    強さ：反作用の方程式を `x = 1 / r ^ 2`、`y = 1 / L ^ 2` の
    代数方程式として解く範囲まで。方程式そのものの導出と状態の
    項の分類は含まない。摂動 `ε` の符号が、球が縮むか、半径が
    変わらないか、広がるかを決める。
    仮定：`l ≠ 0`、`0 < x`、方程式
    `l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0` と
    `l ^ 2 * x ^ 2 + ε / l ^ 2 = y`。
    結論：`0 < ε` なら `1 / l ^ 2 < x`、`x < y`、`1 / x < l ^ 2`。
    `ε = 0` なら `x = 1 / l ^ 2`、`y = x`。`ε < 0` なら
    `x < 1 / l ^ 2`、`y < x`、`l ^ 2 < 1 / x`。 -/
theorem neck_backreaction_sign (l ε x y : ℝ) (hl : l ≠ 0) (hx0 : 0 < x)
    (h1 : l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0)
    (h2 : l ^ 2 * x ^ 2 + ε / l ^ 2 = y) :
    (0 < ε → 1 / l ^ 2 < x ∧ x < y ∧ 1 / x < l ^ 2)
      ∧ (ε = 0 → x = 1 / l ^ 2 ∧ y = x)
      ∧ (ε < 0 → x < 1 / l ^ 2 ∧ y < x ∧ l ^ 2 < 1 / x) := by
  have hl2pos : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  have hyx : y - x = 2 * (ε / l ^ 2) := by linarith
  have hfac : ε / l ^ 2 = x * (l ^ 2 * x - 1) := by
    have e : x * (l ^ 2 * x - 1) = l ^ 2 * x ^ 2 - x := by ring
    rw [e]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hε
    have hεl : 0 < ε / l ^ 2 := div_pos hε hl2pos
    have hfacpos : 0 < l ^ 2 * x - 1 := by
      by_contra h
      push_neg at h
      have hle := mul_nonpos_of_nonneg_of_nonpos hx0.le h
      rw [← hfac] at hle
      linarith
    have hlx : 1 < l ^ 2 * x := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hl2pos]
      have e : x * l ^ 2 = l ^ 2 * x := by ring
      linarith
    · have hpos : 0 < 2 * ε / l ^ 2 := div_pos (by linarith) hl2pos
      linarith
    · rw [div_lt_iff₀ hx0]
      exact hlx
  · intro hε
    subst hε
    simp only [mul_zero, zero_div] at hfac hyx
    have hfac0 : l ^ 2 * x - 1 = 0 := by
      rcases mul_eq_zero.mp hfac.symm with h | h
      · linarith
      · exact h
    refine ⟨?_, by linarith⟩
    rw [eq_div_iff hl2pos.ne']
    have e : x * l ^ 2 = l ^ 2 * x := by ring
    linarith
  · intro hε
    have hεl : ε / l ^ 2 < 0 := div_neg_of_neg_of_pos hε hl2pos
    have hfacneg : l ^ 2 * x - 1 < 0 := by
      by_contra h
      push_neg at h
      have hge := mul_nonneg hx0.le h
      rw [← hfac] at hge
      linarith
    have hlx : l ^ 2 * x < 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hl2pos]
      have e : x * l ^ 2 = l ^ 2 * x := by ring
      linarith
    · have hneg : 2 * ε / l ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos _ hl2pos
        linarith
      linarith
    · rw [lt_div_iff₀ hx0]
      exact hlx

/-- 種類：組立て定理（首の反作用の解の非存在）。
    強さ：反作用の方程式の代数的な主張。方程式そのものの導出と
    状態の項の分類は含まない。
    仮定：`l ≠ 0`、`ε < -1 / 4`。
    結論：方程式
    `l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0` と
    `l ^ 2 * x ^ 2 + ε / l ^ 2 = y` を満たす実数 `x, y` は存在しない。 -/
theorem neck_backreaction_no_solution (l ε : ℝ) (hl : l ≠ 0)
    (hε : ε < -1 / 4) :
    ¬ ∃ x y : ℝ, l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0
      ∧ l ^ 2 * x ^ 2 + ε / l ^ 2 = y := by
  rintro ⟨x, -, hx, -⟩
  have hsq : (2 * l ^ 2 * x - 1) ^ 2 = 1 + 4 * ε := by
    have hmul := congrArg (fun z : ℝ => 4 * l ^ 2 * z) hx
    simp only [mul_zero] at hmul
    have e : 4 * l ^ 2 * (l ^ 2 * x ^ 2 - x - ε / l ^ 2)
        = (2 * l ^ 2 * x - 1) ^ 2 - (1 + 4 * ε) := by
      have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
      field_simp <;> ring
    rw [e] at hmul
    linarith
  have hnn := sq_nonneg (2 * l ^ 2 * x - 1)
  rw [hsq] at hnn
  linarith

/-- 種類：組立て定理（首の反作用の正の解の一意性）。
    強さ：反作用の方程式の代数的な主張。方程式そのものの導出と
    状態の項の分類は含まない。
    仮定：`l ≠ 0`、`0 < ε`、`0 < x1`、`0 < x2`、どちらも方程式
    `l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0` を満たすこと。
    結論：`x1 = x2`。 -/
theorem neck_backreaction_positive_unique (l ε x1 x2 : ℝ) (hl : l ≠ 0)
    (hε : 0 < ε) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (h1 : l ^ 2 * x1 ^ 2 - x1 - ε / l ^ 2 = 0)
    (h2 : l ^ 2 * x2 ^ 2 - x2 - ε / l ^ 2 = 0) :
    x1 = x2 := by
  have hl2pos : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  by_contra hne
  have hfact : (x1 - x2) * (l ^ 2 * (x1 + x2) - 1) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp hfact with h | h
  · exact hne (by linarith)
  · have hsum : l ^ 2 * (x1 + x2) = 1 := by linarith
    have e : l ^ 2 * (x1 + x2) = l ^ 2 * x1 + l ^ 2 * x2 := by ring
    have hx1lt : l ^ 2 * x1 < 1 := by
      have hpos := mul_pos hl2pos hx2
      linarith
    have hfac : ε / l ^ 2 = x1 * (l ^ 2 * x1 - 1) := by
      have e2 : x1 * (l ^ 2 * x1 - 1) = l ^ 2 * x1 ^ 2 - x1 := by ring
      rw [e2]
      linarith
    have hneg : x1 * (l ^ 2 * x1 - 1) < 0 :=
      mul_neg_of_pos_of_neg hx1 (by linarith)
    have hpos : 0 < ε / l ^ 2 := div_pos hε hl2pos
    linarith

/-! ### 楕円体変形：2 次の係数の符号と厳密な局所最小 -/

/-- 種類：組立て定理（2 次の係数の符号による厳密な局所最小・最大）。
    強さ：展開の剰余が `o(t ^ 2)` であることを仮定として置く
    範囲まで。摂動展開の存在そのものは含まない。
    仮定：`c ≠ 0`、展開
    `Λ t - Λ 0 - c * t ^ 2 = o(t ^ 2)`（`t → 0`）。
    結論：`t = 0` の近傍で、`0 < c` なら
    `Λ 0 + (c / 2) * t ^ 2 ≤ Λ t` で `t ≠ 0` では `Λ 0 < Λ t`、
    `c < 0` なら `Λ t ≤ Λ 0 + (c / 2) * t ^ 2` で `t ≠ 0` では
    `Λ t < Λ 0`。 -/
theorem quadratic_coeff_sign_strict (Λ : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hΛ : (fun t => Λ t - Λ 0 - c * t ^ 2)
      =o[𝓝 0] (fun t => t ^ 2)) :
    ∀ᶠ t in 𝓝 0,
      (0 < c → Λ 0 + (c / 2) * t ^ 2 ≤ Λ t ∧ (t ≠ 0 → Λ 0 < Λ t))
        ∧ (c < 0 → Λ t ≤ Λ 0 + (c / 2) * t ^ 2 ∧ (t ≠ 0 → Λ t < Λ 0)) := by
  have hcabs : 0 < |c| / 2 := by
    have h := abs_pos.mpr hc
    linarith
  have hbound := hΛ.def hcabs
  filter_upwards [hbound] with t ht
  have ht2 : 0 ≤ t ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht2] at ht
  have hrem := abs_le.mp ht
  constructor
  · intro hcpos
    rw [abs_of_pos hcpos] at hrem
    refine ⟨by linarith [hrem.1], ?_⟩
    intro htne
    have ht2pos : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    have hpos : 0 < (c / 2) * t ^ 2 := mul_pos (by linarith) ht2pos
    linarith [hrem.1]
  · intro hcneg
    rw [abs_of_neg hcneg] at hrem
    refine ⟨by linarith [hrem.2], ?_⟩
    intro htne
    have ht2pos : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    have hpos : 0 < (-c / 2) * t ^ 2 := mul_pos (by linarith) ht2pos
    linarith [hrem.2]

/-- 種類：組立て定理（楕円体族の定量的な厳密局所最小）。
    強さ：第一変分 `Nd` がすべての方向で消えること、楕円体族と
    共形族が同じ 1 次の方向 `h1` をもつこと、展開の剰余が
    `o(t ^ 2)` であることを仮定として置く範囲まで。第一変分の
    公式、方向の一致、摂動展開の存在、スペクトルの微分同相
    不変性は含まない。
    仮定：`Nd h = 0`（すべての `h`）、共形族の 2 次の係数
    `Q h1 + Nd h2' = 9 * (9 - 1) / 4 * (1 - 9 / 20) * (1 / 25)`、
    楕円体族に沿った値 `Λ` の展開
    `Λ t - Λ 0 - (Q h1 + Nd h2) * t ^ 2 = o(t ^ 2)`。
    結論：楕円体族の 2 次の係数は `99 / 250` で、`t = 0` の近傍で
    `Λ 0 + (99 / 500) * t ^ 2 ≤ Λ t` が成り立ち、`t ≠ 0` では
    `Λ 0 < Λ t` である。 -/
theorem ellipsoid_coeff_strict_local_min {H : Type*} (Nd Q : H → ℝ)
    (h1 h2 h2' : H) (Λ : ℝ → ℝ)
    (hNd : ∀ h, Nd h = 0)
    (hconf : Q h1 + Nd h2' = 9 * (9 - 1) / 4 * (1 - 9 / 20) * (1 / 25))
    (hΛ : (fun t => Λ t - Λ 0 - (Q h1 + Nd h2) * t ^ 2)
      =o[𝓝 0] (fun t => t ^ 2)) :
    Q h1 + Nd h2 = 99 / 250
      ∧ ∀ᶠ t in 𝓝 0, Λ 0 + (99 / 500) * t ^ 2 ≤ Λ t
          ∧ (t ≠ 0 → Λ 0 < Λ t) := by
  obtain ⟨hcoeff, -⟩ := CFT.EllipsoidAssembly.ellipsoid_coeff_local_min
    Nd Q h1 h2 h2' Λ hNd hconf hΛ
  rw [hcoeff] at hΛ
  have hstrict := quadratic_coeff_sign_strict Λ (99 / 250)
    (by norm_num) hΛ
  refine ⟨hcoeff, ?_⟩
  filter_upwards [hstrict] with t ht
  have h := ht.1 (by norm_num)
  have e : (99 / 250 : ℝ) / 2 = 99 / 500 := by norm_num
  rw [e] at h
  exact h

end CFT.BetaNeckEllipsoidClassification
