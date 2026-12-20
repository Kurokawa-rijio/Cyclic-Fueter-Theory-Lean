/-
  FW 変換、背景場の β 関数の項、首の量子応力の組立て

  FW 変換では、1 回目の変換で得た偶の部分と奇の部分の偶奇性を
  使って 2 回目の変換を適用し、偶の部分が `c ^ 2` の次数まで
  変わらない形にまとめる。二重交換子は方向について和をとり、
  Laplacian の形にする。
  背景場の項では、保存則の解の一意性から密度の形を決め、
  古典の輻射と合わせて走る結合定数の形にし、帽子での反作用の
  比が尺度とともに大きくなることを示す。
  首では、Ricci の固有値から `⁽³⁾H` の成分と跡を出し、反作用の
  方程式の解で球の半径が縮むことを示す。

  ここで示さない段：共形対応と Wigner 輸送、Berry 接続と
  Fueter 接続のゲージ同値を FW 生成子と結ぶ同定、トレース
  アノマリーそのものの導出、状態の項の分類。いずれも入力か
  別の同定として残る。
-/
import CFT.Quantum.FoldyWouthuysenSecond
import CFT.Quantum.SchwarzianDensityEnsembles

open Real Set

namespace CFT.FwBetaNeckAssembly

/-! ### FW 変換の二段の合成 -/

/-- 種類：組立て定理（FW 変換の 1 回目と 2 回目の合成）。
    強さ：抽象的な代数の中の Hadamard の和の恒等式まで。
    指数関数への収束、作用素の定義域、静的な外場であることは
    仮定の外に置く。偶の部分は
    `Y₁ = Y + c • (X * (X * b)) - (c ^ 2 / 2) • [X, [X, Y]]`
    の形（交換子は展開した形）で、奇の部分は `c • odd1'`。
    仮定：`b * b = 1`、`b * X = -(X * b)`、`b * Y = Y * b`、
    `2 * m * c = 1`。
    結論：1 回目の和は `m • b + Y₁ + c • odd1' + c ^ 3 • R₃`、
    そこから `c ^ 3` の項を除いた入力への 2 回目の和は
    `m • b + Y₁ + c ^ 2 • (Y₁ * (odd1' * b) - odd1' * (Y₁ * b))
      + c ^ 3 • R` の形で、偶の部分 `Y₁` は変わらない。 -/
theorem fw_two_steps {A : Type*} [Ring A] [Algebra ℂ A]
    (b X Y : A) (hbb : b * b = 1) (hbX : b * X = -(X * b))
    (hbY : b * Y = Y * b) (c m : ℂ) (hc : 2 * m * c = 1) :
    ∃ R3 R : A,
      ((m • b + X + Y) + CFT.FWOrder.ad (c • (b * X)) (m • b + X + Y)
          + (1 / 2 : ℂ) • CFT.FWOrder.ad (c • (b * X))
              (CFT.FWOrder.ad (c • (b * X)) (m • b + X + Y))
          + (1 / 6 : ℂ) • CFT.FWOrder.ad (c • (b * X))
              (CFT.FWOrder.ad (c • (b * X))
                (CFT.FWOrder.ad (c • (b * X)) (m • b + X + Y))))
        = m • b
          + (Y + c • (X * (X * b))
              - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                  + Y * (X * X)))
          + c • CFT.FWOrder.odd1' b X Y c + c ^ 3 • R3
      ∧ ((m • b + c • CFT.FWOrder.odd1' b X Y c
            + (Y + c • (X * (X * b))
                - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                    + Y * (X * X))))
          + CFT.FWOrder.ad (c • (b * (c • CFT.FWOrder.odd1' b X Y c)))
              (m • b + c • CFT.FWOrder.odd1' b X Y c
                + (Y + c • (X * (X * b))
                    - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                        + Y * (X * X))))
          + (1 / 2 : ℂ) • CFT.FWOrder.ad
              (c • (b * (c • CFT.FWOrder.odd1' b X Y c)))
              (CFT.FWOrder.ad (c • (b * (c • CFT.FWOrder.odd1' b X Y c)))
                (m • b + c • CFT.FWOrder.odd1' b X Y c
                  + (Y + c • (X * (X * b))
                      - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                          + Y * (X * X)))))
          + (1 / 6 : ℂ) • CFT.FWOrder.ad
              (c • (b * (c • CFT.FWOrder.odd1' b X Y c)))
              (CFT.FWOrder.ad (c • (b * (c • CFT.FWOrder.odd1' b X Y c)))
                (CFT.FWOrder.ad (c • (b * (c • CFT.FWOrder.odd1' b X Y c)))
                  (m • b + c • CFT.FWOrder.odd1' b X Y c
                    + (Y + c • (X * (X * b))
                        - (c ^ 2 / 2) • (X * (X * Y)
                            - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))))))
        = m • b
          + (Y + c • (X * (X * b))
              - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                  + Y * (X * X)))
          + c ^ 2 • ((Y + c • (X * (X * b))
                - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                    + Y * (X * X))) * (CFT.FWOrder.odd1' b X Y c * b)
              - CFT.FWOrder.odd1' b X Y c
                * ((Y + c • (X * (X * b))
                    - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                        + Y * (X * X))) * b))
          + c ^ 3 • R := by
  have hfirst := CFT.FWOrder.fw_order2 b X Y hbb hbX hbY c m hc
  have hsecond := CFT.FixFW.second_fw b (CFT.FWOrder.odd1' b X Y c)
    (Y + c • (X * (X * b))
      - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))
    hbb (CFT.FWOrder.odd1_odd b X Y hbb hbX hbY c)
    (CFT.FWOrder.even1_even b X Y hbb hbX hbY c) c m hc
  refine ⟨(-(4 / 3 : ℂ) • (X * (X * (X * (X * b))))
        + (1 / 6 : ℂ) • (X * (X * (X * (Y * b))))
        - (1 / 2 : ℂ) • (X * (X * (Y * (X * b))))
        + (1 / 2 : ℂ) • (X * (Y * (X * (X * b))))
        - (1 / 6 : ℂ) • (Y * (X * (X * (X * b))))),
      (CFT.FWOrder.odd1' b X Y c * (CFT.FWOrder.odd1' b X Y c * b)
        - (c / 2) • (CFT.FWOrder.odd1' b X Y c
              * (CFT.FWOrder.odd1' b X Y c
                * (Y + c • (X * (X * b))
                    - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                        + Y * (X * X))))
            - (CFT.FWOrder.odd1' b X Y c
                  * ((Y + c • (X * (X * b))
                        - (c ^ 2 / 2) • (X * (X * Y)
                            - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))
                      * CFT.FWOrder.odd1' b X Y c)
                + CFT.FWOrder.odd1' b X Y c
                  * ((Y + c • (X * (X * b))
                        - (c ^ 2 / 2) • (X * (X * Y)
                            - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))
                      * CFT.FWOrder.odd1' b X Y c))
            + (Y + c • (X * (X * b))
                - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                    + Y * (X * X)))
              * (CFT.FWOrder.odd1' b X Y c * CFT.FWOrder.odd1' b X Y c))
        - (4 / 3 * c ^ 2) • (CFT.FWOrder.odd1' b X Y c
            * (CFT.FWOrder.odd1' b X Y c * CFT.FWOrder.odd1' b X Y c))
        + c ^ 3 • ((1 / 6 : ℂ) • (CFT.FWOrder.odd1' b X Y c
                * (CFT.FWOrder.odd1' b X Y c
                  * (CFT.FWOrder.odd1' b X Y c
                    * ((Y + c • (X * (X * b))
                          - (c ^ 2 / 2) • (X * (X * Y)
                              - (X * (Y * X) + X * (Y * X)) + Y * (X * X))) * b))))
            - (1 / 2 : ℂ) • (CFT.FWOrder.odd1' b X Y c
                * (CFT.FWOrder.odd1' b X Y c
                  * ((Y + c • (X * (X * b))
                        - (c ^ 2 / 2) • (X * (X * Y)
                            - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))
                      * (CFT.FWOrder.odd1' b X Y c * b))))
            + (1 / 2 : ℂ) • (CFT.FWOrder.odd1' b X Y c
                * ((Y + c • (X * (X * b))
                      - (c ^ 2 / 2) • (X * (X * Y)
                          - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))
                    * (CFT.FWOrder.odd1' b X Y c
                      * (CFT.FWOrder.odd1' b X Y c * b))))
            - (1 / 6 : ℂ) • ((Y + c • (X * (X * b))
                    - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X))
                        + Y * (X * X)))
                  * (CFT.FWOrder.odd1' b X Y c
                    * (CFT.FWOrder.odd1' b X Y c
                      * (CFT.FWOrder.odd1' b X Y c * b)))))
        + (-(4 / 3 : ℂ) * c ^ 4) • (CFT.FWOrder.odd1' b X Y c
            * (CFT.FWOrder.odd1' b X Y c
              * (CFT.FWOrder.odd1' b X Y c
                * (CFT.FWOrder.odd1' b X Y c * b))))), ?_, ?_⟩
  · rw [hfirst, CFT.FWOrder.odd1_factor b X Y c]
    abel
  · rw [hsecond]

/-- 種類：組立て定理（二重交換子の方向の和）。
    強さ：可換環の上の導分による作用素の恒等式まで。
    `[π_k, φ] = -i ∂_k φ` の形を入力の作用素の定義として使い、
    Darwin 項への読み替えの係数は含まない。
    仮定：各方向で `dd k iF = 0`、`iF * iF = -1`。
    結論：三方向の二重交換子の和は
    `-(∑ k, dd k (dd k φ)) * f`、すなわち Laplacian の形。 -/
theorem double_comm_pi_sum {F : Type*} [CommRing F]
    (dd : Fin 3 → Derivation ℤ F F) (iF : F) (a : Fin 3 → F)
    (hdI : ∀ k, dd k iF = 0) (hI : iF * iF = -1) (φ f : F) :
    (∑ k, (CFT.FixFW.piOp dd iF a k (-(iF * dd k φ) * f)
        - (-(iF * dd k φ)) * CFT.FixFW.piOp dd iF a k f))
      = -(∑ k, dd k (dd k φ)) * f := by
  calc (∑ k, (CFT.FixFW.piOp dd iF a k (-(iF * dd k φ) * f)
          - (-(iF * dd k φ)) * CFT.FixFW.piOp dd iF a k f))
      = ∑ k, -(dd k (dd k φ)) * f :=
        Finset.sum_congr rfl fun k _ =>
          CFT.FixFW.double_comm_pi dd iF a hdI hI k φ f
    _ = -(∑ k, dd k (dd k φ)) * f := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]

/-! ### 背景場の β 関数の項 -/

/-- 種類：組立て定理（保存則の解から走る結合定数へ）。
    強さ：跡の係数 `c = b0 / (32 * π ^ 2)` を入力として置く。
    β 関数の係数 `b0` の導出は含まない。密度は初期値で決まる
    定数 `κ` と初期のずれの分だけ、走る結合定数の形からずれる。
    仮定：区間で `a` が微分可能で正、密度 `ρ` が跡 `6 * c / a ^ 4`
    の保存則を満たす、`g ≠ 0`。
    結論：古典の輻射との和は
    `(3 / (2 * a t ^ 4)) * (1 / g ^ 2 + b0 / (8 * π ^ 2) * log (1 / a t))`
    に `(κ + a t0 ^ 4 * (ρ t0 - rhoB κ c a t0)) / a t ^ 4` を
    加えたもの。 -/
theorem beta_density_running (κ b0 g : ℝ) (a ad ρ : ℝ → ℝ) (t0 t1 t : ℝ)
    (ht : t ∈ Icc t0 t1)
    (ha : ∀ u ∈ Icc t0 t1, HasDerivAt a (ad u) u)
    (hpos : ∀ u ∈ Icc t0 t1, 0 < a u)
    (hρ : ∀ u ∈ Icc t0 t1,
      HasDerivAt ρ (-(ad u / a u) * (4 * ρ u + 6 * (b0 / (32 * π ^ 2)) / a u ^ 4)) u)
    (hg : g ≠ 0) :
    ρ t + 3 / (2 * g ^ 2 * a t ^ 4)
      = 3 / (2 * a t ^ 4) * (1 / g ^ 2 + b0 / (8 * π ^ 2) * Real.log (1 / a t))
        + (κ + a t0 ^ 4 * (ρ t0 - CFT.NeckQuantum.rhoB κ (b0 / (32 * π ^ 2)) a t0))
            / a t ^ 4 := by
  have hat : a t ≠ 0 := (hpos t ht).ne'
  have huniq := CFT.NeckQuantum.rho_beta_unique κ (b0 / (32 * π ^ 2)) a ad ρ t0 t1
    ha hpos hρ t ht
  have hdiff : ρ t - CFT.NeckQuantum.rhoB κ (b0 / (32 * π ^ 2)) a t
      = (a t0 ^ 4 * (ρ t0 - CFT.NeckQuantum.rhoB κ (b0 / (32 * π ^ 2)) a t0))
          / a t ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hat), mul_comm]
    exact huniq
  have hρeq : ρ t = CFT.NeckQuantum.rhoB κ (b0 / (32 * π ^ 2)) a t
      + (a t0 ^ 4 * (ρ t0 - CFT.NeckQuantum.rhoB κ (b0 / (32 * π ^ 2)) a t0))
          / a t ^ 4 := by
    rw [← hdiff]; ring
  have hsplit : CFT.NeckQuantum.rhoB κ (b0 / (32 * π ^ 2)) a t
      = (0 - 6 * (b0 / (32 * π ^ 2)) * Real.log (a t)) / a t ^ 4 + κ / a t ^ 4 := by
    simp only [CFT.NeckQuantum.rhoB]
    rw [← add_div]
    congr 1
    ring
  have hrun := CFT.NeckQuantum.running_coupling g b0 (a t) hg (hpos t ht)
  rw [hρeq, hsplit, add_div]
  linarith [hrun]

/-- 種類：組立て定理（帽子での反作用の比とその増大）。
    強さ：帽子の尺度 `a = l * cos η` での比の値と、より小さい
    尺度での比の大きさの比較まで。反作用全体の保存則は含まない。
    仮定：`0 < βg`、`g ≠ 0`、`0 < l`、`0 < cos η`、
    `0 < a2 < l * cos η`。
    結論：比は `-(2 * g ^ 2 * βg * l ^ 4 / (l * cos η) ^ 4)` で、
    その大きさは尺度 `a2` での値より小さい。 -/
theorem cap_ratio_grows (βg g l η a2 : ℝ)
    (hβg : 0 < βg) (hg : g ≠ 0) (hl : 0 < l) (hc : 0 < cos η)
    (ha2 : 0 < a2) (hlt : a2 < l * cos η) :
    (βg * (-3 * (((((l * -sin η) / (l * cos η)) ^ 2 + 1) / (l * cos η) ^ 2)
        * ((((l * -sin η) / (l * cos η)) ^ 2 + 1) / (l * cos η) ^ 2))))
        / (3 / (2 * g ^ 2 * (l * cos η) ^ 4))
      = -(2 * g ^ 2 * βg * l ^ 4 / (l * cos η) ^ 4)
    ∧ 2 * g ^ 2 * βg * l ^ 4 / (l * cos η) ^ 4
        < 2 * g ^ 2 * βg * l ^ 4 / a2 ^ 4 := by
  have hlc : l * cos η ≠ 0 := mul_ne_zero hl.ne' hc.ne'
  refine ⟨?_, ?_⟩
  · rw [CFT.FixDyn.cap_X l η hl.ne' hc.ne']
    exact CFT.FixDyn.cap_backreaction_ratio βg g l (l * cos η) hg hlc
  · have hgrow := CFT.FixDyn.backreaction_grows (g ^ 2 * βg) l (l * cos η) a2
      (mul_pos (sq_pos_of_ne_zero hg) hβg) hl.ne' ha2 hlt
    have e : 2 * g ^ 2 * βg * l ^ 4 = 2 * (g ^ 2 * βg) * l ^ 4 := by ring
    rw [e]
    exact hgrow

/-! ### 首の量子応力 -/

/-- 種類：組立て定理（首の Ricci の固有値から `⁽³⁾H` へ）。
    強さ：微分体の上の首の計量について、混合成分の Ricci の
    和が 0 であることと、固有値 `(-k, -k, k, k)`（`k = l⁻¹ ^ 2`）
    に対する `⁽³⁾H` の成分と跡まで。アノマリーの係数と状態の
    項は含まない。
    仮定：首の座標の仮定 `SphD`、`d 0 N = 0`、
    `d 1 (d 1 N) = N * l⁻¹ ^ 2`、`d 0 l = 0`、`d 1 l = 0`。
    結論：混合成分の Ricci の和は 0、`⁽³⁾H` の各成分は
    `-(l⁻¹ ^ 2) ^ 2`、跡は `-4 * (l⁻¹ ^ 2) ^ 2`。 -/
theorem neck_h3_of_ricci {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N l s c : S)
    (H : CFT.S4.SphD d N 1 l s c) (hN0 : d 0 N = 0)
    (hNxx : d 1 (d 1 N) = N * l⁻¹ ^ 2) (hl0 : d 0 l = 0) (hl1 : d 1 l = 0) :
    (-(N⁻¹ ^ 2) * CFT.S4.Ric d (CFT.S4.GD d N 1 l s c) 0 0
        + (1 : S)⁻¹ ^ 2 * CFT.S4.Ric d (CFT.S4.GD d N 1 l s c) 1 1
        + l⁻¹ ^ 2 * CFT.S4.Ric d (CFT.S4.GD d N 1 l s c) 2 2
        + l⁻¹ ^ 2 * s⁻¹ ^ 2 * CFT.S4.Ric d (CFT.S4.GD d N 1 l s c) 3 3 = 0)
      ∧ (∀ m, CFT.FRW.H3mix ![-(l⁻¹ ^ 2), -(l⁻¹ ^ 2), l⁻¹ ^ 2, l⁻¹ ^ 2] m
          = -(l⁻¹ ^ 2) ^ 2)
      ∧ ∑ m, CFT.FRW.H3mix ![-(l⁻¹ ^ 2), -(l⁻¹ ^ 2), l⁻¹ ^ 2, l⁻¹ ^ 2] m
          = -4 * (l⁻¹ ^ 2) ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := CFT.NeckQuantum.neck_ricci d N l s c H hN0 hNxx hl0 hl1
  obtain ⟨hH, htr⟩ := CFT.NeckQuantum.neck_H3 (l⁻¹ ^ 2)
  refine ⟨?_, hH, htr⟩
  rw [h0, h1, h2, h3]
  ring

/-- 種類：組立て定理（首の反作用で球が縮むこと）。
    強さ：反作用の方程式を `x = 1 / r ^ 2`、`y = 1 / L ^ 2` の
    代数方程式として解く範囲まで。方程式そのものの導出と、
    1 次を超えた共形平坦でない補正は含まない。
    仮定：`l ≠ 0`、`0 < ε`。
    結論：解 `x, y` が存在して `l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0`、
    `l ^ 2 * x ^ 2 + ε / l ^ 2 = y`、`x < y`、`1 / x < l ^ 2`
    （球の半径の二乗が `l ^ 2` より小さい）、`1 / y < 1 / x`。 -/
theorem neck_backreaction_shrinks (l ε : ℝ) (hl : l ≠ 0) (hε : 0 < ε) :
    ∃ x y : ℝ, l ^ 2 * x ^ 2 - x - ε / l ^ 2 = 0
      ∧ l ^ 2 * x ^ 2 + ε / l ^ 2 = y ∧ x < y ∧ 1 / x < l ^ 2 ∧ 1 / y < 1 / x := by
  set x : ℝ := (1 + Real.sqrt (1 + 4 * ε)) / (2 * l ^ 2) with hx
  have h := CFT.NeckQuantum.neck_backreaction l ε hl hε.le
  dsimp only at h
  rw [← hx] at h
  have hs : 1 < Real.sqrt (1 + 4 * ε) := by
    have hlt := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) < 1 + 4 * ε by linarith)
    rwa [Real.sqrt_one] at hlt
  have hxpos : 0 < x := by
    rw [hx]
    positivity
  have hxl : l ^ 2 * x = (1 + Real.sqrt (1 + 4 * ε)) / 2 := by
    rw [hx]
    field_simp
    ring
  refine ⟨x, x + 2 * ε / l ^ 2, h.1, h.2, ?_, ?_, ?_⟩
  · have hpos : 0 < 2 * ε / l ^ 2 := by positivity
    linarith
  · rw [div_lt_iff₀ hxpos, hxl]
    linarith
  · apply one_div_lt_one_div_of_lt hxpos
    have hpos : 0 < 2 * ε / l ^ 2 := by positivity
    linarith

end CFT.FwBetaNeckAssembly
