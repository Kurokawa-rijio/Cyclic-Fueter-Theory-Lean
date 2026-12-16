import CFT.Spherical.R2CapProfiles

/-
  命題帳 R2（地平線の分類の対応仮説）第19段:
  R2-L18-leaf-B1-step-7 —— W_uv の v 単調性（∂_v W_uv ≤ 0）の証明に向けた
  綱引きの代数核とプロファイル十分条件。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、W ∈ [0,1] の証明（B1-step）のための帯の見積もり。
  前段（step-5/6）の帽子プロファイル capP は W_uv の v 単調性を条件として
  いた。この段はその単調性の証明の構造を確定する。

  (1) 綱引きの分解（`wuv_deriv`、`wuv_log_form`、`wuv_nonpos_of_tug`）:
  W_uv = f·g、f = Ω/(2r²)、g = W(1−W²) と置くと
    ∂_v W_uv = f_v·g + f·g'(W)·W_v、g' = 1−3W²、
    (log W_uv)_v = f_v/f + g'·W_v/g。
  f_v·g ≤ 0（負の項）と f·g'·W_v ≥ 0（正の項）の綱引きで、
  十分条件は |f_v|·g ≥ f·g'·W_v。
  数値解では ρ = (f·g'·W_v)/|f_v·g| ≤ 0.2361 < 1/4（`r2_b1_step7_検証スクリプト`
  (W1)、格子 [0,0.7]²。最悪点は (u,v) = (0.13, 0.005) で、帽子公式
  ρ_cap(u) の u → 0 での極限 1/4 に近い）。
  分解の恒等式は格子上で 2e-07 で一致（診断）。

  (2) 帽子公式（`cap_rho_le_quarter`）:
  v = 0 での比は閉形式
    ρ_cap(u) = (1−3sin²θ)(1−cosθ)cosθ/(2sin²θ) ≤ 1/4、θ = u/√2、
  で、1/4 − ρ_cap = (1−cosθ)²(6cos²θ+6cosθ+1)/(4sin²θ) ≥ 0
  （sympy で厳密照合）。等号は u = 0 でのみ。
  注意：格子 ρ は帽子公式を一様に下回るわけではない（u = 0.65 では
  格子 0.1194 対 帽子 0.0968）。帽子公式は v = 0 切片での厳密な上界で、
  角 (u,v) → (0,0) での最悪比 1/4 を与える。`検証スクリプト` (X4)。

  (3) f_v の符号（`fv_hasDerivAt`、`fv_nonpos_of_ratio`）:
  f_v/f = Ω_v/Ω − 2r_v/r なので、f_v ≤ 0 ⟺ |Ω_v|/Ω ≥ 2|r_v|/r。
  A := |Ω_v|/Ω、B := 2|r_v|/r、C := (1−3W²)W_v/(W(1−W²)) と置くと
  綱引きの十分条件は A ≥ B + C（log 形）。
  数値解では A − B − C ≥ 0.0087（[0,0.7]²、(W2)）。

  (4) A 項のプロファイル（`neg_div_hasDerivAt`、`ratio_mono_condition`）:
  A(u,v) = |Ω_v|/Ω は v について非減少（格子上で A ≥ √2 tanθ、
  最小余裕 +0.0035。`検証スクリプト` (X1)）。
  その微分は A_v = (−Ω_vv·Ω + Ω_v²)/Ω² なので、条件は
  Ω_vv ≤ Ω_v²/Ω。格子上では最大 −0.186 < 0 で成立（(X3c)）。
  訂正：第18段までの記録にあった「Ω_uv ≤ Ω_v²/Ω」は誤りで、
  正しくは Ω_vv（v 方向の二階微分）が入る。Ω_v(0,v) = −√2 sech²tanh ≠ 0
  （首の v 微分）なので Ω_v(u,v) = Ω_v(0,v) + ∫₀^u Ω_uv であり、
  Ω_vv(u,0) = −1 + ∫₀^u Ω_uvv（首の寄与 −1 を見落としていた）。
  首の二階微分は閉形式 Ω_vv(0,v) = sech²w·(2tanh²w − sech²w)、
  w = v/√2（sympy で厳密照合、v = 0 で −1）。
  Ω_vv ≤ Ω_v²/Ω の証明（4 階微分の構造）は別葉 B1-step-7c に残す。

  (5) B 項のプロファイル（`rv_le_of_ruv_le`）:
  首で r_v(0,v) = 0（`R2BandEstimates.dv_r_eq_neck_add_source` の hDv0）より
  |r_v(u,v)| ≤ u·Ruvmax。積分表示は仮説として取る（同補題 + 発展方程式
  からの書き換えで discharge できる）。

  (6) 二段階プロファイル不等式（数値診断、Lean 化は次葉 B1-step-7e）:
  第1段 A ≥ B（f_v ≤ 0 を出す）、第2段で f(s,v) ≤ f(s,0) = 1/(2cos²)
  を使って C 項を評価すると、v8 'c' の定数（Ruvmax = 0.1861、
  rmin = 0.7429、[0,0.65]²）で A − B − C ≥ 0.0010 と通る
  （`検証スクリプト` (X5b)。角では相対余裕 20%）。
  無条件の 'a' の定数（Ruvmax = 0.2653、[0,0.62]²）では −0.0008 で
  僅かに届かない——無条件版の鋭い化は別葉に残す。
  C 項の閉形式（微分で照合）:
    ∫₀^u sin(s/√2)/(2cos²(s/√2)) ds = (√2/2)(secθ − 1)、
    ∫₀^u s/(2cos²(s/√2)) ds = θ tanθ + ln cosθ。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2WuvMono

/-- (1a) 綱引きの分解の微分形：W_uv = f·g、g = W(1−W²) と置くと
    ∂_v(f·g) = f_v·g + f·(1−3W²)·W_v。
    純粋な積の微分（HasDerivAt の合成）で、場の方程式は使わない。 -/
theorem wuv_deriv {f W : ℝ → ℝ} {v fv Wv : ℝ}
    (hf : HasDerivAt f fv v) (hW : HasDerivAt W Wv v) :
    HasDerivAt (fun t => f t * (W t * (1 - W t ^ 2)))
      (fv * (W v * (1 - W v ^ 2)) + f v * ((1 - 3 * W v ^ 2) * Wv)) v := by
  have hW2 : HasDerivAt (fun t => W t ^ 2) (2 * W v * Wv) v := by
    have h := hW.pow 2
    apply h.congr_deriv
    ring
  have h1mW2 : HasDerivAt (fun t => 1 - W t ^ 2) (-(2 * W v * Wv)) v := by
    have h := (hasDerivAt_const v (1:ℝ)).sub hW2
    apply h.congr_deriv
    ring
  have hg : HasDerivAt (fun t => W t * (1 - W t ^ 2))
      (Wv * (1 - W v ^ 2) + W v * (-(2 * W v * Wv))) v := hW.mul h1mW2
  have hmul := hf.mul hg
  apply hmul.congr_deriv
  ring

/-- (1b) 綱引きの log 形：(∂_v W_uv)/W_uv = f_v/f + g'·W_v/g。
    純粋な代数（field_simp + ring）。 -/
theorem wuv_log_form {f fv W Wv : ℝ} (hf : f ≠ 0) (hW : W ≠ 0)
    (hW2 : 1 - W ^ 2 ≠ 0) :
    (fv * (W * (1 - W ^ 2)) + f * ((1 - 3 * W ^ 2) * Wv)) / (f * (W * (1 - W ^ 2)))
      = fv / f + (1 - 3 * W ^ 2) * Wv / (W * (1 - W ^ 2)) := by
  field_simp
  ring

/-- (1c) 綱引きの十分条件：f_v ≤ 0、g ≥ 0、f ≥ 0、g' ≥ 0、W_v ≥ 0 のもとで
    f·g'·W_v ≤ |f_v|·g なら ∂_v W_uv = f_v·g + f·g'·W_v ≤ 0。 -/
theorem wuv_nonpos_of_tug {fv g f gp Wv : ℝ}
    (hfv : fv ≤ 0) (hg : 0 ≤ g) (hf : 0 ≤ f) (hgp : 0 ≤ gp) (hWv : 0 ≤ Wv)
    (htug : f * gp * Wv ≤ |fv| * g) :
    fv * g + f * gp * Wv ≤ 0 := by
  have h1 : fv * g = -(|fv| * g) := by
    rw [abs_of_nonpos hfv]
    ring
  rw [h1]
  linarith [htug]

/-- (3a) f = Ω/(2r²) の v 微分：f_v = Ω_v/(2r²) − Ω·r_v/r³。 -/
theorem fv_hasDerivAt {Om r : ℝ → ℝ} {v Omv rv : ℝ}
    (hOm : HasDerivAt Om Omv v) (hr : HasDerivAt r rv v) (hr0 : r v ≠ 0) :
    HasDerivAt (fun t => Om t / (2 * r t ^ 2))
      (Omv / (2 * r v ^ 2) - Om v * rv / r v ^ 3) v := by
  have hr2 : HasDerivAt (fun t => 2 * r t ^ 2) (4 * r v * rv) v := by
    have h := (hr.pow 2).const_mul 2
    apply h.congr_deriv
    ring
  have hden : (2:ℝ) * r v ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0)
  have hdiv := hOm.div hr2 hden
  apply hdiv.congr_deriv
  field_simp
  ring

/-- (3b) f_v ≤ 0 の十分条件：Ω_v ≤ 0、r_v ≤ 0、Ω > 0、r > 0 のもとで
    |Ω_v|/Ω ≥ 2|r_v|/r なら f_v = Ω_v/(2r²) − Ω·r_v/r³ ≤ 0。 -/
theorem fv_nonpos_of_ratio {Omv rv Om r : ℝ}
    (hOmv : Omv ≤ 0) (hrv : rv ≤ 0) (hOm : 0 < Om) (hr : 0 < r)
    (hratio : 2 * |rv| / r ≤ |Omv| / Om) :
    Omv / (2 * r ^ 2) - Om * rv / r ^ 3 ≤ 0 := by
  have h2 : 2 * |rv| * Om ≤ |Omv| * r := by
    have h := hratio
    rw [div_le_div_iff₀ hr hOm] at h
    exact h
  have h1 : Om * |rv| / r ^ 3 ≤ |Omv| / (2 * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ r ^ 2 by positivity)
    have h4 : Om * |rv| * (2 * r ^ 2) = 2 * |rv| * Om * r ^ 2 := by ring
    have h5 : |Omv| * r ^ 3 = |Omv| * r * r ^ 2 := by ring
    rw [h4, h5]
    exact h3
  have h6 : Omv / (2 * r ^ 2) + Om * |rv| / r ^ 3 ≤ 0 := by
    have e1 : Omv / (2 * r ^ 2) = -(|Omv| / (2 * r ^ 2)) := by
      rw [abs_of_nonpos hOmv]
      ring
    rw [e1]
    linarith [h1]
  have h7 : Om * rv / r ^ 3 = -(Om * |rv| / r ^ 3) := by
    rw [abs_of_nonpos hrv]
    ring
  rw [h7]
  linarith [h6]

/-- (2) 帽子公式：0 < θ < π/2 なら
    (1−3sin²θ)(1−cosθ)cosθ/(2sin²θ) ≤ 1/4。
    差は 1/4 − ρ = (1−cosθ)²(6cos²θ+6cosθ+1)/(4sin²θ) ≥ 0
    （分子の恒等式は sin²θ + cos²θ = 1 を使って ring で確認）。 -/
theorem cap_rho_le_quarter {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    (1 - 3 * Real.sin θ ^ 2) * (1 - Real.cos θ) * Real.cos θ
      / (2 * Real.sin θ ^ 2) ≤ 1 / 4 := by
  set s := Real.sin θ with hs
  set c := Real.cos θ with hc
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hspos : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos, hθ])
  have hcpos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [hsc]
  have hnum : (1:ℝ) / 2 * s ^ 2 - (1 - 3 * s ^ 2) * (1 - c) * c
      = (1 - c) ^ 2 * (6 * c ^ 2 + 6 * c + 1) / 2 := by
    rw [hs2]
    ring
  have hnn : (0:ℝ) ≤ (1 - c) ^ 2 * (6 * c ^ 2 + 6 * c + 1) / 2 := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (sq_nonneg _) _
    nlinarith [hcpos, sq_nonneg c]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * s ^ 2)]
  have h14 : (1:ℝ) / 4 * (2 * s ^ 2) = (1:ℝ) / 2 * s ^ 2 := by ring
  rw [h14]
  linarith [hnum, hnn]

/-- (4a) 比 −f/g の微分形：A(t) = −f(t)/g(t) の微分値は
    (−f'·g + f·g')/g²。 -/
theorem neg_div_hasDerivAt {f g : ℝ → ℝ} {v f' g' : ℝ}
    (hf : HasDerivAt f f' v) (hg : HasDerivAt g g' v) (hg0 : g v ≠ 0) :
    HasDerivAt (fun t => -f t / g t) ((-(f' * g v) + f v * g') / g v ^ 2) v := by
  have h := (hf.neg.div hg hg0)
  apply h.congr_deriv
  field_simp

/-- (4b) A_v ≥ 0 の代数核：Ω > 0 のもとで Ω_vv·Ω ≤ Ω_v² なら
    (−Ω_vv·Ω + Ω_v²)/Ω² ≥ 0。すなわち A = |Ω_v|/Ω の v 微分が
    非負になる条件は Ω_vv ≤ Ω_v²/Ω（Ω_uv ではない——第19段の訂正）。 -/
theorem ratio_mono_condition {Ovv Ov Om : ℝ} (hOm : 0 < Om)
    (hcond : Ovv * Om ≤ Ov ^ 2) :
    0 ≤ (-Ovv * Om + Ov ^ 2) / Om ^ 2 := by
  apply div_nonneg _ (sq_nonneg Om)
  linarith [hcond]

/-- (5) B 項のプロファイル：首で Dv F.r 0 v = 0 かつ |Duv F.r s v| ≤ M なら
    |Dv F.r u v| ≤ u·M。積分表示 hRvInt は仮説として取る
    （`R2BandEstimates.dv_r_eq_neck_add_source` + 発展方程式による
    Duv = rhsR の書き換えで discharge できる）。 -/
theorem rv_le_of_ruv_le {F : WedgeFields} {a u v M : ℝ}
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hM : 0 ≤ M)
    (hRuv : ∀ s ∈ Icc (0:ℝ) a, |Duv F.r s v| ≤ M)
    (hRvInt : Dv F.r u v = ∫ s in (0:ℝ)..u, Duv F.r s v)
    (hint : IntervalIntegrable (fun s => Duv F.r s v)
      MeasureTheory.volume (0:ℝ) u) :
    |Dv F.r u v| ≤ u * M := by
  rw [hRvInt]
  have h1 : |∫ s in (0:ℝ)..u, Duv F.r s v|
      ≤ ∫ s in (0:ℝ)..u, |Duv F.r s v| :=
    intervalIntegral.abs_integral_le_integral_abs hu.1
  have h2 : (∫ s in (0:ℝ)..u, |Duv F.r s v|) ≤ u * M := by
    have hmono := intervalIntegral.integral_mono_on hu.1 hint.abs
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => M) 0 u)
      (fun s hs => hRuv s ⟨hs.1, hs.2.trans hu.2⟩)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact h1.trans h2

end CFT.R2WuvMono
