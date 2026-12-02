/-
  F6 第2段（2026-11-25、計画の段6）：ホーキング温度の解析接続そのもの

  F6 第1段（`F6HawkingModes`）は「比 |β/α|² = e^{−2πω/κ} が与えられた後」の代数核。
  この段では、その比が地平線の近くのモードの解析接続から出ることを形式化する。

  地平線の近くの外向きモードは、クラスカル座標 U（外側で U < 0）で
      u_ω(U) = (−U)^{iω/κ}            （U < 0、外側）
  と振る舞う。クラスカルの真空の正の振動数のモードは、U の複素下半平面で
  解析的な関数の境界値である。そこで
      g(z) = exp( i r · log(−z) )、 r = ω/κ
  を考える（log は主枝）。
  * z が下半平面（Im z < 0）にあれば −z は上半平面にあり、主枝の切れ目
    （(−∞, 0]）を避けるので g は z で微分可能（`g_differentiableAt_lower`）。
  * 実軸の外側（z = U < 0）での値は (−U)^{ir}、
    内側（z = x > 0）への境界値は、上半平面から −x に近づく log の極限
    log x + iπ を通って  x^{ir}·e^{−πr}（`g_boundary_inside`、`neg_cpow_continuation`）。
  * |x^{ir}| = 1（`abs_ofReal_cpow_I`）なので、内側の振幅の外側に対する比は e^{−πr}、
    その二乗が e^{−2πω/κ} = `CFT.F6.modeRatioSq κ ω`（`ratio_from_continuation`）。
  これで第1段の比が、モードの解析性（クラスカルの真空）から導かれた。
-/
import Mathlib
import CFT.Quantum.F6HawkingModes

namespace CFT.F6Cont

open Complex Filter Topology

/-- 【F6C-1】負の実数の主枝の log：log(−x) = log x + iπ（x > 0） -/
theorem log_neg_ofReal (x : ℝ) (hx : 0 < x) :
    Complex.log (-(x : ℂ)) = (Real.log x : ℂ) + (Real.pi : ℂ) * I := by
  apply Complex.ext
  · rw [Complex.log_re]
    simp [abs_of_pos hx]
  · rw [Complex.log_im, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith)]
    simp

/-- 【F6C-2】解析接続の値：(−x)^{ir} = x^{ir}·e^{−πr}（x > 0、主枝） -/
theorem neg_cpow_continuation (x r : ℝ) (hx : 0 < x) :
    (-(x : ℂ)) ^ (I * (r : ℂ)) = (x : ℂ) ^ (I * (r : ℂ)) * (Real.exp (-(Real.pi * r)) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hnx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr hx0
  rw [Complex.cpow_def_of_ne_zero hnx0, Complex.cpow_def_of_ne_zero hx0, log_neg_ofReal x hx,
    ← Complex.ofReal_log hx.le, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((Real.pi : ℂ) * (r : ℂ)) * Complex.I_sq

/-- 【F6C-3】|x^{ir}| = 1（x > 0）：位相だけの因子 -/
theorem abs_ofReal_cpow_I (x r : ℝ) (hx : 0 < x) : ‖(x : ℂ) ^ (I * (r : ℂ))‖ = 1 := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Complex.norm_eq_abs,
    Complex.abs_exp]
  simp

/-- 【F6C-4】|(−x)^{ir}| = e^{−πr}：内側の振幅は外側の e^{−πr} 倍 -/
theorem abs_neg_cpow_I (x r : ℝ) (hx : 0 < x) :
    ‖(-(x : ℂ)) ^ (I * (r : ℂ))‖ = Real.exp (-(Real.pi * r)) := by
  rw [neg_cpow_continuation x r hx, norm_mul, abs_ofReal_cpow_I x r hx, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- 下半平面で解析的なモード関数 g(z) = exp(i r log(−z)) -/
noncomputable def g (r : ℝ) (z : ℂ) : ℂ := Complex.exp (I * (r : ℂ) * Complex.log (-z))

/-- 【F6C-5】Im z < 0 なら −z は切れ目のない領域にある -/
theorem neg_mem_slitPlane_of_im_neg {z : ℂ} (hz : z.im < 0) : -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp only [Complex.neg_im]
  exact ne_of_gt (by linarith)

/-- 【F6C-6】g は下半平面の各点で微分可能（クラスカルの真空の正の振動数の条件） -/
theorem g_differentiableAt_lower (r : ℝ) {z : ℂ} (hz : z.im < 0) : DifferentiableAt ℂ (g r) z := by
  have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log (-w)) z :=
    (differentiableAt_id.neg).clog (neg_mem_slitPlane_of_im_neg hz)
  unfold g
  exact ((differentiableAt_const _).mul hlog).cexp

/-- 【F6C-7】外側（U < 0）での値は (−U)^{ir}：外向きのモードそのもの -/
theorem g_outside (r U : ℝ) (hU : U < 0) :
    g r (U : ℂ) = ((-U : ℝ) : ℂ) ^ (I * (r : ℂ)) := by
  have hpos : (0 : ℝ) < -U := by linarith
  have h0 : ((-U : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold g
  rw [Complex.cpow_def_of_ne_zero h0, Complex.ofReal_neg]
  congr 1
  ring

/-- 【F6C-8】内側（x > 0）での主枝の値は x^{ir}·e^{−πr}。主枝の log は負の実軸で
    偏角 π をとり、これは上半平面からの極限（すなわち z が下半平面から x に近づく極限）
    の値である -/
theorem g_boundary_inside (r x : ℝ) (hx : 0 < x) :
    g r (x : ℂ) = (x : ℂ) ^ (I * (r : ℂ)) * (Real.exp (-(Real.pi * r)) : ℂ) := by
  have hnx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hx.ne')
  rw [← neg_cpow_continuation x r hx, Complex.cpow_def_of_ne_zero hnx0]
  unfold g
  congr 1
  ring

/-- 【F6C-9】下半平面から x > 0 に近づく極限が主枝の値と一致する（境界値であること）：
    log は上半平面の閉包から負の実軸に近づくとき log|w| + iπ に収束する -/
theorem g_tendsto_inside (r x : ℝ) (hx : 0 < x) :
    Tendsto (g r) (𝓝[{z : ℂ | z.im ≤ 0}] (x : ℂ)) (𝓝 (g r (x : ℂ))) := by
  have hre : (-(x : ℂ)).re < 0 := by simp; linarith
  have him : (-(x : ℂ)).im = 0 := by simp
  have hlog := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝[{z : ℂ | z.im ≤ 0}] (x : ℂ))
      (𝓝[{w : ℂ | 0 ≤ w.im}] (-(x : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_setOf_eq, Complex.neg_im] at hz ⊢
      linarith
  have hlim := (hlog.comp hneg)
  have hval : Complex.log (-(x : ℂ)) = Real.log (Complex.abs (-(x : ℂ))) + Real.pi * I := by
    rw [log_neg_ofReal x hx]
    simp [abs_of_pos hx]
  unfold g
  rw [hval]
  exact ((tendsto_const_nhds.mul hlim).cexp)

/-- 【F6C-10】振幅の比の二乗：(e^{−πω/κ})² = e^{−2πω/κ} = `CFT.F6.modeRatioSq κ ω` -/
theorem ratio_from_continuation (κ ω : ℝ) :
    (Real.exp (-(Real.pi * (ω / κ)))) ^ 2 = CFT.F6.modeRatioSq κ ω := by
  unfold CFT.F6.modeRatioSq
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- 【F6C-11】まとめ：外側の振幅 1、内側の振幅 e^{−πω/κ}、比の二乗は e^{−2πω/κ}。
    第1段の規格化 |α|² − |β|² = 1 と合わせて Planck 分布 1/(e^{2πω/κ} − 1) になる -/
theorem hawking_ratio_from_modes (κ ω x : ℝ) (hx : 0 < x) :
    ‖(x : ℂ) ^ (I * ((ω / κ : ℝ) : ℂ))‖ = 1 ∧
    ‖(-(x : ℂ)) ^ (I * ((ω / κ : ℝ) : ℂ))‖ ^ 2 = CFT.F6.modeRatioSq κ ω := by
  refine ⟨abs_ofReal_cpow_I x _ hx, ?_⟩
  rw [abs_neg_cpow_I x _ hx, ratio_from_continuation]

end CFT.F6Cont
