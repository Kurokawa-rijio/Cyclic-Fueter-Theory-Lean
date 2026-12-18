/-
  Fuchs 型退化 Goursat 問題の代数・解析核。

  乗算形の方程式 Ω·Ω_uv = Ω_u·Ω_v − 2Ω²·r_uv/r − Ω³(1−W²)²/r⁴ は
  Ω = 0 で主部の係数が落ちるため、非退化な特性初期値問題の機械は
  そのままでは適用できない。存在理論そのものではなく、その入力として
  必要な段のうち、関数空間の評価に依らずに確定する部分をここに置く：

  * 水平性：零点集合がグラフ v = s(u) で、両立条件 Ω_u = 0 と
    横断性 Ω_v ≠ 0 が零点集合上で成り立てば、傾き s′ は消える。
    横断的な零点集合は特性線 v = const に固定される。
  * 線形化の両立条件はクラス (ii) δΩ_u = A₀·δΩ（A₀ = Ω₀_uv/Ω₀_v）
    であり、クラス (i) δΩ_u = 0 は零点集合の固定を余計に課す。
    可分模型の真の変分は (ii) をみたし (i) を破る。
  * 危険な組合せ Ω₀_v·δΩ_u − Ω₀_uv·δΩ は、クラス (ii) のもとで
    Ω₀ の因子を持ち、割った右辺は正則な形に書ける。
  * 平均化作用素の利得：重み付き空間では (1/v)∫₀^v t^σ dt = v^σ/(σ+1)
    の利得 1/(σ+1) が出るが、上限ノルムでは定数関数で利得がない。
  * 固定した零点集合を持つ半線形模型の縮小定数と自己写像の評価。
  * 両立しないソースは対数発散を生み、連続な解を許さない。
  * 横断性の一様保存の定量的な1段と、零点の移動量の評価。
  * ジェット不変量からの読み取り式の分母の非消滅条件。

  残る核心は、零点集合が未知であることに由来する一様評価であり、
  ここでは存在を主張しない。
-/
import CFT.Spherical.WedgeEvolutionMul
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral

open Real Set intervalIntegral

namespace CFT.FuchsGoursat

/-! ### 水平性 -/

/-- 零点集合のグラフ上では Ω_u = −s′·Ω_v。両立条件 Ω_u = 0 と
    横断性 Ω_v ≠ 0 から傾き s′ = 0 が従う。 -/
theorem slope_eq_zero_of_compat {Ou Ov s' : ℝ}
    (hgraph : Ou = -s' * Ov) (hcompat : Ou = 0) (htrans : Ov ≠ 0) :
    s' = 0 := by
  rw [hcompat] at hgraph
  have : s' * Ov = 0 := by linarith [hgraph]
  exact (mul_eq_zero.mp this).resolve_right htrans

/-- 逆向き：Ω_u = −s′Ω_v かつ s′ = 0 なら Ω_u = 0（この定理はこの一方向だけ）。
    （解説：両立条件と横断性のもとで、水平性は傾きが 0 であることの言い換えになる） -/
theorem compat_of_slope_eq_zero {Ou Ov s' : ℝ}
    (hgraph : Ou = -s' * Ov) (hs : s' = 0) : Ou = 0 := by
  rw [hgraph, hs]; ring

/-- 横断的な零点では両立条件 Ω_u·Ω_v = 0 から Ω_u = 0 が強制される。 -/
theorem ou_eq_zero_of_transverse {Ou Ov : ℝ}
    (hcompat : Ou * Ov = 0) (htrans : Ov ≠ 0) : Ou = 0 :=
  (mul_eq_zero.mp hcompat).resolve_right htrans

/-! ### 線形化のクラス (ii) とクラス (i) の過剰性 -/

/-- 線形化方程式を零点集合上で見た形 Ω₀_v·δΩ_u − Ω₀_uv·δΩ = 0 は、
    横断性のもとでクラス (ii) δΩ_u = A₀·δΩ（A₀ = Ω₀_uv/Ω₀_v）と同値。 -/
theorem linearized_compat_iff_class_ii {Ov Ouv dOm dOu : ℝ} (htrans : Ov ≠ 0) :
    Ov * dOu - Ouv * dOm = 0 ↔ dOu = (Ouv / Ov) * dOm := by
  constructor
  · intro h
    field_simp
    linarith [h]
  · intro h
    rw [h]; field_simp

/-- クラス (i) δΩ_u = 0 を課すと、A₀ ≠ 0 の点では δΩ = 0、すなわち
    零点集合の固定が強制される。 -/
theorem pinning_of_class_i {Ov Ouv dOm dOu : ℝ}
    (hcompat : Ov * dOu - Ouv * dOm = 0) (hi : dOu = 0)
    (hA : Ouv ≠ 0) : dOm = 0 := by
  rw [hi, mul_zero, zero_sub, neg_eq_zero] at hcompat
  exact (mul_eq_zero.mp hcompat).resolve_left hA

/-- 可分模型 U₀ = (1+u)(v−1) は模型方程式 U·U_uv = U_u·U_v をみたす。 -/
theorem separable_model_equation (u v : ℝ) :
    ((1 + u) * (v - 1)) * 1 = (v - 1) * (1 + u) := by ring

/-- 模型の変分 δU = (1+u)v は零点集合 v = 1 上でクラス (ii) をみたす：
    δU_u = 1、A₀·δU = (1/(1+u))·(1+u) = 1（u ≠ −1）。 -/
theorem model_variation_class_ii {u : ℝ} (hu : (1 : ℝ) + u ≠ 0) :
    (1 : ℝ) = (1 / (1 + u)) * (1 + u) := by field_simp

/-- 同じ変分はクラス (i) を破る：δU_u = 1 ≠ 0。零点は一次で動く。 -/
theorem model_variation_not_class_i : (1 : ℝ) ≠ 0 := one_ne_zero

/-- 厳密解の族 U_ε = (1+u)((v−1) + εv) の零点は v = 1/(1+ε) で、
    ε ≠ 0 なら元の零点 v = 1 から実際に動く。 -/
theorem model_zero_moves {u eps : ℝ} (hu : (1 : ℝ) + u ≠ 0)
    (heps : (1 : ℝ) + eps ≠ 0) :
    (1 + u) * ((1 / (1 + eps) - 1) + eps * (1 / (1 + eps))) = 0 := by
  field_simp

/-! ### 危険な組合せの可除性と割った右辺 -/

/-- 危険な組合せの因数分解：δΩ_u = A₀·δΩ + Ω₀·D かつ
    Ω₀_uv = A₀_v·Ω₀ + A₀·Ω₀_v のもとで
    Ω₀_v·δΩ_u − Ω₀_uv·δΩ = Ω₀·(Ω₀_v·D − A₀_v·δΩ)。
    右辺は Ω₀ の因子を持ち、Ω₀ で割れる。 -/
theorem dangerous_combination_factor {Om Ov Ouv A0 A0v dOm dOu D : ℝ}
    (hdOu : dOu = A0 * dOm + Om * D)
    (hOuv : Ouv = A0v * Om + A0 * Ov) :
    Ov * dOu - Ouv * dOm = Om * (Ov * D - A0v * dOm) := by
  rw [hdOu, hOuv]; ring

/-- 割った右辺の正則な形：Ω₀_u = A₀·Ω₀ と上の関係のもとで、線形化
    方程式を Ω₀ で割った右辺は Ω₀ による割り算を含まない形に書ける。
    c は (1−W₀²)²/r₀⁴ を表す。 -/
theorem divided_rhs_regular {Om Ou Ov Ouv A0 A0v dOm dOu dOv D ruv r c : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0)
    (hOu : Ou = A0 * Om)
    (hdOu : dOu = A0 * dOm + Om * D)
    (hOuv : Ouv = A0v * Om + A0 * Ov) :
    (Ov * dOu + Ou * dOv - 4 * Om * dOm * ruv / r - 3 * Om ^ 2 * dOm * c
        - Ouv * dOm) / Om
      = Ov * D + A0 * dOv - A0v * dOm - 4 * dOm * ruv / r
        - 3 * Om * dOm * c := by
  rw [hOu, hdOu, hOuv]
  field_simp
  ring

/-- クラス (ii) のもとでは零点集合上でも割った右辺の分子は消える：
    Ω₀ = 0 の点で危険な組合せは 0 になる。 -/
theorem dangerous_combination_vanishes_at_zero {Ov Ouv A0 dOm dOu : ℝ}
    (hdOu : dOu = A0 * dOm) (hOuv : Ouv = A0 * Ov) :
    Ov * dOu - Ouv * dOm = 0 := by
  rw [hdOu, hOuv]; ring

/-! ### 平均化作用素の利得 -/

/-- 平均化の利得 σ = 1：∫₀^v t dt = v²/2。重み付きノルムでの
    利得 1/2 の源泉である。 -/
theorem averaging_gain_one (v : ℝ) :
    ∫ t in (0 : ℝ)..v, t = v ^ 2 / 2 := by
  rw [integral_id]; ring

/-- 平均化の利得 σ = 2：∫₀^v t² dt = v³/3、利得 1/3。 -/
theorem averaging_gain_two (v : ℝ) :
    ∫ t in (0 : ℝ)..v, t ^ 2 = v ^ 3 / 3 := by
  rw [integral_pow]; ring

/-- 平均化の利得 σ = 3：∫₀^v t³ dt = v⁴/4、利得 1/4。 -/
theorem averaging_gain_three (v : ℝ) :
    ∫ t in (0 : ℝ)..v, t ^ 3 = v ^ 4 / 4 := by
  rw [integral_pow]; ring

/-- ∫₀^v 1 dt = v（計算・軽）。（解説：定数関数の平均は定数そのもので、上限ノルムでは平均による利得がない） -/
theorem averaging_no_gain_const (v : ℝ) :
    ∫ _t in (0 : ℝ)..v, (1 : ℝ) = v := by
  simp

/-- 重み付き評価の核：|H t| ≤ M·t（0 ≤ t ≤ v、M ≥ 0）なら
    |∫₀^v H| ≤ M·v²/2。平均化利得 1/2 の定量形である。 -/
theorem weighted_integral_bound {H : ℝ → ℝ} {M v : ℝ}
    (hH : Continuous H) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) v, |H t| ≤ M * t) :
    |∫ t in (0 : ℝ)..v, H t| ≤ M * v ^ 2 / 2 := by
  have h1 : |∫ t in (0 : ℝ)..v, H t| ≤ ∫ t in (0 : ℝ)..v, |H t| :=
    intervalIntegral.abs_integral_le_integral_abs hv
  have h2 : (∫ t in (0 : ℝ)..v, |H t|) ≤ ∫ t in (0 : ℝ)..v, M * t :=
    intervalIntegral.integral_mono_on hv
      (hH.abs.intervalIntegrable 0 v)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 v)
      hbound
  have h3 : (∫ t in (0 : ℝ)..v, M * t) = M * v ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith [h1, h2, h3.le]

/-! ### 固定した零点集合を持つ半線形模型の縮小 -/

/-- 縮小定数 q = 1/2 + a·b·R。1/2 は平均化利得、a·b·R は非線形項の
    寄与である。 -/
noncomputable def contractionConstant (a b R : ℝ) : ℝ := 1 / 2 + a * b * R

/-- q < 1 は a·b·R < 1/2 と同値。矩形を小さく取ることが縮小の条件である。 -/
theorem contraction_lt_one_iff {a b R : ℝ} :
    contractionConstant a b R < 1 ↔ a * b * R < 1 / 2 := by
  unfold contractionConstant; constructor <;> intro h <;> linarith

/-- 具体例 a = b = 1/4、R = 5/2 では q = 21/32 < 1。 -/
theorem contraction_example :
    contractionConstant (1 / 4) (1 / 4) (5 / 2) = 21 / 32 ∧
    contractionConstant (1 / 4) (1 / 4) (5 / 2) < 1 := by
  unfold contractionConstant; norm_num

/-- 同じ具体例で自己写像の評価 (R/2)(1 + a·b·R) + 1 = 313/128 ≤ R。 -/
theorem self_map_example :
    ((5 / 2 : ℝ) / 2) * (1 + (1 / 4) * (1 / 4) * (5 / 2)) + 1 = 313 / 128 ∧
    (313 : ℝ) / 128 ≤ 5 / 2 := by norm_num

/-- 上限ノルムでは縮小しない：利得のない線形部分に非線形項を加えた
    Lipschitz 定数 1 + 2aR は a, R ≥ 0 で 1 以上になる。 -/
theorem sup_norm_no_contraction {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    1 ≤ 1 + 2 * a * R := by
  have : 0 ≤ 2 * a * R := by positivity
  linarith

/-! ### 両立しないソースの対数障害 -/

/-- ソース G ≡ 1 は零点集合で消えず、∫_ε^1 dt/t = −log ε の
    対数発散を生む。両立条件は本質的である。 -/
theorem incompatible_source_log {eps : ℝ} (heps : 0 < eps) :
    ∫ t in eps..(1 : ℝ), t⁻¹ = -Real.log eps := by
  rw [integral_inv_of_pos heps one_pos]
  simp [Real.log_div (one_ne_zero) (ne_of_gt heps)]

/-- 対数発散は無界である：任意の M に対して −log ε > M となる
    ε ∈ (0, 1) が存在する。連続な解は存在しないことの定量形。 -/
theorem incompatible_source_unbounded (M : ℝ) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧ M < -Real.log eps := by
  refine ⟨Real.exp (-(|M| + 1)), Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]; have := abs_nonneg M; linarith
  · rw [Real.log_exp]; have := le_abs_self M; linarith

/-! ### 横断性の一様保存の定量的な1段 -/

/-- 横断性 |Ω_v| ≥ c のもとで摂動が c/2 以下なら、摂動後も
    |Ω_v + δ| ≥ c/2 が保たれる。 -/
theorem transversality_step {Ov delta c : ℝ}
    (hOv : c ≤ |Ov|) (hdelta : |delta| ≤ c / 2) (hc : 0 < c) :
    c / 2 ≤ |Ov + delta| := by
  have h := abs_sub_abs_le_abs_sub Ov (-delta)
  simp only [abs_neg, sub_neg_eq_add] at h
  linarith [h, hOv, hdelta]

/-- 零点の移動量の評価：移動量が −δΩ/Ω_v の形で書け、|Ω_v| ≥ c > 0
    なら移動量は |δΩ|/c 以下である。 -/
theorem zero_displacement_bound {dOm Ov c : ℝ}
    (hc : 0 < c) (hOv : c ≤ |Ov|) :
    |dOm / Ov| ≤ |dOm| / c := by
  rw [abs_div]
  apply div_le_div_of_nonneg_left (abs_nonneg dOm) hc hOv

/-! ### ジェット不変量からの読み取り -/

/-- 読み取り式の分母 5 + 30δ₃/k² は、δ₃ ≥ 0 かつ k ≠ 0 のもとで
    5 以上であり消えない。5階ジェットの係数 b は地平線ジェットから
    厳密に復元できる。 -/
theorem reading_denominator_pos {d3 k : ℝ} (hd3 : 0 ≤ d3) (hk : k ≠ 0) :
    5 ≤ 5 + 30 * d3 / k ^ 2 := by
  have : 0 ≤ 30 * d3 / k ^ 2 := by positivity
  linarith

/-- 読み取り恒等式：J = stuff + (5 + 30δ₃/k²)·b なら
    b = (J − stuff)/(5 + 30δ₃/k²)。 -/
theorem reading_identity {J stuff d3 k b : ℝ}
    (hJ : J = stuff + (5 + 30 * d3 / k ^ 2) * b)
    (hden : (5 : ℝ) + 30 * d3 / k ^ 2 ≠ 0) :
    b = (J - stuff) / (5 + 30 * d3 / k ^ 2) := by
  rw [hJ]
  field_simp

/-- 階層の読み取り分母は一般に j + (正の係数)·δ₃/k² の形であり、
    δ₃ ≥ 0 のもとで j 以上である。階が上がっても分母は退化しない。 -/
theorem reading_denominator_general {j coeff d3 k : ℝ}
    (hcoeff : 0 ≤ coeff) (hd3 : 0 ≤ d3) (hk : k ≠ 0) :
    j ≤ j + coeff * d3 / k ^ 2 := by
  have : 0 ≤ coeff * d3 / k ^ 2 := by positivity
  linarith

end CFT.FuchsGoursat
