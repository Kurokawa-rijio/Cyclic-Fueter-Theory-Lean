/-
  体積・面積と形の変動（XV.25）、断面積一定の初期データ（XV.26）の
  有効範囲の確定。

  XV.25：正準変数 (Λ, r, P_Λ, P_r) の有限次元 Poisson 括弧を偏微分で
  定義し、体積密度 Λr² と面積 r² の伸縮生成子 D = rP_r + ΛP_Λ に対する
  重み 3、2、面積と P_r/(2r) の共役性（括弧 = 1）を証明する。
  面積一定の拘束式からは β_u = 0、sinh(2β)θ_u = 0、W_u = 0 が出るが、
  θ_u = 0 への強化は β = 0 では成り立たない（反例を与える）。
  β ≠ 0 のときだけ θ_u = 0 が従う。形の変化率の二乗の期待値 e については、
  面積の縮む向き −re < 0 は e > 0 と同値であり、e = 0 では等号、
  e < 0 では逆向きになる。有限の重み付き和としての期待値が非負である
  こと、正になる条件は別に証明する。期待値そのものの量子論的な同定は
  含まない。

  XV.26：拘束 W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)（r₀, ℓ > 0）の右辺を
  因数分解し、許容帯 1 − r₀/ℓ ≤ W² ≤ 1 + r₀/ℓ、転回点、定数解の分類、
  首 W = 0 が定数解になるのは r₀ = ℓ の場合に限ることを証明する。
  r₀ < ℓ では解は W = 0 を通らず、r₀ > ℓ では W = 0 で W′² > 0 である。
  r₀ = ℓ では W = √2/cosh(x/ℓ) が解であり、中心で最大値 √2 を取り、
  周期解ではない。さらに r₀ = ℓ の微分可能な解が周期的なら定数解
  （0 または W² = 2）であることを証明する。r₀ ≠ ℓ での非定数周期解の
  存在（楕円関数による構成）と、拘束式そのものの導出、W から初期
  データ全体を構成する段は含まない。
-/
import CFT.Spherical.ConstantAreaSlices
import CFT.Spherical.ShapeFluctuationsAreaVolume
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Filter Topology

namespace CFT.XV2526

/-! ## XV.25：Poisson 括弧と重み・共役対 -/

/-- 正準変数 (Λ, r, P_Λ, P_r) に対する Poisson 括弧。
    F、G はこの順の引数を持つ関数であり、偏微分は各引数の断面の微分で
    定義する。 -/
noncomputable def pb (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (L r pL pr : ℝ) : ℝ :=
  deriv (fun t => F t r pL pr) L * deriv (fun t => G L r t pr) pL
    - deriv (fun t => F L r t pr) pL * deriv (fun t => G t r pL pr) L
    + deriv (fun t => F L t pL pr) r * deriv (fun t => G L r pL t) pr
    - deriv (fun t => F L r pL t) pr * deriv (fun t => G L t pL pr) r

/-- 体積密度 Λr² の伸縮生成子 D = rP_r + ΛP_Λ に対する括弧は 3Λr²。
    種類：偏微分の計算 ／ 強さ：有限次元正準変数での括弧の値そのもの ／
    仮定：なし -/
theorem xv25_pb_volume_dilatation (L r pL pr : ℝ) :
    pb (fun L r _ _ => L * r ^ 2) (fun L r pL pr => r * pr + L * pL) L r pL pr
      = 3 * (L * r ^ 2) := by
  have h1 : deriv (fun t : ℝ => t * r ^ 2) L = r ^ 2 := by
    simpa using ((hasDerivAt_id L).mul_const (r ^ 2)).deriv
  have h2 : deriv (fun t : ℝ => L * t ^ 2) r = 2 * L * r := by
    have h := (((hasDerivAt_id r).pow 2).const_mul L).deriv
    simp only [id_eq, pow_one] at h
    rw [h]; ring
  have h3 : deriv (fun t : ℝ => r * pr + L * t) pL = L := by
    simpa using (((hasDerivAt_id pL).const_mul L).const_add (r * pr)).deriv
  have h4 : deriv (fun t : ℝ => r * t + L * pL) pr = r := by
    simpa using (((hasDerivAt_id pr).const_mul r).add_const (L * pL)).deriv
  have h5 : deriv (fun _ : ℝ => L * r ^ 2) pL = 0 := by simp
  have h6 : deriv (fun _ : ℝ => L * r ^ 2) pr = 0 := by simp
  simp only [pb]
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- 面積（r² に比例する量）の伸縮生成子に対する括弧は 2r²。
    種類：偏微分の計算 ／ 強さ：有限次元正準変数での括弧の値そのもの ／
    仮定：なし -/
theorem xv25_pb_area_dilatation (L r pL pr : ℝ) :
    pb (fun _ r _ _ => r ^ 2) (fun L r pL pr => r * pr + L * pL) L r pL pr
      = 2 * r ^ 2 := by
  have h1 : deriv (fun t : ℝ => t ^ 2) r = 2 * r := by
    simpa using ((hasDerivAt_id r).pow 2).deriv
  have h2 : deriv (fun t : ℝ => r * t + L * pL) pr = r := by
    simpa using (((hasDerivAt_id pr).const_mul r).add_const (L * pL)).deriv
  have h3 : deriv (fun _ : ℝ => r ^ 2) L = 0 := by simp
  have h4 : deriv (fun _ : ℝ => r ^ 2) pL = 0 := by simp
  have h5 : deriv (fun _ : ℝ => r ^ 2) pr = 0 := by simp
  simp only [pb]
  rw [h1, h2, h3, h4, h5]
  ring

/-- 面積 r² と P_r/(2r) は共役対である（括弧 = 1、r ≠ 0）。
    種類：偏微分の計算 ／ 強さ：有限次元正準変数での括弧の値そのもの ／
    仮定：r ≠ 0 -/
theorem xv25_pb_area_conjugate (L r pL pr : ℝ) (hr : r ≠ 0) :
    pb (fun _ r _ _ => r ^ 2) (fun _ r _ pr => pr / (2 * r)) L r pL pr = 1 := by
  have h1 : deriv (fun t : ℝ => t ^ 2) r = 2 * r := by
    simpa using ((hasDerivAt_id r).pow 2).deriv
  have h2 : deriv (fun t : ℝ => t / (2 * r)) pr = 1 / (2 * r) := by
    simpa using ((hasDerivAt_id pr).div_const (2 * r)).deriv
  have h3 : deriv (fun _ : ℝ => r ^ 2) L = 0 := by simp
  have h4 : deriv (fun _ : ℝ => r ^ 2) pL = 0 := by simp
  have h5 : deriv (fun _ : ℝ => r ^ 2) pr = 0 := by simp
  simp only [pb]
  rw [h1, h2, h3, h4, h5]
  field_simp

/-- 体積密度 Λr² と P_Λ/r² は共役対である（括弧 = 1、r ≠ 0）。
    伸縮生成子 D との対（重み 3）とは別の、正規化された共役量である。
    種類：偏微分の計算 ／ 強さ：有限次元正準変数での括弧の値そのもの ／
    仮定：r ≠ 0 -/
theorem xv25_pb_volume_conjugate (L r pL pr : ℝ) (hr : r ≠ 0) :
    pb (fun L r _ _ => L * r ^ 2) (fun _ r pL _ => pL / r ^ 2) L r pL pr = 1 := by
  have h1 : deriv (fun t : ℝ => t * r ^ 2) L = r ^ 2 := by
    simpa using ((hasDerivAt_id L).mul_const (r ^ 2)).deriv
  have h2 : deriv (fun t : ℝ => t / r ^ 2) pL = 1 / r ^ 2 := by
    simpa using ((hasDerivAt_id pL).div_const (r ^ 2)).deriv
  have h3 : deriv (fun _ : ℝ => L * r ^ 2) pL = 0 := by simp
  have h4 : deriv (fun _ : ℝ => L * r ^ 2) pr = 0 := by simp
  simp only [pb]
  rw [h1, h2, h3, h4]
  field_simp

/-- 重みのスケーリング表示：(Λ, r) をともに s 倍すると体積密度は s³ 倍、
    面積は s² 倍になる。括弧の重み 3、2 と一致する。
    種類：代数恒等式 ／ 強さ：スケーリングの指数のみ ／ 仮定：なし -/
theorem xv25_scaling_weights (s L r : ℝ) :
    (s * L) * (s * r) ^ 2 = s ^ 3 * (L * r ^ 2) ∧ (s * r) ^ 2 = s ^ 2 * r ^ 2 := by
  constructor <;> ring

/-- 体積密度の変化率が 0 になるのは、伸縮生成子
    D = rP_r + ΛP_Λ（P_r、P_Λ は速度で表したもの）が 0 の場合に限る。
    種類：組立て（変化率の公式の帰結）／ 強さ：N ≠ 0 の下での同値 ／
    仮定：N ≠ 0 -/
theorem xv25_volume_rate_zero_iff (r rd L Ld N : ℝ) (hN : N ≠ 0) :
    (Ld * r ^ 2 + 2 * L * r * rd = 0)
      ↔ (r * (-(L * rd + r * Ld) / N) + L * (-(r * rd) / N) = 0) := by
  rw [CFT.SF.sf_volume_rate r rd L Ld N hN]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd (neg_eq_zero.mp h1) hN
    · exact h1
  · intro h
    rw [h, mul_zero]

/-! ## XV.25：面積一定の剛性と θ_u の有効範囲 -/

/-- 面積一定の拘束式と結論 β_u = 0、sinh(2β)θ_u = 0、W_u = 0 の同値。
    種類：組立て（同値）／ 強さ：拘束式の形を仮定した上での完全な特徴付け ／
    仮定：r > 0、ℓ ≠ 0 -/
theorem xv25_area_const_iff (r β bu tu Wu l : ℝ) (hr : 0 < r) (hl : l ≠ 0) :
    (r * (bu ^ 2 + Real.sinh (2 * β) ^ 2 * tu ^ 2) + 2 * l ^ 2 * Wu ^ 2 / r = 0)
      ↔ (bu = 0 ∧ Real.sinh (2 * β) * tu = 0 ∧ Wu = 0) := by
  constructor
  · intro h
    exact CFT.SF.sf_area_const_rigid r (Real.sinh (2 * β)) bu tu Wu l hr hl h
  · rintro ⟨rfl, htu, rfl⟩
    have h1 : Real.sinh (2 * β) ^ 2 * tu ^ 2 = 0 := by
      have h2 : (Real.sinh (2 * β) * tu) ^ 2 = 0 := by rw [htu]; norm_num
      rwa [mul_pow] at h2
    simp [h1]

/-- β ≠ 0 のときは θ_u = 0 まで従う。
    種類：組立て ／ 強さ：β ≠ 0 を追加した上での結論 ／
    仮定：r > 0、ℓ ≠ 0、β ≠ 0 と拘束式 -/
theorem xv25_theta_forced_of_beta_ne (r β bu tu Wu l : ℝ) (hr : 0 < r) (hl : l ≠ 0)
    (hβ : β ≠ 0)
    (h : r * (bu ^ 2 + Real.sinh (2 * β) ^ 2 * tu ^ 2) + 2 * l ^ 2 * Wu ^ 2 / r = 0) :
    bu = 0 ∧ tu = 0 ∧ Wu = 0 := by
  obtain ⟨hbu, htu, hWu⟩ := (xv25_area_const_iff r β bu tu Wu l hr hl).mp h
  have hs : Real.sinh (2 * β) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero two_ne_zero hβ)
  exact ⟨hbu, (mul_eq_zero.mp htu).resolve_left hs, hWu⟩

/-- β = 0 では θ_u = 0 への強化は成り立たない：拘束式をみたし
    β_u = W_u = 0 でも θ_u ≠ 0 の例がある。sinh(2β)θ_u = 0 が
    正確な結論である。
    種類：反例 ／ 強さ：強化した主張の否定 ／ 仮定：なし -/
theorem xv25_theta_not_forced_at_beta_zero :
    ∃ r β bu tu Wu l : ℝ, 0 < r ∧ l ≠ 0
      ∧ r * (bu ^ 2 + Real.sinh (2 * β) ^ 2 * tu ^ 2) + 2 * l ^ 2 * Wu ^ 2 / r = 0
      ∧ bu = 0 ∧ Wu = 0 ∧ tu ≠ 0 :=
  ⟨1, 0, 0, 1, 0, 1, one_pos, one_ne_zero, by simp, rfl, rfl, one_ne_zero⟩

/-! ## XV.25：期待値の節の正確な条件 -/

/-- 量 −re の符号は e の符号で完全に決まる（r > 0）：
    縮む向き −re < 0 は e > 0 と同値、e = 0 で等号、e < 0 で逆向き。
    種類：符号の完全な分類 ／ 強さ：e の符号に関する同値の三つ組 ／
    仮定：r > 0 -/
theorem xv25_focus_sign_iff (r e : ℝ) (hr : 0 < r) :
    (-(r * e) < 0 ↔ 0 < e) ∧ (-(r * e) = 0 ↔ e = 0) ∧ (0 < -(r * e) ↔ e < 0) := by
  rcases lt_trichotomy e 0 with h | h | h
  · have hpos : 0 < -(r * e) := by
      have h1 : -(r * e) = r * (-e) := by ring
      rw [h1]; exact mul_pos hr (by linarith)
    exact ⟨by constructor <;> intro _ <;> linarith,
      by constructor <;> intro _ <;> linarith,
      by constructor <;> intro _ <;> linarith⟩
  · subst h
    simp
  · have hneg : -(r * e) < 0 := neg_neg_of_pos (mul_pos hr h)
    exact ⟨by constructor <;> intro _ <;> linarith,
      by constructor <;> intro _ <;> linarith,
      by constructor <;> intro _ <;> linarith⟩

/-- e = 0 では面積は縮む向きにならない。零点振動の期待値が正であることは
    結論の前提であり、無条件の主張にはならない。
    種類：反例 ／ 強さ：無条件化した主張の否定 ／ 仮定：r > 0 -/
theorem xv25_focus_not_unconditional (r : ℝ) (hr : 0 < r) :
    ¬ (-(r * (0 : ℝ)) < 0) := by simp

/-- 有限の重み付き和としての二乗の期待値は非負である。
    種類：有限和の評価 ／ 強さ：有限モデルの期待値のみで、場の量子論の
    期待値との同定は含まない ／ 仮定：重みは非負 -/
theorem xv25_expectation_nonneg {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i * (a i) ^ 2 :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

/-- 有限の期待値が正になる十分条件：正の重みを持つ点で値が 0 でない。
    このとき面積は縮む向きになる。
    種類：有限和の評価と組立て ／ 強さ：有限モデルの期待値のみ ／
    仮定：r > 0、重みは非負、ある点で重み正かつ値非零 -/
theorem xv25_expectation_pos_focus {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (r : ℝ) (hr : 0 < r) (hw : ∀ i ∈ s, 0 ≤ w i)
    {i0 : ι} (hi0 : i0 ∈ s) (hw0 : 0 < w i0) (ha0 : a i0 ≠ 0) :
    -(r * ∑ i ∈ s, w i * (a i) ^ 2) < 0 := by
  have hpos : 0 < ∑ i ∈ s, w i * (a i) ^ 2 :=
    lt_of_lt_of_le (mul_pos hw0 (sq_pos_of_ne_zero ha0))
      (Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) hi0)
  exact neg_neg_of_pos (mul_pos hr hpos)

/-! ## XV.26：拘束の右辺の分類 -/

/-- 断面積一定の拘束 W′² = (右辺) の右辺。 -/
noncomputable def rhs26 (r0 l W : ℝ) : ℝ :=
  (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r0 ^ 2) / (2 * l ^ 2)

/-- 右辺の因数分解：
    (W² − (1 − r₀/ℓ))((1 + r₀/ℓ) − W²)/(2r₀²)。
    種類：有理式恒等式 ／ 強さ：右辺の表示の書き換え ／ 仮定：r₀ ≠ 0、ℓ ≠ 0 -/
theorem xv26_rhs_factored (r0 l W : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    rhs26 r0 l W
      = (W ^ 2 - (1 - r0 / l)) * ((1 + r0 / l) - W ^ 2) / (2 * r0 ^ 2) := by
  unfold rhs26
  field_simp
  ring

/-- 許容帯：右辺が非負なのは 1 − r₀/ℓ ≤ W² ≤ 1 + r₀/ℓ の場合に限る。
    種類：符号の完全な分類 ／ 強さ：r₀, ℓ > 0 の下での同値 ／
    仮定：r₀ > 0、ℓ > 0 -/
theorem xv26_rhs_nonneg_iff (r0 l W : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    0 ≤ rhs26 r0 l W ↔ 1 - r0 / l ≤ W ^ 2 ∧ W ^ 2 ≤ 1 + r0 / l := by
  have ha : 0 < r0 / l := div_pos hr hl
  rw [xv26_rhs_factored r0 l W hr.ne' hl.ne']
  have hden : (0:ℝ) < 2 * r0 ^ 2 := by positivity
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · rcases mul_nonneg_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · constructor <;> linarith
      · exfalso; linarith
    · exfalso; linarith
  · rintro ⟨h1, h2⟩
    left
    exact ⟨mul_nonneg (by linarith) (by linarith), hden.le⟩

/-- 右辺が正なのは許容帯の内側 1 − r₀/ℓ < W² < 1 + r₀/ℓ の場合に限る。
    種類：符号の完全な分類 ／ 強さ：r₀, ℓ > 0 の下での同値 ／
    仮定：r₀ > 0、ℓ > 0 -/
theorem xv26_rhs_pos_iff (r0 l W : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    0 < rhs26 r0 l W ↔ 1 - r0 / l < W ^ 2 ∧ W ^ 2 < 1 + r0 / l := by
  have ha : 0 < r0 / l := div_pos hr hl
  rw [xv26_rhs_factored r0 l W hr.ne' hl.ne']
  have hden : (0:ℝ) < 2 * r0 ^ 2 := by positivity
  rw [div_pos_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · rcases mul_pos_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · constructor <;> linarith
      · exfalso; linarith
    · exfalso; linarith
  · rintro ⟨h1, h2⟩
    left
    exact ⟨mul_pos (by linarith) (by linarith), hden⟩

/-- 転回点：右辺が 0 なのは W² = 1 ± r₀/ℓ の場合に限る。
    種類：代数的同値 ／ 強さ：転回点の完全な列挙 ／ 仮定：r₀ ≠ 0、ℓ ≠ 0 -/
theorem xv26_rhs_eq_zero_iff (r0 l W : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    rhs26 r0 l W = 0 ↔ W ^ 2 = 1 + r0 / l ∨ W ^ 2 = 1 - r0 / l := by
  unfold rhs26
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (CFT.CA.ca_turning_iff r0 l (W ^ 2) hr hl).mp h
    · exfalso; exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)) h
  · intro h
    left
    exact (CFT.CA.ca_turning_iff r0 l (W ^ 2) hr hl).mpr h

/-- 定数解の分類：W ≡ c が拘束をみたすのは c² = 1 ± r₀/ℓ の場合に限る。
    種類：組立て（同値）／ 強さ：定数解の完全な分類 ／ 仮定：r₀ ≠ 0、ℓ ≠ 0 -/
theorem xv26_const_solution_iff (r0 l c : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    (∀ x : ℝ, (deriv (fun _ : ℝ => c) x) ^ 2 = rhs26 r0 l c)
      ↔ c ^ 2 = 1 + r0 / l ∨ c ^ 2 = 1 - r0 / l := by
  constructor
  · intro h
    have h0 := h 0
    simp at h0
    exact (xv26_rhs_eq_zero_iff r0 l c hr hl).mp h0.symm
  · intro h x
    simp [(xv26_rhs_eq_zero_iff r0 l c hr hl).mpr h]

/-- 首 W = 0 が定数解（不動点）になるのは r₀ = ℓ の場合に限る。
    r₀ ≠ ℓ では首は不動点ではない。
    種類：組立て（同値）／ 強さ：r₀, ℓ > 0 の下での同値 ／
    仮定：r₀ > 0、ℓ > 0 -/
theorem xv26_neck_const_iff (r0 l : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    (∀ x : ℝ, (deriv (fun _ : ℝ => (0:ℝ)) x) ^ 2 = rhs26 r0 l 0) ↔ r0 = l := by
  rw [xv26_const_solution_iff r0 l 0 hr.ne' hl.ne']
  have ha : 0 < r0 / l := div_pos hr hl
  constructor
  · rintro (h | h)
    · simp at h; linarith
    · have h1 : r0 / l = 1 := by simp at h; linarith
      exact (div_eq_one_iff_eq hl.ne').mp h1
  · intro h
    right
    rw [h]
    simp [div_self hl.ne']

/-- r₀ < ℓ では、拘束をみたす解は W = 0 を通らない（許容帯が 0 を含まない）。
    種類：組立て ／ 強さ：各点での値の制限 ／
    仮定：0 < r₀ < ℓ、解は各点で拘束をみたす -/
theorem xv26_no_zero_of_r0_lt (r0 l : ℝ) (hr : 0 < r0) (hlt : r0 < l)
    (W : ℝ → ℝ) (hW : ∀ x, (deriv W x) ^ 2 = rhs26 r0 l (W x)) (x : ℝ) :
    W x ≠ 0 := by
  intro hx
  have hl : 0 < l := lt_trans hr hlt
  have hband := (xv26_rhs_nonneg_iff r0 l (W x) hr hl).mp (by
    rw [← hW x]; exact sq_nonneg _)
  rw [hx] at hband
  have ha : r0 / l < 1 := (div_lt_one hl).mpr hlt
  have h1 := hband.1
  simp at h1
  linarith

/-- r₀ > ℓ では W = 0 の点で W′² = ((r₀/ℓ)² − 1)/(2r₀²) > 0 であり、
    解は首の値を横切る速さを持つ。不動点ではない。
    種類：組立て ／ 強さ：W = 0 での W′² の値と正値性 ／
    仮定：0 < ℓ < r₀、解は各点で拘束をみたす -/
theorem xv26_crossing_speed_of_r0_gt (r0 l : ℝ) (hl : 0 < l) (hlt : l < r0)
    (W : ℝ → ℝ) (hW : ∀ x, (deriv W x) ^ 2 = rhs26 r0 l (W x))
    (x : ℝ) (hx : W x = 0) :
    (deriv W x) ^ 2 = ((r0 / l) ^ 2 - 1) / (2 * r0 ^ 2)
      ∧ 0 < (deriv W x) ^ 2 := by
  have hr : 0 < r0 := lt_trans hl hlt
  have hval : rhs26 r0 l 0 = ((r0 / l) ^ 2 - 1) / (2 * r0 ^ 2) := by
    have hr' : r0 ≠ 0 := hr.ne'
    have hl' : l ≠ 0 := hl.ne'
    rw [xv26_rhs_factored r0 l 0 hr' hl']
    field_simp
    ring
  rw [hW x, hx, hval]
  refine ⟨rfl, ?_⟩
  have ha : 1 < r0 / l := (one_lt_div hl).mpr hlt
  apply div_pos _ (by positivity)
  nlinarith [ha]

/-! ## XV.26：r₀ = ℓ の山と周期解の分類 -/

/-- r₀ = ℓ では右辺は W²(2 − W²)/(2ℓ²) である。
    種類：有理式恒等式 ／ 強さ：右辺の表示 ／ 仮定：ℓ ≠ 0 -/
theorem xv26_rhs_neck_regime (l W : ℝ) (hl : l ≠ 0) :
    rhs26 l l W = W ^ 2 * (2 - W ^ 2) / (2 * l ^ 2) := by
  unfold rhs26
  exact CFT.CA.ca_neck_fixed W l hl

/-- 山 W(x) = √2/cosh(x/ℓ) は r₀ = ℓ の拘束を各点でみたす。
    種類：組立て（解の検証）／ 強さ：実関数としての拘束の検証 ／
    仮定：ℓ ≠ 0 -/
theorem xv26_soliton_solution (l x : ℝ) (hl : l ≠ 0) :
    (deriv (fun y : ℝ => Real.sqrt 2 * (Real.cosh (y / l))⁻¹) x) ^ 2
      = rhs26 l l (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) := by
  rw [xv26_rhs_neck_regime l _ hl]
  exact CFT.CA.ca_soliton_solution l x hl

/-- 山は偶関数であり、0 < W(x) ≤ √2、最大値 √2 は中心 x = 0 でのみ取る。
    種類：符号と最大値の評価 ／ 強さ：値域と最大点の唯一性 ／ 仮定：ℓ ≠ 0 -/
theorem xv26_soliton_bounds (l : ℝ) (hl : l ≠ 0) :
    (∀ x : ℝ, Real.sqrt 2 * (Real.cosh ((-x) / l))⁻¹
      = Real.sqrt 2 * (Real.cosh (x / l))⁻¹)
    ∧ (∀ x : ℝ, 0 < Real.sqrt 2 * (Real.cosh (x / l))⁻¹
      ∧ Real.sqrt 2 * (Real.cosh (x / l))⁻¹ ≤ Real.sqrt 2)
    ∧ (∀ x : ℝ, x ≠ 0
      → Real.sqrt 2 * (Real.cosh (x / l))⁻¹ < Real.sqrt 2) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun x => by rw [neg_div, Real.cosh_neg], fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact CFT.CA.ca_soliton_pos l x
  · have hinv : (Real.cosh (x / l))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    calc Real.sqrt 2 * (Real.cosh (x / l))⁻¹
        ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hinv hsqrt.le
      _ = Real.sqrt 2 := mul_one _
  · have hcosh : 1 < Real.cosh (x / l) :=
      Real.one_lt_cosh.mpr (div_ne_zero hx hl)
    have hinv : (Real.cosh (x / l))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcosh
    calc Real.sqrt 2 * (Real.cosh (x / l))⁻¹
        < Real.sqrt 2 * 1 := mul_lt_mul_of_pos_left hinv hsqrt
      _ = Real.sqrt 2 := mul_one _

/-- 山は周期解ではない（非零の周期を持たない）。
    種類：組立て（最大点の唯一性の帰結）／ 強さ：周期性の否定 ／
    仮定：ℓ ≠ 0、T ≠ 0 -/
theorem xv26_soliton_not_periodic (l T : ℝ) (hl : l ≠ 0) (hT : T ≠ 0) :
    ¬ Function.Periodic (fun y : ℝ => Real.sqrt 2 * (Real.cosh (y / l))⁻¹) T := by
  intro hper
  have h1 := hper 0
  simp only [zero_add] at h1
  have h0 : Real.sqrt 2 * (Real.cosh ((0:ℝ) / l))⁻¹ = Real.sqrt 2 :=
    CFT.CA.ca_soliton_at_zero l
  rw [h0] at h1
  have hlt := (xv26_soliton_bounds l hl).2.2 T hT
  linarith

/-- r₀ = ℓ の拘束の微分可能な解がどこかで 0 になれば、恒等的に 0 である。
    |W′| ≤ |W|/ℓ 型の評価から、e^{∓2x/ℓ}W² の単調性で示す。
    種類：組立て（唯一性）／ 強さ：微分可能な解に対する大域的な結論 ／
    仮定：ℓ > 0、W は微分可能で各点で拘束をみたす -/
theorem xv26_neck_unique (W : ℝ → ℝ) (l : ℝ) (hl : 0 < l)
    (hdiff : Differentiable ℝ W)
    (hode : ∀ x, (deriv W x) ^ 2 = W x ^ 2 * (2 - W x ^ 2) / (2 * l ^ 2))
    (a : ℝ) (ha : W a = 0) :
    ∀ x : ℝ, W x = 0 := by
  have hsq : ∀ x, 2 * l ^ 2 * (deriv W x) ^ 2 = W x ^ 2 * (2 - W x ^ 2) := by
    intro x
    have h := hode x
    rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl.ne'))] at h
    linear_combination h
  have hbound1 : ∀ x, 2 * W x * deriv W x ≤ 2 * W x ^ 2 / l := by
    intro x
    rw [le_div_iff₀ hl]
    nlinarith [sq_nonneg (l * deriv W x - W x), sq_nonneg (W x ^ 2), hsq x]
  have hbound2 : ∀ x, -(2 * W x ^ 2 / l) ≤ 2 * W x * deriv W x := by
    intro x
    rw [neg_le, le_div_iff₀ hl]
    nlinarith [sq_nonneg (l * deriv W x + W x), sq_nonneg (W x ^ 2), hsq x]
  have hW2 : ∀ x, HasDerivAt (fun y : ℝ => (W y) ^ 2) (2 * W x * deriv W x) x := by
    intro x
    have h := (hdiff x).hasDerivAt.pow 2
    have heq : 2 * W x * deriv W x = ((2 : ℕ) : ℝ) * W x ^ (2 - 1) * deriv W x := by
      ring
    rw [heq]
    exact h
  have hexp : ∀ (c x : ℝ), HasDerivAt (fun y : ℝ => Real.exp (c * y))
      (Real.exp (c * x) * c) x := by
    intro c x
    have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    simpa using h1.exp
  have hφdiff : Differentiable ℝ (fun x : ℝ => Real.exp (-(2 / l) * x) * (W x) ^ 2) :=
    (Real.differentiable_exp.comp (differentiable_id.const_mul _)).mul (hdiff.pow 2)
  have hψdiff : Differentiable ℝ (fun x : ℝ => Real.exp ((2 / l) * x) * (W x) ^ 2) :=
    (Real.differentiable_exp.comp (differentiable_id.const_mul _)).mul (hdiff.pow 2)
  have hφderiv : ∀ x, deriv (fun y : ℝ => Real.exp (-(2 / l) * y) * (W y) ^ 2) x ≤ 0 := by
    intro x
    have hmul := (hexp (-(2 / l)) x).mul (hW2 x)
    rw [hmul.deriv]
    have heq : Real.exp (-(2 / l) * x) * (-(2 / l)) * (W x) ^ 2
        + Real.exp (-(2 / l) * x) * (2 * W x * deriv W x)
        = Real.exp (-(2 / l) * x)
          * (2 * W x * deriv W x - 2 * W x ^ 2 / l) := by
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [hbound1 x])
  have hψderiv : ∀ x, 0 ≤ deriv (fun y : ℝ => Real.exp ((2 / l) * y) * (W y) ^ 2) x := by
    intro x
    have hmul := (hexp (2 / l) x).mul (hW2 x)
    rw [hmul.deriv]
    have heq : Real.exp ((2 / l) * x) * (2 / l) * (W x) ^ 2
        + Real.exp ((2 / l) * x) * (2 * W x * deriv W x)
        = Real.exp ((2 / l) * x)
          * (2 * W x * deriv W x + 2 * W x ^ 2 / l) := by
      ring
    rw [heq]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hbound2 x])
  have hφanti := antitone_of_deriv_nonpos hφdiff hφderiv
  have hψmono := monotone_of_deriv_nonneg hψdiff hψderiv
  intro x
  have hsq0 : W x ^ 2 = 0 := by
    rcases le_total a x with hax | hax
    · have hle : Real.exp (-(2 / l) * x) * W x ^ 2 ≤ 0 := by
        have h1 := hφanti hax
        simpa [ha] using h1
      by_contra hc
      have hpos : 0 < W x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc)
      have := mul_pos (Real.exp_pos (-(2 / l) * x)) hpos
      linarith
    · have hle : Real.exp ((2 / l) * x) * W x ^ 2 ≤ 0 := by
        have h1 := hψmono hax
        simpa [ha] using h1
      by_contra hc
      have hpos : 0 < W x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc)
      have := mul_pos (Real.exp_pos ((2 / l) * x)) hpos
      linarith
  exact (pow_eq_zero_iff two_ne_zero).mp hsq0

/-- r₀ = ℓ の拘束の微分可能な周期解は定数解に限る：
    W ≡ 0 または W² = 2 の定数。非定数周期解は存在しない。
    種類：組立て（周期解の分類）／ 強さ：微分可能な周期解に対する
    完全な分類 ／ 仮定：ℓ > 0、周期 T > 0、W は微分可能で各点で
    拘束をみたす -/
theorem xv26_periodic_neck_regime (W : ℝ → ℝ) (l T : ℝ) (hl : 0 < l) (hT : 0 < T)
    (hdiff : Differentiable ℝ W)
    (hode : ∀ x, (deriv W x) ^ 2 = rhs26 l l (W x))
    (hper : Function.Periodic W T) :
    ∃ c : ℝ, (∀ x : ℝ, W x = c) ∧ (c = 0 ∨ c ^ 2 = 2) := by
  have hode' : ∀ x, (deriv W x) ^ 2 = W x ^ 2 * (2 - W x ^ 2) / (2 * l ^ 2) := by
    intro x
    rw [hode x, xv26_rhs_neck_regime l (W x) hl.ne']
  obtain ⟨c, -, hcmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hT.le) hdiff.continuous.continuousOn
  obtain ⟨d, -, hdmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hT.le) hdiff.continuous.continuousOn
  have hglobal_max : ∀ x : ℝ, W x ≤ W c := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT x
    rw [hxy]
    exact isMaxOn_iff.mp hcmax y ⟨hy.1, hy.2.le⟩
  have hglobal_min : ∀ x : ℝ, W d ≤ W x := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT x
    rw [hxy]
    exact isMinOn_iff.mp hdmin y ⟨hy.1, hy.2.le⟩
  have hderivc : deriv W c = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hglobal_max)
  have hderivd : deriv W d = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hglobal_min)
  have hcrit : ∀ x : ℝ, deriv W x = 0 → W x = 0 ∨ W x ^ 2 = 2 := by
    intro x hx
    have h := hode' x
    rw [hx] at h
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0] at h
    have hnum : W x ^ 2 * (2 - W x ^ 2) = 0 := by
      have h1 : W x ^ 2 * (2 - W x ^ 2) / (2 * l ^ 2) = 0 := h.symm
      exact (div_eq_zero_iff.mp h1).resolve_right
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl.ne'))
    rcases mul_eq_zero.mp hnum with h1 | h1
    · left
      exact (pow_eq_zero_iff two_ne_zero).mp h1
    · right
      linarith
  rcases hcrit c hderivc with hc0 | hc2
  · exact ⟨0, xv26_neck_unique W l hl hdiff hode' c hc0, Or.inl rfl⟩
  rcases hcrit d hderivd with hd0 | hd2
  · exact ⟨0, xv26_neck_unique W l hl hdiff hode' d hd0, Or.inl rfl⟩
  by_cases hcd : W c = W d
  · refine ⟨W c, fun x => ?_, Or.inr hc2⟩
    have h1 := hglobal_max x
    have h2 := hglobal_min x
    linarith
  · exfalso
    have hsq : W d ^ 2 = W c ^ 2 := by rw [hd2, hc2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hcd h.symm
    · have hdc : W d ≤ W c := hglobal_min c
      have hcpos : 0 < W c := by
        by_contra hc
        push_neg at hc
        have hc0 : W c = 0 := by linarith
        rw [hc0] at hc2
        norm_num at hc2
      have hdneg : W d < 0 := by linarith
      obtain ⟨e, -, he0⟩ := intermediate_value_uIcc
        (a := d) (b := c) hdiff.continuous.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨hdneg.le, hcpos.le⟩))
      have hall := xv26_neck_unique W l hl hdiff hode' e he0
      have hcc := hall c
      linarith

/-! ## 組立て -/

/-- XV.25 の修正形の連言：重み 3、2、面積の共役対、面積一定の剛性
    （sinh(2β)θ_u = 0 まで）、期待値 e > 0 の下での縮む向き。
    拘束式と e の同定は入力として明示する。
    種類：組立て定理（連言）／ 強さ：入力を明示した上での主張全体 ／
    仮定：r > 0、ℓ ≠ 0、拘束式、e > 0 -/
theorem xv25_headline_assembly (L r pL pr β bu tu Wu l e : ℝ)
    (hr : 0 < r) (hl : l ≠ 0) (he : 0 < e)
    (hcon : r * (bu ^ 2 + Real.sinh (2 * β) ^ 2 * tu ^ 2)
      + 2 * l ^ 2 * Wu ^ 2 / r = 0) :
    pb (fun L r _ _ => L * r ^ 2) (fun L r pL pr => r * pr + L * pL) L r pL pr
        = 3 * (L * r ^ 2)
      ∧ pb (fun _ r _ _ => r ^ 2) (fun L r pL pr => r * pr + L * pL) L r pL pr
        = 2 * r ^ 2
      ∧ pb (fun _ r _ _ => r ^ 2) (fun _ r _ pr => pr / (2 * r)) L r pL pr = 1
      ∧ bu = 0 ∧ Real.sinh (2 * β) * tu = 0 ∧ Wu = 0
      ∧ -(r * e) < 0 := by
  obtain ⟨hbu, htu, hWu⟩ := (xv25_area_const_iff r β bu tu Wu l hr hl).mp hcon
  exact ⟨xv25_pb_volume_dilatation L r pL pr, xv25_pb_area_dilatation L r pL pr,
    xv25_pb_area_conjugate L r pL pr hr.ne', hbu, htu, hWu,
    neg_neg_of_pos (mul_pos hr he)⟩

/-- XV.26 の修正形の連言：許容帯、転回点、定数解の分類、首が不動点に
    なる条件、山の解と非周期性、r₀ = ℓ での周期解の分類。
    r₀ ≠ ℓ での非定数周期解の存在は含まない。
    種類：組立て定理（連言）／ 強さ：拘束の右辺に関する主張全体 ／
    仮定：r₀ > 0、ℓ > 0 -/
theorem xv26_headline_assembly (r0 l : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    (∀ W : ℝ, 0 ≤ rhs26 r0 l W ↔ 1 - r0 / l ≤ W ^ 2 ∧ W ^ 2 ≤ 1 + r0 / l)
      ∧ (∀ W : ℝ, rhs26 r0 l W = 0 ↔ W ^ 2 = 1 + r0 / l ∨ W ^ 2 = 1 - r0 / l)
      ∧ (∀ c : ℝ, (∀ x : ℝ, (deriv (fun _ : ℝ => c) x) ^ 2 = rhs26 r0 l c)
        ↔ c ^ 2 = 1 + r0 / l ∨ c ^ 2 = 1 - r0 / l)
      ∧ ((∀ x : ℝ, (deriv (fun _ : ℝ => (0:ℝ)) x) ^ 2 = rhs26 r0 l 0) ↔ r0 = l)
      ∧ (∀ x : ℝ, (deriv (fun y : ℝ => Real.sqrt 2 * (Real.cosh (y / l))⁻¹) x) ^ 2
        = rhs26 l l (Real.sqrt 2 * (Real.cosh (x / l))⁻¹))
      ∧ (∀ T : ℝ, T ≠ 0
        → ¬ Function.Periodic (fun y : ℝ => Real.sqrt 2 * (Real.cosh (y / l))⁻¹) T)
      ∧ (∀ (W : ℝ → ℝ) (T : ℝ), 0 < T → Differentiable ℝ W
        → (∀ x, (deriv W x) ^ 2 = rhs26 l l (W x))
        → Function.Periodic W T
        → ∃ c : ℝ, (∀ x : ℝ, W x = c) ∧ (c = 0 ∨ c ^ 2 = 2)) := by
  refine ⟨fun W => xv26_rhs_nonneg_iff r0 l W hr hl,
    fun W => xv26_rhs_eq_zero_iff r0 l W hr.ne' hl.ne',
    fun c => xv26_const_solution_iff r0 l c hr.ne' hl.ne',
    xv26_neck_const_iff r0 l hr hl,
    fun x => xv26_soliton_solution l x hl.ne',
    fun T hT => xv26_soliton_not_periodic l T hl.ne' hT,
    fun W T hT hdiff hode hper =>
      xv26_periodic_neck_regime W l T hl hT hdiff hode hper⟩

end CFT.XV2526
