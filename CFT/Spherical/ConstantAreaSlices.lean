/-
  垂直に切った断面積がどこでも一定(r(x) = r₀)という条件を課した初期データに関係する代数恒等式

  時間対称な切り口のハミルトン拘束 −4r r″ + 2(1 − r′²) = 4ℓ²(W′² + (1 − W²)²/(2r²)) に
  r′ = 0、r″ = 0 を入れた式を仮定として受け取る(拘束式そのものの導出はこのファイルでは行わない)。
  * `ca_constraint`:仮定した拘束式から W′² = (1 − ℓ²(1 − W²)²/r²)/(2ℓ²) を解く代数変形。
    W′ の符号は決まらない。
  * `ca_turning`:W² = 1 + r₀/ℓ を代入すると分子 1 − ℓ²(1 − W²)²/r₀² が 0 になること。
  * `ca_turning_both`、`ca_turning_iff`:分子が 0 になるのは W² = 1 ± r₀/ℓ の二つの値の場合に限る
    (W² への代入としての同値)。実数の W が存在するかは右辺が非負かどうかによる
    (r₀, ℓ > 0 なら 1 − r₀/ℓ 側は r₀ ≤ ℓ のときに限って実数の W を与える)。
  * `ca_neck_fixed`:r = ℓ の場合の右辺の書き換え W²(2 − W²)/(2ℓ²)。W = 0 では右辺も 0 になるが、
    微分方程式の不動点としての主張は形式化していない。
  * `ca_soliton_deriv`、`ca_soliton`:q/cosh(x/ℓ) の微分公式と、関係式を仮定した上での代数恒等式。
    √2/cosh(x/ℓ) が第一積分 (W′)² = W²(2 − W²)/(2ℓ²) をみたすことは `ca_soliton_solution` で示す。両端での漸近と周期解の存在は示していない。
  * `ca_collapse`:量 −(1 − ℓ²(1 − W²)²/r²) が −2ℓ²W′² に等しく 0 以下であること。
    面積の時間発展そのものは形式化していない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.CA

/-- 仮定した拘束式(r′ = r″ = 0 代入済み)から W1² の表示を解く。
種類: 代数変形 ／ 強さ: 仮定した式からの書き換えのみで、拘束式自体と W1 の符号は扱わない ／ 仮定: l ≠ 0 と拘束式 hH -/
theorem ca_constraint (r W W1 l : ℝ) (hl : l ≠ 0)
    (hH : -4 * r * 0 + 2 * (1 - (0 : ℝ) ^ 2) = 4 * l ^ 2 * (W1 ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r ^ 2))) :
    W1 ^ 2 = (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2) / (2 * l ^ 2) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl))]
  linear_combination (-1 / 2 : ℝ) * hH

/-- W² = 1 + r0/l を代入すると分子 1 − l²(1 − W²)²/r0² が 0 になる。
種類: 代入計算 ／ 強さ: 二根のうち一方の根での値のみ ／ 仮定: r0 ≠ 0、l ≠ 0 -/
theorem ca_turning (r0 l : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    1 - l ^ 2 * (1 - (1 + r0 / l)) ^ 2 / r0 ^ 2 = 0 := by
  field_simp

/-- W² = 1 ± r0/l の両方で分子 1 − l²(1 − W²)²/r0² が 0 になる。
種類: 代入計算 ／ 強さ: 二根の両方での値のみで、実数の W の存在は扱わない ／ 仮定: r0 ≠ 0、l ≠ 0 -/
theorem ca_turning_both (r0 l : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    1 - l ^ 2 * (1 - (1 + r0 / l)) ^ 2 / r0 ^ 2 = 0
      ∧ 1 - l ^ 2 * (1 - (1 - r0 / l)) ^ 2 / r0 ^ 2 = 0 :=
  ⟨ca_turning r0 l hr hl, by field_simp⟩

/-- 分子 1 − l²(1 − W2)²/r0² が 0 になるのは、W2 = 1 + r0/l または W2 = 1 − r0/l の場合に限る
(W2 は W² の値を表す実数)。
種類: 代数的同値 ／ 強さ: 分子が 0 になる W2 の値の完全な列挙(二根)で、実数の W の存在は扱わない ／ 仮定: r0 ≠ 0、l ≠ 0(符号・大小は仮定しない) -/
theorem ca_turning_iff (r0 l W2 : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    1 - l ^ 2 * (1 - W2) ^ 2 / r0 ^ 2 = 0 ↔ W2 = 1 + r0 / l ∨ W2 = 1 - r0 / l := by
  constructor
  · intro h
    have hdiv : l ^ 2 * (1 - W2) ^ 2 / r0 ^ 2 = 1 := by linarith
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hr)] at hdiv
    have hsq : (l * (1 - W2)) ^ 2 = r0 ^ 2 := by linear_combination hdiv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · right
      have h2 : 1 - W2 = r0 / l := by
        rw [eq_div_iff hl]
        linear_combination h1
      linarith
    · left
      have h2 : 1 - W2 = -(r0 / l) := by
        rw [← neg_div, eq_div_iff hl]
        linear_combination h1
      linarith
  · intro h
    rcases h with rfl | rfl
    · exact ca_turning r0 l hr hl
    · exact (ca_turning_both r0 l hr hl).2

/-- r = l の場合の右辺の書き換え。W = 0 では右辺も 0 になる。
種類: 有理式恒等式 ／ 強さ: 右辺の表示の書き換えのみで、不動点としての主張は含まない ／ 仮定: l ≠ 0 -/
theorem ca_neck_fixed (W l : ℝ) (hl : l ≠ 0) :
    (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / l ^ 2) / (2 * l ^ 2) = W ^ 2 * (2 - W ^ 2) / (2 * l ^ 2) := by
  field_simp
  ring

/-- q/cosh(y/l) の y = x での微分の表示。
種類: 微分公式 ／ 強さ: 微分の値の表示のみで、微分方程式の解であることは含まない ／ 仮定: なし(q、l、x は任意の実数) -/
theorem ca_soliton_deriv (q l x : ℝ) :
    HasDerivAt (fun y : ℝ => q * (Real.cosh (y / l))⁻¹)
      (q * (-(Real.sinh (x / l) * (1 / l)) / Real.cosh (x / l) ^ 2)) x :=
  ((((hasDerivAt_id' x).div_const l).cosh).inv (ne_of_gt (Real.cosh_pos _))).const_mul q

/-- 関係式を仮定した上での代数恒等式(微分の二乗と W²(2 − W²) 型の量の対応の代数部分)。
種類: 代数恒等式 ／ 強さ: 抽象的な実数に対する恒等式のみで、解であることや漸近は含まない ／ 仮定: q² = 2、ch² − sh² = 1、ch·ci = 1 -/
theorem ca_soliton (q sh ch ci li : ℝ) (hq : q ^ 2 = 2) (hcs : ch ^ 2 - sh ^ 2 = 1)
    (hci : ch * ci = 1) :
    (-q * sh * li * ci ^ 2) ^ 2 = (q * ci) ^ 2 * (2 - (q * ci) ^ 2) * li ^ 2 / 2 := by
  have h1 : sh ^ 2 * ci ^ 2 = 1 - ci ^ 2 := by
    linear_combination (-ci ^ 2) * hcs + (ch * ci + 1) * hci
  linear_combination (2 * li ^ 2 * ci ^ 2) * h1
    + (sh ^ 2 * li ^ 2 * ci ^ 4 - ci ^ 2 * li ^ 2 + (q ^ 2 + 2) * ci ^ 4 * li ^ 2 / 2) * hq

/-- W1² の表示を仮定すると、−(1 − l²(1 − W²)²/r²) = −2l²W1² ≤ 0。
種類: 代数恒等式と符号の評価 ／ 強さ: この量の符号のみで、面積の時間発展は含まない ／ 仮定: l ≠ 0 と W1² の表示 hW -/
theorem ca_collapse (r W W1 l : ℝ) (hl : l ≠ 0)
    (hW : W1 ^ 2 = (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2) / (2 * l ^ 2)) :
    -(1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2) = -(2 * l ^ 2 * W1 ^ 2)
      ∧ -(2 * l ^ 2 * W1 ^ 2) ≤ 0 := by
  have h2 : 2 * l ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)
  rw [eq_div_iff h2] at hW
  constructor
  · linarith
  · have : 0 ≤ 2 * l ^ 2 * W1 ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    linarith

/-- 組立て：面積一定の拘束式（r′ = r″ = 0 代入済み）の下で、W′ = 0 となるのは
    W² が二根 1 ± r0/l のいずれかに等しい場合に限る。`ca_constraint` で
    W1² の表示を得て、`ca_turning_iff` の二根の完全列挙と合わせたもの。
    実数の W が存在するか（右辺の非負性）は扱わない。
    種類: 組立て定理（同値）／ 強さ: 拘束式の下での転回点の完全な特徴付け ／
    仮定: r0 ≠ 0、l ≠ 0 と拘束式 hH -/
theorem ca_turning_point_iff (r0 W W1 l : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0)
    (hH : -4 * r0 * 0 + 2 * (1 - (0 : ℝ) ^ 2)
      = 4 * l ^ 2 * (W1 ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r0 ^ 2))) :
    W1 = 0 ↔ W ^ 2 = 1 + r0 / l ∨ W ^ 2 = 1 - r0 / l := by
  have hW1 := ca_constraint r0 W W1 l hl hH
  have hden : (2 * l ^ 2 : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)
  have hnum : (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r0 ^ 2 = 0)
      ↔ W ^ 2 = 1 + r0 / l ∨ W ^ 2 = 1 - r0 / l :=
    ca_turning_iff r0 l (W ^ 2) hr hl
  constructor
  · intro h0
    apply hnum.mp
    have : W1 ^ 2 = 0 := by rw [h0]; norm_num
    rw [hW1] at this
    exact (div_eq_zero_iff.mp this).resolve_right hden
  · intro hroot
    have h0 : W1 ^ 2 = 0 := by
      rw [hW1, hnum.mpr hroot]
      norm_num
    exact (pow_eq_zero_iff two_ne_zero).mp h0

/-- 存在側（＋の根）：r0, l > 0 なら W² = 1 + r0/l をみたす実数 W が
    存在し、その W で分子 1 − l²(1 − W²)²/r0² は 0 になる。
    種類: 組立て定理（存在）／ 強さ: 右辺の非負性と平方根による存在の明示 ／
    仮定: 0 < r0、0 < l -/
theorem ca_turning_exists_pos (r0 l : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    ∃ W : ℝ, W ^ 2 = 1 + r0 / l
      ∧ 1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r0 ^ 2 = 0 := by
  have hnonneg : 0 ≤ 1 + r0 / l := by positivity
  refine ⟨Real.sqrt (1 + r0 / l), Real.sq_sqrt hnonneg, ?_⟩
  rw [Real.sq_sqrt hnonneg]
  exact ca_turning r0 l (ne_of_gt hr) (ne_of_gt hl)

/-- 存在側（−の根）：0 < r0 ≤ l なら W² = 1 − r0/l をみたす実数 W が
    存在し、その W で分子は 0 になる。r0 > l では右辺が負になり
    実数の W は存在しない（ca_turning_iff の二根は W² の値の列挙であり、
    実数 W の存在とは別である）。
    種類: 組立て定理（存在）／ 強さ: 右辺の非負性と平方根による存在の明示 ／
    仮定: 0 < r0、r0 ≤ l（l > 0 は従う） -/
theorem ca_turning_exists_neg (r0 l : ℝ) (hr : 0 < r0) (hle : r0 ≤ l) :
    ∃ W : ℝ, W ^ 2 = 1 - r0 / l
      ∧ 1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r0 ^ 2 = 0 := by
  have hl : 0 < l := lt_of_lt_of_le hr hle
  have hnonneg : 0 ≤ 1 - r0 / l := by
    rw [sub_nonneg, div_le_one hl]
    exact hle
  refine ⟨Real.sqrt (1 - r0 / l), Real.sq_sqrt hnonneg, ?_⟩
  rw [Real.sq_sqrt hnonneg]
  exact (ca_turning_both r0 l (ne_of_gt hr) (ne_of_gt hl)).2

/-- −の根の非存在側：r0 > l > 0 なら W² = 1 − r0/l をみたす実数 W は
    存在しない。
    種類: 補題 ／ 強さ: 右辺の負性による非存在 ／ 仮定: 0 < l、l < r0 -/
theorem ca_turning_not_exists_neg (r0 l : ℝ) (hl : 0 < l) (hgt : l < r0) :
    ¬ ∃ W : ℝ, W ^ 2 = 1 - r0 / l := by
  rintro ⟨W, hW⟩
  have hneg : 1 - r0 / l < 0 := by
    rw [sub_neg, one_lt_div hl]
    exact hgt
  rw [← hW] at hneg
  exact not_lt_of_ge (sq_nonneg W) hneg


/-- ソリトン W(x) = √2/cosh(x/l) は、l ≠ 0 のとき拘束式の第一積分
    (W′)² = W²(2 − W²)/(2l²) を各点でみたす。`ca_soliton_deriv` の微分表示と
    `ca_soliton` の代数恒等式の組立てであり、周期解の存在や大域的な初期データの
    構成は含まない。
    種類: 組立て定理（解の検証）／ 強さ: 実関数としての第一積分の検証 ／ 仮定: l ≠ 0 -/
theorem ca_soliton_solution (l x : ℝ) (hl : l ≠ 0) :
    (deriv (fun y : ℝ => Real.sqrt 2 * (Real.cosh (y / l))⁻¹) x) ^ 2
      = (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) ^ 2
        * (2 - (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) ^ 2) / (2 * l ^ 2) := by
  have hderiv := (ca_soliton_deriv (Real.sqrt 2) l x).deriv
  rw [hderiv]
  have hq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcs : Real.cosh (x / l) ^ 2 - Real.sinh (x / l) ^ 2 = 1 := by
    rw [Real.cosh_sq]; ring
  have hci : Real.cosh (x / l) * (Real.cosh (x / l))⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt (Real.cosh_pos _))
  have h := ca_soliton (Real.sqrt 2) (Real.sinh (x / l)) (Real.cosh (x / l))
    (Real.cosh (x / l))⁻¹ (l⁻¹) hq hcs hci
  have hc : Real.cosh (x / l) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hL : (Real.sqrt 2 * (-(Real.sinh (x / l) * (1 / l))
        / Real.cosh (x / l) ^ 2)) ^ 2
      = (-Real.sqrt 2 * Real.sinh (x / l) * l⁻¹
        * (Real.cosh (x / l))⁻¹ ^ 2) ^ 2 := by
    field_simp
  have hR : (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) ^ 2
        * (2 - (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) ^ 2) / (2 * l ^ 2)
      = (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) ^ 2
        * (2 - (Real.sqrt 2 * (Real.cosh (x / l))⁻¹) ^ 2) * l⁻¹ ^ 2 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl))]
    field_simp
    ring
  rw [hL, hR]
  exact h

/-- ソリトンの中心値 W(0) = √2（折り返し W² = 2 の点）。
    種類: 代入計算 ／ 強さ: 中心値のみ ／ 仮定: なし -/
theorem ca_soliton_at_zero (l : ℝ) :
    Real.sqrt 2 * (Real.cosh ((0 : ℝ) / l))⁻¹ = Real.sqrt 2 := by
  simp

/-- ソリトンは至る所正である。
    種類: 符号の評価 ／ 強さ: 正値性のみで漸近は含まない ／ 仮定: なし -/
theorem ca_soliton_pos (l x : ℝ) :
    0 < Real.sqrt 2 * (Real.cosh (x / l))⁻¹ :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (inv_pos.mpr (Real.cosh_pos _))

end CFT.CA
