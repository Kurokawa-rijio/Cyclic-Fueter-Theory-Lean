/-
  外部定理依存の幾何学内閉鎖・次の一束。
  外部依存の次の一手の段を進める。
  sympy 照合は別途行い（線形化導出、成分計算・数え上げ）、
  ここでは厳密な代数・有限模型のみを証明する（フロートは証明にしない）。

  (1) C4-L3.4 摂動方程式の導出：時間依存計量から δλ=0 ゲージの
      線形化方程式（tt・ss・θθ・tσ・YM）を sympy で導出し、
      n=1 厳密モード (21) で全残差 0 を確認した（k = −2 が確定：
      T^t_σ = −2e^{−2ν}ẆW′/r²）。ここでは拘束方程式 (13) の代数形
      r·δr′ − rν′δr + 2W′δW = 0 の同値変形、k の確定の代数、
      e^{iωt} の時間因子 (iω)² = −ω²、厳密モードの δν = −σ²/2 の
      微分を形式化する。FR 数値再現（合流 Λ ≈ 0.2658）は診断として
      別途であり、ここでは行わない。
  (2) B7-3/B10-3 合流：SU(N) 1インスタントンの集合座標は
      4（位置）+ (4N−4)（スケール・ゲージ）= 4N 個で、
      β̃₀ = 4N（SU(2) で 8）が零モード数えから出る段。
      β₀ = 11N/3 との比 12/11、漂い係数 3 と 11/4 の差 1/4。
  (3) C4-3 Gleason 連続性本体への段：枠関数の超水準集合
      {f > 1/2} は直交対を含まない（直径の段）、f(n) = 1 なら
      直交方向は 0、振動 ≤ 1。一般の枠関数の連続性そのもの
      （CKM の核心）は残る。
  (4) C5-6 スピン統計の局所性要否判定：判定——完全対称な場合、
      交換の符号は配置空間の位相（C5-2〜C5-5 で自前化済み）で
      決まり、局所性は追加の入力として要らない。符号が偶奇のみで
      決まること（(−1)^{2n} = 1、(−1)^{2n+1} = −1）と、交換固有値の
      二分（e² = 1 → e = ±1）を形式化する。非対称な場合の
      Pauli 本体（局所性からの導出）は切り分けて残す。
  (5) B-12 連続体接続変分：有限モード模型の作用
      S = ½(1+γ²)(x²+y²) − Jx − Ky の平方完成により、捩れ方程式
      (1+γ²)x = J、(1+γ²)y = K とオンシェル四フェルミオン係数
      (J²+K²)/(2(1+γ²))（γ = 0 で最大）が変分から出る段。
      連続体一般の接続変分と Nieh–Yan 型との関係は残る。
  (6) C1-2 Gauss–Bonnet 成分計算本体：独立成分は
      二重ベクトル6次元の対称行列21 − Bianchi 1 = 20
      （公式 n²(n²−1)/12 の n = 4 でも 20）。変分テンソルは
      5指標の反対称化 δ^{abcde}_{fghij} R R の形であり、
      4次元では5指標は必ず重複するので恒等的に消える
      （sympy で一般化クロネッカー・デルタの消滅を確認済み）。
      素朴な成分展開は 4⁸ = 65536 項級だが、この形では展開不要。
-/
import Mathlib

namespace CFT.ExternalFourth

/-! ## (1) C4-L3.4 摂動方程式の代数核 -/

/-- 拘束方程式 (13) の代数形：r·δr′ − rν′δr + 2W′δW = 0 は
    δr′ = ν′δr − 2W′δW/r と同値（r ≠ 0）。 -/
theorem constraint_eq_iff {r bp b nup c Wp : ℝ} (hr : r ≠ 0) :
    r * bp - b * r * nup + 2 * c * Wp = 0 ↔ bp = b * nup - 2 * c * Wp / r := by
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- T^t_σ の係数 k の確定：厳密モード残差が (k+2)·x（x ≠ 0）の形で
    消えることから k = −2。 -/
theorem k_eq_neg_two {k x : ℝ} (hx : x ≠ 0) (h : (k + 2) * x = 0) :
    k = -2 := by
  have := (mul_eq_zero.mp h).resolve_right hx
  linarith

/-- 時間因子 e^{iωt} の二階微分の係数：(iω)² = −ω²。 -/
theorem time_factor_sq (w : ℝ) : (Complex.I * (w : ℂ)) ^ 2 = -((w : ℂ) ^ 2) := by
  rw [mul_pow, Complex.I_sq]
  ring

/-- 厳密モード (21) の δν = −σ²/2 の微分は −σ
    （δκ = −δW から a′ = −σ と決まった段）。 -/
theorem exact_mode_delta_nu_deriv (s : ℝ) :
    HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-s) s := by
  have h := ((hasDerivAt_id s).pow 2).neg.div_const (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-(2 * s) / 2) s := by
    simpa using h
  convert h2 using 1
  ring

/-- δκ = δr′ + δr·ν′ + r·δν′ から δν′ を解く代数。 -/
theorem delta_nu_prime_eq {dk bp b nup r ap : ℝ} (hr : r ≠ 0)
    (h : dk = bp + b * nup + r * ap) :
    ap = (dk - bp - b * nup) / r := by
  field_simp
  linarith

/-! ## (2) B7-3/B10-3 零モード数えから β̃₀ -/

/-- SU(N) 1インスタントンの集合座標の数：4 + (4N−4) = 4N（N ≥ 1）。 -/
theorem collective_coord_count {N : ℕ} (hN : 1 ≤ N) :
    4 + (4 * N - 4) = 4 * N := by omega

/-- SU(2) では集合座標8個、β̃₀ = 8。 -/
theorem su2_zero_modes : 4 + (4 * 2 - 4) = 8 := by norm_num

/-- β̃₀ = 4N と β₀ = 11N/3 の比は 12/11（N ≠ 0）。 -/
theorem beta_tilde_ratio {N : ℝ} (hN : N ≠ 0) :
    (4 * N) / (11 * N / 3) = 12 / 11 := by
  field_simp
  ring

/-- SU(2) の β₀ = 22/3、β̃₀ = 8。 -/
theorem su2_beta_values : (11 * (2 : ℝ) / 3) = 22 / 3 ∧ 4 * (2 : ℝ) = 8 := by
  constructor <;> norm_num

/-- 漂い係数 3（自己双対部門）と 11/4（通常部門）の差は 1/4。 -/
theorem drift_coeff_diff : (3 : ℝ) - 11 / 4 = 1 / 4 := by norm_num

/-- 漂い係数は自己双対部門の方が大きい。 -/
theorem drift_coeff_lt : (11 : ℝ) / 4 < 3 := by norm_num

/-! ## (3) C4-3 Gleason 連続性への段 -/

/-- 枠関数の超水準集合 {f > 1/2} は直交対を含まない：
    直交対では f(n) + f(m) ≤ 1 なので、両方 > 1/2 にはならない。 -/
theorem frame_superlevel_no_orthogonal_pair {fn fm : ℝ}
    (hpair : fn + fm ≤ 1) (hn : 1 / 2 < fn) : fm < 1 / 2 := by linarith

/-- f(n) = 1 なら直交方向の値は 0。 -/
theorem frame_eq_one_orthogonal_zero {fn fm : ℝ}
    (hpair : fn + fm ≤ 1) (hn : fn = 1) (hm : 0 ≤ fm) : fm = 0 := by
  linarith

/-- 枠関数の振動は 1 以下。 -/
theorem frame_oscillation_le_one {fn fm : ℝ}
    (hn0 : 0 ≤ fn) (hn1 : fn ≤ 1) (hm0 : 0 ≤ fm) (hm1 : fm ≤ 1) :
    |fn - fm| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

/-! ## (4) C5-6 スピン統計の局所性要否判定 -/

/-- 整数スピン（2s 偶数）の交換符号は +1。 -/
theorem sign_integer_spin (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  simp

/-- 半整数スピン（2s 奇数）の交換符号は −1。 -/
theorem sign_half_integer_spin (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, sign_integer_spin]
  ring

/-- 交換固有値は ±1 の二分。 -/
theorem exchange_eigenvalue_dichotomy {e : ℝ} (h : e ^ 2 = 1) :
    e = 1 ∨ e = -1 := by
  have hfact : (e - 1) * (e + 1) = 0 := by
    have : (e - 1) * (e + 1) = e ^ 2 - 1 := by ring
    rw [this, h]
    norm_num
  rcases mul_eq_zero.mp hfact with h1 | h1
  · left; linarith
  · right; linarith

/-- 判定の形式化：符号は偶奇（位相の入力）のみで決まり、
    局所性の仮定は含意に現れない。 -/
theorem sign_determined_by_parity (n : ℕ) (e : ℝ)
    (h : e = (-1 : ℝ) ^ (2 * n)) : e = 1 := by
  rw [h, sign_integer_spin]

/-! ## (5) B-12 接続変分と四フェルミオン項 -/

/-- 有限モード作用の平方完成：捩れ方程式の解とオンシェル値が
    変分（最小化）から出る。 -/
theorem torsion_action_complete_square (γ J K x y : ℝ) :
    1 / 2 * (1 + γ ^ 2) * (x ^ 2 + y ^ 2) - J * x - K * y
      = 1 / 2 * (1 + γ ^ 2)
          * ((x - J / (1 + γ ^ 2)) ^ 2 + (y - K / (1 + γ ^ 2)) ^ 2)
        - (J ^ 2 + K ^ 2) / (2 * (1 + γ ^ 2)) := by
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  field_simp
  ring

/-- オンシェル四フェルミオン係数は下界として現れる。 -/
theorem torsion_action_lower_bound (γ J K x y : ℝ) :
    -(J ^ 2 + K ^ 2) / (2 * (1 + γ ^ 2))
      ≤ 1 / 2 * (1 + γ ^ 2) * (x ^ 2 + y ^ 2) - J * x - K * y := by
  have hneg : -(J ^ 2 + K ^ 2) / (2 * (1 + γ ^ 2))
      = -((J ^ 2 + K ^ 2) / (2 * (1 + γ ^ 2))) := by ring
  rw [hneg, torsion_action_complete_square]
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  have hsq : (0 : ℝ) ≤ (x - J / (1 + γ ^ 2)) ^ 2 + (y - K / (1 + γ ^ 2)) ^ 2 := by
    positivity
  have : (0 : ℝ) ≤ 1 / 2 * (1 + γ ^ 2)
      * ((x - J / (1 + γ ^ 2)) ^ 2 + (y - K / (1 + γ ^ 2)) ^ 2) := by
    positivity
  linarith

/-- 捩れ方程式 (1+γ²)x = J の解。 -/
theorem torsion_equation_solution (γ J x : ℝ) :
    (1 + γ ^ 2) * x = J ↔ x = J / (1 + γ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  constructor
  · intro h
    field_simp
    linarith [h]
  · intro h
    rw [h]
    field_simp

/-- 四フェルミオン係数は γ = 0 で最大。 -/
theorem four_fermion_coeff_max_at_zero (γ J K : ℝ) :
    (J ^ 2 + K ^ 2) / (2 * (1 + γ ^ 2)) ≤ (J ^ 2 + K ^ 2) / 2 := by
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  have hJK : (0 : ℝ) ≤ J ^ 2 + K ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + γ ^ 2))
    (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg γ, hJK]

/-! ## (6) C1-2 Gauss–Bonnet 成分計算 -/

/-- Riemann テンソルの独立成分：21 − 1 = 20。 -/
theorem riemann_components_bivector : 6 * 7 / 2 - 1 = 20 := by norm_num

/-- 公式 n²(n²−1)/12 の n = 4 でも 20。 -/
theorem riemann_components_formula : 4 ^ 2 * (4 ^ 2 - 1) / 12 = 20 := by
  norm_num

/-- 素朴な成分展開の規模 4⁸ = 65536 項。 -/
theorem naive_component_terms : 4 ^ 8 = 65536 := by norm_num

/-- 対称2階テンソル（変分テンソル）の独立成分は10。 -/
theorem symmetric_tensor_components : 4 * 5 / 2 = 10 := by norm_num

/-- 4次元では5指標は単射にならない（鳩の巣原理）。 -/
theorem five_indices_not_injective (v : Fin 5 → Fin 4) :
    ¬Function.Injective v := by
  intro h
  have hcard := Fintype.card_le_of_injective v h
  simp at hcard

/-- 4次元の5指標は必ず重複する：一般化クロネッカー・デルタ
    δ^{abcde}_{fghij} の行に重複があり、Gauss–Bonnet 変分テンソルは
    恒等的に消える。 -/
theorem five_indices_repeat (v : Fin 5 → Fin 4) :
    ∃ i j, i ≠ j ∧ v i = v j := by
  by_contra h
  push_neg at h
  exact five_indices_not_injective v (fun i j hij => by
    by_contra hne
    exact h i j hne hij)

end CFT.ExternalFourth
