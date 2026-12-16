/-
  外部定理依存の幾何学内閉鎖・次の一束。
  sympy＋数値診断は別途行い、
  ここでは厳密な代数・有限模型のみを証明する。

  (1) C4-L3.5a 赤道境界条件の同定（B-2）：同定の結論は、Λ<Λ_reg
      では固有値条件は赤道パリティではなく地平線での正則性
      （FR (19)(20)：δW∼x^a、x=σ_h−σ、a²=−e^{−2ν_h}ω²）である。
      特異枝 x^{−a} の係数は S=(c+x·c'/a)/2 で取り出せる。
      数値診断（別ファイル）：Λ=0.29 で ω²≈−35.728（FR −35.7286）、
      Λ_merg で ω₀²≈−153.73（FR −153.7337）、S は ω²≈−69 で
      両側負のまま 0 に接する（二重根＝合流の診断的再現。
      フロートは証明ではない）。
  (2) B-7 実効結合の組立て：漂い係数 11/4 と 3 が β₀=22/3 と
      β̃₀=8 の 3/8 倍として組み上がること、マッチング μ=1/a で
      対数項が消えること、有限モード和と尾部の組立て。
  (3) C4-3 Gleason 連続性本体への段：大円関係から周期 π と
      連続性の π/2 伝播。連続性そのもの（CKM 核心）は残る。
  (4) C1-3 条件導出の組立て：発散ゼロの2条件から係数が
      Gauss–Bonnet 比に限ることと、GB 変分消滅（C1-2 核）の
      上で Lovelock 形 E=αG+γg に組み上がること。
  (5) B-12 連続体接続変分への段：有限モード和の平方完成と
      オンシェル四フェルミオン係数の下界、モード数→∞ の
      極限でも下界が保たれること。連続体一般は残る。
-/
import Mathlib

namespace CFT.ExternalSixth

/-! ## (1) C4-L3.5a 地平線境界条件の同定と合流の代数核 -/

/-- 特異枝の係数抽出：c=u+v（u=正則枝 A·x^a、v=特異枝 B·x^{−a}）、
    x·c'=a·(−u+v)（c'=dc/dσ=−dc/dx）なら (c+x·c'/a)/2=v。
    固有値条件は v=0、すなわち S=0。 -/
theorem singular_coeff_extract {c cp x a u v : ℝ} (ha : a ≠ 0)
    (hc : c = u + v) (hcp : x * cp = a * (-u + v)) :
    (c + x * cp / a) / 2 = v := by
  have h : x * cp / a = -u + v := by
    rw [hcp]; field_simp
  rw [hc, h]; ring

/-- 地平線指数 a²=−e^{−2ν_h}ω² は ω²<0 で正（a は実数）。 -/
theorem horizon_exponent_pos {νh om2 : ℝ} (h : om2 < 0) :
    0 < -Real.exp (-2 * νh) * om2 := by
  have h1 : (0:ℝ) < Real.exp (-2 * νh) := Real.exp_pos _
  nlinarith [mul_pos h1 (neg_pos.mpr h)]

/-- 合流の二重根：S(t)=−(t−69)²（t=−ω²）は常に ≤0 で、
    0 になるのは t=69 のみ（符号変化しない接触）。 -/
theorem merger_touch (t : ℝ) : -(t - 69) ^ 2 ≤ 0 := by
  have := sq_nonneg (t - 69); linarith

theorem merger_touch_eq {t : ℝ} (h : -(t - 69) ^ 2 = 0) : t = 69 := by
  have h1 : (t - 69) ^ 2 = 0 := by linarith
  have h2 : t - 69 = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h1
  linarith

/-- 合流の手前（δ>0）では二つの根 t=69±s（s²=δ、s≠0）が現れ、
    合流点で一致する。 -/
theorem merger_two_roots {δ s : ℝ} (hs : s ^ 2 = δ) (hs0 : s ≠ 0) :
    -(69 + s - 69) ^ 2 + δ = 0 ∧ -(69 - s - 69) ^ 2 + δ = 0
    ∧ (69 + s) ≠ (69 - s) := by
  refine ⟨by rw [← hs]; ring, by rw [← hs]; ring, ?_⟩
  intro h; apply hs0; linarith

/-- 地平線関係式 (20) の代数：(a+1)·δr_h=−(4W_h/r_h)·δW_h なら
    δr_h の符号は δW_h と逆（a>0、W_h/r_h>0 の場合）。 -/
theorem horizon_relation_sign {a dr dW q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (h : (a + 1) * dr = -q * dW) (hdW : 0 < dW) : dr < 0 := by
  have h1 : (a + 1) * dr < 0 := by rw [h]; nlinarith [mul_pos hq hdW]
  nlinarith [h1, ha]

/-! ## (2) B-7 実効結合の組立て -/

/-- 漂い係数 11/4 は β₀=22/3 の 3/8 倍として組み上がる。 -/
theorem drift_from_beta0 : (3 / 8 : ℝ) * (22 / 3) = 11 / 4 := by norm_num

/-- 自己双対部門の漂い係数 3 は β̃₀=8 の 3/8 倍。 -/
theorem drift_from_beta_tilde : (3 / 8 : ℝ) * 8 = 3 := by norm_num

/-- 二つの β 係数の差は 2/3。 -/
theorem beta_gap : (8 : ℝ) - 22 / 3 = 2 / 3 := by norm_num

/-- マッチングスケール μ=1/a では対数項 log(μa) が消え、
    実効結合は β₀ そのものになる。 -/
theorem matching_log_vanishes {β0 a : ℝ} (ha : a ≠ 0) :
    β0 + (11 / 4) * Real.log ((1 / a) * a) = β0 := by
  rw [one_div_mul_cancel ha, Real.log_one]; ring

/-- 有限モード和の組立て：殻項の差の和は和の差。 -/
theorem mode_sum_assembly {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    ∑ k ∈ s, (u k - v k) = (∑ k ∈ s, u k) - ∑ k ∈ s, v k :=
  Finset.sum_sub_distrib

/-- 有限部分＋尾部の組立て：尾部 bound があれば全体の bound。 -/
theorem tail_assembly {F T B : ℝ} (h : T ≤ B) : F + T ≤ F + B := by
  linarith

/-! ## (3) C4-3 Gleason 連続性本体への段 -/

/-- 大円関係 g(θ+π/2)=c−g(θ) から周期 π が従う。 -/
theorem great_circle_period {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ θ, g (θ + Real.pi / 2) = c - g θ) (θ : ℝ) :
    g (θ + Real.pi) = g θ := by
  have h1 := h (θ + Real.pi / 2)
  have h2 := h θ
  have h3 : θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi := by ring
  rw [h3] at h1
  rw [h1, h2]; ring

/-- 連続性の π/2 伝播：g が θ₀ で連続なら θ₀+π/2 でも連続
    （大円関係による）。 -/
theorem continuity_shift {g : ℝ → ℝ} {c θ0 : ℝ}
    (h : ∀ θ, g (θ + Real.pi / 2) = c - g θ)
    (hg : ContinuousAt g θ0) :
    ContinuousAt g (θ0 + Real.pi / 2) := by
  have h1 : ContinuousAt (fun θ => g (θ + Real.pi / 2)) θ0 := by
    have heq : (fun θ => g (θ + Real.pi / 2)) = (fun θ => c - g θ) :=
      funext h
    rw [heq]
    exact continuousAt_const.sub hg
  have h2 : Filter.Tendsto g (nhds (θ0 + Real.pi / 2))
      (nhds (g (θ0 + Real.pi / 2))) := by
    rw [← map_add_right_nhds]
    exact h1
  exact h2

/-- 枠関数の値の中心からのずれは 1/2 以下。 -/
theorem frame_center_bound {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    |f - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- 直交三つ組で値の和が1なら、1/2 超は高々1つ。 -/
theorem frame_at_most_one_large {a b c : ℝ} (h : a + b + c = 1)
    (ha : 1 / 2 < a) (hb : 1 / 2 < b) : c < 0 := by linarith

/-! ## (4) C1-3 条件導出の組立て（Lovelock 2次不変量） -/

/-- 発散ゼロの2条件 4a+b=0、a−c=0 から係数は (a,−4a,a)。 -/
theorem gb_conditions {a b c : ℝ} (h1 : 4 * a + b = 0) (h2 : a - c = 0) :
    b = -4 * a ∧ c = a := ⟨by linarith, by linarith⟩

/-- Gauss–Bonnet 比の係数和は −2。 -/
theorem gb_ratio_sum : (1 : ℝ) - 4 + 1 = -2 := by norm_num

/-- 組立て：E=αG+γg+δH で GB 変分 H=0（4次元、5指標反対称化）
    なら E は Lovelock 形 αG+γg に限る。 -/
theorem lovelock_assembly {E α G γ g δ H : ℝ} (hH : H = 0)
    (hE : E = α * G + γ * g + δ * H) : E = α * G + γ * g := by
  rw [hE, hH]; ring

/-- 係数空間の次元算術：3係数−2条件=1（GB 比のスカラー倍のみ）。 -/
theorem gb_coeff_dim_assembly : 3 - 2 = 1 := by norm_num

/-! ## (5) B-12 連続体接続変分への段 -/

/-- 有限モード和の平方完成：接続変分の作用は捩れ方程式の解を
    中心とする平方和から四フェルミオン係数を引いた形。 -/
theorem finset_square_completion {ι : Type*} (s : Finset ι)
    (x J : ι → ℝ) (γ : ℝ) :
    ∑ i ∈ s, ((1 + γ ^ 2) / 2 * (x i) ^ 2 - J i * x i)
    = (1 + γ ^ 2) / 2 * ∑ i ∈ s, (x i - J i / (1 + γ ^ 2)) ^ 2
      - (∑ i ∈ s, (J i) ^ 2) / (2 * (1 + γ ^ 2)) := by
  have hne : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  have hpt : ∀ i ∈ s, (1 + γ ^ 2) / 2 * (x i) ^ 2 - J i * x i
      = (1 + γ ^ 2) / 2 * (x i - J i / (1 + γ ^ 2)) ^ 2
        - (J i) ^ 2 / (2 * (1 + γ ^ 2)) := by
    intro i _
    field_simp
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div]

/-- オンシェル下界：作用は −ΣJ²/(2(1+γ²)) 以上。 -/
theorem torsion_action_lower {ι : Type*} (s : Finset ι)
    (x J : ι → ℝ) (γ : ℝ) :
    -((∑ i ∈ s, (J i) ^ 2) / (2 * (1 + γ ^ 2)))
    ≤ ∑ i ∈ s, ((1 + γ ^ 2) / 2 * (x i) ^ 2 - J i * x i) := by
  rw [finset_square_completion]
  have h1 : (0:ℝ) ≤ (1 + γ ^ 2) / 2 := by positivity
  have h2 : (0:ℝ) ≤ ∑ i ∈ s, (x i - J i / (1 + γ ^ 2)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h3 := mul_nonneg h1 h2
  linarith

/-- 四フェルミオン係数の和は γ=0 の場合以下。 -/
theorem four_fermi_sum_bound {ι : Type*} (s : Finset ι) (J : ι → ℝ)
    (γ : ℝ) :
    (∑ i ∈ s, (J i) ^ 2) / (2 * (1 + γ ^ 2))
    ≤ (∑ i ∈ s, (J i) ^ 2) / 2 := by
  have hsum : (0:ℝ) ≤ ∑ i ∈ s, (J i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hden : (0:ℝ) < 2 * (1 + γ ^ 2) := by positivity
  have hle : (2 : ℝ) ≤ 2 * (1 + γ ^ 2) := by nlinarith [sq_nonneg γ]
  exact div_le_div_of_nonneg_left hsum (by norm_num) hle

/-- Nieh–Yan 型係数 κ(γ)=γ/(1+γ²) は奇関数。 -/
theorem kappa_odd (γ : ℝ) :
    γ / (1 + γ ^ 2) + (-γ) / (1 + (-γ) ^ 2) = 0 := by
  rw [neg_sq, ← add_div]
  simp

/-- κ(1)=1/2、κ(−1)=−1/2（最大・最小の到達）。 -/
theorem kappa_at_one : (1 : ℝ) / (1 + 1 ^ 2) = 1 / 2 := by norm_num

theorem kappa_at_neg_one : (-1 : ℝ) / (1 + (-1) ^ 2) = -1 / 2 := by norm_num

/-- モード数→∞ の極限でもオンシェル下界は保たれる
    （連続体への組立ての解析段）。 -/
theorem continuum_lower_bound {S : ℕ → ℝ} {L C : ℝ}
    (hS : Filter.Tendsto S Filter.atTop (nhds L))
    (hbound : ∀ n, -C ≤ S n) : -C ≤ L :=
  le_of_tendsto_of_tendsto tendsto_const_nhds hS
    (Filter.Eventually.of_forall hbound)

end CFT.ExternalSixth
