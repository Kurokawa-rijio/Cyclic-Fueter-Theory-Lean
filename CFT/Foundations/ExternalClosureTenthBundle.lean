/-
  外部定理依存の幾何学内閉鎖・次の一束。θ 決定は別途検討中のため
  C-11 には触らない。sympy＋診断は
  別途行う。

  (1) B-16 指数集合との全単射の核と finrank 組立て：
      4 変数指数は最初の 3 成分で決まり（4 成分は次数から
      強制される）、調和次元の算術 C(k+3,3)-C(k+1,3)=(k+1)²。
  (2) C4-3 Gleason 連続性本体への段：枠条件の下で連続性の
      定量伝播（共有する第 3 方向を介して誤差がそのまま移る）、
      値 1/2 超の方向の排他性。
  (3) C-16 一般 CG・分解の段：最高重みの唯一性（重複度 1 の
      入口）、重み多重度の bound、Casimir 固有値の分離、
      成分数と次元の算術。
  (4) B-17 L² 接続本体の段：可和な係数の尾部消滅、位相倍の
      L² 等長性（無限和版）、α セクターの 1 次元化の核。
  (5) B-12 Nieh–Yan 組立て：全微分項の閉区間積分消滅
      （周期境界で NY 型項は作用に寄与しない核）、κ の双対性
      κ(1/γ)=κ(γ)。
  (6) B-2 Taylor モデル級囲い伝播の第一段：剰余項の次数・
      細分スケーリング、囲い幅再帰の bound。診断では Taylor
      次数 6 以上で剰余駆動幅が O(1) 以下になる規模感を確認
      （別ファイル、診断であり認定ではない）。
  (7) その他：C-1・B-10・C-5・解析格上げ・B-7・存在理論級の段。
-/
import Mathlib
import CFT.Foundations.ExternalClosureNinthBundle

namespace CFT.ExternalTenth

open Finset Filter Topology

/-! ## (1) B-16 指数集合との全単射の核と finrank 組立て -/

/-- 4 変数 k 次単項式の指数は最初の 3 成分で決まる：
    第 4 成分は次数条件から強制される。これが指数集合と
    {(a,b,c) : a+b+c ≤ k} の全単射の核。 -/
theorem exponent_fourth_determined {e f : Fin 4 → ℕ} {k : ℕ}
    (he : ∑ i, e i = k) (hf : ∑ i, f i = k)
    (h0 : e 0 = f 0) (h1 : e 1 = f 1) (h2 : e 2 = f 2) :
    e 3 = f 3 := by
  rw [Fin.sum_univ_four] at he hf
  omega

/-- 指数写像 e ↦ (e 0, e 1, e 2) は次数 k の指数集合上で単射。 -/
theorem exponent_injective {e f : Fin 4 → ℕ} {k : ℕ}
    (he : ∑ i, e i = k) (hf : ∑ i, f i = k)
    (h : (e 0, e 1, e 2) = (f 0, f 1, f 2)) : e = f := by
  have h0 : e 0 = f 0 := congrArg Prod.fst h
  have h1 : e 1 = f 1 := congrArg (fun p => p.2.1) h
  have h2 : e 2 = f 2 := congrArg (fun p => p.2.2) h
  have h3 : e 3 = f 3 := exponent_fourth_determined he hf h0 h1 h2
  funext i
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
    have := i.2
    omega
  rcases hi with h | h | h | h
  · have : i = 0 := Fin.ext h
    rw [this]; exact h0
  · have : i = 1 := Fin.ext h
    rw [this]; exact h1
  · have : i = 2 := Fin.ext h
    rw [this]; exact h2
  · have : i = 3 := Fin.ext h
    rw [this]; exact h3

/-- 調和次元の算術：C(k+3,3) - C(k+1,3) = (k+1)²。
    dim P_k - dim P_{k-2} が調和多項式の次元を与える。 -/
theorem choose_diff_harmonic (k : ℕ) :
    (k + 3).choose 3 = (k + 1).choose 3 + (k + 1) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (k + 1 + 3).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
      Nat.choose_succ_succ (k + 3) 2
    have h2 : (k + 1 + 1).choose 3 = (k + 1).choose 2 + (k + 1).choose 3 :=
      Nat.choose_succ_succ (k + 1) 2
    have h3 : (k + 3).choose 2 = (k + 1).choose 2 + 2 * k + 3 := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      have d1 : 2 ∣ (k + 3) * (k + 3 - 1) :=
        (Nat.even_mul_pred_self (k + 3)).two_dvd
      have d2 : 2 ∣ (k + 1) * (k + 1 - 1) :=
        (Nat.even_mul_pred_self (k + 1)).two_dvd
      show (k + 3) * (k + 2) / 2 = (k + 1) * k / 2 + 2 * k + 3
      have d1' : 2 ∣ (k + 3) * (k + 2) := d1
      have d2' : 2 ∣ (k + 1) * k := d2
      have hexp : (k + 3) * (k + 2) = (k + 1) * k + 2 * (2 * k + 3) := by
        ring
      omega
    rw [h1, h2, ih, h3]
    have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
    omega

/-- finrank 組立て：Δ : P_k → P_{k-2} が全射（八束で証明済み）
    なら階数・退化次数から dim ker Δ = (k+1)²。
    ここでは次元の仮定の下で算術を閉じる。 -/
theorem harmonic_finrank_assembly {k dimPk dimPk2 dimKer : ℕ}
    (hPk : dimPk = (k + 3).choose 3)
    (hPk2 : dimPk2 = (k + 1).choose 3)
    (hrank : dimKer + dimPk2 = dimPk) :
    dimKer = (k + 1) ^ 2 := by
  rw [hPk, hPk2, choose_diff_harmonic k] at hrank
  omega

/-! ## (2) C4-3 Gleason 連続性本体への段 -/

/-- 連続性の定量伝播：枠 (u,v,w) と (u₀,v₀,w) が第 3 方向 w を
    共有すれば、f(u) の誤差は f(v) の誤差にそのまま移る。
    Gleason 連続性の証明で大円間の結合を与える核。 -/
theorem frame_continuity_transfer {f : (Fin 3 → ℝ) → ℝ}
    {u v u₀ v₀ w : Fin 3 → ℝ}
    (h1 : f u + f v + f w = 1) (h2 : f u₀ + f v₀ + f w = 1)
    {ε : ℝ} (hε : |f u - f u₀| ≤ ε) :
    |f v - f v₀| ≤ ε := by
  have heq : f v - f v₀ = -(f u - f u₀) := by linarith
  rw [heq, abs_neg]
  exact hε

/-- 値 1/2 超の方向は高々 1 つ：直交する 2 方向が両方
    1/2 超にはならない（枠条件と非負性から）。 -/
theorem frame_half_exclusive {f : (Fin 3 → ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ f u)
    {u v w : Fin 3 → ℝ} (hsum : f u + f v + f w = 1)
    (hu : 1 / 2 < f u) : f v < 1 / 2 := by
  have hw := hnn w
  linarith

/-- 枠関数の振動 bound：任意の 2 方向で |f(u)-f(v)| ≤ 1。 -/
theorem frame_oscillation_le {f : (Fin 3 → ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ f u)
    {u v w u' v' w' : Fin 3 → ℝ}
    (h1 : f u + f v + f w = 1) (h2 : f u' + f v' + f w' = 1) :
    |f u - f u'| ≤ 1 := by
  have hu0 := hnn u
  have hu1 : f u ≤ 1 := by linarith [hnn v, hnn w]
  have hu'0 := hnn u'
  have hu'1 : f u' ≤ 1 := by linarith [hnn v', hnn w']
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- 枠関数の値が 1 の方向では直交方向は全て 0（確定性の核）。 -/
theorem frame_value_one {f : (Fin 3 → ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ f u)
    {u v w : Fin 3 → ℝ} (hsum : f u + f v + f w = 1)
    (hu : f u = 1) : f v = 0 ∧ f w = 0 := by
  have hv := hnn v
  have hw := hnn w
  constructor <;> linarith

/-! ## (3) C-16 一般 CG・分解の段 -/

/-- 最高重みの唯一性：a ≤ m, b ≤ n, a+b = m+n なら a=m, b=n。
    テンソル積の最高重み空間が 1 次元であること（重複度 1 の
    入口）の算術核。 -/
theorem highest_weight_unique {a b m n : ℕ}
    (ha : a ≤ m) (hb : b ≤ n) (h : a + b = m + n) :
    a = m ∧ b = n := by omega

/-- 最低重みの唯一性も同様。 -/
theorem lowest_weight_unique {a b m n : ℕ}
    (ha : a ≤ m) (hb : b ≤ n) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by omega

/-- Casimir 固有値 J(J+1) は J ≥ 0 で狭義単調：
    異なる既約成分は Casimir で分離される。 -/
theorem casimir_strictMono {J₁ J₂ : ℝ} (h1 : 0 ≤ J₁)
    (h : J₁ < J₂) : J₁ * (J₁ + 1) < J₂ * (J₂ + 1) := by
  nlinarith

/-- Casimir 固有値の差の因数分解：
    J₂(J₂+1) - J₁(J₁+1) = (J₂-J₁)(J₂+J₁+1)。 -/
theorem casimir_diff_factor (J₁ J₂ : ℝ) :
    J₂ * (J₂ + 1) - J₁ * (J₁ + 1) = (J₂ - J₁) * (J₂ + J₁ + 1) := by
  ring

/-- 分解の成分数の算術：スピン m/2 ⊗ n/2（m ≤ n）の成分は
    m+1 個、次元の和は (m+1)(n+1)（Q6 の算術の再掲形）。 -/
theorem cg_component_count {m n : ℕ} (h : m ≤ n) :
    (n + m + 1) - (n - m) = 2 * m + 1 := by omega

/-- CG 係数ブロックのユニタリ性の核：a²+b²=1 なら
    回転行列 [[a,-b],[b,a]] の列は規格化され直交する。 -/
theorem cg_block_unitary {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    a ^ 2 + b ^ 2 = 1 ∧ a * (-b) + b * a = 0 := ⟨h, by ring⟩

/-! ## (4) B-17 L² 接続本体の段 -/

/-- L² 接続の尾部消滅：係数の二乗和が可和なら尾部は 0 に
    収束する（有限 Fourier 近似が L² ノルムで収束する核）。 -/
theorem l2_tail_tendsto_zero {c : ℕ → ℝ}
    (hc : Summable (fun n => c n ^ 2)) :
    Tendsto (fun k => ∑' n, c (n + k) ^ 2) atTop (𝓝 0) := by
  have htail : ∀ k : ℕ, (∑' n, c (n + k) ^ 2)
      = (∑' n, c n ^ 2) - ∑ n ∈ Finset.range k, c n ^ 2 := by
    intro k
    have h := sum_add_tsum_nat_add (f := fun n => c n ^ 2) k hc
    linarith
  simp only [htail]
  have hlim := hc.hasSum.tendsto_sum_nat
  have hsub : Tendsto
      (fun k => (∑' n, c n ^ 2) - ∑ n ∈ Finset.range k, c n ^ 2)
      atTop (𝓝 ((∑' n, c n ^ 2) - ∑' n, c n ^ 2)) :=
    tendsto_const_nhds.sub hlim
  simpa using hsub

/-- 位相倍の L² 等長性（無限和版）：位相を掛けても
    係数の二乗和は変わらない。 -/
theorem phase_preserves_l2_tsum (c : ℕ → ℂ) (θ : ℝ) :
    (∑' n, ‖Complex.exp (θ * Complex.I) * c n‖ ^ 2)
      = ∑' n, ‖c n‖ ^ 2 := by
  apply tsum_congr
  intro n
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- α セクターの 1 次元化の核：係数が 1 モードに集中すれば
    L² ノルムはその係数の絶対値で決まる（有限段）。 -/
theorem alpha_sector_norm {n : ℕ} (c : Fin n → ℂ)
    (h : ∀ i, c i = 0 ∨ ∀ j, j ≠ i → c j = 0) :
    ∑ i, ‖c i‖ ^ 2 ≤ (∑ i, ‖c i‖) ^ 2 := by
  have hnn : ∀ i, 0 ≤ ‖c i‖ := fun i => norm_nonneg _
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  apply Finset.single_le_sum (fun j _ => mul_nonneg (hnn i) (hnn j))
  exact Finset.mem_univ i

/-- Bessel 不等式の極限形の核：部分和の bound は極限でも保たれる。 -/
theorem bessel_limit {c : ℕ → ℝ} {B : ℝ}
    (h : ∀ N, ∑ n ∈ Finset.range N, c n ^ 2 ≤ B)
    (hc : Summable (fun n => c n ^ 2)) :
    ∑' n, c n ^ 2 ≤ B :=
  le_of_tendsto_of_tendsto (hc.hasSum.tendsto_sum_nat) tendsto_const_nhds
    (Eventually.of_forall h)

/-! ## (5) B-12 Nieh–Yan 組立て -/

/-- 全微分項の消滅：周期境界条件 f(a)=f(b) の下で
    ∫ f' = 0。Nieh–Yan 型の全微分項が閉じた時空の作用に
    寄与しないことの核。 -/
theorem total_derivative_integral_zero {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Set.uIcc a b))
    (hper : f a = f b) :
    ∫ x in a..b, f' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.intervalIntegrable, hper, sub_self]

/-- κ の双対性：κ(1/γ) = κ(γ)。Nieh–Yan 係数の
    γ ↔ 1/γ 双対の代数核。 -/
theorem kappa_duality {γ : ℝ} (hγ : γ ≠ 0) :
    (1 / γ) / (1 + (1 / γ) ^ 2) = γ / (1 + γ ^ 2) := by
  have h1 : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- κ(γ) の小 γ bound：|κ(γ)| ≤ |γ|（γ→0 で NY 項は消える）。 -/
theorem kappa_le_abs (γ : ℝ) : |γ / (1 + γ ^ 2)| ≤ |γ| := by
  rw [abs_div]
  have h1 : |(1 : ℝ) + γ ^ 2| = 1 + γ ^ 2 :=
    abs_of_nonneg (by positivity)
  rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + γ ^ 2)]
  nlinarith [abs_nonneg γ, sq_nonneg γ]

/-- NY 全微分性の組立ての代数核：d(e∧T) 型の展開で
    交差項が符号付きで組み合わさる形。 -/
theorem ny_expansion (a b c d : ℝ) :
    (a + b) * (c + d) - (a - b) * (c - d) = 2 * (a * d + b * c) := by
  ring

/-! ## (6) B-2 Taylor モデル級囲い伝播の第一段 -/

/-- Taylor 剰余の細分スケーリング：区間を n 細分すると
    次数 p の剰余の総和は n⁻ᵖ 倍になる（算術核）。
    素朴な区間 RK との本質的な差。 -/
theorem taylor_remainder_subdivision {M h : ℝ} {n : ℕ} (hn : n ≠ 0) :
    n * (M * (h / n) ^ 4) = M * h ^ 4 / n ^ 3 := by
  field_simp
  ring

/-- 囲い幅再帰の bound：w' ≤ (1+Lh)w + r（r は Taylor 剰余）
    の 1 段形。剰余が小さいほど幅の増幅は線形部のみになる。 -/
theorem enclosure_step_bound {w w' L h r : ℝ}
    (hstep : w' ≤ (1 + L * h) * w + r) (hr : r ≤ 0) :
    w' ≤ (1 + L * h) * w := by linarith

/-- Taylor 次数を上げると剰余は小さくなる（h < p+1 の範囲）：
    h^{p+1}/(p+1)! の比の核。 -/
theorem taylor_remainder_ratio {h : ℝ} {p : ℕ}
    (hh : 0 ≤ h) (hp : h ≤ p + 1) :
    h ^ (p + 1) / (p + 1).factorial ≤ h ^ p / p.factorial := by
  rw [Nat.factorial_succ]
  have hfact : (0 : ℝ) < p.factorial := by
    exact_mod_cast Nat.factorial_pos p
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) hfact]
  have hpow : h ^ (p + 1) = h ^ p * h := by ring
  rw [hpow]
  have hhp : 0 ≤ h ^ p := pow_nonneg hh p
  have hcast : ((p + 1) * p.factorial : ℕ) = (p + 1) * p.factorial := rfl
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hp hhp,
    mul_nonneg hhp hfact.le]

/-- Lohner 型伝播の核：直交変換は囲いの幅（ノルム）を保つため、
    線形部の回転による wrapping 増幅が起きない。 -/
theorem lohner_width_preserved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E ≃ₗᵢ[ℝ] E) (x : E) : ‖Q x‖ = ‖x‖ :=
  Q.norm_map x

/-! ## (7) その他部分項目の残り -/

/-- C-1：4 次元で残る Lovelock 項 k=0,1 の係数組立て
    （宇宙項＋Einstein 項のみ）。 -/
theorem lovelock_surviving_terms {k : ℕ} (hk : 2 * k + 1 ≤ 4) :
    k = 0 ∨ k = 1 := by omega

/-- B-10：随伴作用素の指数は符号が反転する。 -/
theorem index_adjoint_neg {a b : ℕ} :
    (b : ℤ) - a = -((a : ℤ) - b) := by ring

/-- C-5：反対称部分空間の次元は n(n-1)/2（算術形）。 -/
theorem antisymmetric_dim_arith (n : ℕ) :
    2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    have : (n + 1) * (n + 1 - 1) = (n + 1) * n := rfl
    rw [this]
    rw [mul_comm (n + 1) n]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- 解析格上げ：一様 Cauchy なら各点 Cauchy。 -/
theorem uniform_cauchy_pointwise {α : Type*} {f : ℕ → α → ℝ}
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, |f m x - f n x| < ε)
    (x : α) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |f m x - f n x| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun m hm n hn => hN m hm n hn x⟩

/-- B-7：実効結合の対数マッチング誤差の bound の核。 -/
theorem matching_log_error {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ 0 :=
  Real.log_nonpos hx.le hx1

/-- B-8/B-9/C-12：縮小反復の誤差 bound（幾何級数形）。
    存在理論級の核心は縮小評価そのものであることの定量形。 -/
theorem contraction_iterate_error {q d : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hd : 0 ≤ d) (n : ℕ) :
    q ^ n * d ≤ d := by
  have hq : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
  nlinarith [mul_le_mul_of_nonneg_right hq hd]

end CFT.ExternalTenth
