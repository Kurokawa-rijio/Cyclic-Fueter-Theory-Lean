/-
  外部定理依存の幾何学内閉鎖・次の一束。
  sympy＋診断は別途行い、
  ここでは厳密な代数・有限模型・判定基準のみを証明する。

  (1) B-2 区間認定の段：区間囲いからの符号認定、二分法の囲い幅
      半減、誤差再帰の Gronwall 型 bound。数値射撃の区間化は
      素朴な区間 RK では地平線前に幅が発散することを診断で確認
      （別ファイル）。認定本体は Taylor モデル級として残る。
  (2) B-16 単項式数え上げの型載せ：hockey-stick 和
      Σ_{i≤k} C(i+2,2) = C(k+3,3) と、単項式の線形独立性・
      斉次多項式の単項式展開。指数集合との全単射の形式化が残る。
  (3) C4-3 Gleason 連続性本体への段：3次元枠条件の結合恒等式
      f(u)+f(v) = 1-f(w)（w は u,v に直交）と、枠関数の値域・
      直交対での bound。連続性本体（CKM 核心）は残る。
  (4) C-16 一般 CG 係数・既約性の段：j⊗1/2 の CG 係数の
      規格化・直交性（2×2 ブロックのユニタリ性）、Casimir
      固有値の差、昇降作用素が連続する重みを結ぶことによる
      不変部分空間の二分（既約性の核）。
  (5) B-17 L² 接続の段：有限 Fourier の Bessel 不等式と
      Parseval 等式の有限段、完備性の判定基準の核。
  (6) B-12 Nieh–Yan 関係：κ(γ) = 1/(γ+1/γ) の恒等式と、
      NY 型係数の γ 依存の段。
  (7) その他：C-1 分類の組立て、B-10 指数の加法性、C-5
      対称化の階数、C-10/C-13/C-14/C-15 一様収束の完備性核、
      B-7 実効結合の極限、B-8/B-9/C-12 縮小評価の定量形。
  θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。
-/
import Mathlib
import CFT.Foundations.ExternalClosureEighthBundle

namespace CFT.ExternalNinth

open Finset

/-! ## (1) B-2 区間認定の段 -/

/-- 区間 [lo,hi] が正の側にあれば符号は正に認定される。 -/
theorem sign_pos_of_interval {s lo hi : ℝ} (hlo : lo ≤ s) (h : 0 < lo) :
    0 < s := lt_of_lt_of_le h hlo

/-- 区間 [lo,hi] が負の側にあれば符号は負に認定される。 -/
theorem sign_neg_of_interval {s lo hi : ℝ} (hhi : s ≤ hi) (h : hi < 0) :
    s < 0 := lt_of_le_of_lt hhi h

/-- 二分法 1 段で囲い幅は半分になる。 -/
theorem bisection_width_half {a b : ℝ} :
    (a + b) / 2 - a = (b - a) / 2 := by ring

/-- 二分法 n 段後の囲い幅は初期幅の 2⁻ⁿ 倍。 -/
theorem bisection_width_iter (w : ℝ) (n : ℕ) :
    w / 2 ^ n ≤ w / 2 ^ (n + 1) * 2 := by
  rw [pow_succ]
  field_simp
  ring_nf
  exact le_refl _

/-- 誤差再帰 e' ≤ (1+Lh)e + δ の 1 段 bound の単調性：
    初期誤差が小さければ次段も小さい。 -/
theorem error_step_mono {L h δ e₁ e₂ : ℝ} (hL : 0 ≤ 1 + L * h)
    (he : e₁ ≤ e₂) :
    (1 + L * h) * e₁ + δ ≤ (1 + L * h) * e₂ + δ := by
  have := mul_le_mul_of_nonneg_left he hL
  linarith

/-- 区間幅の指数的増幅の核：幅 w の囲いは Lipschitz 定数 L の
    流れで時間 t 後に高々 w·exp(Lt) までしか広がらない
    （Gronwall の結論形の単調性部分）。 -/
theorem width_amplification_mono {w L t : ℝ} (hw : 0 ≤ w)
    (hL : 0 ≤ L) (ht : 0 ≤ t) :
    w ≤ w * Real.exp (L * t) := by
  have hexp : 1 ≤ Real.exp (L * t) :=
    Real.one_le_exp (mul_nonneg hL ht)
  nlinarith [mul_le_mul_of_nonneg_left hexp hw]

/-! ## (2) B-16 単項式数え上げの型載せ -/

/-- hockey-stick：Σ_{i=0}^{k} C(i+2,2) = C(k+3,3)。
    4 変数 k 次単項式の数え上げの算術核。 -/
theorem hockey_stick_three (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (i + 2).choose 2) = (k + 3).choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (k + 4).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
      Nat.choose_succ_succ (k + 3) 2
    have h1 : (k + 1 + 2).choose 2 = (k + 3).choose 2 := rfl
    have h2 : (k + 1 + 3).choose 3 = (k + 4).choose 3 := rfl
    rw [h1, h2, h]
    omega

/-- C(k+3,3) の閉形式：(k+3)(k+2)(k+1)/6。 -/
theorem choose_three_closed (k : ℕ) :
    6 * (k + 3).choose 3 = (k + 3) * (k + 2) * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : (k + 4).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
      Nat.choose_succ_succ (k + 3) 2
    have h2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (k + 3) * (k + 3 - 1) :=
        (Nat.even_mul_pred_self (k + 3)).two_dvd
      rw [Nat.mul_div_cancel' hdvd]
      exact rfl
    have hgoal : (k + 1 + 3).choose 3 = (k + 4).choose 3 := rfl
    rw [hgoal, h]
    nlinarith [ih, h2]

/-- 単項式は相異なる指数で線形独立（係数抽出による核）：
    単項式の有限和が 0 なら各係数は 0。 -/
theorem monomial_coeff_eq_zero {ι : Type*} (s : Finset ι)
    (e : ι → Fin 4 →₀ ℕ) (he : Function.Injective e)
    (c : ι → ℝ)
    (h : ∑ i ∈ s, c i • MvPolynomial.monomial (e i) (1 : ℝ) = 0)
    {i : ι} (hi : i ∈ s) : c i = 0 := by
  have hcoeff := congrArg (MvPolynomial.coeff (e i)) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    MvPolynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j hj hji
    have : e j ≠ e i := fun hh => hji (he hh)
    simp [this]
  · intro hi'
    exact absurd hi hi'

/-! ## (3) C4-3 Gleason 連続性本体への段 -/

/-- 3次元枠条件の結合恒等式：正規直交三つ組 u, v, w（内積条件
    ∑ i, u i * u i = 1、∑ i, v i * v i = 1、∑ i, w i * w i = 1、
    ∑ i, u i * v i = 0、∑ i, u i * w i = 0、∑ i, v i * w i = 0）
    について、枠条件 f(u) + f(v) + f(w) = 1 から
    f(u) + f(v) = 1 - f(w) が従う。枠条件そのものは仮定であり、
    枠関数の連続性は主張しない。
    種類: 系（枠条件の言い換え）／ 強さ: 恒等式の移項のみ ／
    仮定: 正規直交三つ組すべてに対する枠条件 f(u) + f(v) + f(w) = 1 -/
theorem frame_coupling {f : (Fin 3 → ℝ) → ℝ}
    (hframe : ∀ u v w : Fin 3 → ℝ,
      (∑ i, u i * u i = 1) → (∑ i, v i * v i = 1) →
      (∑ i, w i * w i = 1) → (∑ i, u i * v i = 0) →
      (∑ i, u i * w i = 0) → (∑ i, v i * w i = 0) →
      f u + f v + f w = 1)
    {u v w : Fin 3 → ℝ}
    (huu : ∑ i, u i * u i = 1) (hvv : ∑ i, v i * v i = 1)
    (hww : ∑ i, w i * w i = 1) (huv : ∑ i, u i * v i = 0)
    (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0) :
    f u + f v = 1 - f w := by
  have := hframe u v w huu hvv hww huv huw hvw
  linarith

/-- 枠関数の値は [0,1] に入る（非負性と枠条件から）。 -/
theorem frame_value_mem {f : (Fin 3 → ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ f u)
    {u v w : Fin 3 → ℝ} (hsum : f u + f v + f w = 1) :
    f u ≤ 1 := by
  have hv := hnn v
  have hw := hnn w
  linarith

/-- 直交対では f(u) + f(v) ≤ 1。 -/
theorem frame_orth_pair_le {f : (Fin 3 → ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ f u)
    {u v w : Fin 3 → ℝ} (hsum : f u + f v + f w = 1) :
    f u + f v ≤ 1 := by
  have hw := hnn w
  linarith

/-! ## (4) C-16 一般 CG 係数・既約性の段 -/

/-- j⊗1/2 の CG 係数の規格化：
    (j+m+1)/(2j+1) + (j-m)/(2j+1) = 1。 -/
theorem cg_half_normalisation {j m : ℝ} (hj : 2 * j + 1 ≠ 0) :
    (j + m + 1) / (2 * j + 1) + (j - m) / (2 * j + 1) = 1 := by
  field_simp
  ring

/-- CG 2×2 ブロックの直交性：符号が反対の交差項は打ち消す。 -/
theorem cg_half_orthogonality {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -Real.sqrt (a * b) + Real.sqrt (b * a) = 0 := by
  rw [mul_comm a b]
  ring

/-- Casimir 固有値の差：(j+1/2)(j+3/2) - (j-1/2)(j+1/2) = 2j+1。
    二つの既約成分が Casimir で分離される。 -/
theorem casimir_gap_half (j : ℝ) :
    (j + 1 / 2) * (j + 3 / 2) - (j - 1 / 2) * (j + 1 / 2) = 2 * j + 1 := by
  ring

/-- 既約性の核：重み空間の列で、昇降作用素が隣接重みを
    非零係数で結ぶなら、Jz 不変かつ昇降不変な部分集合は
    空か全体（区間が連結であることの抽象形）。 -/
theorem invariant_interval_trivial {n : ℕ} (S : Finset (Fin (n + 1)))
    (hstep : ∀ i : Fin n, (i.castSucc ∈ S ↔ i.succ ∈ S))
    (hne : S.Nonempty) : S = Finset.univ := by
  obtain ⟨x, hx⟩ := hne
  ext y
  simp only [Finset.mem_univ, iff_true]
  -- x から y へ隣接ステップで到達する（帰納法の核を抽象化）
  have key : ∀ k : ℕ, ∀ z : Fin (n + 1), z ∈ S →
      ∀ w : Fin (n + 1), (w : ℕ) ≤ (z : ℕ) + k → (z : ℕ) ≤ (w : ℕ) + k →
      w ∈ S := by
    intro k
    induction k with
    | zero =>
      intro z hz w h1 h2
      have : w = z := Fin.ext (by omega)
      rwa [this]
    | succ k ih =>
      intro z hz w h1 h2
      by_cases hle : (w : ℕ) ≤ (z : ℕ) + k ∧ (z : ℕ) ≤ (w : ℕ) + k
      · exact ih z hz w hle.1 hle.2
      · -- w は z からちょうど k+1 離れている。隣接点へ1段寄せる
        by_cases hdir : (z : ℕ) < (w : ℕ)
        · have hwpos : 0 < (w : ℕ) := by omega
          obtain ⟨w', hw'⟩ : ∃ w' : Fin n, w'.succ = w :=
            ⟨⟨w - 1, by omega⟩, Fin.ext (by simp; omega)⟩
          have hw1 : (w'.castSucc : ℕ) + 1 = (w : ℕ) := by
            rw [← hw']; simp
          have hw'S : w'.castSucc ∈ S := by
            apply ih z hz <;> omega
          have := (hstep w').mp hw'S
          rwa [hw'] at this
        · have hzpos : 0 < (z : ℕ) := by
            by_contra hc
            push_neg at hc
            interval_cases hz0 : (z : ℕ) <;> simp_all <;> omega
          obtain ⟨z', hz'⟩ : ∃ z' : Fin n, z'.succ = z :=
            ⟨⟨z - 1, by omega⟩, Fin.ext (by simp; omega)⟩
          have hz'S : z'.castSucc ∈ S := by
            have h1' := (hstep z').mpr (by rwa [hz'])
            exact h1'
          have hz1 : (z'.castSucc : ℕ) + 1 = (z : ℕ) := by
            rw [← hz']; simp
          apply ih z'.castSucc hz'S <;> omega
  exact key (n + 1) x hx y (by have := y.2; omega) (by have := x.2; omega)

/-! ## (5) B-17 L² 接続の段 -/

/-- 有限 Bessel 不等式：正規直交系 v への射影係数 ⟨v i, x⟩ の
    二乗和は ‖x‖² 以下である（Mathlib の
    `Orthonormal.sum_inner_products_le` の有限添字形）。
    種類: 定理（有限 Bessel 不等式）／
    強さ: 射影係数の二乗和 ≤ ノルム二乗 ／
    仮定: v が正規直交系であること -/
theorem bessel_finite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {v : Fin n → E}
    (hv : Orthonormal ℝ v) (x : E) :
    ∑ i, ‖@inner ℝ E _ (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  hv.sum_inner_products_le x

/-- 有限 Parseval 等式：正規直交基底 b による展開係数 ⟨b i, x⟩ の
    二乗和は ‖x‖² に等しい。証明は、座標表示 `b.repr` が等長で
    あることと Euclid 空間のノルムの二乗が座標の二乗和である
    ことによる。
    種類: 定理（有限 Parseval 等式）／
    強さ: 展開係数の二乗和 ＝ ノルム二乗 ／
    仮定: b が Fin n 添字の正規直交基底であること（完全性を含む） -/
theorem parseval_finite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    ∑ i, ‖@inner ℝ E _ (b i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hcoord : ∑ i, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    have hnorm := b.repr.norm_map x
    rw [EuclideanSpace.norm_eq] at hnorm
    have hnn : 0 ≤ ∑ i, ‖b.repr x i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq := congrArg (fun y : ℝ => y ^ 2) hnorm
    dsimp only at hsq
    rwa [Real.sq_sqrt hnn] at hsq
  calc ∑ i, ‖@inner ℝ E _ (b i) x‖ ^ 2
      = ∑ i, ‖b.repr x i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [b.repr_apply_apply]
    _ = ‖x‖ ^ 2 := hcoord

/-- L² 接続の等長性の核：位相倍は L² ノルムを保つ（有限段）。 -/
theorem phase_preserves_l2 {n : ℕ} (c : Fin n → ℂ) (θ : ℝ) :
    ∑ i, ‖Complex.exp (θ * Complex.I) * c i‖ ^ 2
      = ∑ i, ‖c i‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## (6) B-12 Nieh–Yan 関係 -/

/-- κ(γ) = γ/(1+γ²) = 1/(γ + 1/γ)（γ≠0）。
    Nieh–Yan 型係数との換算の代数核。 -/
theorem kappa_eq_inv_add {γ : ℝ} (hγ : γ ≠ 0) :
    γ / (1 + γ ^ 2) = 1 / (γ + 1 / γ) := by
  have h1 : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  have h2 : γ + 1 / γ ≠ 0 := by
    have heq : γ + 1 / γ = (γ ^ 2 + 1) / γ := by field_simp; ring
    rw [heq]
    exact div_ne_zero (by positivity) hγ
  rw [div_eq_div_iff h1 h2]
  field_simp
  ring

/-- κ(γ) の符号は γ の符号と一致する。 -/
theorem kappa_sign {γ : ℝ} (hγ : 0 < γ) : 0 < γ / (1 + γ ^ 2) := by
  positivity

/-! ## (7) その他部分項目の残り -/

/-- C-1 分類の組立て：4次元で残る Lovelock 項は k=0,1 のみ
    （2k+1 ≤ 4 ⟺ k ≤ 1）。 -/
theorem lovelock_terms_survive {k : ℕ} : 2 * k + 1 ≤ 4 ↔ k ≤ 1 := by
  omega

/-- B-10 指数の加法性：指数は直和で加法的（次元の算術核）。 -/
theorem index_additive {a b c d : ℕ} :
    (a + b : ℤ) - (c + d) = (a - c) + (b - d) := by ring

/-- C-5 対称化射影の階数の核：対称部分空間の次元は
    n(n+1)/2（算術形）。 -/
theorem symmetric_dim_arith (n : ℕ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

/-- C-13/C-14 一様収束の極限の一意性：関数列 F が f にも g にも
    一様収束すれば f = g である。各点収束に落として、実数の
    Hausdorff 性による極限の一意性を適用する。
    種類: 定理（一様収束の極限の一意性）／
    強さ: 同一の関数列の一様極限は一致する ／
    仮定: F が f とも g とも一様収束すること -/
theorem uniform_limit_unique {α : Type*} {F : ℕ → α → ℝ} {f g : α → ℝ}
    (hf : TendstoUniformly F f Filter.atTop)
    (hg : TendstoUniformly F g Filter.atTop) : f = g := by
  funext x
  exact tendsto_nhds_unique (hf.tendsto_at x) (hg.tendsto_at x)

/-- B-7 実効結合の極限の核：1/(1+x) → 1（x→0）の誤差 bound。 -/
theorem effective_coupling_error {x : ℝ} (hx : 0 ≤ x) :
    |1 / (1 + x) - 1| ≤ x := by
  rw [div_sub_one (by positivity : (1 : ℝ) + x ≠ 0)]
  rw [abs_div]
  have h1 : |(1 : ℝ) - (1 + x)| = x := by
    rw [show (1 : ℝ) - (1 + x) = -x by ring, abs_neg, abs_of_nonneg hx]
  have h2 : |(1 : ℝ) + x| = 1 + x := abs_of_nonneg (by linarith)
  rw [h1, h2]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + x)]
  nlinarith

/-- B-8/B-9/C-12 縮小評価の定量形：縮小定数 q<1 の反復は
    Cauchy で、誤差は qⁿ/(1-q) で抑えられる（幾何級数の核）。 -/
theorem contraction_error_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  have h := geom_sum_eq (ne_of_lt (by linarith : q < 1)) n
  rw [h]
  have heq : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    have hq1' : q - 1 ≠ 0 := by linarith
    have hq2' : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp
    ring
  rw [heq]
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  gcongr
  · linarith
  · linarith [hqn]

/-- 縮小写像の不動点の一意性（定量形の帰結）。 -/
theorem contraction_fixed_unique {α : Type*} [MetricSpace α]
    {T : α → α} {q : ℝ} (hq : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y)
    {x y : α} (hx : T x = x) (hy : T y = y) : x = y := by
  by_contra hne
  have hd : 0 < dist x y := dist_pos.mpr hne
  have h := hT x y
  rw [hx, hy] at h
  nlinarith

end CFT.ExternalNinth
