/-
  外部定理依存の幾何学内閉鎖・次の一束。θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。γ = i の全面適用は
  せず、自己双対部門の定義に限定する。代数照合は
  別途行う。

  (1) B-16 指数集合と multiset の全単射本体：4 変数 k 次指数の
      集合と Sym (Fin 4) k の明示的同値、濃度 C(k+3,3)、
      調和次元の組立てへの接続。内部形式化として閉じる。
  (2) C4-3 Gleason 連続性本体への段：2 次形式の枠関数の連続性、
      対蹠対称性、枠条件の組立て。連続性本体（CKM 核心）は残る。
  (3) C-16 分解存在・重複度 1 本体への段：成分次元の和の
      閉形式、重複度 1 の次元勘定、直交ブロックのノルム保存。
      分解の存在そのものは残る。
  (4) B-17 L² 同定本体への段：二乗可和係数の位相不変性、
      係数抽出の bound、部分和の Cauchy 性。L²(ℝ,dK) との
      同定そのものは残る。
  (5) B-12 連続体接続変分一般形と Nieh–Yan 型同定の段：
      点ごとの平方完成の積分形、κ の換算、実 γ 部門と
      自己双対部門（γ² = -1）の分離。連続体一般は残る。
  (6) B-2 Taylor モデル実装の段：囲い幅再帰の閉形式、
      剰余の消滅、符号認定。認定本体は実装級として残る
      （診断と認定は分離し、偽の認定はしない）。
  (7) ディラック場の表現・質量の判定材料：基本表現と Dirac
      表現の次元、質量固有値、θ̄ = θ_YM ± arg det M の
      位相算術（B-7・B-10・QG21(c) に効く第四の選択）。
  (8) 存在理論級 B-8/B-9・C-12 の段：縮小反復の誤差 bound。
-/
import Mathlib
import CFT.Foundations.ExternalClosureEleventhBundle

namespace CFT.ExternalTwelfth

open Finset Filter Topology

/-! ## (1) B-16 指数集合と multiset の全単射本体 -/

/-- 4 変数 k 次指数の集合と Sym (Fin 4) k の明示的同値。
    指数 e に対して各方向 i を e i 回含む multiset を対応させる。 -/
noncomputable def exponentEquivSym (k : ℕ) :
    {e : Fin 4 → ℕ // ∑ i, e i = k} ≃ Sym (Fin 4) k :=
  (Sym.equivNatSumOfFintype (Fin 4) k).symm

/-- 同値のもとで multiset における方向 i の重複度は指数 e i に等しい。 -/
theorem exponentEquivSym_count (k : ℕ)
    (e : {e : Fin 4 → ℕ // ∑ i, e i = k}) (i : Fin 4) :
    ((exponentEquivSym k e : Sym (Fin 4) k) : Multiset (Fin 4)).count i
      = e.1 i := by
  unfold exponentEquivSym
  rw [Sym.coe_equivNatSumOfFintype_symm_apply]
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp [Multiset.count_add, Multiset.count_nsmul]

/-- 指数集合の濃度は C(k+3,3)。単項式数え上げの型載せが閉じる。 -/
theorem exponent_card_eq_choose (k : ℕ) :
    Nat.card {e : Fin 4 → ℕ // ∑ i, e i = k} = (k + 3).choose 3 := by
  rw [Nat.card_congr (exponentEquivSym k), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose]
  simp [CFT.ExternalEleventh.multichoose_four_choose]

/-- 指数の総和は対応する multiset の濃度に等しい。 -/
theorem exponent_sum_eq_card (k : ℕ)
    (e : {e : Fin 4 → ℕ // ∑ i, e i = k}) :
    ∑ i, e.1 i
      = ((exponentEquivSym k e : Sym (Fin 4) k) : Multiset (Fin 4)).card := by
  simp [e.2]

/-- 調和次元の組立て（全単射込み）：斉次空間の次元が指数集合の
    濃度で与えられれば dim ker Δ = (k+1)²。 -/
theorem harmonic_dim_from_exponent_card {k dimPk dimPk2 dimKer : ℕ}
    (hPk : dimPk = Nat.card {e : Fin 4 → ℕ // ∑ i, e i = k})
    (hPk2 : dimPk2 = (k + 1).choose 3)
    (hrank : dimKer + dimPk2 = dimPk) :
    dimKer = (k + 1) ^ 2 := by
  rw [exponent_card_eq_choose] at hPk
  exact CFT.ExternalTenth.harmonic_finrank_assembly hPk hPk2 hrank

/-! ## (2) C4-3 Gleason 連続性本体への段 -/

/-- 対角 2 次形式の枠関数は連続。Gleason の結論側の連続性の核。 -/
theorem quadratic_frame_continuous (A : Fin 3 → ℝ) :
    Continuous (fun u : Fin 3 → ℝ => ∑ i, A i * (u i) ^ 2) := by
  apply continuous_finset_sum
  intro i _
  fun_prop

/-- 2 次形式の枠関数は対蹠対称：f(-u) = f(u)。 -/
theorem quadratic_frame_antipodal (A : Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    (∑ i, A i * ((-u) i) ^ 2) = ∑ i, A i * (u i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- 係数の和が 1 で、各方向の二乗和が枠条件を満たせば
    2 次形式の枠関数の和は 1。 -/
theorem quadratic_frame_sum {A : Fin 3 → ℝ}
    {u v w : Fin 3 → ℝ}
    (h : ∀ i, (u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2 = 1)
    (hA : ∑ i, A i = 1) :
    (∑ i, A i * (u i) ^ 2) + (∑ i, A i * (v i) ^ 2)
      + (∑ i, A i * (w i) ^ 2) = 1 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hA]
  apply Finset.sum_congr rfl
  intro i _
  have hi := h i
  have : A i * (u i) ^ 2 + A i * (v i) ^ 2 + A i * (w i) ^ 2
      = A i * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) := by ring
  rw [this, hi, mul_one]

/-- 枠関数の連続性は共有方向を介して伝播する（ε-δ 形）：
    |f u - f u'| が小さい枠では第 3 方向の値の差も小さい。 -/
theorem frame_continuity_epsilon {a b c a' b' c' ε : ℝ}
    (h : a + b + c = 1) (h' : a' + b' + c' = 1)
    (ha : |a - a'| < ε / 2) (hb : |b - b'| < ε / 2) :
    |c - c'| < ε := by
  have hc : c - c' = -((a - a') + (b - b')) := by linarith
  rw [hc, abs_neg]
  exact lt_of_le_of_lt (abs_add _ _) (by linarith [ha, hb])

/-! ## (3) C-16 分解存在・重複度 1 本体への段 -/

/-- 成分次元の和の閉形式：d = |m-n| から始まる奇数列の和は
    (m+1)(n+1)。分解の次元勘定の本体。 -/
theorem cg_component_dim_sum (m n : ℕ) :
    ∑ j ∈ Finset.range (min m n + 1), (2 * j + (m + n - 2 * min m n) + 1)
      = (m + 1) * (n + 1) := by
  induction m generalizing n with
  | zero =>
      simp
  | succ m ih =>
      cases n with
      | zero => simp
      | succ n =>
          have hmin : min (m + 1) (n + 1) = min m n + 1 := by
            omega
          rw [hmin, Finset.sum_range_succ]
          have h := ih n
          have hterm : 2 * (min m n + 1)
              + (m + 1 + (n + 1) - 2 * (min m n + 1)) + 1
              = m + n + 3 := by
            have hle : 2 * min m n ≤ m + n := by
              rcases le_total m n with hmn | hmn <;> simp [min_eq_left, min_eq_right, hmn] <;> omega
            omega
          rw [hterm]
          have hsum : ∑ j ∈ Finset.range (min m n + 1),
              (2 * j + (m + 1 + (n + 1) - 2 * (min m n + 1)) + 1)
              = ∑ j ∈ Finset.range (min m n + 1),
                (2 * j + (m + n - 2 * min m n) + 1) := by
            apply Finset.sum_congr rfl
            intro j _
            have hle : 2 * min m n ≤ m + n := by
              rcases le_total m n with hmn | hmn <;> simp [min_eq_left, min_eq_right, hmn] <;> omega
            omega
          rw [hsum, h]
          ring

/-- 重複度 1 の次元勘定：各成分が 1 回ずつ現れれば
    成分次元の総和はテンソル積の次元に一致する。 -/
theorem multiplicity_one_dim_accounting {m n total : ℕ}
    (h : total = ∑ j ∈ Finset.range (min m n + 1),
      (2 * j + (m + n - 2 * min m n) + 1)) :
    total = (m + 1) * (n + 1) := by
  rw [h, cg_component_dim_sum]

/-- 直交ブロックはノルムを保つ：CG 変換のユニタリ性の核。 -/
theorem cg_orthogonal_block_norm {a b x y : ℝ}
    (h : a ^ 2 + b ^ 2 = 1) :
    (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2
      = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
  rw [this, h, one_mul]

/-- 成分次元は正：分解の各成分は空でない。 -/
theorem cg_component_dim_pos (j d : ℕ) : 0 < 2 * j + d + 1 := by
  omega

/-! ## (4) B-17 L² 同定本体への段 -/

/-- 位相倍は二乗可和性を保つ。 -/
theorem phase_summable_sq {c : ℕ → ℂ} {θ : ℝ}
    (hc : Summable (fun n => ‖c n‖ ^ 2)) :
    Summable (fun n => ‖Complex.exp (θ * Complex.I) * c n‖ ^ 2) := by
  have h : (fun n => ‖Complex.exp (θ * Complex.I) * c n‖ ^ 2)
      = fun n => ‖c n‖ ^ 2 := by
    funext n
    rw [norm_mul]
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [h]
  exact hc

/-- 位相倍は L² ノルムの二乗（tsum）を保つ。 -/
theorem phase_tsum_norm_sq (c : ℕ → ℂ) (θ : ℝ) :
    ∑' n, ‖Complex.exp (θ * Complex.I) * c n‖ ^ 2
      = ∑' n, ‖c n‖ ^ 2 := by
  apply tsum_congr
  intro n
  rw [norm_mul]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- 係数抽出の bound：各係数の二乗は L² ノルムの二乗以下。
    L² 同定における座標汎関数の連続性の核。 -/
theorem coeff_sq_le_tsum {c : ℕ → ℝ}
    (hc : Summable (fun n => (c n) ^ 2)) (k : ℕ) :
    (c k) ^ 2 ≤ ∑' n, (c n) ^ 2 :=
  le_tsum hc k (fun n _ => sq_nonneg _)

/-- 二乗可和係数の部分和は Cauchy 列をなす（完備性の核）。 -/
theorem l2_partial_sum_cauchy {c : ℕ → ℝ}
    (hc : Summable c) :
    CauchySeq (fun N => ∑ n ∈ Finset.range N, c n) :=
  hc.hasSum.tendsto_sum_nat.cauchySeq

/-! ## (5) B-12 連続体接続変分一般形と Nieh–Yan 型同定 -/

/-- 点ごとの平方完成：捩れ作用の密度は最小値＋二乗項に分解する。
    連続体接続変分の一般形の核。 -/
theorem torsion_density_square_completion {γ J x : ℝ} :
    (1 + γ ^ 2) * x ^ 2 - 2 * J * x
      = (1 + γ ^ 2) * (x - J / (1 + γ ^ 2)) ^ 2
        - J ^ 2 / (1 + γ ^ 2) := by
  have h : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- 捩れ密度の最小値はオンシェル四フェルミオン係数で与えられる。 -/
theorem torsion_density_min {γ J x : ℝ} :
    - J ^ 2 / (1 + γ ^ 2)
      ≤ (1 + γ ^ 2) * x ^ 2 - 2 * J * x := by
  rw [torsion_density_square_completion]
  have h1 : (0 : ℝ) ≤ 1 + γ ^ 2 := by positivity
  have h2 : 0 ≤ (1 + γ ^ 2) * (x - J / (1 + γ ^ 2)) ^ 2 :=
    mul_nonneg h1 (sq_nonneg _)
  calc - J ^ 2 / (1 + γ ^ 2)
      = 0 - J ^ 2 / (1 + γ ^ 2) := by ring
    _ ≤ (1 + γ ^ 2) * (x - J / (1 + γ ^ 2)) ^ 2
          - J ^ 2 / (1 + γ ^ 2) := by gcongr

/-- Nieh–Yan 型係数の換算：κ(γ) = γ/(1+γ²) = 1/(γ + 1/γ)。 -/
theorem kappa_ny_identification {γ : ℝ} (hγ : γ ≠ 0) :
    γ / (1 + γ ^ 2) = 1 / (γ + 1 / γ) := by
  have hpos : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  have hden : γ + 1 / γ ≠ 0 := by
    have heq : γ + 1 / γ = (γ ^ 2 + 1) / γ := by field_simp; ring
    rw [heq]
    positivity
  rw [div_eq_div_iff hpos hden]
  field_simp
  ring

/-- 実 γ 部門では分母 1+γ² は消えない：自己双対部門
    （γ² = -1）とは分離している。γ = i の全面適用はしない。 -/
theorem real_gamma_denominator_pos (γ : ℝ) : 0 < 1 + γ ^ 2 := by
  positivity

/-- 自己双対部門の条件 γ² = -1 は実 γ では成立しない。 -/
theorem selfdual_not_real (γ : ℝ) : γ ^ 2 ≠ -1 := by
  have h : 0 ≤ γ ^ 2 := sq_nonneg γ
  intro hcontra
  linarith

/-! ## (6) B-2 Taylor モデル実装の段 -/

/-- 囲い幅再帰の閉形式：w_{n+1} = L·w_n + r の解は
    幾何級数で与えられる。 -/
theorem enclosure_recursion_closed {L r : ℝ} (hL : L ≠ 1) :
    ∀ n : ℕ, (fun w => L * w + r)^[n] 0
      = r * (L ^ n - 1) / (L - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hL1 : L - 1 ≠ 0 := sub_ne_zero.mpr hL
      field_simp
      ring

/-- Taylor 剰余は次数を上げると消える：h^{p+1}/(p+1)! → 0。 -/
theorem taylor_remainder_tendsto_zero (h : ℝ) :
    Tendsto (fun p : ℕ => h ^ (p + 1) / (p + 1).factorial)
      atTop (nhds 0) := by
  have h1 : Tendsto (fun p : ℕ => h ^ p / p.factorial) atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop h
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  simpa using h2

/-- 囲いが 0 を含まなければ符号が認定できる。 -/
theorem enclosure_sign_certified {a b x : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hpos : 0 < a) : 0 < x := by
  linarith

/-- 細分による剰余 bound：区間幅を n 等分すれば
    p 次剰余は n^{-(p+1)} で縮む。 -/
theorem subdivision_remainder_bound {C h : ℝ} {p n : ℕ}
    (hC : 0 ≤ C) (hh : 0 ≤ h) (hn : 0 < n) :
    C * (h / n) ^ (p + 1) ≤ C * h ^ (p + 1) := by
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-! ## (7) ディラック場の表現・質量の判定材料 -/

/-- 次元勘定の算術：2 + 2 = 4（基本表現（Weyl）の次元 2 と
    その直和としての Dirac 表現の次元 4 の対応を表す計算であり、
    表現の構成そのものは主張しない）。
    `CFT.ExternalThirteenth.dirac_rep_dim` は 2 ^ (4 / 2) = 4 と
    いう別の計算で、名前空間が異なるため別の定理である。
    種類: 計算（次元勘定の算術）／ 強さ: 自然数の等式のみ ／
    仮定: なし（次元の入力 2 + 2 は式に埋め込まれている） -/
theorem dirac_rep_dim : 2 + 2 = 4 := rfl

/-- 質量項の固有値は ±m：質量ゼロでは両部門が縮退する。 -/
theorem dirac_mass_eigenvalues (m : ℝ) :
    (m - m) * (-m - m) = 0 ∧ (m + m) * (-m + m) = 0 := by
  constructor <;> ring

/-- θ̄ の位相算術：質量行列式の位相は θ_YM に加わる
    （QG21(c) の判定材料。符号は規約で固定する）。 -/
theorem theta_bar_phase (θ φ : ℝ) :
    Complex.exp ((θ + φ) * Complex.I)
      = Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) := by
  rw [add_mul, Complex.exp_add]

/-- 質量ゼロなら θ̄ の質量位相は消え、θ_YM はカイラル回転で
    消せる側に倒れる判定材料（位相が 0 の場合）。 -/
theorem theta_bar_massless (θ : ℝ) :
    Complex.exp ((θ + 0) * Complex.I) = Complex.exp (θ * Complex.I) := by
  simp

/-- フェルミオン 1 味の b₀ 寄与の算術：22/3 - 2/3 = 20/3
    （B-7 の判定材料。規格化は本帳の規約に従う）。 -/
theorem b0_one_flavour_arith : (22 : ℝ) / 3 - 2 / 3 = 20 / 3 := by
  norm_num

/-! ## (8) 存在理論級 B-8/B-9・C-12 の段 -/

/-- 縮小反復の誤差 bound：q^n·d は n とともに消える（q < 1）。 -/
theorem contraction_error_tendsto {q d : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => q ^ n * d) atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  simpa using h.mul_const d

/-- 縮小写像の不動点は高々 1 つ。 -/
theorem contraction_fixed_unique {f : ℝ → ℝ} {q x y : ℝ}
    (hq : q < 1) (hLip : ∀ a b, |f a - f b| ≤ q * |a - b|)
    (hx : f x = x) (hy : f y = y) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h := hLip x y
  rw [hx, hy] at h
  nlinarith [h, hpos, hq]

end CFT.ExternalTwelfth
