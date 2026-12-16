/-
  外部定理依存の幾何学内閉鎖・次の一束。θ 決定は
  別途検討中のため C-11 には触らない。sympy＋診断は
  別途行う。

  (1) B-16 指数集合の濃度型載せ：multichoose 4 k = C(k+3,3) と
      その閉形式・漸化式。単項式の数え上げが二項係数に帰着する
      段であり、指数集合との全単射そのものは内部形式化として残る。
  (2) C4-3 Gleason 連続性本体への段：値 1 近傍での直交方向の
      小ささ、枠関数の振動 bound、極限での確定性。
      連続性本体（CKM 核心）は残る。
  (3) C-16 分解存在・重複度 1 の段：成分次元の和、重み多重度の
      bound、異なる Casimir 固有値の固有空間の分離。
      分解の存在そのものは残る。
  (4) B-17 完備性同定の段：部分和の極限の存在（完備性の核）、
      α の周期性、尾部の Cauchy bound。L²(ℝ,dK) との同定は残る。
  (5) B-12 連続体接続変分の段：作用の微分と最小点の一意性、
      捩れ解の bound、κ の最大点の同定。連続体一般は残る。
  (6) B-2 Taylor モデル実装の段：剰余 bound の比、囲い幅の
      幾何 bound、細分で剰余を任意に小さくできること。
      認定本体は Taylor モデル実装＋区間演算の規模として残る
      （診断と認定は分離し、偽の認定はしない）。
  (7) その他：C-1・B-10・B-7・存在理論級の段。
-/
import Mathlib
import CFT.Foundations.ExternalClosureTenthBundle

namespace CFT.ExternalEleventh

open Finset Filter Topology

/-! ## (1) B-16 指数集合の濃度型載せ -/

/-- 4 変数 k 次単項式の数え上げは multichoose 4 k であり、
    これは C(k+3,3) に等しい。指数集合の濃度の型載せの核。 -/
theorem multichoose_four_choose (k : ℕ) :
    Nat.multichoose 4 k = (k + 3).choose 3 := by
  rw [Nat.multichoose_eq, show 4 + k - 1 = k + 3 by omega]
  exact Nat.choose_symm_of_eq_add rfl

/-- C(k+3,3) の閉形式：6·C(k+3,3) = (k+1)(k+2)(k+3)。 -/
theorem six_mul_choose_add_three (k : ℕ) :
    6 * (k + 3).choose 3 = (k + 1) * (k + 2) * (k + 3) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose' (k + 1) 3
  have h1 : (k + 1).ascFactorial 3 = (k + 1) * (k + 2) * (k + 3) := by
    simp [Nat.ascFactorial]
    ring
  have h2 : (k + 1).ascFactorial 3 = 6 * (k + 3).choose 3 := by
    simpa using h
  rw [h1] at h2
  exact h2.symm

/-- 指数集合の濃度の漸化式：次数を 1 上げると C(k+3,2) 個増える
    （新しい単項式は第 4 指数が 0 のもの）。 -/
theorem exponent_card_succ (k : ℕ) :
    (k + 4).choose 3 = (k + 3).choose 3 + (k + 3).choose 2 :=
  (Nat.choose_succ_succ (k + 3) 2).trans (add_comm _ _)

/-- 調和次元の組立て（濃度型載せ込み）：dim P_k が multichoose で
    与えられれば dim ker Δ = (k+1)²。 -/
theorem harmonic_dim_from_multichoose {k dimPk dimPk2 dimKer : ℕ}
    (hPk : dimPk = Nat.multichoose 4 k)
    (hPk2 : dimPk2 = (k + 1).choose 3)
    (hrank : dimKer + dimPk2 = dimPk) :
    dimKer = (k + 1) ^ 2 := by
  rw [multichoose_four_choose] at hPk
  exact CFT.ExternalTenth.harmonic_finrank_assembly hPk hPk2 hrank

/-! ## (2) C4-3 Gleason 連続性本体への段 -/

/-- 枠関数で f(u) > 1/2 なら直交方向の値は 1/2 未満。
    値 1/2 超の方向の排他性の定量形。 -/
theorem frame_gt_half_orthogonal_lt {f : (Fin 3 → ℝ) → ℝ}
    {u v w : Fin 3 → ℝ}
    (hsum : f u + f v + f w = 1) (hw : 0 ≤ f w)
    (hu : 1 / 2 < f u) : f v < 1 / 2 := by
  linarith

/-- f(u) が 1 に近ければ直交方向の値は小さい：
    連続性本体で「一点での確定性」を与える核。 -/
theorem frame_near_one_orthogonal_small {f : (Fin 3 → ℝ) → ℝ}
    {u v w : Fin 3 → ℝ} {ε : ℝ}
    (hsum : f u + f v + f w = 1) (hw : 0 ≤ f w) (hv : 0 ≤ f v)
    (hu : 1 - ε ≤ f u) : f v ≤ ε ∧ f w ≤ ε := by
  constructor <;> linarith

/-- 枠関数の値の差は 1 以下（値域 [0,1] の帰結）。 -/
theorem frame_abs_diff_le_one {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

/-- 極限での確定性：枠の和が 1 で直交 2 方向の値が 0 に収束すれば
    残りの方向の値は 1 に収束する。 -/
theorem frame_limit_one {u v w : ℕ → ℝ}
    (hsum : ∀ n, u n + v n + w n = 1)
    (hv : Tendsto v atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 1) := by
  have hu : u = fun n => 1 - v n - w n := by
    funext n
    have := hsum n
    linarith
  rw [hu]
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hv).sub hw
  simpa using h

/-- 枠関数が直交する 2 方向でともに 1/2 以上なら第 3 方向は 0 以下、
    非負性と合わせてちょうど境界の場合に限る。 -/
theorem frame_two_half_third_zero {f : (Fin 3 → ℝ) → ℝ}
    {u v w : Fin 3 → ℝ}
    (hsum : f u + f v + f w = 1) (hw : 0 ≤ f w)
    (hu : 1 / 2 ≤ f u) (hv : 1 / 2 ≤ f v) :
    f w = 0 ∧ f u = 1 / 2 ∧ f v = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ## (3) C-16 分解存在・重複度 1 の段 -/

/-- 成分次元の和：d = n - m と置くと
    Σ_{i=0}^{m} (d + 2i + 1) = (m+1)(d+m+1)。
    m ≤ n のとき右辺は (m+1)(n+1) で、テンソル積の次元に一致する。
    分解存在の次元勘定の核。 -/
theorem cg_dim_sum (d m : ℕ) :
    ∑ i ∈ range (m + 1), (d + 2 * i + 1) = (m + 1) * (d + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h : (m + 1) * (d + m + 1) + (d + 2 * (m + 1) + 1)
        = (m + 1 + 1) * (d + (m + 1) + 1) := by ring
    omega

/-- 重みの多重度の bound：a ≤ m、b ≤ n、a + b = w なら
    a は w で決まる b を通じて一意であり、a の候補は m+1 個以下。
    重複度 1 の議論の入口。 -/
theorem weight_multiplicity_le {m n w : ℕ} :
    (Finset.filter (fun p : ℕ × ℕ => p.1 ≤ m ∧ p.2 ≤ n ∧ p.1 + p.2 = w)
      (Finset.range (m + 1) ×ˢ Finset.range (n + 1))).card ≤ m + 1 := by
  have hsub : Finset.filter (fun p : ℕ × ℕ => p.1 ≤ m ∧ p.2 ≤ n ∧ p.1 + p.2 = w)
        (Finset.range (m + 1) ×ˢ Finset.range (n + 1))
      ⊆ Finset.image (fun a => (a, w - a)) (Finset.range (m + 1)) := by
    intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨h1, -⟩, hm, -, hsum⟩ := hp
    simp only [mem_image, mem_range]
    exact ⟨p.1, by omega, by
      have : p.2 = w - p.1 := by omega
      rw [← this]⟩
  calc _ ≤ (Finset.image (fun a => (a, w - a)) (Finset.range (m + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (m + 1)).card := Finset.card_image_le
    _ = m + 1 := by simp

/-- 異なる Casimir 固有値の固有ベクトルは分離する：
    同じベクトルが 2 つの異なる固有値を持てば零ベクトル。
    分解の直和性の核。 -/
theorem eigenspace_separation {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : E →ₗ[ℝ] E} {c₁ c₂ : ℝ} {x : E}
    (hc : c₁ ≠ c₂) (h1 : T x = c₁ • x) (h2 : T x = c₂ • x) :
    x = 0 := by
  have h : (c₁ - c₂) • x = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  rcases smul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') hc
  · exact h'

/-- Casimir 固有値の間隔：(J+1)(J+2) - J(J+1) = 2(J+1) > 0。
    隣り合う成分の分離の定量形。 -/
theorem casimir_gap (J : ℝ) (hJ : 0 ≤ J) :
    (J + 1) * (J + 2) - J * (J + 1) = 2 * (J + 1) ∧
    0 < (J + 1) * (J + 2) - J * (J + 1) := by
  constructor
  · ring
  · have : (J + 1) * (J + 2) - J * (J + 1) = 2 * (J + 1) := by ring
    rw [this]
    linarith

/-- 分解の次元勘定の組立て：成分次元の和が全体の次元に一致すれば
    余りはない（分解存在の必要条件の充足）。 -/
theorem decomposition_dim_assembly {m n total : ℕ} (h : m ≤ n)
    (htotal : total = (m + 1) * (n + 1)) :
    ∑ i ∈ range (m + 1), ((n - m) + 2 * i + 1) = total := by
  rw [cg_dim_sum, htotal]
  congr 1
  omega

/-! ## (4) B-17 完備性同定の段 -/

/-- 完備性の核：二乗可和な係数列の部分和は極限を持つ
    （ℓ² の完備性が部分和の収束として現れる段）。 -/
theorem l2_partial_sum_tendsto {c : ℕ → ℝ} (hc : Summable c) :
    Tendsto (fun N => ∑ i ∈ range N, c i) atTop (𝓝 (∑' i, c i)) :=
  hc.hasSum.tendsto_sum_nat

/-- α の周期性：位相 e^{iα} は α → α + 2π で不変。
    α セクターが円周でパラメータ付けられることの核。 -/
theorem phase_periodic (α : ℝ) :
    Complex.exp ((α + 2 * Real.pi) * Complex.I)
      = Complex.exp (α * Complex.I) := by
  have h : ((α : ℂ) + 2 * Real.pi) * Complex.I
      = α * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- 尾部の Cauchy bound：部分和の差は尾部の和で抑えられる。 -/
theorem tail_cauchy_bound {c : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N) :
    |∑ i ∈ range N, c i - ∑ i ∈ range M, c i|
      ≤ ∑ i ∈ Finset.Ico M N, |c i| := by
  have hsplit : ∑ i ∈ range N, c i
      = ∑ i ∈ range M, c i + ∑ i ∈ Finset.Ico M N, c i := by
    rw [← sum_range_add_sum_Ico _ hMN]
  rw [hsplit]
  have : ∑ i ∈ range M, c i + ∑ i ∈ Finset.Ico M N, c i
      - ∑ i ∈ range M, c i = ∑ i ∈ Finset.Ico M N, c i := by ring
  rw [this]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Parseval の有限段：係数の二乗和は各項の寄与の和であり、
    位相倍で不変（有限模型での等長性）。 -/
theorem parseval_phase_finite {n : ℕ} (c : Fin n → ℂ) (θ : ℝ) :
    ∑ i, Complex.normSq (Complex.exp (θ * Complex.I) * c i)
      = ∑ i, Complex.normSq (c i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_mul]
  have h : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [h, one_mul]

/-- α セクターの同定：位相が一致すれば α は mod 2π で一致する
    ための入口として、e^{iα} = e^{iβ} なら cos・sin が一致する。 -/
theorem phase_eq_cos_sin {α β : ℝ}
    (h : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I)) :
    Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h1 h2
  exact ⟨h1, h2⟩

/-! ## (5) B-12 連続体接続変分の段 -/

/-- 接続変分の有限モード作用 S(x) = (1+γ²)x²/2 - Jx の微分は
    捩れ方程式の左辺 (1+γ²)x - J。変分原理の核。 -/
theorem action_hasDeriv (γ J x : ℝ) :
    HasDerivAt (fun y => (1 + γ ^ 2) * y ^ 2 / 2 - J * y)
      ((1 + γ ^ 2) * x - J) x := by
  have h1 : HasDerivAt (fun y : ℝ => (1 + γ ^ 2) * y ^ 2 / 2)
      ((1 + γ ^ 2) * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul ((1 + γ ^ 2) / 2)
    convert h using 1
    · ext y; ring
    · ring
  have h2 : HasDerivAt (fun y : ℝ => J * y) J x := by
    simpa using (hasDerivAt_id x).const_mul J
  exact h1.sub h2

/-- 作用の最小点の一意性：x₀ = J/(1+γ²) 以外では作用は真に大きい
    （平方完成による厳密な凸性）。 -/
theorem action_minimizer_unique (γ J x : ℝ)
    (hx : x ≠ J / (1 + γ ^ 2)) :
    (1 + γ ^ 2) * (J / (1 + γ ^ 2)) ^ 2 / 2 - J * (J / (1 + γ ^ 2))
      < (1 + γ ^ 2) * x ^ 2 / 2 - J * x := by
  have hpos : (0:ℝ) < 1 + γ ^ 2 := by positivity
  have hsq : (0:ℝ) < (1 + γ ^ 2) * (x - J / (1 + γ ^ 2)) ^ 2 / 2 := by
    apply div_pos _ (by norm_num)
    apply mul_pos hpos
    apply sq_pos_of_ne_zero
    exact sub_ne_zero.mpr hx
  have hexp : (1 + γ ^ 2) * x ^ 2 / 2 - J * x
      = ((1 + γ ^ 2) * (J / (1 + γ ^ 2)) ^ 2 / 2
          - J * (J / (1 + γ ^ 2)))
        + (1 + γ ^ 2) * (x - J / (1 + γ ^ 2)) ^ 2 / 2 := by
    field_simp
    ring
  rw [hexp]
  linarith

/-- 捩れ解の bound：|J/(1+γ²)| ≤ |J|。 -/
theorem torsion_solution_bound (γ J : ℝ) :
    |J / (1 + γ ^ 2)| ≤ |J| := by
  rw [abs_div]
  have hpos : (0:ℝ) < 1 + γ ^ 2 := by positivity
  have h1 : (1:ℝ) ≤ 1 + γ ^ 2 := by
    have := sq_nonneg γ
    linarith
  rw [abs_of_pos hpos]
  exact div_le_self (abs_nonneg J) h1

/-- κ(γ) = γ/(1+γ²) の最大点の同定：γ > 0 では κ ≤ 1/2 で、
    等号は γ = 1 のときのみ。 -/
theorem kappa_eq_half_iff {γ : ℝ} (hγ : 0 < γ) :
    γ / (1 + γ ^ 2) = 1 / 2 ↔ γ = 1 := by
  have hpos : (0:ℝ) < 1 + γ ^ 2 := by positivity
  constructor
  · intro h
    have h2 : 2 * γ = 1 + γ ^ 2 := by
      field_simp at h
      linarith
    have hsq : (γ - 1) ^ 2 = 0 := by
      have : (γ - 1) ^ 2 = γ ^ 2 - 2 * γ + 1 := by ring
      rw [this]
      linarith
    have : γ - 1 = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsq
    linarith
  · intro h
    rw [h]
    norm_num

/-- 連続体変分の核：二乗の積分は非負であり、オンシェル作用の
    下界を与える平方完成の連続体版の入口。 -/
theorem continuum_square_integral_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) :
    0 ≤ ∫ x in a..b, (f x) ^ 2 :=
  intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg (f x))

/-! ## (6) B-2 Taylor モデル実装の段 -/

/-- Taylor 剰余 bound の次数比：次数を 1 上げると剰余 bound は
    h/(p+2) 倍になる。次数選択の規模感の核。 -/
theorem taylor_remainder_step_ratio {M h : ℝ} {p : ℕ}
    (hM : 0 ≤ M) (hh : 0 ≤ h) :
    M * h ^ (p + 2) / (p + 2).factorial
      = (M * h ^ (p + 1) / (p + 1).factorial) * (h / (p + 2)) := by
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- 囲い幅の幾何 bound：増幅率 L、局所誤差 r の再帰
    w' ≤ L·w + r を n 段回すと幅は幾何級数で抑えられる。 -/
theorem enclosure_geometric_bound {L r w₀ : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (w : ℕ → ℝ) (hw0 : w 0 ≤ w₀)
    (hstep : ∀ n, w (n + 1) ≤ L * w n + r) :
    ∀ n, w n ≤ L ^ n * w₀ + r * ∑ i ∈ range n, L ^ i := by
  intro n
  induction n with
  | zero => simpa using hw0
  | succ n ih =>
    have h1 : w (n + 1) ≤ L * (L ^ n * w₀ + r * ∑ i ∈ range n, L ^ i) + r :=
      le_trans (hstep n) (by
        have := mul_le_mul_of_nonneg_left ih hL
        linarith)
    have hgeom : L * (∑ i ∈ range n, L ^ i) + 1
        = (∑ i ∈ range n, L ^ i) + L ^ n := by
      have hA := sum_range_succ' (fun i => L ^ i) n
      have hB := sum_range_succ (fun i => L ^ i) n
      have hsum : L * (∑ i ∈ range n, L ^ i) = ∑ i ∈ range n, L ^ (i + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      simp only [pow_zero] at hA
      linarith [hA, hB, hsum]
    have h2 : L * (L ^ n * w₀ + r * ∑ i ∈ range n, L ^ i) + r
        = L ^ (n + 1) * w₀ + r * ∑ i ∈ range (n + 1), L ^ i := by
      rw [sum_range_succ]
      linear_combination r * hgeom - w₀ * (pow_succ L n)
    rw [h2] at h1
    exact h1

/-- 区間積の幅 bound：|a| ≤ A、|b| ≤ B の範囲では
    積の誤差は A·δb + B·δa + δa·δb で抑えられる
    （区間演算の基本段）。 -/
theorem interval_product_error {a b δa δb A B : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |(a + δa) * (b + δb) - a * b| ≤ A * |δb| + B * |δa| + |δa| * |δb| := by
  have hexp : (a + δa) * (b + δb) - a * b = a * δb + b * δa + δa * δb := by
    ring
  rw [hexp]
  calc |a * δb + b * δa + δa * δb|
      ≤ |a * δb| + |b * δa| + |δa * δb| := by
        exact le_trans (abs_add _ _) (by
          gcongr
          exact abs_add _ _)
    _ = |a| * |δb| + |b| * |δa| + |δa| * |δb| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ A * |δb| + B * |δa| + |δa| * |δb| := by
        gcongr

/-- 細分による剰余の任意の小ささ：p ≥ 1 なら細分数 n を大きく
    取ることで剰余 bound M·h^(p+1)/n^p を任意の ε 未満にできる。
    Taylor モデル認定の規模の入口（認定そのものではない）。 -/
theorem subdivision_remainder_small {M h ε : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ n : ℕ, n ≠ 0 ∧ |M| * |h| ^ (p + 1) / n ^ p < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|M| * |h| ^ (p + 1) / ε)
  refine ⟨n + 1, by simp, ?_⟩
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hnp : (n : ℝ) ≤ (n + 1 : ℕ) ^ p := by
    have h1 : (n : ℝ) ≤ n + 1 := by
      have : (0:ℝ) ≤ 1 := by norm_num
      push_cast
      linarith
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ p := by
      apply le_self_pow₀ _ (by omega : p ≠ 0)
      push_cast
      have : (0:ℝ) ≤ n := by positivity
      linarith
    push_cast at h2 ⊢
    linarith
  have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) ^ p := by positivity
  rw [div_lt_iff₀ hpos]
  have hM' : (0:ℝ) ≤ |M| * |h| ^ (p + 1) := by positivity
  calc |M| * |h| ^ (p + 1) = ε * (|M| * |h| ^ (p + 1) / ε) := by
        field_simp
    _ < ε * n := by
        apply mul_lt_mul_of_pos_left hn hε
    _ ≤ ε * ((n + 1 : ℕ) : ℝ) ^ p := by
        apply mul_le_mul_of_nonneg_left hnp (le_of_lt hε)

/-! ## (7) その他部分項目の段 -/

/-- C-1：4 次元で残る Lovelock 項は k = 0, 1 のみ
    （2k+1 ≤ 4 を満たす k の列挙）。 -/
theorem lovelock_k01 {k : ℕ} (hk : 2 * k + 1 ≤ 4) : k = 0 ∨ k = 1 := by
  omega

/-- B-10：指数はコンパクト摂動で不変という主張の算術核：
    dim ker と dim coker が同じ量だけ増えても指数は不変。 -/
theorem index_stable_arith {a b t : ℕ} :
    ((a + t : ℤ) - (b + t)) = (a : ℤ) - b := by
  push_cast
  ring

/-- B-7：マッチングスケールの一意性：対数が一致すれば
    スケールが一致する。 -/
theorem matching_scale_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a = Real.log b) : a = b :=
  Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h

/-- B-8/B-9/C-12：縮小写像の固定点誤差の幾何 bound：
    q ∈ [0,1) なら q^n/(1-q) は n とともに減少する。
    存在理論級の核心（縮小評価そのもの）は残る。 -/
theorem contraction_error_decreasing {q d : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d) (n : ℕ) :
    q ^ (n + 1) * d / (1 - q) ≤ q ^ n * d / (1 - q) := by
  have hpos : (0:ℝ) < 1 - q := by linarith
  apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
  have h1 : q ^ (n + 1) ≤ q ^ n := by
    rw [pow_succ]
    have hqn : (0:ℝ) ≤ q ^ n := pow_nonneg hq0 n
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 hd

end CFT.ExternalEleventh
