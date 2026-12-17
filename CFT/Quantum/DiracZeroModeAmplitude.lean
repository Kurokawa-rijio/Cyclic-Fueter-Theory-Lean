/-
  ディラック零モードと振幅：指数の勘定、片側カイラリティの消滅、
  質量による零モードの持ち上げ、および零モードがある場合に
  純粋な遷移振幅が消えることを証明する。

  骨格は次の通りである。指数を Ind = n₊ − n₋（n₊, n₋ は両
  カイラリティの零モード数）とすると、零モードの総数は |Ind|
  以上であり、片側が消えていれば総数はちょうど |Ind| である。
  したがって指数が 0 でも両側に零モードがありうるが、片側の
  消滅が分かれば指数から総数が決まる。

  片側の消滅は Lichnerowicz 型の恒等式
    ‖Dψ‖² = ‖∇ψ‖² + (R/4)‖ψ‖² + (ゲージ曲率項)
  から来る。自己双対なゲージ場では曲率項は一方のカイラリティ
  でのみ働くため、他方では R > 0 のもとで零モードは存在しない。
  曲率項が働く側では相殺が起こりうるので、消滅は強制されない。

  境界つきの場合の指数はバルク寄与と境界寄与（η 不変量）に
  分かれる。バルク寄与が半整数（メロン型）のとき、指数が整数
  であるためには η が奇数でなければならない。

  零モードが n 個ある場合、質量 m のフェルミオン行列式は
  mⁿ の因子を含む。m = 0 かつ n ≥ 1 なら純粋な振幅は消え、
  非零の寄与には零モードを吸収する挿入が要る（挿入は m での
  微分に対応し、n = 1 のとき質量ゼロで 1 を与え、n ≥ 2 では
  1 回の挿入ではまだ消える）。質量が幾何から m = W/r と与え
  られる場合は、W ≠ 0 であれば零モード因子は非零であり、
  W = 0 の点でのみ消える。

  表現への依存は Dynkin 指数 T(R) を通じて Ind = 2·T(R)·Q
  （Q はインスタントン数）と書ける。SU(2) の基本表現では
  T = 1/2 で Ind = Q、随伴表現では T = 2 で Ind = 4Q、自明
  表現では 0 である。どの表現・質量を取るかはここでは決めず、
  候補ごとの帰結を並べる。

  範囲の明示：真の鞍点そのものの幾何と、その上での L² 零
  モードの数え上げはここでは扱わない。ここで閉じるのは、
  指数・片側消滅・質量が与えられたときに振幅がどうなるかと
  いう段であり、鞍点の同定が済めばそのまま適用できる形に
  してある。指数定理そのものも引用せず、指数の勘定と
  Lichnerowicz 型恒等式の帰結だけを証明する。
-/
import Mathlib

namespace CFT.DiracZeroModeAmplitude

/-! ## 指数の勘定 -/

/-- 指数 Ind = n₊ − n₋。 -/
def index (nPlus nMinus : ℕ) : ℤ := (nPlus : ℤ) - (nMinus : ℤ)

/-- 零モードの総数。 -/
def total (nPlus nMinus : ℕ) : ℕ := nPlus + nMinus

/-- 総数は指数の絶対値以上である。指数が 0 でも総数は
    正でありうる。 -/
theorem total_ge_abs_index (nPlus nMinus : ℕ) :
    |(index nPlus nMinus)| ≤ (total nPlus nMinus : ℤ) := by
  unfold index total
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℤ) nPlus,
    Nat.cast_nonneg (α := ℤ) nMinus]

/-- 総数と指数の差は 2n₋ であり、偶数である。 -/
theorem total_sub_index (nPlus nMinus : ℕ) :
    (total nPlus nMinus : ℤ) - index nPlus nMinus = 2 * (nMinus : ℤ) := by
  unfold index total; push_cast; ring

/-- 総数と指数の和は 2n₊ である。 -/
theorem total_add_index (nPlus nMinus : ℕ) :
    (total nPlus nMinus : ℤ) + index nPlus nMinus = 2 * (nPlus : ℤ) := by
  unfold index total; push_cast; ring

/-- 片側（n₋）が消えていれば総数は指数そのものである。 -/
theorem total_eq_index_of_minus_vanishes (nPlus : ℕ) :
    (total nPlus 0 : ℤ) = index nPlus 0 := by
  unfold index total; push_cast; ring

/-- 片側（n₊）が消えていれば総数は指数の符号を変えたものである。 -/
theorem total_eq_neg_index_of_plus_vanishes (nMinus : ℕ) :
    (total 0 nMinus : ℤ) = -index 0 nMinus := by
  unfold index total; push_cast; ring

/-- 片側が消えていれば総数は |Ind| に等しい。指数から総数が決まる。 -/
theorem total_eq_abs_index_of_minus_vanishes (nPlus : ℕ) :
    (total nPlus 0 : ℤ) = |index nPlus 0| := by
  rw [← total_eq_index_of_minus_vanishes]
  unfold total
  push_cast
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) nPlus)]

/-- 指数 0 かつ片側消滅なら零モードはない。 -/
theorem no_zero_modes_of_index_zero_and_minus_vanishes
    {nPlus : ℕ} (h : index nPlus 0 = 0) : total nPlus 0 = 0 := by
  unfold index total at *
  simp at h ⊢
  exact h

/-- 指数 1 かつ n₋ = 0 なら零モードはちょうど 1 個である。 -/
theorem one_zero_mode_of_index_one_and_minus_vanishes
    {nPlus : ℕ} (h : index nPlus 0 = 1) : total nPlus 0 = 1 := by
  unfold index total at *
  simp at h ⊢
  omega

/-- ベクトル型の対（n₊ = n₋）では指数は 0 だが総数は 2n で
    ありうる。指数 0 は零モードの不存在を意味しない。 -/
theorem vectorlike_pair_index_zero_total (n : ℕ) :
    index n n = 0 ∧ total n n = 2 * n := by
  unfold index total
  constructor
  · simp
  · omega

/-! ## Lichnerowicz 型恒等式と片側消滅 -/

/-- 二次形式の恒等式 d = g + c·r（d = ‖Dψ‖², g = ‖∇ψ‖²,
    r = ‖ψ‖²）で c > 0 なら、Dψ = 0 は ψ = 0 を強制する。 -/
theorem vanishing_of_positive_curvature
    {d g r c : ℝ} (h : d = g + c * r) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hc : 0 < c) (hd : d = 0) : r = 0 := by
  have hcr : 0 ≤ c * r := mul_nonneg hc.le hr
  have : c * r = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact h'

/-- 代数の核（補題・軽）：d = g + (R/4) r、g ≥ 0、r ≥ 0、R > 0、d = 0 なら r = 0。
    （解説：Lichnerowicz の式 ‖Dψ‖² = ‖∇ψ‖² + (R/4)‖ψ‖² を仮定 h として置き、r = ‖ψ‖² と読むと、
    曲率項が働くカイラリティで R > 0 なら零モードはない、という主張の算術部分に当たる。式そのものは示していない） -/
theorem no_zero_mode_on_curvature_free_side
    {d g r R : ℝ} (h : d = g + (R / 4) * r) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hR : 0 < R) (hd : d = 0) : r = 0 :=
  vanishing_of_positive_curvature h hg hr (by linarith) hd

/-- ノルムの二乗の形でも同じである。 -/
theorem vanishing_norm_of_positive_curvature
    {d g ψ c : ℝ} (h : d = g + c * ψ ^ 2) (hg : 0 ≤ g)
    (hc : 0 < c) (hd : d = 0) : ψ = 0 := by
  have hr : ψ ^ 2 = 0 :=
    vanishing_of_positive_curvature h hg (sq_nonneg ψ) hc hd
  exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hr

/-- 曲率項が負に働く側では相殺が起こりうる：g = 1, r = 1,
    係数 −1 で d = 0 となるが r ≠ 0 である。消滅は片側で
    のみ強制される。 -/
theorem cancellation_possible_on_curved_side :
    ∃ g r c : ℝ, 0 ≤ g ∧ 0 < r ∧ c < 0 ∧ g + c * r = 0 :=
  ⟨1, 1, -1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 質量項は固有値の二乗を λ² + m² とする。m ≠ 0 なら
    零固有値はなく、m = 0 のとき零になるのは λ = 0 の
    モードだけである。 -/
theorem mass_gap {lam m : ℝ} (hm : m ≠ 0) : 0 < lam ^ 2 + m ^ 2 := by
  have h1 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have h2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  linarith

theorem massless_zero_iff {lam m : ℝ} :
    lam ^ 2 + m ^ 2 = 0 ↔ lam = 0 ∧ m = 0 := by
  constructor
  · intro h
    have h1 : lam ^ 2 = 0 := by
      have := sq_nonneg lam
      have := sq_nonneg m
      linarith [sq_nonneg lam, sq_nonneg m]
    have h2 : m ^ 2 = 0 := by linarith [sq_nonneg lam, sq_nonneg m]
    exact ⟨pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h1,
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-! ## 境界寄与（η 不変量）の勘定 -/

/-- 境界つき指数 Ind = bulk − η/2 から η が決まる。 -/
theorem eta_determined_by_index {bulk eta : ℝ} {ind : ℤ}
    (h : (ind : ℝ) = bulk - eta / 2) : eta = 2 * (bulk - ind) := by
  linarith

/-- バルク寄与が半整数 1/2（メロン型）で指数が 0 なら η = 1、
    指数が 1 なら η = −1 である。半整数のバルクは奇数の
    η で補われなければならない。 -/
theorem meron_half_bulk_eta {eta : ℝ} {ind : ℤ}
    (h : (ind : ℝ) = 1 / 2 - eta / 2) (hind : ind = 0 ∨ ind = 1) :
    eta = 1 ∨ eta = -1 := by
  rcases hind with rfl | rfl
  · left; simp at h; linarith
  · right; simp at h; linarith

/-- バルク寄与が整数なら η は偶数である。 -/
theorem eta_even_of_integer_bulk {eta : ℝ} {bulk ind : ℤ}
    (h : (ind : ℝ) = (bulk : ℝ) - eta / 2) :
    ∃ k : ℤ, eta = 2 * (k : ℝ) := by
  refine ⟨bulk - ind, ?_⟩
  have := eta_determined_by_index h
  rw [this]; push_cast; ring

/-! ## 零モード因子と振幅 -/

/-- 零モード n 個に対する質量因子 mⁿ。 -/
def zeroModeFactor (m : ℝ) (n : ℕ) : ℝ := m ^ n

theorem zero_mode_factor_none (m : ℝ) : zeroModeFactor m 0 = 1 := by
  unfold zeroModeFactor; simp

/-- 質量ゼロで零モードが 1 個でもあれば因子は消える。 -/
theorem zero_mode_factor_massless {n : ℕ} (hn : 1 ≤ n) :
    zeroModeFactor 0 n = 0 := by
  unfold zeroModeFactor
  exact zero_pow (by omega : n ≠ 0)

/-- 質量が非零なら因子は非零である。零モードは質量で
    持ち上げられる。 -/
theorem zero_mode_factor_massive {m : ℝ} (hm : m ≠ 0) (n : ℕ) :
    zeroModeFactor m n ≠ 0 := by
  unfold zeroModeFactor
  exact pow_ne_zero n hm

theorem zero_mode_factor_one (m : ℝ) : zeroModeFactor m 1 = m := by
  unfold zeroModeFactor; simp

/-- 挿入 1 回は因子を m で割ることに対応する：mⁿ/m = mⁿ⁻¹。 -/
theorem insertion_quotient {m : ℝ} (hm : m ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    zeroModeFactor m n / m = zeroModeFactor m (n - 1) := by
  unfold zeroModeFactor
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]; exact mul_div_cancel_right₀ _ hm

/-- 挿入は質量での微分である。n = 1 では質量ゼロで 1 を与える
    （'t Hooft 型頂点）。 -/
theorem insertion_derivative_one :
    deriv (fun m : ℝ => zeroModeFactor m 1) 0 = 1 := by
  unfold zeroModeFactor
  simp

/-- n ≥ 2 では 1 回の挿入ではまだ消える。n 回の挿入が要る。 -/
theorem insertion_derivative_vanishes {n : ℕ} (hn : 2 ≤ n) :
    deriv (fun m : ℝ => zeroModeFactor m n) 0 = 0 := by
  unfold zeroModeFactor
  rw [deriv_pow]
  simp [show n - 1 ≠ 0 by omega]

/-- 振幅はボソン側の因子 B と零モード因子の積である。 -/
def amplitude (B m : ℝ) (n : ℕ) : ℝ := B * zeroModeFactor m n

/-- 零モードがなければ振幅は B そのものである。 -/
theorem amplitude_no_zero_modes (B m : ℝ) : amplitude B m 0 = B := by
  unfold amplitude; rw [zero_mode_factor_none]; ring

/-- 質量ゼロで零モードがあれば純粋な振幅は消える。 -/
theorem amplitude_vanishes_massless (B : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    amplitude B 0 n = 0 := by
  unfold amplitude; rw [zero_mode_factor_massless hn]; ring

/-- B ≠ 0 かつ m ≠ 0 なら振幅は非零である。 -/
theorem amplitude_nonzero_massive {B m : ℝ} (hB : B ≠ 0) (hm : m ≠ 0)
    (n : ℕ) : amplitude B m n ≠ 0 := by
  unfold amplitude
  exact mul_ne_zero hB (zero_mode_factor_massive hm n)

/-- 質量ゼロでの二分法：零モードがなければ振幅は B、あれば 0。 -/
theorem amplitude_massless_dichotomy (B : ℝ) (n : ℕ) :
    amplitude B 0 n = if n = 0 then B else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [amplitude_no_zero_modes]
  · simp [hn, amplitude_vanishes_massless B (by omega : 1 ≤ n)]

/-- 質量が幾何から m = W/r と与えられる場合、W ≠ 0 かつ
    r ≠ 0 なら零モード因子は非零である。 -/
theorem zero_mode_factor_geometric_mass {W r : ℝ} (hW : W ≠ 0)
    (hr : r ≠ 0) (n : ℕ) : zeroModeFactor (W / r) n ≠ 0 :=
  zero_mode_factor_massive (div_ne_zero hW hr) n

/-- W = 0 の点では、零モードがあれば因子は消える。 -/
theorem zero_mode_factor_geometric_mass_zero {r : ℝ} {n : ℕ}
    (hn : 1 ≤ n) : zeroModeFactor (0 / r) n = 0 := by
  simp [zero_mode_factor_massless hn]

/-! ## 表現への依存 -/

/-- 指数の表現依存性 Ind = 2·T(R)·Q。 -/
def indexOfRepresentation (T Q : ℝ) : ℝ := 2 * T * Q

/-- SU(2) 基本表現（T = 1/2）では Ind = Q。Q = 1 で零モード
    因子の指数は 1 である。 -/
theorem index_fundamental (Q : ℝ) :
    indexOfRepresentation (1 / 2) Q = Q := by
  unfold indexOfRepresentation; ring

/-- SU(2) 随伴表現（T = 2）では Ind = 4Q。 -/
theorem index_adjoint (Q : ℝ) :
    indexOfRepresentation 2 Q = 4 * Q := by
  unfold indexOfRepresentation; ring

/-- 自明表現では指数は 0 である。 -/
theorem index_trivial (Q : ℝ) :
    indexOfRepresentation 0 Q = 0 := by
  unfold indexOfRepresentation; ring

/-- 指数はインスタントン数について加法的である。 -/
theorem index_additive_in_charge (T Q₁ Q₂ : ℝ) :
    indexOfRepresentation T (Q₁ + Q₂) =
      indexOfRepresentation T Q₁ + indexOfRepresentation T Q₂ := by
  unfold indexOfRepresentation; ring

/-- 味が f 個あれば零モード因子は m^(f·n) になる。基本表現
    1 味・Q = 1 では指数は 1 であり、挿入 1 回で非零の
    頂点が得られる。随伴表現では指数が 4 になり、挿入は
    4 回要る。 -/
theorem flavour_factor (m : ℝ) (f n : ℕ) :
    zeroModeFactor m (f * n) = (zeroModeFactor m n) ^ f := by
  unfold zeroModeFactor
  rw [← pow_mul, Nat.mul_comm]

end CFT.DiracZeroModeAmplitude
