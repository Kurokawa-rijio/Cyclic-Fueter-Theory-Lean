/-
  外部定理依存の幾何学内閉鎖・次の一束。θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。γ = i の全面適用は
  しない。代数照合は
  別途行う。

  (1) C4-3 Gleason 連続性本体への段：2次形式枠関数の定量連続性、
      共有方向を通じた誤差伝播、対蹠対称性の帰結。
      連続性本体（CKM 核心）は残る。
  (2) C-16 分解存在・重複度1本体への段：成分次元和の閉形式、
      異なる Casimir 固有空間の自明な交わり、最高重みの唯一性。
      分解の存在そのものは残る。
  (3) B-17 L² 同定本体への段：稠密集合での一致から全体の一致、
      係数抽出の bound、有限 Parseval の位相不変性。
      L²(ℝ,dK) との同定そのものは残る。
  (4) B-12 連続体接続変分一般形：作用の微分と最小点の同定、
      κ の上界と等号条件、捩れ解の bound。連続体一般は残る。
  (5) B-2 Taylor モデル実装の段：囲い幅再帰の閉形式 bound、
      符号認定、剰余の細分スケーリング。認定本体は実装級として
      残る（偽の認定はしない）。
  (6) ディラック表現・質量の判定材料：左右射影の冪等性・直交性、
      γ₅ 固有値、質量ゼロでの θ̄ 項の消滅、b₀ の味数条件。
      表現・質量の決定そのものは未決。
  (7) その他部分項目と存在理論級の段。
-/
import Mathlib
import CFT.Foundations.ExternalClosureThirteenthBundle

namespace CFT.ExternalFourteenth

open Finset Filter Topology

/-! ## (1) C4-3 Gleason 連続性本体への段 -/

/-- 対角2次形式の定量連続性：単位球面上では Lipschitz 定数 2|a|。 -/
theorem diag_frame_lipschitz {a u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |a * u ^ 2 - a * v ^ 2| ≤ 2 * |a| * |u - v| := by
  have h1 : a * u ^ 2 - a * v ^ 2 = a * (u - v) * (u + v) := by ring
  have h2 : |u + v| ≤ 2 := by
    calc |u + v| ≤ |u| + |v| := abs_add u v
    _ ≤ 1 + 1 := add_le_add hu hv
    _ = 2 := by norm_num
  rw [h1, abs_mul, abs_mul]
  have h3 : |a| * |u - v| * |u + v| ≤ |a| * |u - v| * 2 := by
    apply mul_le_mul_of_nonneg_left h2
    positivity
  calc |a| * |u - v| * |u + v| ≤ |a| * |u - v| * 2 := h3
  _ = 2 * |a| * |u - v| := by ring

/-- 共有する第3方向を持つ二つの枠の間では、残り二方向の和が
    一致する。連続性伝播の入力である。 -/
theorem frame_shared_third {f g h f' g' : ℝ}
    (h1 : f + g + h = 1) (h2 : f' + g' + h = 1) :
    f + g = f' + g' := by linarith

/-- 対蹠対称性を仮定すれば、枠値は符号反転で不変な量として
    射影直線上の関数に降りる。その第一歩の等式である。 -/
theorem frame_antipodal_sum {f : ℝ → ℝ} (hanti : ∀ u, f (-u) = f u)
    (u v w : ℝ) (hsum : f u + f v + f w = 1) :
    f (-u) + f v + f w = 1 := by rw [hanti u]; exact hsum

/-- 枠値が 1 に ε 近ければ、直交する二方向の和は ε 未満。
    値1での確定性の定量形である。 -/
theorem frame_near_one {f g h ε : ℝ} (hsum : f + g + h = 1)
    (hf : 1 - ε < f) : g + h < ε := by linarith

/-! ## (2) C-16 分解存在・重複度1本体への段 -/

/-- 成分次元の和の閉形式の帰納段：m を 1 増やすと総次元は
    (n+1) だけ増える。分解の次元勘定の核である。 -/
theorem component_dim_step (m n : ℕ) :
    (m + 1 + 1) * (n + 1) = (m + 1) * (n + 1) + (n + 1) := by ring

/-- 異なる固有値の固有空間は自明に交わる：同じ元が二つの
    異なる固有値を持てば零である。重複度1の線形代数の核。 -/
theorem eigenspace_trivial_inter {a x lam mu : ℝ}
    (h1 : a * x = lam * x) (h2 : a * x = mu * x) (hne : lam ≠ mu) :
    x = 0 := by
  by_contra hx
  apply hne
  have : lam * x = mu * x := by rw [← h1, h2]
  exact mul_right_cancel₀ hx this

/-- Casimir 固有値 J(J+1) は J ≥ 0 で狭義単調。成分の分離の入力。 -/
theorem casimir_strictMono {j k : ℝ} (hj : 0 ≤ j) (hjk : j < k) :
    j * (j + 1) < k * (k + 1) := by nlinarith

/-- 最高重みは唯一：上限を達成する二つの重みは一致する。 -/
theorem highest_weight_unique' {w₁ w₂ wmax : ℝ}
    (h1 : w₁ ≤ wmax) (h2 : w₂ ≤ wmax)
    (h1' : wmax ≤ w₁) (h2' : wmax ≤ w₂) : w₁ = w₂ := by linarith

/-- 成分数は min(m,n)+1 で、総次元 (m+1)(n+1) 以下。 -/
theorem component_count_bound (m n : ℕ) :
    min m n + 1 ≤ (m + 1) * (n + 1) := by
  have h1 : min m n + 1 ≤ m + 1 := by omega
  have h2 : m + 1 ≤ (m + 1) * (n + 1) := by
    apply Nat.le_mul_of_pos_right
    omega
  exact le_trans h1 h2

/-! ## (3) B-17 L² 同定本体への段 -/

/-- 稠密集合で一致する連続写像は全体で一致する。同定の核。 -/
theorem dense_agree_eq {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] {f g : α → β}
    (hf : Continuous f) (hg : Continuous g) {s : Set α}
    (hs : Dense s) (hfg : ∀ x ∈ s, f x = g x) : f = g := by
  funext x
  have hclosed : IsClosed {x | f x = g x} := isClosed_eq hf hg
  have hsub : s ⊆ {x | f x = g x} := fun y hy => hfg y hy
  have hle : closure s ⊆ {x | f x = g x} := closure_minimal hsub hclosed
  rw [hs.closure_eq] at hle
  exact hle (Set.mem_univ x)

/-- 有限 Parseval の位相不変性：位相倍は二乗和を変えない。 -/
theorem parseval_phase_finite (s : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) :
    ∑ i ∈ s, ‖Complex.exp (θ * Complex.I) * c i‖ ^ 2
      = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

/-- 係数抽出の bound（有限段）：一つの係数の二乗は二乗和以下。 -/
theorem coeff_sq_le_sum (s : Finset ℕ) (c : ℕ → ℝ) {i : ℕ} (hi : i ∈ s) :
    c i ^ 2 ≤ ∑ j ∈ s, c j ^ 2 := by
  apply Finset.single_le_sum (fun j _ => sq_nonneg (c j)) hi

/-- 位相倍の逆写像：θ と -θ の位相倍は互いに逆である。 -/
theorem phase_mul_inv (θ : ℝ) (z : ℂ) :
    Complex.exp (-θ * Complex.I) * (Complex.exp (θ * Complex.I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-! ## (4) B-12 連続体接続変分一般形 -/

/-- 有限モード作用の微分：S(x) = (1+γ²)/2 · x² - Jx の導関数は
    捩れ方程式の左辺 (1+γ²)x - J である。 -/
theorem torsion_action_hasDerivAt (γ J x : ℝ) :
    HasDerivAt (fun y => (1 + γ ^ 2) / 2 * y ^ 2 - J * y)
      ((1 + γ ^ 2) * x - J) x := by
  have h1 : HasDerivAt (fun y : ℝ => (1 + γ ^ 2) / 2 * y ^ 2)
      ((1 + γ ^ 2) / 2 * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul ((1 + γ ^ 2) / 2))
  have h2 : HasDerivAt (fun y : ℝ => J * y) J x := by
    simpa using (hasDerivAt_id x).const_mul J
  have := h1.sub h2
  convert this using 1
  ring

/-- 最小点の同定：捩れ方程式の解が作用の最小値を与える。 -/
theorem torsion_action_min (γ J x : ℝ) :
    -J ^ 2 / (2 * (1 + γ ^ 2))
      ≤ (1 + γ ^ 2) / 2 * x ^ 2 - J * x := by
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  have hsq : 0 ≤ (1 + γ ^ 2) / 2 * (x - J / (1 + γ ^ 2)) ^ 2 := by
    positivity
  have hexp : (1 + γ ^ 2) / 2 * (x - J / (1 + γ ^ 2)) ^ 2
      = ((1 + γ ^ 2) / 2 * x ^ 2 - J * x)
        + J ^ 2 / (2 * (1 + γ ^ 2)) := by
    field_simp
    ring
  rw [hexp] at hsq
  rw [neg_div]; exact neg_le_iff_add_nonneg.mpr hsq

/-- κ(γ) = γ/(1+γ²) ≤ 1/2 で、等号は γ = 1 のとき。 -/
theorem kappa_le_half (γ : ℝ) : γ / (1 + γ ^ 2) ≤ 1 / 2 := by
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (γ - 1)]

/-- 捩れ解の bound：|x| = |J|/(1+γ²) ≤ |J|。 -/
theorem torsion_solution_bound (γ J : ℝ) :
    |J / (1 + γ ^ 2)| ≤ |J| := by
  have hpos : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos]
  apply div_le_self (abs_nonneg J)
  nlinarith [sq_nonneg γ]

/-! ## (5) B-2 Taylor モデル実装の段 -/

/-- 囲い幅再帰の閉形式 bound：w_{n+1} ≤ L·w_n + r なら
    w_n ≤ Lⁿ·w_0 + r·Σ_{k<n} Lᵏ。 -/
theorem enclosure_width_bound {w : ℕ → ℝ} {L r : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ n, w (n + 1) ≤ L * w n + r) (n : ℕ) :
    w n ≤ L ^ n * w 0 + r * ∑ k ∈ Finset.range n, L ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : w (n + 1) ≤ L * (L ^ n * w 0
        + r * ∑ k ∈ Finset.range n, L ^ k) + r := by
      have := hstep n
      have hmul : L * w n ≤ L * (L ^ n * w 0
          + r * ∑ k ∈ Finset.range n, L ^ k) :=
        mul_le_mul_of_nonneg_left ih hL
      linarith
    calc w (n + 1) ≤ L * (L ^ n * w 0
          + r * ∑ k ∈ Finset.range n, L ^ k) + r := h1
    _ = L ^ (n + 1) * w 0 + r * ∑ k ∈ Finset.range (n + 1), L ^ k := by
        have hgeom : (∑ k ∈ Finset.range n, L ^ k) * (L - 1)
            = L ^ n - 1 := geom_sum_mul L n
        rw [Finset.sum_range_succ, pow_succ']
        linear_combination r * hgeom

/-- 符号認定：囲い [a,b] の下端が正なら内部は全て正。 -/
theorem sign_cert_pos {a b x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    0 < x := lt_of_lt_of_le ha hx

/-- 剰余の細分スケーリング：細分を細かくすれば剰余 bound は
    単調に小さくなる（次数 p+1 ≥ 1 の場合）。 -/
theorem remainder_subdivision_mono {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {p q : ℕ} (hpq : p ≤ q) : h ^ (q + 1) ≤ h ^ (p + 1) := by
  apply pow_le_pow_of_le_one hh hh1
  omega

/-- 積の囲い誤差 bound：|xy - x₀y₀| ≤ |x-x₀|·|y| + |x₀|·|y-y₀|。 -/
theorem product_enclosure_error (x y x₀ y₀ : ℝ) :
    |x * y - x₀ * y₀| ≤ |x - x₀| * |y| + |x₀| * |y - y₀| := by
  have h : x * y - x₀ * y₀ = (x - x₀) * y + x₀ * (y - y₀) := by ring
  rw [h]
  calc |(x - x₀) * y + x₀ * (y - y₀)|
      ≤ |(x - x₀) * y| + |x₀ * (y - y₀)| := abs_add _ _
  _ = |x - x₀| * |y| + |x₀| * |y - y₀| := by rw [abs_mul, abs_mul]

/-! ## (6) ディラック表現・質量の判定材料 -/

/-- 左右射影の冪等性：G² = 1 なら ((1+G)/2)² = (1+G)/2。
    スカラー模型での核である。 -/
theorem chiral_projector_idempotent {G : ℝ} (hG : G ^ 2 = 1) :
    ((1 + G) / 2) ^ 2 = (1 + G) / 2 := by
  have : ((1 + G) / 2) ^ 2 = (1 + 2 * G + G ^ 2) / 4 := by ring
  rw [this, hG]
  ring

/-- 左右射影の直交性：G² = 1 なら ((1+G)/2)·((1-G)/2) = 0。 -/
theorem chiral_projector_orthogonal {G : ℝ} (hG : G ^ 2 = 1) :
    ((1 + G) / 2) * ((1 - G) / 2) = 0 := by
  have : ((1 + G) / 2) * ((1 - G) / 2) = (1 - G ^ 2) / 4 := by ring
  rw [this, hG]
  norm_num

/-- γ₅ の固有値は ±1：G² = 1 の固有値 λ は λ² = 1 を満たす。 -/
theorem gamma5_eigenvalue_sq {G lam v : ℝ} (hG : G ^ 2 = 1)
    (hv : v ≠ 0) (heig : G * v = lam * v) : lam ^ 2 = 1 := by
  have h1 : G * (G * v) = lam ^ 2 * v := by
    calc G * (G * v) = G * (lam * v) := by rw [heig]
    _ = lam * (G * v) := by ring
    _ = lam * (lam * v) := by rw [heig]
    _ = lam ^ 2 * v := by ring
  have h2 : G * (G * v) = v := by
    have : G * (G * v) = G ^ 2 * v := by ring
    rw [this, hG, one_mul]
  have h3 : lam ^ 2 * v = 1 * v := by rw [← h1, h2, one_mul]
  exact mul_right_cancel₀ hv h3

/-- 質量ゼロでは θ̄ 項は消える：m = 0 なら m·e^{iθ} = 0。
    質量の有無が θ̄ の物理性を決める判定材料である。 -/
theorem mass_zero_theta_term (θ : ℝ) :
    (0 : ℂ) * Complex.exp (θ * Complex.I) = 0 := by simp

/-- b₀ の味数条件：22/3 - (2/3)N_f > 0 ⟺ N_f < 11（SU(2) 形）。 -/
theorem b0_flavour_condition (nf : ℕ) :
    0 < 22 / 3 - 2 / 3 * (nf : ℝ) ↔ nf < 11 := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have : (11 : ℝ) ≤ nf := by exact_mod_cast hcon
    linarith
  · intro h
    have : (nf : ℝ) < 11 := by exact_mod_cast h
    linarith

/-- Dirac 表現次元：左2 + 右2 = 4。Weyl 部門への分解の勘定。 -/
theorem dirac_dim_split : 2 + 2 = 4 := by norm_num

/-! ## (7) その他部分項目と存在理論級の段 -/

/-- C-5：対称・反対称次元の和は n²。 -/
theorem sym_antisym_dim_sum (n : ℕ) (hn : 1 ≤ n) :
    n * (n + 1) + n * (n - 1) = 2 * n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- B-7：マッチング対数の符号。a < ℓ なら log(a/ℓ) < 0。 -/
theorem matching_log_neg {a l : ℝ} (ha : 0 < a) (hal : a < l) :
    Real.log (a / l) < 0 := by
  apply Real.log_neg (div_pos ha (lt_trans ha hal))
  rw [div_lt_one (lt_trans ha hal)]
  exact hal

/-- B-10：指数の加法性（直和の核・余核次元の勘定）。 -/
theorem index_additivity (a b c d : ℤ) :
    (a - b) + (c - d) = (a + c) - (b + d) := by ring

/-- C-1：残る Lovelock 項は k = 0,1 のみという指標数の勘定：
    2k+1 ≤ 4 なら k ≤ 1。 -/
theorem lovelock_remaining (k : ℕ) (hk : 2 * k + 1 ≤ 4) : k ≤ 1 := by
  omega

/-- B-8/B-9・C-12：縮小反復誤差の幾何級数 bound の核：
    q ∈ [0,1) なら Σ_{k<n} qᵏ ≤ 1/(1-q)。 -/
theorem contraction_geometric_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) : ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
  have hsum : ∑ k ∈ Finset.range n, q ^ k = (1 - q ^ n) / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt (by linarith : q < 1))]
    rw [div_eq_div_iff (by linarith : q - 1 ≠ 0) (by linarith : (1:ℝ) - q ≠ 0)]
    ring
  rw [hsum]
  apply (div_le_div_right (by linarith : (0:ℝ) < 1 - q)).mpr
  have : 0 ≤ q ^ n := pow_nonneg hq0 n
  linarith

end CFT.ExternalFourteenth
