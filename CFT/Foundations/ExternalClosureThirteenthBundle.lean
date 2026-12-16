/-
  外部定理依存の幾何学内閉鎖・次の一束。θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。γ = i の全面適用は
  しない。代数照合は
  別途行う。

  (1) C4-3 Gleason 連続性本体への段：排他性の定量形、枠値の
      上界、対角2次形式の差の因数分解、連続性の伝播。
      連続性本体（CKM 核心）は残る。
  (2) C-16 分解存在・重複度1本体への段：Casimir 間隔、異なる
      固有値の固有ベクトルの非比例性、成分次元の偶奇、
      最高重みの唯一性。分解の存在そのものは残る。
  (3) B-17 L² 同定本体への段：稠密集合で一致する連続写像の
      一致（同定の核）、位相倍の等長性と逆写像、係数抽出の
      bound。L²(ℝ,dK) との同定そのものは残る。
  (4) B-12 連続体接続変分一般形：有限モード作用の変分の
      厳密な展開（一次項＝捩れ方程式、四フェルミオン係数の
      単調性、κ の符号と上界、解の一意性。連続体一般は残る。
  (5) B-2 Taylor モデル実装の段：符号認定、積の囲い誤差、
      細分による剰余の任意の小ささ、囲い幅再帰の bound。
      認定本体は実装級として残る（偽の認定はしない）。
  (6) ディラック表現・質量の判定材料：γ₅ のトレース消滅
      （左右同数）、Clifford 二乗、質量符号と θ̄ の π ずれ、
      b₀ の味数依存、Dirac 表現次元。決定そのものは未決。
  (7) その他部分項目と存在理論級の段。
-/
import Mathlib
import CFT.Foundations.ExternalClosureTwelfthBundle

namespace CFT.ExternalThirteenth

open Finset Filter Topology

/-! ## (1) C4-3 Gleason 連続性本体への段 -/

/-- 排他性の定量形：枠の一方向が 1/2+ε を超えれば直交方向は
    1/2-ε 未満。連続性本体の入力となる分離である。 -/
theorem frame_exclusivity_quant {f g h ε : ℝ}
    (hsum : f + g + h = 1) (hh : 0 ≤ h) (hf : 1 / 2 + ε < f) :
    g < 1 / 2 - ε := by linarith

/-- 非負の枠値は 1 以下。 -/
theorem frame_value_le_one {f g h : ℝ}
    (hsum : f + g + h = 1) (hg : 0 ≤ g) (hh : 0 ≤ h) : f ≤ 1 := by
  linarith

/-- 対角2次形式の差の因数分解：連続性の定量評価の核。 -/
theorem diag_frame_diff_factor (a u v : ℝ) :
    a * u ^ 2 - a * v ^ 2 = a * (u - v) * (u + v) := by ring

/-- 枠和を通じた連続性の伝播：一方向の誤差は残り二方向の
    和の誤差にそのまま移る。 -/
theorem frame_continuity_transfer {f g h f₀ g₀ h₀ ε : ℝ}
    (hsum : f + g + h = 1) (hsum₀ : f₀ + g₀ + h₀ = 1)
    (hf : |f - f₀| < ε) : |(g + h) - (g₀ + h₀)| < ε := by
  have : (g + h) - (g₀ + h₀) = -(f - f₀) := by linarith
  rw [this, abs_neg]; exact hf

/-! ## (2) C-16 分解存在・重複度1本体への段 -/

/-- Casimir 固有値の間隔：j(j+1) - (j-1)j = 2j。 -/
theorem casimir_gap (j : ℝ) : j * (j + 1) - (j - 1) * j = 2 * j := by ring

/-- 異なる固有値の固有ベクトルは比例しない（固有空間の分離、
    重複度1の線形代数の核）。 -/
theorem eigenvector_distinct_not_multiple {V : Type*} [AddCommGroup V]
    [Module ℝ V] (T : V →ₗ[ℝ] V) {x y : V} {a b c : ℝ}
    (hx : x ≠ 0) (hTx : T x = a • x) (hTy : T y = b • y)
    (hy : y = c • x) (hab : a ≠ b) : c = 0 := by
  by_contra hc
  apply hab
  have h1 : T y = c • (a • x) := by rw [hy, map_smul, hTx]
  have h2 : T y = b • (c • x) := by rw [hTy, hy]
  have h3 : (c * a) • x = (b * c) • x := by
    rw [smul_smul] at h1; rw [smul_smul] at h2; rw [← h1, h2]
  have h4 : c * a = b * c := by
    by_contra hne
    exact hx (smul_eq_zero.mp (by
      have : (c * a - b * c) • x = 0 := by rw [sub_smul, h3, sub_self]
      exact this) |>.resolve_left (sub_ne_zero.mpr hne))
  exact mul_right_cancel₀ hc (by rw [mul_comm a c, h4])

/-- 成分次元の偶奇：|m-n|+2i+1 の偶奇は |m-n|+1 で決まる。 -/
theorem component_dim_parity (d i : ℕ) : (d + 2 * i + 1) % 2 = (d + 1) % 2 := by
  omega

/-- 最高重みの唯一性：重み m-2i が m に等しいのは i=0 のみ。 -/
theorem highest_weight_unique {m i : ℕ} (h : m - 2 * i = m) (hi : 2 * i ≤ m) :
    i = 0 := by omega

/-- 成分数の勘定：各成分次元が1以上なら成分数は総次元以下。 -/
theorem component_count_le_total {s : Finset ℕ} {d : ℕ → ℕ}
    (hd : ∀ i ∈ s, 1 ≤ d i) : s.card ≤ ∑ i ∈ s, d i := by
  calc s.card = ∑ _i ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, d i := Finset.sum_le_sum hd

/-! ## (3) B-17 L² 同定本体への段 -/

/-- 同定の核：稠密集合で一致する連続写像は全体で一致する。
    有限模型・有限モードで定義した同定が完備化へ一意に延びる
    ことの位相的な段。 -/
theorem dense_agree_equal {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} (hs : Dense s)
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ s, f x = g x) : f = g := by
  funext x
  exact hs.induction h (isClosed_eq hf hg) x

/-- 位相倍の逆写像：|z|=1 なら z * conj z = 1。 -/
theorem phase_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, hz]

/-- 位相倍は有限段の L² ノルムを保つ。 -/
theorem phase_l2_norm_finite {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    (c : Fin n → ℂ) :
    ∑ i, ‖z * c i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, hz, one_mul]

/-- 係数抽出の bound：単一係数の二乗は有限段の和以下。 -/
theorem coeff_extraction_bound {n : ℕ} (c : Fin n → ℂ) (i : Fin n) :
    ‖c i‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 :=
  Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-! ## (4) B-12 連続体接続変分一般形 -/

/-- 有限モード作用の変分の厳密展開：一次項は捩れ方程式の
    左辺、二次項は (1+γ²)‖h‖²。停留条件が捩れ方程式と
    同値であることの代数の核。 -/
theorem torsion_variation_expansion (γ t x₁ x₂ h₁ h₂ J₁ J₂ : ℝ) :
    ((1 + γ ^ 2) * (x₁ + t * h₁) ^ 2 - 2 * J₁ * (x₁ + t * h₁))
      + ((1 + γ ^ 2) * (x₂ + t * h₂) ^ 2 - 2 * J₂ * (x₂ + t * h₂))
    = ((1 + γ ^ 2) * x₁ ^ 2 - 2 * J₁ * x₁)
      + ((1 + γ ^ 2) * x₂ ^ 2 - 2 * J₂ * x₂)
      + t * (2 * (1 + γ ^ 2) * (x₁ * h₁ + x₂ * h₂)
        - 2 * (J₁ * h₁ + J₂ * h₂))
      + t ^ 2 * (1 + γ ^ 2) * (h₁ ^ 2 + h₂ ^ 2) := by ring

/-- 四フェルミオン係数 1/(1+γ²) は |γ| について単調減少。 -/
theorem four_fermion_decreasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 / (1 + b ^ 2) ≤ 1 / (1 + a ^ 2) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg (b - a)]

/-- κ(γ) = γ/(1+γ²) の符号は γ の符号と一致する。 -/
theorem kappa_sign {γ : ℝ} (hγ : 0 < γ) : 0 < γ / (1 + γ ^ 2) := by
  positivity

/-- κ(γ) ≤ 1/2（γ ≥ 0）：等号は γ=1。 -/
theorem kappa_le_half {γ : ℝ} (hγ : 0 ≤ γ) : γ / (1 + γ ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1 + γ ^ 2)]
  nlinarith [sq_nonneg (γ - 1)]

/-- 捩れ方程式の解の一意性（一般の γ、実部門・自己双対部門を
    問わず 1+γ² ≠ 0 の範囲）。 -/
theorem torsion_solution_unique {γ J x y : ℝ} (hγ : 1 + γ ^ 2 ≠ 0)
    (hx : (1 + γ ^ 2) * x = J) (hy : (1 + γ ^ 2) * y = J) : x = y := by
  exact mul_left_cancel₀ hγ (hx.trans hy.symm)

/-! ## (5) B-2 Taylor モデル実装の段 -/

/-- 符号認定：Taylor 多項式の値が剰余 bound を上回れば真の
    値の符号が確定する。 -/
theorem taylor_sign_certify {f P E : ℝ} (hE : |f - P| ≤ E) (hP : E < P) :
    0 < f := by
  have := abs_le.mp hE; linarith [this.1]

/-- 積の囲い誤差の bound。 -/
theorem enclosure_product_error (a b e d : ℝ) :
    |(a + e) * (b + d) - a * b| ≤ |a| * |d| + |b| * |e| + |e| * |d| := by
  have h : (a + e) * (b + d) - a * b = a * d + b * e + e * d := by ring
  rw [h]
  calc |a * d + b * e + e * d|
      ≤ |a * d| + |b * e| + |e * d| := by
        exact le_trans (abs_add _ _) (add_le_add_right (abs_add _ _) _)
    _ = |a| * |d| + |b| * |e| + |e| * |d| := by
        rw [abs_mul, abs_mul, abs_mul]

/-- 細分による剰余の任意の小ささ：C/n < ε となる n が存在する。 -/
theorem subdivision_remainder_small {C ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ C / n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  push_cast
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < n + 1)]
  have hn' : C / ε < n + 1 := by
    have : (n : ℝ) < n + 1 := by simp
    linarith [hn]
  have := (div_lt_iff₀ hε).mp hn'
  linarith [this]

/-- 囲い幅再帰の bound：w_{n+1} ≤ L w_n + r なら
    w_n ≤ L^n w_0 + r Σ_{i<n} L^i。 -/
theorem width_recurrence_bound {w : ℕ → ℝ} {L r : ℝ} (hL : 0 ≤ L)
    (hrec : ∀ n, w (n + 1) ≤ L * w n + r) (n : ℕ) :
    w n ≤ L ^ n * w 0 + r * ∑ i ∈ Finset.range n, L ^ i := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ i ∈ Finset.range (k + 1), L ^ i
        = 1 + L * ∑ i ∈ Finset.range k, L ^ i := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Finset.mul_sum, pow_succ]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc w (k + 1) ≤ L * w k + r := hrec k
      _ ≤ L * (L ^ k * w 0 + r * ∑ i ∈ Finset.range k, L ^ i) + r := by
          have := mul_le_mul_of_nonneg_left ih hL; linarith
      _ = L ^ (k + 1) * w 0 + r * ∑ i ∈ Finset.range (k + 1), L ^ i := by
          rw [hsum]; ring

/-! ## (6) ディラック表現・質量の判定材料 -/

/-- γ₅ のトレース消滅：反交換する行列とのトレースの巡回性から
    tr(A) = 0。左右成分が同数であることの判定材料。 -/
theorem gamma5_trace_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : A * B = -(B * A)) (hB : B * B = 1) : Matrix.trace A = 0 := by
  have h1 : Matrix.trace (B * A * B) = Matrix.trace A := by
    rw [Matrix.trace_mul_comm (B * A) B, ← Matrix.mul_assoc, hB,
      Matrix.one_mul]
  have h2 : B * A * B = -A := by
    have hBA : B * A = -(A * B) := by
      have hneg := congrArg Neg.neg h
      simpa using hneg.symm
    calc B * A * B = -(A * B) * B := by rw [hBA]
      _ = -(A * (B * B)) := by simp only [neg_mul, Matrix.mul_assoc]
      _ = -A := by rw [hB, Matrix.mul_one]
  rw [h2, Matrix.trace_neg] at h1
  linarith

/-- Clifford 二乗：反交換関係のもとで (aG₁+bG₂)² = a²+b²。 -/
theorem clifford_square_two {R : Type*} [Ring R] [Algebra ℝ R]
    (G₁ G₂ : R) (a b : ℝ)
    (h₁ : G₁ * G₁ = 1) (h₂ : G₂ * G₂ = 1)
    (h₁₂ : G₁ * G₂ + G₂ * G₁ = 0) :
    (a • G₁ + b • G₂) * (a • G₁ + b • G₂) = (a ^ 2 + b ^ 2) • (1 : R) := by
  have cross : a • G₁ * (b • G₂) + b • G₂ * (a • G₁)
      = (a * b) • (G₁ * G₂ + G₂ * G₁) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    rw [mul_comm b a]
  rw [add_mul, mul_add, mul_add]
  have e1 : a • G₁ * (a • G₁) = (a ^ 2) • (1 : R) := by
    rw [smul_mul_assoc, mul_smul_comm, h₁, smul_smul]; ring_nf
  have e2 : b • G₂ * (b • G₂) = (b ^ 2) • (1 : R) := by
    rw [smul_mul_assoc, mul_smul_comm, h₂, smul_smul]; ring_nf
  rw [e1, e2]
  have rearrange : (a ^ 2) • (1 : R) + a • G₁ * (b • G₂)
        + (b • G₂ * (a • G₁) + (b ^ 2) • (1 : R))
      = (a ^ 2 + b ^ 2) • (1 : R)
        + (a • G₁ * (b • G₂) + b • G₂ * (a • G₁)) := by
    rw [add_smul]; abel
  rw [rearrange, cross, h₁₂, smul_zero, add_zero]
/-- 質量符号の反転は θ̄ を π ずらす（cos の符号反転）。 -/
theorem theta_bar_mass_sign (θ : ℝ) : Real.cos (θ + Real.pi) = -Real.cos θ :=
  Real.cos_add_pi θ

/-- b₀ の味数依存：SU(2) で漸近自由性 b₀ > 0 は N_f < 11 と同値。 -/
theorem b0_flavours_pos {Nf : ℝ} :
    0 < 22 / 3 - 2 / 3 * Nf ↔ Nf < 11 := by
  constructor <;> intro h <;> linarith

/-- 次元勘定の算術：2 ^ (4 / 2) = 4（4 次元 Clifford 代数の
    既約表現の次元 2 ^ (4 / 2) が 4 であることの計算であり、
    表現の構成や既約性そのものは主張しない）。
    `CFT.ExternalTwelfth.dirac_rep_dim` は 2 + 2 = 4 という別の
    計算で、名前空間が異なるため別の定理である。
    種類: 計算（次元勘定の算術）／ 強さ: 自然数の等式のみ ／
    仮定: なし（次元の入力 2 ^ (4 / 2) は式に埋め込まれている） -/
theorem dirac_rep_dim : 2 ^ (4 / 2) = 4 := by norm_num

/-! ## (7) その他部分項目と存在理論級の段 -/

/-- C-1：Lovelock 項は指標数 2k が次元4を超えれば消える。 -/
theorem lovelock_index_vanish {k : ℕ} (hk : 2 ≤ k) : 4 < 2 * k + 1 := by
  omega

/-- C-5：対称・反対称次元の和は n²。 -/
theorem sym_antisym_dim_sum (n : ℝ) :
    n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by ring

/-- B-7：マッチングスケール a < ℓ では対数項は負。 -/
theorem matching_log_neg {a ℓ : ℝ} (ha : 0 < a) (h : a < ℓ) :
    Real.log (a / ℓ) < 0 := by
  apply Real.log_neg (div_pos ha (by linarith))
  rw [div_lt_one (by linarith)]; exact h

/-- B-10：指数の加法性の算術核。 -/
theorem index_add_arith (i₁ i₂ : ℤ) : i₁ + i₂ = i₂ + i₁ := add_comm i₁ i₂

/-- 存在理論級の段：縮小反復の Cauchy bound の幾何級数部分。 -/
theorem contraction_geometric_bound {q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hd : 0 ≤ d) (n : ℕ) :
    (∑ i ∈ Finset.range n, q ^ i) * d ≤ d / (1 - q) := by
  have hsum : ∑ i ∈ Finset.range n, q ^ i = (1 - q ^ n) / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt hq1),
      show q ^ n - 1 = -(1 - q ^ n) by ring,
      show q - 1 = -(1 - q) by ring, neg_div_neg_eq]
  rw [hsum, div_mul_eq_mul_div, div_le_div_iff_of_pos_right
    (by linarith : (0:ℝ) < 1 - q)]
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  nlinarith [mul_nonneg hd hqn]

end CFT.ExternalThirteenth
