/-
  外部定理依存の幾何学内閉鎖・次の一束。
  外部依存の次の葉を閉じる。数値診断は
  別途行い、ここでは
  厳密な代数・有限模型のみを証明する（フロートは証明にしない）。

  (1) B-2 合流の判別式核：2次式の実根は判別式の符号で決まり、
      判別式 0 で二根が合流し、負では実根が消える。FR 表3 の
      Λ_merg ≈ 0.26578472 で ω₂²・ω₁² ≈ −69 が合流して消える
      現象の代数的仕組み。数値再現そのものは C4 固有値ソルバー
      （未完）待ちで、診断として記録するに留める。
  (2) B-7 RG マッチング：文献確認（Ünsal 2026, arXiv:2603.24799
      式 (2) β̃₀ = 4N、自己双対背景・零モード駆動。van den Heuvel
      1996 は S³ 上 SU(2) の低エネルギーモード18次元への縮約）を
      記録し、係数比 12/11 と S³ 殻モード数の小切断和を形式化。
  (3) B-17 位相和の有限模型：喉の生成を作用素 C、位相和を幾何級数
      として模型化。α セクター（C = α•1）では位相和はスカラー倍に
      なり、状態空間は1次元に潰れる（ベビー宇宙の有限模型版）。
  (4) C-16 残り Q4 一般 CPⁿ：単位ベクトル u, v ∈ ℂⁿ⁺¹ に対し
      d(u,v) = arccos |⟪u,v⟫| と置き、対称性・値域・直交での π/2 と、
      inf 定式化 d = inf {θ ∈ [0, π/2] | cos θ ≤ |⟪u,v⟫|} を証明。
      測地線方程式・経路長との同一視は残る。
  (5) C5-3 交換の道：交換の道 γ(t) = rotQ u (π t) を二回つなぐと
      2π 回転の道 rotQ u (2π t) に一致する（ホモトピー以前に等号）。
      終点は −1 で、交換二回＝2π 回転の符号が位相から出る。
  (6) B10-3 メロン零モードの有限模型：切断模型 D_N : ℂᴺ⁺¹ → ℂᴺ
      （射影）の核は1次元・随伴の核は0で、指数 1 は切断に依らない。
      実際のメロン背景での数えは残る。
  (7) C-8 枝ζ剰余項の有限段：極を打ち消す因子を掛けた関数の有限性
      （(s+1/2)·(1/(2s+1) + 正則部) の極限）の代数核。
  (8) B-12 接続変分の代数段：κ(γ) = γ/(1+γ²) の極値・単調区間。
      捩れ方程式そのものの導出は残る。
  (9) C4-3 連続性の入口：2次形式の枠関数は Lipschitz 連続
      （|f(n) − f(m)| ≤ C|n − m| の有限次元核）。一般の枠関数の
      連続性（Gleason の核心）は残る。
-/
import Mathlib
import CFT.Foundations.QuaternionBasics
import CFT.Geometry.F8SpinStatistics

namespace CFT.ExternalNext

open Finset Filter Topology Matrix Quaternion

/-! ## (1) B-2：合流の判別式核 -/

/-- 2次式 x² + bx + c の判別式。 -/
def disc (b c : ℝ) : ℝ := b ^ 2 - 4 * c

theorem quad_complete_square (b c x : ℝ) :
    x ^ 2 + b * x + c = (x + b / 2) ^ 2 - disc b c / 4 := by
  simp [disc]; ring

/-- 判別式が負なら実根はない（合流後にモードが消える側）。 -/
theorem no_root_of_disc_neg (b c : ℝ) (h : disc b c < 0) (x : ℝ) :
    x ^ 2 + b * x + c ≠ 0 := by
  rw [quad_complete_square]
  have h1 : (0:ℝ) ≤ (x + b / 2) ^ 2 := sq_nonneg _
  intro hzero
  linarith

/-- 判別式 0 で二根が合流し、根は −b/2 のみ。 -/
theorem root_of_disc_zero (b c x : ℝ) (h : disc b c = 0) :
    x ^ 2 + b * x + c = 0 ↔ x = -b / 2 := by
  rw [quad_complete_square, h]
  simp [sq_eq_zero_iff]
  constructor
  · intro hx; linarith
  · intro hx; linarith

/-- 判別式が正なら相異なる二つの実根がある（合流前）。 -/
theorem two_roots_of_disc_pos (b c : ℝ) (h : 0 < disc b c) :
    ∃ x y : ℝ, x ≠ y ∧ x ^ 2 + b * x + c = 0 ∧ y ^ 2 + b * y + c = 0 := by
  refine ⟨-b / 2 + Real.sqrt (disc b c) / 2, -b / 2 - Real.sqrt (disc b c) / 2, ?_, ?_, ?_⟩
  · have hs : 0 < Real.sqrt (disc b c) := Real.sqrt_pos.mpr h
    intro heq; linarith
  · rw [quad_complete_square]
    have hs : Real.sqrt (disc b c) ^ 2 = disc b c := Real.sq_sqrt h.le
    nlinarith [hs]
  · rw [quad_complete_square]
    have hs : Real.sqrt (disc b c) ^ 2 = disc b c := Real.sq_sqrt h.le
    nlinarith [hs]

/-- 赤道での二根 {0, −1/ℓ}（E2）の積と和。ℓ = 1 の規格化では {0, −1}。 -/
theorem equator_roots (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (0 : ℝ) + (-1 / ℓ) = -1 / ℓ ∧ (0 : ℝ) * (-1 / ℓ) = 0 := by
  constructor <;> simp

/-! ## (2) B-7：β 係数とモード和の小切断 -/

/-- 自己双対部門の係数 β̃₀ = 4N と通常の β₀ = 11N/3 の比は 12/11
（Ünsal 2026 式 (1)(2) の係数の算術。導出そのものは零モード数え B10-3 側）。 -/
theorem beta_ratio (N : ℝ) (hN : N ≠ 0) :
    (4 * N) / (11 * N / 3) = 12 / 11 := by
  field_simp; ring

/-- SU(2) では β₀ = 22/3、β̃₀ = 8、差は 2/3。 -/
theorem beta_su2 : (11 * 2 : ℝ) / 3 = 22 / 3 ∧ (4 * 2 : ℝ) = 8 ∧
    (4 * 2 : ℝ) - 11 * 2 / 3 = 2 / 3 := by
  norm_num

/-- S³ 殻 k = 2, …, M+1 のベクトルモード数 2(k²−1) の和（小切断）。 -/
def shellModes (M : ℕ) : ℕ := ∑ k ∈ Finset.range M, 2 * ((k + 2) ^ 2 - 1)

theorem shellModes_formula (M : ℕ) :
    3 * shellModes M = M * (M + 1) * (2 * M + 7) := by
  induction M with
  | zero => simp [shellModes]
  | succ n ih =>
    have hstep : shellModes (n + 1) = shellModes n + 2 * ((n + 2) ^ 2 - 1) := by
      simp [shellModes, Finset.sum_range_succ]
    have hexp : 2 * ((n + 2) ^ 2 - 1) = 2 * n ^ 2 + 8 * n + 6 := by
      have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
      omega
    rw [hstep, hexp]
    have h3 : 3 * (shellModes n + (2 * n ^ 2 + 8 * n + 6))
        = 3 * shellModes n + 3 * (2 * n ^ 2 + 8 * n + 6) := by ring
    rw [h3, ih]
    ring

theorem shellModes_values :
    shellModes 1 = 6 ∧ shellModes 2 = 22 ∧ shellModes 3 = 52 := by
  decide

/-! ## (3) B-17：位相和の有限模型 -/

/-- 有限位相和：重み w の喉を N 個まで足す幾何級数。 -/
noncomputable def topologyWeight (w : ℂ) (N : ℕ) : ℂ := ∑ k ∈ Finset.range N, w ^ k

theorem topologyWeight_formula (w : ℂ) (hw : w ≠ 1) (N : ℕ) :
    topologyWeight w N = (1 - w ^ N) / (1 - w) := by
  rw [topologyWeight, geom_sum_eq hw]
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hw2 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  field_simp
  ring

/-- α セクター：生成作用素 C が全ベクトルに C x = α • x と作用するなら、
位相和 ∑ Cᵏ はスカラー倍に潰れる（状態空間1次元化の有限模型核）。 -/
theorem alpha_sector_collapse {E : Type*} [AddCommGroup E] [Module ℂ E]
    (C : E →ₗ[ℂ] E) (α : ℂ) (hC : ∀ x, C x = α • x) (N : ℕ) (x : E) :
    (∑ k ∈ Finset.range N, (C ^ k) x) = (topologyWeight α N) • x := by
  have hpow : ∀ k : ℕ, (C ^ k) x = (α ^ k) • x := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      show C ((C ^ n) x) = α ^ (n + 1) • x
      rw [ih, C.map_smul, hC, smul_smul, pow_succ]
  rw [Finset.sum_congr rfl (fun k _ => hpow k)]
  simp [topologyWeight, Finset.sum_smul]

/-- 1次元化の判定：全ベクトルが v₀ のスカラー倍なら任意の二つは一次従属。 -/
theorem one_dim_dependent {E : Type*} [AddCommGroup E] [Module ℂ E]
    (v₀ : E) (h : ∀ x : E, ∃ a : ℂ, x = a • v₀) (x y : E) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := by
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  by_cases hb0 : b = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    rw [hb, hb0]; simp
  · refine ⟨b, -a, Or.inl hb0, ?_⟩
    rw [ha, hb, smul_smul, smul_smul]
    simp [mul_comm a b]

/-! ## (4) C-16 残り：一般 CPⁿ の距離と inf 定式化 -/

/-- 一般 CPⁿ の FS 距離（単位ベクトルの代表元で定義）。 -/
noncomputable def cpDist {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1))) : ℝ :=
  Real.arccos ‖@inner ℂ _ _ u v‖

theorem cpDist_symm {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    cpDist u v = cpDist v u := by
  unfold cpDist
  rw [norm_inner_symm]

theorem cpDist_nonneg {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    0 ≤ cpDist u v :=
  Real.arccos_nonneg _

theorem cpDist_le_pi {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    cpDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- 直交する単位ベクトルでは距離は π/2（CPⁿ の直径）。 -/
theorem cpDist_orthogonal {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1)))
    (h : @inner ℂ _ _ u v = 0) :
    cpDist u v = Real.pi / 2 := by
  simp [cpDist, h, Real.arccos_zero]

/-- inf 定式化：d(u,v) = inf {θ ∈ [0, π/2] | cos θ ≤ |⟪u,v⟫|}
（|⟪u,v⟫| ≤ 1 の場合。測地距離の inf 表示の入口）。 -/
theorem cpDist_eq_sInf {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1)))
    (h : ‖@inner ℂ _ _ u v‖ ≤ 1) :
    cpDist u v = sInf {θ : ℝ | 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      Real.cos θ ≤ ‖@inner ℂ _ _ u v‖} := by
  set a := ‖@inner ℂ _ _ u v‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmem : Real.arccos a ∈ {θ : ℝ | 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ Real.cos θ ≤ a} := by
    refine ⟨Real.arccos_nonneg a, ?_, ?_⟩
    · exact Real.arccos_le_pi_div_two.mpr ha0
    · rw [Real.cos_arccos (by linarith) h]
  show Real.arccos a = sInf {θ : ℝ | 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ Real.cos θ ≤ a}
  apply le_antisymm
  · apply le_csInf ⟨Real.arccos a, hmem⟩
    intro θ hθ
    by_contra hlt
    push_neg at hlt
    have hcos : Real.cos (Real.arccos a) < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1 (Real.arccos_le_pi a) hlt
    rw [Real.cos_arccos (by linarith) h] at hcos
    linarith [hθ.2.2]
  · exact csInf_le ⟨0, fun θ hθ => hθ.1⟩ hmem

/-! ## (5) C5-3：交換の道を二回つなぐと 2π 回転の道 -/

/-- 交換の道：γ(t) = rotQ u (π t)。終点 γ(1) = u（π 回転）。 -/
noncomputable def exchangePath (u : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] :=
  CFT.F8.rotQ u (Real.pi * t)

theorem exchangePath_zero (u : ℍ[ℝ]) : exchangePath u 0 = 1 := by
  simp [exchangePath, CFT.F8.rotQ_zero]

theorem exchangePath_one (u : ℍ[ℝ]) (hre : u.re = 0) :
    exchangePath u 1 = u := by
  simp [exchangePath, CFT.F8.rotQ_pi u hre]

/-- 交換の道の連結（前半 γ(2t)、後半 u·γ(2t−1)）は 2π 回転の道に
一致する。ホモトピー以前に等号であり、終点は −1。 -/
theorem exchange_concat_eq_two_pi (u : ℍ[ℝ]) (hre : u.re = 0)
    (hunit : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) (t : ℝ) :
    (if t ≤ 1 / 2 then exchangePath u (2 * t)
     else u * exchangePath u (2 * t - 1)) = CFT.F8.rotQ u (2 * Real.pi * t) := by
  by_cases ht : t ≤ 1 / 2
  · rw [if_pos ht]
    simp only [exchangePath]
    congr 1; ring
  · rw [if_neg ht]
    have hu : u = CFT.F8.rotQ u Real.pi := (CFT.F8.rotQ_pi u hre).symm
    nth_rewrite 1 [hu]
    simp only [exchangePath]
    rw [CFT.F8.rotQ_mul u hre hunit]
    congr 1; ring

theorem exchange_twice_endpoint (u : ℍ[ℝ]) :
    CFT.F8.rotQ u (2 * Real.pi * 1) = -1 := by
  have : 2 * Real.pi * 1 = 2 * Real.pi := by ring
  rw [this]; exact CFT.F8.rotQ_two_pi u

/-! ## (6) B10-3：メロン零モードの有限模型（指数の切断独立性） -/

/-- 切断模型 D_N : (Fin (N+1) → ℂ) → (Fin N → ℂ)、最後の成分を落とす射影。
核は最後の成分のみ（1次元）、随伴（埋め込み）の核は 0。 -/
def cutoffProj (N : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun x i := x (Fin.castSucc i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cutoffProj_ker_dim (N : ℕ) :
    Module.finrank ℂ (LinearMap.ker (cutoffProj N)) = 1 := by
  have hker : LinearMap.ker (cutoffProj N)
      = ℂ ∙ (Pi.single (Fin.last N) 1) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x (Fin.last N), ?_⟩
      funext i
      by_cases hi : i = Fin.last N
      · subst hi; simp
      · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi
        subst hj
        have : cutoffProj N x j = 0 := by rw [hx]; rfl
        simp [cutoffProj] at this
        rw [this]; simp [Pi.single_apply, (Fin.castSucc_lt_last j).ne]
    · rintro ⟨a, rfl⟩
      funext j
      simp [cutoffProj, Pi.single_apply, (Fin.castSucc_lt_last j).ne]
  rw [hker, finrank_span_singleton]
  intro hzero
  have := congrFun hzero (Fin.last N)
  simp at this

/-- 随伴模型（零で埋め込む埋め込み）は単射で核は 0。 -/
theorem cutoffEmbed_injective (N : ℕ) :
    Function.Injective (fun x : Fin N → ℂ =>
      fun i : Fin (N + 1) => if h : i.val < N then x ⟨i.val, h⟩ else 0) := by
  intro x y hxy
  funext j
  have h := congrFun hxy (Fin.castSucc j)
  simpa using h

/-- 指数 = dim ker D − dim ker D* = 1 − 0 = 1、切断 N に依らない。 -/
theorem cutoff_index (N : ℕ) :
    Module.finrank ℂ (LinearMap.ker (cutoffProj N)) = 1 ∧
    Function.Injective (fun x : Fin N → ℂ =>
      fun i : Fin (N + 1) => if h : i.val < N then x ⟨i.val, h⟩ else 0) :=
  ⟨cutoffProj_ker_dim N, cutoffEmbed_injective N⟩

/-! ## (7) C-8：枝ζ剰余項の有限段（極の打ち消し） -/

/-- 極 1/(2s+1) を因子 (s+1/2) で打ち消すと有限な値 1/2 が残る。
枝ζ関数の極の係数（留数規則）の有限段の代数核。 -/
theorem pole_cancel_limit (c : ℂ) :
    Tendsto (fun s : ℂ => (s + 1 / 2) * (1 / (2 * s + 1) + c))
      (𝓝[≠] (-1 / 2)) (𝓝 (1 / 2)) := by
  have heq : (fun s : ℂ => (s + 1 / 2) * (1 / (2 * s + 1) + c))
      =ᶠ[𝓝[≠] (-1 / 2)] (fun s : ℂ => 1 / 2 + (s + 1 / 2) * c) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    have hne : (2 : ℂ) * s + 1 ≠ 0 := by
      intro hzero
      apply hs
      linear_combination hzero / 2
    field_simp
    ring
  apply Tendsto.congr' heq.symm
  have hcont : Continuous (fun s : ℂ => (1 / 2 : ℂ) + (s + 1 / 2) * c) := by
    fun_prop
  have hlim := hcont.tendsto (-1 / 2)
  norm_num at hlim
  convert tendsto_nhdsWithin_of_tendsto_nhds hlim using 2 <;> norm_num

/-! ## (8) B-12：κ(γ) = γ/(1+γ²) の極値（接続変分の代数段） -/

theorem kappa_le_half (γ : ℝ) : γ / (1 + γ ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1 + γ ^ 2)]
  nlinarith [sq_nonneg (γ - 1)]

theorem kappa_ge_neg_half (γ : ℝ) : -1 / 2 ≤ γ / (1 + γ ^ 2) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + γ ^ 2)]
  nlinarith [sq_nonneg (γ + 1)]

theorem kappa_at_one : (1 : ℝ) / (1 + 1 ^ 2) = 1 / 2 := by norm_num

theorem kappa_odd (γ : ℝ) : (-γ) / (1 + (-γ) ^ 2) = -(γ / (1 + γ ^ 2)) := by
  rw [neg_sq]; ring

/-! ## (9) C4-3 入口：2次形式の枠関数は Lipschitz 連続 -/

/-- 対称行列の2次形式は単位球面上で Lipschitz：|nᵀAn − mᵀAm| ≤ C|n − m|
（C = 2·max|成分|·3 の粗い評価。枠関数が2次形式なら連続、の入口）。 -/
theorem frameQuad_lipschitz (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n m : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) (hm : ∑ i, m i ^ 2 = 1) :
    |n ⬝ᵥ (A *ᵥ n) - m ⬝ᵥ (A *ᵥ m)|
      ≤ (∑ i, ∑ j, |A i j|) * (∑ i, |n i - m i|) * 2 := by
  have hdiff : n ⬝ᵥ (A *ᵥ n) - m ⬝ᵥ (A *ᵥ m)
      = ∑ i, ∑ j, A i j * (n i * n j - m i * m j) := by
    simp [Matrix.dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have hbound : ∀ i j : Fin 3, |n i| ≤ 1 ∧ |m j| ≤ 1 := by
    intro i j
    constructor
    · have hle : n i ^ 2 ≤ ∑ k, n k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (n k)) (Finset.mem_univ i)
      rw [hn] at hle
      nlinarith [sq_abs (n i), abs_nonneg (n i)]
    · have hle : m j ^ 2 ≤ ∑ k, m k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (m k)) (Finset.mem_univ j)
      rw [hm] at hle
      nlinarith [sq_abs (m j), abs_nonneg (m j)]
  rw [hdiff]
  calc |∑ i, ∑ j, A i j * (n i * n j - m i * m j)|
      ≤ ∑ i, ∑ j, |A i j * (n i * n j - m i * m j)| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ j, |A i j| * (|n i - m i| + |n j - m j|) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hfact : n i * n j - m i * m j
            = (n i - m i) * n j + m i * (n j - m j) := by ring
        rw [hfact]
        calc |(n i - m i) * n j + m i * (n j - m j)|
            ≤ |(n i - m i) * n j| + |m i * (n j - m j)| := abs_add_le _ _
          _ ≤ |n i - m i| + |n j - m j| := by
              rw [abs_mul, abs_mul]
              have h1 : |n i - m i| * |n j| ≤ |n i - m i| * 1 :=
                mul_le_mul_of_nonneg_left (hbound j j).1 (abs_nonneg _)
              have h2 : |m i| * |n j - m j| ≤ 1 * |n j - m j| :=
                mul_le_mul_of_nonneg_right (hbound i i).2 (abs_nonneg _)
              linarith
    _ ≤ (∑ i, ∑ j, |A i j|) * (∑ i, |n i - m i|) * 2 := by
        have hsum : ∀ i : Fin 3, ∑ j, |A i j| * (|n i - m i| + |n j - m j|)
            ≤ (∑ j, |A i j|) * (∑ k, |n k - m k|) * 2 := by
          intro i
          have hle : ∑ j, |A i j| * (|n i - m i| + |n j - m j|)
              ≤ ∑ j, |A i j| * ((∑ k, |n k - m k|) * 2) := by
            apply Finset.sum_le_sum
            intro j _
            have hi : |n i - m i| ≤ ∑ k, |n k - m k| :=
            Finset.single_le_sum (f := fun k => |n k - m k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
            have hj : |n j - m j| ≤ ∑ k, |n k - m k| :=
            Finset.single_le_sum (f := fun k => |n k - m k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
            have hA : (0:ℝ) ≤ |A i j| := abs_nonneg _
            nlinarith [hi, hj, hA, abs_nonneg (n i - m i)]
          calc ∑ j, |A i j| * (|n i - m i| + |n j - m j|)
              ≤ ∑ j, |A i j| * ((∑ k, |n k - m k|) * 2) := hle
            _ = (∑ j, |A i j|) * (∑ k, |n k - m k|) * 2 := by
                rw [← Finset.sum_mul]; ring
        calc ∑ i, ∑ j, |A i j| * (|n i - m i| + |n j - m j|)
            ≤ ∑ i, (∑ j, |A i j|) * (∑ k, |n k - m k|) * 2 :=
              Finset.sum_le_sum (fun i _ => hsum i)
          _ = (∑ i, ∑ j, |A i j|) * (∑ i, |n i - m i|) * 2 := by
              rw [Finset.sum_mul, Finset.sum_mul]

end CFT.ExternalNext
