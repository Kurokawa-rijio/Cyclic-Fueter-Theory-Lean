/-
  外部定理依存の幾何学内閉鎖・次の一束。
  sympy＋診断は別途行い、
  ここでは厳密な代数・有限模型・判定基準のみを証明する。

  (1) B-16 調和次元の型載せ【訂正を含む】：
      前束までの記録「N=r²Δ は冪零」は誤りである。N(r²)=8r² で
      固有値 8 を持つため冪零ではない（本モジュールで反例を証明）。
      正しい道筋は有限級数 ansatz：Δx_j = c_j•y_j + y_{j+1}
      （x_j=r^{2j+2}Δ^jG、y_j=r^{2j}Δ^jG、
      c_j=(j+1)(4m-4j+8)≠0）の望遠鏡和で Δ の全射性を組み立てる。
      係数列の存在・望遠鏡和・階数退化次数の適用を形式化する。
  (2) C-16 Q4 測地線：正規直交 u,v に対する γ(t)=cos t•u+sin t•v は
      単位球面上にあり、⟪γ(s),γ(t)⟫=cos(t-s)（測地線の内積表示）。
  (3) B-17 位相和：α は位相 e^{iα} から mod 2π で決まる。
  (4) B-2 区間認定の判定基準：符号変化→根、二根の符号型、符号一定→
      根の不在、区間幅の誤差 bound。数値診断（α(Λ) 未決定のため
      Λ=0.26/0.27 の二根・不在は未了）は別ファイルに分離。
  (5) B-7 モード和規格化：d_k/k²=2(1-1/k²) の有限和と尾部 bound。
  (6) C-5 Pauli 排他（反対称双線形形式の対角消滅）、
      C-10/C-13/C-14/C-15 連続体格上げの核（尾部の消滅・一様誤差）。
  (7) C4-3 二次形式の連続性核、B-12 実条件判定（c²=-1 は実数不可、
      複素では c=±i）、C-1 高階 Lovelock の指標数（7指標は4次元で
      単射にならない）、B-10 指数の階数表示、
      B-8/B-9/C-12 存在理論への段（縮小写像の反復 bound と一意性）。
  θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。
-/
import Mathlib
import CFT.Quantum.FischerHarmonicDimension

namespace CFT.ExternalSeventh

open Finset

/-! ## (1) B-16 調和次元の型載せ（冪零性の訂正と有限級数） -/

/-- 固有ベクトルを持つ作用素は冪零でない（固有値 ≠ 0、ベクトル ≠ 0）。 -/
theorem not_nilpotent_of_eigen {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : Module.End ℝ V} {c : ℝ} {v : V} (hc : c ≠ 0) (hv : v ≠ 0)
    (h : N v = c • v) : ¬ IsNilpotent N := by
  rintro ⟨j, hj⟩
  have hpow : ∀ k : ℕ, (N ^ k) v = (c ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', LinearMap.mul_apply, ih, map_smul, h, smul_smul,
        pow_succ]
  have h1 := hpow j
  rw [hj] at h1
  rw [LinearMap.zero_apply] at h1
  exact hv ((smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero j hc))

/-- Δ(r²) = 8（4変数）。 -/
theorem euclLap_rSq : CFT.Q3.euclLap CFT.Fischer.rSq = 8 := by
  have h1 : CFT.Q3.euclLap (1 : MvPolynomial (Fin 4) ℝ) = 0 := by
    unfold CFT.Q3.euclLap
    simp
  have h2 : CFT.Q3.radial1 (1 : MvPolynomial (Fin 4) ℝ) = 0 := by
    unfold CFT.Q3.radial1
    simp
  have h := CFT.Fischer.lap_rSq_mul 1
  rw [mul_one, h1, h2] at h
  simpa using h

/-- r² ≠ 0（点 (1,0,0,0) での値が 1）。 -/
theorem rSq_ne_zero : CFT.Fischer.rSq ≠ 0 := by
  intro h
  have hev := congrArg
    (MvPolynomial.eval (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0)) h
  simp [CFT.Fischer.rSq] at hev

/-- Δ の線形写像版（型載せ）。 -/
noncomputable def euclLapLinear :
    Module.End ℝ (MvPolynomial (Fin 4) ℝ) where
  toFun := CFT.Q3.euclLap
  map_add' F G := by
    unfold CFT.Q3.euclLap
    simp [map_add, Finset.sum_add_distrib]
  map_smul' r F := by
    show CFT.Q3.euclLap (r • F) = r • CFT.Q3.euclLap F
    rw [MvPolynomial.smul_eq_C_mul, CFT.Q3.euclLap_C_mul, MvPolynomial.smul_eq_C_mul]

/-- N = r²Δ（型載せ）。 -/
noncomputable def rsqDelta : Module.End ℝ (MvPolynomial (Fin 4) ℝ) :=
  (LinearMap.mul ℝ (MvPolynomial (Fin 4) ℝ) CFT.Fischer.rSq) ∘ₗ euclLapLinear

/-- 【訂正】N = r²Δ は冪零ではない：N(r²) = 8•r²。
    前束までの「N は次数を下げるので冪零」という記録は誤りであり、
    正しい全射性の道筋は下の有限級数 ansatz である。 -/
theorem rsqDelta_apply_rSq : rsqDelta CFT.Fischer.rSq = (8 : ℝ) • CFT.Fischer.rSq := by
  show CFT.Fischer.rSq * CFT.Q3.euclLap CFT.Fischer.rSq
      = (8 : ℝ) • CFT.Fischer.rSq
  rw [euclLap_rSq, Algebra.smul_def, map_ofNat]
  ring

theorem rsqDelta_not_nilpotent : ¬ IsNilpotent rsqDelta :=
  not_nilpotent_of_eigen (by norm_num) rSq_ne_zero rsqDelta_apply_rSq

/-- Fischer 係数 c_j = (j+1)(4m-4j+8) は j ≤ m で正。 -/
theorem fischer_coeff_pos {m j : ℕ} (hj : j ≤ m) :
    0 < (j + 1 : ℝ) * (4 * m - 4 * j + 8) := by
  have h1 : (0 : ℝ) < j + 1 := by positivity
  have h2 : (0 : ℝ) < 4 * (m : ℝ) - 4 * j + 8 := by
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  exact mul_pos h1 h2

/-- 望遠鏡係数列の存在：c_j ≠ 0 なら a_0 c_0 = 1、
    a_{j+1} c_{j+1} = -a_j を満たす列がある。 -/
theorem exists_telescope_coeff {c : ℕ → ℝ} (hc : ∀ j, c j ≠ 0) :
    ∃ a : ℕ → ℝ, a 0 * c 0 = 1 ∧ ∀ j, a (j + 1) * c (j + 1) = -a j := by
  refine ⟨fun j => (-1) ^ j / ∏ i ∈ Finset.range (j + 1), c i, ?_, ?_⟩
  · simp [hc 0]
  · intro j
    show (-1) ^ (j + 1) / (∏ i ∈ Finset.range (j + 1 + 1), c i) * c (j + 1)
        = -((-1) ^ j / ∏ i ∈ Finset.range (j + 1), c i)
    rw [Finset.prod_range_succ]
    field_simp [hc, Finset.prod_ne_zero_iff]
    rw [pow_succ]
    ring

/-- 有限級数 ansatz の望遠鏡和：Δx_j = c_j•y_j + y_{j+1} と係数関係から
    Δ(Σ_{j<J+1} a_j•x_j) = y_0 + a_J•y_{J+1}。
    y_{J+1} = 0（Δ^{J+1}G = 0）なら右辺は y_0 = G で、全射性の組立てになる。 -/
theorem telescope_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Module.End ℝ V) {x y : ℕ → V} {a c : ℕ → ℝ}
    (hrel : ∀ j, D (x j) = c j • y j + y (j + 1))
    (ha0 : a 0 * c 0 = 1) (ha : ∀ j, a (j + 1) * c (j + 1) = -a j) :
    ∀ J : ℕ, D (∑ j ∈ Finset.range (J + 1), a j • x j)
      = y 0 + a J • y (J + 1) := by
  intro J
  induction J with
  | zero =>
    rw [Finset.sum_range_one, map_smul, hrel 0, smul_add, smul_smul, ha0,
      one_smul]
  | succ J ih =>
    rw [Finset.sum_range_succ, map_add, ih, map_smul, hrel (J + 1),
      smul_add, smul_smul, ha J]
    simp only [neg_smul, one_smul]
    abel

/-- 望遠鏡和の帰結：y_{J+1} = 0 なら有限級数が y_0 の原像を与える。 -/
theorem telescope_surjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Module.End ℝ V) {x y : ℕ → V} {a c : ℕ → ℝ}
    (hrel : ∀ j, D (x j) = c j • y j + y (j + 1))
    (ha0 : a 0 * c 0 = 1) (ha : ∀ j, a (j + 1) * c (j + 1) = -a j)
    {J : ℕ} (hy : y (J + 1) = 0) :
    ∃ F : V, D F = y 0 :=
  ⟨∑ j ∈ Finset.range (J + 1), a j • x j, by
    rw [telescope_sum D hrel ha0 ha J, hy, smul_zero, add_zero]⟩

/-- 階数・退化次数の適用：Δ 全射、dim V = C(k+3,3)、dim W = C(k+1,3)
    なら dim ker Δ = (k+1)²。これが dim H_k = (k+1)² の型載せ。 -/
theorem finrank_ker_eq_sq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (Δ : V →ₗ[ℝ] W) (hΔ : Function.Surjective Δ)
    {k : ℕ} (hV : Module.finrank ℝ V = (k + 3).choose 3)
    (hW : Module.finrank ℝ W = (k + 1).choose 3) :
    Module.finrank ℝ (LinearMap.ker Δ) = (k + 1) ^ 2 := by
  have hrange : Module.finrank ℝ (LinearMap.range Δ) = (k + 1).choose 3 := by
    rw [LinearMap.range_eq_top.mpr hΔ]
    simpa using hW
  have h := Δ.finrank_range_add_finrank_ker
  rw [hrange, hV] at h
  have harith := CFT.Fischer.choose_sub_eq_sq k
  omega

/-! ## (2) C-16 Q4 測地線の内積表示 -/

/-- 正規直交 u,v に対する大円 γ(t)=cos t•u+sin t•v の内積：
    ⟪γ(s),γ(t)⟫ = cos(t-s)。測地線距離 arccos|⟪·,·⟫| の表示の核。 -/
theorem geodesic_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E _ u v = 0) (s t : ℝ) :
    @inner ℝ E _ (Real.cos s • u + Real.sin s • v)
      (Real.cos t • u + Real.sin t • v) = Real.cos (t - s) := by
  have huu : @inner ℝ E _ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : @inner ℝ E _ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : @inner ℝ E _ v u = 0 := by
    rw [real_inner_comm]; exact huv
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    huu, hvv, huv, hvu, Real.cos_sub]

/-- 大円は単位球面上にある。 -/
theorem geodesic_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E _ u v = 0) (t : ℝ) :
    ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
  have h := geodesic_inner hu hv huv t t
  rw [sub_self, Real.cos_zero] at h
  have h2 : ‖Real.cos t • u + Real.sin t • v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; exact h
  nlinarith [norm_nonneg (Real.cos t • u + Real.sin t • v)]

/-! ## (3) B-17 位相和：α の同定 -/

/-- α は位相 e^{iα} から mod 2π で決まる（α セクターの同定）。 -/
theorem alpha_determined_mod {α β : ℝ}
    (h : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I)) :
    ∃ n : ℤ, α = β + n * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp at him
  linarith [him]

/-- 位相倍はノルムを保つ（L² 接続のユニタリ性の核）。 -/
theorem phase_mul_norm (α : ℝ) (z : ℂ) :
    ‖Complex.exp (α * Complex.I) * z‖ = ‖z‖ := by
  rw [norm_mul]
  simp [Complex.norm_exp_ofReal_mul_I]

/-! ## (4) B-2 区間認定の判定基準 -/

/-- 符号変化は根を与える（区間認定の基本段）。 -/
theorem root_of_sign_change {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ x ∈ Set.Icc a b, f x = 0 := by
  have h := intermediate_value_Icc hab hf
  exact h ⟨ha, hb⟩

/-- 二根の符号型：f(a)<0、f(b)>0、f(c)<0 なら (a,b) と (b,c) に
    異なる根がある（合流手前の二根の認定型）。 -/
theorem two_roots_of_sign_pattern {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (hf : ContinuousOn f (Set.Icc a c))
    (ha : f a < 0) (hb : 0 < f b) (hc : f c < 0) :
    ∃ x y : ℝ, a < x ∧ x < b ∧ b < y ∧ y < c ∧ f x = 0 ∧ f y = 0 := by
  obtain ⟨x, hx, hfx⟩ := root_of_sign_change hab.le
    (hf.mono (Set.Icc_subset_Icc le_rfl hbc.le)) ha.le hb.le
  obtain ⟨y, hy, hfy⟩ := root_of_sign_change (f := fun x => -f x) hbc.le
    ((hf.mono (Set.Icc_subset_Icc hab.le le_rfl)).neg)
    (by simpa using hb.le) (by simpa using hc.le)
  simp only [neg_eq_zero] at hfy
  refine ⟨x, y, ?_, ?_, ?_, ?_, hfx, hfy⟩
  · rcases hx with ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [hfx] at ha; exact absurd ha (lt_irrefl 0)
    · exact hlt
  · rcases hx with ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rw [hfx] at hb; exact absurd hb (lt_irrefl 0)
    · exact hlt
  · rcases hy with ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [hfy] at hb; exact absurd hb (lt_irrefl 0)
    · exact hlt
  · rcases hy with ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rw [hfy] at hc; exact absurd hc (lt_irrefl 0)
    · exact hlt

/-- 符号一定なら根はない（合流後の不在の認定型）。 -/
theorem no_root_of_pos {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Set.Icc a b, 0 < f x) :
    ∀ x ∈ Set.Icc a b, f x ≠ 0 :=
  fun x hx hfx => absurd hfx (ne_of_gt (h x hx))

/-- 区間内の根の中点近似の誤差は区間幅の半分以下。 -/
theorem root_midpoint_error {x a b : ℝ} (hx : x ∈ Set.Icc a b) :
    |x - (a + b) / 2| ≤ (b - a) / 2 := by
  rcases hx with ⟨h1, h2⟩
  rw [abs_le]
  constructor <;> linarith

/-! ## (5) B-7 モード和規格化の直接計算 -/

/-- d_k/k² の有限和：Σ_{k=2}^{M+1} 2(1-1/k²) = 2M - 2Σ 1/k²。
    規格化の直接計算の核。 -/
theorem mode_sum_normalization (M : ℕ) :
    ∑ k ∈ Finset.range M, 2 * (1 - 1 / (k + 2 : ℝ) ^ 2)
      = 2 * (M : ℝ) - 2 * ∑ k ∈ Finset.range M, 1 / (k + 2 : ℝ) ^ 2 := by
  have hterm : ∀ k : ℕ, 2 * (1 - 1 / (k + 2 : ℝ) ^ 2)
      = 2 - 2 * (1 / (k + 2 : ℝ) ^ 2) := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- 望遠鏡和：Σ_{k<M} (1/(k+1)-1/(k+2)) = 1 - 1/(M+1)。 -/
theorem telescope_recip (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ))
      = 1 - 1 / (M + 1 : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

/-- 尾部 bound：Σ_{k<M} 1/(k+2)² ≤ 1（望遠鏡 1/(k+1)-1/(k+2) で押さえる）。 -/
theorem mode_tail_bound (M : ℕ) :
    ∑ k ∈ Finset.range M, 1 / (k + 2 : ℝ) ^ 2 ≤ 1 := by
  have hle : ∑ k ∈ Finset.range M, 1 / (k + 2 : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) := by
    apply Finset.sum_le_sum
    intro k _
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  rw [telescope_recip] at hle
  have hpos : (0 : ℝ) < 1 / (M + 1 : ℝ) := by positivity
  linarith

/-! ## (6) C-5 Pauli 排他と連続体格上げの核 -/

/-- 反対称双線形形式は対角で消える（Pauli 排他の代数核）。 -/
theorem antisymm_diag_zero {V : Type*} [AddCommGroup V]
    (B : V → V → ℝ) (hB : ∀ x y, B x y = -B y x) (x : V) : B x x = 0 := by
  have h := hB x x
  linarith

/-- 可和な項は 0 に収束する（完備化・尾部消滅の核、C-13）。 -/
theorem summable_tendsto_zero {a : ℕ → ℝ} (ha : Summable a) :
    Filter.Tendsto a Filter.atTop (nhds 0) :=
  ha.tendsto_atTop_zero

/-- 一様誤差が 0 に行けば各点収束する（作用素極限・誤差評価の核、
    C-14・C-15）。 -/
theorem tendsto_of_uniform_error {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (h : ∀ n x, |f n x - g x| ≤ ε n) (x : ℝ) :
    Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x)) := by
  have h0 : Filter.Tendsto (fun n => f n x - g x) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n => by
      rw [Real.norm_eq_abs]; exact h n x) hε
  have h1 := h0.add_const (g x)
  simpa using h1

/-- 有限モード変分の尾部：可和な重みの部分和は Cauchy 列の核として
    収束する（C-10 連続体変分の段）。 -/
theorem partial_sum_tendsto {a : ℕ → ℝ} (ha : Summable a) :
    ∃ s : ℝ, Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, a k)
      Filter.atTop (nhds s) :=
  ⟨∑' k, a k, ha.hasSum.tendsto_sum_nat⟩

/-! ## (7) C4-3・B-12・C-1・B-10・存在理論への段 -/

/-- 二次形式の連続性核：|a²-b²| ≤ (|a|+|b|)|a-b|（Gleason で
    二次形式表示が得られれば連続性は従う段）。 -/
theorem sq_sub_bound (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  have h : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add a b) (abs_nonneg _)

/-- 実条件判定：c² = -1 を満たす実数 c はない。
    射影要求（c²=-1）と実 γ は両立しない（B-12・QG22 判定材料）。 -/
theorem no_real_sq_eq_neg_one (c : ℝ) : c ^ 2 ≠ -1 := by
  intro h
  have := sq_nonneg c
  linarith

/-- 複素では c² = -1 ⟺ c = i または c = -i。 -/
theorem complex_sq_eq_neg_one {c : ℂ} (h : c ^ 2 = -1) :
    c = Complex.I ∨ c = -Complex.I := by
  have h2 : (c - Complex.I) * (c + Complex.I) = 0 := by
    have : (c - Complex.I) * (c + Complex.I) = c ^ 2 + 1 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -hI
    rw [this, h]; norm_num
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact sub_eq_zero.mp h3
  · right; exact eq_neg_of_add_eq_zero_left h3

/-- 高階 Lovelock の指標数：7 指標から 4 次元への写像は単射でない
    （3 次 Lovelock 項の反対称化が 4 次元で消える組合せ論的核）。 -/
theorem seven_indices_not_injective (f : Fin 7 → Fin 4) :
    ¬ Function.Injective f := by
  intro hf
  have h := Fintype.card_le_of_injective f hf
  simp at h

/-- 指数の階数表示：dim ker Δ - (dim W - dim range Δ)
    = dim V - dim W（指数定理の引用なしに階数から出る段、B-10）。 -/
theorem index_eq_finrank_sub {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (Δ : V →ₗ[ℝ] W) :
    (Module.finrank ℝ (LinearMap.ker Δ) : ℤ)
        - (Module.finrank ℝ W - Module.finrank ℝ (LinearMap.range Δ))
      = Module.finrank ℝ V - Module.finrank ℝ W := by
  have h := Δ.finrank_range_add_finrank_ker
  have hle : Module.finrank ℝ (LinearMap.range Δ) ≤ Module.finrank ℝ W :=
    Submodule.finrank_le _
  omega

/-- 縮小写像の反復 bound（存在理論への段、B-8/B-9/C-12）：
    Lipschitz 定数 q の写像の反復は距離を q^n 倍以下に縮める。 -/
theorem contraction_iterate_bound {f : ℝ → ℝ} {q : ℝ}
    (hq : ∀ x y, |f x - f y| ≤ q * |x - y|) (hq0 : 0 ≤ q) :
    ∀ (n : ℕ) (x y : ℝ), |f^[n] x - f^[n] y| ≤ q ^ n * |x - y| := by
  intro n
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply]
    calc |f (f^[n] x) - f (f^[n] y)|
        ≤ q * |f^[n] x - f^[n] y| := hq _ _
      _ ≤ q * (q ^ n * |x - y|) :=
          mul_le_mul_of_nonneg_left (ih x y) hq0
      _ = q ^ (n + 1) * |x - y| := by ring

/-- 縮小写像の不動点は高々一つ（存在理論の一意性の段）。 -/
theorem contraction_fixed_unique {f : ℝ → ℝ} {q : ℝ} (hq1 : q < 1)
    (hq : ∀ x y, |f x - f y| ≤ q * |x - y|)
    {x y : ℝ} (hx : f x = x) (hy : f y = y) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h := hq x y
  rw [hx, hy] at h
  nlinarith [h, hpos, hq1]

end CFT.ExternalSeventh
