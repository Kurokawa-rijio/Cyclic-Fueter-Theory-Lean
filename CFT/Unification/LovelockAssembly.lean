/-
  Lovelock 型一意性の組立てと仮定の本質性。

  既存の部品は次のとおりである。
  - 線形曲率の場合：E = α·Ric + β·R·g + γ·g が発散ゼロなら
    β = −α/2 で E = α·G + γ·g（`CFT.LovelockLinear`、
    縮約 Bianchi を入力とする）。
  - 4次元で5指標の反対称化が消える組合せ論的核
    （`CFT.ExternalThird.alternating_five_slots_vanish`）。
  - 2次不変量の係数分類：発散ゼロの2条件 b = −4a、c = a のもとで
    係数は Gauss–Bonnet 比 (1,−4,1) のスカラー倍
    （`CFT.ExternalFifth.gb_classification`）。
  - スカラー量としての組立て E = αG + γg + δH、H = 0 ⟹ E = αG + γg
    （`CFT.ExternalSixth.lovelock_assembly`）。

  ここではこれらをテンソル成分のレベルで一つの定理に組み立てる：
  2次曲率項 δ·H（H は5指標の反対称化で表される Gauss–Bonnet 型
  変分テンソル）を含む
    E = α·Ric + β·R·g + γ·g + δ·H
  が発散ゼロで、スカラー曲率の勾配が恒等的に消えなければ、
  β = −α/2 かつ E = α·G + γ·g であり、δ は方程式に現れない。
  あわせて各仮定の本質性を反例で示す：
  - 発散ゼロを落とすと β は決まらず、γ の同定は R に依存する
    ずれを受ける（形だけなら γ の読み替えで吸収できるため、
    本質性は「定数の宇宙項としての同定」にある）。
  - 次元が5以上では5指標の反対称化は消えず、Gauss–Bonnet 型の
    項が方程式に残る（行列式模型で明示）。次元4以下では消える。
    すなわち閾値はちょうど次元4と5の間にある。
  - 対称性を落とすと反対称部分が残り、Lovelock 形にはならない。
    対称部分については組立てがそのまま成り立つ。
  - grad R ≡ 0 の場合は β が決まらない（既存の留保の再確認）。
  - 2次分類の2条件はどちらも本質的で、一方を落とすと
    Gauss–Bonnet 比でない係数が残る。

  主張しないこと：一般の Lovelock 定理そのもの。すなわち
  「計量とその2階までの微分から作られる対称・発散ゼロな
  テンソルはこの形に限る」という分類のうち、ここで閉じるのは
  線形項＋Gauss–Bonnet 型2次項という明示した族の中での組立てと
  仮定の本質性までである。任意の非線形・高階微分項がこの族に
  入ること、2次不変量の発散条件 b = −4a、c = a を曲率恒等式から
  導くこと、連続体の変分計算そのものは残る。高階 Lovelock 項
  （k ≥ 2）については指標数の勘定（2k+1 指標の反対称化が
  4次元で消える）までを示す。
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CFT.Unification.LovelockLinearCurvature

namespace CFT.LovelockAssembly

open CFT.LovelockLinear

/-! ## 反対称化の一般論：指標数が次元を超えれば消える -/

/-- スロット i と j の値を入れ替えた値付け。 -/
def swapSlots {m n : ℕ} (v : Fin m → Fin n) (i j : Fin m) : Fin m → Fin n :=
  Function.update (Function.update v i (v j)) j (v i)

/-- 反対称テンソル：異なるスロットの交換で符号が変わる。 -/
def IsAlternating {m n : ℕ} (T : (Fin m → Fin n) → ℝ) : Prop :=
  ∀ (v : Fin m → Fin n) (i j : Fin m), i ≠ j → T (swapSlots v i j) = -T v

/-- 値付けに重複があれば反対称テンソルは消える。 -/
theorem alternating_eq_zero_of_repeat {m n : ℕ}
    (T : (Fin m → Fin n) → ℝ) (hT : IsAlternating T)
    (v : Fin m → Fin n) {i j : Fin m} (hij : i ≠ j) (hval : v i = v j) :
    T v = 0 := by
  have hfix : swapSlots v i j = v := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [swapSlots, hval]
    · by_cases hk2 : k = i
      · subst hk2; simp [swapSlots, Function.update, hij, hval]
      · simp [swapSlots, Function.update, hk, hk2]
  have h := hT v i j hij
  rw [hfix] at h
  linarith

/-- 指標数 m が次元 n を超えれば、反対称テンソルは恒等的に消える。
    5指標・4次元の場合の一般化であり、鳩の巣原理が核である。 -/
theorem alternating_eq_zero_of_lt {m n : ℕ} (h : n < m)
    (T : (Fin m → Fin n) → ℝ) (hT : IsAlternating T)
    (v : Fin m → Fin n) : T v = 0 := by
  obtain ⟨i, j, hij, hval⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt v (by simp; omega)
  exact alternating_eq_zero_of_repeat T hT v hij hval

/-- Gauss–Bonnet 型（5指標）の反対称化は次元4以下で消える。 -/
theorem gauss_bonnet_vanish_dim_le_four {n : ℕ} (hn : n ≤ 4)
    (T : (Fin 5 → Fin n) → ℝ) (hT : IsAlternating T)
    (v : Fin 5 → Fin n) : T v = 0 :=
  alternating_eq_zero_of_lt (by omega) T hT v

/-- 高階 Lovelock 項（k ≥ 2）は 2k+1 ≥ 5 指標の反対称化を含むため、
    4次元では消える。残りうるのは k = 0（計量項）と k = 1
    （Einstein テンソル）のみであることの指標数による勘定。 -/
theorem lovelock_higher_vanish {k : ℕ} (hk : 2 ≤ k)
    (T : (Fin (2 * k + 1) → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin (2 * k + 1) → Fin 4) : T v = 0 :=
  alternating_eq_zero_of_lt (by omega) T hT v

/-- 指標数の勘定の境界：2k+1 ≤ 4 であるのは k ≤ 1 の場合に限る。 -/
theorem lovelock_surviving_k {k : ℕ} : 2 * k + 1 ≤ 4 ↔ k ≤ 1 := by omega

/-! ## 2次項を含むテンソルと組立て -/

/-- 線形項＋Gauss–Bonnet 型2次項を含む場の方程式テンソル
    E = α·Ric + β·R·g + γ·g + δ·H の成分。 -/
def quadE (α β γ δ R : ℝ) (Ric g H : Fin 4 → Fin 4 → ℝ)
    (a d : Fin 4) : ℝ :=
  α * Ric a d + β * R * g a d + γ * g a d + δ * H a d

/-- H が5指標反対称化で表されるなら、4次元では H は消える。
    一般化クロネッカー・デルタ δ^{abcde}_{fghij} が4次元で
    恒等的に消えることの成分表示である。 -/
theorem gb_tensor_eq_zero_of_alternating
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4)) (a d : Fin 4) :
    T (v a d) = 0 :=
  alternating_eq_zero_of_lt (by norm_num) T hT (v a d)

/-- H = 0 なら2次項は落ちて線形曲率の場合に帰着する。 -/
theorem quadE_eq_linE_of_h_zero (α β γ δ R : ℝ)
    (Ric g H : Fin 4 → Fin 4 → ℝ) (hH : ∀ a d, H a d = 0) (a d : Fin 4) :
    quadE α β γ δ R Ric g H a d = linE α β γ R Ric g a d := by
  simp [quadE, linE, hH a d]

/-- 主組立て：明示した公理系のもとで E = α·G + γ·g。
    仮定は (i) E は線形項＋Gauss–Bonnet 型2次項の形、
    (ii) H は5指標反対称化で表される、(iii) 発散ゼロ
    （縮約 Bianchi のもとでの表示）、(iv) grad R が恒等的に
    消えない。結論は β = −α/2 と E = α·G + γ·g の両方であり、
    δ は結論に現れない。 -/
theorem lovelock_assembly_tensor (α β γ δ R : ℝ)
    (Ric g : Fin 4 → Fin 4 → ℝ)
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4))
    (gradR : Fin 4 → ℝ)
    (hdiv : ∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0)
    (hne : ∃ d, gradR d ≠ 0) (a d : Fin 4) :
    β = -α / 2 ∧
    quadE α β γ δ R Ric g (fun x y => T (v x y)) a d
      = α * einsteinG R Ric g a d + γ * g a d := by
  have hβ : β = -α / 2 := beta_eq_of_div_free α β gradR hdiv hne
  refine ⟨hβ, ?_⟩
  rw [quadE_eq_linE_of_h_zero α β γ δ R Ric g _
    (fun x y => gb_tensor_eq_zero_of_alternating T hT v x y) a d]
  exact lovelock_linear_unique α β γ R Ric g gradR hdiv hne a d

/-- 4次元では Gauss–Bonnet 係数 δ は方程式から同定できない：
    E は δ によらない。作用に2次項を加えても古典方程式は
    変わらないことの成分表示である。 -/
theorem delta_unidentifiable_dim_four (α β γ δ δ' R : ℝ)
    (Ric g : Fin 4 → Fin 4 → ℝ)
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4)) (a d : Fin 4) :
    quadE α β γ δ R Ric g (fun x y => T (v x y)) a d
      = quadE α β γ δ' R Ric g (fun x y => T (v x y)) a d := by
  have hH : T (v a d) = 0 := gb_tensor_eq_zero_of_alternating T hT v a d
  simp [quadE, hH]

/-- 十分性：β = −α/2 なら、任意の δ に対して E = α·G + γ·g で
    あり、その発散は縮約 Bianchi のもとで消える。 -/
theorem lovelock_form_sufficient (α γ δ R : ℝ)
    (Ric g : Fin 4 → Fin 4 → ℝ)
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4))
    (gradR : Fin 4 → ℝ) (a d : Fin 4) :
    quadE α (-α / 2) γ δ R Ric g (fun x y => T (v x y)) a d
        = α * einsteinG R Ric g a d + γ * g a d ∧
      ∀ e, linDiv α (-α / 2) (fun x => gradR x / 2) gradR e = 0 := by
  constructor
  · rw [quadE_eq_linE_of_h_zero α (-α / 2) γ δ R Ric g _
      (fun x y => gb_tensor_eq_zero_of_alternating T hT v x y) a d]
    exact linE_eq_einstein α γ R Ric g a d
  · intro e
    exact div_free_of_beta_eq α gradR e

/-- 規格化：α ≠ 0 なら E/α = G + (γ/α)·g。宇宙項の係数は
    γ/α として同定される（符号は規約による）。 -/
theorem lovelock_assembly_normalized (α β γ δ R : ℝ) (hα : α ≠ 0)
    (Ric g : Fin 4 → Fin 4 → ℝ)
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4))
    (gradR : Fin 4 → ℝ)
    (hdiv : ∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0)
    (hne : ∃ d, gradR d ≠ 0) (a d : Fin 4) :
    quadE α β γ δ R Ric g (fun x y => T (v x y)) a d / α
      = einsteinG R Ric g a d + (γ / α) * g a d := by
  rw [(lovelock_assembly_tensor α β γ δ R Ric g T hT v gradR hdiv hne a d).2]
  field_simp
  ring

/-- 係数の一意性：G と g が2成分で線形独立なら、表示
    E = α·G + γ·g の係数 (α, γ) は一意である。 -/
theorem lovelock_coeff_unique (α γ α' γ' : ℝ)
    (G g : Fin 4 → Fin 4 → ℝ) (p q : Fin 4 × Fin 4)
    (hdet : G p.1 p.2 * g q.1 q.2 - G q.1 q.2 * g p.1 p.2 ≠ 0)
    (h : ∀ a d, α * G a d + γ * g a d = α' * G a d + γ' * g a d) :
    α = α' ∧ γ = γ' := by
  have hp := h p.1 p.2
  have hq := h q.1 q.2
  have hα : (α - α') * (G p.1 p.2 * g q.1 q.2 - G q.1 q.2 * g p.1 p.2) = 0 := by
    linear_combination g q.1 q.2 * hp - g p.1 p.2 * hq
  have hγ : (γ - γ') * (G p.1 p.2 * g q.1 q.2 - G q.1 q.2 * g p.1 p.2) = 0 := by
    linear_combination G p.1 p.2 * hq - G q.1 q.2 * hp
  have hα' : α - α' = 0 := (mul_eq_zero.mp hα).resolve_right hdet
  have hγ' : γ - γ' = 0 := (mul_eq_zero.mp hγ).resolve_right hdet
  constructor <;> linarith

/-- Einstein テンソルのトレースは −R（4次元、tr Ric = R、
    tr g = 4）。 -/
theorem trace_einstein (R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ)
    (htrRic : ∑ a, Ric a a = R) (htrg : ∑ a, g a a = 4) :
    ∑ a, einsteinG R Ric g a a = -R := by
  simp only [einsteinG]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htrRic, htrg]
  ring

/-- 組立てた形のトレース：tr E = −α·R + 4γ。 -/
theorem trace_assembly (α β γ δ R : ℝ)
    (Ric g : Fin 4 → Fin 4 → ℝ)
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4))
    (gradR : Fin 4 → ℝ)
    (hdiv : ∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0)
    (hne : ∃ d, gradR d ≠ 0)
    (htrRic : ∑ a, Ric a a = R) (htrg : ∑ a, g a a = 4) :
    ∑ a, quadE α β γ δ R Ric g (fun x y => T (v x y)) a a
      = -α * R + 4 * γ := by
  have hpt : ∀ a, quadE α β γ δ R Ric g (fun x y => T (v x y)) a a
      = α * einsteinG R Ric g a a + γ * g a a :=
    fun a => (lovelock_assembly_tensor α β γ δ R Ric g T hT v gradR
      hdiv hne a a).2
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    trace_einstein R Ric g htrRic htrg, htrg]
  ring

/-- 対称性：Ric・g・H が対称なら E も対称である。 -/
theorem quadE_symmetric (α β γ δ R : ℝ) (Ric g H : Fin 4 → Fin 4 → ℝ)
    (hRic : ∀ a d, Ric a d = Ric d a) (hg : ∀ a d, g a d = g d a)
    (hH : ∀ a d, H a d = H d a) (a d : Fin 4) :
    quadE α β γ δ R Ric g H a d = quadE α β γ δ R Ric g H d a := by
  simp only [quadE, hRic a d, hg a d, hH a d]

/-! ## 2次不変量の分類と条件の本質性 -/

/-- 発散ゼロの2条件のもとで、2次密度は Gauss–Bonnet 密度
    R² − 4·Ric² + Riem² の定数倍に限る。係数の分類自体は
    `CFT.ExternalFifth.gb_classification` であり、ここでは
    密度の形への接続を与える。2条件を曲率恒等式から導く段は
    残る。 -/
theorem gb_density_of_conditions {a b c R Ric2 Riem2 : ℝ}
    (h1 : b = -4 * a) (h2 : c = a) :
    a * R ^ 2 + b * Ric2 + c * Riem2
      = a * (R ^ 2 - 4 * Ric2 + Riem2) := by
  rw [h1, h2]
  ring

/-- 条件 c = a は本質的：b = −4a だけでは Gauss–Bonnet 比に
    ならない係数が残る。 -/
theorem gb_condition_c_essential :
    ∃ a b c : ℝ, b = -4 * a ∧
      ¬ ∃ t : ℝ, (a, b, c) = t • ((1, -4, 1) : ℝ × ℝ × ℝ) := by
  refine ⟨1, -4, 0, by norm_num, ?_⟩
  rintro ⟨t, ht⟩
  have h1 : (1 : ℝ) = t := by
    have := congrArg Prod.fst ht
    simpa using this
  have h3 : (0 : ℝ) = t := by
    have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) ht
    simpa using this
  rw [← h1] at h3
  norm_num at h3

/-- 条件 b = −4a は本質的：c = a だけでは Gauss–Bonnet 比に
    ならない係数が残る。 -/
theorem gb_condition_b_essential :
    ∃ a b c : ℝ, c = a ∧
      ¬ ∃ t : ℝ, (a, b, c) = t • ((1, -4, 1) : ℝ × ℝ × ℝ) := by
  refine ⟨1, 0, 1, rfl, ?_⟩
  rintro ⟨t, ht⟩
  have h1 : (1 : ℝ) = t := by
    have := congrArg Prod.fst ht
    simpa using this
  have h2 : (0 : ℝ) = -4 * t := by
    have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) ht
    simpa using this
  rw [← h1] at h2
  norm_num at h2

/-- 規格化 a = 1 のもとでは Gauss–Bonnet 比は (1,−4,1) そのもの
    であり、倍率は1に決まる。 -/
theorem gb_ratio_normalized {t : ℝ}
    (h : ((1 : ℝ), -4, 1) = t • ((1, -4, 1) : ℝ × ℝ × ℝ)) : t = 1 := by
  have h1 : (1 : ℝ) = t := by
    have := congrArg Prod.fst h
    simpa using this
  rw [h1]

/-! ## 仮定の本質性：発散ゼロと grad R ≠ 0 -/

/-- 発散ゼロは本質的：β ≠ −α/2 なら、R の異なる2点で同時に
    E = α·G + γ'·g（γ' は定数）をみたすことはできない。
    形だけなら γ' = γ + (β + α/2)·R と読み替えれば吸収できるが、
    その γ' は R に依存して定数でなくなる。すなわち発散ゼロが
    決めるのは宇宙項の定数としての同定である。成分模型は
    Ric = 0、g の対角成分1、γ = 0 の場合である。 -/
theorem div_free_essential {α β : ℝ} (hβ : β ≠ -α / 2) :
    ¬ ∃ γ' : ℝ, β * 0 = α * (-(0 : ℝ) / 2) + γ' ∧
      β * 1 = α * (-(1 : ℝ) / 2) + γ' := by
  rintro ⟨γ', h0, h1⟩
  simp at h0
  rw [← h0] at h1
  simp at h1
  exact hβ (by linarith)

/-- 読み替えの恒等式：発散ゼロなしでも形 E = α·G + γ'·g は
    γ' = γ + (β + α/2)·R として常に成り立つ。したがって
    Lovelock 形の「形」だけでは β は決まらず、発散ゼロと
    γ の定数性が本質である。 -/
theorem form_without_div_free (α β γ R : ℝ)
    (Ric g : Fin 4 → Fin 4 → ℝ) (a d : Fin 4) :
    linE α β γ R Ric g a d
      = α * einsteinG R Ric g a d + (γ + (β + α / 2) * R) * g a d := by
  simp [linE, einsteinG]
  ring

/-- grad R ≡ 0 では β は決まらない：異なる β、β' の両方が
    発散ゼロになる。スカラー曲率一定の解の上だけでは β の
    決定に R の変動する近傍の幾何が要る。 -/
theorem beta_undetermined_of_gradR_zero :
    ∃ β β' : ℝ, β ≠ β' ∧
      (∀ d, linDiv 1 β (fun _ => (0 : ℝ) / 2) (fun _ => 0) d = 0) ∧
      (∀ d, linDiv 1 β' (fun _ => (0 : ℝ) / 2) (fun _ => 0) d = 0) :=
  ⟨0, 1, by norm_num, fun d => beta_free_of_gradR_zero 1 0 d,
    fun d => beta_free_of_gradR_zero 1 1 d⟩

/-! ## 仮定の本質性：次元（5次元では Gauss–Bonnet 型項が残る） -/

/-- 5次元の反対称テンソルの行列式模型：
    T(v) = det(δ_{v i, j})。値付けが置換なら符号を与え、
    重複があれば消える。 -/
noncomputable def detAlt5 (v : Fin 5 → Fin 5) : ℝ :=
  Matrix.det (fun i j => if v i = j then (1 : ℝ) else 0)

/-- 行列式模型は反対称である：スロット交換は行の置換であり、
    行列式の符号が変わる。 -/
theorem detAlt5_alternating : IsAlternating detAlt5 := by
  intro v i j hij
  have hmat : (fun x y => if swapSlots v i j x = y then (1 : ℝ) else 0)
      = Matrix.submatrix (fun x y => if v x = y then (1 : ℝ) else 0)
          (Equiv.swap i j) id := by
    funext x y
    simp only [Matrix.submatrix, id_eq]
    congr 1
    by_cases hx : x = i
    · subst hx
      simp [swapSlots, Function.update, hij, Equiv.swap_apply_left]
    · by_cases hx2 : x = j
      · subst hx2
        simp [swapSlots, Function.update, hij, Equiv.swap_apply_right]
      · simp [swapSlots, Function.update, hx, hx2,
          Equiv.swap_apply_of_ne_of_ne hx hx2]
  unfold detAlt5
  rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

/-- 行列式模型は恒等値付けで1になる。5次元では5指標の
    反対称化は消えない。 -/
theorem detAlt5_id : detAlt5 (fun i => i) = 1 := by
  unfold detAlt5
  have hmat : (fun i j => if (fun x => x) i = j then (1 : ℝ) else 0)
      = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    funext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hmat, Matrix.det_one]

/-- 次元の閾値は鋭い：5指標反対称化は次元4以下で消え、
    次元5では消えない反対称テンソルが存在する。 -/
theorem dimension_threshold_sharp :
    (∀ (T : (Fin 5 → Fin 4) → ℝ), IsAlternating T →
      ∀ v, T v = 0) ∧
    ∃ T : (Fin 5 → Fin 5) → ℝ, IsAlternating T ∧ ∃ v, T v ≠ 0 :=
  ⟨fun T hT v => alternating_eq_zero_of_lt (by norm_num) T hT v,
    detAlt5, detAlt5_alternating, fun i => i, by rw [detAlt5_id]; norm_num⟩

/-- 5次元では Gauss–Bonnet 型項が方程式に残る：H a d =
    detAlt5（スロット0を a に置き換えた値付け）と置くと
    H 0 0 = 1、H 1 1 = 0 であり、定数 γ' による γ'·g
    （g は単位行列、G = 0 の場合）とは一致しない。 -/
theorem gb_survives_dim_five :
    let H : Fin 5 → Fin 5 → ℝ :=
      fun a _ => detAlt5 (Function.update (fun i => i) 0 a)
    H 0 0 = 1 ∧ H 1 1 = 0 ∧
      ¬ ∃ γ' : ℝ, ∀ a : Fin 5, H a a = γ' := by
  refine ⟨?_, ?_, ?_⟩
  · have h : Function.update (fun i : Fin 5 => i) 0 (0 : Fin 5)
        = (fun i => i) := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Function.update, hk]
    simp only []
    rw [h]
    exact detAlt5_id
  · have hrep : Function.update (fun i : Fin 5 => i) 0 (1 : Fin 5) 0
        = Function.update (fun i : Fin 5 => i) 0 (1 : Fin 5) 1 := by
      simp [Function.update]
    exact alternating_eq_zero_of_repeat detAlt5 detAlt5_alternating _
      (by decide) hrep
  · rintro ⟨γ', hγ'⟩
    have h0 := hγ' 0
    have h1 := hγ' 1
    dsimp only at h0 h1
    have h00 : detAlt5 (Function.update (fun i : Fin 5 => i) 0 (0 : Fin 5))
        = 1 := by
      have h : Function.update (fun i : Fin 5 => i) 0 (0 : Fin 5)
          = (fun i => i) := by
        funext k
        by_cases hk : k = 0
        · subst hk; simp
        · simp [Function.update, hk]
      rw [h]
      exact detAlt5_id
    have h11 : detAlt5 (Function.update (fun i : Fin 5 => i) 0 (1 : Fin 5))
        = 0 := by
      have hrep : Function.update (fun i : Fin 5 => i) 0 (1 : Fin 5) 0
          = Function.update (fun i : Fin 5 => i) 0 (1 : Fin 5) 1 := by
        simp [Function.update]
      exact alternating_eq_zero_of_repeat detAlt5 detAlt5_alternating _
        (by decide) hrep
    rw [h00] at h0
    rw [h11] at h1
    rw [← h0] at h1
    norm_num at h1

/-- 5次元では δ が同定できる（4次元との対照）：
    δ = 0 と δ = 1 で E の成分が異なる。 -/
theorem delta_identifiable_dim_five :
    (0 : ℝ) * detAlt5 (fun i => i) ≠ 1 * detAlt5 (fun i => i) := by
  rw [detAlt5_id]
  norm_num

/-! ## 仮定の本質性：対称性 -/

/-- 対称性を落とすと反対称部分が残る：反対称な A は
    γ'·g（g は単位行列）の形にならない。 -/
theorem symmetry_essential :
    ∃ A : Fin 4 → Fin 4 → ℝ,
      (∀ a d, A a d = -A d a) ∧
      ¬ ∃ γ' : ℝ, ∀ a d, A a d
          = γ' * (if a = d then (1 : ℝ) else 0) := by
  refine ⟨fun a d => if a = 0 ∧ d = 1 then 1
      else if a = 1 ∧ d = 0 then -1 else 0, ?_, ?_⟩
  · intro a d
    fin_cases a <;> fin_cases d <;> simp
  · rintro ⟨γ', hγ'⟩
    have h := hγ' 0 1
    simp at h

/-- 対称部分については組立てが成り立つ：E に反対称部分 A を
    加えても、対称化 (E + Eᵀ)/2 は Lovelock 形 α·G + γ·g に
    なる（Ric・g 対称、H = 0、β = −α/2 の場合）。 -/
theorem symmetric_part_assembly (α γ δ R : ℝ)
    (Ric g A : Fin 4 → Fin 4 → ℝ)
    (hRic : ∀ a d, Ric a d = Ric d a) (hg : ∀ a d, g a d = g d a)
    (hA : ∀ a d, A a d = -A d a) (a d : Fin 4) :
    ((quadE α (-α / 2) γ δ R Ric g (fun _ _ => 0) a d + A a d)
      + (quadE α (-α / 2) γ δ R Ric g (fun _ _ => 0) d a + A d a)) / 2
      = α * einsteinG R Ric g a d + γ * g a d := by
  have hsym : quadE α (-α / 2) γ δ R Ric g (fun _ _ => 0) d a
      = quadE α (-α / 2) γ δ R Ric g (fun _ _ => 0) a d :=
    (quadE_symmetric α (-α / 2) γ δ R Ric g (fun _ _ => 0)
      hRic hg (fun x y => rfl) d a)
  have hform : quadE α (-α / 2) γ δ R Ric g (fun _ _ => 0) a d
      = α * einsteinG R Ric g a d + γ * g a d := by
    rw [quadE_eq_linE_of_h_zero α (-α / 2) γ δ R Ric g _
      (fun x y => rfl) a d]
    exact linE_eq_einstein α γ R Ric g a d
  rw [hsym, hform, hA a d]
  ring

/-! ## 組立ての総括：公理系と結論の対応 -/

/-- 総括：明示した族（線形項＋Gauss–Bonnet 型2次項）の中で、
    発散ゼロ・grad R ≢ 0・4次元のもとでは (β, E) は
    (−α/2, α·G + γ·g) に限られ、δ は自由である。逆に
    β = −α/2 なら任意の δ でこの形になり発散ゼロである。
    すなわちこの族の中では Lovelock 形は発散ゼロと同値な
    特徴付けをもつ。 -/
theorem lovelock_assembly_iff (α β γ δ R : ℝ)
    (Ric g : Fin 4 → Fin 4 → ℝ)
    (T : (Fin 5 → Fin 4) → ℝ) (hT : IsAlternating T)
    (v : Fin 4 → Fin 4 → (Fin 5 → Fin 4))
    (gradR : Fin 4 → ℝ) (hne : ∃ d, gradR d ≠ 0) :
    (∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0) ↔
    β = -α / 2 ∧ ∀ a d,
      quadE α β γ δ R Ric g (fun x y => T (v x y)) a d
        = α * einsteinG R Ric g a d + γ * g a d := by
  constructor
  · intro hdiv
    refine ⟨beta_eq_of_div_free α β gradR hdiv hne, fun a d => ?_⟩
    exact (lovelock_assembly_tensor α β γ δ R Ric g T hT v gradR
      hdiv hne a d).2
  · rintro ⟨hβ, -⟩
    intro d
    rw [hβ]
    exact div_free_of_beta_eq α gradR d

end CFT.LovelockAssembly
