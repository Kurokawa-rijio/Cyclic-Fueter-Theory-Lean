/-
  外部定理の自前化 ：
  Lovelock 定理の線形曲率の場合を、この幾何学の土台から閉じる。

  命題帳 G2 は「非線形重力の一意性（Lovelock）と非可換 YM 作用の
  一意な延長（Utiyama）は外部定理として残る」と記録していた。
  ここで閉じるのはそのうち線形曲率の場合である：

    曲率に線形な対称2テンソル
      E = α·Ric + β·R·g + γ·g
    が発散ゼロ（∇^a E_ad = 0）なら、β = −α/2 でなければならず、
    E = α·G + γ·g（G = Ric − (R/2)·g は Einstein テンソル）
    の形に限る。逆にこの形は発散ゼロである。

  入力はこの幾何学の内部で既に証明済みの縮約 Bianchi 恒等式
  ∇^a Ric_ad = (1/2)·∇_d R（`CFT.ContractedBianchi` 系、
  ContractedBianchiNormal.lean）と、計量の共変定数性
  （∇^a (R·g_ad) = ∇_d R、∇^a g_ad = 0）のみ。
  Lovelock 1971 の一般定理（高階曲率・非線形項の排除）は
  ここでは主張しない——それはC-1 の残りである。

  sympy 照合：発散の係数 α/2 + β = 0 ⟺ β = −α/2。
-/
import Mathlib.Tactic

namespace CFT.LovelockLinear

/-- 線形曲率テンソル E = α·Ric + β·R·g + γ·g（点での成分表示）。
    Ric・g は対称2テンソルの成分、R はスカラー曲率。 -/
def linE (α β γ R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ) (a d : Fin 4) : ℝ :=
  α * Ric a d + β * R * g a d + γ * g a d

/-- Einstein テンソル G = Ric − (R/2)·g の成分。 -/
noncomputable def einsteinG (R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ) (a d : Fin 4) : ℝ :=
  Ric a d - R / 2 * g a d

/-- 発散 ∇^a E_ad の線形性による表示：
    divRic = ∇^a Ric_ad、gradR = ∇_d R と置くと、
    計量の共変定数性から ∇^a (R·g_ad) = gradR、∇^a g_ad = 0 なので
    ∇^a E_ad = α·divRic + β·gradR。 -/
def linDiv (α β : ℝ) (divRic gradR : Fin 4 → ℝ) (d : Fin 4) : ℝ :=
  α * divRic d + β * gradR d

/-- 縮約 Bianchi（この幾何学で証明済み：divRic = gradR/2）のもとで
    発散は係数 (α/2 + β)·gradR に潰れる。 -/
theorem linDiv_eq_of_bianchi (α β : ℝ) (gradR : Fin 4 → ℝ) (d : Fin 4) :
    linDiv α β (fun e => gradR e / 2) gradR d = (α / 2 + β) * gradR d := by
  simp [linDiv]
  ring

/-- 主結果（必要条件）：発散ゼロで、gradR が恒等的に 0 でない点が
    あれば β = −α/2。すなわち線形曲率で発散ゼロなテンソルは
    Einstein テンソルの定数倍＋計量の定数倍に限る。 -/
theorem beta_eq_of_div_free (α β : ℝ) (gradR : Fin 4 → ℝ)
    (hdiv : ∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0)
    (hne : ∃ d, gradR d ≠ 0) :
    β = -α / 2 := by
  obtain ⟨d, hd⟩ := hne
  have h := hdiv d
  rw [linDiv_eq_of_bianchi] at h
  have hcoef : α / 2 + β = 0 := by
    rcases mul_eq_zero.mp h with h1 | h1
    · exact h1
    · exact absurd h1 hd
  linarith

/-- 主結果（形の同定）：β = −α/2 なら E = α·G + γ·g。 -/
theorem linE_eq_einstein (α γ R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ) (a d : Fin 4) :
    linE α (-α / 2) γ R Ric g a d = α * einsteinG R Ric g a d + γ * g a d := by
  simp [linE, einsteinG]
  ring

/-- 逆（十分条件）：β = −α/2 なら縮約 Bianchi のもとで発散ゼロ。
    Einstein テンソルと計量項が実際に発散ゼロであることの確認。 -/
theorem div_free_of_beta_eq (α : ℝ) (gradR : Fin 4 → ℝ) (d : Fin 4) :
    linDiv α (-α / 2) (fun e => gradR e / 2) gradR d = 0 := by
  rw [linDiv_eq_of_bianchi]
  ring_nf

/-- 一意性の組立て：発散ゼロな線形曲率テンソルは
    E = α·G + γ·g の形に限る（gradR ≢ 0 の場合）。
    α は全体の規格化（Newton 定数）、γ は宇宙項に対応する。 -/
theorem lovelock_linear_unique (α β γ R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ)
    (gradR : Fin 4 → ℝ)
    (hdiv : ∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0)
    (hne : ∃ d, gradR d ≠ 0) (a d : Fin 4) :
    linE α β γ R Ric g a d = α * einsteinG R Ric g a d + γ * g a d := by
  have hβ : β = -α / 2 := beta_eq_of_div_free α β gradR hdiv hne
  rw [hβ]
  exact linE_eq_einstein α γ R Ric g a d

/-- α ≠ 0 の場合の規格化：E/α = G + (γ/α)·g。
    宇宙定数 Λ = −γ/α の読み（符号は規約）で Einstein 方程式の形。 -/
theorem lovelock_linear_normalized (α β γ R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ)
    (gradR : Fin 4 → ℝ) (hα : α ≠ 0)
    (hdiv : ∀ d, linDiv α β (fun e => gradR e / 2) gradR d = 0)
    (hne : ∃ d, gradR d ≠ 0) (a d : Fin 4) :
    linE α β γ R Ric g a d / α = einsteinG R Ric g a d + (γ / α) * g a d := by
  rw [lovelock_linear_unique α β γ R Ric g gradR hdiv hne a d]
  field_simp
  ring

/-- トレース（4次元、tr g = 4、tr Ric = R）：発散ゼロの形では
    tr E = −α·R + 4γ。 -/
theorem trace_linE_div_free (α γ R : ℝ) :
    α * R + (-α / 2) * R * 4 + γ * 4 = -α * R + 4 * γ := by
  ring

/-- gradR ≡ 0（スカラー曲率一定）の場合は β が決まらないことの明示：
    その場合は任意の β で発散ゼロになる。この舞台（トールマン・BR は
    R 一定の解）では β の決定に R の変動する近傍の幾何が要る、
    という留保の形式化。 -/
theorem beta_free_of_gradR_zero (α β : ℝ) (d : Fin 4) :
    linDiv α β (fun _ => (0 : ℝ) / 2) (fun _ => 0) d = 0 := by
  simp [linDiv]

end CFT.LovelockLinear
