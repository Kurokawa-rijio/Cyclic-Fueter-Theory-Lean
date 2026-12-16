/-
  Euler・Pontryagin 係数の正準構造への反映の判定核。

  位相項が正準構造（運動量・シンプレクティック形式・拘束・
  内積・時間発展の位相）を変えるかどうかは、位相項が
  どのような形で作用に入るかで決まる。ここでは一次元の
  模型で三つの形を区別する。

  * 全微分型：ラグランジアンへの追加が α·F′(q)·q̇
    （F は配置のみの関数、時刻に明示的には依らない）の形を
    もつ場合。共役運動量は p ↦ p + α·F′(q) とずれ、
    Euler–Lagrange 式では α の項が相殺し、エネルギーと
    ハミルトニアンの値は変わらず、シンプレクティック形式は
    引き戻しで不変であり、拘束面は全単射に移る。すなわち
    正準構造は変わらず、変わるのは運動量の原点の取り方である。
  * セクター定数型：追加が固定した位相部門では定数
    α_E·χ + Θ_grav·τ の場合。同じ部門の作用の差は変わらず、
    量子論的な重みは絶対値 1 の位相因子として現れ、内積の
    ノルムは保たれる。エネルギーの固有値から決まる量
    （c₀ = β·E の形）はこの定数ではずれない。これに対して
    ハミルトニアンそのものへの定数の追加は別の入力であり、
    c₀ を β·k だけずらし、半周期の位相を変えうる。作用の
    定数とハミルトニアンの定数を同一視してはならない。
  * 破綻する形：境界関数が時刻に明示的に依存する場合
    （F(q, t) = t·q の模型）には Euler–Lagrange 式の相殺は
    成り立ってもエネルギーが −α·q だけずれる。速度に依存する
    追加 α·q̇² は運動量とエネルギーの両方を変える。したがって
    「古典方程式に効かない」ことだけから正準構造と c₀ が
    不変であることは従わず、全微分型であることと時刻に
    明示的に依らないことが本質的な入力である。

  二つの係数については、一次元模型の正準構造が見えるのは
  組合せ α_E·f + Θ_grav·h（f、h は各密度の境界関数）だけであり、
  f = h の場合には係数の組は正準構造からは分離できない。
  二つの配置方向で境界関数の行列式が零でなければ、二係数は
  運動量のずれから回復できる。

  留保：実際の位相密度がこの模型のどの形で作用に入るか
  （境界項の形、規格化、境界条件）は入力であり、ここでは
  導出しない。係数の値そのものは固定しない。
-/
import CFT.Quantum.EulerPontryaginSaddles

namespace CFT.QG23Canonical

open CFT.QG23EulerPontryagin

/-! ## 全微分型の追加と運動量のずれ -/

/-- 模型のラグランジアン (m/2)v² − V（V は配置における値）。 -/
noncomputable def lag (m V v : ℝ) : ℝ := m * v ^ 2 / 2 - V

/-- 全微分型の追加 α·f·v（f = F′(q)）を加えたラグランジアン。 -/
noncomputable def lagTopo (m V v α f : ℝ) : ℝ := lag m V v + α * f * v

/-- 全微分型の追加のもとでの共役運動量 m·v + α·f。 -/
def momTopo (m v α f : ℝ) : ℝ := m * v + α * f

/-- ずれた運動量で書いたハミルトニアン (P − αf)²/(2m) + V。 -/
noncomputable def hamTopo (m V P α f : ℝ) : ℝ := (P - α * f) ^ 2 / (2 * m) + V

theorem lagTopo_sub (m V v α f : ℝ) :
    lagTopo m V v α f - lag m V v = α * f * v := by
  simp [lagTopo]

theorem momTopo_sub (m v α f : ℝ) :
    momTopo m v α f - m * v = α * f := by
  simp [momTopo]

/-- エネルギー v·p − L は全微分型の追加で変わらない。 -/
theorem energy_unchanged (m V v α f : ℝ) :
    v * momTopo m v α f - lagTopo m V v α f = m * v ^ 2 / 2 + V := by
  simp only [momTopo, lagTopo, lag]; ring

/-- 運動量の上ではハミルトニアンは通常のエネルギーを与える。 -/
theorem hamTopo_at_mom {m : ℝ} (hm : m ≠ 0) (V v α f : ℝ) :
    hamTopo m V (momTopo m v α f) α f = m * v ^ 2 / 2 + V := by
  simp only [hamTopo, momTopo]
  field_simp
  ring

/-- ハミルトニアンは運動量のずれと係数の組で不変である：
    P を αf だけずらすことは α を入れることと等しい。 -/
theorem hamTopo_shift (m V P α f : ℝ) :
    hamTopo m V (P + α * f) α f = hamTopo m V P 0 f := by
  simp only [hamTopo, zero_mul, sub_zero, add_sub_cancel_right]

/-! ## Euler–Lagrange 式の相殺 -/

/-- Euler–Lagrange 式の値：d/dt(p) − ∂L/∂q。
    a は加速度、g = F′′(q)、V′ はポテンシャルの微分。 -/
def elTopo (m a α g v V' : ℝ) : ℝ :=
  (m * a + α * g * v) - (-V' + α * g * v)

/-- α の項は相殺し、方程式は通常の m·a + V′ になる。 -/
theorem elTopo_eq (m a α g v V' : ℝ) :
    elTopo m a α g v V' = m * a + V' := by
  simp only [elTopo]; ring

theorem elTopo_indep_alpha (m a α α' g v V' : ℝ) :
    elTopo m a α g v V' = elTopo m a α' g v V' := by
  rw [elTopo_eq, elTopo_eq]

theorem elTopo_eq_zero_iff (m a α g v V' : ℝ) :
    elTopo m a α g v V' = 0 ↔ m * a + V' = 0 := by
  rw [elTopo_eq]

/-! ## 運動量のずれは正準変換である -/

/-- 運動量のずれ (q, p) ↦ (q, p + α·F′(q))。 -/
def shift (α : ℝ) (F' : ℝ → ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (qp.1, qp.2 + α * F' qp.1)

theorem shift_zero (F' : ℝ → ℝ) (qp : ℝ × ℝ) :
    shift 0 F' qp = qp := by
  simp [shift]

theorem shift_add (α β : ℝ) (F' : ℝ → ℝ) (qp : ℝ × ℝ) :
    shift β F' (shift α F' qp) = shift (α + β) F' qp := by
  simp only [shift]
  congr 1
  ring

theorem shift_neg (α : ℝ) (F' : ℝ → ℝ) (qp : ℝ × ℝ) :
    shift (-α) F' (shift α F' qp) = qp := by
  rw [shift_add]
  simp [shift_zero]

theorem shift_bijective (α : ℝ) (F' : ℝ → ℝ) :
    Function.Bijective (shift α F') := by
  refine ⟨fun x y h => ?_, fun y => ⟨shift (-α) F' y, ?_⟩⟩
  · have := congrArg (shift (-α) F') h
    rwa [shift_neg, shift_neg] at this
  · rw [shift_add]
    simp [shift_zero]

/-- シンプレクティック形式の引き戻し：接ベクトルの運動量成分が
    dp ↦ dp + α·g·dq（g = F′′(q)）とずれても
    dq₁·dp₂ − dq₂·dp₁ は変わらない。 -/
theorem symplectic_pullback (α g dq₁ dp₁ dq₂ dp₂ : ℝ) :
    dq₁ * (dp₂ + α * g * dq₂) - dq₂ * (dp₁ + α * g * dq₁)
      = dq₁ * dp₂ - dq₂ * dp₁ := by
  ring

/-! ## 拘束面 -/

/-- ずれた運動量での拘束 H = 0 は、ずれを戻した運動量での
    通常の拘束と同値である。 -/
theorem constraint_iff (m V P α f : ℝ) :
    hamTopo m V P α f = 0 ↔ hamTopo m V (P - α * f) 0 f = 0 := by
  simp only [hamTopo, zero_mul, sub_zero]

/-- 拘束面が空でないことは係数 α によらない。 -/
theorem constraint_nonempty_iff (m V α f : ℝ) :
    (∃ P, hamTopo m V P α f = 0) ↔ (∃ P, hamTopo m V P 0 f = 0) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P - α * f, (constraint_iff m V P α f).mp hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨P + α * f, ?_⟩
    rw [hamTopo_shift]
    exact hP

/-! ## 二係数が正準構造に見える形 -/

/-- 二係数の全微分型の追加は組合せ α·f + Θ·h でのみ入る。 -/
theorem two_coeff_combo (m V v α Θ f h : ℝ) :
    lag m V v + α * f * v + Θ * h * v
      = lagTopo m V v 1 (α * f + Θ * h) := by
  simp only [lagTopo]; ring

/-- 境界関数が一致する（f = h = 1）場合、正準構造は
    (α, Θ) = (1, 0) と (0, 1) を区別できない。 -/
theorem canonical_not_separate :
    ∀ m V v : ℝ,
      lag m V v + 1 * 1 * v + 0 * 1 * v
        = lag m V v + 0 * 1 * v + 1 * 1 * v := by
  intro m V v; ring

/-- 二つの配置方向での運動量のずれ
    s₁ = αf₁ + Θh₁、s₂ = αf₂ + Θh₂ からは、行列式
    f₁h₂ − f₂h₁ が零でなければ二係数が回復できる。 -/
theorem recover_alpha {α Θ f₁ f₂ h₁ h₂ : ℝ}
    (hD : f₁ * h₂ - f₂ * h₁ ≠ 0) :
    ((α * f₁ + Θ * h₁) * h₂ - (α * f₂ + Θ * h₂) * h₁)
        / (f₁ * h₂ - f₂ * h₁) = α := by
  rw [div_eq_iff hD]
  ring

theorem recover_theta {α Θ f₁ f₂ h₁ h₂ : ℝ}
    (hD : f₁ * h₂ - f₂ * h₁ ≠ 0) :
    (f₁ * (α * f₂ + Θ * h₂) - f₂ * (α * f₁ + Θ * h₁))
        / (f₁ * h₂ - f₂ * h₁) = Θ := by
  rw [div_eq_iff hD]
  ring

/-! ## セクター定数とハミルトニアン定数の区別 -/

/-- 同じ位相部門の中では、作用への定数の追加は作用の差を
    変えない。 -/
theorem sector_const_diff (S₁ S₂ α Θ : ℝ) (χ τ : ℤ) :
    (S₁ + (α * χ + Θ * τ)) - (S₂ + (α * χ + Θ * τ)) = S₁ - S₂ := by
  ring

/-- 位相因子を掛けてもノルムは保たれる（内積は変わらない）。 -/
theorem norm_phase_mul (α Θ : ℝ) (χ τ : ℤ) (z : ℂ) :
    ‖topoWeight α Θ χ τ * z‖ = ‖z‖ := by
  rw [norm_mul]
  have h : ‖topoWeight α Θ χ τ‖ = 1 := by
    simp only [topoWeight]
    have hcast : ((α * χ + Θ * τ : ℝ) : ℂ) * Complex.I
        = ((α : ℂ) * χ + (Θ : ℂ) * τ) * Complex.I := by
      push_cast; ring
    rw [← hcast]
    exact Complex.abs_exp_ofReal_mul_I _
  rw [h, one_mul]

/-- c₀ = β·E の形の量。 -/
def c0Of (β E : ℝ) : ℝ := β * E

/-- ハミルトニアンへの定数 k の追加は c₀ を β·k だけずらす。
    作用へのセクター定数の追加とは別の入力である。 -/
theorem c0Of_ham_const (β E k : ℝ) :
    c0Of β (E + k) = c0Of β E + β * k := by
  simp only [c0Of]; ring

/-- c₀ が 1 ずれると半周期の位相 exp(−iπc₀) は符号を反転する。
    したがってハミルトニアン定数の読み違いは部門を変える。 -/
theorem half_period_phase_flip (c₀ : ℝ) :
    Complex.exp (-(Real.pi : ℂ) * (c₀ + 1) * Complex.I)
      = -Complex.exp (-(Real.pi : ℂ) * c₀ * Complex.I) := by
  have h : -(Real.pi : ℂ) * ((c₀ : ℂ) + 1) * Complex.I
      = (-(Real.pi : ℂ) * c₀ * Complex.I) + (-(Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, Complex.exp_add]
  have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [show (-(Real.pi : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hpi]; ring

/-! ## 破綻する形（反例） -/

/-- 境界関数が時刻に明示的に依存する模型 F(q, t) = t·q：
    追加は α·(q + t·v)、運動量は m·v + α·t で、
    Euler–Lagrange 式の相殺は成り立つ。 -/
theorem time_dep_el (m a α V' : ℝ) :
    (m * a + α) - (-V' + α) = m * a + V' := by
  ring

/-- しかしエネルギーは −α·q だけずれる。古典方程式の不変性
    だけではハミルトニアンと c₀ の不変性は従わない。 -/
theorem time_dep_energy (m V v α q t : ℝ) :
    v * (m * v + α * t) - (lag m V v + α * (q + t * v))
      = m * v ^ 2 / 2 + V - α * q := by
  simp only [lag]; ring

theorem time_dep_energy_ne {α q : ℝ} (hα : α ≠ 0) (hq : q ≠ 0)
    (m V v t : ℝ) :
    v * (m * v + α * t) - (lag m V v + α * (q + t * v))
      ≠ m * v ^ 2 / 2 + V := by
  rw [time_dep_energy]
  intro h
  have : α * q = 0 := by linarith
  exact mul_ne_zero hα hq this

/-- 速度に依存する追加 α·v² はエネルギーを α·v² だけ変える。
    全微分型でない追加は正準構造を変える。 -/
theorem vel_dep_energy (m V v α : ℝ) :
    v * (m * v + 2 * α * v) - (lag m V v + α * v ^ 2)
      = m * v ^ 2 / 2 + V + α * v ^ 2 := by
  simp only [lag]; ring

theorem vel_dep_energy_ne {α v : ℝ} (hα : α ≠ 0) (hv : v ≠ 0)
    (m V : ℝ) :
    v * (m * v + 2 * α * v) - (lag m V v + α * v ^ 2)
      ≠ m * v ^ 2 / 2 + V := by
  rw [vel_dep_energy]
  intro h
  have : α * v ^ 2 = 0 := by linarith
  exact mul_ne_zero hα (pow_ne_zero 2 hv) this

/-- 組立て：全微分型では方程式・エネルギー・シンプレクティック
    形式・拘束面が不変であり、セクター定数はノルムを保ち、
    時刻依存の境界関数はエネルギーをずらす。係数の値そのものは
    固定しない。 -/
theorem canonical_assembly (m V v α f : ℝ) :
    (∀ a g V', elTopo m a α g v V' = m * a + V')
      ∧ v * momTopo m v α f - lagTopo m V v α f = m * v ^ 2 / 2 + V
      ∧ Function.Bijective (shift α (fun _ => f))
      ∧ (∀ z : ℂ, ‖topoWeight α 0 1 0 * z‖ = ‖z‖) := by
  exact ⟨fun a g V' => elTopo_eq m a α g v V',
    energy_unchanged m V v α f,
    shift_bijective α (fun _ => f),
    fun z => norm_phase_mul α 0 1 0 z⟩

end CFT.QG23Canonical
