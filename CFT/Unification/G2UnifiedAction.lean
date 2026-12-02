/-
  G2: 重力＋ヤン＝ミルズ＋ディラックを一つの作用にまとめ、一意性を示す（命題帳 G2、2026-11-24）

  物理の入力（足場の棚卸し）:
  * 重力: `CFT.CartanEinstein`（Cartan–Palatini 一階形式。第一変分
    V(k) = −8 Σ k_{aμ} G_{μa}、停留点 ⇔ 真空 Einstein 方程式、物質入りでは
    停留点 ⇔ 8 G_{μa} = T_{μa}）が「1 点での代数」の範囲で変分まで持つ。
  * ヤン＝ミルズ: `CFT.IXYM`（YangMillsVariation）が
    L_YM = −¼ Σ F^aF^a + Σ J·A の第一変分
    δL = Σ δA·(D_μF^{μν} + J) − 発散項 を等式で持ち、U(1) 射影で
    `CFT.Classical`（MaxwellFromAction）の EL 式に落ちることも示してある。
  * ディラック: `CFT.FER`（FermionDiracSpectrum）は S³ 上のスペクトル
    （自由スペクトル、帽子での hedgehog ゼロモード等）を持つが、
    Dirac 作用そのものとその変分はツリーに無い。そこで本モジュールでは
    有限次元の代数模型（対称な Dirac 行列 Dm に対する二次形式
    ψ ↦ Σ ψ (Dm ψ) − m Σ ψ²）を新しく置き、その変分と停留条件
    （⇔ Dm ψ = m ψ、Dirac 型固有値方程式）を証明する。連続体の
    Dirac 作用の変分そのものではない、という限定を明記する。
  * 一意性の足場: `CFT.S1`（ActionFromAxioms）が Maxwell 記号の一意性
    （ゲージ不変 ⇔ a + b = 0）と Fierz–Pauli の一意性
    （線形化微分同相不変 ⇔ (c₁,c₂,c₃,c₄) ∝ (1,−2,2,−1)）と
    θ 項が全微分であることを持ち、`CFT.Action`（ActionSpinConnection）が
    Λ = 0（帽子と首の貼り合わせ）と ℓ² = 4πG/g² を持つ。

  主結果:
  * 統合作用密度 `unifiedDensity`（三部門の線形結合）の定義と、
    独立な変分に対する「全体の第一変分 = 0 ⇔ 各部門の寄与 = 0」
    （`total_var_zero_iff`）。
  * 重力部門: 物質側を YM と Dirac の応力の和 T_YM + T_D とした
    停留条件 ⇔ 8 G_{μa} = T_YM,μa + T_D,μa（`grav_einstein_total_matter`）。
  * YM 部門: EL 式 ELYM = 0 のもとで δL_YM は境界（発散）項のみ
    （`ym_variation_of_eom`）、U(1) 射影は Maxwell の EL 式
    （`ym_u1_is_maxwell`）。
  * Dirac 部門（有限次元模型）: 二次展開 `dirac_expansion`、
    第一変分の HasDerivAt、停留 ⇔ Dm ψ = m ψ
    （`dirac_stationarity_iff`）。
  * 組立て: 重力＋Dirac の連立系の同値形 `unified_eom_iff`。
  * 一意性（届いた範囲）: Maxwell 部門と線形化重力部門はそれぞれ
    全体スケールを除いて一意（`uniqueness_package`,
    `maxwell_scale_freedom`, `fierz_pauli_scale_freedom`）、
    θ 項は方程式に効かない（`theta_does_not_affect_eom`）、
    Λ = 0 と結合の関係 ℓ² = 4πG/g²（`cosmological_constant_zero`,
    `coupling_relation`）。

  sympy による照合（2026-11-24）: 対称 2×2 Dirac 行列での二次展開の
  一次係数が 2·φ·(Dm ψ − m ψ) に一致すること、交差項の恒等式
  ψ·(Dm φ) = φ·(Dm ψ)（対称性を使用）が成り立つことを確認。

  正直な残り:
  * 一意性は「線形化・記号レベル＋部門ごとのスケール自由度」まで。
    非線形の重力の一意性（Lovelock 1971）と非可換ゲージ不変作用の
    一意な延長（Utiyama 1956）は足場でも外部定理として残っており、
    本モジュールでも主張しない。
  * Dirac 部門は有限次元代数模型。連続体の Dirac 作用
    ∫ ψ̄(iγ·D − m)ψ の変分（スピン接続との結合を含む）は未形式化。
  * 三部門の相互作用（YM 場中での Dirac 方程式、Dirac 源を持つ
    Einstein 方程式の整合性＝保存則との両立）は、応力の和を
    右辺に置く形までで、連立系としての変分の完全な組立ては残る。
  * 汎関数としての変分・部分積分・境界条件の処理は足場の範囲
    （1 点での代数／導分による等式）を超えない。
-/
import CFT.Unification.ActionFromAxioms
import CFT.Foundations.CartanEinstein
import CFT.Unification.YangMillsVariation
import CFT.Unification.ActionSpinConnection
import CFT.Quantum.FermionDiracSpectrum

namespace CFT.G2

open Finset

/-! ### 1. 統合作用密度と変分の分解 -/

/-- 統合作用密度: 重力・YM・Dirac の三部門の密度の線形結合
    （係数 α, β, γ が各部門の規格化＝結合定数に当たる） -/
def unifiedDensity (α β γ grav ym dirac : ℝ) : ℝ :=
  α * grav + β * ym + γ * dirac

theorem unifiedDensity_zero (α β γ : ℝ) :
    unifiedDensity α β γ 0 0 0 = 0 := by
  simp [unifiedDensity]

/-- 部門ごとの和への分配（作用の加法性） -/
theorem unifiedDensity_add (α β γ g₁ g₂ y₁ y₂ d₁ d₂ : ℝ) :
    unifiedDensity α β γ (g₁ + g₂) (y₁ + y₂) (d₁ + d₂)
      = unifiedDensity α β γ g₁ y₁ d₁ + unifiedDensity α β γ g₂ y₂ d₂ := by
  simp only [unifiedDensity]
  ring

/-- 全体のスケールは三部門共通に効く -/
theorem unifiedDensity_scale (t α β γ grav ym dirac : ℝ) :
    unifiedDensity (t * α) (t * β) (t * γ) grav ym dirac
      = t * unifiedDensity α β γ grav ym dirac := by
  simp only [unifiedDensity]
  ring

/-- 独立な変分（重力・YM・Dirac の変分方向が独立）に対する
    第一変分の分解: 全体の停留 ⇔ 各部門の寄与が個別に 0。
    x, y, z は三部門の変分の任意のスケーリングを表す -/
theorem total_var_zero_iff (Vg Vym Vd : ℝ) :
    (∀ x y z : ℝ, x * Vg + y * Vym + z * Vd = 0) ↔ Vg = 0 ∧ Vym = 0 ∧ Vd = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h 1 0 0
      simpa using this
    · have := h 0 1 0
      simpa using this
    · have := h 0 0 1
      simpa using this
  · rintro ⟨h1, h2, h3⟩ x y z
    rw [h1, h2, h3]
    ring

/-! ### 2. 重力部門: 物質 = YM 応力 + Dirac 応力 -/

/-- 統合作用の重力部門の停留条件: 物質項として YM と Dirac の
    応力テンソルの和を入れた Cartan–Palatini 作用の停留点は
    8 G_{μa} = T_YM,μa + T_D,μa と同値
    （`CFT.CartanEinstein.einstein_with_matter` の T := T_YM + T_D への適用） -/
theorem grav_einstein_total_matter
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR1 : ∀ c d x y, R c d x y = -R d c x y)
    (hR2 : ∀ c d x y, R c d x y = -R c d y x)
    (Tym Td : Fin 4 → Fin 4 → ℝ) :
    (∀ k, CFT.CartanEinstein.V R k
        + ∑ μ, ∑ a, k a μ * (Tym μ a + Td μ a) = 0)
      ↔ ∀ μ a, 8 * CFT.CartanEinstein.Gt R μ a = Tym μ a + Td μ a :=
  CFT.CartanEinstein.einstein_with_matter R hR1 hR2 (fun μ a => Tym μ a + Td μ a)

/-! ### 3. YM 部門: 変分と U(1) 射影 -/

section YM

variable {S : Type*} [Field S] [CharZero S]
variable (D : Fin 4 → Derivation ℤ S S) (δ : Derivation ℤ S S)
variable (A J : Fin 3 → Fin 4 → S)

/-- YM の運動方程式 ELYM = 0 のもとでは、L_YM の第一変分は
    境界（発散）項のみになる（`CFT.IXYM.ym_first_variation` の系） -/
theorem ym_variation_of_eom
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hδ : ∀ μ x, δ (D μ x) = D μ (δ x))
    (hJ : ∀ a ν, δ (J a ν) = 0)
    (hEL : ∀ a ν, CFT.IXYM.ELYM D A J a ν = 0) :
    δ (CFT.IXYM.LagYM D A J)
      = -∑ μ, D μ (∑ a, ∑ ν, CFT.IXYM.Fau D A a μ ν * δ (A a ν)) := by
  rw [CFT.IXYM.ym_first_variation D δ A J hc hδ hJ]
  simp [hEL]

/-- U(1) ⊂ SU(2) への射影では YM の EL 式の a = 0 成分は
    Maxwell の EL 式になる（`CFT.IXYM.u1_projection` の再掲） -/
theorem ym_u1_is_maxwell (h1 : ∀ μ, A 1 μ = 0) (h2 : ∀ μ, A 2 μ = 0) (ν : Fin 4) :
    CFT.IXYM.ELYM D A J 0 ν = CFT.Classical.EL D (A 0) (J 0) ν :=
  CFT.IXYM.u1_projection D A J h1 h2 ν

end YM

/-! ### 4. Dirac 部門: 有限次元の代数模型（対称 Dirac 行列の二次形式） -/

section Dirac

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Dm : ι → ι → ℝ) (m : ℝ) (ψ φ : ι → ℝ)

/-- Dirac 作用（有限次元模型）: S(ψ) = Σᵢ ψᵢ (Dm ψ)ᵢ − m Σᵢ ψᵢ²。
    Dm が対称なら、これは ψ̄(Dm − m)ψ 型の二次形式の代数模型 -/
def diracAction : ℝ :=
  ∑ i, ψ i * (∑ j, Dm i j * ψ j) - m * ∑ i, ψ i * ψ i

/-- Dirac 作用の第一変分（方向 φ）、分配した形:
    2 ((Σᵢ φᵢ (Dm ψ)ᵢ) − m Σᵢ φᵢ ψᵢ) -/
def diracFirstVar : ℝ :=
  2 * ((∑ i, φ i * (∑ j, Dm i j * ψ j)) - m * ∑ i, φ i * ψ i)

/-- 第一変数の成分形: 2 Σᵢ φᵢ ((Dm ψ)ᵢ − m ψᵢ) -/
theorem diracFirstVar_eq :
    diracFirstVar Dm m ψ φ
      = 2 * ∑ i, φ i * ((∑ j, Dm i j * ψ j) - m * ψ i) := by
  have e : (∑ i, φ i * ((∑ j, Dm i j * ψ j) - m * ψ i))
      = (∑ i, φ i * ∑ j, Dm i j * ψ j) - m * ∑ i, φ i * ψ i := by
    calc (∑ i, φ i * ((∑ j, Dm i j * ψ j) - m * ψ i))
        = ∑ i, (φ i * ∑ j, Dm i j * ψ j - m * (φ i * ψ i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i, φ i * ∑ j, Dm i j * ψ j) - ∑ i, m * (φ i * ψ i) :=
          Finset.sum_sub_distrib
      _ = (∑ i, φ i * ∑ j, Dm i j * ψ j) - m * ∑ i, φ i * ψ i := by
          rw [Finset.mul_sum]
  simp only [diracFirstVar]
  rw [e]

/-- 交差項の恒等式: Dm が対称なら ψ·(Dm φ) = φ·(Dm ψ)（sympy 照合済み） -/
theorem dirac_cross (hsym : ∀ i j, Dm i j = Dm j i) :
    (∑ i, ψ i * ∑ j, Dm i j * φ j) = ∑ i, φ i * ∑ j, Dm i j * ψ j := by
  calc (∑ i, ψ i * ∑ j, Dm i j * φ j)
      = ∑ i, ∑ j, ψ i * (Dm i j * φ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, ψ i * (Dm i j * φ j) := Finset.sum_comm
    _ = ∑ j, ∑ i, φ j * (Dm j i * ψ i) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i j]
        ring
    _ = ∑ j, φ j * ∑ i, Dm j i * ψ i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

/-- 内側の和の分配: Dm(ψ + tφ) = Dm ψ + t Dm φ（成分ごと） -/
theorem dirac_inner_split (t : ℝ) (i : ι) :
    (∑ j, Dm i j * (ψ j + t * φ j))
      = (∑ j, Dm i j * ψ j) + t * (∑ j, Dm i j * φ j) := by
  calc (∑ j, Dm i j * (ψ j + t * φ j))
      = ∑ j, (Dm i j * ψ j + t * (Dm i j * φ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (∑ j, Dm i j * ψ j) + ∑ j, t * (Dm i j * φ j) := Finset.sum_add_distrib
    _ = (∑ j, Dm i j * ψ j) + t * (∑ j, Dm i j * φ j) := by
        rw [Finset.mul_sum]

/-- 二次展開: S(ψ + tφ) = S(ψ) + t·V(φ) + t²·S(φ)
    （CartanEinstein の `quad_expansion` と同じ形。sympy 照合済み） -/
theorem dirac_expansion (hsym : ∀ i j, Dm i j = Dm j i) (t : ℝ) :
    diracAction Dm m (fun i => ψ i + t * φ i)
      = diracAction Dm m ψ + t * diracFirstVar Dm m ψ φ
        + t ^ 2 * diracAction Dm m φ := by
  have h2 : ∀ (b : ℝ) (g : ι → ℝ), (∑ i, b * g i) = b * ∑ i, g i := by
    intro b g
    rw [Finset.mul_sum]
  have e1 : (∑ i, (ψ i + t * φ i) * ∑ j, Dm i j * (ψ j + t * φ j))
      = (∑ i, ψ i * ∑ j, Dm i j * ψ j)
        + t * ((∑ i, φ i * ∑ j, Dm i j * ψ j) + (∑ i, ψ i * ∑ j, Dm i j * φ j))
        + t ^ 2 * (∑ i, φ i * ∑ j, Dm i j * φ j) := by
    calc (∑ i, (ψ i + t * φ i) * ∑ j, Dm i j * (ψ j + t * φ j))
        = ∑ i, (ψ i * ∑ j, Dm i j * ψ j
            + (t * (φ i * ∑ j, Dm i j * ψ j) + t * (ψ i * ∑ j, Dm i j * φ j))
            + t ^ 2 * (φ i * ∑ j, Dm i j * φ j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dirac_inner_split Dm ψ φ t i]
          ring
      _ = (∑ i, ψ i * ∑ j, Dm i j * ψ j)
            + ((∑ i, t * (φ i * ∑ j, Dm i j * ψ j))
              + (∑ i, t * (ψ i * ∑ j, Dm i j * φ j)))
            + (∑ i, t ^ 2 * (φ i * ∑ j, Dm i j * φ j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i, ψ i * ∑ j, Dm i j * ψ j)
            + t * ((∑ i, φ i * ∑ j, Dm i j * ψ j) + (∑ i, ψ i * ∑ j, Dm i j * φ j))
            + t ^ 2 * (∑ i, φ i * ∑ j, Dm i j * φ j) := by
          rw [h2, h2, h2]
          ring
  have e2 : (∑ i, (ψ i + t * φ i) * (ψ i + t * φ i))
      = (∑ i, ψ i * ψ i) + t * (2 * ∑ i, φ i * ψ i)
        + t ^ 2 * (∑ i, φ i * φ i) := by
    calc (∑ i, (ψ i + t * φ i) * (ψ i + t * φ i))
        = ∑ i, (ψ i * ψ i + t * (2 * (φ i * ψ i)) + t ^ 2 * (φ i * φ i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i, ψ i * ψ i) + (∑ i, t * (2 * (φ i * ψ i)))
            + (∑ i, t ^ 2 * (φ i * φ i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i, ψ i * ψ i) + t * (2 * ∑ i, φ i * ψ i)
            + t ^ 2 * (∑ i, φ i * φ i) := by
          rw [h2, h2, h2]
  have hcross := dirac_cross Dm ψ φ hsym
  simp only [diracAction, diracFirstVar]
  rw [e1, e2, hcross]
  ring

/-- 第一変分は t = 0 での微分係数 -/
theorem dirac_first_variation_hasDerivAt (hsym : ∀ i j, Dm i j = Dm j i) :
    HasDerivAt (fun t => diracAction Dm m (fun i => ψ i + t * φ i))
      (diracFirstVar Dm m ψ φ) 0 := by
  have e : (fun t => diracAction Dm m (fun i => ψ i + t * φ i))
      = fun t => diracAction Dm m ψ + t * diracFirstVar Dm m ψ φ
        + t ^ 2 * diracAction Dm m φ :=
    funext (dirac_expansion Dm m ψ φ hsym)
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => t * diracFirstVar Dm m ψ φ)
      (1 * diracFirstVar Dm m ψ φ) 0 := (hasDerivAt_id 0).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * diracAction Dm m φ)
      ((↑2 * 0 ^ (2 - 1) * 1) * diracAction Dm m φ) 0 :=
    ((hasDerivAt_id 0).pow 2).mul_const _
  have h := ((hasDerivAt_const (0 : ℝ) (diracAction Dm m ψ)).add h1).add h2
  convert h using 1
  simp

/-- 単位方向を取り出す（CartanEinstein の `pick` と同じ型） -/
theorem dirac_pick (X : ι → ℝ) (i : ι) :
    (∑ j, (if j = i then (1 : ℝ) else 0) * X j) = X i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Dirac 部門の停留条件 ⇔ Dirac 型固有値方程式 Dm ψ = m ψ（成分ごと） -/
theorem dirac_stationarity_iff (hsym : ∀ i j, Dm i j = Dm j i) :
    (∀ φ, diracFirstVar Dm m ψ φ = 0)
      ↔ ∀ i, (∑ j, Dm i j * ψ j) - m * ψ i = 0 := by
  constructor
  · intro h i
    have hk := h (fun j => if j = i then (1 : ℝ) else 0)
    simp only [diracFirstVar_eq, dirac_pick] at hk
    linarith
  · intro h φ
    rw [diracFirstVar_eq]
    simp [h]

end Dirac

/-! ### 5. 組立て: 重力＋Dirac の連立系 -/

/-- 統合系の同値形:（重力部門の停留 ∧ Dirac 部門の停留）⇔
    （8 G = T_YM + T_D ∧ Dm ψ = m ψ）。
    YM 部門は `ym_variation_of_eom` が担う（EL 式を仮定した形）ため、
    ここには入れていない（レポートに明記） -/
theorem unified_eom_iff
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR1 : ∀ c d x y, R c d x y = -R d c x y)
    (hR2 : ∀ c d x y, R c d x y = -R c d y x)
    (Tym Td : Fin 4 → Fin 4 → ℝ)
    {ι : Type*} [Fintype ι] (Dm : ι → ι → ℝ) (md : ℝ) (ψ : ι → ℝ)
    (hsym : ∀ i j, Dm i j = Dm j i) :
    ((∀ k, CFT.CartanEinstein.V R k
        + ∑ μ, ∑ a, k a μ * (Tym μ a + Td μ a) = 0)
      ∧ (∀ φ, diracFirstVar Dm md ψ φ = 0))
    ↔ ((∀ μ a, 8 * CFT.CartanEinstein.Gt R μ a = Tym μ a + Td μ a)
      ∧ ∀ i, (∑ j, Dm i j * ψ j) - md * ψ i = 0) := by
  have hg := grav_einstein_total_matter R hR1 hR2 Tym Td
  haveI : DecidableEq ι := Classical.decEq ι
  have hd := dirac_stationarity_iff Dm md ψ hsym
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hg.mp h1, hd.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hg.mpr h1, hd.mpr h2⟩

/-! ### 6. 一意性（足場が支持する範囲） -/

/-- Maxwell 部門の記号のゲージ不変性（`CFT.S1.vecQ` の不変性そのもの） -/
def MaxwellSymbolInv (a b : ℝ) : Prop :=
  ∀ k ξ (t : ℝ), CFT.S1.vecQ a b k (fun i => ξ i + t * k i) = CFT.S1.vecQ a b k ξ

/-- 線形化重力（Fierz–Pauli）の微分同相不変性（`CFT.S1.tenQ` の不変性そのもの） -/
def FPInv (c : Fin 4 → ℝ) : Prop :=
  ∀ k ξ (h : Fin 4 → Fin 4 → ℝ), (∀ i j, h i j = h j i)
    → CFT.S1.tenQ c k (CFT.S1.gauge k ξ h) = CFT.S1.tenQ c k h

/-- Maxwell 部門の一意性: 不変 ⇔ a + b = 0（`CFT.S1.maxwell_symbol`） -/
theorem maxwell_unique (a b : ℝ) : MaxwellSymbolInv a b ↔ a + b = 0 :=
  CFT.S1.maxwell_symbol a b

/-- Fierz–Pauli の一意性: 不変 ⇔ (c₁, c₂, c₃, c₄) ∝ (1, −2, 2, −1)
    （`CFT.S1.fierz_pauli`） -/
theorem fierz_pauli_unique (c : Fin 4 → ℝ) :
    FPInv c ↔ (c 1 = -2 * c 0 ∧ c 2 = 2 * c 0 ∧ c 3 = -c 0) :=
  CFT.S1.fierz_pauli c

/-- 一意性の組立て: 両部門の不変性を課すと、係数は
    （部門ごとの全体スケールを除いて）一意に決まる -/
theorem uniqueness_package (a b : ℝ) (c : Fin 4 → ℝ) :
    (MaxwellSymbolInv a b ∧ FPInv c)
      ↔ (a + b = 0 ∧ c 1 = -2 * c 0 ∧ c 2 = 2 * c 0 ∧ c 3 = -c 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(maxwell_unique a b).mp h1, (fierz_pauli_unique c).mp h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(maxwell_unique a b).mpr h1, (fierz_pauli_unique c).mpr ⟨h2, h3, h4⟩⟩

/-- Maxwell 部門の残る自由度は全体スケールのみ:
    不変な (a, b) の定数倍も不変 -/
theorem maxwell_scale_freedom (a b t : ℝ) (h : MaxwellSymbolInv a b) :
    MaxwellSymbolInv (t * a) (t * b) := by
  have hab : a + b = 0 := (maxwell_unique a b).mp h
  exact (maxwell_unique (t * a) (t * b)).mpr (by rw [← mul_add, hab, mul_zero])

/-- Fierz–Pauli 部門の残る自由度は全体スケールのみ -/
theorem fierz_pauli_scale_freedom (c : Fin 4 → ℝ) (t : ℝ) (h : FPInv c) :
    FPInv (fun i => t * c i) := by
  obtain ⟨h1, h2, h3⟩ := (fierz_pauli_unique c).mp h
  exact (fierz_pauli_unique (fun i => t * c i)).mpr
    ⟨by show t * c 1 = -2 * (t * c 0); linear_combination t * h1,
     by show t * c 2 = 2 * (t * c 0); linear_combination t * h2,
     by show t * c 3 = -(t * c 0); linear_combination t * h3⟩

/-- θ 項は全微分: εFF は Chern–Simons 型の境界項の微分に等しく、
    運動方程式には効かない（`CFT.S1.theta_total_derivative` の再掲） -/
theorem theta_does_not_affect_eom {S : Type*} [CommRing S]
    (D : Fin 4 → Derivation ℤ S S)
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) (B : Fin 4 → S) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (CFT.S1.eps4 μ ν ρ σ : S)
        * CFT.S1.Fab D B μ ν * CFT.S1.Fab D B ρ σ
      = 4 * ∑ μ, D μ (∑ ν, ∑ ρ, ∑ σ, (CFT.S1.eps4 μ ν ρ σ : S) * B ν * D ρ (B σ)) :=
  CFT.S1.theta_total_derivative D hc B

/-- 宇宙定数は帽子と首の貼り合わせで 0 に決まる
    （`CFT.Action.lambda_zero` の再掲） -/
theorem cosmological_constant_zero (l k Λ : ℝ) (hl : l ≠ 0)
    (hcap : 6 / l ^ 2 = 3 * k / l ^ 4 + 2 * Λ)
    (hneck : 2 / l ^ 2 = k / l ^ 4 + 2 * Λ) :
    Λ = 0 ∧ k = 2 * l ^ 2 :=
  CFT.Action.lambda_zero l k Λ hl hcap hneck

/-- 結合の関係: ℓ² = 4πG/g² のもとで α·ℓ² = ℓ_P²
    （`CFT.Action.coupling_size` の再掲） -/
theorem coupling_relation (G g l lP α : ℝ) (hg : g ≠ 0)
    (hl : l ^ 2 = 4 * Real.pi * G / g ^ 2) (hP : lP ^ 2 = G)
    (hα : α = g ^ 2 / (4 * Real.pi)) :
    α * l ^ 2 = lP ^ 2 :=
  CFT.Action.coupling_size G g l lP α hg hl hP hα

/-! ### 7. Dirac スペクトルとの接続（帽子） -/

/-- 帽子の上では hedgehog（スピン・等スピン一重項）の Dirac 固有値は
    λ = 1/2（帽子＝スファレロン）でちょうど 0 になる
    （`CFT.FER.fer_hedgehog` と `fer_hedgehog_zero`）:
    統合作用の Dirac 部門が帽子の上でゼロモードを持つことの
    スペクトル側の対応物 -/
theorem cap_dirac_zero_mode :
    2 * (1 / 2 : ℝ) * (0 - 3 / 4 - 3 / 4) + 3 / 2 = 0
      ∧ (2 : ℝ) * (1 / 2) * (0 - 3 / 4 - 3 / 4) + 3 / 2
        = -(3 / 2) * (2 * (1 / 2 : ℝ) - 1) :=
  ⟨CFT.FER.fer_hedgehog_zero, CFT.FER.fer_hedgehog (1 / 2)⟩

end CFT.G2
