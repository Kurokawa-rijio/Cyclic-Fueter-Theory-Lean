/-
  球対称な共形 Killing ベクトル場と、そのゲージ代数。

  計量 `-dη² + dχ² + sin²χ (dθ² + sin²θ dφ²)` に対して、球対称な
  ベクトル場 `X = A ∂_η + B ∂_χ` の Lie 微分の成分は
  `(L_X g)_{ηη} = -2 A_η`、`(L_X g)_{χχ} = 2 B_χ`、
  `(L_X g)_{ηχ} = B_η - A_χ`、`(L_X g)_{θθ} = 2 sin χ cos χ · B`
  であり、`φφ` 成分は `θθ` 成分の `sin²θ` 倍である。
  このファイルでは、正則性の仮定のもとで、成分方程式
  `A_η = B_χ`、`B_η = A_χ`、`sin χ · A_η = cos χ · B` が
  `L_X g = 2φ g`（上の成分の形）と同値であることを示す。
  角方向の成分は `sin χ` の零点で弱くなるため、逆向きでは
  連続性により零点でも成分方程式が回復する。

  あわせて、三つの生成子の線形結合の交換子が、係数の空間上の
  括弧 `[x, y] = (-(x₁y₂ - x₂y₁), x₂y₀ - x₀y₂, x₀y₁ - x₁y₀)`
  （`[ξ₀, ξ₁] = ξ₂`、`[ξ₀, ξ₂] = -ξ₁`、`[ξ₁, ξ₂] = -ξ₀`）で
  与えられることと、この括弧に対する交代双線形形式はすべて
  コバウンダリーであること、すなわち中心拡大が分裂することを示す。

  ここで扱うのは球対称な部門だけである。球対称でない成分が
  残らないことと、局所的な拘束との接続は含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import CFT.Quantum.ConformalKillingClassification

open Real

namespace CFT.ConformalKilling

/-! ### 成分方程式と `L_X g = 2φ g` の同値 -/

/-- 球対称な共形 Killing ベクトル場の正則性：
成分方程式を述べるために必要な微分可能性と連続性 -/
structure CKRegularity (A B : ℝ → ℝ → ℝ) : Prop where
  diff_A_eta : ∀ χ, Differentiable ℝ fun η => A η χ
  diff_A_chi : ∀ η, Differentiable ℝ fun χ => A η χ
  diff_B_eta : ∀ χ, Differentiable ℝ fun η => B η χ
  diff_B_chi : ∀ η, Differentiable ℝ fun χ => B η χ
  diff_A_eta_eta : ∀ χ, Differentiable ℝ fun η => deriv (fun t => A t χ) η
  diff_A_eta_chi : ∀ η, Differentiable ℝ fun χ => deriv (fun t => A t χ) η
  cont_A_eta_chi : ∀ η, Continuous fun χ => deriv (fun t => deriv (fun s => A s t) η) χ

/-- `L_X g = 2φ g` の成分の形。左辺は対角計量に対する Lie 微分の成分
`(L_X g)_{ηη} = -2 A_η`、`(L_X g)_{χχ} = 2 B_χ`、
`(L_X g)_{ηχ} = B_η - A_χ`、`(L_X g)_{θθ} = 2 sin χ cos χ · B`、
右辺は `2φ` と計量の成分 `-1, 1, 0, sin²χ` の積である -/
def IsConformalKillingLie (φ A B : ℝ → ℝ → ℝ) : Prop :=
  ∀ η χ,
    -2 * deriv (fun t => A t χ) η = 2 * φ η χ * (-1)
      ∧ 2 * deriv (fun t => B η t) χ = 2 * φ η χ * 1
      ∧ deriv (fun t => B t χ) η - deriv (fun t => A η t) χ = 2 * φ η χ * 0
      ∧ 2 * sin χ * cos χ * B η χ = 2 * φ η χ * sin χ ^ 2

/-- 共形因子は `ηη` 成分から `φ = A_η` と決まる -/
theorem phi_eq_deriv_A_eta {φ A B : ℝ → ℝ → ℝ}
    (h : IsConformalKillingLie φ A B) (η χ : ℝ) :
    φ η χ = deriv (fun t => A t χ) η := by
  have hηη := (h η χ).1
  linarith

/-- `φφ` 成分は `θθ` 成分の `sin²θ` 倍であり、新しい条件を与えない -/
theorem phiPhi_of_thetaTheta {φ A B : ℝ → ℝ → ℝ}
    (h : IsConformalKillingLie φ A B) (η χ θ : ℝ) :
    sin θ ^ 2 * (2 * sin χ * cos χ * B η χ)
      = 2 * φ η χ * (sin χ * sin θ) ^ 2 := by
  have hθθ := (h η χ).2.2.2
  linear_combination sin θ ^ 2 * hθθ

/-- 成分方程式と `L_X g = 2φ g`（成分の形）の同値。
角方向の成分 `2 sin χ cos χ · B = 2φ sin²χ` は `sin χ = 0` の点で
成分方程式 `sin χ · A_η = cos χ · B` より弱いが、正則性（連続性）に
より零点でも回復する -/
theorem isCK_iff_regularity_and_exists_phi_lie {A B : ℝ → ℝ → ℝ} :
    IsSphericallySymmetricConformalKilling A B
      ↔ CKRegularity A B ∧ ∃ φ, IsConformalKillingLie φ A B := by
  constructor
  · intro h
    refine ⟨⟨h.diff_A_eta, h.diff_A_chi, h.diff_B_eta, h.diff_B_chi,
      h.diff_A_eta_eta, h.diff_A_eta_chi, h.cont_A_eta_chi⟩,
      fun η χ => deriv (fun t => A t χ) η, fun η χ => ⟨?_, ?_, ?_, ?_⟩⟩
    · ring
    · rw [← h.eq_eta_chi η χ]
      ring
    · rw [h.eq_chi_eta η χ]
      ring
    · linear_combination (-2 * sin χ) * h.eq_angular η χ
  · rintro ⟨hreg, φ, hφ⟩
    refine ⟨hreg.diff_A_eta, hreg.diff_A_chi, hreg.diff_B_eta, hreg.diff_B_chi,
      hreg.diff_A_eta_eta, hreg.diff_A_eta_chi, hreg.cont_A_eta_chi, ?_, ?_, ?_⟩
    · intro η χ
      have hχχ := (hφ η χ).2.1
      rw [phi_eq_deriv_A_eta hφ η χ] at hχχ
      linarith
    · intro η χ
      have hηχ := (hφ η χ).2.2.1
      linarith
    · intro η χ
      -- `f χ = sin χ · A_η - cos χ · B` と置くと `sin χ · f χ = 0` で、
      -- `f` は連続なので `f = 0` である
      have hcont : Continuous fun χ =>
          sin χ * deriv (fun t => A t χ) η - cos χ * B η χ :=
        (continuous_sin.mul (hreg.diff_A_eta_chi η).continuous).sub
          (continuous_cos.mul (hreg.diff_B_chi η).continuous)
      have hsin : ∀ χ, sin χ
          * (sin χ * deriv (fun t => A t χ) η - cos χ * B η χ) = 0 := by
        intro χ
        have hθθ := (hφ η χ).2.2.2
        rw [phi_eq_deriv_A_eta hφ η χ] at hθθ
        linear_combination (-1 / 2 : ℝ) * hθθ
      have hzero := eq_zero_of_continuous_of_sin_mul_eq_zero hcont hsin χ
      linarith

/-- 三つの生成子の線形結合の共形因子は
`φ = (b cos η - c sin η) cos χ` である -/
theorem isConformalKillingLie_ck (a b c : ℝ) :
    IsConformalKillingLie
      (fun η χ => (b * cos η - c * sin η) * cos χ) (ckA a b c) (ckB a b c) := by
  intro η χ
  rw [(hasDerivAt_ckA_eta a b c η χ).deriv, (hasDerivAt_ckB_chi a b c η χ).deriv,
    (hasDerivAt_ckB_eta a b c η χ).deriv, (hasDerivAt_ckA_chi a b c η χ).deriv]
  refine ⟨by ring, by ring, by ring, ?_⟩
  simp only [ckB]
  ring

/-! ### 係数の空間の括弧と交換子 -/

/-- 係数の空間 `ℝ³`：`ξ₀, ξ₁, ξ₂` の係数の組 -/
abbrev Vec3 : Type := ℝ × ℝ × ℝ

/-- 三つの生成子の線形結合 `(ckA a b c, ckB a b c)` -/
noncomputable def ckVF (a b c : ℝ) : VF := (ckA a b c, ckB a b c)

/-- 係数の空間上の括弧：
`[x, y] = (-(x₁y₂ - x₂y₁), x₂y₀ - x₀y₂, x₀y₁ - x₁y₀)`。
基底では `[ξ₀, ξ₁] = ξ₂`、`[ξ₀, ξ₂] = -ξ₁`、`[ξ₁, ξ₂] = -ξ₀` -/
def sl2Bracket (x y : Vec3) : Vec3 :=
  (-(x.2.1 * y.2.2 - x.2.2 * y.2.1),
   x.2.2 * y.1 - x.1 * y.2.2,
   x.1 * y.2.1 - x.2.1 * y.1)

/-- 括弧は反対称である（成分ごと） -/
theorem sl2Bracket_antisymm (x y : Vec3) :
    (sl2Bracket x y).1 = -(sl2Bracket y x).1
      ∧ (sl2Bracket x y).2.1 = -(sl2Bracket y x).2.1
      ∧ (sl2Bracket x y).2.2 = -(sl2Bracket y x).2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sl2Bracket] <;> ring

/-- 括弧は Jacobi 恒等式をみたす（成分ごと） -/
theorem sl2Bracket_jacobi (x y z : Vec3) :
    (sl2Bracket x (sl2Bracket y z)).1 + (sl2Bracket y (sl2Bracket z x)).1
        + (sl2Bracket z (sl2Bracket x y)).1 = 0
      ∧ (sl2Bracket x (sl2Bracket y z)).2.1 + (sl2Bracket y (sl2Bracket z x)).2.1
        + (sl2Bracket z (sl2Bracket x y)).2.1 = 0
      ∧ (sl2Bracket x (sl2Bracket y z)).2.2 + (sl2Bracket y (sl2Bracket z x)).2.2
        + (sl2Bracket z (sl2Bracket x y)).2.2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sl2Bracket] <;> ring

/-- 線形結合の交換子は係数の括弧で与えられる：
`[aξ₀ + bξ₁ + cξ₂, a'ξ₀ + b'ξ₁ + c'ξ₂]` は
係数 `sl2Bracket (a, b, c) (a', b', c')` の線形結合である -/
theorem bracket_ckVF (a b c a' b' c' η χ : ℝ) :
    (bracket (ckVF a b c) (ckVF a' b' c')).1 η χ
        = ckA (sl2Bracket (a, b, c) (a', b', c')).1
            (sl2Bracket (a, b, c) (a', b', c')).2.1
            (sl2Bracket (a, b, c) (a', b', c')).2.2 η χ
      ∧ (bracket (ckVF a b c) (ckVF a' b' c')).2 η χ
        = ckB (sl2Bracket (a, b, c) (a', b', c')).1
            (sl2Bracket (a, b, c) (a', b', c')).2.1
            (sl2Bracket (a, b, c) (a', b', c')).2.2 η χ := by
  have h1 : (bracket (ckVF a b c) (ckVF a' b' c')).1 η χ
      = ckA a b c η χ * deriv (fun t => ckA a' b' c' t χ) η
        + ckB a b c η χ * deriv (fun t => ckA a' b' c' η t) χ
        - (ckA a' b' c' η χ * deriv (fun t => ckA a b c t χ) η
          + ckB a' b' c' η χ * deriv (fun t => ckA a b c η t) χ) := rfl
  have h2 : (bracket (ckVF a b c) (ckVF a' b' c')).2 η χ
      = ckA a b c η χ * deriv (fun t => ckB a' b' c' t χ) η
        + ckB a b c η χ * deriv (fun t => ckB a' b' c' η t) χ
        - (ckA a' b' c' η χ * deriv (fun t => ckB a b c t χ) η
          + ckB a' b' c' η χ * deriv (fun t => ckB a b c η t) χ) := rfl
  constructor
  · rw [h1, (hasDerivAt_ckA_eta a' b' c' η χ).deriv,
      (hasDerivAt_ckA_chi a' b' c' η χ).deriv,
      (hasDerivAt_ckA_eta a b c η χ).deriv,
      (hasDerivAt_ckA_chi a b c η χ).deriv]
    simp only [ckA, ckB, sl2Bracket]
    linear_combination (-(b * c' - c * b') * (cos χ ^ 2 + sin χ ^ 2)) * sin_sq_add_cos_sq η
      - (b * c' - c * b') * sin_sq_add_cos_sq χ
  · rw [h2, (hasDerivAt_ckB_eta a' b' c' η χ).deriv,
      (hasDerivAt_ckB_chi a' b' c' η χ).deriv,
      (hasDerivAt_ckB_eta a b c η χ).deriv,
      (hasDerivAt_ckB_chi a b c η χ).deriv]
    simp only [ckA, ckB, sl2Bracket]
    ring

/-! ### 中心拡大の不存在 -/

/-- 係数の空間上の交代双線形形式 -/
structure IsAlternatingBilinear (ω : Vec3 → Vec3 → ℝ) : Prop where
  add_left : ∀ x y z, ω (x + y) z = ω x z + ω y z
  smul_left : ∀ (t : ℝ) x z, ω (t • x) z = t * ω x z
  add_right : ∀ x y z, ω x (y + z) = ω x y + ω x z
  smul_right : ∀ (t : ℝ) x z, ω x (t • z) = t * ω x z
  self_eq_zero : ∀ x, ω x x = 0

/-- 基底の組での値 `p = ω(ξ₀, ξ₁)`、`q = ω(ξ₀, ξ₂)`、`r = ω(ξ₁, ξ₂)`
から決まる交代双線形形式 -/
def altForm (p q r : ℝ) (x y : Vec3) : ℝ :=
  p * (x.1 * y.2.1 - x.2.1 * y.1)
    + q * (x.1 * y.2.2 - x.2.2 * y.1)
    + r * (x.2.1 * y.2.2 - x.2.2 * y.2.1)

/-- コバウンダリーを与える線形形式 `lam(x) = r x₀ + q x₁ - p x₂` -/
def coboundaryLinear (p q r : ℝ) (x : Vec3) : ℝ :=
  r * x.1 + q * x.2.1 - p * x.2.2

/-- 交代双線形形式はコバウンダリーである：
`altForm p q r x y = -lam([x, y])` -/
theorem altForm_eq_neg_coboundary (p q r : ℝ) (x y : Vec3) :
    altForm p q r x y = -coboundaryLinear p q r (sl2Bracket x y) := by
  simp only [altForm, coboundaryLinear, sl2Bracket]
  ring

/-- 交代双線形形式は基底の組での値で決まる -/
theorem eq_altForm_of_isAlternatingBilinear {ω : Vec3 → Vec3 → ℝ}
    (hω : IsAlternatingBilinear ω) (x y : Vec3) :
    ω x y = altForm (ω (1, 0, 0) (0, 1, 0)) (ω (1, 0, 0) (0, 0, 1))
      (ω (0, 1, 0) (0, 0, 1)) x y := by
  have hanti : ∀ u v : Vec3, ω u v = -ω v u := by
    intro u v
    have h := hω.self_eq_zero (u + v)
    simp only [hω.add_left, hω.add_right, hω.self_eq_zero] at h
    linarith
  have hdecomp : ∀ v : Vec3,
      v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by
    intro v
    obtain ⟨v₀, v₁, v₂⟩ := v
    ext <;> simp [Prod.ext_iff]
  have hexpand_left : ∀ x y : Vec3,
      ω x y = x.1 * ω (1, 0, 0) y + x.2.1 * ω (0, 1, 0) y
        + x.2.2 * ω (0, 0, 1) y := by
    intro x y
    calc ω x y = ω (x.1 • (1, 0, 0) + x.2.1 • (0, 1, 0)
            + x.2.2 • (0, 0, 1)) y := congrArg (fun u => ω u y) (hdecomp x)
      _ = x.1 * ω (1, 0, 0) y + x.2.1 * ω (0, 1, 0) y
            + x.2.2 * ω (0, 0, 1) y := by
          rw [hω.add_left, hω.add_left, hω.smul_left, hω.smul_left, hω.smul_left]
  have hexpand_right : ∀ x y : Vec3,
      ω x y = y.1 * ω x (1, 0, 0) + y.2.1 * ω x (0, 1, 0)
        + y.2.2 * ω x (0, 0, 1) := by
    intro x y
    calc ω x y = ω x (y.1 • (1, 0, 0) + y.2.1 • (0, 1, 0)
            + y.2.2 • (0, 0, 1)) := congrArg (fun u => ω x u) (hdecomp y)
      _ = y.1 * ω x (1, 0, 0) + y.2.1 * ω x (0, 1, 0)
            + y.2.2 * ω x (0, 0, 1) := by
          rw [hω.add_right, hω.add_right, hω.smul_right, hω.smul_right,
            hω.smul_right]
  rw [hexpand_left x y, hexpand_right (1, 0, 0) y, hexpand_right (0, 1, 0) y,
    hexpand_right (0, 0, 1) y]
  simp only [hω.self_eq_zero, hanti (0, 1, 0) (1, 0, 0), hanti (0, 0, 1) (1, 0, 0),
    hanti (0, 0, 1) (0, 1, 0), altForm]
  ring

/-- 交代双線形形式はすべてコバウンダリーである。
したがって、この括弧の中心拡大は分裂する -/
theorem exists_coboundary_of_isAlternatingBilinear {ω : Vec3 → Vec3 → ℝ}
    (hω : IsAlternatingBilinear ω) :
    ∃ lam : Vec3 → ℝ, ∀ x y, ω x y = -lam (sl2Bracket x y) :=
  ⟨coboundaryLinear (ω (1, 0, 0) (0, 1, 0)) (ω (1, 0, 0) (0, 0, 1))
      (ω (0, 1, 0) (0, 0, 1)),
    fun x y => by
      rw [eq_altForm_of_isAlternatingBilinear hω x y,
        altForm_eq_neg_coboundary]⟩

/-- 中心拡大の括弧：`[(x, s), (y, t)] = ([x, y], ω(x, y))` -/
def centralBracket (ω : Vec3 → Vec3 → ℝ) (X Y : Vec3 × ℝ) : Vec3 × ℝ :=
  (sl2Bracket X.1 Y.1, ω X.1 Y.1)

/-- 分裂を与える座標変換 `(x, s) ↦ (x, s + lam(x))` -/
def splitMap (lam : Vec3 → ℝ) (X : Vec3 × ℝ) : Vec3 × ℝ :=
  (X.1, X.2 + lam X.1)

/-- `ω` がコバウンダリーなら、座標変換 `splitMap lam` は中心拡大の括弧を
直積の括弧（中心成分が零）に移す -/
theorem splitMap_centralBracket {ω : Vec3 → Vec3 → ℝ} {lam : Vec3 → ℝ}
    (h : ∀ x y, ω x y = -lam (sl2Bracket x y)) (X Y : Vec3 × ℝ) :
    splitMap lam (centralBracket ω X Y)
      = centralBracket (fun _ _ => 0) (splitMap lam X) (splitMap lam Y) := by
  simp only [splitMap, centralBracket]
  congr 1
  rw [h X.1 Y.1]
  ring

/-- 分裂の座標変換は全単射である（逆変換は `splitMap (-lam)`） -/
theorem splitMap_neg_splitMap (lam : Vec3 → ℝ) (X : Vec3 × ℝ) :
    splitMap (fun x => -lam x) (splitMap lam X) = X
      ∧ splitMap lam (splitMap (fun x => -lam x) X) = X := by
  obtain ⟨x, t⟩ := X
  constructor <;> simp [splitMap]

/-- 中心拡大は分裂する：任意の交代双線形形式 `ω` に対して、
座標変換により中心拡大の括弧は直積の括弧になる -/
theorem central_extension_splits {ω : Vec3 → Vec3 → ℝ}
    (hω : IsAlternatingBilinear ω) :
    ∃ lam : Vec3 → ℝ, ∀ X Y : Vec3 × ℝ,
      splitMap lam (centralBracket ω X Y)
        = centralBracket (fun _ _ => 0) (splitMap lam X) (splitMap lam Y) := by
  obtain ⟨lam, hlam⟩ := exists_coboundary_of_isAlternatingBilinear hω
  exact ⟨lam, fun X Y => splitMap_centralBracket hlam X Y⟩

/-! ### 組立て -/

/-- 球対称な部門の組立て：成分方程式と `L_X g = 2φ g` の同値、
線形結合の交換子が係数の括弧で与えられること、
中心拡大が分裂すること -/
theorem conformal_killing_gauge_assembly :
    (∀ A B : ℝ → ℝ → ℝ, IsSphericallySymmetricConformalKilling A B
        ↔ CKRegularity A B ∧ ∃ φ, IsConformalKillingLie φ A B)
      ∧ (∀ a b c a' b' c' η χ : ℝ,
          (bracket (ckVF a b c) (ckVF a' b' c')).1 η χ
              = ckA (sl2Bracket (a, b, c) (a', b', c')).1
                  (sl2Bracket (a, b, c) (a', b', c')).2.1
                  (sl2Bracket (a, b, c) (a', b', c')).2.2 η χ
            ∧ (bracket (ckVF a b c) (ckVF a' b' c')).2 η χ
              = ckB (sl2Bracket (a, b, c) (a', b', c')).1
                  (sl2Bracket (a, b, c) (a', b', c')).2.1
                  (sl2Bracket (a, b, c) (a', b', c')).2.2 η χ)
      ∧ (∀ ω : Vec3 → Vec3 → ℝ, IsAlternatingBilinear ω →
          ∃ lam : Vec3 → ℝ, ∀ X Y : Vec3 × ℝ,
            splitMap lam (centralBracket ω X Y)
              = centralBracket (fun _ _ => 0) (splitMap lam X) (splitMap lam Y)) :=
  ⟨fun _ _ => isCK_iff_regularity_and_exists_phi_lie,
    fun a b c a' b' c' η χ => bracket_ckVF a b c a' b' c' η χ,
    fun _ hω => central_extension_splits hω⟩

end CFT.ConformalKilling
