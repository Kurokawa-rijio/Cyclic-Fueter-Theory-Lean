/-
  橋渡し：抽象的な微分（`Derivation ℤ S S`）の上の定理を、実際の実関数に下ろすための土台。

  これまで流体・MHD・Maxwell などの定理は、可換環 S の上の微分 `Derivation ℤ S S` として
  書かれていた（台帳の「橋」）。ここでは S として
      ℝⁿ の上の、すべての有限階で連続微分可能な実数値関数（C^∞ 関数）全体の環
  を作り、偏微分 ∂/∂xⁱ を `Derivation ℤ S S` として実現する。さらに、二階の偏微分が
  可換であること ∂ᵢ∂ⱼ f = ∂ⱼ∂ᵢ f（各定理が仮定 `hc` として要求するもの）を証明する。

  * `smoothSubring n`：C^∞ 関数 ℝⁿ → ℝ の部分環（点 x での値をそのまま取れる）。
  * `pd n i`：偏微分 ∂/∂xⁱ。値は x ↦ fderiv f x (eᵢ)。
  * `pd_comm`：∂ᵢ∂ⱼ f = ∂ⱼ∂ᵢ f（二階微分の対称性、Mathlib の `second_derivative_symmetric`）。
  * 応用：可換環の上の定理 IX.7（荷電した塵の Lorentz 力）、IX.8（粒子の Euler–Lagrange 方程式）、
    IX.18（Kelvin）、IX.19（磁束凍結）、IX.20（ヘリシティ）、X.3（U(1) のゲージ不変性）を、
    実際の C^∞ 関数の上の定理として述べ直す。

  体（Field）を仮定している定理（IX.1・IX.6 ほか）は、このままでは下ろせない
  （C^∞ 関数の環は体ではない）。それらは仮定を可換環に弱めてから、同じ土台で下ろす。
  IX.16（完全流体）は「2 で割る」段に有理数の作用 `Algebra ℚ S` が要るので、その実現は次の段。
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.RingTheory.Derivation.Basic
import CFT.Unification.MaxwellFromAction
import CFT.Unification.RelativisticFluidMHD
import CFT.Unification.UnificationConsistencyChecks

namespace CFT.SmoothBridge

variable (n : ℕ)

/-! ## (1) C^∞ 関数の環 -/

/-- ℝⁿ の上で、すべての有限階 k で C^k の実数値関数全体（C^∞ 関数）の部分環。 -/
def smoothSubring : Subring ((Fin n → ℝ) → ℝ) where
  carrier := {f | ∀ k : ℕ, ContDiff ℝ k f}
  mul_mem' := by
    intro a b ha hb
    show ∀ k : ℕ, ContDiff ℝ k (fun x => a x * b x)
    intro k
    exact (ha k).mul (hb k)
  one_mem' := by
    show ∀ k : ℕ, ContDiff ℝ k (fun _ : Fin n → ℝ => (1 : ℝ))
    intro k
    exact contDiff_const
  add_mem' := by
    intro a b ha hb
    show ∀ k : ℕ, ContDiff ℝ k (fun x => a x + b x)
    intro k
    exact (ha k).add (hb k)
  zero_mem' := by
    show ∀ k : ℕ, ContDiff ℝ k (fun _ : Fin n → ℝ => (0 : ℝ))
    intro k
    exact contDiff_const
  neg_mem' := by
    intro a ha
    show ∀ k : ℕ, ContDiff ℝ k (fun x => -a x)
    intro k
    exact (ha k).neg

/-- C^∞ 関数の環。 -/
abbrev Sm := ↥(smoothSubring n)

theorem mem_smooth {f : (Fin n → ℝ) → ℝ} : f ∈ smoothSubring n ↔ ∀ k : ℕ, ContDiff ℝ k f :=
  Iff.rfl

theorem contDiff_of (f : Sm n) (k : ℕ) : ContDiff ℝ k (f : (Fin n → ℝ) → ℝ) :=
  (mem_smooth n).1 f.2 k

theorem diffAt (f : Sm n) (x : Fin n → ℝ) : DifferentiableAt ℝ (f : (Fin n → ℝ) → ℝ) x :=
  ((contDiff_of n f 1).differentiable (by norm_num)) x

/-! ## (2) 偏微分を Derivation として -/

/-- 偏微分の値：x ↦ fderiv f x (eᵢ)。 -/
noncomputable def pdFun (i : Fin n) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (Pi.single i 1)

theorem pdFun_mem (i : Fin n) (f : Sm n) : pdFun n i (f : (Fin n → ℝ) → ℝ) ∈ smoothSubring n := by
  rw [mem_smooth]
  intro k
  have h1 : ContDiff ℝ k (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) :=
    (contDiff_of n f (k + 1)).fderiv_right (m := k) (by norm_num)
  exact h1.clm_apply contDiff_const

/-- 偏微分 ∂/∂xⁱ を C^∞ 関数の環の上の微分（Derivation）として。 -/
noncomputable def pd (i : Fin n) : Derivation ℤ (Sm n) (Sm n) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      (AddMonoidHom.mk' (fun f => ⟨pdFun n i f, pdFun_mem n i f⟩) (by
        intro f g
        apply Subtype.ext
        funext x
        show fderiv ℝ (fun y => (f : (Fin n → ℝ) → ℝ) y + (g : (Fin n → ℝ) → ℝ) y) x
            (Pi.single i 1)
          = fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1)
            + fderiv ℝ (g : (Fin n → ℝ) → ℝ) x (Pi.single i 1)
        rw [fderiv_add (diffAt n f x) (diffAt n g x)]
        rfl)))
    (by
      intro a b
      apply Subtype.ext
      funext x
      show fderiv ℝ (fun y => (a : (Fin n → ℝ) → ℝ) y * (b : (Fin n → ℝ) → ℝ) y) x
          (Pi.single i 1)
        = (a : (Fin n → ℝ) → ℝ) x * fderiv ℝ (b : (Fin n → ℝ) → ℝ) x (Pi.single i 1)
          + (b : (Fin n → ℝ) → ℝ) x * fderiv ℝ (a : (Fin n → ℝ) → ℝ) x (Pi.single i 1)
      rw [fderiv_mul (diffAt n a x) (diffAt n b x)]
      rfl)

/-- 偏微分の値の表示：(∂ᵢ f)(x) = fderiv f x (eᵢ)。 -/
theorem pd_apply (i : Fin n) (f : Sm n) (x : Fin n → ℝ) :
    (pd n i f : (Fin n → ℝ) → ℝ) x = fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1) :=
  rfl

/-! ## (3) 二階の偏微分の可換性 -/

theorem diff_fderiv (f : Sm n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x :=
  (((contDiff_of n f 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x

/-- 方向 v の微分をさらに w の方向に微分したものは、二階の微分 D²f(x)(w)(v)。 -/
theorem fderiv_apply_const (f : Sm n) (x v w : Fin n → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y v) x w
      = fderiv ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x w v := by
  rw [fderiv_clm_apply (diff_fderiv n f x) (differentiableAt_const v)]
  simp

/-- ∂ᵢ∂ⱼ f = ∂ⱼ∂ᵢ f（C^∞ 関数の二階の偏微分は順序によらない）。
    種類: 定理 ／ 強さ: 各定理の仮定 hc を実際の関数で供給する ／ 仮定: なし -/
theorem pd_comm (i j : Fin n) (f : Sm n) : pd n i (pd n j f) = pd n j (pd n i f) := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y (Pi.single j 1)) x (Pi.single i 1)
    = fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y (Pi.single i 1)) x (Pi.single j 1)
  rw [fderiv_apply_const, fderiv_apply_const]
  exact second_derivative_symmetric (fun y => (diffAt n f y).hasFDerivAt)
    (diff_fderiv n f x).hasFDerivAt _ _

/-! ## (4) 応用：IX.7・IX.8 を実際の C^∞ 関数の上で -/

/-- IX.7 荷電した塵の Lorentz 力を、ℝ⁴ の上の C^∞ 関数（密度 ρ、電荷密度 ρₑ、4 元速度 u、
    場の強さ F）と実際の偏微分 ∂_μ で述べたもの。
    連続の式 ∂_μ(ρu^μ) = 0 と全体の保存 ∂_μ(ρu^μu^ν) = F^ν_k ρₑ u^k から
    ρ u^μ ∂_μ u^ν = ρₑ F^ν_k u^k。
    種類: 定理 ／ 強さ: 抽象的な微分（橋）から実関数へ ／ 仮定: 連続の式、全体の保存 -/
theorem dust_lorentz_smooth (ρ ρe : Sm 4) (u : Fin 4 → Sm 4) (Fmix : Fin 4 → Fin 4 → Sm 4)
    (ν : Fin 4)
    (hcont : ∑ μ, pd 4 μ (ρ * u μ) = 0)
    (hcons : ∑ μ, pd 4 μ (ρ * u μ * u ν) = ∑ k, Fmix ν k * (ρe * u k)) :
    ρ * ∑ μ, u μ * pd 4 μ (u ν) = ρe * ∑ k, Fmix ν k * u k :=
  CFT.Classical.dust_lorentz (pd 4) ρ ρe u Fmix ν hcont hcons

/-- IX.8 荷電粒子の Euler–Lagrange 方程式を、固有時 τ の C^∞ 関数と実際の微分 d/dτ で述べたもの。
    種類: 定理 ／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: m・q・η が定数、A_μ(x(τ)) の連鎖律 -/
theorem particle_el_smooth (m q : Sm 1) (η u : Fin 4 → Sm 1) (Aw : Fin 4 → Sm 1)
    (dA : Fin 4 → Fin 4 → Sm 1) (hm : pd 1 0 m = 0) (hq : pd 1 0 q = 0)
    (hη : ∀ μ, pd 1 0 (η μ) = 0)
    (hchain : ∀ μ, pd 1 0 (Aw μ) = ∑ ν, u ν * dA μ ν) (μ : Fin 4) :
    pd 1 0 (m * η μ * u μ + q * Aw μ) - q * ∑ ν, u ν * dA ν μ
      = m * η μ * pd 1 0 (u μ) - q * ∑ ν, (dA ν μ - dA μ ν) * u ν :=
  CFT.Classical.particle_el (pd 1 0) m q η u Aw dA hm hq hη hchain μ

/-! ## (5) 応用：IX.18・IX.19・IX.20・X.3 を実際の C^∞ 関数の上で

  これらの定理は仮定を「体」から「可換環」に弱めた（2026-12-16）ので、C^∞ 関数の環に
  そのまま下ろせる。二階微分の可換性の仮定は `pd_comm` で供給する。 -/

/-- IX.18 Kelvin の循環定理（局所形）を ℝⁿ の上の C^∞ 関数で：
    ω = dw、i_u ω = 0 なら Lie 微分 L_u ω = 0。
    種類: 定理 ／ 強さ: 橋から実関数へ ／ 仮定: i_u ω = 0 -/
theorem kelvin_smooth (w u : Fin n → Sm n) (h : ∀ ν, CFT.Fluid.iuOm (pd n) w u ν = 0)
    (μ ν : Fin n) : CFT.Fluid.lieOm (pd n) w u μ ν = 0 :=
  CFT.Fluid.kelvin (pd n) (pd_comm n) w u h μ ν

/-- IX.19 理想 MHD の磁束凍結を ℝⁿ の上の C^∞ 関数で：F = dA、i_u F = 0 なら L_u F = 0。
    種類: 系 ／ 強さ: 橋から実関数へ ／ 仮定: 理想 MHD の条件 i_u F = 0 -/
theorem flux_freezing_smooth (A u : Fin n → Sm n) (h : ∀ ν, CFT.Fluid.iuOm (pd n) A u ν = 0)
    (μ ν : Fin n) : CFT.Fluid.lieOm (pd n) A u μ ν = 0 :=
  CFT.Fluid.flux_freezing (pd n) (pd_comm n) A u h μ ν

/-- IX.20 ヘリシティの釣り合いを ℝ⁴ の上の C^∞ 関数で：
    ∂_t(A·B) + ∇·(φB + E×A) + 2E·B = 0（B = ∇×A、E = −∇φ − ∂_t A）。
    種類: 定理（恒等式）／ 強さ: 橋から実関数へ ／ 仮定: なし -/
theorem helicity_balance_smooth (A : Fin 3 → Sm 4) (φ : Sm 4) :
    let B := CFT.Fluid.Bf (pd 4) A
    let E := CFT.Fluid.Ef (pd 4) A φ
    pd 4 0 (A 0 * B 0 + A 1 * B 1 + A 2 * B 2)
      + (CFT.Fluid.ds (pd 4) 0 (φ * B 0 + (E 1 * A 2 - E 2 * A 1))
        + CFT.Fluid.ds (pd 4) 1 (φ * B 1 + (E 2 * A 0 - E 0 * A 2))
        + CFT.Fluid.ds (pd 4) 2 (φ * B 2 + (E 0 * A 1 - E 1 * A 0)))
      + 2 * (E 0 * B 0 + E 1 * B 1 + E 2 * B 2) = 0 :=
  CFT.Fluid.helicity_balance (pd 4) A φ (fun f => pd_comm 4 1 0 f) (fun f => pd_comm 4 2 0 f)
    (fun f => pd_comm 4 3 0 f) (fun f => pd_comm 4 2 1 f) (fun f => pd_comm 4 3 1 f)
    (fun f => pd_comm 4 3 2 f)

/-- X.3 U(1) のゲージ変換 A ↦ A + dλ で F_μν = ∂_μA_ν − ∂_νA_μ が不変であることを、
    ℝ⁴ の上の C^∞ 関数で。
    種類: 定理 ／ 強さ: 橋から実関数へ ／ 仮定: なし -/
theorem abelian_gauge_invariance_smooth (A : Fin 4 → Sm 4) (lam : Sm 4) (μ ν : Fin 4) :
    pd 4 μ (A ν + pd 4 ν lam) - pd 4 ν (A μ + pd 4 μ lam) = pd 4 μ (A ν) - pd 4 ν (A μ) :=
  CFT.Unify.abelian_gauge_invariance (pd 4) A lam (pd_comm 4) μ ν

end CFT.SmoothBridge
