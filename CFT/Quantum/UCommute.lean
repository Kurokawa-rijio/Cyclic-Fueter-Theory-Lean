/-
  XV.13 の部品（B）：相互作用 U どうしは交換する（拘束の代数の g² の項）。

  拘束 T + gU の交換関係に出るのは g² までで、g² の項は [U(θ), U(θ′)] である。
  左右の振動子を N 個ずつに切り、減衰 ζⁿ をつけた頂点作用素は、変数 x の関数の上で
    (U(θ)F)(x) = e^{Σu_i x_i} F(x + v)
  と書ける（番号 0 の部分は運動量のずらし）。二つの積は (スカラー) × (和の作用素) で（`Wo_mul`）、そのスカラーは
    −(A₁B₂ + A₂B₁ + D₁D₂) Σ_n ζ^{2n}(e^{in(θ−θ′)} + e^{−in(θ−θ′)})/n
  の指数で、左右の向きの寄与をあわせると θ ↔ θ′ の入れかえで変わらない。よって、任意の N, ζ, θ, θ′ と、
  違う電荷の成分どうしでも、厳密に交換する（`U_commute`）。有限個の重ね合わせでも同じ（`U_commute_sum`）。
  電荷は複素数でよいので、`QuantumPotential` の積分路の上の成分も含む。
  範囲：切断 N と減衰 ζ をつけた作用素についての等式。N → ∞、ζ → 1 では、θ = θ′ の近くで積そのものが特異になりうる。
  交換子は切断によらず 0 だが、切断をはずした U を作用素として作ることは、ここでは示していない。
  切断した T は閉じず、減衰つきの U は 1 次の式をみたさない。g⁰・g¹・g² を同じ作用素で同時に示してはいない。
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CFT.UComm -- 再++

open Finset

/-- 関数の上の作用素 F ↦ e^{Σu_i x_i}F(x + v)（定義） -/
noncomputable def Wo {ι : Type*} [Fintype ι] (u v : ι → ℂ) (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  fun x => Complex.exp (∑ i, u i * x i) * F (x + v)

theorem Wo_mul {ι : Type*} [Fintype ι] (u v u' v' : ι → ℂ) (F : (ι → ℂ) → ℂ) :
    Wo u v (Wo u' v' F) = fun x => Complex.exp (∑ i, u' i * v i) * Wo (u + u') (v + v') F x := by
  funext x
  unfold Wo
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, add_assoc x v v']
  congr 2
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- 交換する条件 -/
theorem Wo_comm {ι : Type*} [Fintype ι] {u v u' v' : ι → ℂ} (h : ∑ i, u' i * v i = ∑ i, u i * v' i) (F : (ι → ℂ) → ℂ) :
    Wo u v (Wo u' v' F) = Wo u' v' (Wo u v F) := by
  rw [Wo_mul, Wo_mul, h, add_comm u u', add_comm v v']

/-- 変数の番号：（向き、場、振動の番号）と、番号 0 の運動量 -/
abbrev Ix (N : ℕ) := (Bool × Fin 3 × Fin N) ⊕ Fin 3

/-- 向きごとの位相（定義） -/
noncomputable def ph (s : Bool) (θ : ℝ) : ℂ := if s then Complex.exp (Complex.I * θ) else Complex.exp (-(Complex.I * θ))

/-- 指数の係数と、ずらす量（定義）。c = (A, B, D) は電荷 -/
noncomputable def uU (N : ℕ) (ζ : ℂ) (c : Fin 3 → ℂ) (θ : ℝ) : Ix N → ℂ
  | Sum.inl (s, a, n) => ![c 1, c 0, c 2] a * (ζ ^ (n.val + 1) * ph s θ ^ (n.val + 1) / ((n.val : ℂ) + 1))
  | Sum.inr _ => 0
noncomputable def vU (N : ℕ) (ζ : ℂ) (c : Fin 3 → ℂ) (θ : ℝ) : Ix N → ℂ
  | Sum.inl (s, a, n) => -(![c 0, c 1, c 2] a * (ζ ^ (n.val + 1) * ph (!s) θ ^ (n.val + 1)))
  | Sum.inr a => -c a

/-- 切断と減衰をつけた U の成分（定義） -/
noncomputable def U (N : ℕ) (ζ : ℂ) (c : Fin 3 → ℂ) (θ : ℝ) := Wo (uU N ζ c θ) (vU N ζ c θ)

theorem pair_symm (N : ℕ) (ζ : ℂ) (c c' : Fin 3 → ℂ) (θ θ' : ℝ) :
    ∑ i, uU N ζ c' θ' i * vU N ζ c θ i = ∑ i, uU N ζ c θ i * vU N ζ c' θ' i := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, uU, vU, zero_mul,
    Bool.not_true, Bool.not_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, add_zero, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- XV.13 の部品：U の成分どうしは、切断と減衰によらず、厳密に交換する -/
theorem U_commute (N : ℕ) (ζ : ℂ) (c c' : Fin 3 → ℂ) (θ θ' : ℝ) (F : (Ix N → ℂ) → ℂ) :
    U N ζ c θ (U N ζ c' θ' F) = U N ζ c' θ' (U N ζ c θ F) := Wo_comm (pair_symm N ζ c c' θ θ') F

theorem Wo_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (u v : ι → ℂ) (w : κ → ℂ) (F : κ → (ι → ℂ) → ℂ) (x : ι → ℂ) :
    Wo u v (fun y => ∑ i ∈ s, w i * F i y) x = ∑ i ∈ s, w i * Wo u v (F i) x := by
  unfold Wo
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- 有限個の成分の重ね合わせ（係数 w、電荷 c）でも交換する -/
theorem U_commute_sum {κ : Type*} (s : Finset κ) (N : ℕ) (ζ : ℂ) (w : κ → ℂ) (c : κ → Fin 3 → ℂ) (θ θ' : ℝ)
    (F : (Ix N → ℂ) → ℂ) (x : Ix N → ℂ) :
    ∑ i ∈ s, w i * U N ζ (c i) θ (fun y => ∑ l ∈ s, w l * U N ζ (c l) θ' F y) x
      = ∑ i ∈ s, w i * U N ζ (c i) θ' (fun y => ∑ l ∈ s, w l * U N ζ (c l) θ F y) x := by
  have e : ∀ θ θ' : ℝ, ∑ i ∈ s, w i * U N ζ (c i) θ (fun y => ∑ l ∈ s, w l * U N ζ (c l) θ' F y) x
      = ∑ i ∈ s, ∑ l ∈ s, w i * (w l * U N ζ (c i) θ (U N ζ (c l) θ' F) x) := fun θ θ' => by
    refine sum_congr rfl fun i _ => ?_
    unfold U
    rw [Wo_sum, mul_sum]
  rw [e, e, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  rw [U_commute N ζ (c i) (c l) θ θ' F]
  ring

end CFT.UComm
