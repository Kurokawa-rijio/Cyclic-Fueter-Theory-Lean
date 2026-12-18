/-
  II.1 の小命題 (a1)：球対称な 3 次元の計量 dx² + r(x)²(dθ² + sin²θ dφ²) のスピン接続。

  正規直交の枠 e¹ = dx、e² = r dθ、e³ = r sinθ dφ に対して、
    ω²₁ = r′ dθ、ω³₁ = r′ sinθ dφ、ω³₂ = cosθ dφ（ω は反対称）
  が Cartan の第一構造方程式 deᵃ + ωᵃ_b ∧ eᵇ = 0（ねじれなし）を満たすことを、1 形式を係数
  (dx, dθ, dφ) の三つ組、2 形式を (dx∧dθ, dx∧dφ, dθ∧dφ) の係数で表して確かめる。
  de の値は d(r dθ) = r′ dx∧dθ、d(r sinθ dφ) = r′ sinθ dx∧dφ + r cosθ dθ∧dφ（ジェットの式として与える）。
  ω²₁ と ω³₁ の係数が r′ であることが、「W = r′ はスピン接続」という読みの幾何の側。
-/
import Mathlib.Tactic

namespace CFT.SphSpin

/-- 1 形式どうしの外積（定義）：係数は (dx∧dθ, dx∧dφ, dθ∧dφ) -/
def wedge (α β : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![α 0 * β 1 - α 1 * β 0, α 0 * β 2 - α 2 * β 0, α 1 * β 2 - α 2 * β 1]

/-- 正規直交の枠 e¹ = dx、e² = r dθ、e³ = r sinθ dφ（定義、s = sinθ） -/
def frame (r s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, r, 0], ![0, 0, r * s]]

/-- 枠の外微分（定義、ジェットの式）：de¹ = 0、de² = r′ dx∧dθ、de³ = r′ s dx∧dφ + r c dθ∧dφ（c = cosθ） -/
def dframe (r rp s c : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![rp, 0, 0], ![0, rp * s, r * c]]

/-- スピン接続（定義）：ω²₁ = r′ dθ、ω³₁ = r′ s dφ、ω³₂ = c dφ、反対称 -/
def spin (rp s c : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, -rp, 0], ![0, 0, -(rp * s)]],
    ![![0, rp, 0], ![0, 0, 0], ![0, 0, -c]],
    ![![0, 0, rp * s], ![0, 0, c], ![0, 0, 0]]]

/-- II.1 (a1)（計算・中）：Cartan の第一構造方程式 deᵃ + Σ_b ωᵃ_b ∧ eᵇ = 0（ねじれなし）。
    仮定なし（任意の r, r′, sinθ, cosθ の値で成り立つ代数の恒等式） -/
theorem torsion_free (r rp s c : ℝ) (a i : Fin 3) :
    dframe r rp s c a i + ∑ b, wedge (spin rp s c a b) (frame r s b) i = 0 := by
  fin_cases a <;> fin_cases i <;>
    simp [dframe, spin, frame, wedge, Fin.sum_univ_three] <;> ring1

/-- II.1 (a1′)（計算・軽）：ω は反対称 ωᵃ_b = −ωᵇ_a。仮定なし -/
theorem spin_antisymm (rp s c : ℝ) (a b i : Fin 3) : spin rp s c a b i = -spin rp s c b a i := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [spin]

end CFT.SphSpin
