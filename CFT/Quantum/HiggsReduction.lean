/-
  鍵 K1（XI.7・XI.4 の土台）：Higgs 場を入れた Einstein–Yang–Mills–Higgs の方程式の全成分と、縮約の無矛盾性。

  計量 Ω²(−dη² + dχ² + sin²χ dΩ₂²)、ゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ、
  随伴 Higgs 場 Φ^a = H(η, χ) δ^a_3（このゲージでは向きが一定。球対称なヘッジホッグをゲージ変換したもの）について、
  作用 ∫√(−g)[R/(16πG) − F²/(4g²) − ½|DΦ|² − (λ/4)(Φ² − v²)²] の場の方程式
    G_ij = 8πG (T^YM_ij/g² + T^Φ_ij)、 T^Φ_ij = D_iΦ·D_jΦ − g_ij(½|DΦ|² + V)
    ∂_μ(√g F^aμν) + ε A F = g² √g ε^abc Φ^b D^νΦ^c、 D_μD^μΦ^a = λ(Φ² − v²)Φ^a
  の 16 + 12 + 3 成分を、実際の偏微分から計算する。結果：
    Yang–Mills は (1, θ) と (2, φ) に同じ式 E_W、Higgs は a = 3 に E_H だけが残り、ほかは恒等的に 0。
      E_W = W_ηη − W_χχ − W(1 − W²)/sin²χ + g²Ω²H²W
  したがって、ゲージ場と Higgs 場を W と H の二つの関数に限ることは無矛盾である（`higgs_reduction`）。
  計量を Ω だけの形（共形平坦）に限ることは仮定で、一般には無矛盾な縮約ではない（物質が一般なら Einstein の四式は過剰決定）。
-/
import CFT.Quantum.CapLinearizedEquations

namespace CFT.HiggsConf -- Higgs 場の縮約

open Real Set Filter Topology CFT.DAlembert CFT.ReducedAction CFT.NeckIsometry CFT.TraceKey
  CFT.ConformalEinstein CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.CapLinear

variable {U : Set (ℝ × ℝ)}

/-! ### Higgs 場の共変微分と応力 -/

/-- Higgs 場 Φ^a = H δ^a_3（定義） -/
def phi (H : ℝ) : Fin 3 → ℝ := ![0, 0, H]

/-- ∂_iΦ^a（定義）。He, Hc は H_η, H_χ -/
def dphi (He Hc : ℝ) : Fin 3 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![He, Hc, 0, 0]]

/-- 共変微分 D_iΦ^a = ∂_iΦ^a + ε_abc A^b_i Φ^c（定義）。u = sin θ、c = cos θ -/
def covD (W H He Hc u c : ℝ) (a : Fin 3) (i : Fin 4) : ℝ :=
  dphi He Hc a i + ∑ b, ∑ d, eps a b d * ymA W u c b i * phi H d

/-- 共変微分の表（定義） -/
def covT (W H He Hc u : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, 0, W * u * H],
    ![0, 0, -(W * H), 0],
    ![He, Hc, 0, 0]]

/-- 計算（中）：共変微分の 12 成分 -/
theorem covD_eq (W H He Hc u c : ℝ) (a : Fin 3) (i : Fin 4) : covD W H He Hc u c a i = covT W H He Hc u a i := by
  fin_cases a <;> fin_cases i <;>
    simp [covD, covT, dphi, phi, ymA, eps, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]

/-- Higgs のポテンシャル V = (λ/4)(H² − v²)²（定義） -/
noncomputable def pot (lam v H : ℝ) : ℝ := lam / 4 * (H ^ 2 - v ^ 2) ^ 2

/-- D_iΦ·D_jΦ（定義） -/
def kinT (W H He Hc u c : ℝ) (i j : Fin 4) : ℝ := ∑ a, covD W H He Hc u c a i * covD W H He Hc u c a j

/-- Higgs の応力 T_ij = D_iΦ·D_jΦ − g_ij(½ g^kl D_kΦ·D_lΦ + V)（定義） -/
noncomputable def tPhi (gm gi : Fin 4 → Fin 4 → ℝ) (lam v W H He Hc u c : ℝ) (i j : Fin 4) : ℝ :=
  kinT W H He Hc u c i j - gm i j * (1 / 2 * ∑ k, ∑ l, gi k l * kinT W H He Hc u c k l + pot lam v H)

/-- D_iΦ·D_jΦ の表（定義） -/
def kinTab (W H He Hc u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![He ^ 2, He * Hc, 0, 0],
    ![He * Hc, Hc ^ 2, 0, 0],
    ![0, 0, W ^ 2 * H ^ 2, 0],
    ![0, 0, 0, u ^ 2 * (W ^ 2 * H ^ 2)]]

/-- 計算（中）：D_iΦ·D_jΦ の 16 成分 -/
theorem kinT_eq (W H He Hc u c : ℝ) (i j : Fin 4) : kinT W H He Hc u c i j = kinTab W H He Hc u i j := by
  unfold kinT
  simp only [covD_eq, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · show (0) * (0) + (0) * (0) + (He) * (He) = He ^ 2
    ring1
  · show (0) * (0) + (0) * (0) + (He) * (Hc) = He * Hc
    ring1
  · show (0) * (0) + (0) * (-(W * H)) + (He) * (0) = 0
    ring1
  · show (0) * (W * u * H) + (0) * (0) + (He) * (0) = 0
    ring1
  · show (0) * (0) + (0) * (0) + (Hc) * (He) = He * Hc
    ring1
  · show (0) * (0) + (0) * (0) + (Hc) * (Hc) = Hc ^ 2
    ring1
  · show (0) * (0) + (0) * (-(W * H)) + (Hc) * (0) = 0
    ring1
  · show (0) * (W * u * H) + (0) * (0) + (Hc) * (0) = 0
    ring1
  · show (0) * (0) + (-(W * H)) * (0) + (0) * (He) = 0
    ring1
  · show (0) * (0) + (-(W * H)) * (0) + (0) * (Hc) = 0
    ring1
  · show (0) * (0) + (-(W * H)) * (-(W * H)) + (0) * (0) = W ^ 2 * H ^ 2
    ring1
  · show (0) * (W * u * H) + (-(W * H)) * (0) + (0) * (0) = 0
    ring1
  · show (W * u * H) * (0) + (0) * (0) + (0) * (He) = 0
    ring1
  · show (W * u * H) * (0) + (0) * (0) + (0) * (Hc) = 0
    ring1
  · show (W * u * H) * (0) + (0) * (-(W * H)) + (0) * (0) = 0
    ring1
  · show (W * u * H) * (W * u * H) + (0) * (0) + (0) * (0) = u ^ 2 * (W ^ 2 * H ^ 2)
    ring1

/-- ½|DΦ|² + V（定義、計量 Ω²(−1, 1, sin²χ, …)）。S = sin χ -/
noncomputable def hDen (lam v O S W H He Hc : ℝ) : ℝ :=
  1 / 2 * ((-He ^ 2 + Hc ^ 2 + 2 * (W ^ 2 * H ^ 2) * S⁻¹ ^ 2) * O⁻¹ ^ 2) + pot lam v H

/-- 計算（中）：Higgs の応力の 16 成分。仮定：Ω, sin χ, sin θ ≠ 0 -/
theorem tPhi_eq (lam v O S W H He Hc u c : ℝ) (hO : O ≠ 0) (hS : S ≠ 0) (hu : u ≠ 0) (i j : Fin 4) :
    tPhi (diagMetric (sphH O O (O * S) u)) (diagInv (sphH O O (O * S) u)) lam v W H He Hc u c i j
      = kinTab W H He Hc u i j - diagMetric (sphH O O (O * S) u) i j * hDen lam v O S W H He Hc := by
  have hOi : O * O⁻¹ = 1 := mul_inv_cancel₀ hO
  have hSi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have h1 : ∀ k, ∑ l, diagInv (sphH O O (O * S) u) k l * kinT W H He Hc u c k l
      = (sphH O O (O * S) u k)⁻¹ * kinTab W H He Hc u k k := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [diagInv_diag, kinT_eq]
    · intro l _ hl
      rw [diagInv_offdiag _ (Ne.symm hl), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h2 : ∑ k, ∑ l, diagInv (sphH O O (O * S) u) k l * kinT W H He Hc u c k l = (-He ^ 2 + Hc ^ 2 + 2 * (W ^ 2 * H ^ 2) * S⁻¹ ^ 2) * O⁻¹ ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ => h1 k, Fin.sum_univ_four]
    show (-O ^ 2)⁻¹ * (He ^ 2) + (O ^ 2)⁻¹ * (Hc ^ 2) + ((O * S) ^ 2)⁻¹ * (W ^ 2 * H ^ 2) + ((O * S) ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (W ^ 2 * H ^ 2)) = (-He ^ 2 + Hc ^ 2 + 2 * (W ^ 2 * H ^ 2) * S⁻¹ ^ 2) * O⁻¹ ^ 2
    linear_combination (H ^ 2*W ^ 2*O⁻¹ ^ 2*S⁻¹ ^ 2*(u⁻¹*u + 1)) * hui
  unfold tPhi hDen
  rw [kinT_eq, h2]

/-! ### Yang–Mills の 12 成分 -/

/-- √g F^aμν（定義、√g = Ω⁴ sin²χ sin θ） -/
noncomputable def cUp (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  Ω p ^ 4 * sin p.2 ^ 2 * sin θ * ((sphH (Ω p) (Ω p) (Ω p * sin p.2) (sin θ) μ)⁻¹
    * (sphH (Ω p) (Ω p) (Ω p * sin p.2) (sin θ) ν)⁻¹ * ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ) a μ ν)

/-- 計算（重）：√g F^aμν の 48 成分。Ω は消える。仮定：Ω, sin χ, sin θ ≠ 0 -/
theorem cUp_eq (O S W We Wc u v : ℝ) (hO : O ≠ 0) (hS : S ≠ 0) (hu : u ≠ 0) (a : Fin 3) (μ ν : Fin 4) :
    O ^ 4 * S ^ 2 * u * ((sphH O O (O * S) u μ)⁻¹ * (sphH O O (O * S) u ν)⁻¹ * ymF W We Wc u v a μ ν)
      = yTab We Wc ((1 - W ^ 2) * S⁻¹ ^ 2) u a μ ν := by
  have hOi : O * O⁻¹ = 1 := mul_inv_cancel₀ hO
  have hSi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  rw [ymF_eq]
  fin_cases a <;> fin_cases μ <;> fin_cases ν
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (We)) = -(We * u)
    linear_combination (-S ^ 2*We*S⁻¹ ^ 2*u*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (-We*u*(S*S⁻¹ + 1)) * hSi
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (Wc)) = Wc * u
    linear_combination (S ^ 2*Wc*S⁻¹ ^ 2*u*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (Wc*u*(S*S⁻¹ + 1)) * hSi
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (-We)) = We * u
    linear_combination (S ^ 2*We*S⁻¹ ^ 2*u*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (We*u*(S*S⁻¹ + 1)) * hSi
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (O ^ 2)⁻¹ * (-Wc)) = -(Wc * u)
    linear_combination (-S ^ 2*Wc*S⁻¹ ^ 2*u*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (-Wc*u*(S*S⁻¹ + 1)) * hSi
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (We * u)) = -We
    linear_combination (-S ^ 2*We*S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (-We*u⁻¹ ^ 2*u ^ 2*(S*S⁻¹ + 1)) * hSi + (-We*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (Wc * u)) = Wc
    linear_combination (S ^ 2*Wc*S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (Wc*u⁻¹ ^ 2*u ^ 2*(S*S⁻¹ + 1)) * hSi + (Wc*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (-(We * u))) = We
    linear_combination (S ^ 2*We*S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (We*u⁻¹ ^ 2*u ^ 2*(S*S⁻¹ + 1)) * hSi + (We*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (O ^ 2)⁻¹ * (-(Wc * u))) = -Wc
    linear_combination (-S ^ 2*Wc*S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (-Wc*u⁻¹ ^ 2*u ^ 2*(S*S⁻¹ + 1)) * hSi + (-Wc*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (-((1 - W ^ 2) * u))) = -((1 - W ^ 2) * S⁻¹ ^ 2)
    linear_combination (S ^ 2*S⁻¹ ^ 4*u⁻¹ ^ 2*u ^ 2*(W - 1)*(W + 1)*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(W - 1)*(W + 1)*(S*S⁻¹ + 1)) * hSi + (S⁻¹ ^ 2*(W - 1)*(W + 1)*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * ((1 - W ^ 2) * u)) = ((1 - W ^ 2) * S⁻¹ ^ 2)
    linear_combination (-S ^ 2*S⁻¹ ^ 4*u⁻¹ ^ 2*u ^ 2*(W - 1)*(W + 1)*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * hOi + (-S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(W - 1)*(W + 1)*(S*S⁻¹ + 1)) * hSi + (-S⁻¹ ^ 2*(W - 1)*(W + 1)*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * ((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1

/-- Yang–Mills–Higgs の方程式の残差（定義、実際の微分）：
    ∂_μ(√g F^aμν) + ε_abc A^b_μ √g F^cμν − g² √g g^νν ε_abc Φ^b D_νΦ^c -/
noncomputable def ymhRes (g : ℝ) (Ω W H : ℝ × ℝ → ℝ) (η χ θ φ : ℝ) (a : Fin 3) (ν : Fin 4) : ℝ :=
  (deriv (fun σ => cUp Ω W (σ, χ) θ a 0 ν) η + deriv (fun σ => cUp Ω W (η, σ) θ a 1 ν) χ
    + deriv (fun σ => cUp Ω W (η, χ) σ a 2 ν) θ + deriv (fun _ : ℝ => cUp Ω W (η, χ) θ a 3 ν) φ)
  + ∑ μ, ∑ b, ∑ d, eps a b d * ymA (W (η, χ)) (sin θ) (cos θ) b μ * cUp Ω W (η, χ) θ d μ ν
  - g ^ 2 * (Ω (η, χ) ^ 4 * sin χ ^ 2 * sin θ * (sphH (Ω (η, χ)) (Ω (η, χ)) (Ω (η, χ) * sin χ) (sin θ) ν)⁻¹
      * ∑ b, ∑ d, eps a b d * phi (H (η, χ)) b
        * covD (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)) (sin θ) (cos θ) d ν)

/-- 縮約した W の方程式 E_W = W_ηη − W_χχ − W(1 − W²)/sin²χ + g²Ω²H²W（定義） -/
noncomputable def eqW (g : ℝ) (Ω W H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pE (pE W) p - pC (pC W) p - W p * (1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2 + g ^ 2 * (Ω p ^ 2 * H p ^ 2 * W p)

/-- 補題（中）：√g F^{a0ν} の η 微分の表 -/
theorem ymh_dE (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) {Ω W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ : ℝ) (hs : sin θ ≠ 0) (a : Fin 3) (ν : Fin 4) :
    deriv (fun σ => cUp Ω W (σ, χ) θ a 0 ν) η
      = (![![0, 0, -(pE (pE W) (η, χ) * sin θ), 0], ![0, 0, 0, -(pE (pE W) (η, χ))], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) a ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), cUp Ω W p ϑ a μ ν
      = yTab (pE W p) (pC W p) ((1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    cUp_eq (Ω p) (sin p.2) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a μ ν
  have dy := diff_of_C1 hU (pE_C1 hU hW) hp
  have nt : ∀ᶠ σ in 𝓝 η, ((σ, χ) : ℝ × ℝ) ∈ U := (line_E χ η).continuousAt.eventually (hU.mem_nhds hp)
  have e : (fun σ => cUp Ω W (σ, χ) θ a 0 ν) =ᶠ[𝓝 η] fun σ => yTab (pE W (σ, χ)) (pC W (σ, χ))
      ((1 - W (σ, χ) ^ 2) * (sin χ)⁻¹ ^ 2) (sin θ) a 0 ν := by
    filter_upwards [nt] with σ hσ
    exact tab (σ, χ) hσ θ hs a 0 ν
  rw [e.deriv_eq]
  have k := line_pE dy
  have z : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 η := hasDerivAt_const η 0
  refine HasDerivAt.deriv ?_
  fin_cases a <;> fin_cases ν
  · exact z
  · exact z
  · exact (k.mul_const (sin θ)).neg
  · exact z
  · exact z
  · exact z
  · exact z
  · exact k.neg
  · exact z
  · exact z
  · exact z
  · exact z

/-- 補題（中）：√g F^{a1ν} の χ 微分の表 -/
theorem ymh_dC (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) {Ω W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ : ℝ) (hs : sin θ ≠ 0) (a : Fin 3) (ν : Fin 4) :
    deriv (fun σ => cUp Ω W (η, σ) θ a 1 ν) χ
      = (![![0, 0, pC (pC W) (η, χ) * sin θ, 0], ![0, 0, 0, pC (pC W) (η, χ)], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) a ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), cUp Ω W p ϑ a μ ν
      = yTab (pE W p) (pC W p) ((1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    cUp_eq (Ω p) (sin p.2) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a μ ν
  have dz := diff_of_C1 hU (pC_C1 hU hW) hp
  have nx : ∀ᶠ σ in 𝓝 χ, ((η, σ) : ℝ × ℝ) ∈ U := (line_C η χ).continuousAt.eventually (hU.mem_nhds hp)
  have e : (fun σ => cUp Ω W (η, σ) θ a 1 ν) =ᶠ[𝓝 χ] fun σ => yTab (pE W (η, σ)) (pC W (η, σ))
      ((1 - W (η, σ) ^ 2) * (sin σ)⁻¹ ^ 2) (sin θ) a 1 ν := by
    filter_upwards [nx] with σ hσ
    exact tab (η, σ) hσ θ hs a 1 ν
  rw [e.deriv_eq]
  have k := line_pC dz
  have z : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 χ := hasDerivAt_const χ 0
  refine HasDerivAt.deriv ?_
  fin_cases a <;> fin_cases ν
  · exact z
  · exact z
  · exact k.mul_const (sin θ)
  · exact z
  · exact z
  · exact z
  · exact z
  · exact k
  · exact z
  · exact z
  · exact z
  · exact z

/-- 補題（中）：√g F^{a2ν} の θ 微分の表 -/
theorem ymh_dTh (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) {Ω W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ : ℝ) (hs : sin θ ≠ 0) (a : Fin 3) (ν : Fin 4) :
    deriv (fun σ => cUp Ω W (η, χ) σ a 2 ν) θ
      = (![![pE W (η, χ) * cos θ, -(pC W (η, χ) * cos θ), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) a ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), cUp Ω W p ϑ a μ ν
      = yTab (pE W p) (pC W p) ((1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    cUp_eq (Ω p) (sin p.2) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a μ ν
  have nθ : ∀ᶠ σ in 𝓝 θ, sin σ ≠ 0 := Real.continuous_sin.continuousAt.eventually_ne hs
  have e : (fun σ => cUp Ω W (η, χ) σ a 2 ν) =ᶠ[𝓝 θ] fun σ => yTab (pE W (η, χ)) (pC W (η, χ))
      ((1 - W (η, χ) ^ 2) * (sin χ)⁻¹ ^ 2) (sin σ) a 2 ν := by
    filter_upwards [nθ] with σ hσ
    exact tab (η, χ) hp σ hσ a 2 ν
  rw [e.deriv_eq]
  have k := Real.hasDerivAt_sin θ
  have z : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 θ := fun c => hasDerivAt_const θ c
  refine HasDerivAt.deriv ?_
  fin_cases a <;> fin_cases ν
  · exact k.const_mul (pE W (η, χ))
  · exact (k.const_mul (pC W (η, χ))).neg
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z 0
  · exact z (-((1 - W (η, χ) ^ 2) * (sin χ)⁻¹ ^ 2))

/-- 補題（重）：Yang–Mills–Higgs の 12 成分のうち a = 1 の 4 成分 -/
theorem ymh_residual_0 (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) (g : ℝ) {Ω W : ℝ × ℝ → ℝ} (H : ℝ × ℝ → ℝ)
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ φ : ℝ) (hs : sin θ ≠ 0) (ν : Fin 4) :
    ymhRes g Ω W H η χ θ φ 0 ν
      = (![![0, 0, -(sin θ * eqW g Ω W H (η, χ)), 0], ![0, 0, 0, -(eqW g Ω W H (η, χ))], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) 0 ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), cUp Ω W p ϑ a μ ν
      = yTab (pE W p) (pC W p) ((1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    cUp_eq (Ω p) (sin p.2) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a μ ν
  have hT := ymh_dE hU hstrip hW hΩ0 hp θ hs 0 ν
  have hX := ymh_dC hU hstrip hW hΩ0 hp θ hs 0 ν
  have hTh := ymh_dTh hU hstrip hW hΩ0 hp θ hs 0 ν
  have hφ : deriv (fun _ : ℝ => cUp Ω W (η, χ) θ 0 3 ν) φ = 0 := deriv_const φ _
  have tp := fun (d : Fin 3) (μ : Fin 4) => tab (η, χ) hp θ hs d μ ν
  have hOi : Ω (η, χ) * (Ω (η, χ))⁻¹ = 1 := mul_inv_cancel₀ (hΩ0 (η, χ) hp)
  have hSi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ (hstrip (η, χ) hp)
  have hui : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold ymhRes
  rw [hT, hX, hTh, hφ]
  simp only [tp, covD_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  unfold eqW
  try dsimp only
  clear hT hX hTh hφ tp tab
  generalize pE (pE W) (η, χ) = Wee
  generalize pC (pC W) (η, χ) = Wcc
  generalize pE W (η, χ) = We
  generalize pC W (η, χ) = Wc
  generalize W (η, χ) = W0
  generalize pE H (η, χ) = He
  generalize pC H (η, χ) = Hc
  generalize H (η, χ) = H0
  revert hOi
  generalize Ω (η, χ) = O
  intro hOi
  revert hSi
  generalize sin χ = S
  intro hSi
  revert hui
  generalize sin θ = u
  intro hui
  generalize cos θ = c
  fin_cases ν
  · show 0 + 0 + We * c + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (We * u) + (0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (We * u) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (We * u) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (We) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (We) + (1 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (0) + (-1 : ℝ) * (c) * (We) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * (-O ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (He)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (He)) + ((0 : ℝ) * (H0) * (0) + (-1 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (He))))
      = 0
    ring1
  · show 0 + 0 + -(Wc * c) + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (-(Wc * u)) + (0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (-(Wc * u)) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (-(Wc * u)) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-Wc) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (-Wc) + (1 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (0) + (-1 : ℝ) * (c) * (-Wc) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * (O ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Hc)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (Hc)) + ((0 : ℝ) * (H0) * (0) + (-1 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (Hc))))
      = 0
    ring1
  · show -(Wee * u) + Wcc * u + 0 + 0
      + ((((0 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (-(We * u)) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (Wc * u) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0) + (1 : ℝ) * (W0 * u) * (((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (c) * (0) + (-1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (((1 - W0 ^ 2) * S⁻¹ ^ 2)))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * ((O * S) ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(W0 * H0)) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(W0 * H0)) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (H0) * (0) + (-1 : ℝ) * (H0) * (-(W0 * H0)) + (0 : ℝ) * (H0) * (0))))
      = -(u * (Wee - Wcc - W0 * (1 - W0 ^ 2) * S⁻¹ ^ 2 + g ^ 2 * (O ^ 2 * H0 ^ 2 * W0)))
    linear_combination (-H0 ^ 2*O ^ 2*S ^ 2*W0*g ^ 2*S⁻¹ ^ 2*u*(O*O⁻¹ + 1)) * hOi + (-H0 ^ 2*O ^ 2*W0*g ^ 2*u*(S*S⁻¹ + 1)) * hSi
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2)))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0) + (1 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (0) + (-1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * ((O * S) ^ 2 * u ^ 2)⁻¹ * (((0 : ℝ) * (0) * (W0 * u * H0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (W0 * u * H0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (H0) * (W0 * u * H0) + (-1 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0))))
      = 0
    ring1

/-- 補題（重）：Yang–Mills–Higgs の 12 成分のうち a = 2 の 4 成分 -/
theorem ymh_residual_1 (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) (g : ℝ) {Ω W : ℝ × ℝ → ℝ} (H : ℝ × ℝ → ℝ)
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ φ : ℝ) (hs : sin θ ≠ 0) (ν : Fin 4) :
    ymhRes g Ω W H η χ θ φ 1 ν
      = (![![0, 0, -(sin θ * eqW g Ω W H (η, χ)), 0], ![0, 0, 0, -(eqW g Ω W H (η, χ))], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) 1 ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), cUp Ω W p ϑ a μ ν
      = yTab (pE W p) (pC W p) ((1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    cUp_eq (Ω p) (sin p.2) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a μ ν
  have hT := ymh_dE hU hstrip hW hΩ0 hp θ hs 1 ν
  have hX := ymh_dC hU hstrip hW hΩ0 hp θ hs 1 ν
  have hTh := ymh_dTh hU hstrip hW hΩ0 hp θ hs 1 ν
  have hφ : deriv (fun _ : ℝ => cUp Ω W (η, χ) θ 1 3 ν) φ = 0 := deriv_const φ _
  have tp := fun (d : Fin 3) (μ : Fin 4) => tab (η, χ) hp θ hs d μ ν
  have hOi : Ω (η, χ) * (Ω (η, χ))⁻¹ = 1 := mul_inv_cancel₀ (hΩ0 (η, χ) hp)
  have hSi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ (hstrip (η, χ) hp)
  have hui : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold ymhRes
  rw [hT, hX, hTh, hφ]
  simp only [tp, covD_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  unfold eqW
  try dsimp only
  clear hT hX hTh hφ tp tab
  generalize pE (pE W) (η, χ) = Wee
  generalize pC (pC W) (η, χ) = Wcc
  generalize pE W (η, χ) = We
  generalize pC W (η, χ) = Wc
  generalize W (η, χ) = W0
  generalize pE H (η, χ) = He
  generalize pC H (η, χ) = Hc
  generalize H (η, χ) = H0
  revert hOi
  generalize Ω (η, χ) = O
  intro hOi
  revert hSi
  generalize sin χ = S
  intro hSi
  revert hui
  generalize sin θ = u
  intro hui
  generalize cos θ = c
  fin_cases ν
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (We * u) + (0 : ℝ) * (W0) * (0) + (-1 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (We * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (We * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (We) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (We) + (0 : ℝ) * (W0 * u) * (0)) + ((1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (We) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * (-O ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (He)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (He)) + ((1 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (He))))
      = 0
    ring1
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (-(Wc * u)) + (0 : ℝ) * (W0) * (0) + (-1 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (-(Wc * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (-(Wc * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-Wc) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (-Wc) + (0 : ℝ) * (W0 * u) * (0)) + ((1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (-Wc) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * (O ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (Hc)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Hc)) + ((1 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (Hc))))
      = 0
    ring1
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0) + (-1 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (((1 - W0 ^ 2) * S⁻¹ ^ 2)))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * ((O * S) ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(W0 * H0)) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(W0 * H0)) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (-(W0 * H0)) + (0 : ℝ) * (H0) * (0))))
      = 0
    ring1
  · show -Wee + Wcc + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0) + (-1 : ℝ) * (W0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2)))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0)) + ((1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * ((O * S) ^ 2 * u ^ 2)⁻¹ * (((0 : ℝ) * (0) * (W0 * u * H0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (W0 * u * H0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (H0) * (W0 * u * H0) + (0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0))))
      = -(Wee - Wcc - W0 * (1 - W0 ^ 2) * S⁻¹ ^ 2 + g ^ 2 * (O ^ 2 * H0 ^ 2 * W0))
    linear_combination (-H0 ^ 2*O ^ 2*S ^ 2*W0*g ^ 2*S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(O*O⁻¹ + 1)) * hOi + (-H0 ^ 2*O ^ 2*W0*g ^ 2*u⁻¹ ^ 2*u ^ 2*(S*S⁻¹ + 1)) * hSi + (-H0 ^ 2*O ^ 2*W0*g ^ 2*(u⁻¹*u + 1)) * hui

/-- 補題（重）：Yang–Mills–Higgs の 12 成分のうち a = 3 の 4 成分 -/
theorem ymh_residual_2 (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) (g : ℝ) {Ω W : ℝ × ℝ → ℝ} (H : ℝ × ℝ → ℝ)
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ φ : ℝ) (hs : sin θ ≠ 0) (ν : Fin 4) :
    ymhRes g Ω W H η χ θ φ 2 ν
      = (![![0, 0, -(sin θ * eqW g Ω W H (η, χ)), 0], ![0, 0, 0, -(eqW g Ω W H (η, χ))], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) 2 ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), cUp Ω W p ϑ a μ ν
      = yTab (pE W p) (pC W p) ((1 - W p ^ 2) * (sin p.2)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    cUp_eq (Ω p) (sin p.2) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a μ ν
  have hT := ymh_dE hU hstrip hW hΩ0 hp θ hs 2 ν
  have hX := ymh_dC hU hstrip hW hΩ0 hp θ hs 2 ν
  have hTh := ymh_dTh hU hstrip hW hΩ0 hp θ hs 2 ν
  have hφ : deriv (fun _ : ℝ => cUp Ω W (η, χ) θ 2 3 ν) φ = 0 := deriv_const φ _
  have tp := fun (d : Fin 3) (μ : Fin 4) => tab (η, χ) hp θ hs d μ ν
  have hOi : Ω (η, χ) * (Ω (η, χ))⁻¹ = 1 := mul_inv_cancel₀ (hΩ0 (η, χ) hp)
  have hSi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ (hstrip (η, χ) hp)
  have hui : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold ymhRes
  rw [hT, hX, hTh, hφ]
  simp only [tp, covD_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  unfold eqW
  try dsimp only
  clear hT hX hTh hφ tp tab
  generalize pE (pE W) (η, χ) = Wee
  generalize pC (pC W) (η, χ) = Wcc
  generalize pE W (η, χ) = We
  generalize pC W (η, χ) = Wc
  generalize W (η, χ) = W0
  generalize pE H (η, χ) = He
  generalize pC H (η, χ) = Hc
  generalize H (η, χ) = H0
  revert hOi
  generalize Ω (η, χ) = O
  intro hOi
  revert hSi
  generalize sin χ = S
  intro hSi
  revert hui
  generalize sin θ = u
  intro hui
  generalize cos θ = c
  fin_cases ν
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (We * u) + (1 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0)) + ((-1 : ℝ) * (0) * (We * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (We * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (We) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (We) + (0 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (We) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * (-O ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (He)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (He)) + ((0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (He))))
      = 0
    ring1
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (-(Wc * u)) + (1 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0)) + ((-1 : ℝ) * (0) * (-(Wc * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (-(Wc * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (-Wc) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (-Wc) + (0 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (-Wc) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * (O ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Hc)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Hc)) + ((0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (Hc))))
      = 0
    ring1
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (-(We * u)) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (-(We * u)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (Wc * u) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (Wc * u) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (0) + (1 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((-1 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (((1 - W0 ^ 2) * S⁻¹ ^ 2)))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * ((O * S) ^ 2)⁻¹ * (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (-(W0 * H0)) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(W0 * H0)) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (-(W0 * H0)) + (0 : ℝ) * (H0) * (0))))
      = 0
    ring1
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-We) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (Wc) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (W0) * (0) + (1 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2))) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-((1 - W0 ^ 2) * S⁻¹ ^ 2)))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0))))
      - g ^ 2 * (O ^ 4 * S ^ 2 * u * ((O * S) ^ 2 * u ^ 2)⁻¹ * (((0 : ℝ) * (0) * (W0 * u * H0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (0) * (W0 * u * H0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (H0) * (W0 * u * H0) + (0 : ℝ) * (H0) * (0) + (0 : ℝ) * (H0) * (0))))
      = 0
    ring1

/-- 定理（重）：Yang–Mills–Higgs の 12 成分。(1, θ) で −sin θ E_W、(2, φ) で −E_W、ほかは 0。
    仮定：開集合の上で W は C² 級、Ω ≠ 0、帯の中、sin θ ≠ 0 -/
theorem ymh_residual (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) (g : ℝ) {Ω W : ℝ × ℝ → ℝ} (H : ℝ × ℝ → ℝ)
    (hW : ContDiffOn ℝ 2 W U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U)
    (θ φ : ℝ) (hs : sin θ ≠ 0) (a : Fin 3) (ν : Fin 4) :
    ymhRes g Ω W H η χ θ φ a ν
      = (![![0, 0, -(sin θ * eqW g Ω W H (η, χ)), 0], ![0, 0, 0, -(eqW g Ω W H (η, χ))], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) a ν := by
  fin_cases a
  · exact ymh_residual_0 hU hstrip g H hW hΩ0 hp θ φ hs ν
  · exact ymh_residual_1 hU hstrip g H hW hΩ0 hp θ φ hs ν
  · exact ymh_residual_2 hU hstrip g H hW hΩ0 hp θ φ hs ν

/-! ### Higgs の 3 成分 -/

/-- √g g^ii D_iΦ^a（定義） -/
noncomputable def hUp (Ω W H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) (a : Fin 3) (i : Fin 4) : ℝ :=
  Ω p ^ 4 * sin p.2 ^ 2 * sin θ * ((sphH (Ω p) (Ω p) (Ω p * sin p.2) (sin θ) i)⁻¹
    * covD (W p) (H p) (pE H p) (pC H p) (sin θ) (cos θ) a i)

/-- √g g^ii D_iΦ^a の表（定義） -/
noncomputable def hTab (O S W H He Hc u : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, 0, O ^ 2 * (W * H)], ![0, 0, -(O ^ 2 * (W * H) * u), 0],
    ![-(O ^ 2 * S ^ 2 * He * u), O ^ 2 * S ^ 2 * Hc * u, 0, 0]]
/-- 計算（重）：√g g^ii D_iΦ^a の 12 成分。仮定：Ω, sin χ, sin θ ≠ 0 -/
theorem hUp_eq (O S W H He Hc u c : ℝ) (hO : O ≠ 0) (hS : S ≠ 0) (hu : u ≠ 0) (a : Fin 3) (i : Fin 4) :
    O ^ 4 * S ^ 2 * u * ((sphH O O (O * S) u i)⁻¹ * covD W H He Hc u c a i) = hTab O S W H He Hc u a i := by
  have hOi : O * O⁻¹ = 1 := mul_inv_cancel₀ hO
  have hSi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  rw [covD_eq]
  fin_cases a <;> fin_cases i
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (W * u * H)) = O ^ 2 * (W * H)
    linear_combination (H*O ^ 2*S ^ 2*W*S⁻¹ ^ 2*u⁻¹ ^ 2*u ^ 2*(O*O⁻¹ + 1)) * hOi + (H*O ^ 2*W*u⁻¹ ^ 2*u ^ 2*(S*S⁻¹ + 1)) * hSi + (H*O ^ 2*W*(u⁻¹*u + 1)) * hui
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (-(W * H))) = -(O ^ 2 * (W * H) * u)
    linear_combination (-H*O ^ 2*S ^ 2*W*S⁻¹ ^ 2*u*(O*O⁻¹ + 1)) * hOi + (-H*O ^ 2*W*u*(S*S⁻¹ + 1)) * hSi
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * ((-O ^ 2)⁻¹ * (He)) = -(O ^ 2 * S ^ 2 * He * u)
    linear_combination (-He*O ^ 2*S ^ 2*u*(O*O⁻¹ + 1)) * hOi
  · show O ^ 4 * S ^ 2 * u * ((O ^ 2)⁻¹ * (Hc)) = O ^ 2 * S ^ 2 * Hc * u
    linear_combination (Hc*O ^ 2*S ^ 2*u*(O*O⁻¹ + 1)) * hOi
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2)⁻¹ * (0)) = 0
    ring1
  · show O ^ 4 * S ^ 2 * u * (((O * S) ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1

/-- Higgs の方程式の残差（定義、実際の微分）：
    ∂_μ(√g D^μΦ^a) + ε_abc A^b_μ √g D^μΦ^c − √g λ(Φ² − v²)Φ^a -/
noncomputable def higgsRes (lam v : ℝ) (Ω W H : ℝ × ℝ → ℝ) (η χ θ φ : ℝ) (a : Fin 3) : ℝ :=
  (deriv (fun σ => hUp Ω W H (σ, χ) θ a 0) η + deriv (fun σ => hUp Ω W H (η, σ) θ a 1) χ
    + deriv (fun σ => hUp Ω W H (η, χ) σ a 2) θ + deriv (fun _ : ℝ => hUp Ω W H (η, χ) θ a 3) φ)
  + ∑ μ, ∑ b, ∑ d, eps a b d * ymA (W (η, χ)) (sin θ) (cos θ) b μ * hUp Ω W H (η, χ) θ d μ
  - Ω (η, χ) ^ 4 * sin χ ^ 2 * sin θ * (lam * (H (η, χ) ^ 2 - v ^ 2)) * phi (H (η, χ)) a

/-- 縮約した Higgs の方程式（定義、Ω⁴ sin²χ を掛けた形）：
    ∂_χ(Ω² sin²χ H_χ) − ∂_η(Ω² sin²χ H_η) − 2Ω²W²H − λΩ⁴ sin²χ (H² − v²)H -/
noncomputable def eqH (lam v : ℝ) (Ω W H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -((2 * Ω p * pE Ω p) * sin p.2 ^ 2 * pE H p + Ω p ^ 2 * sin p.2 ^ 2 * pE (pE H) p)
    + ((2 * Ω p * pC Ω p) * sin p.2 ^ 2 + Ω p ^ 2 * (2 * sin p.2 * cos p.2)) * pC H p
    + Ω p ^ 2 * sin p.2 ^ 2 * pC (pC H) p - 2 * Ω p ^ 2 * W p ^ 2 * H p
    - lam * Ω p ^ 4 * sin p.2 ^ 2 * (H p ^ 2 - v ^ 2) * H p

/-- 定理（重）：Higgs の 3 成分。a = 3 に sin θ E_H、ほかは 0。
    仮定：開集合の上で Ω, H は C² 級、Ω ≠ 0、帯の中、sin θ ≠ 0 -/
theorem higgs_residual (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) (lam v : ℝ) {Ω H : ℝ × ℝ → ℝ} (W : ℝ × ℝ → ℝ)
    (hΩ : ContDiffOn ℝ 2 Ω U) (hH : ContDiffOn ℝ 2 H U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ}
    (hp : ((η, χ) : ℝ × ℝ) ∈ U) (θ φ : ℝ) (hs : sin θ ≠ 0) (a : Fin 3) :
    higgsRes lam v Ω W H η χ θ φ a = (![0, 0, sin θ * eqH lam v Ω W H (η, χ)] : Fin 3 → ℝ) a := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (i : Fin 4), hUp Ω W H p ϑ a i
      = hTab (Ω p) (sin p.2) (W p) (H p) (pE H p) (pC H p) (sin ϑ) a i := fun p hq ϑ hϑ a i =>
    hUp_eq (Ω p) (sin p.2) (W p) (H p) (pE H p) (pC H p) (sin ϑ) (cos ϑ) (hΩ0 p hq) (hstrip p hq) hϑ a i
  have dO := diff_of_C2 hU hΩ hp
  have dy := diff_of_C1 hU (pE_C1 hU hH) hp
  have dz := diff_of_C1 hU (pC_C1 hU hH) hp
  have nt : ∀ᶠ σ in 𝓝 η, ((σ, χ) : ℝ × ℝ) ∈ U := (line_E χ η).continuousAt.eventually (hU.mem_nhds hp)
  have nx : ∀ᶠ σ in 𝓝 χ, ((η, σ) : ℝ × ℝ) ∈ U := (line_C η χ).continuousAt.eventually (hU.mem_nhds hp)
  have nθ : ∀ᶠ σ in 𝓝 θ, sin σ ≠ 0 := Real.continuous_sin.continuousAt.eventually_ne hs
  have hT : deriv (fun σ => hUp Ω W H (σ, χ) θ a 0) η
      = (![0, 0, -(((2 * Ω (η, χ) * pE Ω (η, χ)) * sin χ ^ 2 * pE H (η, χ)
          + Ω (η, χ) ^ 2 * sin χ ^ 2 * pE (pE H) (η, χ)) * sin θ)] : Fin 3 → ℝ) a := by
    have e : (fun σ => hUp Ω W H (σ, χ) θ a 0) =ᶠ[𝓝 η] fun σ => hTab (Ω (σ, χ)) (sin χ) (W (σ, χ)) (H (σ, χ))
        (pE H (σ, χ)) (pC H (σ, χ)) (sin θ) a 0 := by
      filter_upwards [nt] with σ hσ
      exact tab (σ, χ) hσ θ hs a 0
    rw [e.deriv_eq]
    refine HasDerivAt.deriv ?_
    fin_cases a
    · exact hasDerivAt_const η (0 : ℝ)
    · exact hasDerivAt_const η (0 : ℝ)
    · have k := ((((line_pE dO).mul (line_pE dO)).mul_const (sin χ ^ 2)).mul (line_pE dy)).mul_const (sin θ)
      have e2 : (fun σ => -(Ω (σ, χ) ^ 2 * sin χ ^ 2 * pE H (σ, χ) * sin θ))
          = fun σ => -(Ω (σ, χ) * Ω (σ, χ) * sin χ ^ 2 * pE H (σ, χ) * sin θ) := funext fun σ => by rw [sq (Ω (σ, χ))]
      show HasDerivAt (fun σ => -(Ω (σ, χ) ^ 2 * sin χ ^ 2 * pE H (σ, χ) * sin θ))
        (-(((2 * Ω (η, χ) * pE Ω (η, χ)) * sin χ ^ 2 * pE H (η, χ)
          + Ω (η, χ) ^ 2 * sin χ ^ 2 * pE (pE H) (η, χ)) * sin θ)) η
      rw [e2]
      exact k.neg.congr_deriv (by ring1)
  have hX : deriv (fun σ => hUp Ω W H (η, σ) θ a 1) χ
      = (![0, 0, (((2 * Ω (η, χ) * pC Ω (η, χ)) * sin χ ^ 2 + Ω (η, χ) ^ 2 * (2 * sin χ * cos χ)) * pC H (η, χ)
          + Ω (η, χ) ^ 2 * sin χ ^ 2 * pC (pC H) (η, χ)) * sin θ] : Fin 3 → ℝ) a := by
    have e : (fun σ => hUp Ω W H (η, σ) θ a 1) =ᶠ[𝓝 χ] fun σ => hTab (Ω (η, σ)) (sin σ) (W (η, σ)) (H (η, σ))
        (pE H (η, σ)) (pC H (η, σ)) (sin θ) a 1 := by
      filter_upwards [nx] with σ hσ
      exact tab (η, σ) hσ θ hs a 1
    rw [e.deriv_eq]
    refine HasDerivAt.deriv ?_
    fin_cases a
    · exact hasDerivAt_const χ (0 : ℝ)
    · exact hasDerivAt_const χ (0 : ℝ)
    · have hsn := Real.hasDerivAt_sin χ
      have k := ((((line_pC dO).mul (line_pC dO)).mul (hsn.mul hsn)).mul (line_pC dz)).mul_const (sin θ)
      have e2 : (fun σ => Ω (η, σ) ^ 2 * sin σ ^ 2 * pC H (η, σ) * sin θ)
          = fun σ => Ω (η, σ) * Ω (η, σ) * (sin σ * sin σ) * pC H (η, σ) * sin θ :=
        funext fun σ => by rw [sq (Ω (η, σ)), sq (sin σ)]
      show HasDerivAt (fun σ => Ω (η, σ) ^ 2 * sin σ ^ 2 * pC H (η, σ) * sin θ)
        ((((2 * Ω (η, χ) * pC Ω (η, χ)) * sin χ ^ 2 + Ω (η, χ) ^ 2 * (2 * sin χ * cos χ)) * pC H (η, χ)
          + Ω (η, χ) ^ 2 * sin χ ^ 2 * pC (pC H) (η, χ)) * sin θ) χ
      rw [e2]
      exact k.congr_deriv (by ring1)
  have hTh : deriv (fun σ => hUp Ω W H (η, χ) σ a 2) θ
      = (![0, -(Ω (η, χ) ^ 2 * (W (η, χ) * H (η, χ)) * cos θ), 0] : Fin 3 → ℝ) a := by
    have e : (fun σ => hUp Ω W H (η, χ) σ a 2) =ᶠ[𝓝 θ] fun σ => hTab (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ))
        (pE H (η, χ)) (pC H (η, χ)) (sin σ) a 2 := by
      filter_upwards [nθ] with σ hσ
      exact tab (η, χ) hp σ hσ a 2
    rw [e.deriv_eq]
    refine HasDerivAt.deriv ?_
    fin_cases a
    · exact hasDerivAt_const θ (0 : ℝ)
    · exact ((Real.hasDerivAt_sin θ).const_mul (Ω (η, χ) ^ 2 * (W (η, χ) * H (η, χ)))).neg
    · exact hasDerivAt_const θ (0 : ℝ)
  have hφ : deriv (fun _ : ℝ => hUp Ω W H (η, χ) θ a 3) φ = 0 := deriv_const φ _
  have tp := fun (d : Fin 3) (μ : Fin 4) => tab (η, χ) hp θ hs d μ
  unfold higgsRes
  rw [hT, hX, hTh, hφ]
  simp only [tp, Fin.sum_univ_four, Fin.sum_univ_three]
  unfold eqH
  clear hT hX hTh hφ tp tab dO dy dz nt nx nθ
  try dsimp only
  generalize pE (pE H) (η, χ) = Hee
  generalize pC (pC H) (η, χ) = Hcc
  generalize pE H (η, χ) = He
  generalize pC H (η, χ) = Hc
  generalize pE Ω (η, χ) = Oe
  generalize pC Ω (η, χ) = Oc
  generalize H (η, χ) = H0
  generalize W (η, χ) = W0
  generalize Ω (η, χ) = O
  generalize sin χ = S
  generalize cos χ = C
  generalize sin θ = u
  generalize cos θ = c
  fin_cases a
  · show 0 + 0 + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u))) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u))) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u)))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u))) + (((0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * (W0 * H0) * u)) + (1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (W0 * u) * (0) + (1 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (O ^ 2 * (W0 * H0)) + (-1 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0))))
      - O ^ 4 * S ^ 2 * u * (lam * (H0 ^ 2 - v ^ 2)) * 0
      = 0
    ring1
  · show 0 + 0 + -(O ^ 2 * (W0 * H0) * c) + 0
      + ((((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u))) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u))) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u)))) + (((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u))) + (((0 : ℝ) * (W0) * (0) + (0 : ℝ) * (W0) * (-(O ^ 2 * (W0 * H0) * u)) + (-1 : ℝ) * (W0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (0) * (0)) + ((1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (0) * (0) + (-1 : ℝ) * (0) * (0)) + ((0 : ℝ) * (W0 * u) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0)) + ((1 : ℝ) * (c) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0))))
      - O ^ 4 * S ^ 2 * u * (lam * (H0 ^ 2 - v ^ 2)) * 0
      = 0
    ring1
  · show -(((2 * O * Oe) * S ^ 2 * He + O ^ 2 * S ^ 2 * Hee) * u) + (((2 * O * Oc) * S ^ 2 + O ^ 2 * (2 * S * C)) * Hc + O ^ 2 * S ^ 2 * Hcc) * u + 0 + 0
      + ((((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u))) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u))) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * S ^ 2 * He * u)))) + (((0 : ℝ) * (0) * (0) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (O ^ 2 * S ^ 2 * Hc * u))) + (((0 : ℝ) * (W0) * (0) + (1 : ℝ) * (W0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (W0) * (0)) + ((-1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (0) * (0)) + ((0 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (-(O ^ 2 * (W0 * H0) * u)) + (0 : ℝ) * (0) * (0))) + (((0 : ℝ) * (0) * (O ^ 2 * (W0 * H0)) + (1 : ℝ) * (0) * (0) + (0 : ℝ) * (0) * (0)) + ((-1 : ℝ) * (W0 * u) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (W0 * u) * (0) + (0 : ℝ) * (W0 * u) * (0)) + ((0 : ℝ) * (c) * (O ^ 2 * (W0 * H0)) + (0 : ℝ) * (c) * (0) + (0 : ℝ) * (c) * (0))))
      - O ^ 4 * S ^ 2 * u * (lam * (H0 ^ 2 - v ^ 2)) * H0
      = u * (-((2 * O * Oe) * S ^ 2 * He + O ^ 2 * S ^ 2 * Hee) + ((2 * O * Oc) * S ^ 2 + O ^ 2 * (2 * S * C)) * Hc + O ^ 2 * S ^ 2 * Hcc - 2 * O ^ 2 * W0 ^ 2 * H0 - lam * O ^ 4 * S ^ 2 * (H0 ^ 2 - v ^ 2) * H0)
    ring1

/-! ### 縮約の無矛盾性 -/

/-- Einstein–Yang–Mills–Higgs の方程式の全成分（定義）：球面のすべての点（極を除く）で、
    Einstein 16、Yang–Mills 12、Higgs 3 の成分 -/
def FullEYMH (G g lam v : ℝ) (Ω W H : ℝ × ℝ → ℝ) (η χ : ℝ) : Prop :=
  ∀ θ φ : ℝ, sin θ ≠ 0 →
    (∀ i j, einStrip Ω (η, χ) θ i j = 8 * π * G *
      (ymT (diagMetric (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
          (diagInv (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
          (ymF (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) (cos θ)) i j / g ^ 2
        + tPhi (diagMetric (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
          (diagInv (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ))) lam v
          (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)) (sin θ) (cos θ) i j)) ∧
    (∀ a ν, ymhRes g Ω W H η χ θ φ a ν = 0) ∧ ∀ a, higgsRes lam v Ω W H η χ θ φ a = 0

/-- 縮約した Einstein 方程式の四成分（定義）。`num_ij` は Yang–Mills までの残差の分子、右辺は Higgs の応力 -/
def RedEinstein (G l lam v : ℝ) (Ω W H : ℝ × ℝ → ℝ) (η χ : ℝ) : Prop :=
  num00 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
    = 8 * π * G * (pE H (η, χ) ^ 2 + Ω (η, χ) ^ 2 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))) ∧
  num01 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2 = 8 * π * G * (pE H (η, χ) * pC H (η, χ)) ∧
  num11 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
    = 8 * π * G * (pC H (η, χ) ^ 2 - Ω (η, χ) ^ 2 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))) ∧
  num22 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
    = 8 * π * G * (W (η, χ) ^ 2 * H (η, χ) ^ 2 - (Ω (η, χ) * sin χ) ^ 2 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)))

/-- 縮約の無矛盾性（定理・重）：31 成分の全体 ⇔ E_W = 0、E_H = 0 と Einstein の四成分。
    仮定：開集合 U（帯の中）の上で Ω, W, H は C² 級、Ω ≠ 0、g ≠ 0、ℓ² = 4πG/g² -/
theorem higgs_reduction (hU : IsOpen U) (hstrip : ∀ p ∈ U, sin p.2 ≠ 0) (G g lam v l : ℝ) (hg : g ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) {Ω W H : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω U) (hW : ContDiffOn ℝ 2 W U)
    (hH : ContDiffOn ℝ 2 H U) (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U) :
    FullEYMH G g lam v Ω W H η χ ↔
      (eqW g Ω W H (η, χ) = 0 ∧ eqH lam v Ω W H (η, χ) = 0 ∧ RedEinstein G l lam v Ω W H η χ) := by
  have hO : Ω (η, χ) ≠ 0 := hΩ0 (η, χ) hp
  have hS : sin χ ≠ 0 := hstrip (η, χ) hp
  have hr : areaR Ω (η, χ) = Ω (η, χ) * sin χ := rfl
  have h2 : 8 * π * G / g ^ 2 = 2 * l ^ 2 := by
    rw [hl]
    ring1
  -- Einstein の各成分：残差 = Higgs の応力
  have key : ∀ θ : ℝ, sin θ ≠ 0 → ∀ i j, (einStrip Ω (η, χ) θ i j = 8 * π * G *
      (ymT (diagMetric (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
          (diagInv (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
          (ymF (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) (cos θ)) i j / g ^ 2
        + tPhi (diagMetric (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ)))
          (diagInv (sphH (Ω (η, χ)) (Ω (η, χ)) (areaR Ω (η, χ)) (sin θ))) lam v
          (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)) (sin θ) (cos θ) i j)) ↔
      resT l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) i j = 8 * π * G * (kinTab (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)) (sin θ) i j
        - diagMetric (sphH (Ω (η, χ)) (Ω (η, χ)) (Ω (η, χ) * sin χ) (sin θ)) i j * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))) := by
    intro θ hs i j
    have e1 := eymRes_eq hU l (W := W) hΩ hp hS hs hO i j
    have e2 := tPhi_eq lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)) (sin θ) (cos θ)
      hO hS hs i j
    unfold eymRes at e1
    rw [hr] at e1
    rw [hr, ← e1, ← e2]
    generalize ymT _ _ _ i j = y
    generalize tPhi _ _ _ _ _ _ _ _ _ _ i j = t
    generalize einStrip Ω (η, χ) θ i j = x
    have e3 : 8 * π * G * (y / g ^ 2 + t) = 2 * l ^ 2 * y + 8 * π * G * t := by
      rw [← h2]
      ring1
    rw [e3]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hθ : sin (π / 2) ≠ 0 := by
      rw [sin_pi_div_two]
      exact one_ne_zero
    obtain ⟨hE, hY, hP⟩ := h (π / 2) 0 hθ
    have w1 : -(eqW g Ω W H (η, χ)) = 0 := (ymh_residual hU hstrip g H hW hΩ0 hp (π / 2) 0 hθ 1 3).symm.trans (hY 1 3)
    have w2 : sin (π / 2) * eqH lam v Ω W H (η, χ) = 0 :=
      (higgs_residual hU hstrip lam v W hΩ hH hΩ0 hp (π / 2) 0 hθ 2).symm.trans (hP 2)
    have r := fun i j => (key (π / 2) hθ i j).mp (hE i j)
    refine ⟨neg_eq_zero.mp w1, (mul_eq_zero.mp w2).resolve_left hθ, ?_, ?_, ?_, ?_⟩
    · refine (r 0 0).trans ?_
      show 8 * π * G * (pE H (η, χ) ^ 2 - (-Ω (η, χ) ^ 2) * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))) = _
      ring1
    · refine (r 0 1).trans ?_
      show 8 * π * G * (pE H (η, χ) * pC H (η, χ) - 0 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))) = _
      ring1
    · exact r 1 1
    · exact r 2 2
  · rintro ⟨h1, h2', r00, r01, r11, r22⟩ θ φ hs
    refine ⟨fun i j => (key θ hs i j).mpr ?_, fun a ν => ?_, fun a => ?_⟩
    · have z : (0 : ℝ) = 8 * π * G * (0 - 0 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))) := by ring1
      fin_cases i <;> fin_cases j
      · refine r00.trans ?_
        show _ = 8 * π * G * (pE H (η, χ) ^ 2 - (-Ω (η, χ) ^ 2) * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)))
        ring1
      · refine r01.trans ?_
        show _ = 8 * π * G * (pE H (η, χ) * pC H (η, χ) - 0 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)))
        ring1
      · exact z
      · exact z
      · refine r01.trans ?_
        show _ = 8 * π * G * (pE H (η, χ) * pC H (η, χ) - 0 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)))
        ring1
      · exact r11
      · exact z
      · exact z
      · exact z
      · exact z
      · exact r22
      · exact z
      · exact z
      · exact z
      · exact z
      · show sin θ ^ 2 * (num22 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2)
          = 8 * π * G * (sin θ ^ 2 * (W (η, χ) ^ 2 * H (η, χ) ^ 2) - ((Ω (η, χ) * sin χ) ^ 2 * sin θ ^ 2) * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)))
        rw [r22]
        ring1
    · rw [ymh_residual hU hstrip g H hW hΩ0 hp θ φ hs a ν, h1]
      fin_cases a <;> fin_cases ν
      · rfl
      · rfl
      · show -(sin θ * 0) = 0
        ring1
      · rfl
      · rfl
      · rfl
      · rfl
      · show -(0 : ℝ) = 0
        ring1
      · rfl
      · rfl
      · rfl
      · rfl
    · rw [higgs_residual hU hstrip lam v W hΩ hH hΩ0 hp θ φ hs a, h2']
      fin_cases a
      · rfl
      · rfl
      · exact mul_zero _

end CFT.HiggsConf
