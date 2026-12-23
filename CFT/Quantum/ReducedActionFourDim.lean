/-
  鍵 K1（IX.0）：α の五つの方程式 ⇔ 4 次元の Einstein の 16 成分と Yang–Mills の 12 成分、および IX.0 の組立て。

  計量 −dt² + A²dx² + R²(dθ² + sin²θ dφ²)、ゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ について、
  実際の偏微分から Einstein テンソル（`einSync`）と応力（`CFT.YMAnsatz.ymT`）を計算すると
    G_tt − 2ℓ²T_tt = H/2、G_tx − 2ℓ²T_tx = −A M、G_xx − 2ℓ²T_xx = A²(2e_KT + H/2)、
    G_θθ − 2ℓ²T_θθ = R²(e_Kx + e_KT + H/2)、G_φφ − 2ℓ²T_φφ = sin²θ(同じ)、ほかの成分は 0 = 0。
  Yang–Mills の方程式 ∂_μ(√g F^aμν) + ε_abc A^b_μ √g F^cμν の 12 成分は、
    (a, ν) = (1, θ) で −sin θ e_P、(2, φ) で −e_P、ほかは恒等的に 0。
  したがって、五つの方程式と 4 次元の全成分は同値である（`alpha_iff_four_dim`）。
  `ix0_headline` は、作用の停留 ⇔ 五つの方程式 ⇔ 4 次元の全成分 をまとめる。
  球対称な変分だけで 4 次元の全成分が出る（対称臨界性）ことも、一般の定理を使わずに確かめたことになる。
  仮定：A, R, W は C² 級、A, R > 0、G, g, ℓ ≠ 0、ℓ² = 4πG/g²。
-/
import CFT.Quantum.ReducedFirstVariation

namespace CFT.ReducedAction

open Real Set Filter Topology CFT.DiagonalMetricCurvature CFT.DAlembert CFT.NeckIsometry CFT.YMAnsatz

variable {U : Set (ℝ × ℝ)}

/-- 同期ゲージの計量の Einstein テンソル G_ij（定義）。A, R の実際の偏微分から計算する -/
noncomputable def einSync (A R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let J := sphJet 1 (A p) (R p) (sin θ) (cos θ) 0 0 (pE A p) (pC A p) (pE R p) (pC R p)
    0 0 0 (pE (pE A) p) (pE (pC A) p) (pC (pC A) p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p)
  einsteinOf (diagMetric (sphH 1 (A p) (R p) (sin θ))) (diagInv (sphH 1 (A p) (R p) (sin θ))) J.chr2 J.dchr2

/-- 同期ゲージの Yang–Mills の応力（g² 倍、定義） -/
noncomputable def tymSync (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ymT (diagMetric (sphH 1 (A p) (R p) (sin θ))) (diagInv (sphH 1 (A p) (R p) (sin θ)))
    (ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ))

/-! ### 応力の 16 成分 -/

/-- F^a_ik F^a_j^k の表（定義、N = 1） -/
noncomputable def kSync (A R W Wt Wx u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![2 * Wt ^ 2 * R⁻¹ ^ 2, 2 * Wt * Wx * R⁻¹ ^ 2, 0, 0],
    ![2 * Wt * Wx * R⁻¹ ^ 2, 2 * Wx ^ 2 * R⁻¹ ^ 2, 0, 0],
    ![0, 0, (-(Wt ^ 2) + Wx ^ 2 * A⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2), 0],
    ![0, 0, 0, u ^ 2 * (-(Wt ^ 2) + Wx ^ 2 * A⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2)]]

/-- 計算（中）：F^a_ik F^a_j^k の 16 成分。仮定：sin θ ≠ 0 -/
theorem ymK_sync (A R W Wt Wx u v : ℝ) (hu0 : u ≠ 0) (i j : Fin 4) :
    ymK (diagInv (sphH 1 A R u)) (ymF W Wt Wx u v) i j = kSync A R W Wt Wx u i j := by
  have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hF : ymF W Wt Wx u v = ymFt W Wt Wx u := by
    funext a i j
    exact ymF_eq W Wt Wx u v a i j
  rw [hF, ymK_diag]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (Wt) * (Wt) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wt * u) * (Wt * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 2 * Wt ^ 2 * R⁻¹ ^ 2
    linear_combination (Wt^2*R⁻¹^2*(u⁻¹*u + 1)) * hu
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (Wt) * (Wx) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wt * u) * (Wx * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 2 * Wt * Wx * R⁻¹ ^ 2
    linear_combination (Wt*Wx*R⁻¹^2*(u⁻¹*u + 1)) * hu
  · show ((-1 ^ 2)⁻¹ * (0) * (-Wt) + (A ^ 2)⁻¹ * (0) * (-Wx) + (R ^ 2)⁻¹ * (Wt) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wt * u) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (-((1 - W ^ 2) * u))) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (Wt) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (-(Wt * u)) + (A ^ 2)⁻¹ * (0) * (-(Wx * u)) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wt * u) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * ((1 - W ^ 2) * u) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (Wx) * (Wt) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wx * u) * (Wt * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 2 * Wt * Wx * R⁻¹ ^ 2
    linear_combination (Wt*Wx*R⁻¹^2*(u⁻¹*u + 1)) * hu
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (Wx) * (Wx) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wx * u) * (Wx * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 2 * Wx ^ 2 * R⁻¹ ^ 2
    linear_combination (Wx^2*R⁻¹^2*(u⁻¹*u + 1)) * hu
  · show ((-1 ^ 2)⁻¹ * (0) * (-Wt) + (A ^ 2)⁻¹ * (0) * (-Wx) + (R ^ 2)⁻¹ * (Wx) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wx * u) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (-((1 - W ^ 2) * u))) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (Wx) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (-(Wt * u)) + (A ^ 2)⁻¹ * (0) * (-(Wx * u)) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (Wx * u) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * ((1 - W ^ 2) * u) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (-Wt) * (0) + (A ^ 2)⁻¹ * (-Wx) * (0) + (R ^ 2)⁻¹ * (0) * (Wt) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (Wt * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (-((1 - W ^ 2) * u)) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (-Wt) * (0) + (A ^ 2)⁻¹ * (-Wx) * (0) + (R ^ 2)⁻¹ * (0) * (Wx) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (Wx * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (-((1 - W ^ 2) * u)) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (-Wt) * (-Wt) + (A ^ 2)⁻¹ * (-Wx) * (-Wx) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (-((1 - W ^ 2) * u)) * (-((1 - W ^ 2) * u))) = (-(Wt ^ 2) + Wx ^ 2 * A⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2)
    linear_combination (R⁻¹^2*(W - 1)^2*(W + 1)^2*(u⁻¹*u + 1)) * hu
  · show ((-1 ^ 2)⁻¹ * (-Wt) * (0) + (A ^ 2)⁻¹ * (-Wx) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (-(Wt * u)) + (A ^ 2)⁻¹ * (0) * (-(Wx * u)) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * ((1 - W ^ 2) * u) + (R ^ 2 * u ^ 2)⁻¹ * (-((1 - W ^ 2) * u)) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (Wt) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (-(Wt * u)) * (0) + (A ^ 2)⁻¹ * (-(Wx * u)) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (Wt * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * ((1 - W ^ 2) * u) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (Wx) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (-(Wt * u)) * (0) + (A ^ 2)⁻¹ * (-(Wx * u)) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (Wx * u)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * ((1 - W ^ 2) * u) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (-Wt) + (A ^ 2)⁻¹ * (0) * (-Wx) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (-(Wt * u)) * (0) + (A ^ 2)⁻¹ * (-(Wx * u)) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * ((1 - W ^ 2) * u) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (-((1 - W ^ 2) * u))) = 0
    ring1
  · show ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (-(Wt * u)) * (-(Wt * u)) + (A ^ 2)⁻¹ * (-(Wx * u)) * (-(Wx * u)) + (R ^ 2)⁻¹ * (0) * (0) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) + ((-1 ^ 2)⁻¹ * (0) * (0) + (A ^ 2)⁻¹ * (0) * (0) + (R ^ 2)⁻¹ * ((1 - W ^ 2) * u) * ((1 - W ^ 2) * u) + (R ^ 2 * u ^ 2)⁻¹ * (0) * (0)) = u ^ 2 * (-(Wt ^ 2) + Wx ^ 2 * A⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2)
    ring1

/-- 応力の表（定義、N = 1） -/
noncomputable def tSync (A R W Wt Wx u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![(Wt ^ 2 + Wx ^ 2 * A⁻¹ ^ 2) * R⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 / 2, 2 * Wt * Wx * R⁻¹ ^ 2, 0, 0],
    ![2 * Wt * Wx * R⁻¹ ^ 2, A ^ 2 * ((Wt ^ 2 + Wx ^ 2 * A⁻¹ ^ 2) * R⁻¹ ^ 2 - (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 / 2), 0, 0],
    ![0, 0, (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2 / 2, 0],
    ![0, 0, 0, u ^ 2 * ((1 - W ^ 2) ^ 2 * R⁻¹ ^ 2 / 2)]]

/-- 計算（中）：応力の 16 成分。仮定：A, R, sin θ ≠ 0 -/
theorem ymT_sync (A R W Wt Wx u v : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) (hu0 : u ≠ 0) (i j : Fin 4) :
    ymT (diagMetric (sphH 1 A R u)) (diagInv (sphH 1 A R u)) (ymF W Wt Wx u v) i j = tSync A R W Wt Wx u i j := by
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  unfold ymT
  rw [ymK_sync A R W Wt Wx u v hu0, ymFsq_general 1 A R W Wt Wx u v one_ne_zero hA0 hR0 hu0]
  fin_cases i <;> fin_cases j
  · show 2 * Wt ^ 2 * R⁻¹ ^ 2 - 1 / 4 * (-1 ^ 2) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = (Wt ^ 2 + Wx ^ 2 * A⁻¹ ^ 2) * R⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 / 2
    ring1
  · show 2 * Wt * Wx * R⁻¹ ^ 2 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 2 * Wt * Wx * R⁻¹ ^ 2
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 2 * Wt * Wx * R⁻¹ ^ 2 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 2 * Wt * Wx * R⁻¹ ^ 2
    ring1
  · show 2 * Wx ^ 2 * R⁻¹ ^ 2 - 1 / 4 * (A ^ 2) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = A ^ 2 * ((Wt ^ 2 + Wx ^ 2 * A⁻¹ ^ 2) * R⁻¹ ^ 2 - (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 / 2)
    linear_combination (-2*A*Wx^2*A⁻¹*R⁻¹^2 - 2*Wx^2*R⁻¹^2) * hAi
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show (-(Wt ^ 2) + Wx ^ 2 * A⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2) - 1 / 4 * (R ^ 2) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2 / 2
    linear_combination (R*Wt^2*R⁻¹ - R*Wx^2*A⁻¹^2*R⁻¹ + R*R⁻¹^3*(-W^4/2 + W^2 - 1/2) + Wt^2 - Wx^2*A⁻¹^2 + R⁻¹^2*(-W^4/2 + W^2 - 1/2)) * hRi
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show 0 - 1 / 4 * (0) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = 0
    ring1
  · show u ^ 2 * (-(Wt ^ 2) + Wx ^ 2 * A⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2) - 1 / 4 * (R ^ 2 * u ^ 2) * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / 1 ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = u ^ 2 * ((1 - W ^ 2) ^ 2 * R⁻¹ ^ 2 / 2)
    linear_combination (R*Wt^2*R⁻¹*u^2 - R*Wx^2*A⁻¹^2*R⁻¹*u^2 + R*R⁻¹^3*(-W^4*u^2/2 + W^2*u^2 - u^2/2) + Wt^2*u^2 - Wx^2*A⁻¹^2*u^2 +
      R⁻¹^2*(-W^4*u^2/2 + W^2*u^2 - u^2/2)) * hRi

/-! ### Einstein 方程式の 16 成分 -/

/-- 計算（重）：Einstein の成分（tt）と α の五つの式（展開した値）の関係。仮定：A, R ≠ 0 -/
theorem alg_einstein_tt (l A At Ax Att R Rt Rx Rtt Rtx Rxx W Wt Wx Wtt Wxx : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    (A ^ 3 * 1 ^ 2 + A ^ 3 * Rt ^ 2 + 2 * A ^ 2 * At * R * Rt - 2 * A * 1 ^ 2 * R * Rxx - A * 1 ^ 2 * Rx ^ 2
        + 2 * Ax * 1 ^ 2 * R * Rx) / (A ^ 3 * R ^ 2)
        - 2 * l ^ 2 * ((Wt ^ 2 + Wx ^ 2 * A⁻¹ ^ 2) * R⁻¹ ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 / 2) = (-4*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 + 4*At*Rt*A⁻¹*R⁻¹ + 2*Ax*R*Rx*A⁻¹^3*R⁻¹^2 + 2*Ax*Rx*A⁻¹^3*R⁻¹ - 2*R*Rxx*A⁻¹^2*R⁻¹^2 + 2*Rt^2*R⁻¹^2 - 2*Rx^2*A⁻¹^2*R⁻¹^2 - 2*Rxx*A⁻¹^2*R⁻¹ - 2*W^4*R⁻¹^4*l^2 + 4*W^2*R⁻¹^4*l^2 - 4*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - 2*R⁻¹^4*l^2 + 2*R⁻¹^2) / 2 := by
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (A^2*A⁻¹^2*R⁻¹^2*(Rt^2 + 1) + 2*A*At*R*Rt*A⁻¹^2*R⁻¹^2 + A*A⁻¹*R⁻¹^2*(Rt^2 + 2*Wt^2*l^2 + 1) +
      2*At*R*Rt*A⁻¹*R⁻¹^2 - 2*R*Rxx*A⁻¹^2*R⁻¹^2 - Rx^2*A⁻¹^2*R⁻¹^2 + R⁻¹^2*(Rt^2 + 2*Wt^2*l^2 + 1)) * hAi + (2*At*Rt*A⁻¹*R⁻¹ + Ax*Rx*A⁻¹^3*R⁻¹ - Rxx*A⁻¹^2*R⁻¹) * hRi

/-- 計算（重）：Einstein の成分（tx）と α の五つの式（展開した値）の関係。仮定：A, R ≠ 0 -/
theorem alg_einstein_tx (l A At Ax Att R Rt Rx Rtt Rtx Rxx W Wt Wx Wtt Wxx : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    -2 * (A * 1 * Rtx - A * 0 * Rt - At * 1 * Rx) / (A * 1 * R)
        - 2 * l ^ 2 * (2 * Wt * Wx * R⁻¹ ^ 2) = -(A * (4*A*Wt*Wx*A⁻¹^2*R⁻¹^2*l^2 - 2*At*Rx*A⁻¹^2*R⁻¹ + 2*Rtx*A⁻¹*R⁻¹)) := by
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (4*A*Wt*Wx*A⁻¹*R⁻¹^2*l^2 - 2*At*Rx*A⁻¹*R⁻¹ + 4*Wt*Wx*R⁻¹^2*l^2) * hAi

/-- 計算（重）：Einstein の成分（xx）と α の五つの式（展開した値）の関係。仮定：A, R ≠ 0 -/
theorem alg_einstein_xx (l A At Ax Att R Rt Rx Rtt Rtx Rxx W Wt Wx Wtt Wxx : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    -(A ^ 2 * 1 ^ 3 + 2 * A ^ 2 * 1 * R * Rtt + A ^ 2 * 1 * Rt ^ 2 - 2 * A ^ 2 * 0 * R * Rt - 1 ^ 3 * Rx ^ 2
        - 2 * 1 ^ 2 * 0 * R * Rx) / (1 ^ 3 * R ^ 2)
        - 2 * l ^ 2 * (A ^ 2 * ((Wt ^ 2 + Wx ^ 2 * A⁻¹ ^ 2) * R⁻¹ ^ 2 - (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 / 2)) = A ^ 2 * (2 * (-At*Rt*A⁻¹*R⁻¹ - Ax*R*Rx*A⁻¹^3*R⁻¹^2 + R*Rxx*A⁻¹^2*R⁻¹^2 - Rt^2*R⁻¹^2 - Rtt*R⁻¹ + Rx^2*A⁻¹^2*R⁻¹^2 + W^4*R⁻¹^4*l^2 - 2*W^2*R⁻¹^4*l^2 + R⁻¹^4*l^2 - R⁻¹^2) + (-4*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 + 4*At*Rt*A⁻¹*R⁻¹ + 2*Ax*R*Rx*A⁻¹^3*R⁻¹^2 + 2*Ax*Rx*A⁻¹^3*R⁻¹ - 2*R*Rxx*A⁻¹^2*R⁻¹^2 + 2*Rt^2*R⁻¹^2 - 2*Rx^2*A⁻¹^2*R⁻¹^2 - 2*Rxx*A⁻¹^2*R⁻¹ - 2*W^4*R⁻¹^4*l^2 + 4*W^2*R⁻¹^4*l^2 - 4*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - 2*R⁻¹^4*l^2 + 2*R⁻¹^2) / 2) := by
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (2*A^3*Wt^2*A⁻¹*R⁻¹^2*l^2 + 2*A^2*Wt^2*R⁻¹^2*l^2 + A*Ax*R*Rx*A⁻¹^2*R⁻¹^2 - A*Ax*Rx*A⁻¹^2*R⁻¹ -
      A*R*Rxx*A⁻¹*R⁻¹^2 - A*Rx^2*A⁻¹*R⁻¹^2 + A*Rxx*A⁻¹*R⁻¹ + Ax*R*Rx*A⁻¹*R⁻¹^2 - Ax*Rx*A⁻¹*R⁻¹ - R*Rxx*R⁻¹^2 -
      Rx^2*R⁻¹^2 + Rxx*R⁻¹) * hAi + (-2*A^2*Rtt*R⁻¹ + Ax*Rx*A⁻¹*R⁻¹ - Rxx*R⁻¹) * hRi

/-- 計算（重）：Einstein の成分（th）と α の五つの式（展開した値）の関係。仮定：A, R ≠ 0 -/
theorem alg_einstein_th (l A At Ax Att R Rt Rx Rtt Rtx Rxx W Wt Wx Wtt Wxx : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    -R * (A ^ 3 * 1 * Rtt - A ^ 3 * 0 * Rt + A ^ 2 * At * 1 * Rt - A ^ 2 * At * 0 * R + A ^ 2 * Att * 1 * R - A * 1 ^ 3 * Rxx
        - A * 1 ^ 2 * 0 * Rx - A * 1 ^ 2 * 0 * R + Ax * 1 ^ 3 * Rx + Ax * 1 ^ 2 * 0 * R) / (A ^ 3 * 1 ^ 3)
        - 2 * l ^ 2 * ((1 - W ^ 2) ^ 2 * R⁻¹ ^ 2 / 2) = R ^ 2 * ((2*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 - 2*At*Rt*A⁻¹*R⁻¹ - Att*A⁻¹ - 2*Ax*Rx*A⁻¹^3*R⁻¹ + 2*Rxx*A⁻¹^2*R⁻¹ - W^4*R⁻¹^4*l^2 + 2*W^2*R⁻¹^4*l^2 + 2*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - R⁻¹^4*l^2) + (-At*Rt*A⁻¹*R⁻¹ - Ax*R*Rx*A⁻¹^3*R⁻¹^2 + R*Rxx*A⁻¹^2*R⁻¹^2 - Rt^2*R⁻¹^2 - Rtt*R⁻¹ + Rx^2*A⁻¹^2*R⁻¹^2 + W^4*R⁻¹^4*l^2 - 2*W^2*R⁻¹^4*l^2 + R⁻¹^4*l^2 - R⁻¹^2) + (-4*A^2*Wt^2*A⁻¹^2*R⁻¹^2*l^2 + 4*At*Rt*A⁻¹*R⁻¹ + 2*Ax*R*Rx*A⁻¹^3*R⁻¹^2 + 2*Ax*Rx*A⁻¹^3*R⁻¹ - 2*R*Rxx*A⁻¹^2*R⁻¹^2 + 2*Rt^2*R⁻¹^2 - 2*Rx^2*A⁻¹^2*R⁻¹^2 - 2*Rxx*A⁻¹^2*R⁻¹ - 2*W^4*R⁻¹^4*l^2 + 4*W^2*R⁻¹^4*l^2 - 4*Wx^2*A⁻¹^2*R⁻¹^2*l^2 - 2*R⁻¹^4*l^2 + 2*R⁻¹^2) / 2) := by
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (-A^2*R*Rtt*A⁻¹^2 - A*At*R*Rt*A⁻¹^2 - A*Att*R^2*A⁻¹^2 - A*R*Rtt*A⁻¹ - At*R*Rt*A⁻¹ - Att*R^2*A⁻¹ - R*Rtt +
      R*Rxx*A⁻¹^2) * hAi + (At*R*Rt*A⁻¹ + Ax*R*Rx*A⁻¹^3 + R*Rtt - R*Rxx*A⁻¹^2 + R*R⁻¹^3*(W^4*l^2 - 2*W^2*l^2 + l^2) + R⁻¹^2*(W^4*l^2 -
      2*W^2*l^2 + l^2)) * hRi


/-- 定理（重）：Einstein の 16 成分の残差は、H, M, e_Kx, e_KT の一次結合。
    仮定：C² 級、A, R, sin θ ≠ 0 -/
theorem einstein_residual (hU : IsOpen U) (l : ℝ) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U) {p : ℝ × ℝ} (hp : p ∈ U) (hA0 : A p ≠ 0) (hR0 : R p ≠ 0)
    (θ : ℝ) (hs : sin θ ≠ 0) (i j : Fin 4) :
    einSync A R p θ i j - 2 * l ^ 2 * tymSync A R W p θ i j
      = (![![aH l A R W p / 2, -(A p * aM l A R W p), 0, 0],
          ![-(A p * aM l A R W p), A p ^ 2 * (2 * aT l A R W p + aH l A R W p / 2), 0, 0],
          ![0, 0, R p ^ 2 * (aX l A R W p + aT l A R W p + aH l A R W p / 2), 0],
          ![0, 0, 0, sin θ ^ 2 * (R p ^ 2 * (aX l A R W p + aT l A R W p + aH l A R W p / 2))]]
          : Fin 4 → Fin 4 → ℝ) i j := by
  have hE : einSync A R p θ = _ := einsteinOf_sphJet 1 (A p) (R p) (sin θ) (cos θ) 0 0 (pE A p) (pC A p) (pE R p)
    (pC R p) 0 0 0 (pE (pE A) p) (pE (pC A) p) (pC (pC A) p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p)
    one_ne_zero hA0 hR0 hs
  have hT : tymSync A R W p θ i j = tSync (A p) (R p) (W p) (pE W p) (pC W p) (sin θ) i j :=
    ymT_sync _ _ _ _ _ _ _ hA0 hR0 hs i j
  obtain ⟨u1, u2, u3, u4, u5⟩ := alpha_values hU l hA hR hW hp hA0 hR0
  have e1 := alg_einstein_tt l (A p) (pE A p) (pC A p) (pE (pE A) p) (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p) (W p) (pE W p) (pC W p) (pE (pE W) p) (pC (pC W) p) hA0 hR0
  have e2 := alg_einstein_tx l (A p) (pE A p) (pC A p) (pE (pE A) p) (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p) (W p) (pE W p) (pC W p) (pE (pE W) p) (pC (pC W) p) hA0 hR0
  have e3 := alg_einstein_xx l (A p) (pE A p) (pC A p) (pE (pE A) p) (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p) (W p) (pE W p) (pC W p) (pE (pE W) p) (pC (pC W) p) hA0 hR0
  have e4 := alg_einstein_th l (A p) (pE A p) (pC A p) (pE (pE A) p) (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p) (W p) (pE W p) (pC W p) (pE (pE W) p) (pC (pC W) p) hA0 hR0
  rw [hE, hT, u1, u2, u4, u5]
  fin_cases i <;> fin_cases j
  · exact e1
  · exact e2
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact e2
  · exact e3
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact e4
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · exact by show (0 : ℝ) - 2 * l ^ 2 * 0 = 0; ring1
  · have e : ∀ x y z : ℝ, x - 2 * l ^ 2 * y = z → sin θ ^ 2 * x - 2 * l ^ 2 * (sin θ ^ 2 * y) = sin θ ^ 2 * z := by
      intro x y z h
      linear_combination sin θ ^ 2 * h
    exact e _ _ _ e4

/-! ### Yang–Mills 方程式の 12 成分 -/

/-- √g F^aμν（定義、√g = AR² sin θ、添字は逆計量で上げる）。(t, x) は p、角度は θ -/
noncomputable def ymUp (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  A p * R p ^ 2 * sin θ * ((sphH 1 (A p) (R p) (sin θ) μ)⁻¹ * (sphH 1 (A p) (R p) (sin θ) ν)⁻¹
    * ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ) a μ ν)

/-- √g F^aμν の表（定義）。y = AW_t、z = W_x/A、k = A(1 − W²)/R²、u = sin θ -/
def yTab (y z k u : ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, -(y * u), 0], ![0, 0, z * u, 0], ![y * u, -(z * u), 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, -y], ![0, 0, 0, z], ![0, 0, 0, 0], ![y, -z, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -k], ![0, 0, k, 0]]]

/-- 計算（重）：√g F^aμν の 48 成分。仮定：A, R, sin θ ≠ 0 -/
theorem ymUp_eq (A R W Wt Wx u v : ℝ) (hA0 : A ≠ 0) (hR0 : R ≠ 0) (hu0 : u ≠ 0) (a : Fin 3) (μ ν : Fin 4) :
    A * R ^ 2 * u * ((sphH 1 A R u μ)⁻¹ * (sphH 1 A R u ν)⁻¹ * ymF W Wt Wx u v a μ ν)
      = yTab (A * Wt) (Wx * A⁻¹) (A * (1 - W ^ 2) * R⁻¹ ^ 2) u a μ ν := by
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  rw [ymF_eq]
  fin_cases a <;> fin_cases μ <;> fin_cases ν
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (R ^ 2)⁻¹ * (Wt)) = -((A * Wt) * u)
    linear_combination (-A*Wt*u*(R*R⁻¹ + 1)) * hRi
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (R ^ 2)⁻¹ * (Wx)) = (Wx * A⁻¹) * u
    linear_combination (R^2*Wx*A⁻¹*R⁻¹^2*u) * hAi + (Wx*A⁻¹*u*(R*R⁻¹ + 1)) * hRi
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (-Wt)) = (A * Wt) * u
    linear_combination (A*Wt*u*(R*R⁻¹ + 1)) * hRi
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (A ^ 2)⁻¹ * (-Wx)) = -((Wx * A⁻¹) * u)
    linear_combination (-R^2*Wx*A⁻¹*R⁻¹^2*u) * hAi + (-Wx*A⁻¹*u*(R*R⁻¹ + 1)) * hRi
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (Wt * u)) = -(A * Wt)
    linear_combination (-A*Wt*u⁻¹^2*u^2*(R*R⁻¹ + 1)) * hRi + (-A*Wt*(u⁻¹*u + 1)) * hu
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (Wx * u)) = (Wx * A⁻¹)
    linear_combination (R^2*Wx*A⁻¹*R⁻¹^2*u⁻¹^2*u^2) * hAi + (Wx*A⁻¹*u⁻¹^2*u^2*(R*R⁻¹ + 1)) * hRi + (Wx*A⁻¹*(u⁻¹*u + 1)) * hu
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (-(Wt * u))) = (A * Wt)
    linear_combination (A*Wt*u⁻¹^2*u^2*(R*R⁻¹ + 1)) * hRi + (A*Wt*(u⁻¹*u + 1)) * hu
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (A ^ 2)⁻¹ * (-(Wx * u))) = -(Wx * A⁻¹)
    linear_combination (-R^2*Wx*A⁻¹*R⁻¹^2*u⁻¹^2*u^2) * hAi + (-Wx*A⁻¹*u⁻¹^2*u^2*(R*R⁻¹ + 1)) * hRi + (-Wx*A⁻¹*(u⁻¹*u + 1)) * hu
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((-1 ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((A ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (R ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (-((1 - W ^ 2) * u))) = -(A * (1 - W ^ 2) * R⁻¹ ^ 2)
    linear_combination (A*R⁻¹^2*u⁻¹^2*u^2*(W - 1)*(W + 1)*(R*R⁻¹ + 1)) * hRi + (A*R⁻¹^2*(W - 1)*(W + 1)*(u⁻¹*u + 1)) * hu
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (-1 ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (A ^ 2)⁻¹ * (0)) = 0
    ring1
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (R ^ 2)⁻¹ * ((1 - W ^ 2) * u)) = (A * (1 - W ^ 2) * R⁻¹ ^ 2)
    linear_combination (-A*R⁻¹^2*u⁻¹^2*u^2*(W - 1)*(W + 1)*(R*R⁻¹ + 1)) * hRi + (-A*R⁻¹^2*(W - 1)*(W + 1)*(u⁻¹*u + 1)) * hu
  · show A * R ^ 2 * u * ((R ^ 2 * u ^ 2)⁻¹ * (R ^ 2 * u ^ 2)⁻¹ * (0)) = 0
    ring1

/-- Yang–Mills の方程式の左辺 ∂_μ(√g F^aμν) + ε_abc A^b_μ √g F^cμν（定義）。座標は (t, x, θ, φ) -/
noncomputable def ymRes (A R W : ℝ × ℝ → ℝ) (t x θ φ : ℝ) (a : Fin 3) (ν : Fin 4) : ℝ :=
  (deriv (fun σ => ymUp A R W (σ, x) θ a 0 ν) t + deriv (fun σ => ymUp A R W (t, σ) θ a 1 ν) x
    + deriv (fun σ => ymUp A R W (t, x) σ a 2 ν) θ + deriv (fun _ : ℝ => ymUp A R W (t, x) θ a 3 ν) φ)
  + ∑ μ, ∑ b, ∑ c, eps a b c * ymA (W (t, x)) (sin θ) (cos θ) b μ * ymUp A R W (t, x) θ c μ ν

/-- 定理（重）：Yang–Mills の 12 成分。(1, θ) で −sin θ e_P、(2, φ) で −e_P、ほかは 0。
    仮定：開集合 U で C² 級、A, R ≠ 0、sin θ ≠ 0 -/
theorem ym_residual (hU : IsOpen U) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U) (hW : ContDiffOn ℝ 2 W U)
    {t x : ℝ} (hp : ((t, x) : ℝ × ℝ) ∈ U) (hA0 : ∀ p ∈ U, A p ≠ 0) (hR0 : ∀ p ∈ U, R p ≠ 0)
    (θ φ : ℝ) (hs : sin θ ≠ 0) (a : Fin 3) (ν : Fin 4) :
    ymRes A R W t x θ φ a ν
      = (![![0, 0, -(sin θ * aP A R W (t, x)), 0], ![0, 0, 0, -(aP A R W (t, x))], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) a ν := by
  have tab : ∀ p ∈ U, ∀ ϑ : ℝ, sin ϑ ≠ 0 → ∀ (a : Fin 3) (μ ν : Fin 4), ymUp A R W p ϑ a μ ν
      = yTab (A p * pE W p) (pC W p * (A p)⁻¹) (A p * (1 - W p ^ 2) * (R p)⁻¹ ^ 2) (sin ϑ) a μ ν := fun p hq ϑ hϑ a μ ν =>
    ymUp_eq (A p) (R p) (W p) (pE W p) (pC W p) (sin ϑ) (cos ϑ) (hA0 p hq) (hR0 p hq) hϑ a μ ν
  have d0A := diff_of_C2 hU hA hp
  have dWt := diff_of_C1 hU (pE_C1 hU hW) hp
  have dWx := diff_of_C1 hU (pC_C1 hU hW) hp
  have di : DifferentiableAt ℝ (fun q => (A q)⁻¹) (t, x) := d0A.inv (hA0 _ hp)
  have dy : DifferentiableAt ℝ (fun q => A q * pE W q) (t, x) := d0A.mul dWt
  have dz : DifferentiableAt ℝ (fun q => pC W q * (A q)⁻¹) (t, x) := dWx.mul di
  have nt : ∀ᶠ σ in 𝓝 t, ((σ, x) : ℝ × ℝ) ∈ U := (line_E x t).continuousAt.eventually (hU.mem_nhds hp)
  have nx : ∀ᶠ σ in 𝓝 x, ((t, σ) : ℝ × ℝ) ∈ U := (line_C t x).continuousAt.eventually (hU.mem_nhds hp)
  have nθ : ∀ᶠ σ in 𝓝 θ, sin σ ≠ 0 := Real.continuous_sin.continuousAt.eventually_ne hs
  -- 表の成分の微分
  have hT : ∀ (a : Fin 3) (ν : Fin 4), deriv (fun σ => ymUp A R W (σ, x) θ a 0 ν) t
      = (![![0, 0, -(pE (fun q => A q * pE W q) (t, x) * sin θ), 0],
          ![0, 0, 0, -(pE (fun q => A q * pE W q) (t, x))], ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a ν := by
    intro a ν
    have e : (fun σ => ymUp A R W (σ, x) θ a 0 ν) =ᶠ[𝓝 t] fun σ => yTab (A (σ, x) * pE W (σ, x))
        (pC W (σ, x) * (A (σ, x))⁻¹) (A (σ, x) * (1 - W (σ, x) ^ 2) * (R (σ, x))⁻¹ ^ 2) (sin θ) a 0 ν := by
      filter_upwards [nt] with σ hσ
      exact tab _ hσ θ hs a 0 ν
    rw [e.deriv_eq]
    have k := line_pE dy
    have z : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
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
  have hX : ∀ (a : Fin 3) (ν : Fin 4), deriv (fun σ => ymUp A R W (t, σ) θ a 1 ν) x
      = (![![0, 0, pC (fun q => pC W q * (A q)⁻¹) (t, x) * sin θ, 0],
          ![0, 0, 0, pC (fun q => pC W q * (A q)⁻¹) (t, x)], ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a ν := by
    intro a ν
    have e : (fun σ => ymUp A R W (t, σ) θ a 1 ν) =ᶠ[𝓝 x] fun σ => yTab (A (t, σ) * pE W (t, σ))
        (pC W (t, σ) * (A (t, σ))⁻¹) (A (t, σ) * (1 - W (t, σ) ^ 2) * (R (t, σ))⁻¹ ^ 2) (sin θ) a 1 ν := by
      filter_upwards [nx] with σ hσ
      exact tab _ hσ θ hs a 1 ν
    rw [e.deriv_eq]
    have k := line_pC dz
    have z : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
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
  have hTh : ∀ (a : Fin 3) (ν : Fin 4), deriv (fun σ => ymUp A R W (t, x) σ a 2 ν) θ
      = (![![A (t, x) * pE W (t, x) * cos θ, -(pC W (t, x) * (A (t, x))⁻¹ * cos θ), 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a ν := by
    intro a ν
    have e : (fun σ => ymUp A R W (t, x) σ a 2 ν) =ᶠ[𝓝 θ] fun σ => yTab (A (t, x) * pE W (t, x))
        (pC W (t, x) * (A (t, x))⁻¹) (A (t, x) * (1 - W (t, x) ^ 2) * (R (t, x))⁻¹ ^ 2) (sin σ) a 2 ν := by
      filter_upwards [nθ] with σ hσ
      exact tab _ hp σ hσ a 2 ν
    rw [e.deriv_eq]
    have k := Real.hasDerivAt_sin θ
    have z : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 θ := fun c => hasDerivAt_const θ c
    refine HasDerivAt.deriv ?_
    fin_cases a <;> fin_cases ν
    · exact k.const_mul (A (t, x) * pE W (t, x))
    · exact (k.const_mul (pC W (t, x) * (A (t, x))⁻¹)).neg
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z 0
    · exact z (-(A (t, x) * (1 - W (t, x) ^ 2) * (R (t, x))⁻¹ ^ 2))
  have hφ : deriv (fun _ : ℝ => ymUp A R W (t, x) θ a 3 ν) φ = 0 := deriv_const φ _
  unfold ymRes
  rw [hT, hX, hTh, hφ]
  simp only [tab _ hp θ hs, Fin.sum_univ_four, Fin.sum_univ_three]
  unfold aP
  generalize pE (fun q => A q * pE W q) (t, x) = yt
  generalize pC (fun q => pC W q * (A q)⁻¹) (t, x) = zx
  generalize A (t, x) = A0
  generalize pE W (t, x) = Wt
  generalize pC W (t, x) = Wx
  generalize R (t, x) = R0
  generalize W (t, x) = W0
  fin_cases a <;> fin_cases ν <;>
    simp [eps, ymA, yTab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons] <;>
    first | ring1 | (left; ring1) | (right; ring1)

/-! ### 組立て -/

/-- 4 次元の Einstein–Yang–Mills の方程式の全成分（定義）：G_ij = 2ℓ²T_ij（16 成分）と
    ∂_μ(√g F^aμν) + ε_abc A^b_μ √g F^cμν = 0（12 成分）。2ℓ² = 8πG/g² -/
def FourDimEYM (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ θ : ℝ, sin θ ≠ 0 → (∀ i j, einSync A R p θ i j = 2 * l ^ 2 * tymSync A R W p θ i j) ∧
    ∀ (φ : ℝ) (a : Fin 3) (ν : Fin 4), ymRes A R W p.1 p.2 θ φ a ν = 0

/-- 定理（重）：α の五つの方程式 ⇔ 4 次元の全成分。仮定：開集合 U で C² 級、A, R > 0 -/
theorem alpha_iff_four_dim (hU : IsOpen U) (l : ℝ) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p)
    {p : ℝ × ℝ} (hp : p ∈ U) : AlphaEqs l A R W p ↔ FourDimEYM l A R W p := by
  obtain ⟨t, x⟩ := p
  have hAp := (hA0 _ hp).ne'
  have hRp := (hR0 _ hp).ne'
  constructor
  · rintro ⟨q1, q2, q3, q4, q5⟩ θ hs
    constructor
    · intro i j
      have h := einstein_residual hU l hA hR hW hp hAp hRp θ hs i j
      rw [q1, q2, q4, q5] at h
      refine sub_eq_zero.mp (h.trans ?_)
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons]
    · intro φ a ν
      have h := ym_residual hU hA hW hp (fun p hp => (hA0 p hp).ne') (fun p hp => (hR0 p hp).ne') θ φ hs a ν
      rw [q3] at h
      refine h.trans ?_
      fin_cases a <;> fin_cases ν <;>
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons]
  · intro h
    have hs : sin (π / 2) ≠ 0 := by
      rw [sin_pi_div_two]
      exact one_ne_zero
    obtain ⟨h1, h2⟩ := h (π / 2) hs
    have r := einstein_residual hU l hA hR hW hp hAp hRp (π / 2) hs
    have z : ∀ i j, einSync A R (t, x) (π / 2) i j - 2 * l ^ 2 * tymSync A R W (t, x) (π / 2) i j = 0 := fun i j =>
      sub_eq_zero.mpr (h1 i j)
    have r00 : aH l A R W (t, x) / 2 = 0 := (r 0 0).symm.trans (z 0 0)
    have r01 : -(A (t, x) * aM l A R W (t, x)) = 0 := (r 0 1).symm.trans (z 0 1)
    have r11 : A (t, x) ^ 2 * (2 * aT l A R W (t, x) + aH l A R W (t, x) / 2) = 0 := (r 1 1).symm.trans (z 1 1)
    have r22 : R (t, x) ^ 2 * (aX l A R W (t, x) + aT l A R W (t, x) + aH l A R W (t, x) / 2) = 0 :=
      (r 2 2).symm.trans (z 2 2)
    have y13 : -(aP A R W (t, x)) = 0 :=
      (ym_residual hU hA hW hp (fun p hp => (hA0 p hp).ne') (fun p hp => (hR0 p hp).ne') (π / 2) 0 hs 1 3).symm.trans
        (h2 0 1 3)
    have q1 : aH l A R W (t, x) = 0 := by linarith
    have q2 : aM l A R W (t, x) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp r01)).resolve_left hAp
    have q5 := (mul_eq_zero.mp r11).resolve_left (pow_ne_zero 2 hAp)
    have q4 := (mul_eq_zero.mp r22).resolve_left (pow_ne_zero 2 hRp)
    exact ⟨q1, q2, neg_eq_zero.mp y13, by linarith, by linarith⟩

/-- IX.0 の見出し（組立て・重）。
    実際の 4 次元の作用 S₄ = ∫√(−det g)(R₄/(16πG) − F²/(4g²)) を、球対称な変分（N, A, シフト β, R, W）で動かす。
    (1) 縮約：シフトつきの配位で S₄ = (1/4G)(∫∫𝓛 dxdt + 境界の積分)。
    (2) すべての変分で dS₄/dε|₀ = 0 ⇔ α の五つの方程式（長方形の内部の各点）。
    (3) 五つの方程式 ⇔ 4 次元の Einstein の 16 成分と Yang–Mills の 12 成分。
    仮定：A, R, W は長方形を含む開集合 U で C² 級、A, R > 0、G, g, ℓ ≠ 0、ℓ² = 4πG/g² -/
theorem ix0_headline (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl0 : l ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 2 W U) {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p) :
    (∀ N' A' b' R' W' : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 N' U → ContDiffOn ℝ 2 A' U → ContDiffOn ℝ 2 b' U →
      ContDiffOn ℝ 2 R' U → ContDiffOn ℝ 2 W' U → (∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, 0 < N' p) →
      (∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, 0 < A' p) → (∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, 0 < R' p) →
      S4s G g N' A' b' R' W' t0 t1 x0 x1
        = 1 / (4 * G) * ((∫ p in Ioc t0 t1 ×ˢ Ioc x0 x1, lagS l N' A' b' R' W' p) + bdS N' A' b' R' t0 t1 x0 x1)) ∧
    ((∀ n a be r w : ℝ × ℝ → ℝ, IsVar t0 t1 x0 x1 n → IsVar t0 t1 x0 x1 a → IsVar t0 t1 x0 x1 be →
      IsVar t0 t1 x0 x1 r → IsVar t0 t1 x0 x1 w →
      HasDerivAt (fun ε : ℝ => S4s G g (vr (fun _ => 1) n ε) (vr A a ε) (vr (fun _ => 0) be ε) (vr R r ε) (vr W w ε)
        t0 t1 x0 x1) 0 0) ↔
      ∀ p ∈ Ioo t0 t1 ×ˢ Ioo x0 x1, AlphaEqs l A R W p) ∧
    (∀ p ∈ U, AlphaEqs l A R W p ↔ FourDimEYM l A R W p) :=
  ⟨fun _ _ _ _ _ kN kA kb kR kW kN0 kA0 kR0 => shift_action hU G g l hG hg hl kN kA kb kR kW ht hx hK kN0 kA0 kR0,
    first_variation_iff_alpha hU G g l hG hg hl0 hl hA hR hW ht hx hK hA0 hR0,
    fun _ hp => alpha_iff_four_dim hU l hA hR hW hA0 hR0 hp⟩

/-! ### 非空：首は IX.0 の仮定と方程式をみたす -/

/-- 首の同期座標の倍率 A = cos(t/ℓ)（定義） -/
noncomputable def syncA (l : ℝ) (p : ℝ × ℝ) : ℝ := cos (p.1 / l)

/-- 補題（軽）：t だけの関数 f(t) の偏微分は f′(t) と 0 -/
theorem partials_of_fst (f : ℝ → ℝ) (d t x : ℝ) (hf : HasDerivAt f d t) :
    pE (fun q => f q.1) (t, x) = d ∧ pC (fun q => f q.1) (t, x) = 0 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1) (t, x) :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => q.1) (g := f) (t, x) hf.differentiableAt differentiableAt_fst
  have e1 : HasDerivAt (fun s : ℝ => f s) (pE (fun q => f q.1) (t, x)) t := line_pE hd
  have e2 : HasDerivAt (fun _ : ℝ => f t) (pC (fun q => f q.1) (t, x)) x := line_pC hd
  exact ⟨e1.unique hf, e2.unique (hasDerivAt_const x (f t))⟩

/-- 定理（中）：首 A = cos(t/ℓ)、R = ℓ、W = 0 は、開集合 cos(t/ℓ) > 0 で IX.0 の仮定（C² 級、A, R > 0）と
    α の五つの方程式をみたす。したがって IX.0 の定理は空虚ではない。仮定：ℓ > 0 -/
theorem neck_alpha (l : ℝ) (hl : 0 < l) :
    IsOpen {p : ℝ × ℝ | 0 < cos (p.1 / l)} ∧ ((0, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < cos (p.1 / l)} ∧
    ContDiffOn ℝ 2 (syncA l) {p : ℝ × ℝ | 0 < cos (p.1 / l)} ∧
    ∀ p : ℝ × ℝ, 0 < cos (p.1 / l) →
      0 < syncA l p ∧ AlphaEqs l (syncA l) (fun _ => l) (fun _ => 0) p ∧
      FourDimEYM l (syncA l) (fun _ => l) (fun _ => 0) p := by
  have hc : Continuous fun p : ℝ × ℝ => cos (p.1 / l) := Real.continuous_cos.comp (continuous_fst.div_const l)
  have hU : IsOpen {p : ℝ × ℝ | 0 < cos (p.1 / l)} := isOpen_lt continuous_const hc
  have h2 : ContDiff ℝ 2 (syncA l) := Real.contDiff_cos.comp (contDiff_fst.div_const l)
  have hA := h2.contDiffOn (s := {p : ℝ × ℝ | 0 < cos (p.1 / l)})
  have hR : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => l) {p : ℝ × ℝ | 0 < cos (p.1 / l)} := contDiffOn_const
  have hW : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) {p : ℝ × ℝ | 0 < cos (p.1 / l)} := contDiffOn_const
  refine ⟨hU, ?_, hA, fun p hp => ?_⟩
  · show 0 < cos ((0 : ℝ) / l)
    rw [zero_div, cos_zero]
    exact one_pos
  have hAl : AlphaEqs l (syncA l) (fun _ => l) (fun _ => 0) p := by
    have hq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s / l) (1 / l) t := fun t => (hasDerivAt_id' t).div_const l
    have d1 : ∀ q : ℝ × ℝ, pE (syncA l) q = -sin (q.1 / l) * (1 / l) ∧ pC (syncA l) q = 0 := fun q =>
      partials_of_fst (fun s => cos (s / l)) _ q.1 q.2 (hq q.1).cos
    have a1 : pE (syncA l) = fun q => -sin (q.1 / l) * (1 / l) := funext fun q => (d1 q).1
    have a2 : pC (syncA l) = fun _ => 0 := funext fun q => (d1 q).2
    have a3 : pE (fun q : ℝ × ℝ => -sin (q.1 / l) * (1 / l)) p = -(cos (p.1 / l) * (1 / l)) * (1 / l) :=
      (partials_of_fst (fun s => -sin (s / l) * (1 / l)) _ p.1 p.2 ((hq p.1).sin.neg.mul_const (1 / l))).1
    have k1 : ∀ c : ℝ, pE (fun _ : ℝ × ℝ => c) = fun _ => 0 := fun c => funext fun q => pE_const c q
    have k2 : ∀ c : ℝ, pC (fun _ : ℝ × ℝ => c) = fun _ => 0 := fun c => funext fun q => pC_const c q
    have hv : syncA l p = cos (p.1 / l) := rfl
    have hj : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
    have hi : cos (p.1 / l) * (cos (p.1 / l))⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    obtain ⟨u1, u2, u3, u4, u5⟩ := alpha_values hU l hA hR hW hp hp.ne' hl.ne'
    refine ⟨u1.trans ?_, u2.trans ?_, u3.trans ?_, u4.trans ?_, u5.trans ?_⟩ <;>
      simp only [a1, a2, a3, k1, k2, hv]
    · linear_combination (-2 * l⁻¹ ^ 2 * (l * l⁻¹ + 1)) * hj
    · ring1
    · ring1
    · linear_combination (l⁻¹ ^ 2) * hi - (l⁻¹ ^ 2 * (l * l⁻¹ + 1)) * hj
    · linear_combination (l⁻¹ ^ 2 * (l * l⁻¹ + 1)) * hj
  exact ⟨hp, hAl, (alpha_iff_four_dim hU l hA hR hW (fun _ h => h) (fun _ _ => hl) hp).mp hAl⟩

end CFT.ReducedAction
