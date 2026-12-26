/-
  VII.4 の見出し：S⁹ の楕円体変形で、面積で規格化した Dirac 作用素の最低固有値の 2 次の係数は 99/250 > 0。

  ℝ¹⁰ = ℍ ⊕ ℝ⁶ の楕円体 M(a, c)：ℍ の 4 方向の半軸が a、残りの 6 方向の半軸が c。ρ = a/c。
    Λ(a, c) = (面積)^{1/9} × (Dirac 作用素の絶対値が最小の固有値 μ)
  1. Λ(a, c) = V₀^{1/9}(9/2 + (99/250)(log ρ)²) + O(|log ρ|³)（`vii4_expansion`）
  2. ρ = 1（丸い球）は、この族の中で Λ の狭義の局所最小（`vii4_local_min`）
  μ は Rayleigh 商の下限の平方根（`mu`）。楕円体の上の Dirac 作用素 `dirac` だけで書ける（`mu_eq`）。
  下限が固有値として達することは Lean の外（標準の楕円型の理論）。スピノルは ℝ¹⁰ からの制限（S⁹ のスピノル束の 2 個分）で、D は反自己共役（固有値は iD のもの）。
  外部の定理（Bourguignon–Gauduchon の第一変分の公式、Kato の摂動論、スペクトルの微分同相不変性）は使わない。
-/
import CFT.Quantum.EllipsoidScale
import CFT.Quantum.EllipsoidIntrinsic

namespace CFT.EllipsoidSphere

open Finset CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

instance ntEu10 : Nontrivial (Eu 10) := ⟨⟨eb 0, 0, fun h => by
  have h1 : (eb 0 : Eu 10) 0 = (0 : Eu 10) 0 := by rw [h]
  rw [coord_eb, if_pos rfl] at h1
  exact one_ne_zero h1⟩⟩

/-- 半軸の逆数：4 方向が 1/a、6 方向が 1/c（定義） -/
noncomputable def ax (a c : ℝ) (j : Fin 10) : ℝ := if j.val < 4 then a⁻¹ else c⁻¹

theorem ax_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (j : Fin 10) : 0 < ax a c j := by
  unfold ax
  split_ifs
  exacts [inv_pos.mpr ha, inv_pos.mpr hc]

/-- 変形の向き b = (3/5 × 4, −2/5 × 6)（定義） -/
noncomputable def bb (j : Fin 10) : ℝ := if j.val < 4 then 3 / 5 else -2 / 5

theorem bb_sum : ∑ j, bb j = 0 := by
  simp only [bb, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.val_succ]

theorem bb_sq : ∑ j, bb j ^ 2 = 12 / 5 := by
  simp only [bb, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.val_succ]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu 10 →L[ℝ] S →L[ℝ] S}

theorem Lam_congr {N : ℕ} [Nontrivial (Eu N)] {γ : Eu N →L[ℝ] S →L[ℝ] S} {m m' : Fin N → ℝ} (h : m = m') (hm : ∀ j, 0 < m j) (hm' : ∀ j, 0 < m' j) :
    Lam (S := S) γ m hm = Lam (S := S) γ m' hm' := by
  subst h
  rfl

/-- 補題（中）：M(a, c) は、体積を保つ族 e^{tb} の相似の拡大（t = log(a/c)） -/
theorem ax_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : ax a c = cm (a⁻¹ * Real.exp (3 / 5 * Real.log (a / c))) (mt bb (Real.log (a / c))) := by
  funext j
  unfold ax cm mt bb
  split_ifs
  · rw [mul_assoc, ← Real.exp_add, show 3 / 5 * Real.log (a / c) + Real.log (a / c) * -(3 / 5) = 0 by ring, Real.exp_zero, mul_one]
  · rw [mul_assoc, ← Real.exp_add, show 3 / 5 * Real.log (a / c) + Real.log (a / c) * -(-2 / 5) = Real.log (a / c) by ring, Real.exp_log (div_pos ha hc)]
    field_simp

/-- 定理（重・主）【VII.4 の見出し 1】：Λ(a, c) = V₀^{1/9}(9/2 + (99/250)(log(a/c))²) + O(|log(a/c)|³) -/
theorem vii4_expansion [FiniteDimensional ℝ S] [Nontrivial S] (hγ : IsCliff γ) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧
    ∀ (a c : ℝ) (ha : 0 < a) (hc : 0 < c), |Real.log (a / c)| ≤ τ →
      |Lam (S := S) γ (ax a c) (ax_pos ha hc) - vol0 10 ^ (1 / 9 : ℝ) * (9 / 2 + 99 / 250 * Real.log (a / c) ^ 2)| ≤ C * |Real.log (a / c)| ^ 3 := by
  obtain ⟨C, τ, hC, hτ, h⟩ := Lam_expand (S := S) hγ (by norm_num) bb_sum
  refine ⟨C, τ, hC, hτ, fun a c ha hc ht => ?_⟩
  have k : 0 < a⁻¹ * Real.exp (3 / 5 * Real.log (a / c)) := by positivity
  have e : Lam (S := S) γ (ax a c) (ax_pos ha hc) = Lam (S := S) γ (mt bb (Real.log (a / c))) (mt_pos bb _) :=
    (Lam_congr (ax_eq ha hc) _ (cm_pos k (mt_pos bb _))).trans (Lam_cm (by norm_num) k _)
  have h1 := h _ ht
  rw [bb_sq, kap_ten] at h1
  norm_num at h1
  rw [e]
  exact h1

/-- 定理（中）：丸い球（a = c）の値は V₀^{1/9}·9/2 -/
theorem vii4_round [FiniteDimensional ℝ S] [Nontrivial S] (hγ : IsCliff γ) {r : ℝ} (hr : 0 < r) :
    Lam (S := S) γ (ax r r) (ax_pos hr hr) = vol0 10 ^ (1 / 9 : ℝ) * (9 / 2) := by
  obtain ⟨C, τ, -, hτ, h⟩ := vii4_expansion (S := S) hγ
  have h1 := h r r hr hr (by rw [div_self hr.ne', Real.log_one, abs_zero]; exact hτ.le)
  rw [div_self hr.ne', Real.log_one, abs_zero, zero_pow three_ne_zero, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h1
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))

/-- 定理（重・主）【VII.4 の見出し 2】：丸い球は、規格化した最低固有値の狭義の局所最小 -/
theorem vii4_local_min [FiniteDimensional ℝ S] [Nontrivial S] (hγ : IsCliff γ) : ∃ τ : ℝ, 0 < τ ∧
    ∀ (r a c : ℝ) (hr : 0 < r) (ha : 0 < a) (hc : 0 < c), a ≠ c → |Real.log (a / c)| ≤ τ →
      Lam (S := S) γ (ax r r) (ax_pos hr hr) < Lam (S := S) γ (ax a c) (ax_pos ha hc) := by
  obtain ⟨C, τ, hC, hτ, h⟩ := vii4_expansion (S := S) hγ
  have hV : 0 < vol0 10 ^ (1 / 9 : ℝ) := Real.rpow_pos_of_pos vol0_pos _
  set V := vol0 10 ^ (1 / 9 : ℝ)
  refine ⟨min τ (V * (99 / 250) / (2 * (C + 1))), by positivity, fun r a c hr ha hc hac ht => ?_⟩
  have h1 := h a c ha hc (ht.trans (min_le_left _ _))
  have h2 := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  have hx : 0 < |Real.log (a / c)| := by
    refine abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one (div_pos ha hc) fun h => hac ?_)
    rwa [div_eq_one_iff_eq hc.ne'] at h
  rw [vii4_round hγ hr]
  show V * (9 / 2) < _
  have h3 := (abs_le.mp h1).1
  rw [← sq_abs (Real.log (a / c))] at h3
  generalize |Real.log (a / c)| = x at *
  have h4 : C * x ^ 3 < V * (99 / 250) * x ^ 2 := by
    have h5 : C * x < V * (99 / 250) := by nlinarith
    calc C * x ^ 3 = C * x * x ^ 2 := by ring
      _ < V * (99 / 250) * x ^ 2 := mul_lt_mul_of_pos_right h5 (by positivity)
  linarith

end CFT.EllipsoidSphere
