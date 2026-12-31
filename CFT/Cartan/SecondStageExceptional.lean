/-
  II.5・II.4：例外の点には、2 段目の式を解く実の点がある。

  `ii5_generic` は「開かつ稠密な部分の点では、e_k B = 0 と 2 段目の 21 本の式を同時にみたす (f, E) がない」。これをすべての点に広げることはできない：
      η = (3049/77440)^{1/4}、λ = (1 − 8η², −1 − 8η², −8η²)、α = β = γ = 0、f = (0, 0, −4/11, 0)
  では、λ は相異なり、B = 0、係数行列の階数は 12 で、e_k B = 0 と 21 本の式がすべて成り立つ（`exceptional_point`）。
  断り：この点を通る C2 枠があるとは言っていない（E をさらに微分した条件は、ここでは扱わない）。
-/
import CFT.Cartan.SecondStageGeneric
import CFT.Cartan.SecondStageExhaust

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- 例外の点（定義） -/
def xu (u : ℝ) : Fin 7 → ℝ := ![-8 * u ^ 2 + 1, -8 * u ^ 2 - 1, -8 * u ^ 2, 0, 0, 0, u]
noncomputable def fu : Fin 4 → ℝ := ![0, 0, -4 / 11, 0]
/-- E = e_k f_j の値（定義） -/
noncomputable def Eu (u : ℝ) : Fin 3 → Fin 4 → ℝ
  | 0, 1 => -(8854 / 9147) * u ^ 3 - 31 / 44 * u
  | 1, 0 => (8854 / 9147) * u ^ 3 - 31 / 44 * u
  | 2, 3 => 18880 / 9147 * u ^ 3
  | _, _ => 0

/-- 点のデータ（定義） -/
noncomputable def Pu (u : ℝ) : Pt ℝ := ⟨1 / 2, 2, 1, -1, 2⁻¹, 1⁻¹, (-1)⁻¹, -8 * u ^ 2, 0, 0, 0, u, 0, 0, -4 / 11, 0⟩

theorem xu_diff (u : ℝ) : xu u 0 - xu u 1 = 2 ∧ xu u 0 - xu u 2 = 1 ∧ xu u 1 - xu u 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · show -8 * u ^ 2 + 1 - (-8 * u ^ 2 - 1) = 2
    ring
  · show -8 * u ^ 2 + 1 - -8 * u ^ 2 = 1
    ring
  · show -8 * u ^ 2 - 1 - -8 * u ^ 2 = -1
    ring

theorem pt_xu (u : ℝ) : pt (xu u) fu = Pu u := by
  obtain ⟨a, b, c⟩ := xu_diff u
  show (⟨1 / 2, xu u 0 - xu u 1, xu u 0 - xu u 2, xu u 1 - xu u 2, (xu u 0 - xu u 1)⁻¹, (xu u 0 - xu u 2)⁻¹, (xu u 1 - xu u 2)⁻¹, xu u 2, xu u 3, xu u 4, xu u 5, xu u 6,
    fu 0, fu 1, fu 2, fu 3⟩ : Pt ℝ) = _
  rw [a, b, c]
  rfl

theorem xu_dist (u : ℝ) : Dist (xu u) := by
  obtain ⟨a, b, c⟩ := xu_diff u
  unfold Dist
  rw [a, b, c]
  norm_num

theorem xu_B (u : ℝ) : BjX (xu u) = 0 := by
  show Bj (-8 * u ^ 2 + 1) (-8 * u ^ 2 - 1) (-8 * u ^ 2) 0 0 0 u = 0
  rw [Bj_quad]
  unfold schur
  ring

theorem xu_L (u : ℝ) (k : Fin 3) : Lw (Pu u) k = 0 := by
  fin_cases k <;> simp only [Lw, Fin.sum_univ_seven, GB, X, Pu] <;> ring

theorem xu_T (u : ℝ) (k m : Fin 3) (hkm : k < m) (v : Fin 7) : Tw (Pu u) (Eu u) k m v = 0 := by
  fin_cases k <;> fin_cases m <;> first
    | exact absurd hkm (by decide)
    | (fin_cases v <;> simp only [Tw, DX, X, brw, Fin.sum_univ_three, Pu, Eu] <;> ring)

/-- 計算（重）：e_k(e_m B) = 0 の 9 本 -/
theorem xu_R {u : ℝ} (hu : u ^ 4 = 3049 / 77440) (k m : Fin 3) : Rw (Pu u) (Eu u) k m = 0 := by
  fin_cases k <;> fin_cases m <;> simp only [Rw, Fin.sum_univ_seven, dGB, GB, DX, X, Pu, Eu]
  · linear_combination (48 * (8854 / 9147) - 736) * hu
  · ring
  · ring
  · ring
  · linear_combination (48 * (8854 / 9147) - 736) * hu
  · ring
  · ring
  · ring
  · linear_combination 48 * (18880 / 9147) * hu

/-- 種類：定理（重・主、II.5・II.4）。例外の点の存在：λ が相異なり、B = 0、階数 12 の実の点で、e_k B = 0 と 2 段目の 21 本の式を同時にみたす (f, E) があるものがある -/
theorem exceptional_point : ∃ x : Fin 7 → ℝ, Dist x ∧ BjX x = 0 ∧ (Amat x).rank = 12 ∧
    ∃ (f : Fin 4 → ℝ) (E : Fin 3 → Fin 4 → ℝ), (∀ k, Lw (pt x f) k = 0) ∧ ∀ ρ, Sys x f E ρ = 0 := by
  set u := √(√(3049 / 77440 : ℝ)) with hu0
  have hu : u ^ 4 = 3049 / 77440 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu0, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have u0 : u ≠ 0 := fun h => by
    rw [h] at hu
    norm_num at hu
  obtain ⟨a, b, c⟩ := xu_diff u
  refine ⟨xu u, xu_dist u, xu_B u, (rank_iff (xu_dist u)).2 ?_, fu, Eu u, fun k => by rw [pt_xu]; exact xu_L u k, ?_⟩
  · have g1 : gA (xu u) = 0 := mul_zero _
    have g2 : gB (xu u) = 0 := mul_zero _
    have g3 : gC (xu u) = 0 := mul_zero _
    have g4 : gD (xu u) = 48 * u := by
      unfold gD
      rw [a, b, c]
      show 12 * 2 ^ 2 * 1 ^ 2 * (-1) ^ 2 * u = 48 * u
      ring
    unfold Dlt Dl
    rw [g1, g2, g3, g4, a, b, c]
    have e : (0 ^ 2 * (-1) ^ 3 + 0 ^ 2 * 1 ^ 3 + 0 ^ 2 * 2 ^ 3 + (48 * u) ^ 2 * 2 * 1 * -1) ^ 2 - 4 * 2 * -1 * (0 * 0 * 2 * -1 - 0 * (48 * u) * 1 ^ 2) ^ 2 = (4608 * u ^ 2) ^ 2 := by ring
    rw [e]
    positivity
  · intro ρ
    rcases ρ with i | ⟨k, m⟩
    · exact (Tw_all (xu_dist u) fu (Eu u)).1 (fun k m hkm v => by rw [pt_xu]; exact xu_T u k m hkm v) i
    · show Rw (pt (xu u) fu) (Eu u) k m = 0
      rw [pt_xu]
      exact xu_R hu k m

/-- 種類：定理（中）。だから、2 段目の式が解けないという結論を、λ が相異なる B = 0 の実の点の全体に広げることはできない -/
theorem generic_not_all : ¬ ∀ x : Fin 7 → ℝ, Dist x → BjX x = 0 → ¬ ∃ (f : Fin 4 → ℝ) (E : Fin 3 → Fin 4 → ℝ), (∀ k, Lw (pt x f) k = 0) ∧ ∀ ρ, Sys x f E ρ = 0 := by
  intro h
  obtain ⟨x, d, b, -, s⟩ := exceptional_point
  exact h x d b s

end CFT.Cartan.Jet
