/-
  定理（VII.4 の主な部品、`Lam_expand`）：面積で規格化した最低固有値の 2 次の展開。

  Λ(t) = V₀^{1/(N−1)}((N − 1)/2 + κt²) + O(t³)、κ = λ₂ + T(N + 1)/(2N(N + 2))、T = Σb_j²（Σb_j = 0）
  N = 10、T = 12/5 のとき κ = 99/250（`kap_ten`）。
-/
import CFT.Quantum.EllipsoidRoot

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 定理（重・主）：規格化した最低固有値の展開 -/
theorem Lam_expand [FiniteDimensional ℝ S] [Nontrivial S] (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) :
    ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ →
      |Lam (S := S) γ (mt b t) (mt_pos b t) - vol0 N ^ (((N : ℝ) - 1)⁻¹) * (((N : ℝ) - 1) / 2 + kap N (∑ j, b j ^ 2) * t ^ 2)| ≤ C * |t| ^ 3 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hV := vol0_pos (N := N)
  set T := ∑ j, b j ^ 2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  set v := T * (N + 1) / (N * (N + 2))
  have hv : 0 ≤ v := by positivity
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hn : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hA : ∀ t, 0 ≤ area (mt b t) / vol0 (n + 2) := fun t => by
    refine div_nonneg (mul_nonneg (inv_nonneg.mpr (prod_nonneg fun j _ => (mt_pos b t j).le)) ?_) hV.le
    exact MeasureTheory.integral_nonneg fun w => Real.sqrt_nonneg _
  have h1 : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → |area (mt b t) / vol0 (n + 2) - (1 + v * t ^ 2)| ≤ C * |t| ^ 3 := by
    obtain ⟨C, τ, hC, hτ, h⟩ := area_expand (N := n + 2) hb (by omega)
    refine ⟨C / vol0 (n + 2), τ, by positivity, hτ, fun t ht => ?_⟩
    have e : area (mt b t) / vol0 (n + 2) - (1 + v * t ^ 2) = (area (mt b t) - vol0 (n + 2) * (1 + v * t ^ 2)) / vol0 (n + 2) := by
      rw [sub_div, mul_div_cancel_left₀ _ hV.ne']
    rw [e, abs_div, abs_of_pos hV, div_mul_eq_mul_div C]
    exact div_le_div_of_nonneg_right (h t ht) hV.le
  have x1 := ex_of (root_expand hv n hA h1)
  have x2 : Ex (fun t (_ : Unit) => mu (S := S) γ (mt b t) (mt_pos b t)) (fun _ => (((n + 2 : ℕ) : ℝ) - 1) / 2) (fun _ => 0) (fun _ => lam2 (n + 2) T) :=
    ex_of (mu_expand hγ hN hb)
  obtain ⟨C, τ, hτ, -, h⟩ := (x1.mul x2).err
  have hr : 0 < vol0 (n + 2) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hV _
  refine ⟨vol0 (n + 2) ^ (((n + 1 : ℕ) : ℝ)⁻¹) * |C|, τ, by positivity, hτ, fun t ht => ?_⟩
  have a := h t ht ()
  have e1 : Lam (S := S) γ (mt b t) (mt_pos b t)
      = vol0 (n + 2) ^ (((n + 1 : ℕ) : ℝ)⁻¹) * ((area (mt b t) / vol0 (n + 2)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) * mu (S := S) γ (mt b t) (mt_pos b t)) := by
    unfold Lam
    rw [hn, ← mul_assoc, ← Real.mul_rpow hV.le (hA t), mul_div_cancel₀ _ hV.ne']
  have e2 : (((n + 2 : ℕ) : ℝ) - 1) / 2 + kap (n + 2) T * t ^ 2
      = 1 * ((((n + 2 : ℕ) : ℝ) - 1) / 2) + t * (1 * 0 + 0 * ((((n + 2 : ℕ) : ℝ) - 1) / 2))
        + t ^ 2 * (1 * lam2 (n + 2) T + 0 * 0 + v / (n + 1 : ℕ) * ((((n + 2 : ℕ) : ℝ) - 1) / 2)) := by
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have k : kap (n + 2) T = lam2 (n + 2) T + v / 2 := by
      unfold kap
      simp only [v]
      field_simp
      ring
    rw [k, hn]
    field_simp
    ring
  rw [e1, hn]
  rw [hn] at e2 a
  rw [e2, ← mul_sub, abs_mul, abs_of_pos hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hr.le

/-- 定理（軽）：N = 10、T = 12/5 で κ = 99/250 -/
theorem kap_ten : kap 10 (12 / 5) = 99 / 250 := by
  unfold kap lam2 al be
  norm_num

end CFT.EllipsoidSphere
