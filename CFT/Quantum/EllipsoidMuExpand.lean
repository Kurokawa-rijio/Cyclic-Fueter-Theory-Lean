/-
  定理（VII.4 の主な部品、`mu_expand`）：最低固有値の 2 次の展開 |μ(t) − λ(t)| ≤ C|t|³、λ(t) = (N − 1)/2 + λ₂t²。
  Kato の摂動論（固有値の解析性）は使わない。下からの評価 `lower` と、上からの評価 `upper` だけから出る。
-/
import CFT.Quantum.EllipsoidUpper

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

theorem RQ_nonneg {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) : ∀ r ∈ RQ (S := S) γ m hm, 0 ≤ r := by
  rintro r ⟨φ, -, rfl⟩
  exact div_nonneg (Bt_nonneg hm _) (Bt_nonneg hm _)

/-- 補題（軽）：|x² − l²| ≤ ε、x ≥ 0、l ≥ 1/4 なら |x − l| ≤ 4ε -/
theorem sqrt_near {x l ε : ℝ} (hx : 0 ≤ x) (hl : 1 / 4 ≤ l) (h : |x ^ 2 - l ^ 2| ≤ ε) : |x - l| ≤ 4 * ε := by
  have e : x ^ 2 - l ^ 2 = (x - l) * (x + l) := by ring
  rw [e, abs_mul, abs_of_pos (show 0 < x + l by linarith)] at h
  have := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ x + l by linarith) (abs_nonneg (x - l))
  linarith

/-- 定理（重・主）：最低固有値の展開 |μ(t) − ((N − 1)/2 + λ₂t²)| ≤ C|t|³ -/
theorem mu_expand [FiniteDimensional ℝ S] [Nontrivial S] (hγ : IsCliff γ) (hN : 2 ≤ N) (hb : ∑ j, b j = 0) :
    ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → |mu (S := S) γ (mt b t) (mt_pos b t) - lam b t| ≤ C * |t| ^ 3 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨C1, τ1, k1, l1, h1⟩ := lower (S := S) hγ hN hb
  obtain ⟨C2, τ2, k2, l2, h2⟩ := upper (S := S) hγ hN hb
  obtain ⟨τ3, l3, h3⟩ := lam_near hN b
  set L := lam2 N (∑ j, b j ^ 2)
  refine ⟨4 * (C1 + C2), min (min τ1 τ2) (1 / (4 * (|L| + 1))), by positivity, by positivity, fun t ht => ?_⟩
  have a1 := h1 t (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨φ, hφ, a2⟩ := h2 t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a3 : |t| ≤ 1 / (4 * (|L| + 1)) := ht.trans (min_le_right _ _)
  have t0 := abs_nonneg t
  have hl : 1 / 4 ≤ lam b t := by
    rw [le_div_iff₀ (by positivity)] at a3
    have t1 : |t| ≤ 1 := by nlinarith [abs_nonneg L]
    have h : |L * t ^ 2| ≤ 1 / 4 := by
      rw [abs_mul, abs_pow]
      have : |L| * |t| ^ 2 ≤ |L| * |t| := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      linarith
    have e : lam b t = ((N : ℝ) - 1) / 2 + L * t ^ 2 := rfl
    rw [e]
    linarith [(abs_le.mp h).1]
  have hm := mt_pos b t
  have hmem : Bt (mt b t) hm (Kt γ (mt b t) hm φ) (Kt γ (mt b t) hm φ) / Bt (mt b t) hm φ φ ∈ RQ (S := S) γ (mt b t) hm := ⟨φ, hφ, rfl⟩
  have b1 : lam b t ^ 2 - C1 * |t| ^ 3 ≤ sInf (RQ (S := S) γ (mt b t) hm) := by
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro r ⟨ψ, hψ, rfl⟩
    rw [le_div_iff₀ (Bt_pos hm hψ)]
    exact a1 ψ
  have b2 : sInf (RQ (S := S) γ (mt b t) hm) ≤ lam b t ^ 2 + C2 * |t| ^ 3 := by
    refine (csInf_le ⟨0, RQ_nonneg hm⟩ hmem).trans ?_
    rw [div_le_iff₀ (Bt_pos hm hφ)]
    exact a2
  have b0 : 0 ≤ sInf (RQ (S := S) γ (mt b t) hm) := Real.sInf_nonneg (RQ_nonneg hm)
  have p1 : 0 ≤ C1 * |t| ^ 3 := by positivity
  have p2 : 0 ≤ C2 * |t| ^ 3 := by positivity
  have := sqrt_near (x := mu (S := S) γ (mt b t) hm) (ε := (C1 + C2) * |t| ^ 3) (Real.sqrt_nonneg _) hl (by
    unfold mu
    rw [Real.sq_sqrt b0, abs_le]
    constructor <;> linarith)
  linarith

end CFT.EllipsoidSphere
