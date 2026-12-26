/-
  II.5 の段 6：実数の上で、B = 0 の一般の点では階数 12。

  * `gen_dense`：λ が相異なり B = 0 の点は、どれも Δ ≠ 0 の（つまり階数 12 の）B = 0 の点の極限。
  * `gen_open`：Δ ≠ 0 は開条件。
  (α, β, γ, η) ≠ 0 の点では α を ε だけ動かして楕円面 B = 0 に戻す。Δ は、正の因子（戻すときの倍率の 4 乗）を除いて
  α の 4 次式で、恒等的に 0 ではない。
  (α, β, γ, η) = 0 の点（S(λ) = 0）では λ を −ε だけずらすと S(λ) < 0 になるので、α だけを 0 でなくする。
-/
import CFT.Cartan.SecondStageRankLocus
import CFT.Cartan.SecondStageBochnerSign
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

open Filter Topology Polynomial

namespace CFT.Cartan.Jet

/-- Δ を a の関数とみると、恒等的に 0 ではない -/
theorem Dl_finite {P Q R b c d : ℝ} (hR : R ≠ 0) : {a : ℝ | Dl P Q R a b c d = 0}.Finite := by
  set m := b ^ 2 * Q ^ 3 + c ^ 2 * P ^ 3 + d ^ 2 * P * Q * R
  set p : ℝ[X] := (C (R ^ 3) * Polynomial.X ^ 2 + C m) ^ 2 - C (4 * P * R) * (C (c * P * R) * Polynomial.X - C (b * d * Q ^ 2)) ^ 2
  have ev : ∀ a, p.eval a = Dl P Q R a b c d := fun a => by
    simp only [p, m, Dl, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    ring
  have p0 : p ≠ 0 := fun h => by
    have z : ∀ a, Dl P Q R a b c d = 0 := fun a => by rw [← ev, h, eval_zero]
    have k : Dl P Q R 2 b c d - 4 * Dl P Q R 1 b c d + 6 * Dl P Q R 0 b c d - 4 * Dl P Q R (-1) b c d + Dl P Q R (-2) b c d = 24 * (R ^ 3) ^ 2 := by
      unfold Dl
      ring
    rw [z, z, z, z, z] at k
    have : (R ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 3 hR)
    exact this (by linarith)
  refine (p.roots.toFinset.finite_toSet).subset fun a ha => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots p0]
  exact (ev a).trans ha

/-- 二次形式の係数（定義） -/
def qa (x : Fin 7 → ℝ) : ℝ := 2 * (x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (2 * (x 0 - x 1) ^ 2 - (x 0 - x 1) * (x 0 - x 2) + 2 * (x 0 - x 2) ^ 2)
def qb (x : Fin 7 → ℝ) : ℝ := 2 * (x 0 - x 1) ^ 2 * (x 1 - x 2) ^ 2 * (2 * (x 0 - x 1) ^ 2 + (x 0 - x 1) * (x 1 - x 2) + 2 * (x 1 - x 2) ^ 2)
def qc (x : Fin 7 → ℝ) : ℝ := 2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2 * (2 * (x 0 - x 2) ^ 2 - (x 0 - x 2) * (x 1 - x 2) + 2 * (x 1 - x 2) ^ 2)
def qd (x : Fin 7 → ℝ) : ℝ := 6 * (x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2

theorem qa_pos {x : Fin 7 → ℝ} (hx : Dist x) : 0 < qa x := by
  obtain ⟨p, q, r⟩ := hx
  have p2 : 0 < (x 0 - x 1) ^ 2 := by positivity
  have q2 : 0 < (x 0 - x 2) ^ 2 := by positivity
  refine (mul_pos (mul_pos (mul_pos two_pos p2) q2) (coef_pos (y := x 0 - x 2) p (Or.inr rfl))).trans_eq ?_
  unfold qa
  ring

/-- α を a に、(α, β, γ, η) の全体を s 倍にし、λ を −e だけずらした点（定義） -/
def mv (x : Fin 7 → ℝ) (e s a : ℝ) : Fin 7 → ℝ := ![x 0 - e, x 1 - e, x 2 - e, s * a, s * x 4, s * x 5, s * x 6]

theorem mv_self (x : Fin 7 → ℝ) : mv x 0 1 (x 3) = x := by
  funext i
  fin_cases i
  · exact sub_zero (x 0)
  · exact sub_zero (x 1)
  · exact sub_zero (x 2)
  · exact one_mul (x 3)
  · exact one_mul (x 4)
  · exact one_mul (x 5)
  · exact one_mul (x 6)

theorem mv_cont (x : Fin 7 → ℝ) : Continuous fun z : ℝ × ℝ × ℝ => mv x z.1 z.2.1 z.2.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.sub continuous_fst
  · exact continuous_const.sub continuous_fst
  · exact continuous_const.sub continuous_fst
  · exact continuous_snd.fst.mul continuous_snd.snd
  · exact continuous_snd.fst.mul continuous_const
  · exact continuous_snd.fst.mul continuous_const
  · exact continuous_snd.fst.mul continuous_const

theorem mv_dist {x : Fin 7 → ℝ} (hx : Dist x) (e s a : ℝ) : Dist (mv x e s a) := by
  obtain ⟨p, q, r⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · show x 0 - e - (x 1 - e) ≠ 0
    rwa [sub_sub_sub_cancel_right]
  · show x 0 - e - (x 2 - e) ≠ 0
    rwa [sub_sub_sub_cancel_right]
  · show x 1 - e - (x 2 - e) ≠ 0
    rwa [sub_sub_sub_cancel_right]

theorem mv_B (x : Fin 7 → ℝ) (e s a : ℝ) : BjX (mv x e s a)
    = s ^ 2 * (qa x * a ^ 2 + qb x * x 4 ^ 2 + qc x * x 5 ^ 2 + qd x * x 6 ^ 2)
      + (schur (x 0) (x 1) (x 2) - e * ((x 0 - x 1) ^ 2 - (x 0 - x 1) * (x 0 - x 2) + (x 0 - x 2) ^ 2)) := by
  show Bj (x 0 - e) (x 1 - e) (x 2 - e) (s * a) (s * x 4) (s * x 5) (s * x 6) = _
  rw [Bj_quad]
  unfold qa qb qc qd schur
  ring

theorem mv_D (x : Fin 7 → ℝ) (e s a : ℝ) : Dlt (mv x e s a)
    = s ^ 4 * Dl (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (2 * qa x * a) (gB x) (gC x) (gD x) := by
  have g1 : gA (mv x e s a) = s * (2 * qa x * a) := by
    show 4 * (x 0 - e - (x 1 - e)) ^ 2 * (x 0 - e - (x 2 - e)) ^ 2 * (2 * (x 0 - e - (x 1 - e)) ^ 2 - (x 0 - e - (x 1 - e)) * (x 0 - e - (x 2 - e)) + 2 * (x 0 - e - (x 2 - e)) ^ 2) * (s * a) = _
    unfold qa
    ring
  have g2 : gB (mv x e s a) = s * gB x := by
    show 4 * (x 0 - e - (x 1 - e)) ^ 2 * (x 1 - e - (x 2 - e)) ^ 2 * (2 * (x 0 - e - (x 1 - e)) ^ 2 + (x 0 - e - (x 1 - e)) * (x 1 - e - (x 2 - e)) + 2 * (x 1 - e - (x 2 - e)) ^ 2) * (s * x 4) = _
    unfold gB
    ring
  have g3 : gC (mv x e s a) = s * gC x := by
    show 4 * (x 0 - e - (x 2 - e)) ^ 2 * (x 1 - e - (x 2 - e)) ^ 2 * (2 * (x 0 - e - (x 2 - e)) ^ 2 - (x 0 - e - (x 2 - e)) * (x 1 - e - (x 2 - e)) + 2 * (x 1 - e - (x 2 - e)) ^ 2) * (s * x 5) = _
    unfold gC
    ring
  have g4 : gD (mv x e s a) = s * gD x := by
    show 12 * (x 0 - e - (x 1 - e)) ^ 2 * (x 0 - e - (x 2 - e)) ^ 2 * (x 1 - e - (x 2 - e)) ^ 2 * (s * x 6) = _
    unfold gD
    ring
  show Dl (x 0 - e - (x 1 - e)) (x 0 - e - (x 2 - e)) (x 1 - e - (x 2 - e)) (gA (mv x e s a)) (gB (mv x e s a)) (gC (mv x e s a)) (gD (mv x e s a)) = _
  rw [g1, g2, g3, g4, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  unfold Dl
  ring

/-- 一般の点：λ が相異なり、B = 0、Δ ≠ 0（定義） -/
def Gen12 : Set (Fin 7 → ℝ) := {y | Dist y ∧ BjX y = 0 ∧ Dlt y ≠ 0}

/-- 種類：定理。一般の点は、λ が相異なる B = 0 の点の中で稠密 -/
theorem gen_dense {x : Fin 7 → ℝ} (hx : Dist x) (hB : BjX x = 0) : x ∈ closure Gen12 := by
  have qp := qa_pos hx
  have r0 : x 1 - x 2 ≠ 0 := hx.2.2
  have B0 := mv_B x 0 1 (x 3)
  rw [mv_self, hB, zero_mul, sub_zero, one_pow, one_mul] at B0
  refine mem_closure_iff_nhds.mpr fun t ht => ?_
  by_cases h : schur (x 0) (x 1) (x 2) < 0
  · -- 楕円面の上で α を動かす
    set S := schur (x 0) (x 1) (x 2)
    set N : ℝ → ℝ := fun a => qa x * a ^ 2 + qb x * x 4 ^ 2 + qc x * x 5 ^ 2 + qd x * x 6 ^ 2
    have Nc : Continuous N := by
      show Continuous fun a : ℝ => qa x * a ^ 2 + qb x * x 4 ^ 2 + qc x * x 5 ^ 2 + qd x * x 6 ^ 2
      fun_prop
    have N3 : N (x 3) = -S := by
      show qa x * x 3 ^ 2 + qb x * x 4 ^ 2 + qc x * x 5 ^ 2 + qd x * x 6 ^ 2 = -S
      linarith
    have Np : 0 < N (x 3) := by linarith
    set s : ℝ → ℝ := fun a => Real.sqrt (-S / N a)
    have sc : ContinuousAt s (x 3) := Real.continuous_sqrt.continuousAt.comp (continuousAt_const.div Nc.continuousAt Np.ne')
    have s3 : s (x 3) = 1 := by
      show Real.sqrt (-S / N (x 3)) = 1
      rw [N3, div_self (by linarith), Real.sqrt_one]
    have c : ContinuousAt (fun a => mv x 0 (s a) a) (x 3) :=
      ContinuousAt.comp (f := fun a : ℝ => ((0 : ℝ), s a, a)) (g := fun z : ℝ × ℝ × ℝ => mv x z.1 z.2.1 z.2.2)
        (mv_cont x).continuousAt (continuousAt_const.prod (sc.prod continuousAt_id))
    have e3 : mv x 0 (s (x 3)) (x 3) = x := by rw [s3, mv_self]
    have U : ∀ᶠ a in 𝓝 (x 3), mv x 0 (s a) a ∈ t ∧ 0 < N a :=
      (c.eventually (show ∀ᶠ y in 𝓝 (mv x 0 (s (x 3)) (x 3)), y ∈ t by rw [e3]; exact ht)).and (Nc.continuousAt.eventually (lt_mem_nhds Np))
    have bad : {a : ℝ | Dl (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (2 * qa x * a) (gB x) (gC x) (gD x) = 0}.Finite := by
      refine Set.Finite.preimage (f := fun a : ℝ => 2 * qa x * a) (Function.Injective.injOn fun a b hab => ?_) (Dl_finite r0)
      exact mul_left_cancel₀ (mul_pos two_pos qp).ne' hab
    obtain ⟨a, ⟨a1, a2⟩, a3⟩ := ((infinite_of_mem_nhds (x 3) U).diff bad).nonempty
    refine ⟨_, a1, mv_dist hx _ _ _, ?_, ?_⟩
    · rw [mv_B]
      show Real.sqrt (-S / N a) ^ 2 * N a + (S - 0 * _) = 0
      rw [Real.sq_sqrt (div_pos (by linarith) a2).le, div_mul_cancel₀ _ a2.ne']
      ring
    · rw [mv_D]
      exact mul_ne_zero (pow_ne_zero 4 (Real.sqrt_pos.mpr (div_pos (by linarith) a2)).ne') a3
  · -- (α, β, γ, η) = 0 の点
    have ne : x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 := ⟨sub_ne_zero.mp hx.1, sub_ne_zero.mp hx.2.1, sub_ne_zero.mp hx.2.2⟩
    have z : x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
      by_contra k
      refine h (schur_neg ne.1 ne.2.1 ne.2.2 hB ?_)
      by_contra k'
      push_neg at k'
      exact k k'
    obtain ⟨z3, z4, z5, z6⟩ := z
    rw [z3, z4, z5, z6] at B0
    have S0 : schur (x 0) (x 1) (x 2) = 0 := by linarith
    set κ := (x 0 - x 1) ^ 2 - (x 0 - x 1) * (x 0 - x 2) + (x 0 - x 2) ^ 2
    have κp : 0 < κ := by
      have : 0 < (x 0 - x 1) ^ 2 := by
        have := hx.1
        positivity
      show 0 < (x 0 - x 1) ^ 2 - (x 0 - x 1) * (x 0 - x 2) + (x 0 - x 2) ^ 2
      nlinarith [sq_nonneg (x 0 - x 1 - 2 * (x 0 - x 2))]
    set g : ℝ → ℝ := fun e => Real.sqrt (e * κ / qa x)
    have gc : Continuous g := Real.continuous_sqrt.comp ((continuous_id.mul continuous_const).div_const _)
    have g0 : g 0 = 0 := by
      show Real.sqrt (0 * κ / qa x) = 0
      rw [zero_mul, zero_div, Real.sqrt_zero]
    have c : Continuous fun e => mv x e 1 (g e) := (mv_cont x).comp (continuous_id.prod_mk (continuous_const.prod_mk gc))
    have e0 : mv x 0 1 (g 0) = x := by
      have m := mv_self x
      rw [z3] at m
      rw [g0]
      exact m
    have U : ∀ᶠ e in 𝓝 (0 : ℝ), mv x e 1 (g e) ∈ t := c.continuousAt.eventually (show ∀ᶠ y in 𝓝 (mv x 0 1 (g 0)), y ∈ t by rw [e0]; exact ht)
    obtain ⟨e, e1, e2⟩ := ((U.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have ep : (0 : ℝ) < e := e2
    have pos : 0 < e * κ / qa x := div_pos (mul_pos ep κp) qp
    refine ⟨_, e1, mv_dist hx _ _ _, ?_, ?_⟩
    · rw [mv_B, z4, z5, z6, S0]
      show 1 ^ 2 * (qa x * Real.sqrt (e * κ / qa x) ^ 2 + _ + _ + _) + (0 - e * κ) = 0
      rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ qp.ne']
      ring
    · have b0 : gB x = 0 := by unfold gB; rw [z4, mul_zero]
      have c0 : gC x = 0 := by unfold gC; rw [z5, mul_zero]
      have d0 : gD x = 0 := by unfold gD; rw [z6, mul_zero]
      rw [mv_D, b0, c0, d0]
      have e : 1 ^ 4 * Dl (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (2 * qa x * g e) 0 0 0 = ((2 * qa x * g e) ^ 2 * (x 1 - x 2) ^ 3) ^ 2 := by
        unfold Dl
        ring
      rw [e]
      exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 (mul_pos (mul_pos two_pos qp) (Real.sqrt_pos.mpr pos)).ne') (pow_ne_zero 3 r0))

/-- 種類：定理。Δ ≠ 0 は開条件 -/
theorem gen_open : IsOpen {y : Fin 7 → ℝ | Dlt y ≠ 0} := by
  have c : Continuous (Dlt : (Fin 7 → ℝ) → ℝ) := by
    show Continuous fun x : Fin 7 → ℝ => Dl (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x)
    unfold Dl gA gB gC gD
    fun_prop
  exact isOpen_ne.preimage c

end CFT.Cartan.Jet
