/-
  積の波束 ψ_η(x, f) = X_η(x)u_η(f) の内積（VI.8-B の道具）。

  ⟨ψ_η′, ψ_η⟩ = Σ_i|c_i|²F(k, δ_i, η − η′)、k = R²/2ε、δ_i = (E_i − R²)/2ε（`psi_inner`）。F は GaussOverlap.lean の関数。
-/
import CFT.Quantum.PacketCircle
import CFT.Quantum.PacketEvolved
import CFT.Foundations.GaussOverlapInt

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent

variable {ε R : ℝ}

theorem conj_ck (z : ℂ) (x : ℝ) : (starRingEnd ℂ) (ck ε z x) = ck ε ((starRingEnd ℂ) z) x := by
  unfold ck
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_sub, map_add, map_mul, map_neg, conj_ofReal, map_ofNat]

theorem zc_mul (r η η' : ℝ) : zc r η * (starRingEnd ℂ) (zc r η') = r ^ 2 * cexp (-(((η - η' : ℝ) : ℂ) * I)) := by
  unfold zc
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, conj_ofReal, conj_ofReal, conj_I]
  have e : cexp (-(((η - η' : ℝ) : ℂ) * I)) = cexp (-(η * I)) * cexp (-(η' * -I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  ring

/-- 定理（中・主）：x の側の内積 -/
theorem Xw_inner (hε : 0 < ε) (η η' : ℝ) :
    ∫ x, (starRingEnd ℂ) (Xw ε R η' x) * Xw ε R η x = cexp ((R ^ 2 / (2 * ε) : ℝ) * (cexp (-(((η - η' : ℝ) : ℂ) * I)) - 1)) := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  set z := zc (R / 2) η
  set z' := (starRingEnd ℂ) (zc (R / 2) η')
  have e : ∀ x : ℝ, (starRingEnd ℂ) (Xw ε R η' x) * Xw ε R η x
      = ((Nx ε R ^ 2 : ℝ) : ℂ) * cexp ((((-(1 / ε) : ℝ)) : ℂ) * x ^ 2 + (2 * (z + z') / ε) * x + (-(z * z) - z' * z') / ε) := fun x => by
    unfold Xw
    rw [map_mul, conj_ofReal, conj_ck]
    have : ck ε z' x * ck ε z x = cexp ((((-(1 / ε) : ℝ)) : ℂ) * x ^ 2 + (2 * (z + z') / ε) * x + (-(z * z) - z' * z') / ε) := by
      unfold ck
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [← this]
    push_cast
    ring
  have hb : (((-(1 / ε) : ℝ)) : ℂ).re < 0 := by rw [ofReal_re]; have : 0 < 1 / ε := by positivity
                                                linarith
  rw [integral_congr_ae (Eventually.of_forall e), integral_mul_left, integral_cexp_quadratic hb]
  have hp : 0 < Real.pi * ε := by positivity
  have e1 : ((Real.pi : ℂ) / -(((-(1 / ε) : ℝ)) : ℂ)) ^ (1 / 2 : ℂ) = ((√(Real.pi * ε) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le]
    push_cast
    congr 1
    field_simp
  have e2 : Nx ε R ^ 2 = 1 / √(Real.pi * ε) * Real.exp (-(R ^ 2 / (2 * ε))) := by
    unfold Nx
    rw [mul_pow, gN_sq hε, ← Real.exp_nat_mul]
    congr 2
    push_cast
    field_simp
    ring
  have s0 : ((√(Real.pi * ε) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  have e3 : (-(z * z) - z' * z') / ε - (2 * (z + z') / ε) ^ 2 / (4 * (((-(1 / ε) : ℝ)) : ℂ)) = 2 * (z * z') / ε := by
    push_cast
    field_simp
    ring
  rw [e1, e2, e3, zc_mul, ofReal_mul, ofReal_exp]
  have e4 : cexp ((R ^ 2 / (2 * ε) : ℝ) * (cexp (-(((η - η' : ℝ) : ℂ) * I)) - 1))
      = cexp ((-(R ^ 2 / (2 * ε)) : ℝ)) * cexp (2 * (((R / 2 : ℝ) : ℂ) ^ 2 * cexp (-(((η - η' : ℝ) : ℂ) * I))) / ε) := by
    rw [← Complex.exp_add]
    congr 1
    generalize cexp (-(((η - η' : ℝ) : ℂ) * I)) = T
    push_cast
    field_simp
    ring
  have key : ∀ Q A B : ℂ, Q ≠ 0 → 1 / Q * A * (Q * B) = A * B := fun Q A B h => by
    rw [show 1 / Q * A * (Q * B) = 1 / Q * Q * (A * B) by ring, one_div_mul_cancel h, one_mul]
  rw [e4, ofReal_div, ofReal_one]
  exact key _ _ _ s0

variable {ι : Type}

/-- 積の波束（定義） -/
noncomputable def psi (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η : ℝ) (q : ℝ × ℝ) : ℂ := Xw ε R η q.1 * uw S s α β η q.2

/-- 定理（中・主）：積の波束の内積 -/
theorem psi_inner (hε : 0 < ε) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η η' : ℝ) :
    ∫ q, (starRingEnd ℂ) (psi R S s α β η' q) * psi R S s α β η q
      = ∑ i ∈ s, ((α i ^ 2 + β i ^ 2 : ℝ) : ℂ) * CFT.Overlap.F (R ^ 2 / (2 * ε)) ((S.E i - R ^ 2) / (2 * ε)) (η - η') := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have e : ∀ q : ℝ × ℝ, (starRingEnd ℂ) (psi R S s α β η' q) * psi R S s α β η q
      = ((starRingEnd ℂ) (Xw ε R η' q.1) * Xw ε R η q.1) * ((starRingEnd ℂ) (uw S s α β η' q.2) * uw S s α β η q.2) := fun q => by
    unfold psi; rw [map_mul]; ring
  have v : ∫ q : ℝ × ℝ, ((starRingEnd ℂ) (Xw ε R η' q.1) * Xw ε R η q.1) * ((starRingEnd ℂ) (uw S s α β η' q.2) * uw S s α β η q.2)
      = (∫ x, (starRingEnd ℂ) (Xw ε R η' x) * Xw ε R η x) * ∫ f, (starRingEnd ℂ) (uw S s α β η' f) * uw S s α β η f :=
    integral_prod_mul (fun x => (starRingEnd ℂ) (Xw ε R η' x) * Xw ε R η x) fun f => (starRingEnd ℂ) (uw S s α β η' f) * uw S s α β η f
  rw [integral_congr_ae (Eventually.of_forall e), v, Xw_inner hε, uw_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k : CFT.Overlap.F (R ^ 2 / (2 * ε)) ((S.E i - R ^ 2) / (2 * ε)) (η - η')
      = cexp ((R ^ 2 / (2 * ε) : ℝ) * (cexp (-(((η - η' : ℝ) : ℂ) * I)) - 1)) * cexp ((nu ε S.E i * (η - η') : ℝ) * I) := by
    unfold CFT.Overlap.F nu
    rw [← Complex.exp_add]
    congr 1
    generalize cexp (-(((η - η' : ℝ) : ℂ) * I)) = T
    push_cast
    field_simp
    ring
  rw [k]
  ring

end CFT.WavePacket
