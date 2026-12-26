/-
  重なりの定数 κ は正の実数で、√ε の大きさ（VI.8-B の道具）。

  κ ≥ (e^{−D}/2R)√ε、D = K(B)/2R²、√ε ≤ Re^{−D}/1600（`kap_lower`）。
-/
import CFT.Quantum.PacketChoose

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy CFT.Overlap

variable {ε R B : ℝ} {ι : Type}

theorem kap_eq (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) :
    kap R S s α β = ∑ i ∈ s, ((α i ^ 2 + β i ^ 2 : ℝ) : ℂ) * ∫ t in J, F (R ^ 2 / (2 * ε)) ((S.E i - R ^ 2) / (2 * ε)) t := by
  unfold kap Kf J
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_finset_sum _ fun i _ => (continuous_const.mul (F_cont _ _)).integrableOn_Ioc]
  exact Finset.sum_congr rfl fun i _ => integral_mul_left _ _

/-- 定理（中）：κ は実数 -/
theorem kap_real (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : kap R S s α β = ((kap R S s α β).re : ℂ) := by
  refine (conj_eq_iff_re.1 ?_).symm
  rw [kap_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := F_real (R ^ 2 / (2 * ε)) ((S.E i - R ^ 2) / (2 * ε))
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h
  rw [map_mul, conj_ofReal]
  exact congrArg _ h

/-- 広がりの定数（定義） -/
noncomputable def Dk (R B : ℝ) : ℝ := KH B / (2 * R ^ 2)

theorem KH_pos (B : ℝ) : 0 < KH B := by
  unfold KH
  have := sq_nonneg (4 * B ^ 3 + 4 * B)
  have := sq_nonneg (6 * B ^ 2 + 3)
  have := sq_nonneg B
  linarith

/-- κ の下からの評価の定数（定義） -/
noncomputable def k0 (R B : ℝ) : ℝ := Real.exp (-(Dk R B)) / (2 * R)

/-- 定理（重・主） -/
theorem kap_lower (hε : 0 < ε) (hR : 0 < R) {c0 P0 : ℝ} (hE : P0 ^ 2 + V c0 = R ^ 2) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ} (g : Good ε B c0 P0 S s α β)
    (ht : √ε ≤ R * Real.exp (-(Dk R B)) / 1600) : k0 R B * √ε ≤ (kap R S s α β).re := by
  have hk : 0 < R ^ 2 / (2 * ε) := by positivity
  have sp := g.sp
  rw [hE] at sp
  have hD : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) * ((S.E i - R ^ 2) / (2 * ε)) ^ 2 ≤ Dk R B * (R ^ 2 / (2 * ε)) := by
    have e : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) * ((S.E i - R ^ 2) / (2 * ε)) ^ 2 = (∑ i ∈ s, (S.E i - R ^ 2) ^ 2 * (α i ^ 2 + β i ^ 2)) / (4 * ε ^ 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by field_simp; ring
    have e2 : Dk R B * (R ^ 2 / (2 * ε)) = KH B * ε / (4 * ε ^ 2) := by unfold Dk; field_simp; ring
    rw [e, e2]
    exact div_le_div_of_nonneg_right sp (by positivity)
  have h := kappa_lower (D := Dk R B) hk s (w := fun i => α i ^ 2 + β i ^ 2) (δ := fun i => (S.E i - R ^ 2) / (2 * ε)) (fun i _ => by positivity) g.ge g.le1
    (div_nonneg (KH_pos B).le (by positivity) : 0 ≤ Dk R B) hD
  rw [kap_eq]
  refine le_trans ?_ h
  set t := √ε with ht0
  have t0 : 0 < t := Real.sqrt_pos.2 hε
  have et : ε = t ^ 2 := (Real.sq_sqrt hε.le).symm
  set E := Real.exp (-(Dk R B))
  have E0 : 0 < E := Real.exp_pos _
  have q : 2 * t / R ≤ √(2 * Real.pi / (R ^ 2 / (2 * ε))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 : 2 * Real.pi / (R ^ 2 / (2 * ε)) = 4 * Real.pi * t ^ 2 / R ^ 2 := by rw [et]; field_simp; ring
    rw [e1, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.pi_gt_three, sq_nonneg t]
  have q2 := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ E / 2)
  have e3 : 400 / (R ^ 2 / (2 * ε)) = 800 * t ^ 2 / R ^ 2 := by rw [et]; field_simp; ring
  have q3 : 800 * t ^ 2 / R ^ 2 ≤ E * t / (2 * R) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1600 * R * t)
    nlinarith
  have e4 : 2 * t / R * (E / 2) = E * t / (2 * R) + E * t / (2 * R) := by field_simp; ring
  have e5 : k0 R B * t = E * t / (2 * R) := by unfold k0; ring
  rw [e3, e5]
  linarith

end CFT.WavePacket
