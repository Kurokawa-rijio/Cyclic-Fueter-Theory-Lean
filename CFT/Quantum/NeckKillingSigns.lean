import CFT.Quantum.NeckTemperatureSigns
import CFT.Unification.NeckDilatonKillingAssembly

/-!
# 首の dilaton が選ぶ Killing ベクトルと温度：温度を仮定しない形

`neck_temperature_killing_classification` は実数の温度を仮定に置くので、A² + B² − C² < 0 の枝が空になる。
ここでは温度の存在も ξ が時間的であることも仮定せず、この枝では温度がないことを結論にする。
lapse の式 N² = φ²/ℓ² − I だけを仮定に置く。
-/

open Real

namespace CFT.NeckKillingSigns

/-- 首の dilaton φ = A sin(t/ℓ) + cos(t/ℓ)(B cosh(z/ℓ) + C sinh(z/ℓ))（定義） -/
noncomputable def phi (l A B C t z : ℝ) : ℝ :=
  A * sin (t / l) + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))

/-- ℓφ_t（定義） -/
noncomputable def phiT (l A B C t z : ℝ) : ℝ :=
  A * cos (t / l) - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))

/-- ℓφ_z / cos(t/ℓ)（定義） -/
noncomputable def phiZ (l B C z : ℝ) : ℝ := B * sinh (z / l) + C * cosh (z / l)

/-- 定理（中）：偏微分、Killing 方程式、不変量、加速度と 1/ℓ の大小の三つの類、
    温度の式（あるときは a² − 1/ℓ²、A² + B² − C² < 0 では実数の温度がない）、三つの類の代表 -/
theorem neck_killing_signs {l A B C t z N : ℝ} (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hN : N ≠ 0)
    (hN2 : N ^ 2 = phi l A B C t z ^ 2 / l ^ 2 - (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2) :
    (HasDerivAt (fun s => phi l A B C s z) (phiT l A B C t z / l) t ∧
     HasDerivAt (fun s => phi l A B C t s) (cos (t / l) * phiZ l B C z / l) z) ∧
    (NeckDilatonKilling.xiCovT l B C z = -((cos (t / l) * phiZ l B C z / l) / cos (t / l)) ∧
     deriv (fun _ : ℝ => NeckDilatonKilling.xiCovT l B C z) t = 0 ∧
     deriv (fun s => NeckDilatonKilling.xiCovZ l A B C t s) z
        - (-(cos (t / l) * sin (t / l) / l)) * NeckDilatonKilling.xiCovT l B C z = 0 ∧
     deriv (fun s => NeckDilatonKilling.xiCovZ l A B C s z) t
        + deriv (fun s => NeckDilatonKilling.xiCovT l B C s) z
        - 2 * (-(sin (t / l) / (l * cos (t / l)))) * NeckDilatonKilling.xiCovZ l A B C t z = 0) ∧
    phi l A B C t z ^ 2 - (-phiT l A B C t z ^ 2 + phiZ l B C z ^ 2) = A ^ 2 + B ^ 2 - C ^ 2 ∧
    (∀ T : ℝ, (2 * π * T) ^ 2 = (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2 / l ^ 2
        / (phi l A B C t z ^ 2 / l ^ 2 - (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2) →
      (2 * π * T) ^ 2 = (phi l A B C t z / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 - 1 / l ^ 2) ∧
    (0 < A ^ 2 + B ^ 2 - C ^ 2 → 1 / l ^ 2 < (phi l A B C t z / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2) ∧
    (A ^ 2 + B ^ 2 - C ^ 2 = 0 → (phi l A B C t z / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 = 1 / l ^ 2) ∧
    (A ^ 2 + B ^ 2 - C ^ 2 < 0 → (phi l A B C t z / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 < 1 / l ^ 2 ∧
      ¬ ∃ T : ℝ, (2 * π * T) ^ 2 = (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2 / l ^ 2
        / (phi l A B C t z ^ 2 / l ^ 2 - (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2)) ∧
    (B ≠ 0 → C ≠ 0 → 0 < (0 ^ 2 + B ^ 2 - 0 ^ 2) / l ^ 2 ∧ (0 ^ 2 + B ^ 2 - B ^ 2) / l ^ 2 = 0 ∧
      (0 ^ 2 + 0 ^ 2 - C ^ 2) / l ^ 2 < 0) := by
  obtain ⟨hk1, -, hk3, hk4, hk5⟩ := NeckDilatonKilling.dilaton_killing_vector l A B C t z hl hc
  have hinv : phi l A B C t z ^ 2 - (-phiT l A B C t z ^ 2 + phiZ l B C z ^ 2) = A ^ 2 + B ^ 2 - C ^ 2 :=
    CFT.BridgeThermal.dilaton_invariant l A B C t z
  have e1 : ∀ x : ℝ, x = l * (x / l) := fun x => (mul_div_cancel₀ x hl).symm
  have e2 : ∀ x : ℝ, x = l * (cos (t / l) * x / l) / cos (t / l) := fun x => by
    rw [← e1, mul_div_cancel_left₀ x hc]
  obtain ⟨-, s1, s2, s3, s4⟩ := NeckTemperatureSigns.neck_temperature_signs hl hc hN hinv
    (e1 (phiT l A B C t z)) (e2 (phiZ l B C z)) rfl hN2
  exact ⟨NeckDilatonKilling.dilaton_partial_derivs l A B C t z hl, ⟨hk1, hk3, hk4, hk5⟩, hinv, s1, s2, s3, s4,
    fun hB hC => CFT.BridgeThermal.three_classes l B C hl hB hC⟩

theorem phi_zero (B C : ℝ) : phi 1 0 B C 0 0 = B := by simp [phi]

/-- 定理（中）：どの枝にも例がある（ℓ = 1、t = z = 0） -/
theorem killing_signs_nonempty : hyp% neck_killing_signs := by
  have hc : cos ((0 : ℝ) / 1) ≠ 0 := by simp
  have hp := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 0, 2, 1, 0, 0, 1, one_ne_zero, hc, one_ne_zero, by rw [phi_zero]; norm_num, trivial⟩
  · exact ⟨1, 0, 5 / 4, 1, 0, 0, 1, one_ne_zero, hc, one_ne_zero, by rw [phi_zero]; norm_num, 3 / (8 * π),
      by rw [phi_zero, show 2 * π * (3 / (8 * π)) = 3 / 4 by field_simp <;> ring]; norm_num, trivial⟩
  · exact ⟨1, 0, 2, 1, 0, 0, 1, one_ne_zero, hc, one_ne_zero, by rw [phi_zero]; norm_num, by norm_num, trivial⟩
  · exact ⟨1, 0, 1, 1, 0, 0, 1, one_ne_zero, hc, one_ne_zero, by rw [phi_zero]; norm_num, by norm_num, trivial⟩
  · exact ⟨1, 0, 0, 1, 0, 0, 1, one_ne_zero, hc, one_ne_zero, by rw [phi_zero]; norm_num, by norm_num, trivial⟩
  · exact ⟨1, 0, 2, 1, 0, 0, 1, one_ne_zero, hc, one_ne_zero, by rw [phi_zero]; norm_num, two_ne_zero, one_ne_zero,
      trivial⟩

end CFT.NeckKillingSigns
