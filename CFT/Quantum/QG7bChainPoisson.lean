/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第3段 (2026-11-22):
  鎖の和への組立て (3b-3) — Poisson の公式

  命題帳 QG7b-3b-3: 鎖の和 Σ_{k∈ℤ} 1/(ρ² + (z - kβ)²) を
  3a の総和可能性 + 3b-1 (cot の差) + 3b-2 (部分分数展開) から組み立てる。
  部分分数 1/(ρ²+w²) = (1/(2iρ))·(1/(w-iρ) - 1/(w+iρ)) により
  鎖の項は cot の引数 w₊ = (z+iρ)/β・w₋ = (z-iρ)/β の差に帰着し、
  差の級数は項 ~1/k² で絶対収束するため ℤ 上の ∑' が取れる。
  主定理: ∑' k, 1/(ρ²+(z-kβ)²) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β)-cos(2πz/β))。
  数値確認済み (4 例、誤差 ~1e-30)。
  定理 12 件。
-/
import CFT.Quantum.QG7bPartialFractionsIntSum
import CFT.Quantum.QG7bPoissonFourier
import CFT.Quantum.QG7bChainSum
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- w₊ = (z + iρ)/β。cot の引数。 -/
noncomputable def qg7bWPlus (z ρ β : ℝ) : ℂ := ((z / β : ℝ) : ℂ) + ((ρ / β : ℝ) : ℂ) * Complex.I

/-- w₋ = (z - iρ)/β。cot の引数。 -/
noncomputable def qg7bWMinus (z ρ β : ℝ) : ℂ := ((z / β : ℝ) : ℂ) - ((ρ / β : ℝ) : ℂ) * Complex.I

theorem qg7bWPlus_im {z ρ β : ℝ} : (qg7bWPlus z ρ β).im = ρ / β := by simp [qg7bWPlus]

theorem qg7bWMinus_im {z ρ β : ℝ} : (qg7bWMinus z ρ β).im = -(ρ / β) := by simp [qg7bWMinus]

/-- 対称部分和は総和可能な ℤ 上の級数の tsum に収束する。
    HasSum の定義 (Finset 上の atTop への収束) と、
    Icc (-N) N が Finset ℤ で cofinal であることによる。 -/
theorem qg7b_sym_sum_tendsto_tsum {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k)
      atTop (𝓝 (∑' k, f k)) := by
  have hcofinal : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b.sup (fun k => k.natAbs), fun n hn k hk => ?_⟩
    rw [Finset.mem_Icc]
    have hkN : k.natAbs ≤ n := le_trans (le_sup hk) hn
    omega
  exact hf.hasSum.comp hcofinal

/-- 部分分数の差: 1/(w₋-k) - 1/(w₊-k) = 2iρβ·(鎖の項)。 -/
theorem qg7b_chain_term_diff {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (k : ℤ) :
    (1 / (qg7bWMinus z ρ β - (k : ℂ)) - 1 / (qg7bWPlus z ρ β - (k : ℂ)))
      = 2 * Complex.I * (ρ : ℂ) * (β : ℂ) * (qg7bChainTerm ρ z β k : ℂ) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
  have hAm : qg7bWMinus z ρ β - (k : ℂ) ≠ 0 := by
    intro h
    have him : (qg7bWMinus z ρ β - (k : ℂ)).im = -(ρ / β) := by simp [qg7bWMinus]
    rw [h] at him
    simp only [Complex.zero_im] at him
    have hpos := div_pos hρ hβ
    linarith
  have hAp : qg7bWPlus z ρ β - (k : ℂ) ≠ 0 := by
    intro h
    have him : (qg7bWPlus z ρ β - (k : ℂ)).im = ρ / β := by simp [qg7bWPlus]
    rw [h] at him
    simp only [Complex.zero_im] at him
    have hpos := div_pos hρ hβ
    linarith
  have hnum : 1 * (qg7bWPlus z ρ β - (k : ℂ)) - (qg7bWMinus z ρ β - (k : ℂ)) * 1
      = 2 * ((ρ / β : ℝ) : ℂ) * Complex.I := by
    simp only [qg7bWPlus, qg7bWMinus]
    push_cast
    ring
  have hden : (qg7bWMinus z ρ β - (k : ℂ)) * (qg7bWPlus z ρ β - (k : ℂ))
      = (((ρ : ℂ) ^ 2 + ((z : ℂ) - (k : ℂ) * (β : ℂ)) ^ 2) / (β : ℂ) ^ 2) := by
    simp only [qg7bWPlus, qg7bWMinus]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpos : (0:ℝ) < ρ ^ 2 + (z - (k : ℝ) * β) ^ 2 := by
    have h1 : (0:ℝ) < ρ ^ 2 := by positivity
    have h2 : (0:ℝ) ≤ (z - (k : ℝ) * β) ^ 2 := sq_nonneg _
    linarith
  have hden0 : ((ρ : ℂ) ^ 2 + ((z : ℂ) - (k : ℂ) * (β : ℂ)) ^ 2) ≠ 0 := by
    have heq : ((ρ : ℂ) ^ 2 + ((z : ℂ) - (k : ℂ) * (β : ℂ)) ^ 2)
        = ((ρ ^ 2 + (z - (k : ℝ) * β) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq]
    exact_mod_cast ne_of_gt hpos
  rw [div_sub_div _ _ hAm hAp, hnum, hden]
  simp only [qg7bChainTerm]
  push_cast
  field_simp
  ring

/-- 部分分数: 鎖の項 = (1/(2iρβ))·(1/(w₋-k) - 1/(w₊-k))。 -/
theorem qg7b_chain_term_pf {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (k : ℤ) :
    (qg7bChainTerm ρ z β k : ℂ)
      = (1 / (2 * Complex.I * (ρ : ℂ) * (β : ℂ)))
        * (1 / (qg7bWMinus z ρ β - (k : ℂ)) - 1 / (qg7bWPlus z ρ β - (k : ℂ))) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
  have h2iρβ : (2 : ℂ) * Complex.I * (ρ : ℂ) * (β : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hρc) hβc
  rw [qg7b_chain_term_diff hρ hβ k]
  field_simp

/-- 差の級数は ℤ 上で総和可能 (項 ~1/k²)。ノルムは 2ρβ·(鎖の項)。 -/
theorem qg7b_diff_summable {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    Summable (fun k : ℤ => (1 / (qg7bWMinus z ρ β - (k : ℂ))
      - 1 / (qg7bWPlus z ρ β - (k : ℂ)))) := by
  have hbound : Summable (fun k : ℤ => 2 * ρ * β * qg7bChainTerm ρ z β k) :=
    (qg7b_chain_summable hβ).mul_left (2 * ρ * β)
  apply Summable.of_norm_bounded (fun k : ℤ => 2 * ρ * β * qg7bChainTerm ρ z β k) hbound
  intro k
  have hnorm : ‖1 / (qg7bWMinus z ρ β - (k : ℂ)) - 1 / (qg7bWPlus z ρ β - (k : ℂ))‖
      = 2 * ρ * β * qg7bChainTerm ρ z β k := by
    rw [qg7b_chain_term_diff hρ hβ k]
    have hcast : (2 * Complex.I * (ρ : ℂ) * (β : ℂ) * (qg7bChainTerm ρ z β k : ℂ))
        = (((2 * ρ * β * qg7bChainTerm ρ z β k : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [hcast, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg]
    have hc : (0:ℝ) ≤ qg7bChainTerm ρ z β k := qg7b_chain_term_nonneg k
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hρ)) (le_of_lt hβ)) hc
  rw [hnorm]

/-- w₊ での対称部分和 → π cot πw₊。球は w₊ 自身を中心とし、
    分離 δ = ρ/β (虚部が ρ/β だけ離れていることによる)。 -/
theorem qg7b_sym_sum_tendsto_wPlus {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        1 / (qg7bWPlus z ρ β - (k : ℂ)))
      atTop (𝓝 (Real.pi * Complex.cot (Real.pi * qg7bWPlus z ρ β))) := by
  have hδ : (0:ℝ) < ρ / β := div_pos hρ hβ
  have hr : (0:ℝ) < ρ / β / 2 := half_pos hδ
  have hnorm : ρ / β ≤ ‖qg7bWPlus z ρ β‖ := by
    have hle : |(qg7bWPlus z ρ β).im| ≤ ‖qg7bWPlus z ρ β‖ := RCLike.abs_im_le_norm (qg7bWPlus z ρ β)
    rw [qg7bWPlus_im, abs_of_nonneg (le_of_lt hδ)] at hle
    exact hle
  have hsep : ∀ k : ℤ, k ≠ 0 → ρ / β ≤ ‖qg7bWPlus z ρ β - (k : ℂ)‖ := by
    intro k _
    have hle : |(qg7bWPlus z ρ β - (k : ℂ)).im| ≤ ‖qg7bWPlus z ρ β - (k : ℂ)‖ :=
      RCLike.abs_im_le_norm (qg7bWPlus z ρ β - (k : ℂ))
    have him : (qg7bWPlus z ρ β - (k : ℂ)).im = ρ / β := by simp [qg7bWPlus]
    rw [him, abs_of_nonneg (le_of_lt hδ)] at hle
    exact hle
  exact qg7b_sym_sum_tendsto hr hδ le_rfl (by linarith) hsep (Metric.mem_ball_self hr)

/-- w₋ での対称部分和 → π cot πw₋。 -/
theorem qg7b_sym_sum_tendsto_wMinus {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        1 / (qg7bWMinus z ρ β - (k : ℂ)))
      atTop (𝓝 (Real.pi * Complex.cot (Real.pi * qg7bWMinus z ρ β))) := by
  have hδ : (0:ℝ) < ρ / β := div_pos hρ hβ
  have hr : (0:ℝ) < ρ / β / 2 := half_pos hδ
  have hnorm : ρ / β ≤ ‖qg7bWMinus z ρ β‖ := by
    have hle : |(qg7bWMinus z ρ β).im| ≤ ‖qg7bWMinus z ρ β‖ := RCLike.abs_im_le_norm (qg7bWMinus z ρ β)
    rw [qg7bWMinus_im, abs_neg, abs_of_nonneg (le_of_lt hδ)] at hle
    exact hle
  have hsep : ∀ k : ℤ, k ≠ 0 → ρ / β ≤ ‖qg7bWMinus z ρ β - (k : ℂ)‖ := by
    intro k _
    have hle : |(qg7bWMinus z ρ β - (k : ℂ)).im| ≤ ‖qg7bWMinus z ρ β - (k : ℂ)‖ :=
      RCLike.abs_im_le_norm (qg7bWMinus z ρ β - (k : ℂ))
    have him : (qg7bWMinus z ρ β - (k : ℂ)).im = -(ρ / β) := by simp [qg7bWMinus]
    rw [him, abs_neg, abs_of_nonneg (le_of_lt hδ)] at hle
    exact hle
  exact qg7b_sym_sum_tendsto hr hδ le_rfl (by linarith) hsep (Metric.mem_ball_self hr)

/-- 差の ℤ 上の和: ∑' (1/(w₋-k) - 1/(w₊-k)) = π cot πw₋ - π cot πw₊。 -/
theorem qg7b_diff_tsum {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∑' k : ℤ, (1 / (qg7bWMinus z ρ β - (k : ℂ)) - 1 / (qg7bWPlus z ρ β - (k : ℂ)))
      = Real.pi * Complex.cot (Real.pi * qg7bWMinus z ρ β)
        - Real.pi * Complex.cot (Real.pi * qg7bWPlus z ρ β) := by
  apply tendsto_nhds_unique
    (qg7b_sym_sum_tendsto_tsum (qg7b_diff_summable hρ hβ))
  have h := (qg7b_sym_sum_tendsto_wMinus (z := z) hρ hβ).sub
    (qg7b_sym_sum_tendsto_wPlus (z := z) hρ hβ)
  exact Filter.Tendsto.congr (fun N => (Finset.sum_sub_distrib).symm) h

/-- 鎖の Poisson 公式 (複素・有理形)。 -/
theorem qg7b_chain_poisson_complex {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∑' k : ℤ, (qg7bChainTerm ρ z β k : ℂ)
      = (((Real.pi / (β * ρ)) * ((1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
          / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
            + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)) : ℝ) : ℂ) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
  have hsum : ∑' k : ℤ, (qg7bChainTerm ρ z β k : ℂ)
      = (1 / (2 * Complex.I * (ρ : ℂ) * (β : ℂ))) * ∑' k : ℤ,
          (1 / (qg7bWMinus z ρ β - (k : ℂ)) - 1 / (qg7bWPlus z ρ β - (k : ℂ))) := by
    rw [← Summable.tsum_mul_left _ (qg7b_diff_summable hρ hβ)]
    exact tsum_congr (fun k => qg7b_chain_term_pf hρ hβ k)
  have hcot := qg7b_cot_diff (u := z / β) (v := ρ / β) (div_pos hρ hβ)
  have hX : (Real.pi : ℂ) * Complex.cot (Real.pi * qg7bWMinus z ρ β)
        - (Real.pi : ℂ) * Complex.cot (Real.pi * qg7bWPlus z ρ β)
      = 2 * Real.pi * Complex.I
        * (((1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
          / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
            + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)) : ℂ) := by
    simp only [qg7bWPlus, qg7bWMinus]
    rw [mul_sub] at hcot
    linear_combination -hcot
  rw [hsum, qg7b_diff_tsum hρ hβ, hX]
  have hfac : (1 / (2 * Complex.I * (ρ : ℂ) * (β : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I)
      = ((Real.pi / (β * ρ) : ℝ) : ℂ) := by
    have h2iρβ : (2 : ℂ) * Complex.I * (ρ : ℂ) * (β : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hρc) hβc
    push_cast
    field_simp
    ring
  calc (1 / (2 * Complex.I * (ρ : ℂ) * (β : ℂ)))
        * (2 * (Real.pi : ℂ) * Complex.I
          * (((1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
            / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
              + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)) : ℂ))
      = ((1 / (2 * Complex.I * (ρ : ℂ) * (β : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I))
        * (((1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
          / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
            + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)) : ℂ) := by ring
    _ = ((Real.pi / (β * ρ) : ℝ) : ℂ)
        * (((1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
          / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
            + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)) : ℂ) := by rw [hfac]
    _ = (((Real.pi / (β * ρ)) * ((1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
          / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
            + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)) : ℝ) : ℂ) := by
        push_cast
        ring

/-- 有理形から sinh/cosh 形への書き換え。 -/
theorem qg7b_rat_eq_sinh_cosh {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    (1 - (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
      / (1 - 2 * Real.exp (-2 * Real.pi * (ρ / β)) * Real.cos (2 * Real.pi * (z / β))
        + (Real.exp (-2 * Real.pi * (ρ / β))) ^ 2)
    = Real.sinh (2 * Real.pi * ρ / β)
      / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) := by
  have hR := qg7b_rat_to_sinh_cosh (a := 2 * Real.pi * (ρ / β)) (θ := 2 * Real.pi * (z / β))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos hρ hβ))
  have e1 : Real.exp (-2 * Real.pi * (ρ / β)) = Real.exp (-(2 * Real.pi * (ρ / β))) := by
    congr 1
    ring
  have e2 : Real.sinh (2 * Real.pi * ρ / β) = Real.sinh (2 * Real.pi * (ρ / β)) := by
    congr 1
    ring
  have e3 : Real.cosh (2 * Real.pi * ρ / β) = Real.cosh (2 * Real.pi * (ρ / β)) := by
    congr 1
    ring
  have e4 : Real.cos (2 * Real.pi * z / β) = Real.cos (2 * Real.pi * (z / β)) := by
    congr 1
    ring
  rw [e1, e2, e3, e4]
  exact hR

/-- 鎖の Poisson 公式 (主定理):
    ∑_{k∈ℤ} 1/(ρ²+(z-kβ)²) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β)-cos(2πz/β))。 -/
theorem qg7b_chain_poisson {ρ z β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∑' k : ℤ, qg7bChainTerm ρ z β k
      = (Real.pi / (β * ρ)) * (Real.sinh (2 * Real.pi * ρ / β)
          / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β))) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, qg7b_chain_poisson_complex hρ hβ]
  congr 1
  rw [qg7b_rat_eq_sinh_cosh hρ hβ]

end CFT.QG7b
