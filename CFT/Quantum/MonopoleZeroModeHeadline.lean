/-
  鍵 K2（VII.7）：見出し「ゼロモード厳密解、2|q| 個、カイラリティ sign(q)」（S² の単極子の Dirac 方程式）の組立て。

  仮定は 2q ∈ ℤ だけ（Dirac の量子化条件。北と南の移行関数 e^{2iqφ} が一価であることと同値）。指数定理は使わない。
    作用素：Dψ = Σ_a γ^a(e_aψ − ¼Σω_abk γ^bγ^kψ + iA(e_a)ψ)、S² の計量 dθ² + sin²θdφ²、A = q cos θ dφ、F = −q sin θ dθ∧dφ
    ゼロモード：帯 0 < θ < π で微分可能、S² の束の切断の条件、Dψ = 0、∫|ψ|² sin θ dθdφ < ∞ をみたす ψ の全体 `zeroModes q`
    結論：dim_ℂ zeroModes q = 2|q|、基底は明示形、すべて σ_zψ = sign(q)ψ
  符号の約束：γ₁ = σ_x（∂_θ）、γ₂ = σ_y（∂_φ/sin θ）、γ⁵ = −iγ₁γ₂ = σ_z、共変微分は d + iA。
  向き（γ⁵ の符号）を逆にするか、A の符号（または d − iA）を逆にすると sign(q) は −sign(q) になる。両方逆なら変わらない。
  D は i を掛けていないので反自己共役（−iD が自己共役）で、ゼロモードは同じ。
-/
import CFT.Quantum.MonopoleZeroModeComplete
import Mathlib.Data.Real.Sign

namespace CFT.MonopoleDirac -- VII.7 見出し

open Real Set MeasureTheory

/-- 補題（中）：2q = n のとき、ゼロモードをもつ成分 i を選ぶ（2εq = |n|、εq = |q|、q ≠ 0 なら ε = sign q） -/
theorem index_choice {q : ℝ} {n : ℤ} (hq : 2 * q = n) :
    ∃ i : Fin 2, 2 * (sgn i * q) = (n.natAbs : ℝ) ∧ sgn i * q = |q| ∧ (q ≠ 0 → Real.sign q = sgn i) := by
  have ha : (n.natAbs : ℝ) = 2 * |q| := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← hq, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rcases le_or_lt 0 q with h | h
  · refine ⟨0, ?_, ?_, fun h0 => ?_⟩
    · rw [ha, sgn_zero, one_mul, abs_of_nonneg h]
    · rw [sgn_zero, one_mul, abs_of_nonneg h]
    · exact Real.sign_of_pos (lt_of_le_of_ne h (Ne.symm h0))
  · refine ⟨1, ?_, ?_, fun _ => ?_⟩
    · rw [ha, sgn_one, neg_one_mul, abs_of_neg h]
    · rw [sgn_one, neg_one_mul, abs_of_neg h]
    · exact Real.sign_of_neg h

/-- 補題（中）：ほかの成分が 0 なら σ_z v = ε v -/
theorem chirality_of_comp {i : Fin 2} {v : Fin 2 → ℂ} (h : ∀ k, k ≠ i → v k = 0) :
    CFT.FrameDirac.pauliL 2 v = sgn i • v := by
  rw [CFT.FrameDirac.pauli_2]
  funext k
  rcases fin_two_cases i with rfl | rfl
  · have h1 := h 1 (by decide)
    rcases fin_two_cases k with rfl | rfl
    · show v 0 = (1 : ℝ) • v 0
      rw [one_smul]
    · show -v 1 = (1 : ℝ) • v 1
      rw [h1, neg_zero, smul_zero]
  · have h1 := h 0 (by decide)
    rcases fin_two_cases k with rfl | rfl
    · show v 0 = (-1 : ℝ) • v 0
      rw [h1, smul_zero]
    · show -v 1 = (-1 : ℝ) • v 1
      rw [neg_one_smul]

/-- 定理（重）：ゼロモードはすべて γ⁵ = −iγ₁γ₂ の固有値 sign(q) の固有ベクトル。仮定：2q は整数 -/
theorem zeroModes_chirality {q : ℝ} {n : ℤ} (hq : 2 * q = n) {ψ : ℝ × ℝ → Fin 2 → ℂ} (hψ : ψ ∈ zeroModes q)
    (x : ℝ × ℝ) : (-Complex.I) • gam 0 (gam 1 (ψ x)) = Real.sign q • ψ x := by
  have h : IsZeroMode q ψ := hψ
  obtain ⟨i, h1, h2, h3⟩ := index_choice hq
  have hv : ∀ k, k ≠ i → ψ x k = 0 := by
    intro k hk
    refine comp_vanish h (N := n.natAbs) ?_ x
    rw [sgn_ne hk, ← h1]
    ring1
  rw [gam_chirality]
  by_cases h0 : q = 0
  · have hi : ψ x i = 0 := by
      refine comp_vanish h (N := 0) ?_ x
      rw [h0]
      norm_num
    have hz : ψ x = 0 := by
      funext k
      by_cases hk : k = i
      · exact (congrArg (ψ x) hk).trans hi
      · exact hv k hk
    rw [hz, map_zero, smul_zero]
  · rw [h3 h0]
    exact chirality_of_comp hv

/-- 定理（中）：q = 0 ではゼロモードはない -/
theorem zeroModes_zero_charge : zeroModes 0 = ⊥ := by
  have hN : 2 * (sgn 0 * (0 : ℝ)) = ((0 : ℕ) : ℝ) := by
    rw [mul_zero, mul_zero, Nat.cast_zero]
  rw [zeroModes_eq_span hN, Submodule.span_eq_bot]
  rintro _ ⟨j, _⟩
  exact j.elim0

/-- 見出しの定理（重、VII.7）：2q = n ∈ ℤ のとき
    1. 作用素：枠の Dirac 作用素から Dψ = σ_x(∂_θ + ½cot θ)ψ + σ_y(1/sin θ)(∂_φ + iq cos θ)ψ
    2. 磁束：|∫_{S²}F|/(2π) = 2|q|
    3. 切断：北でも南でも、極でなめらかなゲージと枠の成分が一価 ⇔ ψ(θ, φ + 2π) = e^{2πi(q+1/2)}ψ(θ, φ)。
       e^{imφ} が条件をみたす ⇔ m ∈ q + 1/2 + ℤ
    4. 二乗：D²[e^{imφ}(sin θ)^{−1/2}u] = −e^{imφ}(sin θ)^{−1/2}(−∂² + V² ± V')u
    5. 厳密解：a_j = −|q| + 1/2 + j（0 ≤ j < 2|q|）、m_j = ±a_j として
       e^{im_jφ} tan(θ/2)^{a_j} (sin θ)^{|q|−1/2} の 2|q| 個はゼロモードで、一次独立で、ゼロモードの空間を張る
    6. 個数：dim_ℂ zeroModes q = 2|q|
    7. カイラリティ：どのゼロモードも −iγ₁γ₂ψ = sign(q)ψ -/
theorem vii7_headline (q : ℝ) (n : ℤ) (hq : 2 * q = n) :
    (∀ (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ), x.1 ∈ Ioo 0 π →
      diracMonopole q ψ x = gam 0 (fderiv ℝ ψ x (1, 0) + (cos x.1 / sin x.1 / 2) • ψ x)
        + gam 1 ((sin x.1)⁻¹ • (fderiv ℝ ψ x (0, 1) + (Complex.I * ((q * cos x.1 : ℝ) : ℂ)) • ψ x))) ∧
    |∫ t in (0 : ℝ)..π, ∫ p in (0 : ℝ)..(2 * π), curl (AdP (monoB q)) (t, p)| / (2 * π) = 2 * |q| ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ (ψ : ℝ × ℝ → Fin 2 → ℂ) (t p : ℝ),
      triv s q ψ (t, p + 2 * π) = triv s q ψ (t, p) ↔ ψ (t, p + 2 * π) = em (q + 1 / 2) (2 * π) • ψ (t, p)) ∧
    (∀ m : ℝ, (∀ p, em m (p + 2 * π) = em (q + 1 / 2) (2 * π) * em m p) ↔ ∃ k : ℤ, m = q + 1 / 2 + k) ∧
    (∀ (m : ℝ) (u d : Fin 2 → ℝ → ℂ) (e : Fin 2 → ℂ) (x : ℝ × ℝ), x.1 ∈ Ioo 0 π →
      (∀ i, ∀ t ∈ Ioo 0 π, HasDerivAt (u i) (d i t) t) → (∀ i, HasDerivAt (d i) (e i) x.1) →
      diracMonopole q (diracMonopole q (red m u)) x 0 = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) *
          (e 0 - ((CFT.DiracEigenId.monopolePotentialPlus m q x.1 : ℝ) : ℂ) * u 0 x.1)) ∧
        diracMonopole q (diracMonopole q (red m u)) x 1 = em m x.2 * (((prof 0 0 x.1 : ℝ) : ℂ) *
          (e 1 - ((CFT.DiracEigenId.monopolePotentialMinus m q x.1 : ℝ) : ℂ) * u 1 x.1))) ∧
    (∃ i : Fin 2, (q ≠ 0 → Real.sign q = sgn i) ∧
      (∀ j : Fin n.natAbs, mode i q (j : ℕ) ∈ zeroModes q ∧ ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π →
        mode i q (j : ℕ) x = Pi.single i (em (sgn i * (-|q| + 1 / 2 + ((j : ℕ) : ℝ))) x.2 *
          ((tan (x.1 / 2) ^ (-|q| + 1 / 2 + ((j : ℕ) : ℝ)) * sin x.1 ^ (|q| - 1 / 2) : ℝ) : ℂ))) ∧
      LinearIndependent ℂ (fun j : Fin n.natAbs => mode i q (j : ℕ)) ∧
      zeroModes q = Submodule.span ℂ (Set.range fun j : Fin n.natAbs => mode i q (j : ℕ))) ∧
    Module.Finite ℂ (zeroModes q) ∧
    (Module.finrank ℂ (zeroModes q) : ℝ) = 2 * |q| ∧
    ∀ ψ ∈ zeroModes q, ∀ x : ℝ × ℝ, (-Complex.I) • gam 0 (gam 1 (ψ x)) = Real.sign q • ψ x := by
  obtain ⟨i, h1, h2, h3⟩ := index_choice hq
  refine ⟨fun ψ x hx => DA_apply (sin_pos_of_mem_Ioo hx).ne', (flux_monopole q).2,
    fun s hs ψ t p => triv_single_valued_iff hq hs ψ t p, m_quantized q,
    fun m u d e x hx hu hd => dirac_sq_reduced hx hu hd,
    ⟨i, h3, fun j => ⟨mode_isZeroMode h1 j.2, fun x hx => ?_⟩, mode_linearIndependent i q, zeroModes_eq_span h1⟩,
    zeroModes_finite h1, ?_, fun ψ hψ x => zeroModes_chirality hq hψ x⟩
  · rw [← h2]
    unfold mode
    exact (Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} from hx) _).trans rfl
  · rw [zeroModes_finrank h1, ← h1, h2]

/-- 見出しの補足（重）：数えたモードは C^∞（任意の n で C^n 級）で、極でなめらかなゲージと枠では sin(θ/2)e^{±iφ}・cos(θ/2)
    （北）、sin(θ/2)・cos(θ/2)e^{∓iφ}（南）の単項式。したがって両方の極までなめらかに延びる S² の切断である。
    仮定：2εq = N、j + r + 1 = N -/
theorem vii7_modes_regular {i : Fin 2} {q : ℝ} {j r : ℕ} (hN : 2 * (sgn i * q) = (j : ℝ) + r + 1) :
    (∀ (n : WithTop ℕ∞) (x : ℝ × ℝ), x.1 ∈ Ioo 0 π → ContDiffAt ℝ n (mode i q j) x) ∧
    (∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → triv 1 q (mode i q j) x i = ((2 ^ (sgn i * q - 1 / 2) : ℝ) : ℂ)
      * (((sin (x.1 / 2) : ℝ) : ℂ) * em (sgn i) x.2) ^ j * ((cos (x.1 / 2) : ℝ) : ℂ) ^ r) ∧
    ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → triv (-1) q (mode i q j) x i = ((2 ^ (sgn i * q - 1 / 2) : ℝ) : ℂ)
      * ((sin (x.1 / 2) : ℝ) : ℂ) ^ j * (((cos (x.1 / 2) : ℝ) : ℂ) * em (-sgn i) x.2) ^ r :=
  ⟨fun _ _ hx => mode_contDiffAt i q j hx, fun _ hx => mode_north hN hx, fun _ hx => mode_south hN hx⟩

/-- 例（軽）：q = 1/2 ではゼロモードはちょうど 1 個、q = 1 では 2 個、q = −1 では 2 個、q = 0 では 0 個 -/
theorem vii7_examples : Module.finrank ℂ (zeroModes (1 / 2)) = 1 ∧ Module.finrank ℂ (zeroModes 1) = 2 ∧
    Module.finrank ℂ (zeroModes (-1)) = 2 ∧ Module.finrank ℂ (zeroModes 0) = 0 := by
  refine ⟨zeroModes_finrank (i := 0) ?_, zeroModes_finrank (i := 0) ?_, zeroModes_finrank (i := 1) ?_,
    zeroModes_finrank (i := 0) ?_⟩
  · rw [sgn_zero]
    norm_num
  · rw [sgn_zero]
    norm_num
  · rw [sgn_one]
    norm_num
  · rw [sgn_zero]
    norm_num

/-- 例（軽）：q = 1/2 の、0 でないゼロモード（j = 0、θ = π/2、φ = 0 での値は 1） -/
theorem vii7_example_nonzero : mode 0 (1 / 2) 0 ∈ zeroModes (1 / 2) ∧ mode 0 (1 / 2) 0 (π / 2, 0) 0 = 1 := by
  have hm : ((π / 2, (0 : ℝ)) : ℝ × ℝ).1 ∈ Ioo 0 π := ⟨half_pos pi_pos, half_lt_self pi_pos⟩
  constructor
  · refine mode_isZeroMode (N := 1) ?_ one_pos
    rw [sgn_zero]
    norm_num
  · rw [mode_same 0 (1 / 2) 0 hm]
    unfold sol prof
    show em (mexp 0 (1 / 2) 0) 0 * ((tan (π / 2 / 2) ^ aexp 0 (1 / 2) 0 * sin (π / 2) ^ (sgn 0 * (1 / 2) - 1 / 2) : ℝ) : ℂ) = 1
    have e : π / 2 / 2 = π / 4 := by ring1
    rw [em_zero_right, e, Real.tan_pi_div_four, Real.sin_pi_div_two, Real.one_rpow, Real.one_rpow, one_mul,
      mul_one, Complex.ofReal_one]

end CFT.MonopoleDirac
