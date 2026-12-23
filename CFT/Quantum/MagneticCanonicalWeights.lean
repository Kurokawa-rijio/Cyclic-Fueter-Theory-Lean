/-
  磁荷の正準集団での重みと W の Landau 関数の組立て

  * 磁荷の Euclid 作用は I = βF（F = r/4 + 3Q²/(4r)）であり、同じ温度の
    二つの枝 r₁ < r₂ では小さい枝の作用が低く、鞍点の重み e^{−I} は
    小さい枝の方が大きく、その比は e^{β(F(r₂) − F(r₁))} > 1 である。
  * 自由エネルギー F(r) = r/4 + 3Q²/(4r)（r > 0）は
    r² = 3Q² で大域的な最小値 √(3Q²)/2 を取る。比熱の符号が変わる点と
    自由エネルギーの最小点が一致する。
  * W の Landau 関数 F(W) = (1 − W²)²/2 について、微分は至るところ
    F′(W) = −2W(1 − W²) で、臨界点は W = 0、±1 だけである。
    勾配流の向き −F′(W) は (0, 1) で正、(−1, 0) で負、|W| > 1 では
    内向きであり、F は [0, 1] で狭義単調減少、[1, ∞) で狭義単調増加
    である。重み e^{−κF(W)}（κ > 0）は W = ±1 でのみ最大で、
    W = 0 との比は e^{κ/2} である。
  * 鞍点の比較が集団の選択を与えること、F(W) が首の磁気の
    エネルギーであること、勾配流が実際に凝縮した相へ到達することは、
    ここでは入力の側に残る。
-/
import CFT.Quantum.MagneticChargeThermo
import CFT.Quantum.SecondLawPhaseTransitions
import CFT.Quantum.NeckDensityPhaseDegreeAssembly

namespace CFT.MagneticCanonical

open Real

/-! ### 磁荷の作用と自由エネルギー -/

/-- 種類：組立て（Euclid 作用と自由エネルギーの接続）。
    強さ：βT = 1（T = (r − Q²/r)/(4πr²)）のもとで磁荷の Euclid 作用は
    I = β(r/4 + 3Q²/(4r)) である。作用の評価そのもの（境界項と
    Maxwell の項の積分）は部品が与える。
    仮定：0 < r、βT = 1。 -/
theorem magnetic_action_eq_beta_free_energy (β r Q : ℝ) (hr : 0 < r)
    (hβ : β * ((r - Q ^ 2 / r) / (4 * π * r ^ 2)) = 1) :
    CFT.FixThermo.Imag β r Q = β * (r / 4 + 3 * Q ^ 2 / (4 * r)) := by
  rw [(CFT.FixThermo.magnetic_action β r Q hr hβ).1,
    CFT.FixThermo.free_energy r Q hr.ne']

/-- 種類：組立て（同じ温度の二つの枝の鞍点の重みの比較）。
    強さ：同じ温度の二つの枝 r₁ < r₂ では小さい枝の作用が低く、
    重み e^{−I} は小さい枝の方が大きく、比は
    e^{β(F(r₂) − F(r₁))} > 1 である。鞍点の重みの比較が集団の
    選択を与えることは主張しない。
    仮定：0 < r₁ < r₂、Q ≠ 0、二つの枝の温度が等しいこと、
    0 < β、βT(r₁) = 1。 -/
theorem small_branch_canonical_weight_gt (r1 r2 Q β : ℝ)
    (h1 : 0 < r1) (hlt : r1 < r2) (hQ : Q ≠ 0)
    (hT : (r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2)
      = (r2 - Q ^ 2 / r2) / (4 * π * r2 ^ 2))
    (hβ : 0 < β)
    (hβ1 : β * ((r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2)) = 1) :
    CFT.FixThermo.Imag β r1 Q < CFT.FixThermo.Imag β r2 Q ∧
      Real.exp (-CFT.FixThermo.Imag β r2 Q)
        < Real.exp (-CFT.FixThermo.Imag β r1 Q) ∧
      Real.exp (-CFT.FixThermo.Imag β r1 Q)
          / Real.exp (-CFT.FixThermo.Imag β r2 Q)
        = Real.exp (β * ((r2 / 4 + 3 * Q ^ 2 / (4 * r2))
            - (r1 / 4 + 3 * Q ^ 2 / (4 * r1)))) ∧
      1 < Real.exp (β * ((r2 / 4 + 3 * Q ^ 2 / (4 * r2))
            - (r1 / 4 + 3 * Q ^ 2 / (4 * r1)))) := by
  have h2 : 0 < r2 := lt_trans h1 hlt
  have hβ2 : β * ((r2 - Q ^ 2 / r2) / (4 * π * r2 ^ 2)) = 1 := by
    rw [← hT]; exact hβ1
  have hI1 := magnetic_action_eq_beta_free_energy β r1 Q h1 hβ1
  have hI2 := magnetic_action_eq_beta_free_energy β r2 Q h2 hβ2
  have hF : r1 / 4 + 3 * Q ^ 2 / (4 * r1)
      < r2 / 4 + 3 * Q ^ 2 / (4 * r2) :=
    CFT.FixThermo.small_branch_preferred r1 r2 Q h1 hlt hQ hT
  have hI : CFT.FixThermo.Imag β r1 Q < CFT.FixThermo.Imag β r2 Q := by
    rw [hI1, hI2]
    exact mul_lt_mul_of_pos_left hF hβ
  refine ⟨hI, Real.exp_lt_exp.mpr (by linarith), ?_, ?_⟩
  · rw [← Real.exp_sub, hI1, hI2]
    congr 1
    ring
  · rw [Real.one_lt_exp_iff]
    exact mul_pos hβ (by linarith)

/-- 種類：組立て（自由エネルギーの大域的な最小）。
    強さ：r > 0 で F(r) = r/4 + 3Q²/(4r) ≥ √(3Q²)/2 であり、
    等号は r² = 3Q² のときに限る。比熱の符号が変わる点
    r² = 3Q² が自由エネルギーの最小点でもあることを述べる。
    仮定：0 < r。 -/
theorem free_energy_global_min (r Q : ℝ) (hr : 0 < r) :
    Real.sqrt (3 * Q ^ 2) / 2 ≤ r / 4 + 3 * Q ^ 2 / (4 * r) ∧
      (r / 4 + 3 * Q ^ 2 / (4 * r) = Real.sqrt (3 * Q ^ 2) / 2
        ↔ r ^ 2 = 3 * Q ^ 2) := by
  have hs2 : Real.sqrt (3 * Q ^ 2) ^ 2 = 3 * Q ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hscale : (4 * r) * (r / 4 + 3 * Q ^ 2 / (4 * r)) = r ^ 2 + 3 * Q ^ 2 := by
    field_simp [hr.ne']
    ring
  have h4r : (0 : ℝ) < 4 * r := by linarith
  constructor
  · apply (mul_le_mul_left h4r).mp
    rw [hscale]
    have hsq : 0 ≤ (r - Real.sqrt (3 * Q ^ 2)) ^ 2 := sq_nonneg _
    nlinarith [hsq, hs2]
  · constructor
    · intro h
      have h4 : (4 * r) * (r / 4 + 3 * Q ^ 2 / (4 * r))
          = (4 * r) * (Real.sqrt (3 * Q ^ 2) / 2) := by rw [h]
      rw [hscale] at h4
      have hsq : (r - Real.sqrt (3 * Q ^ 2)) ^ 2 = 0 := by
        linear_combination h4 + hs2
      have hrs : r = Real.sqrt (3 * Q ^ 2) := by
        have h5 := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
        linarith
      rw [hrs, hs2]
    · intro h
      have hrs : Real.sqrt (3 * Q ^ 2) = r := by
        rw [← h]
        exact Real.sqrt_sq hr.le
      apply mul_left_cancel₀ h4r.ne'
      rw [hscale, hrs]
      linear_combination -h

/-! ### W の Landau 関数の微分・臨界点・勾配の向き -/

/-- 種類：組立て（Landau 関数の微分を至るところで）。
    強さ：F(W) = (1 − W²)²/2 の微分はすべての W で
    F′(W) = −2W(1 − W²) である。F が首の磁気のエネルギーである
    同定は主張しない。
    仮定：なし。 -/
theorem landau_deriv (W : ℝ) :
    HasDerivAt (fun W : ℝ => (1 - W ^ 2) ^ 2 / 2) (-2 * W * (1 - W ^ 2)) W := by
  have h := (((hasDerivAt_pow 2 W).const_sub 1).pow 2).div_const 2
  convert h using 1
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- 種類：組立て（臨界点の完全な特徴付け）。
    強さ：F′(W) = −2W(1 − W²) = 0 であることと W = 0、W = 1、
    W = −1 のいずれかであることは同値である。
    仮定：なし。 -/
theorem landau_critical_points (W : ℝ) :
    -2 * W * (1 - W ^ 2) = 0 ↔ W = 0 ∨ W = 1 ∨ W = -1 := by
  constructor
  · intro h
    have h2 : W * (1 - W ^ 2) = 0 := by linear_combination (-1 / 2 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl h3
    · have h4 : (W - 1) * (W + 1) = 0 := by linear_combination -h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- 種類：組立て（勾配流の向きの符号）。
    強さ：−F′(W) = 2W(1 − W²) は (0, 1) で正、(−1, 0) で負、
    W > 1 で負、W < −1 で正である。すなわち勾配流の向きは
    W = 0 から離れて W = ±1 の側を向き、|W| > 1 では内向きである。
    勾配流の解が実際に W = ±1 へ到達することは主張しない。
    仮定：なし（各区間の条件は結論の前提）。 -/
theorem landau_gradient_sign :
    (∀ W : ℝ, 0 < W → W < 1 → 0 < -(-2 * W * (1 - W ^ 2))) ∧
      (∀ W : ℝ, -1 < W → W < 0 → -(-2 * W * (1 - W ^ 2)) < 0) ∧
      (∀ W : ℝ, 1 < W → -(-2 * W * (1 - W ^ 2)) < 0) ∧
      (∀ W : ℝ, W < -1 → 0 < -(-2 * W * (1 - W ^ 2))) := by
  have hfact : ∀ W : ℝ, 1 - W ^ 2 = (1 - W) * (1 + W) := fun W => by ring
  have hneg : ∀ W : ℝ, -(-2 * W * (1 - W ^ 2)) = 2 * W * (1 - W ^ 2) :=
    fun W => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W h0 h1
    rw [hneg]
    apply mul_pos (by linarith)
    rw [hfact]
    exact mul_pos (by linarith) (by linarith)
  · intro W h0 h1
    rw [hneg]
    apply mul_neg_of_neg_of_pos (by linarith)
    rw [hfact]
    exact mul_pos (by linarith) (by linarith)
  · intro W h1
    rw [hneg]
    apply mul_neg_of_pos_of_neg (by linarith)
    rw [hfact]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · intro W h1
    rw [hneg]
    apply mul_pos_of_neg_of_neg (by linarith)
    rw [hfact]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- 種類：組立て（Landau 関数の単調な区間）。
    強さ：F は [0, 1] で狭義単調減少し、[1, ∞) で狭義単調増加する。
    凝縮した相 W = ±1 がエネルギー最小であることの区間ごとの形である。
    仮定：なし（区間の条件は結論の前提）。 -/
theorem landau_energy_segments :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        (1 - b ^ 2) ^ 2 / 2 < (1 - a ^ 2) ^ 2 / 2) ∧
      (∀ a b : ℝ, 1 ≤ a → a < b →
        (1 - a ^ 2) ^ 2 / 2 < (1 - b ^ 2) ^ 2 / 2) := by
  constructor
  · intro a b ha hab hb
    have hdiff : (1 - a ^ 2) ^ 2 / 2 - (1 - b ^ 2) ^ 2 / 2
        = (b - a) * (b + a) * (2 - a ^ 2 - b ^ 2) / 2 := by ring
    have hpos : 0 < (1 - a ^ 2) ^ 2 / 2 - (1 - b ^ 2) ^ 2 / 2 := by
      rw [hdiff]
      apply div_pos _ two_pos
      apply mul_pos (mul_pos (by linarith) (by linarith))
      nlinarith [sq_nonneg a, sq_nonneg b, mul_self_lt_mul_self ha (by linarith : a < 1),
        mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ b) hb]
    linarith
  · intro a b ha hab
    have hdiff : (1 - b ^ 2) ^ 2 / 2 - (1 - a ^ 2) ^ 2 / 2
        = (b - a) * (b + a) * (a ^ 2 + b ^ 2 - 2) / 2 := by ring
    have hpos : 0 < (1 - b ^ 2) ^ 2 / 2 - (1 - a ^ 2) ^ 2 / 2 := by
      rw [hdiff]
      apply div_pos _ two_pos
      apply mul_pos (mul_pos (by linarith) (by linarith))
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) ha,
        mul_self_lt_mul_self (by linarith : (0 : ℝ) ≤ a) hab]
    linarith

/-- 種類：組立て（Landau の重みの最大と比）。
    強さ：κ > 0 のとき重み e^{−κF(W)} は W = ±1 でのみ最大値 1 を取り、
    W = 0 での値との比は e^{κ/2} である。κ の物理的な同定と、
    重みの比較が凝縮の選択を与えることは主張しない。
    仮定：0 < κ。 -/
theorem landau_boltzmann_weight_max (κ : ℝ) (hκ : 0 < κ) :
    (∀ W : ℝ, Real.exp (-κ * ((1 - W ^ 2) ^ 2 / 2))
        ≤ Real.exp (-κ * ((1 - (1 : ℝ) ^ 2) ^ 2 / 2)) ∧
      (Real.exp (-κ * ((1 - W ^ 2) ^ 2 / 2))
          = Real.exp (-κ * ((1 - (1 : ℝ) ^ 2) ^ 2 / 2))
        ↔ W = 1 ∨ W = -1)) ∧
      Real.exp (-κ * ((1 - (1 : ℝ) ^ 2) ^ 2 / 2))
          / Real.exp (-κ * ((1 - (0 : ℝ) ^ 2) ^ 2 / 2))
        = Real.exp (κ / 2) := by
  have hF1 : (1 - (1 : ℝ) ^ 2) ^ 2 / 2 = 0 := by norm_num
  constructor
  · intro W
    obtain ⟨hFnn, hF0⟩ := (CFT.IXAssembly.ix33_landau_global_minima.1 W)
    constructor
    · rw [hF1]
      simp only [mul_zero, neg_zero]
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ κ * ((1 - W ^ 2) ^ 2 / 2) := mul_nonneg hκ.le hFnn
      linarith
    · rw [hF1]
      simp only [mul_zero, neg_zero]
      constructor
      · intro h
        have h2 : -κ * ((1 - W ^ 2) ^ 2 / 2) = 0 :=
          Real.exp_strictMono.injective h
        have h3 : (1 - W ^ 2) ^ 2 / 2 = 0 := by
          rcases mul_eq_zero.mp h2 with h4 | h4
          · exact absurd h4 (neg_ne_zero.mpr hκ.ne')
          · exact h4
        exact hF0.mp h3
      · intro h
        rw [hF0.mpr h]
        simp
  · rw [← Real.exp_sub]
    congr 1
    ring

/-! ### 正準集団の比較と凝縮の接続 -/

/-- 種類：組立て（枝の重みの比較と Landau の重みの最大の接続）。
    強さ：同じ温度の二つの枝では小さい枝の鞍点の重みが大きく、
    自由エネルギーの大域的な最小は r² = 3Q² で取られ、
    W の Landau 関数の臨界点は 0、±1 だけであり、重み e^{−κF(W)}
    は W = ±1 でのみ最大である。鞍点の比較が集団の選択を与えること、
    F(W) が首の磁気のエネルギーであること、W の凝縮の力学は、
    型の外の入力として残る。
    仮定：0 < r₁ < r₂、Q ≠ 0、二つの枝の温度が等しいこと、
    0 < β、βT(r₁) = 1、0 < κ。 -/
theorem ix33_canonical_and_condensation (r1 r2 Q β κ : ℝ)
    (h1 : 0 < r1) (hlt : r1 < r2) (hQ : Q ≠ 0)
    (hT : (r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2)
      = (r2 - Q ^ 2 / r2) / (4 * π * r2 ^ 2))
    (hβ : 0 < β)
    (hβ1 : β * ((r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2)) = 1)
    (hκ : 0 < κ) :
    Real.exp (-CFT.FixThermo.Imag β r2 Q)
        < Real.exp (-CFT.FixThermo.Imag β r1 Q) ∧
      Real.sqrt (3 * Q ^ 2) / 2 ≤ r1 / 4 + 3 * Q ^ 2 / (4 * r1) ∧
      (∀ W : ℝ, -2 * W * (1 - W ^ 2) = 0 ↔ W = 0 ∨ W = 1 ∨ W = -1) ∧
      (∀ W : ℝ, Real.exp (-κ * ((1 - W ^ 2) ^ 2 / 2))
          ≤ Real.exp (-κ * ((1 - (1 : ℝ) ^ 2) ^ 2 / 2))) ∧
      (∀ W : ℝ, 0 < W → W < 1 → 0 < -(-2 * W * (1 - W ^ 2))) := by
  have hweight := small_branch_canonical_weight_gt r1 r2 Q β h1 hlt hQ hT hβ hβ1
  exact ⟨hweight.2.1, (free_energy_global_min r1 Q h1).1,
    landau_critical_points, fun W => ((landau_boltzmann_weight_max κ hκ).1 W).1,
    landau_gradient_sign.1⟩

end CFT.MagneticCanonical
