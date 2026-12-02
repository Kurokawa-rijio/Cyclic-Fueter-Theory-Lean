/-
  QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第2段 (a) (2026-11-22 夜間):
  c₀ = βE への帰着と、E = 1（トールマン）の場合の二分岐の β への翻訳、
  および YM 基底状態の数値診断による「近いだけ」性の確認

  命題帳 QG5b-2: どちらの場合が物理的か。第1段 (QG5bBouncePhase) で
  繰り込み条件は「一周期の発展 = 恒等写像 ⟺ c₀ ∈ ℤ」、
  スピノル的な場合「一周期で −1 ⟺ c₀ ∈ ℤ + 1/2」に帰着した。
  ここでは c₀ := ℓ²E/ħ を β := ℓ²/ħ（QG5 の β = 3π²/g²）で書き直し、
  c₀ = βE を示す。E = 1（トールマンの古典 YM エネルギー ε = 1）の
  場合、二分岐は結合定数への条件になる：
    一周期の発展 = 恒等写像 ⟺ β ∈ ℤ、
    一周期で −1 ⟺ β ∈ ℤ + 1/2。
  すなわち ConformalFrameOmega の半古典の量子化 β = n + 1/2 は
  スピノル的な場合を選ぶことになるが、その量子化自体が L2 の
  見直し対象であり、QG5 の「結合定数の量子化」は撤回済みである
  ため、この段では選択を決めない（QG5b-2b に回す）。

  【訂正 2026-11-25（点検）】交換関係の規格化の誤り。作用の規格化
  （命題帳 QG5：ħ_eff = 4Għ/(3π)、β = ℓ²/ħ_eff = 3π²/g²）からは
  [f, π] = i/(2β) であり、YM の準位 ε_n は β によって変わる。下の
  E₀ ≈ 1.1378 は [f, π] = i（β = 1/2 に相当）の値で、他の β には使えない。
  正しくは β = 7/2 で β·ε₀ ≈ 0.960、最低二準位は ε ≈ 0.2743 と 0.2747 で
  ほぼ縮退する（二つの真空 f = ±1 の間のトンネル分裂）。弱結合 β → ∞ で
  β·ε_n → 1, 1, 3, 3, 5, 5, …（数値で確認）。この段の数値と、それを仮定に
  した定理は算術としては正しいが、物理の値としては使わないこと。

  YM ハミルトニアン Ĥ_YM = π² + (1−f²)²（[f, π] = i、すなわち
  −d²/df² + (1−f²)²）の基底エネルギー E₀ の数値診断：
  有限差分（scipy、格子・領域の収束確認済み）により
  E₀ ≈ 1.137786（区間 (1.1377, 1.1379) に入る）。
  注意：E₀ ≈ 0.667986… という記憶していた値は、−d²/df² + (1−f²)²
  （E₀ ≈ 1.137786）とも −(1/2)d²/df² + (1−f²)²（E₀ ≈ 0.869580）
  とも一致せず、出所未確認である（記憶違いの可能性）。引用しない。
  コード自体は調和振動子 −d²/dx² + x² の E₀ = 1, E₁ = 3, E₂ = 5 を
  10⁻⁶ 精度で再現することで検証済み。
  E₀ ≈ 1.138 > 1 であり、基底状態は障壁の上にあって二つの井戸に
  広がっている。したがって f = ±1 の二つの真空の間のトンネル分裂
  （指数関数的に小さい）はこのエネルギーでは起きず、最低の二つの
  準位は E₀ ≈ 1.138、E₁ ≈ 2.713 で分裂は 1.58 と大きい。
  この段の Lean の定理は、E₀ の区間を仮定として条件付きで述べる
  （区間そのものは数値診断であり、Lean での証明ではない）。
  その仮定のもとで、半古典 β = 7/2（n = 3）の場合 c₀ は
  (3.98195, 3.98265) に入り、整数 4 から 0.0177 だけずれる。
  すなわち基底状態では「近いだけ」で、正確な整数・半整数には
  ならない。β = n + 1/2（n = 0..7）の場合の最近接 (半) 整数からの
  ずれは 0.018〜0.47 で、n = 3 が最も近い。
  全場の零点エネルギー（F4: SU(2) YM 11/40 など）の寄与は
  QG5b-2c に回す（均一モードの E₀ とは別の寄与であり混同しない）。
-/
import CFT.Quantum.QG5bBouncePhase

open Real Complex

namespace CFT.QG5b

/-- β := ℓ²/ħ（QG5 の β = 3π²/g²）。qg5bC0 の h と同じ ħ を使う。 -/
noncomputable def qg5bBeta (l h : ℝ) : ℝ := l ^ 2 / h

/-- c₀ = βE -/
theorem qg5b_c0_eq_beta_mul_E (l E h : ℝ) (hh : h ≠ 0) :
    qg5bC0 l E h = qg5bBeta l h * E := by
  simp only [qg5bC0, qg5bBeta, div_mul_eq_mul_div]

/-- E = 1（トールマン）なら c₀ = β -/
theorem qg5b_c0_eq_beta_of_E_eq_one (l h : ℝ) (hh : h ≠ 0) :
    qg5bC0 l 1 h = qg5bBeta l h := by
  rw [qg5b_c0_eq_beta_mul_E l 1 h hh, mul_one]

/-- E = 1 の場合：一周期で波束が自分自身に戻る ⟺ β ∈ ℤ -/
theorem qg5b_full_period_identity_iff_beta_int (σ ε l h η : ℝ) (hσ : σ ≠ 0)
    (hh : h ≠ 0) :
    CFT.QG8.qg8Psi σ ε l h (η + 2 * Real.pi) 1 = CFT.QG8.qg8Psi σ ε l h η 1
      ↔ ∃ n : ℤ, qg5bBeta l h = n := by
  rw [qg5b_full_period_identity_iff σ ε l h η 1 hσ,
    qg5b_c0_eq_beta_of_E_eq_one l h hh]

/-- 一周期で波束が −1 倍になる ⟺ 2c₀ が奇整数（波束版） -/
theorem qg5b_full_period_neg_one_iff_wavepacket (σ ε l h η E : ℝ) (hσ : σ ≠ 0) :
    CFT.QG8.qg8Psi σ ε l h (η + 2 * Real.pi) E
        = -CFT.QG8.qg8Psi σ ε l h η E
      ↔ ∃ n : ℤ, 2 * qg5bC0 l E h = 2 * n + 1 := by
  rw [qg5b_psi_full_period]
  constructor
  · intro heq
    have hΨ := qg5b_psi_ne_zero σ ε l h hσ η E
    have h1 : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ))
        = -1 := by
      have h2 : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ)) *
            CFT.QG8.qg8Psi σ ε l h η E
          = (-1 : ℂ) * CFT.QG8.qg8Psi σ ε l h η E := by
        rw [neg_one_mul]
        exact heq
      exact mul_right_cancel₀ hΨ h2
    exact (qg5b_full_period_neg_one_iff (qg5bC0 l E h)).mp h1
  · intro hh
    have h1 : Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E h : ℂ))
        = -1 := (qg5b_full_period_neg_one_iff (qg5bC0 l E h)).mpr hh
    rw [h1, neg_one_mul]

/-- E = 1 の場合：一周期で −1 ⟺ β ∈ ℤ + 1/2（スピノル的な場合） -/
theorem qg5b_full_period_neg_one_iff_beta_half_int (σ ε l h η : ℝ) (hσ : σ ≠ 0)
    (hh : h ≠ 0) :
    CFT.QG8.qg8Psi σ ε l h (η + 2 * Real.pi) 1
        = -CFT.QG8.qg8Psi σ ε l h η 1
      ↔ ∃ n : ℤ, qg5bBeta l h = n + 1 / 2 := by
  rw [qg5b_full_period_neg_one_iff_wavepacket σ ε l h η 1 hσ,
    qg5b_c0_eq_beta_of_E_eq_one l h hh]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : 2 * qg5bBeta l h = 2 * (n : ℝ) + 1 := hn
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : qg5bBeta l h = (n : ℝ) + 1 / 2 := hn
    push_cast
    linarith

/-- 基底状態の区間仮定のもとで、β = 7/2（n = 3）の c₀ の範囲 -/
theorem qg5b_ground_state_c0_range (E0 β : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hβ : β = 7 / 2) :
    (3.98195 : ℝ) < β * E0 ∧ β * E0 < 3.98265 := by
  rw [hβ]
  constructor <;> nlinarith [hE0.1, hE0.2]

/-- 上の範囲では c₀ は整数にならない -/
theorem qg5b_ground_state_c0_not_int (E0 β : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hβ : β = 7 / 2) :
    ¬ ∃ n : ℤ, β * E0 = n := by
  obtain ⟨hlo, hhi⟩ := qg5b_ground_state_c0_range E0 β hE0 hβ
  rintro ⟨n, hn⟩
  have h1 : (3 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 4 := by
    constructor <;> linarith
  have h2 : (3 : ℤ) < n ∧ n < 4 := by exact_mod_cast h1
  omega

/-- 上の範囲では 2c₀ は奇整数にならない -/
theorem qg5b_ground_state_c0_not_half_int (E0 β : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hβ : β = 7 / 2) :
    ¬ ∃ n : ℤ, 2 * (β * E0) = 2 * n + 1 := by
  obtain ⟨hlo, hhi⟩ := qg5b_ground_state_c0_range E0 β hE0 hβ
  rintro ⟨n, hn⟩
  have h1 : (3 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 4 := by
    have h3 : (7 : ℝ) < 2 * (n : ℝ) + 1 ∧ 2 * (n : ℝ) + 1 < 9 := by
      constructor <;> linarith
    constructor <;> linarith
  have h2 : (3 : ℤ) < n ∧ n < 4 := by exact_mod_cast h1
  omega

/-- 基底状態・β = 7/2 では一周期の位相は ±1 にならない（「近いだけ」） -/
theorem qg5b_ground_state_phase_not_pm_one (l h E0 : ℝ) (hh : h ≠ 0)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hβ : qg5bBeta l h = 7 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E0 h : ℂ)) ≠ 1
      ∧ Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E0 h : ℂ)) ≠ -1 := by
  have hc0 : qg5bC0 l E0 h = qg5bBeta l h * E0 := qg5b_c0_eq_beta_mul_E l E0 h hh
  constructor
  · intro heq
    have h1 : ∃ n : ℤ, qg5bC0 l E0 h = n :=
      (qg5b_full_period_id_iff (qg5bC0 l E0 h)).mp heq
    obtain ⟨n, hn⟩ := h1
    exact qg5b_ground_state_c0_not_int E0 (qg5bBeta l h) hE0 hβ ⟨n, by rw [← hc0]; exact hn⟩
  · intro heq
    have h1 : ∃ n : ℤ, 2 * qg5bC0 l E0 h = 2 * n + 1 :=
      (qg5b_full_period_neg_one_iff (qg5bC0 l E0 h)).mp heq
    obtain ⟨n, hn⟩ := h1
    exact qg5b_ground_state_c0_not_half_int E0 (qg5bBeta l h) hE0 hβ
      ⟨n, by rw [← hc0]; exact hn⟩

end CFT.QG5b
