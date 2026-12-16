/-
  命題帳 段4（L7・L5・H2・H3）：文献に頼らず、この幾何の中で示す

  共通の式（閉じた FRW、共形時間 η、YM のメロン＝一様モード、宇宙項 Λ）
      a′² + a² = ℓ²ε + (Λ/3)a⁴，  a″ = −a + (2Λ/3)a³          （ε は YM のエネルギー、トールマンは ε = 1）
  一つ目を η で微分すると 2a′(a″ + a − (2Λ/3)a³) で、二つ目と整合する（`first_integral_deriv`）。

  (L7) 自己双対の流れ：c = 1 + i a′/a（Γ の部分 1 と外曲率の部分 i a′/a）とおくと
          dc/dη = i(c² − 2c) + i(2Λ/3)a²                         （`selfDual_flow_general`）
      とくに Λ = 0（物質がトレース 0：YM・放射）なら dc/dη = i(c² − 2c) が、a = ℓ cos η に限らず
      a″ = −a をみたすすべての解で成り立つ。逆に dc/dη = i(c² − 2c) なら a″ = −a（`traceless_of_flow`）。
      すなわち「自己双対の流れ」⟺「R = 6(a″ + a)/a³ = 0（トレース 0）」。
  (L5・H2) ユークリッドのワームホール：η = −iτ とすると a′² → −a_τ² なので、Λ = 0 で
          a_τ² − a² = −ℓ²ε，  a_ττ = a。
      解は A cosh τ + B sinh τ で、第一積分から A² − B² = ℓ²ε。A > 0 なら、ある τ₀ で
          A cosh τ + B sinh τ = ℓ√ε cosh(τ − τ₀)                    （`wormhole_family`）
      で、喉（最小の半径）は ℓ√ε（`wormhole_throat`）。トールマンの最大半径 ℓ√ε と同じ量で、
      メロン（ε = 1）なら ℓ（ℓ² = 4πG/g²）。H2-1 の a = ℓ cosh τ は τ₀ = 0 の代表で、族はこれで尽きる。
  (H3) 凝縮の終点に重力の反作用を入れる：W = cos χ（メロン）は一様なので計量は閉じた FRW。
      静的（a′ = a″ = 0、a ≠ 0）なら Λa² = 3/2 かつ a² = 2ℓ²ε（`static_iff`）。Λ = 0 では静的な解はない
      （`no_static_without_lambda`）。したがって Λ = 0 の理論では終点はトールマン宇宙 a = ℓ√ε cos(η − η₀)、
      Λ = 3/(4ℓ²) なら静的宇宙で、それは段1（C2）で示したとおり一様なモード一つで不安定（δ̈ = 2δ）。
  (H2-2) 閉じた時間の巻き数の和：一周期の発展は U = e^{−2πiH_η}。H_η の固有値 λ ごとに
      z = e^{−2πiλ}（|z| = 1）で、z ≠ 1 なら (1/N)Σ_{k<N} z^k の大きさは 2/(N|z − 1|) 以下で 0 に行き
      （`cesaro_bound`）、z = 1 なら 1（`cesaro_one`）。よって巻き数の平均は、c₀ = λ が整数の固有状態への射影。
      一次元のシュレーディンガー作用素の束縛状態は縮退しない（同じ E の二つの解のロンスキアン ψ₁ψ₂′ − ψ₁′ψ₂ は
      一定で、無限遠で 0 なので 0、よって比例する。Lean では示していない）
      ので、整数の固有値は準位ごとに一つの状態。β を一つ選んで一つの準位の c₀ を整数にそろえると、残りの準位が
      偶然に整数になる場合を除き、射影の像は一次元。
      範囲：これは閉じた時間の巻き数の和の話で、ワームホールそのものを経路積分に足したときの議論ではない。
-/
import Mathlib
import CFT.Unification.SelfDualConnection

namespace CFT.Stage4

open Complex Filter Topology

/-! ### 共通：第一積分 -/

/-- 第一積分 a′² + a² − (Λ/3)a⁴ の η 微分は 2a′(a″ + a − (2Λ/3)a³) -/
theorem first_integral_deriv (a ap app Λ : ℝ) :
    2 * ap * app + 2 * a * ap - Λ / 3 * (4 * a ^ 3 * ap)
      = 2 * ap * (app + a - 2 * Λ / 3 * a ^ 3) := by ring

/-! ### (L7) 自己双対の流れ -/

/-- 【L7】a″ = −a + (2Λ/3)a³、a ≠ 0 なら c = 1 + i a′/a は dc/dη = i(c² − 2c) + i(2Λ/3)a² -/
theorem selfDual_flow_general (a ap : ℝ → ℝ) (Λ η : ℝ)
    (ha : HasDerivAt a (ap η) η) (hap : HasDerivAt ap (-a η + 2 * Λ / 3 * a η ^ 3) η) (h0 : a η ≠ 0) :
    HasDerivAt (fun x => (1 : ℂ) + I * ((ap x / a x : ℝ) : ℂ))
      (I * ((1 + I * ((ap η / a η : ℝ) : ℂ)) ^ 2 - 2 * (1 + I * ((ap η / a η : ℝ) : ℂ)))
        + I * ((2 * Λ / 3 * a η ^ 2 : ℝ) : ℂ)) η := by
  have hq := hap.div ha h0
  have h2 := ((hq.ofReal_comp).const_mul I).const_add 1
  convert h2 using 1
  rw [CFT.SelfDual.curvature_real]
  have key : -(1 + (ap η / a η) ^ 2) + 2 * Λ / 3 * a η ^ 2
      = ((-a η + 2 * Λ / 3 * a η ^ 3) * a η - ap η * ap η) / a η ^ 2 := by
    field_simp <;> ring
  have e : I * -((1 + (ap η / a η) ^ 2 : ℝ) : ℂ) + I * ((2 * Λ / 3 * a η ^ 2 : ℝ) : ℂ)
      = I * ((-(1 + (ap η / a η) ^ 2) + 2 * Λ / 3 * a η ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, key]

/-- 【L7】Λ = 0 なら dc/dη = i(c² − 2c)（a″ = −a のすべての解で） -/
theorem selfDual_flow_traceless (a ap : ℝ → ℝ) (η : ℝ)
    (ha : HasDerivAt a (ap η) η) (hap : HasDerivAt ap (-a η) η) (h0 : a η ≠ 0) :
    HasDerivAt (fun x => (1 : ℂ) + I * ((ap x / a x : ℝ) : ℂ))
      (I * ((1 + I * ((ap η / a η : ℝ) : ℂ)) ^ 2 - 2 * (1 + I * ((ap η / a η : ℝ) : ℂ)))) η := by
  have hap' : HasDerivAt ap (-a η + 2 * (0 : ℝ) / 3 * a η ^ 3) η := by
    convert hap using 1
    ring
  have h := selfDual_flow_general a ap 0 η ha hap' h0
  convert h using 1
  simp

/-- 【L7】逆向き：h = a′/a の微分が −(1 + h²)（自己双対の流れ）なら a″ = −a（トレース 0） -/
theorem traceless_of_flow (a ap app : ℝ) (h0 : a ≠ 0)
    (hflow : (app * a - ap * ap) / a ^ 2 = -(1 + (ap / a) ^ 2)) : app = -a := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have e : -(1 + (ap / a) ^ 2) = (-(a ^ 2 + ap * ap)) / a ^ 2 := by
    field_simp <;> ring
  rw [e, div_left_inj' ha2] at hflow
  have h2 : a * (app + a) = 0 := by linear_combination hflow
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h h0
  · linarith

/-! ### (L5・H2) ユークリッドのワームホール -/

/-- 【L5・H2】A > 0、L > 0、A² − B² = L² なら A cosh τ + B sinh τ = L cosh(τ − τ₀)（τ₀ = arsinh(−B/L)） -/
theorem wormhole_family (A B L : ℝ) (hA : 0 < A) (hL : 0 < L) (h : A ^ 2 - B ^ 2 = L ^ 2) (τ : ℝ) :
    A * Real.cosh τ + B * Real.sinh τ = L * Real.cosh (τ - Real.arsinh (-B / L)) := by
  have hL' : L ≠ 0 := hL.ne'
  have hc : Real.cosh (Real.arsinh (-B / L)) = A / L := by
    rw [Real.cosh_arsinh]
    have e : 1 + (-B / L) ^ 2 = (A / L) ^ 2 := by
      field_simp
      linarith
    rw [e, Real.sqrt_sq (div_pos hA hL).le]
  rw [Real.cosh_sub, hc, Real.sinh_arsinh]
  field_simp <;> ring

/-- 【L5・H2】喉：L cosh(τ − τ₀) ≥ L、等号は τ = τ₀ -/
theorem wormhole_throat (L τ τ₀ : ℝ) (hL : 0 ≤ L) :
    L ≤ L * Real.cosh (τ - τ₀) ∧ L * Real.cosh (τ₀ - τ₀) = L := by
  refine ⟨?_, by simp⟩
  have := Real.one_le_cosh (τ - τ₀)
  nlinarith [mul_nonneg hL (sub_nonneg.mpr this)]

/-- 【L5・H2】ウィック回転：a′² + a² = ℓ²ε で a′ = i a_τ とすると a_τ² − a² = −ℓ²ε -/
theorem wick_first_integral (aτ a C : ℝ) (h : ((I * aτ) ^ 2 + (a : ℂ) ^ 2 : ℂ) = (C : ℂ)) :
    aτ ^ 2 - a ^ 2 = -C := by
  have h' : ((-(aτ ^ 2) + a ^ 2 : ℝ) : ℂ) = (C : ℂ) := by
    rw [← h]
    push_cast
    linear_combination (-(aτ : ℂ) ^ 2) * Complex.I_sq
  have := Complex.ofReal_injective h'
  linarith

/-! ### (H3) 凝縮の終点と重力の反作用 -/

/-- 【H3】静的（a″ = 0、a′ = 0、a ≠ 0）⟺ Λa² = 3/2 かつ a² = 2ℓ²ε -/
theorem static_iff (a Λ C : ℝ) (h0 : a ≠ 0) (hE : a ^ 2 = C + Λ / 3 * a ^ 4) :
    (-a + 2 * Λ / 3 * a ^ 3 = 0) ↔ (Λ * a ^ 2 = 3 / 2 ∧ a ^ 2 = 2 * C) := by
  constructor
  · intro h
    have h1 : a * (2 * Λ / 3 * a ^ 2 - 1) = 0 := by linear_combination h
    have hl : Λ * a ^ 2 = 3 / 2 := by
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 h0
      · linarith
    refine ⟨hl, ?_⟩
    have : Λ / 3 * a ^ 4 = a ^ 2 / 2 := by
      linear_combination (a ^ 2 / 3) * hl
    linarith
  · rintro ⟨hl, -⟩
    linear_combination (2 * a / 3) * hl

/-- 【H3】Λ = 0 では静的な解はない -/
theorem no_static_without_lambda (a : ℝ) (h0 : a ≠ 0) : -a + 2 * (0 : ℝ) / 3 * a ^ 3 ≠ 0 := by
  intro h
  apply h0
  linarith

/-! ### (H2-2) 閉じた時間の巻き数の平均 -/

/-- 【H2】|z| = 1、z ≠ 1 なら ‖(1/N)Σ_{k<N} z^k‖ ≤ 2/(N‖z − 1‖) -/
theorem cesaro_bound (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (N : ℕ) (hN : 0 < N) :
    ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.range N, z ^ k‖ ≤ 2 / (N * ‖z - 1‖) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hn : 0 < ‖z - 1‖ := norm_pos_iff.mpr hz1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr' : (N : ℝ) ≠ 0 := hNr.ne'
  have hn' : ‖z - 1‖ ≠ 0 := hn.ne'
  rw [geom_sum_eq h1, norm_mul, norm_div, norm_div, norm_one]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have hNn : ‖(N : ℂ)‖ = N := by simp
  rw [hNn]
  calc 1 / (N : ℝ) * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ 1 / (N : ℝ) * (2 / ‖z - 1‖) := by
        gcongr
    _ = 2 / (N * ‖z - 1‖) := by field_simp <;> ring

/-- 【H2】z = 1 なら平均は 1 -/
theorem cesaro_one (N : ℕ) (hN : 0 < N) :
    (1 / (N : ℂ)) * ∑ _k ∈ Finset.range N, (1 : ℂ) ^ _k = 1 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp

end CFT.Stage4
