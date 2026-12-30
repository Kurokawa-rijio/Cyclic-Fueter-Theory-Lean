/-
  XV.13 の部品：x によらない部分で、W を外から与えた定数とした、縮約した方程式の厳密な解。

  自由場の変数 (ρ, X)（`FreeFieldForm`）で、x によらない部分の拘束 −P_ρP_X + U = 0（P_W = 0 とおいたもの）を
  P = −iħ∂ で量子化すると
    ħ²∂_X∂_ρΨ + U(ρ, X, W)Ψ = 0。
  B(t) = Σ t^k/(k!)²（t ≥ 0 では B(s²/4) = I₀(s)、t ≤ 0 では B(−s²/4) = J₀(s)）とおくと、すべての m について
    Ψ_m = B(Λ²r²F_m/(4ħ²))、Λ²r²F_m = Λ²(r² − 2mr + ℓ²(1 − W²)²)
  が X > 0 での解になる。古典解では P_ρ² = −Λ²r²F_m なので、古典的に許されるのは t ≤ 0 の側。
  極 r → 0：右辺の式は (Λ, r) の連続関数なので、Λ を固定すれば有限の値に近づく。ρ を固定する極限では Λ² = e^{2ρ}/r → ∞ で、
  W² ≠ 1 なら引数は +∞ に発散する。特異点がなくなるという主張ではない。
  範囲：古典で P_W = 0 のまま止まれる W は 0, ±1（∂_W(1 − W²)² = 0）だが、量子では W と P_W を同時に止められない。
  W の運動項 −(ħ²/(4ℓ²))∂_W² は落としてあり、Ψ_m は W を含む拘束の解ではない。ħ は x の区間の長さを含めた有効な値。
  順序は ∂_X∂_ρ と選ぶ（この二つは可換）。解の全体の分類、内積、r = 0 での境界条件は扱わない。
-/
import CFT.Quantum.FreeFieldForm
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option maxHeartbeats 400000

namespace CFT.HomWave

open CFT.FreeField

/-- |a_k| ≤ 1/k! の級数の和（定義） -/
noncomputable def ser (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, a k * t ^ k

theorem ser_summable {a : ℕ → ℝ} (ha : ∀ k, |a k| ≤ 1 / (k.factorial : ℝ)) (t : ℝ) :
    Summable fun k => a k * t ^ k := by
  refine Summable.of_norm_bounded (fun k => |t| ^ k / (k.factorial : ℝ)) (Real.summable_pow_div_factorial |t|) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |a k| * |t| ^ k ≤ 1 / (k.factorial : ℝ) * |t| ^ k := mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ = _ := by ring

/-- 項別の微分 -/
theorem ser_deriv {a : ℕ → ℝ} (ha : ∀ k, |a k| ≤ 1 / (k.factorial : ℝ))
    (hb : ∀ k : ℕ, |((k : ℝ) + 1) * a (k + 1)| ≤ 1 / (k.factorial : ℝ)) (t : ℝ) :
    HasDerivAt (ser a) (ser (fun k => ((k : ℝ) + 1) * a (k + 1)) t) t := by
  set R : ℝ := |t| + 1 with hR
  have hR0 : 0 < R := by positivity
  set g' : ℕ → ℝ → ℝ := fun k y => a k * ((k : ℝ) * y ^ (k - 1)) with hg'
  set u : ℕ → ℝ := fun k => |a k| * ((k : ℝ) * R ^ (k - 1)) with hu
  have su : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (Real.summable_pow_div_factorial R)
    have h := hb k
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at h
    calc u (k + 1) = ((k : ℝ) + 1) * |a (k + 1)| * R ^ k := by
          simp only [hu, Nat.add_sub_cancel]; push_cast; ring
      _ ≤ 1 / (k.factorial : ℝ) * R ^ k := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun k y => a k * y ^ k) (g' := g') (t := Metric.ball (0 : ℝ) R)
    (y₀ := t) (y := t) su Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k y _ => (hasDerivAt_pow k y).const_mul (a k))
    (fun k y hy => by
      have hy' : |y| ≤ R := by
        have := Metric.mem_ball.mp hy
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
      simp only [hg', hu, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      gcongr)
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith) (ser_summable ha t)
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  have sg : Summable fun k => g' k t := by
    refine Summable.of_norm_bounded u su fun k => ?_
    simp only [hg', hu, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    have : |t| ≤ R := by linarith
    gcongr
  refine key.congr_deriv ?_
  rw [tsum_eq_zero_add sg]
  simp only [hg', ser, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun k => ?_
  push_cast
  ring

/-- B(t) = Σ t^k/(k!)²（定義） -/
noncomputable def bB : ℝ → ℝ := ser fun k => 1 / (k.factorial : ℝ) ^ 2

/-- B₁(t) = Σ t^k/(k!(k + 1)!)（定義） -/
noncomputable def bB1 : ℝ → ℝ := ser fun k => 1 / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

theorem one_le_fac (k : ℕ) : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero

theorem inv_le (k j : ℕ) : |1 / ((k.factorial : ℝ) * (j.factorial : ℝ))| ≤ 1 / (k.factorial : ℝ) := by
  have h1 := one_le_fac k
  have h2 := one_le_fac j
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

/-- B′ = B₁ -/
theorem bB_deriv (t : ℝ) : HasDerivAt bB (bB1 t) t := by
  have e : ∀ k : ℕ, ((k : ℝ) + 1) * (1 / ((k + 1).factorial : ℝ) ^ 2)
      = 1 / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := fun k => by
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring
  have h := ser_deriv (a := fun k => 1 / (k.factorial : ℝ) ^ 2)
    (fun k => by simpa [sq] using inv_le k k) (fun k => by rw [e k]; exact inv_le k (k + 1)) t
  refine h.congr_deriv ?_
  unfold bB1
  congr 1
  exact funext e

/-- (tB₁)′ = B。つまり tB″ + B′ = B -/
theorem tbB1_deriv (t : ℝ) : HasDerivAt (fun y => y * bB1 y) (bB t) t := by
  set a : ℕ → ℝ := fun k => Nat.casesOn k 0 fun j => 1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) with ha
  have b1 : ∀ k, |a k| ≤ 1 / (k.factorial : ℝ) := by
    intro k
    cases k with
    | zero => simp [ha]
    | succ j =>
      have := inv_le (j + 1) j
      simpa [ha, mul_comm] using this
  have e : ∀ k : ℕ, ((k : ℝ) + 1) * a (k + 1) = 1 / (k.factorial : ℝ) ^ 2 := fun k => by
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [ha]
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring
  have h := ser_deriv b1 (fun k => by rw [e k]; simpa [sq] using inv_le k k) t
  have f : ser a = fun y => y * bB1 y := by
    funext y
    unfold ser bB1 ser
    rw [tsum_eq_zero_add (ser_summable b1 y), ← tsum_mul_left]
    rw [show a 0 = 0 from rfl, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    show 1 / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * y ^ (k + 1)
      = y * (1 / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * y ^ k)
    ring
  rw [f] at h
  refine h.congr_deriv ?_
  unfold bB
  congr 1
  exact funext e

/-- B は連続 -/
theorem bB_cont : Continuous bB := continuous_iff_continuousAt.mpr fun t => (bB_deriv t).continuousAt

theorem bB_zero : bB 0 = 1 := by
  unfold bB ser
  rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
  simp

/-- 引数 t = Λ²r²F_m/(4ħ²) を (ρ, X) で書いたもの（定義）：e^{2ρ}(√(2X) − 2m + ℓ²(1 − W²)²/√(2X))/(4ħ²) -/
noncomputable def arg (l h m W ρ X : ℝ) : ℝ :=
  Real.exp (2 * ρ) * (√(2 * X) - 2 * m + l ^ 2 * (1 - W ^ 2) ^ 2 / √(2 * X)) / (4 * h ^ 2)

/-- もとの変数で arg = Λ²(r² − 2mr + ℓ²(1 − W²)²)/(4ħ²) -/
theorem arg_eq (l h m W : ℝ) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    arg l h m W (Real.log L + Real.log r / 2) (r ^ 2 / 2)
      = L ^ 2 * (r ^ 2 - 2 * m * r + l ^ 2 * (1 - W ^ 2) ^ 2) / (4 * h ^ 2) := by
  unfold arg
  rw [exp_rho hL hr, sqrt_X hr]
  congr 1
  have := hr.ne'
  field_simp
  ring

theorem arg_rho (l h m W ρ X : ℝ) : HasDerivAt (fun p => arg l h m W p X) (2 * arg l h m W ρ X) ρ := by
  have h1 : HasDerivAt (fun p : ℝ => Real.exp (2 * p)) (Real.exp (2 * ρ) * 2) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul 2).exp
  refine ((h1.mul_const _).div_const _).congr_deriv ?_
  unfold arg; ring

theorem arg_X (l : ℝ) {h : ℝ} (hh : h ≠ 0) (m W ρ : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun y => arg l h m W ρ y) (-(Upot l ρ X W) / (2 * h ^ 2)) X := by
  have hs : 0 < √(2 * X) := Real.sqrt_pos.mpr (by linarith)
  have q : √(2 * X) ^ 2 = 2 * X := Real.sq_sqrt (by linarith)
  have d : HasDerivAt (fun y : ℝ => √(2 * y)) (1 / √(2 * X)) X := by
    have := ((hasDerivAt_id X).const_mul 2).sqrt (by simpa using hX.ne')
    refine this.congr_deriv ?_
    simp only [id, mul_one]
    field_simp
  have k := ((((d.sub_const (2 * m)).add ((hasDerivAt_const X (l ^ 2 * (1 - W ^ 2) ^ 2)).div d hs.ne')).const_mul
    (Real.exp (2 * ρ))).div_const (4 * h ^ 2))
  refine k.congr_deriv ?_
  unfold Upot
  have e : X = √(2 * X) ^ 2 / 2 := by rw [q]; ring
  have hs' := hs.ne'
  clear k d hX q
  generalize √(2 * X) = s at hs' hs e ⊢
  subst e
  field_simp
  ring

/-- 状態 Ψ_m（定義） -/
noncomputable def psi (l h m W ρ X : ℝ) : ℝ := bB (arg l h m W ρ X)

/-- 見出し：W を定数とする縮約した方程式の解。X > 0 で ħ²∂_X∂_ρΨ_m + UΨ_m = 0。もとの変数では、Λ, r > 0 で
    Ψ_m = B(Λ²(r² − 2mr + ℓ²(1 − W²)²)/(4ħ²))。この右辺の式は (Λ, r) の連続関数（r = 0 では、Λ を固定した極限の値） -/
theorem homogeneous_headline (l m W : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∃ D : ℝ → ℝ → ℝ, (∀ ρ X, HasDerivAt (fun p => psi l h m W p X) (D ρ X) ρ) ∧
      ∀ ρ X, 0 < X → ∃ d, HasDerivAt (fun y => D ρ y) d X ∧ h ^ 2 * d + Upot l ρ X W * psi l h m W ρ X = 0) ∧
    (∀ {L r : ℝ}, 0 < L → 0 < r → psi l h m W (Real.log L + Real.log r / 2) (r ^ 2 / 2)
      = bB (L ^ 2 * (r ^ 2 - 2 * m * r + l ^ 2 * (1 - W ^ 2) ^ 2) / (4 * h ^ 2))) ∧
    Continuous (fun p : ℝ × ℝ => bB (p.1 ^ 2 * (p.2 ^ 2 - 2 * m * p.2 + l ^ 2 * (1 - W ^ 2) ^ 2) / (4 * h ^ 2))) := by
  refine ⟨⟨fun ρ X => 2 * (arg l h m W ρ X * bB1 (arg l h m W ρ X)), fun ρ X => ?_, fun ρ X hX => ?_⟩,
    fun hL hr => by unfold psi; rw [arg_eq l h m W hL hr], bB_cont.comp (by fun_prop)⟩
  · refine ((bB_deriv _).comp ρ (arg_rho l h m W ρ X)).congr_deriv ?_
    ring
  · refine ⟨_, ((tbB1_deriv _).comp X (arg_X l hh m W ρ hX)).const_mul 2, ?_⟩
    unfold psi
    field_simp
    ring

end CFT.HomWave
