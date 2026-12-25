import CFT.Quantum.ScalarStressCap

/-!
# 共形結合のスカラー場の跡のアノマリー（V.7 の部品）

モードの和から出したエネルギー密度 ρ（`CFT.ScalarStressCap.scalar_energy`）に、保存則 ρ′ = −3(a′/a)(ρ + P) で圧力 P を
決めると、跡 T = −ρ + 3P は計量 a(η)²(−dη² + dΩ₃) の曲率だけで書ける：
T = (□R − E/2)/(2880π²)。R はスカラー曲率、E は Gauss–Bonnet の密度。アノマリーの公式を仮定せずに導いた。
帽子 a = ℓ cos η では R = 0 なので □R の項はなく、ρ = X²/(960π²)（X = ℓ²/a⁴）、状態の定数（a⁻⁴ の項）は 0 になる。
-/

open Real Filter Topology

namespace CFT.ScalarTraceAnomaly

open CFT.ScalarStressCap

/-- エネルギー密度 ρ（定義） -/
noncomputable def rho (a a1 a2 a3 : ℝ) : ℝ := (1 / 240 + anom a a1 a2 a3) / (2 * π ^ 2 * a ^ 4)

/-- スカラー曲率 R = 6(a″ + a)/a³（定義） -/
noncomputable def R (a a2 : ℝ) : ℝ := 6 * (a2 + a) / a ^ 3

/-- a²R′（定義） -/
noncomputable def F (a a1 a2 a3 : ℝ) : ℝ := 6 * (a3 + a1) / a - 18 * (a2 + a) * a1 / a ^ 2

/-- □R = −(a²R′)′/a⁴（定義） -/
noncomputable def boxR (a a1 a2 a3 a4 : ℝ) : ℝ :=
  -(6 * (a4 + a2) / a - 24 * (a3 + a1) * a1 / a ^ 2 - 18 * (a2 + a) * a2 / a ^ 2 + 36 * (a2 + a) * a1 ^ 2 / a ^ 3) / a ^ 4

/-- Gauss–Bonnet の密度 E = 24(a′/a)′((a′/a)² + 1)/a⁴（定義） -/
noncomputable def GB (a a1 a2 : ℝ) : ℝ := 24 * ((a * a2 - a1 ^ 2) / a ^ 2) * (a1 ^ 2 / a ^ 2 + 1) / a ^ 4

/-- 跡（定義） -/
noncomputable def T (a a1 a2 a3 a4 : ℝ) : ℝ := (boxR a a1 a2 a3 a4 - GB a a1 a2 / 2) / (2880 * π ^ 2)

/-- 圧力（定義）：跡が −ρ + 3P になる P -/
noncomputable def P (a a1 a2 a3 a4 : ℝ) : ℝ := (rho a a1 a2 a3 + T a a1 a2 a3 a4) / 3

section
variable {a a1 a2 a3 : ℝ → ℝ} {a4 t : ℝ}

/-- 定理（中）：boxR は、時間だけの関数の d'Alembert 作用素 −(a²f′)′/a⁴ を f = R にあてはめたもの -/
theorem box_eq (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : ∀ s, HasDerivAt a1 (a2 s) s) (h2 : ∀ s, HasDerivAt a2 (a3 s) s)
    (h3 : HasDerivAt a3 a4 t) (h0 : ∀ s, a s ≠ 0) :
    ∃ R1 : ℝ → ℝ, (∀ s, HasDerivAt (fun s => R (a s) (a2 s)) (R1 s) s) ∧
      ∃ D : ℝ, HasDerivAt (fun s => a s ^ 2 * R1 s) D t ∧ boxR (a t) (a1 t) (a2 t) (a3 t) a4 = -D / a t ^ 4 := by
  have e : ∀ s, HasDerivAt (fun s => R (a s) (a2 s)) (F (a s) (a1 s) (a2 s) (a3 s) / a s ^ 2) s := fun s => by
    have hs := h0 s
    unfold R F
    refine ((((h2 s).add (h s)).const_mul 6).div ((h s).pow 3) (pow_ne_zero 3 hs)).congr_deriv ?_
    simp only [Nat.cast_ofNat, show (3 - 1 : ℕ) = 2 from rfl]
    field_simp
    ring
  refine ⟨_, e, -(boxR (a t) (a1 t) (a2 t) (a3 t) a4) * a t ^ 4, ?_, ?_⟩
  · have e2 : (fun s => a s ^ 2 * (F (a s) (a1 s) (a2 s) (a3 s) / a s ^ 2)) = fun s =>
        6 * (a3 s + a1 s) / a s - 18 * ((a2 s + a s) * a1 s) / a s ^ 2 := by
      funext s
      have hs := h0 s
      unfold F
      field_simp <;> ring
    rw [e2]
    have hs := h0 t
    refine (((h3.add (h1 t)).const_mul 6).div (h t) hs |>.sub
      (((((h2 t).add (h t)).mul (h1 t)).const_mul 18).div ((h t).pow 2) (pow_ne_zero 2 hs))).congr_deriv ?_
    unfold boxR
    simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field_simp
    ring
  · have hs := h0 t
    field_simp

/-- 定理（重・主）：モードの和から出た ρ と、跡が曲率の式 (□R − E/2)/(2880π²) になる P は、保存則
    ρ′ = −3(a′/a)(ρ + P) をみたす。a′ ≠ 0 なら、保存則をみたす P はこれだけなので、跡のアノマリーが決まる -/
theorem trace_anomaly (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : ∀ s, HasDerivAt a1 (a2 s) s) (h2 : ∀ s, HasDerivAt a2 (a3 s) s)
    (h3 : HasDerivAt a3 a4 t) (h0 : ∀ s, a s ≠ 0) :
    HasDerivAt (fun s => rho (a s) (a1 s) (a2 s) (a3 s))
      (-3 * (a1 t / a t) * (rho (a t) (a1 t) (a2 t) (a3 t) + P (a t) (a1 t) (a2 t) (a3 t) a4)) t ∧
    -rho (a t) (a1 t) (a2 t) (a3 t) + 3 * P (a t) (a1 t) (a2 t) (a3 t) a4 = T (a t) (a1 t) (a2 t) (a3 t) a4 ∧
    (a1 t ≠ 0 → ∀ p : ℝ, HasDerivAt (fun s => rho (a s) (a1 s) (a2 s) (a3 s))
        (-3 * (a1 t / a t) * (rho (a t) (a1 t) (a2 t) (a3 t) + p)) t →
      -rho (a t) (a1 t) (a2 t) (a3 t) + 3 * p = T (a t) (a1 t) (a2 t) (a3 t) a4) := by
  have hp := pi_ne_zero
  have hs := h0 t
  have k : HasDerivAt (fun s => rho (a s) (a1 s) (a2 s) (a3 s))
      (-3 * (a1 t / a t) * (rho (a t) (a1 t) (a2 t) (a3 t) + P (a t) (a1 t) (a2 t) (a3 t) a4)) t := by
    have e : (fun s => rho (a s) (a1 s) (a2 s) (a3 s)) = fun s =>
        (2 * a s ^ 4 + (2 * (a s ^ 2 * (a1 s * a3 s)) - a s ^ 2 * a2 s ^ 2 - 4 * (a s * (a1 s ^ 2 * a2 s)) + a1 s ^ 4))
          / (960 * π ^ 2 * a s ^ 8) := by
      funext s
      have hs := h0 s
      unfold rho anom
      field_simp
      ring
    rw [e]
    refine ((((h t).pow 4).const_mul 2).add (((((((h t).pow 2).mul ((h1 t).mul h3)).const_mul 2).sub
      (((h t).pow 2).mul ((h2 t).pow 2))).sub (((h t).mul (((h1 t).pow 2).mul (h2 t))).const_mul 4)).add ((h1 t).pow 4))
      |>.div (((h t).pow 8).const_mul (960 * π ^ 2)) (by positivity)).congr_deriv ?_
    unfold P T rho anom boxR GB
    simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, show (4 - 1 : ℕ) = 3 from rfl, show (8 - 1 : ℕ) = 7 from rfl, pow_one]
    generalize a t = x at hs
    field_simp
    ring
  refine ⟨k, by unfold P; ring, fun h1' p hp' => ?_⟩
  have u := k.unique hp'
  have hne : -3 * (a1 t / a t) ≠ 0 := mul_ne_zero (by norm_num) (div_ne_zero h1' hs)
  have := mul_left_cancel₀ hne u
  have e : p = P (a t) (a1 t) (a2 t) (a3 t) a4 := by linarith
  rw [e]; unfold P; ring

end

/-- 定理（中・主）：帽子 a = ℓ cos η。R = 0、□R = 0 で、ρ = X²/(960π²)（X = ℓ²/a⁴）。
    零点エネルギー 1/240 はアノマリーの定数の部分 −2/480 とちょうど打ち消し、a⁻⁴ の項は残らない。
    跡は T = −E/(5760π²) -/
theorem cap_stress {l η : ℝ} (hl : 0 < l) (hc : 0 < cos η) :
    R (l * cos η) (-(l * cos η)) = 0 ∧
    boxR (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) (l * cos η) = 0 ∧
    1 / 240 + anom (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = 1 / (480 * cos η ^ 4) ∧
    rho (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = (l ^ 2 / (l * cos η) ^ 4) ^ 2 / (960 * π ^ 2) ∧
    T (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) (l * cos η)
      = -GB (l * cos η) (-(l * sin η)) (-(l * cos η)) / (5760 * π ^ 2) := by
  have hp := pi_ne_zero
  have h2 := sin_sq_add_cos_sq η
  have hB : boxR (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) (l * cos η) = 0 := by
    unfold boxR
    rw [show l * cos η + -(l * cos η) = 0 by ring, show l * sin η + -(l * sin η) = 0 by ring,
      show -(l * cos η) + l * cos η = 0 by ring]
    simp
  have hA : 1 / 240 + anom (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = 1 / (480 * cos η ^ 4) := by
    rw [cap_value hl hc]
    have e : sin η ^ 4 + 2 * sin η ^ 2 * cos η ^ 2 - cos η ^ 4 = 1 - 2 * cos η ^ 4 := by
      linear_combination (sin η ^ 2 + cos η ^ 2 + 1) * h2
    rw [e]
    field_simp
    ring
  refine ⟨?_, hB, hA, ?_, ?_⟩
  · unfold R
    rw [show -(l * cos η) + l * cos η = 0 by ring]; simp
  · unfold rho
    rw [hA]
    field_simp
    ring
  · unfold T
    rw [hB]
    generalize GB (l * cos η) (-(l * sin η)) (-(l * cos η)) = g
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring

/-! ### 正則化の不定さ：R² の対項 -/

/-- R² の対項に対応するエネルギー密度（定義）。跡は □R -/
noncomputable def rhoB (a a1 a2 a3 : ℝ) : ℝ :=
  3 * (2 * a1 * (a3 + a1) / a ^ 2 - 4 * a1 ^ 2 * (a2 + a) / a ^ 3 - (a2 + a) ^ 2 / a ^ 2 + 2 * (a2 + a) / a) / a ^ 4

/-- 定理（中）：ρ は X² の部分（X = (ȧ² + 1)/a² = ((a′/a)² + 1)/a²、Gauss–Bonnet の部分）と、□R の部分の和 -/
theorem rho_split {a : ℝ} (h : a ≠ 0) (a1 a2 a3 : ℝ) :
    rho a a1 a2 a3 = (((a1 / a) ^ 2 + 1) / a ^ 2) ^ 2 / (960 * π ^ 2) + rhoB a a1 a2 a3 / (2880 * π ^ 2) := by
  have hp := pi_ne_zero
  unfold rho anom rhoB
  field_simp
  ring

/-- 定理（重）：□R の部分は単独で保存則をみたし、跡は □R。だから、どの係数 β を足しても保存則は保たれ、跡に β□R が加わる -/
theorem box_part_conserved {a a1 a2 a3 : ℝ → ℝ} {a4 t : ℝ} (h : ∀ s, HasDerivAt a (a1 s) s)
    (h1 : ∀ s, HasDerivAt a1 (a2 s) s) (h2 : ∀ s, HasDerivAt a2 (a3 s) s) (h3 : HasDerivAt a3 a4 t) (h0 : ∀ s, a s ≠ 0) :
    HasDerivAt (fun s => rhoB (a s) (a1 s) (a2 s) (a3 s))
      (-(a1 t / a t) * (4 * rhoB (a t) (a1 t) (a2 t) (a3 t) + boxR (a t) (a1 t) (a2 t) (a3 t) a4)) t := by
  have hs := h0 t
  have e : (fun s => rhoB (a s) (a1 s) (a2 s) (a3 s)) = fun s =>
      3 * (2 * (a s * (a1 s * (a3 s + a1 s))) - 4 * (a1 s ^ 2 * (a2 s + a s)) - a s * (a2 s + a s) ^ 2
        + 2 * (a s ^ 2 * (a2 s + a s))) / a s ^ 7 := by
    funext s
    have hs := h0 s
    unfold rhoB
    field_simp
    ring
  rw [e]
  have u := (h2 t).add (h t)
  refine (((((((h t).mul ((h1 t).mul (h3.add (h1 t)))).const_mul 2).sub ((((h1 t).pow 2).mul u).const_mul 4)).sub
    ((h t).mul (u.pow 2))).add ((((h t).pow 2).mul u).const_mul 2)).const_mul 3
    |>.div ((h t).pow 7) (pow_ne_zero 7 hs)).congr_deriv ?_
  unfold rhoB boxR
  simp only [Pi.add_apply, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, show (7 - 1 : ℕ) = 6 from rfl, pow_one]
  field_simp
  ring

/-- 定理（中・主）：帽子（一般に R が恒等的に 0 の計量、a″ = −a）では、□R の部分は 0。
    よってエネルギー密度は R² の対項の係数の選び方によらない -/
theorem cap_scheme_free (β l η : ℝ) :
    rhoB (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = 0 ∧
    rho (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) + β * rhoB (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
      = rho (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) := by
  have e : rhoB (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = 0 := by
    unfold rhoB
    rw [show -(l * cos η) + l * cos η = 0 by ring, show l * sin η + -(l * sin η) = 0 by ring]
    simp
  exact ⟨e, by rw [e]; ring⟩

end CFT.ScalarTraceAnomaly
