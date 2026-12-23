/-
  鍵 K2（XV.20 のスペクトルの完全性）：S³ の上の Dirac 作用素 D_λ（`S3DiracOperator`）の、なめらかな断面の全体の上での結果。

  1. 自由な場合（λ = 0）：D₀ψ = μψ、ψ ≠ 0 なら μ = n + 3/2 または −(n + 3/2)（n ≥ 0）（`free_eigenvalue`）。
     (N + 1)² = 1 − ΣX_a² と、ΣX_a² の固有値の完全性（`lap_eigen_zero`）から。
  2. 帽子（λ = 1/2）：D ψ = 0 ⇔ ψ は定数の一重項 c·(|↑↓⟩ − |↓↑⟩)（`cap_zero_mode_iff`）。核は 1 次元（`cap_kernel_finrank`）。
     N ψ_{st} = −(ψ_{st} + ψ_{ts}) から、反対称部分 d = ψ_{01} − ψ_{10} が ΣX_a²d = 0 をみたし、定数になる。そこからほかの成分も定数。
  Peter–Weyl や球面調和関数の完全性は仮定していない（Haar 測度と Stone–Weierstrass の定理は Mathlib の定理を使う）。
-/
import CFT.Quantum.S3DiracOperator
import CFT.Quantum.S3LaplaceCompleteness

namespace CFT.S3Op -- Dirac 作用素のスペクトル（2）

open Quaternion CFT.S3Dirac Matrix

/-! ### 1. 自由な場合 -/

/-- 定理（中）：N(u, v) = α(u, v) なら ΣX_a² の固有値は −(α² + 2α)（u と v の両方） -/
theorem lap_of_nu {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) (α : ℂ) (h0 : ∀ p, nu0 u v p = α * u p)
    (h1 : ∀ p, nu1 u v p = α * v p) :
    (∀ p, lap u p = -(α ^ 2 + 2 * α) * u p) ∧ (∀ p, lap v p = -(α ^ 2 + 2 * α) * v p) := by
  have z : Sm fun _ : S3 => (0 : ℂ) := Sm.const 0
  have e0 : nu0 u v = fun p => α * u p + 0 * u p := funext fun p => by rw [h0 p, zero_mul, add_zero]
  have e1 : nu1 u v = fun p => α * v p + 0 * v p := funext fun p => by rw [h1 p, zero_mul, add_zero]
  constructor
  · intro p
    have t := nu_sq0 hu hv p
    have k : nu0 (nu0 u v) (nu1 u v) p = α * nu0 u v p + 0 * nu0 u v p := by
      conv_lhs => rw [e0, e1]
      exact nu0_lin hu hv hu hv α 0 p
    linear_combination t - k - (2 + α) * h0 p
  · intro p
    have t := nu_sq1 hu hv p
    have k : nu1 (nu0 u v) (nu1 u v) p = α * nu1 u v p + 0 * nu1 u v p := by
      conv_lhs => rw [e0, e1]
      exact nu1_lin hu hv hu hv α 0 p
    linear_combination t - k - (2 + α) * h1 p

/-- 補題（中）：mean (N(u, v)) = 0 -/
theorem mean_nu0 {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) : mean (nu0 u v) = 0 := by
  have e1 : nu0 u v = fun p => (-Complex.I * Xd 2 u p + -Complex.I * Xd 0 v p) + (-1) * Xd 1 v p := by
    funext p
    unfold nu0
    linear_combination (Xd 1 v p) * Complex.I_sq
  rw [e1, mean_add ((Sm.cmul _ (hu.xd 2)).add (Sm.cmul _ (hv.xd 0))).continuous (Sm.cmul _ (hv.xd 1)).continuous,
    mean_add (Sm.cmul _ (hu.xd 2)).continuous (Sm.cmul _ (hv.xd 0)).continuous, mean_cmul, mean_cmul, mean_cmul,
    mean_Xd hu, mean_Xd hv, mean_Xd hv, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- 補題（中）：mean (N(u, v)) = 0（下の成分） -/
theorem mean_nu1 {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) : mean (nu1 u v) = 0 := by
  have e1 : nu1 u v = fun p => (-Complex.I * Xd 0 u p + 1 * Xd 1 u p) + Complex.I * Xd 2 v p := by
    funext p
    unfold nu1
    linear_combination (-Xd 1 u p) * Complex.I_sq
  rw [e1, mean_add ((Sm.cmul _ (hu.xd 0)).add (Sm.cmul _ (hu.xd 1))).continuous (Sm.cmul _ (hv.xd 2)).continuous,
    mean_add (Sm.cmul _ (hu.xd 0)).continuous (Sm.cmul _ (hu.xd 1)).continuous, mean_cmul, mean_cmul, mean_cmul,
    mean_Xd hu, mean_Xd hu, mean_Xd hv, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- 定理（重）：N(u, v) = (μ − 3/2)(u, v) で、μ がどの ±(n + 3/2) とも違えば u = v = 0 -/
theorem nu_eigen_zero {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) (μ : ℂ) (h0 : ∀ p, nu0 u v p = (μ - 3 / 2) * u p)
    (h1 : ∀ p, nu1 u v p = (μ - 3 / 2) * v p)
    (hμ : ∀ n : ℕ, μ ≠ (n : ℂ) + 3 / 2 ∧ μ ≠ -((n : ℂ) + 3 / 2)) : (∀ p, u p = 0) ∧ ∀ p, v p = 0 := by
  obtain ⟨l0, l1⟩ := lap_of_nu hu hv (μ - 3 / 2) h0 h1
  -- κ = n(n + 2) は n = 0、μ = −1/2 のときだけ
  have key : ∀ n : ℕ, (μ - 3 / 2) ^ 2 + 2 * (μ - 3 / 2) = (n : ℂ) * ((n : ℂ) + 2) → n = 0 ∧ μ - 3 / 2 ≠ 0 := by
    intro n hn
    have f : (μ - ((n : ℂ) + 3 / 2)) * (μ + ((n : ℂ) + 1 / 2)) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp f with k | k
    · exact absurd (sub_eq_zero.mp k) (hμ n).1
    · have hn0 : n = 0 := by
        rcases n with _ | m
        · rfl
        · exfalso
          apply (hμ m).2
          rw [Nat.cast_add, Nat.cast_one] at k
          linear_combination k
      refine ⟨hn0, fun h => ?_⟩
      rw [hn0, Nat.cast_zero] at k
      have h2 : (2 : ℂ) = 0 := by linear_combination k - h
      exact two_ne_zero h2
  have m0 : μ - 3 / 2 ≠ 0 → mean u = 0 := by
    intro h
    have t := mean_nu0 hu hv
    rw [show nu0 u v = fun p => (μ - 3 / 2) * u p from funext h0, mean_cmul] at t
    exact (mul_eq_zero.mp t).resolve_left h
  have m1 : μ - 3 / 2 ≠ 0 → mean v = 0 := by
    intro h
    have t := mean_nu1 hu hv
    rw [show nu1 u v = fun p => (μ - 3 / 2) * v p from funext h1, mean_cmul] at t
    exact (mul_eq_zero.mp t).resolve_left h
  exact ⟨lap_eigen_zero hu _ l0 fun n hn => ⟨(key n hn).1, m0 (key n hn).2⟩,
    lap_eigen_zero hv _ l1 fun n hn => ⟨(key n hn).1, m1 (key n hn).2⟩⟩

/-- 自由なスペクトルの完全性（定理・重）：なめらかな ψ ≠ 0 が D₀ψ = μψ をみたすなら、μ = n + 3/2 または μ = −(n + 3/2)、n ≥ 0 -/
theorem free_eigenvalue {ψ : S3 → V4} (h : Sm ψ) (μ : ℂ) (hD : ∀ p, dirac 0 ψ p = μ • ψ p) (hne : ∃ p, ψ p ≠ 0) :
    ∃ n : ℕ, μ = (n : ℂ) + 3 / 2 ∨ μ = -((n : ℂ) + 3 / 2) := by
  by_contra hcon
  push_neg at hcon
  have c00 : ∀ p, nu0 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p = (μ - 3 / 2) * ψ p (0, 0) := by
    intro p
    have t : dirac 0 ψ p (0, 0) = μ * ψ p (0, 0) := congrFun (hD p) (0, 0)
    rw [dirac00 0 h] at t
    linear_combination t
  have c10 : ∀ p, nu1 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p = (μ - 3 / 2) * ψ p (1, 0) := by
    intro p
    have t : dirac 0 ψ p (1, 0) = μ * ψ p (1, 0) := congrFun (hD p) (1, 0)
    rw [dirac10 0 h] at t
    linear_combination t
  have c01 : ∀ p, nu0 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p = (μ - 3 / 2) * ψ p (0, 1) := by
    intro p
    have t : dirac 0 ψ p (0, 1) = μ * ψ p (0, 1) := congrFun (hD p) (0, 1)
    rw [dirac01 0 h] at t
    linear_combination t
  have c11 : ∀ p, nu1 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p = (μ - 3 / 2) * ψ p (1, 1) := by
    intro p
    have t : dirac 0 ψ p (1, 1) = μ * ψ p (1, 1) := congrFun (hD p) (1, 1)
    rw [dirac11 0 h] at t
    linear_combination t
  obtain ⟨z00, z10⟩ := nu_eigen_zero (h.comp4 (0, 0)) (h.comp4 (1, 0)) μ c00 c10 hcon
  obtain ⟨z01, z11⟩ := nu_eigen_zero (h.comp4 (0, 1)) (h.comp4 (1, 1)) μ c01 c11 hcon
  obtain ⟨p, hp⟩ := hne
  exact hp (ext4 (z00 p) (z01 p) (z10 p) (z11 p))

/-! ### 2. 帽子のゼロモード -/

/-- 定数なら微分は 0 -/
theorem Xd_of_const {f : S3 → ℂ} {c : ℂ} (h : ∀ p, f p = c) (a : Fin 3) (p : S3) : Xd a f p = 0 := by
  rw [show f = fun _ => c from funext h, Xd_const]

/-- 定理（重）：成分 a = ψ₀₀、w = ψ₁₀、u = ψ₀₁、b = ψ₁₁ についての帽子のゼロモードの方程式の解：u は定数、w = −u、a = b = 0 -/
theorem cap_components {a w u b : S3 → ℂ} (ha : Sm a) (hw : Sm w) (hu : Sm u) (hb : Sm b)
    (c00 : ∀ p, nu0 a w p = -2 * a p) (c10 : ∀ p, nu1 a w p = -w p - u p) (c01 : ∀ p, nu0 u b p = -w p - u p)
    (c11 : ∀ p, nu1 u b p = -2 * b p) :
    ∃ c : ℂ, ∀ p, a p = 0 ∧ u p = c ∧ w p = -c ∧ b p = 0 := by
  have z : Sm fun _ : S3 => (0 : ℂ) := Sm.const 0
  -- 反対称部分 d = u − w
  obtain ⟨d, hdf⟩ : ∃ d : S3 → ℂ, d = fun p => 1 * u p + (-1) * w p := ⟨_, rfl⟩
  have hdv : ∀ p, d p = 1 * u p + (-1) * w p := fun p => congrFun hdf p
  have hd : Sm d := by
    rw [hdf]
    exact (Sm.cmul 1 hu).add (Sm.cmul (-1) hw)
  -- 成分ごとの Laplacian を N(0, d)、N(d, 0) で表す
  have la : ∀ p, lap a p = nu0 (fun _ => 0) d p := by
    intro p
    have t := nu_sq0 ha hw p
    have e0 : nu0 a w = fun p => (-2) * a p + (-1) * 0 :=
      funext fun p => by rw [c00 p]; ring1
    have e1 : nu1 a w = fun p => (-2) * w p + (-1) * d p := funext fun p => by rw [c10 p, hdv p]; ring1
    have k : nu0 (nu0 a w) (nu1 a w) p = (-2) * nu0 a w p + (-1) * nu0 (fun _ => 0) d p := by
      conv_lhs => rw [e0, e1]
      exact nu0_lin ha hw z hd (-2) (-1) p
    linear_combination t - k
  have lw : ∀ p, lap w p = nu1 (fun _ => 0) d p := by
    intro p
    have t := nu_sq1 ha hw p
    have e0 : nu0 a w = fun p => (-2) * a p + (-1) * 0 :=
      funext fun p => by rw [c00 p]; ring1
    have e1 : nu1 a w = fun p => (-2) * w p + (-1) * d p := funext fun p => by rw [c10 p, hdv p]; ring1
    have k : nu1 (nu0 a w) (nu1 a w) p = (-2) * nu1 a w p + (-1) * nu1 (fun _ => 0) d p := by
      conv_lhs => rw [e0, e1]
      exact nu1_lin ha hw z hd (-2) (-1) p
    linear_combination t - k
  have lu : ∀ p, lap u p = -nu0 d (fun _ => 0) p := by
    intro p
    have t := nu_sq0 hu hb p
    have e0 : nu0 u b = fun p => (-2) * u p + 1 * d p := funext fun p => by rw [c01 p, hdv p]; ring1
    have e1 : nu1 u b = fun p => (-2) * b p + 1 * 0 :=
      funext fun p => by rw [c11 p]; ring1
    have k : nu0 (nu0 u b) (nu1 u b) p = (-2) * nu0 u b p + 1 * nu0 d (fun _ => 0) p := by
      conv_lhs => rw [e0, e1]
      exact nu0_lin hu hb hd z (-2) 1 p
    linear_combination t - k
  have lb : ∀ p, lap b p = -nu1 d (fun _ => 0) p := by
    intro p
    have t := nu_sq1 hu hb p
    have e0 : nu0 u b = fun p => (-2) * u p + 1 * d p := funext fun p => by rw [c01 p, hdv p]; ring1
    have e1 : nu1 u b = fun p => (-2) * b p + 1 * 0 :=
      funext fun p => by rw [c11 p]; ring1
    have k : nu1 (nu0 u b) (nu1 u b) p = (-2) * nu1 u b p + 1 * nu1 d (fun _ => 0) p := by
      conv_lhs => rw [e0, e1]
      exact nu1_lin hu hb hd z (-2) 1 p
    linear_combination t - k
  -- d は定数
  have hXd : ∀ c p, Xd c d p = Xd c u p - Xd c w p := by
    intro c p
    rw [hdf, Xd_add (Sm.cmul 1 hu) (Sm.cmul (-1) hw), Xd_cmul _ hu, Xd_cmul _ hw]
    ring1
  have ld : ∀ p, lap d p = 0 := by
    intro p
    have hXX : ∀ c, Xd c (Xd c d) p = Xd c (Xd c u) p - Xd c (Xd c w) p := by
      intro c
      have e1 : Xd c d = fun p => Xd c u p + (-1) * Xd c w p := funext fun p => by rw [hXd c p]; ring1
      rw [e1, Xd_add (hu.xd c) (Sm.cmul (-1) (hw.xd c)), Xd_cmul _ (hw.xd c)]
      ring1
    have k : lap d p = lap u p - lap w p := by
      unfold lap
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, hXX 0, hXX 1, hXX 2]
      ring1
    rw [k, lu p, lw p]
    unfold nu0 nu1
    rw [Xd_const, Xd_const]
    ring1
  obtain ⟨c, hc⟩ := const_of_lap_zero hd ld
  have n0 : ∀ p, nu0 (fun _ => 0) d p = 0 := by
    intro p
    unfold nu0
    rw [Xd_const, Xd_of_const hc, Xd_of_const hc]
    ring1
  have n1 : ∀ p, nu1 (fun _ => 0) d p = 0 := by
    intro p
    unfold nu1
    rw [Xd_const, Xd_const, Xd_of_const hc]
    ring1
  have n2 : ∀ p, nu0 d (fun _ => 0) p = 0 := by
    intro p
    unfold nu0
    rw [Xd_const, Xd_const, Xd_of_const hc]
    ring1
  have n3 : ∀ p, nu1 d (fun _ => 0) p = 0 := by
    intro p
    unfold nu1
    rw [Xd_const, Xd_of_const hc, Xd_of_const hc]
    ring1
  -- ほかの成分も定数
  obtain ⟨ca, hca⟩ := const_of_lap_zero ha fun p => (la p).trans (n0 p)
  obtain ⟨cw, hcw⟩ := const_of_lap_zero hw fun p => (lw p).trans (n1 p)
  obtain ⟨cu, hcu⟩ := const_of_lap_zero hu fun p => by rw [lu p, n2 p, neg_zero]
  obtain ⟨cb, hcb⟩ := const_of_lap_zero hb fun p => by rw [lb p, n3 p, neg_zero]
  have r0 : ∀ p, nu0 a w p = 0 := by
    intro p
    unfold nu0
    rw [Xd_of_const hca, Xd_of_const hcw, Xd_of_const hcw]
    ring1
  have r1 : ∀ p, nu1 a w p = 0 := by
    intro p
    unfold nu1
    rw [Xd_of_const hca, Xd_of_const hca, Xd_of_const hcw]
    ring1
  have r3 : ∀ p, nu1 u b p = 0 := by
    intro p
    unfold nu1
    rw [Xd_of_const hcu, Xd_of_const hcu, Xd_of_const hcb]
    ring1
  refine ⟨cu, fun p => ⟨?_, hcu p, ?_, ?_⟩⟩
  · linear_combination (-(1 / 2 : ℂ)) * r0 p + (1 / 2 : ℂ) * c00 p
  · linear_combination c10 p - r1 p - hcu p
  · linear_combination (-(1 / 2 : ℂ)) * r3 p + (1 / 2 : ℂ) * c11 p

/-- 定理（重）：帽子（λ = 1/2）で D ψ = 0 なら ψ は定数の一重項。仮定：ψ はなめらか -/
theorem cap_zero_mode {ψ : S3 → V4} (h : Sm ψ) (hD : ∀ p, dirac (1 / 2) ψ p = 0) :
    ∃ c : ℂ, ∀ p, ψ p = c • CFT.AlphaV.singlet := by
  have c00 : ∀ p, nu0 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p = -2 * ψ p (0, 0) := by
    intro p
    have t : dirac (1 / 2) ψ p (0, 0) = 0 := congrFun (hD p) (0, 0)
    rw [dirac00 (1 / 2) h] at t
    linear_combination t
  have c10 : ∀ p, nu1 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p = -ψ p (1, 0) - ψ p (0, 1) := by
    intro p
    have t : dirac (1 / 2) ψ p (1, 0) = 0 := congrFun (hD p) (1, 0)
    rw [dirac10 (1 / 2) h] at t
    linear_combination t
  have c01 : ∀ p, nu0 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p = -ψ p (1, 0) - ψ p (0, 1) := by
    intro p
    have t : dirac (1 / 2) ψ p (0, 1) = 0 := congrFun (hD p) (0, 1)
    rw [dirac01 (1 / 2) h] at t
    linear_combination t
  have c11 : ∀ p, nu1 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p = -2 * ψ p (1, 1) := by
    intro p
    have t : dirac (1 / 2) ψ p (1, 1) = 0 := congrFun (hD p) (1, 1)
    rw [dirac11 (1 / 2) h] at t
    linear_combination t
  obtain ⟨c, hc⟩ := cap_components (h.comp4 (0, 0)) (h.comp4 (1, 0)) (h.comp4 (0, 1)) (h.comp4 (1, 1)) c00 c10 c01 c11
  refine ⟨c, fun p => ?_⟩
  obtain ⟨k00, k01, k10, k11⟩ := hc p
  have s00 : CFT.AlphaV.singlet (0, 0) = 0 := by simp [CFT.AlphaV.singlet]
  have s01 : CFT.AlphaV.singlet (0, 1) = 1 := by simp [CFT.AlphaV.singlet]
  have s10 : CFT.AlphaV.singlet (1, 0) = -1 := by simp [CFT.AlphaV.singlet]
  have s11 : CFT.AlphaV.singlet (1, 1) = 0 := by simp [CFT.AlphaV.singlet]
  refine ext4 ?_ ?_ ?_ ?_
  · show ψ p (0, 0) = c * CFT.AlphaV.singlet (0, 0)
    rw [s00, k00, mul_zero]
  · show ψ p (0, 1) = c * CFT.AlphaV.singlet (0, 1)
    rw [s01, k01, mul_one]
  · show ψ p (1, 0) = c * CFT.AlphaV.singlet (1, 0)
    rw [s10, k10, mul_neg, mul_one]
  · show ψ p (1, 1) = c * CFT.AlphaV.singlet (1, 1)
    rw [s11, k11, mul_zero]

/-- 帽子のゼロモード（定理・重）：なめらかな ψ について D_{1/2}ψ = 0 ⇔ ψ は定数の一重項 -/
theorem cap_zero_mode_iff {ψ : S3 → V4} (h : Sm ψ) :
    (∀ p, dirac (1 / 2) ψ p = 0) ↔ ∃ c : ℂ, ψ = fun _ => c • CFT.AlphaV.singlet := by
  constructor
  · intro hD
    obtain ⟨c, hc⟩ := cap_zero_mode h hD
    exact ⟨c, funext hc⟩
  · rintro ⟨c, rfl⟩ p
    rw [dirac_singlet, show (3 / 2 - 3 * (1 / 2) : ℂ) = 0 by norm_num, zero_smul]

/-- 帽子の Dirac 作用素のゼロモードの空間（定義）：なめらかで D_{1/2}ψ = 0 の ψ の全体 -/
def ZeroMode (ψ : S3 → V4) : Prop := Sm ψ ∧ ∀ p, dirac (1 / 2) ψ p = 0

/-- 定理（中）：ゼロモードの全体は、定数の一重項の張る 1 次元の空間 -/
theorem zeroMode_iff_mem_span (ψ : S3 → V4) :
    ZeroMode ψ ↔ ψ ∈ Submodule.span ℂ {fun _ : S3 => CFT.AlphaV.singlet} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h, hD⟩
    obtain ⟨c, hc⟩ := (cap_zero_mode_iff h).mp hD
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    have hs : ψ = fun _ => c • CFT.AlphaV.singlet := hc.symm
    have hsm : Sm ψ := by
      rw [hs]
      exact Sm.const _
    exact ⟨hsm, (cap_zero_mode_iff hsm).mpr ⟨c, hs⟩⟩

/-- 定理（中）：その次元は 1 -/
theorem zeroMode_finrank :
    Module.finrank ℂ (Submodule.span ℂ {fun _ : S3 => CFT.AlphaV.singlet} : Submodule ℂ (S3 → V4)) = 1 := by
  refine finrank_span_singleton ?_
  intro h
  have k : CFT.AlphaV.singlet (0, 1) = 0 := congrFun (congrFun h (1 : S3)) (0, 1)
  simp [CFT.AlphaV.singlet] at k

end CFT.S3Op
