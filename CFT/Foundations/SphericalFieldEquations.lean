/-
  土台①の 7 段目：球対称の Yang–Mills の方程式を、q ∈ S³ の接続から。Einstein の 16 成分と合わせて、IX.0 の方程式の全体につなぐ。

  重力の接続は `SphericalConnection` の `cp`・`cq` に U = R_r/A、V = R_t/N、a₀ = N_r/(2A)、a₁ = A_t/(2N) を入れたもの（`gU` など）。
  ゲージ場は W、場 𝔉_a = (E_a + I B_a)·(i, j, k) は `El`・`Bl`。微分はすべて実際の偏微分。
    1. `DF`：Σ_m η_m B̄_m ∇_m 𝔉_a（∇ は重力の接続の交換子と、色の接続 `ymA` を含む）
       `J_table`・`K_table`・`DF_zero`：DF_a = 0（a = 1, 2, 3）⇔ Y = 0。Y は縮約した Yang–Mills の方程式の左辺（`Yv`）
    2. `EinQ`：⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†。F は接続の曲率 `FP`・`FQ`（実際の偏微分）
       `einQ_iff`：C² 級の関数では、`SphericalConnection` の値だけの式 `QEin` と同値
    3. `fourDimEYM_quaternion`：IX.0 の 4 次元の Einstein–Yang–Mills の方程式の全成分（16 + 12）⇔ 1 と 2 の式

  断り：
    * 球対称で磁気の形のゲージ場（実の W だけ）。N = 1（同期座標）、A, R > 0、開集合 U で C² 級は 3 の仮定。
      1・2 は一般の N で、点での微分可能性と、1 は N, A, R, sin θ ≠ 0、2 は N, A ≠ 0
    * 色の接続は表 `ymA` で入れる。q の接続の色の成分に等しいことは `SphericalMatter.lean` の `ymA_color`、場の強さは `gauge_curvature`
    * 方程式そのもの（作用、κ = 2ℓ²）は入力。U, V, a₀, a₁ の値で捩れ 0 になることは `SphericalMatter.lean` の
      `spherical_torsion_free`
-/
import CFT.Foundations.SphericalConnectionLedger
import CFT.Foundations.QuaternionYangMills

set_option maxHeartbeats 4000000

namespace CFT.QSphere

open Real Set Quaternion CFT.QEinstein CFT.EYMD CFT.DiagonalMetricCurvature CFT.YMAnsatz

/-! ### 重力の接続の値 -/

noncomputable def gU (A R : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := dv R q / A q
noncomputable def gV (N R : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := du R q / N q
noncomputable def ga0 (N A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := 1 / 2 * (dv N q / A q)
noncomputable def ga1 (N A : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := 1 / 2 * (du A q / N q)

/-! ### 場 𝔉 とその共変微分 -/

/-- 点 x での枠の成分 -/
noncomputable def ex (N A R : ℝ × ℝ → ℝ) (x : X4) : Fin 4 → ℝ := ev (N (uv x)) (A (uv x)) (R (uv x)) (sin (x 2))

/-- 枠で見た電場・磁場（(t, r) の関数） -/
noncomputable def hE (N R W : ℝ × ℝ → ℝ) (a k : Fin 3) (q : ℝ × ℝ) : ℝ := El (N q) (R q) (du W q) a k
noncomputable def hB (A R W : ℝ × ℝ → ℝ) (a k : Fin 3) (q : ℝ × ℝ) : ℝ := Bl (A q) (R q) (W q) (dv W q) a k

/-- 共変微分 ∇_m E_a の成分：∂_m + [𝒜_m, ·] + 色の接続 -/
noncomputable def nEx (N A R W : ℝ × ℝ → ℝ) (x : X4) (m : Fin 4) (a k : Fin 3) : ℝ :=
  pd m (fun y => hE N R W a k (uv y)) x
    + cE (cp (gU A R) x m) (cq (gV N R) (ga0 N A) (ga1 N A) x m) (fun k => hE N R W a k (uv x)) (fun k => hB A R W a k (uv x)) k
    + ∑ b, ∑ c, eps a c b * ymA (W (uv x)) (sin (x 2)) (cos (x 2)) c m * hE N R W b k (uv x)
/-- 共変微分 ∇_m B_a の成分 -/
noncomputable def nBx (N A R W : ℝ × ℝ → ℝ) (x : X4) (m : Fin 4) (a k : Fin 3) : ℝ :=
  pd m (fun y => hB A R W a k (uv y)) x
    + cB (cp (gU A R) x m) (cq (gV N R) (ga0 N A) (ga1 N A) x m) (fun k => hE N R W a k (uv x)) (fun k => hB A R W a k (uv x)) k
    + ∑ b, ∑ c, eps a c b * ymA (W (uv x)) (sin (x 2)) (cos (x 2)) c m * hB A R W b k (uv x)

/-- Σ_m η_m B̄_m ∇_m 𝔉_a（m は枠の向き） -/
noncomputable def DF (N A R W : ℝ × ℝ → ℝ) (x : X4) (a : Fin 3) : ℍ[ℂ] :=
  ∑ m, ((eta m : ℝ) : ℂ) • (star (B m) * CFT.QEinstein.im (fun k => nEx N A R W x m a k / ex N A R x m) (fun k => nBx N A R W x m a k / ex N A R x m))

theorem D1_neg {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ} (h : D1 f p a b) : D1 (fun q => -f q) p (-a) (-b) :=
  (h.comp (k := fun y => -y) (hasDerivAt_neg _)).congr (by ring) (by ring)

/-- `hE` の微分の値。z = W_t の微分、n = N の微分、ρ = R の微分 -/
noncomputable def dEl (N R We z n ρ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  let e := (-z * (N * R) - -We * (n * R + N * ρ)) / (N * R) ^ 2
  ![![0, e, 0], ![0, 0, e], ![0, 0, 0]]
/-- `hB` の微分の値。z = W_r の微分、w = W の微分、α = A の微分、ρ = R の微分 -/
noncomputable def dBl (A R W Wc z w α ρ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, (z * (A * R) - Wc * (α * R + A * ρ)) / (A * R) ^ 2], ![0, (-z * (A * R) - -Wc * (α * R + A * ρ)) / (A * R) ^ 2, 0],
    ![(2 * W * w * R ^ 2 - -(1 - W ^ 2) * (2 * R * ρ)) / (R ^ 2) ^ 2, 0, 0]]

/-- 接続の成分の値の表 -/
noncomputable def cpT (U s c : ℝ) : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1 / 2 * U], ![1 / 2 * c, -1 / 2 * U * s, 0]]
noncomputable def cqT (V a0 a1 s : ℝ) : Fin 4 → Fin 3 → ℝ := ![![a0, 0, 0], ![a1, 0, 0], ![0, 1 / 2 * V, 0], ![0, 0, 1 / 2 * V * s]]

/-- 縮約した Yang–Mills の方程式の左辺 -/
noncomputable def Yv (N A R W Nt Nr At Ar We Wc Wtt Wrr : ℝ) : ℝ :=
  -Wtt / (N ^ 2 * R) + We * (Nt / (N ^ 3 * R) - At / (N ^ 2 * A * R)) + Wrr / (A ^ 2 * R)
    + Wc * (Nr / (N * A ^ 2 * R) - Ar / (A ^ 3 * R)) + W * (1 - W ^ 2) / R ^ 3

/-- ∇_m E_a の値（数だけの式） -/
noncomputable def nEn (n α ρ w Nt Nr At Rt Rr We Wc Wtt Wtr s c : ℝ) (m : Fin 4) (a k : Fin 3) : ℝ :=
  (![dEl n ρ We Wtt Nt Rt a k, dEl n ρ We Wtr Nr Rr a k, 0, 0] : Fin 4 → ℝ) m
    + cE (cpT (Rr / α) s c m) (cqT (Rt / n) (1 / 2 * (Nr / α)) (1 / 2 * (At / n)) s m) (El n ρ We a) (Bl α ρ w Wc a) k
    + ∑ b, ∑ d, eps a d b * ymA w s c d m * El n ρ We b k
/-- ∇_m B_a の値（数だけの式） -/
noncomputable def nBn (n α ρ w Nr At Ar Rt Rr We Wc Wtr Wrr s c : ℝ) (m : Fin 4) (a k : Fin 3) : ℝ :=
  (![dBl α ρ w Wc Wtr We At Rt a k, dBl α ρ w Wc Wrr Wc Ar Rr a k, 0, 0] : Fin 4 → ℝ) m
    + cB (cpT (Rr / α) s c m) (cqT (Rt / n) (1 / 2 * (Nr / α)) (1 / 2 * (At / n)) s m) (El n ρ We a) (Bl α ρ w Wc a) k
    + ∑ b, ∑ d, eps a d b * ymA w s c d m * Bl α ρ w Wc b k

theorem J_num {n α ρ s : ℝ} (N0 : n ≠ 0) (A0 : α ≠ 0) (R0 : ρ ≠ 0) (s0 : s ≠ 0) (w Nt Nr At Ar Rt Rr We Wc Wtt Wtr Wrr c : ℝ) (a : Fin 3) (y : Fin 4) :
    Jf (fun m k => nEn n α ρ w Nt Nr At Rt Rr We Wc Wtt Wtr s c m a k / ev n α ρ s m)
        (fun m k => nBn n α ρ w Nr At Ar Rt Rr We Wc Wtr Wrr s c m a k / ev n α ρ s m) y
      = (![![0, 0, Yv n α ρ w Nt Nr At Ar We Wc Wtt Wrr, 0], ![0, 0, 0, Yv n α ρ w Nt Nr At Ar We Wc Wtt Wrr], ![0, 0, 0, 0]]
          : Fin 3 → Fin 4 → ℝ) a y := by
  fin_cases a <;> fin_cases y <;>
    simp [Jf, nEn, nBn, Fin.sum_univ_four, Fin.sum_univ_three, FS, eta, ev, dEl, dBl, cE, cB, cross, cpT, cqT, El, Bl, eps, ymA, Yv,
      -mul_eq_zero, -div_eq_zero_iff, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    (try field_simp) <;> (try ring)

theorem K_num {n α ρ s : ℝ} (N0 : n ≠ 0) (A0 : α ≠ 0) (R0 : ρ ≠ 0) (s0 : s ≠ 0) (w Nt Nr At Ar Rt Rr We Wc Wtt Wtr Wrr c : ℝ) (a : Fin 3) (y : Fin 4) :
    Kf (fun m k => nEn n α ρ w Nt Nr At Rt Rr We Wc Wtt Wtr s c m a k / ev n α ρ s m)
        (fun m k => nBn n α ρ w Nr At Ar Rt Rr We Wc Wtr Wrr s c m a k / ev n α ρ s m) y = 0 := by
  fin_cases a <;> fin_cases y <;>
    simp [Kf, nEn, nBn, Fin.sum_univ_four, Fin.sum_univ_three, FS, eta, ev, dEl, dBl, cE, cB, cross, cpT, cqT, El, Bl, eps, ymA,
      -mul_eq_zero, -div_eq_zero_iff, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    (try field_simp) <;> (try ring)

section Table

variable {N A R W : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {Nt Nr At Ar Rt Rr We Wc Wtt Wtr Wrr : ℝ}

theorem hE_D1 (hN : D1 N p Nt Nr) (hR : D1 R p Rt Rr) (hW0 : D1 (du W) p Wtt Wtr) (N0 : N p ≠ 0) (R0 : R p ≠ 0) (a k : Fin 3) :
    D1 (hE N R W a k) p (dEl (N p) (R p) (du W p) Wtt Nt Rt a k) (dEl (N p) (R p) (du W p) Wtr Nr Rr a k) := by
  have m := D1_div (D1_neg hW0) (hN.mul hR) (mul_ne_zero N0 R0)
  fin_cases a <;> fin_cases k
  exacts [D1.const 0 _, m, D1.const 0 _, D1.const 0 _, D1.const 0 _, m, D1.const 0 _, D1.const 0 _, D1.const 0 _]

theorem hB_D1 (hA : D1 A p At Ar) (hR : D1 R p Rt Rr) (hW : D1 W p We Wc) (hW1 : D1 (dv W) p Wtr Wrr) (A0 : A p ≠ 0) (R0 : R p ≠ 0) (a k : Fin 3) :
    D1 (hB A R W a k) p (dBl (A p) (R p) (W p) (dv W p) Wtr We At Rt a k) (dBl (A p) (R p) (W p) (dv W p) Wrr Wc Ar Rr a k) := by
  have m1 := D1_div hW1 (hA.mul hR) (mul_ne_zero A0 R0)
  have m2 := D1_div (D1_neg hW1) (hA.mul hR) (mul_ne_zero A0 R0)
  have w : D1 (fun q => -(1 - W q ^ 2)) p (2 * W p * We) (2 * W p * Wc) :=
    (hW.comp (k := fun y => -(1 - y ^ 2)) (k' := 2 * W p) ((((hasDerivAt_pow 2 (W p)).const_sub 1).neg).congr_deriv (by simp)))
  have r : D1 (fun q => R q ^ 2) p (2 * R p * Rt) (2 * R p * Rr) :=
    (hR.comp (k := fun y => y ^ 2) (k' := 2 * R p) ((hasDerivAt_pow 2 (R p)).congr_deriv (by simp)))
  have m3 := D1_div w r (pow_ne_zero 2 R0)
  fin_cases a <;> fin_cases k
  exacts [D1.const 0 _, D1.const 0 _, m1, D1.const 0 _, m2, D1.const 0 _, m3, D1.const 0 _, D1.const 0 _]

variable {x : X4} (hN : D1 N (uv x) Nt Nr) (hA : D1 A (uv x) At Ar) (hR : D1 R (uv x) Rt Rr) (hW : D1 W (uv x) We Wc)
  (hW0 : D1 (du W) (uv x) Wtt Wtr) (hW1 : D1 (dv W) (uv x) Wtr Wrr)
  (N0 : N (uv x) ≠ 0) (A0 : A (uv x) ≠ 0) (R0 : R (uv x) ≠ 0) (s0 : sin (x 2) ≠ 0)

include hN hA hR hW hW0 hW1 N0 A0 R0

/-- 共変微分の値 -/
theorem nEx_val (m : Fin 4) (a k : Fin 3) : nEx N A R W x m a k
    = (![dEl (N (uv x)) (R (uv x)) We Wtt Nt Rt a k, dEl (N (uv x)) (R (uv x)) We Wtr Nr Rr a k, 0, 0] : Fin 4 → ℝ) m
      + cE (cpT (Rr / A (uv x)) (sin (x 2)) (cos (x 2)) m) (cqT (Rt / N (uv x)) (1 / 2 * (Nr / A (uv x))) (1 / 2 * (At / N (uv x))) (sin (x 2)) m)
          (El (N (uv x)) (R (uv x)) We a) (Bl (A (uv x)) (R (uv x)) (W (uv x)) Wc a) k
      + ∑ b, ∑ c, eps a c b * ymA (W (uv x)) (sin (x 2)) (cos (x 2)) c m * El (N (uv x)) (R (uv x)) We b k := by
  have h := (pd_uv (hE_D1 hN hR hW0 N0 R0 a k)).2 m
  unfold nEx
  rw [h]
  have e1 : du W (uv x) = We := hW.2.1
  have e2 : dv W (uv x) = Wc := hW.2.2
  have e3 : dv R (uv x) = Rr := hR.2.2
  have e4 : du R (uv x) = Rt := hR.2.1
  have e5 : dv N (uv x) = Nr := hN.2.2
  have e6 : du A (uv x) = At := hA.2.1
  have c1 : cp (gU A R) x m = cpT (Rr / A (uv x)) (sin (x 2)) (cos (x 2)) m := by
    funext k; fin_cases m <;> fin_cases k <;> simp [cp, sep, hP, kP, k1, cpT, gU, e3]
  have c2 : cq (gV N R) (ga0 N A) (ga1 N A) x m
      = cqT (Rt / N (uv x)) (1 / 2 * (Nr / A (uv x))) (1 / 2 * (At / N (uv x))) (sin (x 2)) m := by
    funext k; fin_cases m <;> fin_cases k <;> simp [cq, sep, hQ, kQ, k1, cqT, gV, ga0, ga1, e4, e5, e6]
  rw [c1, c2]
  simp only [hE, hB, e1, e2]

theorem nBx_val (m : Fin 4) (a k : Fin 3) : nBx N A R W x m a k
    = (![dBl (A (uv x)) (R (uv x)) (W (uv x)) Wc Wtr We At Rt a k, dBl (A (uv x)) (R (uv x)) (W (uv x)) Wc Wrr Wc Ar Rr a k, 0, 0] : Fin 4 → ℝ) m
      + cB (cpT (Rr / A (uv x)) (sin (x 2)) (cos (x 2)) m) (cqT (Rt / N (uv x)) (1 / 2 * (Nr / A (uv x))) (1 / 2 * (At / N (uv x))) (sin (x 2)) m)
          (El (N (uv x)) (R (uv x)) We a) (Bl (A (uv x)) (R (uv x)) (W (uv x)) Wc a) k
      + ∑ b, ∑ c, eps a c b * ymA (W (uv x)) (sin (x 2)) (cos (x 2)) c m * Bl (A (uv x)) (R (uv x)) (W (uv x)) Wc b k := by
  have h := (pd_uv (hB_D1 hA hR hW hW1 A0 R0 a k)).2 m
  unfold nBx
  rw [h]
  have e1 : du W (uv x) = We := hW.2.1
  have e2 : dv W (uv x) = Wc := hW.2.2
  have e3 : dv R (uv x) = Rr := hR.2.2
  have e4 : du R (uv x) = Rt := hR.2.1
  have e5 : dv N (uv x) = Nr := hN.2.2
  have e6 : du A (uv x) = At := hA.2.1
  have c1 : cp (gU A R) x m = cpT (Rr / A (uv x)) (sin (x 2)) (cos (x 2)) m := by
    funext k; fin_cases m <;> fin_cases k <;> simp [cp, sep, hP, kP, k1, cpT, gU, e3]
  have c2 : cq (gV N R) (ga0 N A) (ga1 N A) x m
      = cqT (Rt / N (uv x)) (1 / 2 * (Nr / A (uv x))) (1 / 2 * (At / N (uv x))) (sin (x 2)) m := by
    funext k; fin_cases m <;> fin_cases k <;> simp [cq, sep, hQ, kQ, k1, cqT, gV, ga0, ga1, e4, e5, e6]
  rw [c1, c2]
  simp only [hE, hB, e1, e2]

include s0

/-- 発散 J の表：色 1 の θ、色 2 の φ の成分だけが残る -/
theorem J_table (a : Fin 3) (y : Fin 4) :
    Jf (fun m k => nEx N A R W x m a k / ex N A R x m) (fun m k => nBx N A R W x m a k / ex N A R x m) y
      = (![![0, 0, Yv (N (uv x)) (A (uv x)) (R (uv x)) (W (uv x)) Nt Nr At Ar We Wc Wtt Wrr, 0],
           ![0, 0, 0, Yv (N (uv x)) (A (uv x)) (R (uv x)) (W (uv x)) Nt Nr At Ar We Wc Wtt Wrr], ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a y := by
  simp only [nEx_val hN hA hR hW hW0 hW1 N0 A0 R0, nBx_val hN hA hR hW hW0 hW1 N0 A0 R0]
  exact J_num N0 A0 R0 s0 (W (uv x)) Nt Nr At Ar Rt Rr We Wc Wtt Wtr Wrr (cos (x 2)) a y

/-- 双対の発散 K は 0（Bianchi の式） -/
theorem K_table (a : Fin 3) (y : Fin 4) :
    Kf (fun m k => nEx N A R W x m a k / ex N A R x m) (fun m k => nBx N A R W x m a k / ex N A R x m) y = 0 := by
  simp only [nEx_val hN hA hR hW hW0 hW1 N0 A0 R0, nBx_val hN hA hR hW hW0 hW1 N0 A0 R0]
  exact K_num N0 A0 R0 s0 (W (uv x)) Nt Nr At Ar Rt Rr We Wc Wtt Wtr Wrr (cos (x 2)) a y

/-- 球対称の Yang–Mills の方程式：DF_a = 0（すべての色）⇔ Y = 0 -/
theorem DF_zero : (∀ a, DF N A R W x a = 0) ↔ Yv (N (uv x)) (A (uv x)) (R (uv x)) (W (uv x)) Nt Nr At Ar We Wc Wtt Wrr = 0 := by
  have k : ∀ a, DF N A R W x a = 0 ↔ ∀ y, Jf (fun m k => nEx N A R W x m a k / ex N A R x m) (fun m k => nBx N A R W x m a k / ex N A R x m) y = 0 := by
    intro a
    unfold DF
    rw [dirac_iff]
    exact and_iff_left fun y => K_table hN hA hR hW hW0 hW1 N0 A0 R0 s0 a y
  simp only [k, J_table hN hA hR hW hW0 hW1 N0 A0 R0 s0]
  constructor
  · intro h
    exact h 0 2
  · intro h a y
    rw [h]
    fin_cases a <;> fin_cases y <;> rfl

end Table

/-! ### Einstein の式を、本当の曲率で -/

/-- ⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†。F は重力の接続の曲率（実際の偏微分）を枠で見たもの -/
def EinQ (κ : ℝ) (N A R W : ℝ × ℝ → ℝ) (x : X4) : Prop :=
  ∀ d, dual (FE (fun a b k => FP (gU A R) (gV N R) (ga0 N A) (ga1 N A) x a b k / (ex N A R x a * ex N A R x b))
      (fun a b k => FQ (gU A R) (gV N R) (ga0 N A) (ga1 N A) x a b k / (ex N A R x a * ex N A R x b))) d
    = (-(Complex.I * κ / 4) * (eta d : ℝ)) • ∑ a, CFT.QEinstein.im (fun k => hE N R W a k (uv x)) (fun k => hB A R W a k (uv x)) * B d
        * dag (CFT.QEinstein.im (fun k => hE N R W a k (uv x)) (fun k => hB A R W a k (uv x)))

theorem einQ_iff {κ : ℝ} {N A R W : ℝ × ℝ → ℝ} {x : X4} {Nt Nr At Ar Rtt Rtr Rrr Nrt Nrr Att Atr : ℝ} (hN : D1 N (uv x) Nt Nr) (hA : D1 A (uv x) At Ar)
    (hRt : D1 (du R) (uv x) Rtt Rtr) (hRr : D1 (dv R) (uv x) Rtr Rrr) (hNr : D1 (dv N) (uv x) Nrt Nrr) (hAt : D1 (du A) (uv x) Att Atr)
    (N0 : N (uv x) ≠ 0) (A0 : A (uv x) ≠ 0) :
    EinQ κ N A R W x ↔ QEin κ (N (uv x)) (A (uv x)) (R (uv x)) (sin (x 2)) Nt Nr At Ar (du R (uv x)) (dv R (uv x)) Nrr Att Rtt Rtr Rrr
      (W (uv x)) (du W (uv x)) (dv W (uv x)) := by
  have g := gravity_table hN hA hRt hRr hNr hAt N0 A0
  have g1 : (fun a b k => FP (gU A R) (gV N R) (ga0 N A) (ga1 N A) x a b k / (ex N A R x a * ex N A R x b))
      = fT (N (uv x)) (A (uv x)) (R (uv x)) (sin (x 2)) (pT (gx0 (N (uv x)) (A (uv x)) At Nr (du R (uv x)) (dv R (uv x)) Rtr)
        (gx1 (N (uv x)) (A (uv x)) At Ar (du R (uv x)) (dv R (uv x)) Rrr) (gK (N (uv x)) (A (uv x)) (du R (uv x)) (dv R (uv x))) (sin (x 2))) :=
    funext fun a => funext fun b => funext fun k => congrArg (· / _) (g a b k).1
  have g2 : (fun a b k => FQ (gU A R) (gV N R) (ga0 N A) (ga1 N A) x a b k / (ex N A R x a * ex N A R x b))
      = fT (N (uv x)) (A (uv x)) (R (uv x)) (sin (x 2)) (qT (gy0 (N (uv x)) (A (uv x)) Nt Nr (du R (uv x)) (dv R (uv x)) Rtt)
        (gy1 (N (uv x)) (A (uv x)) At Nr (du R (uv x)) (dv R (uv x)) Rtr) (gD (N (uv x)) (A (uv x)) Nt Nr At Ar Nrr Att) (sin (x 2))) :=
    funext fun a => funext fun b => funext fun k => congrArg (· / _) (g a b k).2
  unfold EinQ QEin
  rw [g1, g2]
  exact Iff.rfl

/-! ### IX.0 の方程式の全体 -/

open CFT.DAlembert CFT.ReducedAction in
/-- IX.0：4 次元の Einstein–Yang–Mills の方程式の全成分（16 + 12）⇔ q ∈ S³ の接続から作った四元数の二つの式。
仮定：N = 1、開集合 U で C² 級、A, R > 0、p ∈ U、sin θ ≠ 0。κ = 2ℓ² -/
theorem fourDimEYM_quaternion {U : Set (ℝ × ℝ)} (hU : IsOpen U) (l : ℝ) {A R W : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p) {p : ℝ × ℝ} (hp : p ∈ U) :
    FourDimEYM l A R W p ↔ ∀ x : X4, uv x = p → sin (x 2) ≠ 0 →
      EinQ (2 * l ^ 2) (fun _ => 1) A R W x ∧ ∀ a, DF (fun _ => 1) A R W x a = 0 := by
  have c1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → D1 f p (du f p) (dv f p) := fun hf => D1.of_diff (diff_of_C2 hU hf hp)
  have c2 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → D1 (du f) p (du (du f) p) (du (dv f) p) := fun hf =>
    (D1.of_diff (diff_of_C1 hU (pE_C1 hU hf) hp)).congr rfl (dudv_symm hU hf hp).symm
  have c3 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → D1 (dv f) p (du (dv f) p) (dv (dv f) p) := fun hf =>
    D1.of_diff (diff_of_C1 hU (pC_C1 hU hf) hp)
  have n1 : D1 (fun _ : ℝ × ℝ => (1 : ℝ)) p 0 0 := D1.const 1 p
  have nz : dv (fun _ : ℝ × ℝ => (1 : ℝ)) = fun _ => 0 := funext fun q => (D1.const 1 q).2.2
  have n2 : D1 (dv fun _ : ℝ × ℝ => (1 : ℝ)) p 0 0 := by rw [nz]; exact D1.const 0 p
  have A0 := (hA0 p hp).ne'
  have R0 := (hR0 p hp).ne'
  have E : ∀ x : X4, uv x = p → sin (x 2) ≠ 0 →
      (EinQ (2 * l ^ 2) (fun _ => 1) A R W x ↔ ∀ i j, einSync A R p (x 2) i j = 2 * l ^ 2 * tymSync A R W p (x 2) i j) := by
    intro x hx hs
    subst hx
    rw [einQ_iff n1 (c1 hA) (c2 hR) (c3 hR) n2 (c2 hA) one_ne_zero A0, einSync_quaternion l A R W (uv x) (x 2) A0 R0 hs]
    exact Iff.rfl
  have aPv : aP A R W p = -(A p * R p) * Yv 1 (A p) (R p) (W p) 0 0 (du A p) (dv A p) (du W p) (dv W p) (du (du W) p) (dv (dv W) p) := by
    have h1 := ((c1 hA).mul (c2 hW)).2.1
    have h2 := ((c3 hW).mul ((c1 hA).inv A0)).2.2
    have h1' : pE (fun q => A q * pE W q) p = du A p * du W p + A p * du (du W) p := h1
    have h2' : pC (fun q => pC W q * (A q)⁻¹) p = dv (dv W) p * (A p)⁻¹ + dv W p * (-(A p ^ 2)⁻¹ * dv A p) := h2
    unfold aP
    rw [h1', h2']
    unfold Yv
    field_simp
    ring
  have Y : ∀ x : X4, uv x = p → sin (x 2) ≠ 0 → ((∀ a, DF (fun _ => 1) A R W x a = 0) ↔ aP A R W p = 0) := by
    intro x hx hs
    subst hx
    rw [DF_zero n1 (c1 hA) (c1 hR) (c1 hW) (c2 hW) (c3 hW) one_ne_zero A0 R0 hs, aPv, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (mul_ne_zero A0 R0))]
  have ym : ∀ θ φ, sin θ ≠ 0 → ∀ a ν, ymRes A R W p.1 p.2 θ φ a ν
      = (![![0, 0, -(sin θ * aP A R W p), 0], ![0, 0, 0, -(aP A R W p)], ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℝ) a ν := fun θ φ hs a ν =>
    ym_residual hU hA hW hp (fun q hq => (hA0 q hq).ne') (fun q hq => (hR0 q hq).ne') θ φ hs a ν
  constructor
  · intro H x hx hs
    obtain ⟨h1, h2⟩ := H (x 2) hs
    refine ⟨(E x hx hs).mpr h1, (Y x hx hs).mpr ?_⟩
    have h3 := h2 0 1 3
    rw [ym (x 2) 0 hs] at h3
    exact neg_eq_zero.mp h3
  · intro H θ hs
    let x : X4 := ![p.1, p.2, θ, 0]
    have hx : uv x = p := rfl
    obtain ⟨h1, h2⟩ := H x hx hs
    refine ⟨(E x hx hs).mp h1, fun φ a ν => ?_⟩
    have h0 := (Y x hx hs).mp h2
    rw [ym θ φ hs, h0]
    fin_cases a <;> fin_cases ν <;> simp

end CFT.QSphere
