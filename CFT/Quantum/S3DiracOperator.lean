/-
  鍵 K2（XV.20 の作用素）：S³ の上の Dirac 作用素 D_λ の構成。

    D_λψ(p) = −i Σ_a σ_a (X_aψ + (i/2)σ_aψ + iλτ_aψ)(p)（`dirac`）
  X_a は S³ の左不変な枠の実際の微分（`S3FrameCalculus`）、(i/2)σ_a はスピン接続（ω = −ε、`spin_term_act`・`SpinConnectionConvention`）、
  iλτ_a は左不変なゲージ場（λ = 0, 1 が真空、λ = 1/2 が帽子）。
  1. K_a = −(i/2)X_a は [K_a, K_b] = i Σ_c ε_abc K_c をみたし（`Kop_commutator`）、D_λ = 2σ·(K + λT) + 3/2（`dirac_eq_K`）。
  2. 成分の 1 階の作用素 N（2σ·K の成分、`nu0`・`nu1`）について N² + 2N = −ΣX_a²（`nu_sq0`・`nu_sq1`）。
     したがって (D₀ − ½)² = 4K² + 1。
-/
import CFT.Quantum.S3FrameCalculus
import CFT.Quantum.S3DiracMatrices

namespace CFT.S3Op -- S³ の上の Dirac 作用素（K2）

open Quaternion CFT.S3Dirac Matrix

/-- S³ の上の Dirac 作用素 D_λ（定義） -/
noncomputable def dirac (lam : ℂ) (ψ : S3 → V4) (p : S3) : V4 :=
  (-Complex.I) • ∑ a, sgm a *ᵥ (Xd a ψ p + (Complex.I / 2) • (sgm a *ᵥ ψ p) + (Complex.I * lam) • (tam a *ᵥ ψ p))

/-- 右移動の生成子 K_a = −(i/2)X_a（定義） -/
noncomputable def Kop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V] (a : Fin 3) (ψ : S3 → V)
    (p : S3) : V := (-(Complex.I / 2)) • Xd a ψ p

/-- 定理（中）：D_λ = 2σ·(K + λT) + 3/2、T_a = τ_a/2 -/
theorem dirac_eq_K (lam : ℂ) (ψ : S3 → V4) (p : S3) :
    dirac lam ψ p = (2 : ℂ) • ∑ a, sgm a *ᵥ (Kop a ψ p + lam • ((1 / 2 : ℂ) • (tam a *ᵥ ψ p)))
      + (3 / 2 : ℂ) • ψ p := dm_eq lam (fun a => Xd a ψ p) (ψ p)

/-- 成分をとる写像（定義） -/
noncomputable def prj (i : Fin 2 × Fin 2) : V4 →L[ℝ] ℂ := ContinuousLinearMap.proj i

/-- 補題（軽）：成分もなめらか -/
theorem Sm.comp4 {ψ : S3 → V4} (h : Sm ψ) (i : Fin 2 × Fin 2) : Sm fun p => ψ p i := h.clm (prj i)

/-- 補題（軽）：X_a は成分ごと -/
theorem Xd_comp4 {ψ : S3 → V4} (h : Sm ψ) (a : Fin 3) (p : S3) (i : Fin 2 × Fin 2) :
    Xd a ψ p i = Xd a (fun p => ψ p i) p := (Xd_clm h (prj i) a p).symm

/-- 補題（軽）：成分がなめらかなら、なめらか -/
theorem Sm.of4 {ψ : S3 → V4} (h : ∀ i, Sm fun p => ψ p i) : Sm ψ := by
  choose F hF hψ using h
  exact ⟨fun q i => F i q, contDiff_pi.mpr hF, fun p => funext fun i => hψ i p⟩

/-- 2σ·K の上の成分 (N(u, v))₀ = −i(X₃u + X₁v − iX₂v)（定義） -/
noncomputable def nu0 (u v : S3 → ℂ) (p : S3) : ℂ := -Complex.I * (Xd 2 u p + Xd 0 v p - Complex.I * Xd 1 v p)

/-- 2σ·K の下の成分 (N(u, v))₁ = −i(X₁u + iX₂u − X₃v)（定義） -/
noncomputable def nu1 (u v : S3 → ℂ) (p : S3) : ℂ := -Complex.I * (Xd 0 u p + Complex.I * Xd 1 u p - Xd 2 v p)

/-- 定理（中）：D_λψ の成分 (0,0) -/
theorem dirac00 (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (p : S3) :
    dirac lam ψ p (0, 0) = nu0 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p + lam * ψ p (0, 0)
      + 3 / 2 * ψ p (0, 0) := by
  refine (dm00 lam (fun a => Xd a ψ p) (ψ p)).trans ?_
  show -Complex.I * (Xd 2 ψ p (0, 0) + Xd 0 ψ p (1, 0) - Complex.I * Xd 1 ψ p (1, 0)) + _ + _ = _
  rw [Xd_comp4 h, Xd_comp4 h, Xd_comp4 h]
  rfl

/-- 定理（中）：D_λψ の成分 (0,1) -/
theorem dirac01 (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (p : S3) :
    dirac lam ψ p (0, 1) = nu0 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p
      + lam * (-ψ p (0, 1) + 2 * ψ p (1, 0)) + 3 / 2 * ψ p (0, 1) := by
  refine (dm01 lam (fun a => Xd a ψ p) (ψ p)).trans ?_
  show -Complex.I * (Xd 2 ψ p (0, 1) + Xd 0 ψ p (1, 1) - Complex.I * Xd 1 ψ p (1, 1)) + _ + _ = _
  rw [Xd_comp4 h, Xd_comp4 h, Xd_comp4 h]
  rfl

/-- 定理（中）：D_λψ の成分 (1,0) -/
theorem dirac10 (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (p : S3) :
    dirac lam ψ p (1, 0) = nu1 (fun p => ψ p (0, 0)) (fun p => ψ p (1, 0)) p
      + lam * (-ψ p (1, 0) + 2 * ψ p (0, 1)) + 3 / 2 * ψ p (1, 0) := by
  refine (dm10 lam (fun a => Xd a ψ p) (ψ p)).trans ?_
  show -Complex.I * (Xd 0 ψ p (0, 0) + Complex.I * Xd 1 ψ p (0, 0) - Xd 2 ψ p (1, 0)) + _ + _ = _
  rw [Xd_comp4 h, Xd_comp4 h, Xd_comp4 h]
  rfl

/-- 定理（中）：D_λψ の成分 (1,1) -/
theorem dirac11 (lam : ℂ) {ψ : S3 → V4} (h : Sm ψ) (p : S3) :
    dirac lam ψ p (1, 1) = nu1 (fun p => ψ p (0, 1)) (fun p => ψ p (1, 1)) p + lam * ψ p (1, 1)
      + 3 / 2 * ψ p (1, 1) := by
  refine (dm11 lam (fun a => Xd a ψ p) (ψ p)).trans ?_
  show -Complex.I * (Xd 0 ψ p (0, 1) + Complex.I * Xd 1 ψ p (0, 1) - Xd 2 ψ p (1, 1)) + _ + _ = _
  rw [Xd_comp4 h, Xd_comp4 h, Xd_comp4 h]
  rfl

/-! ### 交換関係 -/

/-- 補題（中）：[X₁, X₂] = −2X₃（番号は 0, 1, 2） -/
theorem comm01 {f : S3 → ℂ} (h : Sm f) (p : S3) : Xd 0 (Xd 1 f) p - Xd 1 (Xd 0 f) p = -2 * Xd 2 f p := by
  rw [Xd_commutator h 0 1 p, Fin.sum_univ_three]
  show (-(2 * (0 : ℝ))) • Xd 0 f p + (-(2 * (0 : ℝ))) • Xd 1 f p + (-(2 * (1 : ℝ))) • Xd 2 f p = _
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  ring1

/-- 補題（中）：[X₂, X₃] = −2X₁ -/
theorem comm12 {f : S3 → ℂ} (h : Sm f) (p : S3) : Xd 1 (Xd 2 f) p - Xd 2 (Xd 1 f) p = -2 * Xd 0 f p := by
  rw [Xd_commutator h 1 2 p, Fin.sum_univ_three]
  show (-(2 * (1 : ℝ))) • Xd 0 f p + (-(2 * (0 : ℝ))) • Xd 1 f p + (-(2 * (0 : ℝ))) • Xd 2 f p = _
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  ring1

/-- 補題（中）：[X₃, X₁] = −2X₂ -/
theorem comm20 {f : S3 → ℂ} (h : Sm f) (p : S3) : Xd 2 (Xd 0 f) p - Xd 0 (Xd 2 f) p = -2 * Xd 1 f p := by
  rw [Xd_commutator h 2 0 p, Fin.sum_univ_three]
  show (-(2 * (0 : ℝ))) • Xd 0 f p + (-(2 * (1 : ℝ))) • Xd 1 f p + (-(2 * (0 : ℝ))) • Xd 2 f p = _
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  ring1

/-- 定理（中）：[K_a, K_b] = i Σ_c ε_abc K_c（スピン・アイソスピンと同じ向きの SU(2) の交換関係） -/
theorem Kop_commutator {f : S3 → ℂ} (h : Sm f) (a b : Fin 3) (p : S3) :
    Kop a (Kop b f) p - Kop b (Kop a f) p = Complex.I * ∑ c, ((eps a b c : ℝ) : ℂ) * Kop c f p := by
  have k : ∀ c d, Kop c (Kop d f) p = (-(Complex.I / 2)) * ((-(Complex.I / 2)) * Xd c (Xd d f) p) := by
    intro c d
    show (-(Complex.I / 2)) * Xd c (fun p => (-(Complex.I / 2)) * Xd d f p) p = _
    rw [Xd_cmul _ (h.xd d)]
  have t := Xd_commutator h a b p
  simp only [Fin.sum_univ_three, Complex.real_smul] at t
  push_cast at t
  rw [k a b, k b a, Fin.sum_univ_three]
  show _ = Complex.I * (((eps a b 0 : ℝ) : ℂ) * ((-(Complex.I / 2)) * Xd 0 f p)
    + ((eps a b 1 : ℝ) : ℂ) * ((-(Complex.I / 2)) * Xd 1 f p) + ((eps a b 2 : ℝ) : ℂ) * ((-(Complex.I / 2)) * Xd 2 f p))
  linear_combination (Complex.I ^ 2 / 4) * t

/-! ### N の性質 -/

/-- 補題（軽）：N の成分はなめらか -/
theorem nu0_sm {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) : Sm (nu0 u v) := by
  have h := Sm.cmul (-Complex.I) (((hu.xd 2).add (hv.xd 0)).add (Sm.cmul (-Complex.I) (hv.xd 1)))
  have e1 : nu0 u v = fun p => -Complex.I * (Xd 2 u p + Xd 0 v p + -Complex.I * Xd 1 v p) := by
    funext p
    unfold nu0
    ring1
  rw [e1]
  exact h

/-- 補題（軽）：N の成分はなめらか -/
theorem nu1_sm {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) : Sm (nu1 u v) := by
  have h := Sm.cmul (-Complex.I) (((hu.xd 0).add (Sm.cmul Complex.I (hu.xd 1))).add (Sm.cmul (-1) (hv.xd 2)))
  have e1 : nu1 u v = fun p => -Complex.I * (Xd 0 u p + Complex.I * Xd 1 u p + -1 * Xd 2 v p) := by
    funext p
    unfold nu1
    ring1
  rw [e1]
  exact h

/-- 補題（中）：X_a(N(u, v))₀ -/
theorem Xd_nu0 {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) (a : Fin 3) (p : S3) :
    Xd a (nu0 u v) p = -Complex.I * (Xd a (Xd 2 u) p + Xd a (Xd 0 v) p - Complex.I * Xd a (Xd 1 v) p) := by
  have e1 : nu0 u v = fun p => -Complex.I * ((Xd 2 u p + Xd 0 v p) + -Complex.I * Xd 1 v p) := by
    funext p
    unfold nu0
    ring1
  rw [e1, Xd_cmul _ (((hu.xd 2).add (hv.xd 0)).add (Sm.cmul (-Complex.I) (hv.xd 1))),
    Xd_add ((hu.xd 2).add (hv.xd 0)) (Sm.cmul (-Complex.I) (hv.xd 1)), Xd_add (hu.xd 2) (hv.xd 0),
    Xd_cmul _ (hv.xd 1)]
  ring1

/-- 補題（中）：X_a(N(u, v))₁ -/
theorem Xd_nu1 {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) (a : Fin 3) (p : S3) :
    Xd a (nu1 u v) p = -Complex.I * (Xd a (Xd 0 u) p + Complex.I * Xd a (Xd 1 u) p - Xd a (Xd 2 v) p) := by
  have e1 : nu1 u v = fun p => -Complex.I * ((Xd 0 u p + Complex.I * Xd 1 u p) + -1 * Xd 2 v p) := by
    funext p
    unfold nu1
    ring1
  rw [e1, Xd_cmul _ (((hu.xd 0).add (Sm.cmul Complex.I (hu.xd 1))).add (Sm.cmul (-1) (hv.xd 2))),
    Xd_add ((hu.xd 0).add (Sm.cmul Complex.I (hu.xd 1))) (Sm.cmul (-1) (hv.xd 2)),
    Xd_add (hu.xd 0) (Sm.cmul Complex.I (hu.xd 1)), Xd_cmul _ (hu.xd 1), Xd_cmul _ (hv.xd 2)]
  ring1

/-- 定理（重）：N² + 2N = −ΣX_a²（上の成分） -/
theorem nu_sq0 {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) (p : S3) :
    nu0 (nu0 u v) (nu1 u v) p + 2 * nu0 u v p = -lap u p := by
  show -Complex.I * (Xd 2 (nu0 u v) p + Xd 0 (nu1 u v) p - Complex.I * Xd 1 (nu1 u v) p)
    + 2 * (-Complex.I * (Xd 2 u p + Xd 0 v p - Complex.I * Xd 1 v p)) = -∑ a, Xd a (Xd a u) p
  rw [Xd_nu0 hu hv, Xd_nu1 hu hv, Xd_nu1 hu hv, Fin.sum_univ_three]
  have a1 := comm01 hu p
  have b1 := comm20 hv p
  have b2 := comm12 hv p
  linear_combination (-Complex.I) * a1 + (-1) * b1 + (-Complex.I) * b2 + (-Complex.I^2*Xd 1 (Xd 1 u) p + Complex.I*Xd 0 (Xd 1 u) p - Complex.I*Xd 1 (Xd 0 u) p + Complex.I*Xd 1 (Xd 2 v) p - Complex.I*Xd 2 (Xd 1 v) p + Xd 0 (Xd 0 u) p + Xd 1 (Xd 1 u) p + Xd 2 (Xd 2 u) p - Xd 0 (Xd 2 v) p + 2*Xd 1 v p + Xd 2 (Xd 0 v) p) * Complex.I_sq

/-- 定理（重）：N² + 2N = −ΣX_a²（下の成分） -/
theorem nu_sq1 {u v : S3 → ℂ} (hu : Sm u) (hv : Sm v) (p : S3) :
    nu1 (nu0 u v) (nu1 u v) p + 2 * nu1 u v p = -lap v p := by
  show -Complex.I * (Xd 0 (nu0 u v) p + Complex.I * Xd 1 (nu0 u v) p - Xd 2 (nu1 u v) p)
    + 2 * (-Complex.I * (Xd 0 u p + Complex.I * Xd 1 u p - Xd 2 v p)) = -∑ a, Xd a (Xd a v) p
  rw [Xd_nu0 hu hv, Xd_nu0 hu hv, Xd_nu1 hu hv, Fin.sum_univ_three]
  have a1 := comm20 hu p
  have a2 := comm12 hu p
  have b1 := comm01 hv p
  linear_combination (1) * a1 + (-Complex.I) * a2 + (Complex.I) * b1 + (-Complex.I^2*Xd 1 (Xd 1 v) p + Complex.I*Xd 1 (Xd 2 u) p - Complex.I*Xd 2 (Xd 1 u) p - Complex.I*Xd 0 (Xd 1 v) p + Complex.I*Xd 1 (Xd 0 v) p + Xd 0 (Xd 2 u) p - 2*Xd 1 u p - Xd 2 (Xd 0 u) p + Xd 0 (Xd 0 v) p + Xd 1 (Xd 1 v) p + Xd 2 (Xd 2 v) p) * Complex.I_sq

/-- 補題（中）：N₀ の線形性 -/
theorem nu0_lin {u v u' v' : S3 → ℂ} (hu : Sm u) (hv : Sm v) (hu' : Sm u') (hv' : Sm v') (x y : ℂ) (p : S3) :
    nu0 (fun p => x * u p + y * u' p) (fun p => x * v p + y * v' p) p = x * nu0 u v p + y * nu0 u' v' p := by
  unfold nu0
  rw [Xd_add (Sm.cmul x hu) (Sm.cmul y hu'), Xd_add (Sm.cmul x hv) (Sm.cmul y hv'),
    Xd_add (Sm.cmul x hv) (Sm.cmul y hv'), Xd_cmul x hu, Xd_cmul y hu', Xd_cmul x hv, Xd_cmul y hv', Xd_cmul x hv,
    Xd_cmul y hv']
  ring1

/-- 補題（中）：N₁ の線形性 -/
theorem nu1_lin {u v u' v' : S3 → ℂ} (hu : Sm u) (hv : Sm v) (hu' : Sm u') (hv' : Sm v') (x y : ℂ) (p : S3) :
    nu1 (fun p => x * u p + y * u' p) (fun p => x * v p + y * v' p) p = x * nu1 u v p + y * nu1 u' v' p := by
  unfold nu1
  rw [Xd_add (Sm.cmul x hu) (Sm.cmul y hu'), Xd_add (Sm.cmul x hu) (Sm.cmul y hu'),
    Xd_add (Sm.cmul x hv) (Sm.cmul y hv'), Xd_cmul x hu, Xd_cmul y hu', Xd_cmul x hu, Xd_cmul y hu', Xd_cmul x hv,
    Xd_cmul y hv']
  ring1

/-! ### 定数の断面の上 -/

/-- 計算（軽）：一重項の成分 (0, 0) -/
theorem sing00 : CFT.AlphaV.singlet (0, 0) = 0 := by
  show (if ((0 : Fin 2), (0 : Fin 2)) = (0, 1) then (1 : ℂ) else if ((0 : Fin 2), (0 : Fin 2)) = (1, 0) then -1 else 0) = 0
  rw [if_neg (by decide), if_neg (by decide)]

/-- 計算（軽）：一重項の成分 (0, 1) -/
theorem sing01 : CFT.AlphaV.singlet (0, 1) = 1 := by
  show (if ((0 : Fin 2), (1 : Fin 2)) = (0, 1) then (1 : ℂ) else if ((0 : Fin 2), (1 : Fin 2)) = (1, 0) then -1 else 0) = 1
  rw [if_pos rfl]

/-- 計算（軽）：一重項の成分 (1, 0) -/
theorem sing10 : CFT.AlphaV.singlet (1, 0) = -1 := by
  show (if ((1 : Fin 2), (0 : Fin 2)) = (0, 1) then (1 : ℂ) else if ((1 : Fin 2), (0 : Fin 2)) = (1, 0) then -1 else 0) = -1
  rw [if_neg (by decide), if_pos rfl]

/-- 計算（軽）：一重項の成分 (1, 1) -/
theorem sing11 : CFT.AlphaV.singlet (1, 1) = 0 := by
  show (if ((1 : Fin 2), (1 : Fin 2)) = (0, 1) then (1 : ℂ) else if ((1 : Fin 2), (1 : Fin 2)) = (1, 0) then -1 else 0) = 0
  rw [if_neg (by decide), if_neg (by decide)]

/-- 定理（中）：左不変な一重項（ヘッジホッグ、K = 0）は固有値 3/2 − 3λ の固有関数 -/
theorem dirac_singlet (lam c : ℂ) (p : S3) :
    dirac lam (fun _ => c • CFT.AlphaV.singlet) p = (3 / 2 - 3 * lam) • (c • CFT.AlphaV.singlet) := by
  have hs : Sm fun _ : S3 => c • CFT.AlphaV.singlet := Sm.const _
  have z : ∀ (a : Fin 3) (z : ℂ), Xd a (fun _ : S3 => z) p = 0 := fun a z => Xd_const z a p
  have s00 : (c • CFT.AlphaV.singlet) (0, 0) = 0 := by
    rw [Pi.smul_apply, sing00, smul_zero]
  have s01 : (c • CFT.AlphaV.singlet) (0, 1) = c := by
    rw [Pi.smul_apply, sing01, smul_eq_mul, mul_one]
  have s10 : (c • CFT.AlphaV.singlet) (1, 0) = -c := by
    rw [Pi.smul_apply, sing10, smul_eq_mul, mul_neg, mul_one]
  have s11 : (c • CFT.AlphaV.singlet) (1, 1) = 0 := by
    rw [Pi.smul_apply, sing11, smul_zero]
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dirac00 lam hs, Pi.smul_apply (3 / 2 - 3 * lam), s00, s10]
    unfold nu0
    rw [z, z, z, smul_eq_mul]
    ring1
  · rw [dirac01 lam hs, Pi.smul_apply (3 / 2 - 3 * lam), s01, s10, s11]
    unfold nu0
    rw [z, z, z, smul_eq_mul]
    ring1
  · rw [dirac10 lam hs, Pi.smul_apply (3 / 2 - 3 * lam), s01, s10, s00]
    unfold nu1
    rw [z, z, z, smul_eq_mul]
    ring1
  · rw [dirac11 lam hs, Pi.smul_apply (3 / 2 - 3 * lam), s01, s11]
    unfold nu1
    rw [z, z, z, smul_eq_mul]
    ring1

end CFT.S3Op
