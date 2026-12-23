/-
  鍵 K2（X.12）：曲がった断面の上の Dirac–湯川系を、スピンとアイソスピンの一重項の上で縮約する。

  断面 dρ² + r(ρ)²dΩ² を共形平坦な座標 x ∈ ℝ³∖{0} で書く：ρ = P(|x|)、dP/ds = r/s なら
    dρ² + r²dΩ² = F²Σdx_i²、 F(x) = r(ρ)/|x|。
  場は 2×2 行列 ψ（左の添字がスピン、右の添字がアイソスピン）。
    枠の Dirac 作用素（`FrameDirac.dirac`、スピン接続は枠から計算したもの）
    ゲージ場（ヘッジホッグ）A_a = −(i/2)((1 − W)/|x|) Σ_bk ε_abk x̂_b τ_k、アイソスピンへの作用は ψ ↦ ψ A_aᵀ
    D_Aψ = Dψ + Σ_a σ_a F⁻¹ψA_aᵀ、 Higgs Φ = m(ρ) x̂·τ
    エネルギー H(u, v) = (Φu − iD_Av, −iD_Au − Φv)（静的な 4 次元の Dirac–湯川系 i∂_tΨ = HΨ、時間の計量 −dt²）
  1. D_A(f ε) = [f′ + ((r′ − W)/r) f] (x̂·σ)ε（`twist_dirac_singlet`、ε = iσ₂）。
     スピン接続の分は (r′ − 1)/r、ゲージ場の分は (1 − W)/r。W = r′ のとき打ち消し合う（ねじれ）。
     共形共変性の一般の定理は使わず、`FrameDirac.dirac_rescale` から直接出す。
  2. H(fε, gε) = 0 ⇔ f′ + ((r′ − W)/r) f = −img、g′ + ((r′ − W)/r) g = imf（`yukawa_zero_iff`）。
  微分はすべて実際の微分。x = 0（極）は除く。
-/
import CFT.Quantum.SpinConnectionPullback
import CFT.Unification.BridgeTwistDirac

namespace CFT.TwistDirac -- 一重項への縮約

open CFT.FrameDirac CFT.BridgeTwist
open CFT.AlphaI_AW (σ)

/-- 2×2 行列の空間（左がスピン、右がアイソスピン。ノルムは成分の最大値） -/
abbrev V2 := Fin 2 → Fin 2 → ℂ

/-- スピンへの作用 M ↦ σ_a M（定義） -/
noncomputable def gL (a : Fin 3) : V2 →ₗ[ℝ] V2 where
  toFun M := fun i j => pauliL a (fun k => M k j) i
  map_add' M N := by
    funext i j
    exact congrFun (map_add (pauliL a) (fun k => M k j) (fun k => N k j)) i
  map_smul' c M := by
    funext i j
    exact congrFun (map_smul (pauliL a) c (fun k => M k j)) i

/-- 補題（軽）：gL は行列の積 -/
theorem gL_eq (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) : gL a M = (σ a * M : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- 補題（軽）：gL は複素線形 -/
theorem gL_smul (a : Fin 3) (c : ℂ) (M : V2) : gL a (c • M) = c • gL a M :=
  Matrix.mul_smul (σ a) c M

/-- 補題（中）：Clifford の関係 -/
theorem gL_clifford (a b : Fin 3) (M : V2) : gL a (gL b M) + gL b (gL a M) = (2 * dl a b) • M := by
  funext i j
  exact congrFun (pauli_clifford a b fun k => M k j) i

/-! ### 1. 動径の関数の微分 -/

/-- |x|（定義） -/
noncomputable def nr (y : Fin 3 → ℝ) : ℝ := √(rr y)

/-- 補題（中）：動径の関数 h(P(|x|)) の偏微分は (x_a/|x|) P′ h′。仮定：|x| > 0、P と h はその点で微分可能 -/
theorem radial_partial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : ℝ → G} {P : ℝ → ℝ} {c : G} {d : ℝ}
    {x : Fin 3 → ℝ} (hs : 0 < nr x) (hP : HasDerivAt P d (nr x)) (hh : HasDerivAt h c (P (nr x))) :
    DifferentiableAt ℝ (fun y => h (P (nr y))) x ∧
    ∀ a, fderiv ℝ (fun y => h (P (nr y))) x (Pi.single a 1) = (x a / nr x) • d • c := by
  have h0 : rr x ≠ 0 := (Real.sqrt_pos.mp hs).ne'
  have hn : HasFDerivAt nr ((1 / (2 * √(rr x))) • fderiv ℝ rr x) x :=
    (Real.hasDerivAt_sqrt h0).comp_hasFDerivAt x (rr_diff x).hasFDerivAt
  have hc : HasDerivAt (fun s => h (P s)) (d • c) (nr x) := hh.scomp (nr x) hP
  have H : HasFDerivAt (fun y => h (P (nr y)))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (d • c)).comp ((1 / (2 * √(rr x))) • fderiv ℝ rr x)) x :=
    hc.hasFDerivAt.comp x hn
  refine ⟨H.differentiableAt, fun a => ?_⟩
  rw [H.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, rr_partial, smul_eq_mul]
  congr 1
  show 1 / (2 * √(rr x)) * (2 * x a) = x a / √(rr x)
  have hq : √(rr x) ≠ 0 := hs.ne'
  field_simp

/-! ### 2. 断面と場 -/

/-- 共形因子 F(x) = r(P(|x|))/|x|（定義） -/
noncomputable def cf (r P : ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ := r (P (nr y)) / nr y

/-- ヘッジホッグの場 A_a = −(i/2)((1 − W)/|x|) Σ_bk ε_abk x̂_b τ_k（定義、成分で） -/
noncomputable def hedge (w : ℝ) (x : Fin 3 → ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ)) • (((x 1 / nr x : ℝ) : ℂ) • s3 - ((x 2 / nr x : ℝ) : ℂ) • s2),
    ((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ)) • (((x 2 / nr x : ℝ) : ℂ) • s1 - ((x 0 / nr x : ℝ) : ℂ) • s3),
    ((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ)) • (((x 0 / nr x : ℝ) : ℂ) • s2 - ((x 1 / nr x : ℝ) : ℂ) • s1)]

/-- アイソスピンへの右からの作用 M ↦ M Aᵀ（定義） -/
def isoR (A : Matrix (Fin 2) (Fin 2) ℂ) (M : V2) : V2 := ((M : Matrix (Fin 2) (Fin 2) ℂ) * A.transpose : Matrix (Fin 2) (Fin 2) ℂ)

/-- x̂·σ（定義） -/
noncomputable def xh (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x)

/-- 一重項に x̂·σ を掛けたもの (x̂·σ)ε（定義） -/
noncomputable def xe (x : Fin 3 → ℝ) : V2 := (xh x * eps : Matrix (Fin 2) (Fin 2) ℂ)

/-- ゲージ場つきの Dirac 作用素 D_Aψ = Dψ + Σ_a σ_a F⁻¹ψA_aᵀ（定義） -/
noncomputable def DA (r P W : ℝ → ℝ) (ψ : (Fin 3 → ℝ) → V2) (x : Fin 3 → ℝ) : V2 :=
  dirac (fr (cf r P)) (cofr (cf r P)) gL ψ x
    + ∑ a, gL a ((cf r P x)⁻¹ • isoR (hedge (W (P (nr x))) x a) (ψ x))

/-- 補題（中）：Σ_a x̂_a σ_a ε = (x̂·σ)ε -/
theorem sum_xhat (x : Fin 3 → ℝ) : ∑ a, (x a / nr x) • gL a eps = xe x := by
  rw [Fin.sum_univ_three]
  unfold xe xh xs
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  rfl

/-- 計算（重）：ゲージ場の分 Σ_a σ_a (cε)A_aᵀ = c((1 − w)/|x|)(x̂·σ)ε -/
theorem hedge_singlet (w : ℝ) (x : Fin 3 → ℝ) (c : ℂ) :
    ∑ a, gL a (isoR (hedge w x a) (c • eps)) = (c * (((1 - w) / nr x : ℝ) : ℂ)) • xe x := by
  have g := gauge_singlet (x 0 / nr x) (x 1 / nr x) (x 2 / nr x)
  rw [Fin.sum_univ_three]
  show (s1 * ((c • eps) * (((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ))
          • (((x 1 / nr x : ℝ) : ℂ) • s3 - ((x 2 / nr x : ℝ) : ℂ) • s2)).transpose)
      + s2 * ((c • eps) * (((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ))
          • (((x 2 / nr x : ℝ) : ℂ) • s1 - ((x 0 / nr x : ℝ) : ℂ) • s3)).transpose)
      + s3 * ((c • eps) * (((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ))
          • (((x 0 / nr x : ℝ) : ℂ) • s2 - ((x 1 / nr x : ℝ) : ℂ) • s1)).transpose) : Matrix (Fin 2) (Fin 2) ℂ)
    = (c * (((1 - w) / nr x : ℝ) : ℂ)) • (xs (x 0 / nr x) (x 1 / nr x) (x 2 / nr x) * eps)
  rw [← g]
  simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc]
  module

/-- 補題（中）：平らな枠の Dirac 作用素は Σ_a γ_a ∂_a -/
theorem dirac_flat (χ : (Fin 3 → ℝ) → V2) (x : Fin 3 → ℝ) :
    dirac (fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
      (fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c) gL χ x
      = ∑ a, gL a (fderiv ℝ χ x (Pi.single a 1)) := by
  have z : ∀ a b k : Fin 3, conn (fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
      (fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c) a b k x = 0 := by
    intro a b k
    unfold conn strc bracket
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, sub_zero, map_zero]
    ring1
  unfold dirac
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [z, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero]

/-- 定理（重）：断面 dρ² + r²dΩ² とヘッジホッグの場 W の上で D_A(fε) = [f′ + ((r′ − W)/r) f](x̂·σ)ε。
    仮定：|x| > 0、r(ρ) ≠ 0、dP/ds = r/s（ρ は断面の固有の長さ）、r と f は ρ で微分可能 -/
theorem twist_dirac_singlet {r P W : ℝ → ℝ} {f : ℝ → ℂ} {x : Fin 3 → ℝ} {r1 : ℝ} {f1 : ℂ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hf : HasDerivAt f f1 (P (nr x))) :
    DA r P W (fun y => f (P (nr y)) • eps) x
      = (f1 + (((r1 - W (P (nr x))) / r (P (nr x)) : ℝ) : ℂ) * f (P (nr x))) • xe x := by
  have hs0 := hs.ne'
  have hF0 : cf r P x ≠ 0 := div_ne_zero hr0 hs0
  -- 1/F = |x|/r の偏微分
  have q : HasDerivAt (fun s : ℝ => s * (r (P s))⁻¹) ((1 - r1) / r (P (nr x))) (nr x) := by
    have k := (hasDerivAt_id' (nr x)).mul ((hr.comp (nr x) hP).inv hr0)
    refine k.congr_deriv ?_
    show 1 * (r (P (nr x)))⁻¹ + nr x * (-(r1 * (r (P (nr x)) / nr x)) / r (P (nr x)) ^ 2) = (1 - r1) / r (P (nr x))
    field_simp
    ring1
  have eF : (fun y => (cf r P y)⁻¹) = fun y => (fun s : ℝ => s * (r (P s))⁻¹) (id (nr y)) := by
    funext y
    show (r (P (nr y)) / nr y)⁻¹ = nr y * (r (P (nr y)))⁻¹
    rw [inv_div, div_eq_mul_inv]
  obtain ⟨dF, pF⟩ := radial_partial (h := fun s : ℝ => s * (r (P s))⁻¹) (P := id) (x := x) hs (hasDerivAt_id (nr x)) q
  rw [← eF] at dF pF
  -- ψ の偏微分
  have hψ : HasDerivAt (fun ρ => f ρ • (eps : V2)) (f1 • (eps : V2)) (P (nr x)) := hf.smul_const (eps : V2)
  obtain ⟨-, pψ⟩ := radial_partial (h := fun ρ => f ρ • (eps : V2)) (x := x) hs hP hψ
  have k := dirac_rescale (e := fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
    (θ := fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c)
    (γ := gL) (Ω := cf r P) (x := x) gL_clifford (fun k a => by
      show (Pi.single a (1 : ℝ) : Fin 3 → ℝ) k = dl k a
      rw [Pi.single_apply]
      rfl) (fun a => differentiableAt_const _) dF hF0 (fun y => f (P (nr y)) • (eps : V2))
  have k' : dirac (fr (cf r P)) (cofr (cf r P)) gL (fun y => f (P (nr y)) • (eps : V2)) x = _ := k
  have t1 : ∑ a, gL a (fderiv ℝ (fun y => f (P (nr y)) • (eps : V2)) x (Pi.single a 1))
      = (((r (P (nr x)) / nr x : ℝ) : ℂ) * f1) • xe x := by
    rw [← sum_xhat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pψ a, map_smul, map_smul, gL_smul, ← Complex.coe_smul (r (P (nr x)) / nr x), smul_smul, smul_comm]
  have t2 : ∑ k, fderiv ℝ (fun y => (cf r P y)⁻¹) x (Pi.single k 1) • gL k (f (P (nr x)) • (eps : V2))
      = ((((1 - r1) / r (P (nr x)) : ℝ) : ℂ) * f (P (nr x))) • xe x := by
    rw [← sum_xhat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pF a, gL_smul, one_smul, smul_eq_mul, mul_smul, ← Complex.coe_smul ((1 - r1) / r (P (nr x))), smul_smul, smul_comm]
  have t3 : ∑ a, gL a ((cf r P x)⁻¹ • isoR (hedge (W (P (nr x))) x a) (f (P (nr x)) • (eps : V2)))
      = (cf r P x)⁻¹ • ((f (P (nr x)) * (((1 - W (P (nr x))) / nr x : ℝ) : ℂ)) • xe x) := by
    rw [← hedge_singlet, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  unfold DA
  rw [k', dirac_flat, t1, t2, t3, Fintype.card_fin, ← Complex.coe_smul (cf r P x)⁻¹, ← Complex.coe_smul (cf r P x)⁻¹,
    ← Complex.coe_smul ((((3 : ℕ) : ℝ) - 1) / 2), smul_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  have hrC : ((r (P (nr x)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hsC : ((nr x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  unfold cf
  push_cast
  field_simp
  ring1

/-! ### 3. 湯川結合とゼロモードの方程式 -/

/-- 静的な Dirac–湯川系のエネルギー H(u, v) = (Φu − iD_Av, −iD_Au − Φv)、Φ = m x̂·τ（定義） -/
noncomputable def Hop (r P W m : ℝ → ℝ) (u v : (Fin 3 → ℝ) → V2) (x : Fin 3 → ℝ) : V2 × V2 :=
  (((m (P (nr x)) : ℝ) : ℂ) • isoR (xh x) (u x) - Complex.I • DA r P W v x,
    -(Complex.I • DA r P W u x) - ((m (P (nr x)) : ℝ) : ℂ) • isoR (xh x) (v x))

/-- 補題（中）：Higgs の一重項への作用 (cε)(x̂·τ)ᵀ = −c(x̂·σ)ε -/
theorem higgs_singlet (x : Fin 3 → ℝ) (c : ℂ) : isoR (xh x) (c • eps) = (-c) • xe x := by
  show ((c • eps) * (xh x).transpose : Matrix (Fin 2) (Fin 2) ℂ) = (-c) • (xh x * eps)
  unfold xh
  rw [Matrix.smul_mul, eps_xsT, smul_neg, neg_smul]

/-- 補題（中）：(x̂·σ)ε ≠ 0。仮定：|x| > 0 -/
theorem xe_ne_zero {x : Fin 3 → ℝ} (hs : 0 < nr x) : xe x ≠ 0 := by
  intro h
  have h1 : xh x * eps = (0 : Matrix (Fin 2) (Fin 2) ℂ) := h
  have h2 : xh x * (xh x * eps) = (((x 0 / nr x) ^ 2 + (x 1 / nr x) ^ 2 + (x 2 / nr x) ^ 2 : ℝ) : ℂ) • eps := by
    rw [← Matrix.mul_assoc]
    unfold xh
    rw [xs_sq, Matrix.smul_mul, Matrix.one_mul]
  have h3 : (x 0 / nr x) ^ 2 + (x 1 / nr x) ^ 2 + (x 2 / nr x) ^ 2 = 1 := by
    have hq : nr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (rr_nonneg x)
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hq, div_self (pow_ne_zero 2 hs.ne')]
  rw [h1, Matrix.mul_zero, h3, Complex.ofReal_one, one_smul] at h2
  have h4 : (0 : ℂ) = 1 := congrFun (congrFun h2 0) 1
  exact zero_ne_one h4

/-- 定理（重）：静的なゼロエネルギーの方程式 H(fε, gε) = 0 は
    f′ + ((r′ − W)/r) f = −img、g′ + ((r′ − W)/r) g = imf と同値。仮定は `twist_dirac_singlet` と同じ -/
theorem yukawa_zero_iff {r P W m : ℝ → ℝ} {f g : ℝ → ℂ} {x : Fin 3 → ℝ} {r1 : ℝ} {f1 g1 : ℂ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x)))
    (hf : HasDerivAt f f1 (P (nr x))) (hg : HasDerivAt g g1 (P (nr x))) :
    Hop r P W m (fun y => f (P (nr y)) • eps) (fun y => g (P (nr y)) • eps) x = 0 ↔
      f1 + (((r1 - W (P (nr x))) / r (P (nr x)) : ℝ) : ℂ) * f (P (nr x))
          = -(Complex.I * ((m (P (nr x)) : ℝ) : ℂ) * g (P (nr x))) ∧
        g1 + (((r1 - W (P (nr x))) / r (P (nr x)) : ℝ) : ℂ) * g (P (nr x))
          = Complex.I * ((m (P (nr x)) : ℝ) : ℂ) * f (P (nr x)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hx := xe_ne_zero hs
  unfold Hop
  rw [twist_dirac_singlet hs hr0 hP hr hf, twist_dirac_singlet hs hr0 hP hr hg, Prod.mk_eq_zero, higgs_singlet, higgs_singlet,
    smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul, ← neg_smul, ← sub_smul, smul_eq_zero, smul_eq_zero,
    or_iff_left hx, or_iff_left hx]
  generalize (((r1 - W (P (nr x))) / r (P (nr x)) : ℝ) : ℂ) = κ
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination Complex.I * h2 + (f1 + κ * f (P (nr x))) * hI,
      by linear_combination Complex.I * h1 + (g1 + κ * g (P (nr x))) * hI⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination (-Complex.I) * h2 - ((m (P (nr x)) : ℝ) : ℂ) * f (P (nr x)) * hI,
      by linear_combination (-Complex.I) * h1 + ((m (P (nr x)) : ℝ) : ℂ) * g (P (nr x)) * hI⟩

end CFT.TwistDirac
