/-
  鍵 K2（VII.8-C、4/6）：楕円体の Levi-Civita 接続・Riemann テンソル・スカラー曲率（Gauss 方程式を計算で示す）。

  接ベクトル場 X, Y について ∇_X Y = P(DY(X))（外の微分を接空間に射影したもの、`covT`）。
  Riemann テンソルは接続の交換子 R(X, Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_{[X,Y]}Z（`riem`、微分はすべて `fderiv`）。
  示すこと：
  1. ∇ は捩れがなく（`covT_torsion`）、計量を保つ（`covT_metric`）。したがって Levi-Civita 接続。
  2. Gauss 方程式 R(X, Y)Z = ⟨WY, Z⟩WX − ⟨WX, Z⟩WY（`gauss_equation`）。外の空間が平らなこと（2 階の微分の対称性）だけを使う。
  3. スカラー曲率 R = Σ_ij⟨R(t_i, t_j)t_j, t_i⟩（`scal`）は H² − tr W²（`scal_eq`）。
  4. 接空間に W の固有ベクトルの正規直交基底があり、主曲率 κ_a は正（`exists_principal_frame`）。
     R = Σ_{a≠b}κ_aκ_b（`scal_principal`）で、n ≥ 2 なら R > 0（`scal_pos`、既存の `scal_pos_of_convex` を使う）。
-/
import CFT.Quantum.EllipsoidCliffordAlgebra
import CFT.Quantum.EllipsoidShapeOperator
import CFT.Unification.GaugeStandardEmbedding
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace CFT.EllipsoidDirac -- Gauss 方程式とスカラー曲率

open Finset Filter Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →L[ℝ] E} {x : E} {c : ℝ}

/-- 接続 ∇_X Y = P(DY(X))（定義） -/
noncomputable def covT (A : E →L[ℝ] E) (X Y : E → E) (y : E) : E := pr A y (fderiv ℝ Y y (X y))

/-- ベクトル場の交換子 [X, Y] = DY(X) − DX(Y)（定義） -/
noncomputable def lieB (X Y : E → E) (y : E) : E := fderiv ℝ Y y (X y) - fderiv ℝ X y (Y y)

/-- Riemann テンソル R(X, Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_{[X,Y]}Z（定義） -/
noncomputable def riem (A : E →L[ℝ] E) (X Y Z : E → E) (y : E) : E :=
  covT A X (covT A Y Z) y - covT A Y (covT A X Z) y - covT A (lieB X Y) Z y

/-! ### 1. Levi-Civita 接続 -/

/-- 補題（中）：Z が x の近くで接ベクトル場なら ⟨ν, DZ(w)⟩ = −⟨Ww, Z⟩（w は接ベクトル） -/
theorem nu_fderiv (h : A x ≠ 0) {Z : E → E} (hZ : DifferentiableAt ℝ Z x) (hZt : ∀ᶠ y in 𝓝 x, ⟪nu A y, Z y⟫ = 0)
    {w : E} (hw : ⟪nu A x, w⟫ = 0) : ⟪nu A x, fderiv ℝ Z x w⟫ = -⟪sh A x w, Z x⟫ := by
  have e : (fun y => ⟪nu A y, Z y⟫) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hZt
  have k := fderiv_inner_apply ℝ (nu_diff h) hZ w
  rw [e.fderiv_eq, fderiv_const] at k
  have k' : (0 : ℝ) = ⟪nu A x, fderiv ℝ Z x w⟫ + ⟪fderiv ℝ (nu A) x w, Z x⟫ := k
  rw [sh_of_perp hw]
  linarith

/-- 定理（中）：捩れがない：∇_X Y − ∇_Y X = [X, Y]。X, Y は x の近くで接ベクトル場 -/
theorem covT_torsion (hA : IsEll A c) (h : A x ≠ 0) {X Y : E → E} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hXt : ∀ᶠ y in 𝓝 x, ⟪nu A y, X y⟫ = 0) (hYt : ∀ᶠ y in 𝓝 x, ⟪nu A y, Y y⟫ = 0) :
    covT A X Y x - covT A Y X x = lieB X Y x := by
  have hX0 : ⟪nu A x, X x⟫ = 0 := hXt.self_of_nhds
  have hY0 : ⟪nu A x, Y x⟫ = 0 := hYt.self_of_nhds
  have t : ⟪nu A x, lieB X Y x⟫ = 0 := by
    unfold lieB
    rw [inner_sub_right, nu_fderiv h hY hYt hX0, nu_fderiv h hX hXt hY0, sh_symm hA h, real_inner_comm (sh A x (Y x)) (X x)]
    ring1
  rw [← pr_of_perp t]
  unfold covT lieB
  rw [map_sub]

/-- 定理（中）：計量を保つ：D⟨Y, Z⟩(X) = ⟨∇_X Y, Z⟩ + ⟨Y, ∇_X Z⟩。Y, Z は x で接ベクトル -/
theorem covT_metric {X Y Z : E → E} (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hY0 : ⟪nu A x, Y x⟫ = 0) (hZ0 : ⟪nu A x, Z x⟫ = 0) :
    fderiv ℝ (fun y => ⟪Y y, Z y⟫) x (X x) = ⟪covT A X Y x, Z x⟫ + ⟪Y x, covT A X Z x⟫ := by
  unfold covT
  rw [fderiv_inner_apply ℝ hY hZ, pr_symm, ← pr_symm x (Y x), pr_of_perp hY0, pr_of_perp hZ0]
  ring1

/-! ### 2. Gauss 方程式 -/

/-- 定理（重）：∇_X∇_Y Z = P(D²Z(X, Y) + DZ(DY(X))) + ⟨WY, Z⟩WX。X, Y は x で接ベクトル、Z は x の近くで接ベクトル場 -/
theorem covT_covT (h : A x ≠ 0) {X Y Z : E → E} (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (hX0 : ⟪nu A x, X x⟫ = 0) (hY0 : ⟪nu A x, Y x⟫ = 0) (hZt : ∀ᶠ y in 𝓝 x, ⟪nu A y, Z y⟫ = 0) :
    covT A X (covT A Y Z) x = pr A x (fderiv ℝ (fderiv ℝ Z) x (X x) (Y x) + fderiv ℝ Z x (fderiv ℝ Y x (X x)))
      + ⟪sh A x (Y x), Z x⟫ • sh A x (X x) := by
  have hB := fderiv_diff hZ
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ Z y (Y y)) x := hB.clm_apply hY
  have e : fderiv ℝ (fun y => fderiv ℝ Z y (Y y)) x (X x)
      = fderiv ℝ (fderiv ℝ Z) x (X x) (Y x) + fderiv ℝ Z x (fderiv ℝ Y x (X x)) := by
    rw [fderiv_clm_apply hB hY]
    exact add_comm _ _
  have k := fderiv_pr h hg (X x)
  have n := nu_fderiv h (hZ.differentiableAt one_le_two) hZt hY0
  show pr A x (fderiv ℝ (fun y => pr A y (fderiv ℝ Z y (Y y))) x (X x)) = _
  rw [k, map_sub, map_add, map_smul, map_smul, pr_nu h, smul_zero, add_zero, ← sh_of_perp hX0,
    pr_of_perp (nu_sh h _), n, e, neg_smul, sub_neg_eq_add]

/-- Gauss 方程式（定理・重）：R(X, Y)Z = ⟨WY, Z⟩WX − ⟨WX, Z⟩WY。
    仮定：X, Y は x で微分可能で x で接ベクトル、Z は x で C² 級で x の近くで接ベクトル場 -/
theorem gauss_equation (h : A x ≠ 0) {X Y Z : E → E} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) (hX0 : ⟪nu A x, X x⟫ = 0) (hY0 : ⟪nu A x, Y x⟫ = 0)
    (hZt : ∀ᶠ y in 𝓝 x, ⟪nu A y, Z y⟫ = 0) :
    riem A X Y Z x = ⟪sh A x (Y x), Z x⟫ • sh A x (X x) - ⟪sh A x (X x), Z x⟫ • sh A x (Y x) := by
  have b : covT A (lieB X Y) Z x
      = pr A x (fderiv ℝ Z x (fderiv ℝ Y x (X x))) - pr A x (fderiv ℝ Z x (fderiv ℝ X x (Y x))) := by
    unfold covT lieB
    rw [map_sub, map_sub]
  unfold riem
  rw [covT_covT h hY hZ hX0 hY0 hZt, covT_covT h hX hZ hY0 hX0 hZt, b, fderiv_symm hZ (Y x) (X x), map_add, map_add]
  abel

/-! ### 3. スカラー曲率 -/

section scalar

variable [FiniteDimensional ℝ E]

/-- 補題（軽）：t_i は接空間の枠 -/
theorem tf_frame (h : A x ≠ 0) : IsTFrame (nu A x) (tf A x) := ⟨nu_tf h, tf_res h⟩

/-- スカラー曲率 R = Σ_ij⟨R(t_i, t_j)t_j, t_i⟩（定義。t_i = P β_i を接ベクトル場とみる） -/
noncomputable def scal (A : E →L[ℝ] E) (x : E) : ℝ :=
  ∑ i, ∑ j, ⟪riem A (fun y => tf A y i) (fun y => tf A y j) (fun y => tf A y j) x, tf A x i⟫

/-- 定理（重）：R = H² − tr W²（Gauss 方程式の縮約） -/
theorem scal_eq (hA : IsEll A c) (h : A x ≠ 0) : scal A x = mc A x ^ 2 - ∑ i, ‖sh A x (tf A x i)‖ ^ 2 := by
  have hc : ∀ i, ContDiffAt ℝ 2 (fun y => tf A y i) x := fun i => pr_contDiffAt h contDiffAt_const
  have hd : ∀ i, DifferentiableAt ℝ (fun y => tf A y i) x := fun i => (hc i).differentiableAt one_le_two
  have ht : ∀ i, ∀ᶠ y in 𝓝 x, ⟪nu A y, tf A y i⟫ = 0 := fun i => (eventually_ne h).mono fun y hy => nu_tf hy i
  have t : ∀ i j, ⟪riem A (fun y => tf A y i) (fun y => tf A y j) (fun y => tf A y j) x, tf A x i⟫
      = ⟪sh A x (tf A x i), tf A x i⟫ * ⟪sh A x (tf A x j), tf A x j⟫
        - ⟪tf A x j, sh A x (tf A x i)⟫ * ⟪sh A x (tf A x i), tf A x j⟫ := by
    intro i j
    rw [gauss_equation h (hd i) (hd j) (hc j) (nu_tf h i) (nu_tf h j) (ht j), inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, sh_symm hA h (tf A x j) (tf A x i)]
    ring1
  have s : ∀ i, ∑ j, ⟪tf A x j, sh A x (tf A x i)⟫ * ⟪sh A x (tf A x i), tf A x j⟫ = ‖sh A x (tf A x i)‖ ^ 2 := by
    intro i
    rw [← real_inner_self_eq_norm_sq]
    exact frame_map (tf_frame h) (innerSL ℝ (sh A x (tf A x i))) (nu_sh h _)
  have r : ∀ i, ∑ j, ⟪riem A (fun y => tf A y i) (fun y => tf A y j) (fun y => tf A y j) x, tf A x i⟫
      = ⟪sh A x (tf A x i), tf A x i⟫ * mc A x - ‖sh A x (tf A x i)‖ ^ 2 := by
    intro i
    rw [Finset.sum_congr rfl fun j _ => t i j, Finset.sum_sub_distrib, ← Finset.mul_sum, s i]
    rfl
  unfold scal
  rw [Finset.sum_congr rfl fun i _ => r i, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rfl

/-! ### 4. 主曲率 -/

/-- 定理（重）：接空間に W の固有ベクトルの正規直交基底 e_a があり、主曲率 κ_a はすべて正。dim E = n + 1 -/
theorem exists_principal_frame (hA : IsEll A c) (h : A x ≠ 0) {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    ∃ (e : Fin n → E) (κ : Fin n → ℝ), IsTFrame (nu A x) e ∧ (∀ a, sh A x (e a) = κ a • e a) ∧ (∀ a, 0 < κ a)
      ∧ ∀ a, ⟪e a, e a⟫ = 1 := by
  haveI : Fact (Module.finrank ℝ E = n + 1) := ⟨hn⟩
  have h1 := nu_self h
  have h0 : nu A x ≠ 0 := by
    intro k
    rw [k, inner_zero_left] at h1
    exact zero_ne_one h1
  have hd : Module.finrank ℝ (Submodule.span ℝ {nu A x})ᗮ = n := finrank_orthogonal_span_singleton h0
  have hinv : ∀ v ∈ (Submodule.span ℝ {nu A x})ᗮ, (sh A x : E →ₗ[ℝ] E) v ∈ (Submodule.span ℝ {nu A x})ᗮ := fun v _ =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (nu_sh h v)
  have hs : (sh A x : E →ₗ[ℝ] E).IsSymmetric := fun v w => sh_symm hA h v w
  have hT := hs.restrict_invariant hinv
  have hp : ∀ a, ⟪nu A x, (hT.eigenvectorBasis hd a : E)⟫ = 0 := fun a =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hT.eigenvectorBasis hd a).2
  have hu : ∀ a, ⟪(hT.eigenvectorBasis hd a : E), (hT.eigenvectorBasis hd a : E)⟫ = 1 := by
    intro a
    have k : ‖(hT.eigenvectorBasis hd a : E)‖ = 1 := (hT.eigenvectorBasis hd).orthonormal.1 a
    rw [real_inner_self_eq_norm_sq, k, one_pow]
  have he : ∀ a, sh A x (hT.eigenvectorBasis hd a : E) = hT.eigenvalues hd a • (hT.eigenvectorBasis hd a : E) := by
    intro a
    exact congrArg Subtype.val (hT.apply_eigenvectorBasis hd a)
  refine ⟨fun a => (hT.eigenvectorBasis hd a : E), hT.eigenvalues hd, isTFrame_of_basis h1 (hT.eigenvectorBasis hd), he,
    fun a => ?_, hu⟩
  have hne : (hT.eigenvectorBasis hd a : E) ≠ 0 := by
    intro k
    have q := hu a
    rw [k, inner_zero_left] at q
    exact zero_ne_one q
  have q := sh_pos hA h (hp a) hne
  rw [he a, real_inner_smul_left, hu a, mul_one] at q
  exact q

/-- 補題（中）：tr W と tr W² は枠によらない -/
theorem traces_frame (hA : IsEll A c) (h : A x ≠ 0) {κ : Type*} [Fintype κ] {e : κ → E} (he : IsTFrame (nu A x) e) :
    mc A x = ∑ a, ⟪sh A x (e a), e a⟫ ∧ ∑ i, ‖sh A x (tf A x i)‖ ^ 2 = ∑ a, ‖sh A x (e a)‖ ^ 2 := by
  constructor
  · refine (frame_trace (tf_frame h) he (fun v => innerSL ℝ (sh A x v)) (fun w => innerSL ℝ (sh A x w))
      (fun v w => ?_)).symm
    show ⟪sh A x w, v⟫ = ⟪sh A x v, w⟫
    rw [sh_symm hA h, real_inner_comm]
  · have k := frame_trace (tf_frame h) he (fun v => (innerSL ℝ (sh A x v)).comp (sh A x))
      (fun w => (innerSL ℝ (sh A x w)).comp (sh A x)) (fun v w => real_inner_comm (sh A x v) (sh A x w))
    rw [Finset.sum_congr rfl fun i _ => (real_inner_self_eq_norm_sq (sh A x (tf A x i))).symm,
      Finset.sum_congr rfl fun a _ => (real_inner_self_eq_norm_sq (sh A x (e a))).symm]
    exact k.symm

/-- 補題（軽）：(Σκ)² − Σκ² = Σ_{a≠b}κ_aκ_b -/
theorem sq_sub_sq {n : ℕ} (κ : Fin n → ℝ) :
    (∑ a, κ a) ^ 2 - ∑ a, κ a ^ 2 = ∑ a, ∑ b, if a = b then (0 : ℝ) else κ a * κ b := by
  have r : ∀ a, (∑ b, if a = b then (0 : ℝ) else κ a * κ b) = κ a * ∑ b, κ b - κ a ^ 2 := by
    intro a
    have e : ∀ b, (if a = b then (0 : ℝ) else κ a * κ b) = κ a * κ b - if a = b then κ a * κ b else 0 := by
      intro b
      by_cases hb : a = b
      · rw [if_pos hb, if_pos hb, sub_self]
      · rw [if_neg hb, if_neg hb, sub_zero]
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ a),
      ← Finset.mul_sum, sq]
  rw [Finset.sum_congr rfl fun a _ => r a, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

/-- 定理（重）：スカラー曲率は主曲率で R = Σ_{a≠b}κ_aκ_b、κ_a > 0 -/
theorem scal_principal (hA : IsEll A c) (h : A x ≠ 0) {n : ℕ} (hn : Module.finrank ℝ E = n + 1) :
    ∃ κ : Fin n → ℝ, (∀ a, 0 < κ a) ∧ mc A x = ∑ a, κ a
      ∧ scal A x = ∑ a, ∑ b, if a = b then (0 : ℝ) else κ a * κ b := by
  obtain ⟨e, κ, he, hk, hp, hu⟩ := exists_principal_frame hA h hn
  obtain ⟨t1, t2⟩ := traces_frame hA h he
  have a1 : ∀ a, ⟪sh A x (e a), e a⟫ = κ a := fun a => by rw [hk, real_inner_smul_left, hu, mul_one]
  have a2 : ∀ a, ‖sh A x (e a)‖ ^ 2 = κ a ^ 2 := fun a => by
    rw [← real_inner_self_eq_norm_sq, hk, real_inner_smul_left, real_inner_smul_right, hu, mul_one, sq]
  have t1' : mc A x = ∑ a, κ a := t1.trans (Finset.sum_congr rfl fun a _ => a1 a)
  have t2' := t2.trans (Finset.sum_congr rfl fun a _ => a2 a)
  refine ⟨κ, hp, t1', ?_⟩
  rw [scal_eq hA h, t1', t2', sq_sub_sq]

/-- 定理（中）：n ≥ 2 の楕円体のスカラー曲率は正 -/
theorem scal_pos (hA : IsEll A c) (h : A x ≠ 0) {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (h2 : 2 ≤ n) :
    0 < scal A x := by
  obtain ⟨κ, hp, -, hs⟩ := scal_principal hA h hn
  rw [hs]
  exact CFT.FixGauge.scal_pos_of_convex κ hp h2

end scalar

end CFT.EllipsoidDirac
