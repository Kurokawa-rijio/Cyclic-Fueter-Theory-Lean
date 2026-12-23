/-
  鍵 K2（VII.8-C の見出し、6/6）：凸な楕円体 S^n（n ≥ 2、とくに S⁹）の内部の Dirac 作用素の核は 0。

  M = {x ∈ ℝ^{n+1} : Σ a_i x_i² = 1}、a_i > 0。定義はすべて実際の微分によるもの：
    単位法線 ν = ∇F/|∇F|、形作用素 W = Dν、スピン接続 ∇_vψ = ∂_vψ − ½γ(Wv)γ(ν)ψ、Dψ = Σ_aγ(e_a)∇_{e_a}ψ、
    R はスカラー曲率（Levi-Civita 接続の交換子で作った Riemann テンソルの縮約、`EllipsoidGaussEquation.scal`）。
  示すこと：
  1. 点ごとの Lichnerowicz の等式 ½Δ|ψ|² = |∇ψ|² + (R/4)|ψ|² + ⟨ψ, D²ψ⟩（`lichnerowicz_bochner`、Dψ = 0 は仮定しない）。
  2. Dψ = 0（M の各点）なら ψ = 0（M の各点）（`vii8c_headline`、S⁹ は `vii8c_S9`）。
     証明は |ψ|² の最大点での 1 と R > 0 による。測度・部分積分・外部の定理は使わない。
  3. 内在的な Clifford 積 c(v) = γ(v)γ(ν)（c(v)² = −|v|²）で作った Dirac 作用素は −γ(ν)D で、核は同じ（`diracI_eq`・`diracI_zero_iff`）。
  4. 検算：半径 ρ の球では H = n/ρ、R = n(n − 1)/ρ²、定数の ψ について Dψ = −(n/2ρ)γ(ν)ψ（`sphere_check`）。
  5. 空虚でないこと：Clifford の表現はどの次元にもあり、0 でない C² 級の ψ（定数）もあり、その Dψ は 0 でない（`vii8c_S9`）。
  読み方：S^n（n ≥ 2）は単連結なのでスピン構造は一つで、外の自明なスピノル束の制限がそれを与える。S が内在的なスピノル束の
  何個分かを含むときも、カイラルな部分だけを見るときも、全体の核が 0 なら部分の核も 0。ψ は S に値をとる実の線形空間の元として
  扱う（複素のスピノルは実の内積 Re⟨·,·⟩ で読む）。4 次元の質量ゼロのモードが内部の核から出るという物理の対応は、ここでは仮定も証明もしていない。
-/
import CFT.Quantum.EllipsoidGaussEquation
import CFT.Quantum.EllipsoidDiracOperator
import CFT.Quantum.EllipsoidCliffordExistence

namespace CFT.EllipsoidDirac -- VII.8-C の見出し

open Finset Filter Topology

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

section general

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {γ : E →L[ℝ] S →L[ℝ] S} {x : E} {c : ℝ}

/-- 点ごとの Lichnerowicz の等式（定理・重）：½Δ|ψ|² = Σ|∇_{t_i}ψ|² + (R/4)|ψ|² + ⟨ψ, D(Dψ)⟩。R はスカラー曲率 -/
theorem lichnerowicz_bochner (hA : IsEll A c) (hγ : IsCliff γ) (h : A x ≠ 0) {ψ : E → S} (hψ : ContDiffAt ℝ 2 ψ x) :
    1 / 2 * lap A (fun y => ‖ψ y‖ ^ 2) x = ∑ i, ‖snabla A γ ψ x (tf A x i)‖ ^ 2 + scal A x / 4 * ‖ψ x‖ ^ 2
      + ⟪ψ x, dirac A γ (dirac A γ ψ) x⟫ := by
  rw [scal_eq hA h]
  exact lichnerowicz_pointwise hA hγ h hψ

/-- 定理（重）：dim E = n + 1、n ≥ 2 の楕円体 {⟨Ax, x⟩ = 1} の Dirac 作用素の核は 0 -/
theorem ellipsoid_kernel_zero (hA : IsEll A c) (hγ : IsCliff γ) {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (h2 : 2 ≤ n)
    {ψ : E → S} (hψ : ∀ y ∈ ell A, ContDiffAt ℝ 2 ψ y) (hD : ∀ y ∈ ell A, dirac A γ ψ y = 0) :
    ∀ y ∈ ell A, ψ y = 0 :=
  kernel_zero hA hγ (fun y hy => by
    rw [← scal_eq hA (ell_ne hy)]
    exact scal_pos hA (ell_ne hy) hn h2) hψ hD

/-- 内在的な Clifford 積 c(v) = γ(v)γ(ν) による Dirac 作用素 Σ_i c(t_i)∇_{t_i}ψ（定義） -/
noncomputable def diracI (A : E →L[ℝ] E) (γ : E →L[ℝ] S →L[ℝ] S) (ψ : E → S) (x : E) : S :=
  ∑ i, γ (tf A x i) (γ (nu A x) (snabla A γ ψ x (tf A x i)))

omit [FiniteDimensional ℝ E] in
/-- 補題（中）：接ベクトル v, w で c(v)c(w) + c(w)c(v) = −2⟨v, w⟩ -/
theorem intrinsic_rel (hγ : IsCliff γ) (h : A x ≠ 0) {v w : E} (hv : ⟪nu A x, v⟫ = 0) (hw : ⟪nu A x, w⟫ = 0) (s : S) :
    γ v (γ (nu A x) (γ w (γ (nu A x) s))) + γ w (γ (nu A x) (γ v (γ (nu A x) s))) = (-(2 * ⟪v, w⟫)) • s := by
  have e : ∀ {u : E}, ⟪nu A x, u⟫ = 0 → γ (nu A x) (γ u (γ (nu A x) s)) = -γ u s := by
    intro u hu
    rw [cliff_swap hγ hu, cliff_sq hγ, norm_nu h, one_pow, one_smul]
  rw [e hw, e hv, map_neg, map_neg, ← neg_add, hγ.rel, neg_smul]

/-- 定理（中）：内在的な Dirac 作用素は −γ(ν)D -/
theorem diracI_eq (hγ : IsCliff γ) (h : A x ≠ 0) (ψ : E → S) : diracI A γ ψ x = -γ (nu A x) (dirac A γ ψ x) := by
  unfold diracI dirac
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cliff_swap hγ ((real_inner_comm (nu A x) (tf A x i)).trans (nu_tf h i)) _

/-- 定理（中）：二つの Dirac 作用素の核は同じ -/
theorem diracI_zero_iff (hγ : IsCliff γ) (h : A x ≠ 0) (ψ : E → S) : diracI A γ ψ x = 0 ↔ dirac A γ ψ x = 0 := by
  rw [diracI_eq hγ h]
  constructor
  · intro k
    have k1 : γ (nu A x) (dirac A γ ψ x) = 0 := neg_eq_zero.1 k
    have k2 := cliff_sq hγ (nu A x) (dirac A γ ψ x)
    rw [k1, map_zero, norm_nu h, one_pow, one_smul] at k2
    exact k2.symm
  · intro k
    rw [k, map_zero, neg_zero]

omit [FiniteDimensional ℝ E] in
/-- 補題（軽）：M は空でない（E に 0 でない v があれば） -/
theorem ell_nonempty (hA : IsEll A c) {v : E} (hv : v ≠ 0) : ∃ x, x ∈ ell A := by
  have hp : 0 < ⟪A v, v⟫ := lt_of_lt_of_le (mul_pos hA.pos (pow_pos (norm_pos_iff.2 hv) 2)) (hA.coer v)
  refine ⟨(√⟪A v, v⟫)⁻¹ • v, ?_⟩
  show ⟪A ((√⟪A v, v⟫)⁻¹ • v), (√⟪A v, v⟫)⁻¹ • v⟫ = 1
  have hs : √⟪A v, v⟫ ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hq : √⟪A v, v⟫ * √⟪A v, v⟫ = ⟪A v, v⟫ := Real.mul_self_sqrt hp.le
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, hq]
  exact inv_mul_cancel₀ hp.ne'

/-- 検算（中）：球（A = k·1、k > 0、点 x の半径は |x|）では H = n/|x|、R = n(n − 1)/|x|²、定数の ψ = s について
    Dψ = −(n/(2|x|))γ(ν)s -/
theorem sphere_check (hγ : IsCliff γ) {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (hx : x ≠ 0) (s : S) :
    mc (k • ContinuousLinearMap.id ℝ E) x = n * ‖x‖⁻¹
      ∧ scal (k • ContinuousLinearMap.id ℝ E) x = n * (n - 1) * ‖x‖⁻¹ ^ 2
      ∧ dirac (k • ContinuousLinearMap.id ℝ E) γ (fun _ => s) x
          = -((n * ‖x‖⁻¹ / 2) • γ (nu (k • ContinuousLinearMap.id ℝ E) x) s) := by
  have hA : IsEll (k • ContinuousLinearMap.id ℝ E) k := by
    refine ⟨hk, fun v w => ?_, fun v => ?_⟩
    · show ⟪k • v, w⟫ = ⟪v, k • w⟫
      rw [real_inner_smul_left, real_inner_smul_right]
    · show k * ‖v‖ ^ 2 ≤ ⟪k • v, v⟫
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h : (k • ContinuousLinearMap.id ℝ E) x ≠ 0 := smul_ne_zero hk.ne' hx
  have hN : ‖(k • ContinuousLinearMap.id ℝ E) x‖ = k * ‖x‖ := by
    show ‖k • x‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  have hW : ∀ v, ⟪nu (k • ContinuousLinearMap.id ℝ E) x, v⟫ = 0 → sh (k • ContinuousLinearMap.id ℝ E) x v = ‖x‖⁻¹ • v := by
    intro v hv
    have e : (k • ContinuousLinearMap.id ℝ E) v = k • v := rfl
    rw [sh_eq h, pr_of_perp hv, e, map_smul, pr_of_perp hv, hN, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hk.ne', one_mul]
  obtain ⟨e, κ, he, -, -, hu⟩ := exists_principal_frame hA h hn
  obtain ⟨t1, t2⟩ := traces_frame hA h he
  have m1 : mc (k • ContinuousLinearMap.id ℝ E) x = n * ‖x‖⁻¹ := by
    have a1 : ∀ a, ⟪sh (k • ContinuousLinearMap.id ℝ E) x (e a), e a⟫ = ‖x‖⁻¹ := fun a => by
      rw [hW _ (he.perp a), real_inner_smul_left, hu, mul_one]
    rw [t1, Finset.sum_congr rfl fun a _ => a1 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have m2 : ∑ i, ‖sh (k • ContinuousLinearMap.id ℝ E) x (tf (k • ContinuousLinearMap.id ℝ E) x i)‖ ^ 2
      = n * ‖x‖⁻¹ ^ 2 := by
    have a1 : ∀ a, ‖sh (k • ContinuousLinearMap.id ℝ E) x (e a)‖ ^ 2 = ‖x‖⁻¹ ^ 2 := fun a => by
      rw [hW _ (he.perp a), ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hu, mul_one, sq]
    rw [t2, Finset.sum_congr rfl fun a _ => a1 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨m1, ?_, ?_⟩
  · rw [scal_eq hA h, m1, m2]
    ring1
  · rw [dirac_eq hA hγ h, m1]
    have z : ∑ i, γ (tf (k • ContinuousLinearMap.id ℝ E) x i)
        (fderiv ℝ (fun _ : E => s) x (tf (k • ContinuousLinearMap.id ℝ E) x i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [fderiv_const]
      show γ (tf (k • ContinuousLinearMap.id ℝ E) x i) (0 : S) = 0
      exact map_zero _
    rw [z, zero_sub]

end general

/-! ### 座標での楕円体 Σ a_i x_i² = 1 -/

section coord

variable {N : ℕ}

/-- 対角の作用素 (Ax)_i = a_i x_i（定義） -/
noncomputable def diagA (a : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => a i * x i
      map_add' := fun x y => funext fun i => mul_add (a i) (x i) (y i)
      map_smul' := fun r x => funext fun i => mul_left_comm (a i) r (x i) }

/-- 座標での楕円体 M = {x : Σ a_i x_i² = 1}（定義） -/
def ellC (a : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin N)) := {x | ∑ i, a i * x i ^ 2 = 1}

/-- 補題（軽）：内積の座標表示 -/
theorem inner_coord (v w : EuclideanSpace ℝ (Fin N)) : ⟪v, w⟫ = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  first
    | exact mul_comm _ _
    | rfl

theorem diagA_apply (a : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : diagA a x i = a i * x i := rfl

/-- 補題（軽）：⟨Ax, x⟩ = Σ a_i x_i² -/
theorem diag_quad (a : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ⟪diagA a x, x⟫ = ∑ i, a i * x i ^ 2 := by
  rw [inner_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagA_apply]
  ring1

/-- 補題（軽）：座標の楕円体は {⟨Ax, x⟩ = 1} -/
theorem ellC_eq (a : Fin N → ℝ) : ellC a = ell (diagA a) := by
  ext x
  show (∑ i, a i * x i ^ 2 = 1) ↔ (⟪diagA a x, x⟫ = 1)
  rw [diag_quad]

/-- 補題（中）：a_i > 0 なら A は対称で正定値 -/
theorem isEll_diag {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) : ∃ c, IsEll (diagA a) c := by
  obtain ⟨i0, -, hi⟩ := Finset.exists_min_image Finset.univ a ⟨0, Finset.mem_univ _⟩
  refine ⟨a i0, ha i0, fun v w => ?_, fun v => ?_⟩
  · rw [inner_coord, inner_coord]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagA_apply, diagA_apply]
    ring1
  · rw [diag_quad, ← real_inner_self_eq_norm_sq, inner_coord, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hi i (Finset.mem_univ i)) (mul_self_nonneg _)

/-- 【VII.8-C の見出し】（定理・重）：n ≥ 2、a_i > 0。楕円体 M = {Σ a_i x_i² = 1} ⊂ ℝ^{n+1} のスピノル ψ（M の各点の近くで
    C² 級）が M の各点で Dψ = 0 をみたせば、M の各点で ψ = 0。Lichnerowicz の公式も曲率の同定も仮定に置いていない -/
theorem vii8c_headline {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) {γ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] S →L[ℝ] S} (hγ : IsCliff γ)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → S} (hψ : ∀ x ∈ ellC a, ContDiffAt ℝ 2 ψ x)
    (hD : ∀ x ∈ ellC a, dirac (diagA a) γ ψ x = 0) : ∀ x ∈ ellC a, ψ x = 0 := by
  obtain ⟨c, hA⟩ := isEll_diag a ha
  rw [ellC_eq] at hψ hD ⊢
  exact ellipsoid_kernel_zero hA hγ finrank_euclideanSpace_fin hn hψ hD

/-- 【VII.8-C の見出し、内在的な Clifford 積の形】（定理・中）：c(v) = γ(v)γ(ν) で作った Dirac 作用素の核も 0 -/
theorem vii8c_headline_intrinsic {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) {γ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] S →L[ℝ] S} (hγ : IsCliff γ)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → S} (hψ : ∀ x ∈ ellC a, ContDiffAt ℝ 2 ψ x)
    (hD : ∀ x ∈ ellC a, diracI (diagA a) γ ψ x = 0) : ∀ x ∈ ellC a, ψ x = 0 := by
  refine vii8c_headline hn a ha hγ hψ fun x hx => ?_
  have h : diagA a x ≠ 0 := ell_ne (by rw [← ellC_eq]; exact hx)
  exact (diracI_zero_iff hγ h ψ).1 (hD x hx)

/-- 定理（中）：楕円体のスカラー曲率（Riemann テンソルの縮約）は正。n ≥ 2 -/
theorem vii8c_scal_pos {n : ℕ} (hn : 2 ≤ n) (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ x ∈ ellC a, 0 < scal (diagA a) x := by
  obtain ⟨c, hA⟩ := isEll_diag a ha
  intro x hx
  rw [ellC_eq] at hx
  exact scal_pos hA (ell_ne hx) finrank_euclideanSpace_fin hn

/-- 【VII.8-C、S⁹】（定理・重）：a_1, …, a_10 > 0 の楕円体 S⁹ ⊂ ℝ^10。スカラー曲率は正で、Clifford の表現 γ（スピノルの空間は
    0 でない）があり、その内部の Dirac 作用素の核は 0。0 でない定数のスピノル s は C² 級で、Ds が 0 でない点がある
    （核の条件が空虚でも自明でもないこと） -/
theorem vii8c_S9 (a : Fin 10 → ℝ) (ha : ∀ i, 0 < a i) :
    (∀ x ∈ ellC a, 0 < scal (diagA a) x) ∧ ∃ (d : Type) (_ : Fintype d) (_ : Nonempty d)
      (γ : EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d), IsCliff γ
        ∧ (∀ ψ : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ d, (∀ x ∈ ellC a, ContDiffAt ℝ 2 ψ x) →
            (∀ x ∈ ellC a, dirac (diagA a) γ ψ x = 0) → ∀ x ∈ ellC a, ψ x = 0)
        ∧ ∃ s : EuclideanSpace ℝ d, s ≠ 0 ∧ ∃ x ∈ ellC a, dirac (diagA a) γ (fun _ => s) x ≠ 0 := by
  have h9 : 2 ≤ 9 := by norm_num
  refine ⟨vii8c_scal_pos h9 a ha, ?_⟩
  obtain ⟨d, i1, i2, γ, hγ⟩ := exists_cliff 10
  have key : ∀ ψ : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ d, (∀ x ∈ ellC a, ContDiffAt ℝ 2 ψ x) →
      (∀ x ∈ ellC a, dirac (diagA a) γ ψ x = 0) → ∀ x ∈ ellC a, ψ x = 0 := fun ψ hψ hD =>
    vii8c_headline h9 a ha hγ hψ hD
  refine ⟨d, i1, i2, γ, hγ, key, (WithLp.equiv 2 (d → ℝ)).symm (fun _ => 1), ?_, ?_⟩
  · intro h
    have k : (1 : ℝ) = 0 := congrFun h (Classical.arbitrary d)
    exact one_ne_zero k
  · by_contra hc
    have hD : ∀ x ∈ ellC a, dirac (diagA a) γ (fun _ => (WithLp.equiv 2 (d → ℝ)).symm (fun _ => 1)) x = 0 := by
      intro x hx
      by_contra hne
      exact hc ⟨x, hx, hne⟩
    obtain ⟨c, hA⟩ := isEll_diag a ha
    have hv : ((WithLp.equiv 2 (Fin 10 → ℝ)).symm (fun _ => 1) : EuclideanSpace ℝ (Fin 10)) ≠ 0 := by
      intro h
      have k : (1 : ℝ) = 0 := congrFun h 0
      exact one_ne_zero k
    obtain ⟨x, hx⟩ := ell_nonempty hA hv
    rw [← ellC_eq] at hx
    have h := key _ (fun _ _ => contDiffAt_const) hD x hx
    have k : (1 : ℝ) = 0 := congrFun h (Classical.arbitrary d)
    exact one_ne_zero k

end coord

end CFT.EllipsoidDirac
