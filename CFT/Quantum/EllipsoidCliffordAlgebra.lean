/-
  鍵 K2（VII.8-C、1/6）：楕円体の Dirac 作用素のための、一点での線形代数。

  E は実の内積空間（外の空間）、S は実の内積空間（スピノルの空間。複素の内積空間は Re⟨·,·⟩ で実とみなす）。
  γ : E → End(S) は γ(v)γ(w) + γ(w)γ(v) = 2⟨v, w⟩、γ(v) は自己共役（`IsCliff`）。
  単位法線 m と、接空間 m^⊥ の族 t_i で Σ_i⟨t_i, v⟩t_i = v − ⟨m, v⟩m となるもの（`IsTFrame`。接空間の正規直交基底、
  または外の正規直交基底の射影）を使う。

  示すこと：
  1. 接空間の正規直交基底は `IsTFrame`（`isTFrame_of_basis`）。跡 Σ_i B(t_i, t_i) は族の取り方によらない（`frame_trace`）。
  2. Σ_ij γ(t_i)γ(t_j)B_ij = Σ_i B_ii（B は対称）、Σ_i γ(t_i)γ(Wt_i) = tr W（W は対称）。
  3. Dirac 作用素を二度当てた式の整理（`dirac_square_algebra`）と、Lichnerowicz の等式の代数の部分（`bochner_algebra`）：
       Σ(|Lt_j|² + ⟨s, B(t_j, t_j)⟩) − H⟨s, Lm⟩
         = Σ|Lt_j − ½γ(Wt_j)γ(m)s|² + ¼(H² − Σ|Wt_j|²)|s|² + ⟨s, D(Dψ)⟩。
     L, B には後のモジュールで実際の微分 Dψ(p), D²ψ(p) を入れる。
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace CFT.EllipsoidDirac -- 一点での線形代数

open Finset

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {E S F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]

/-- Clifford の表現：γ(v)γ(w) + γ(w)γ(v) = 2⟨v, w⟩、γ(v) は自己共役（定義） -/
structure IsCliff (γ : E →L[ℝ] S →L[ℝ] S) : Prop where
  rel : ∀ (v w : E) (s : S), γ v (γ w s) + γ w (γ v s) = (2 * ⟪v, w⟫) • s
  symm : ∀ (v : E) (s r : S), ⟪γ v s, r⟫ = ⟪s, γ v r⟫

/-- 接空間 m^⊥ の枠：⟨m, t_i⟩ = 0、Σ_i⟨t_i, v⟩t_i = v − ⟨m, v⟩m（定義） -/
structure IsTFrame (m : E) (t : ι → E) : Prop where
  perp : ∀ i, ⟪m, t i⟫ = 0
  res : ∀ v : E, ∑ i, ⟪t i, v⟫ • t i = v - ⟪m, v⟫ • m

/-! ### 1. 枠 -/

/-- 補題（軽）：x + x = 2y なら x = y -/
theorem eq_of_two {x y : F} (h : x + x = (2 : ℝ) • y) : x = y := by
  have h1 : (2 : ℝ) • x = (2 : ℝ) • y := by rw [two_smul, h]
  have h2 : (1 / 2 : ℝ) • ((2 : ℝ) • x) = (1 / 2 : ℝ) • ((2 : ℝ) • y) := by rw [h1]
  rw [smul_smul, smul_smul] at h2
  norm_num at h2
  exact h2

/-- 補題（軽）：v が接ベクトルなら Σ_i⟨t_i, v⟩L(t_i) = L(v) -/
theorem frame_map {m : E} {t : ι → E} (ht : IsTFrame m t) (L : E →L[ℝ] F) {v : E} (hv : ⟪m, v⟫ = 0) :
    ∑ i, ⟪t i, v⟫ • L (t i) = L v := by
  have h : L (∑ i, ⟪t i, v⟫ • t i) = L (v - ⟪m, v⟫ • m) := by rw [ht.res v]
  rw [map_sum, hv, zero_smul, sub_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => (map_smul L _ _).symm

/-- 定理（中）：接空間 (ℝm)^⊥ の正規直交基底は枠である -/
theorem isTFrame_of_basis {m : E} (hm : ⟪m, m⟫ = 1) (b : OrthonormalBasis κ ℝ (Submodule.span ℝ {m})ᗮ) :
    IsTFrame m (fun a => (b a : E)) := by
  have hp : ∀ a, ⟪m, (b a : E)⟫ = 0 := fun a => Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b a).2
  refine ⟨hp, fun v => ?_⟩
  have hw : v - ⟪m, v⟫ • m ∈ (Submodule.span ℝ {m})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right, hm, mul_one,
      sub_self]
  have h : ((Submodule.span ℝ {m})ᗮ).subtype (∑ a, b.repr ⟨_, hw⟩ a • b a)
      = ((Submodule.span ℝ {m})ᗮ).subtype ⟨_, hw⟩ := by rw [b.sum_repr]
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
  rw [map_smul, b.repr_apply_apply]
  have e : @inner ℝ _ _ (b a) (⟨_, hw⟩ : (Submodule.span ℝ {m})ᗮ) = ⟪(b a : E), v⟫ := by
    show ⟪(b a : E), v - ⟪m, v⟫ • m⟫ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm m (b a : E), hp a, mul_zero, sub_zero]
  rw [e]
  rfl

/-- 定理（中）：双線形の B の跡 Σ B(t_i, t_i) は枠によらない。B は各変数について連続線形（Br v w = Bl w v = B(v, w)） -/
theorem frame_trace {m : E} {t : ι → E} {e : κ → E} (ht : IsTFrame m t) (he : IsTFrame m e)
    (Br Bl : E → E →L[ℝ] F) (hB : ∀ v w, Bl w v = Br v w) : ∑ a, Br (e a) (e a) = ∑ i, Br (t i) (t i) := by
  have h1 : ∀ a, Br (e a) (e a) = ∑ i, ⟪t i, e a⟫ • Br (e a) (t i) := fun a =>
    (frame_map ht (Br (e a)) (he.perp a)).symm
  have h2 : ∀ i, ∑ a, ⟪t i, e a⟫ • Br (e a) (t i) = Br (t i) (t i) := by
    intro i
    rw [← hB (t i) (t i), ← frame_map he (Bl (t i)) (ht.perp i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hB, real_inner_comm (e a) (t i)]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h2 i

/-- 補題（中）：W が対称で値が接ベクトルなら Σ B(t_i, Wt_i) = Σ B(Wt_i, t_i) -/
theorem trace_swap {m : E} {t : ι → E} (ht : IsTFrame m t) {W : E →L[ℝ] E} (hW : ∀ v w, ⟪W v, w⟫ = ⟪v, W w⟫)
    (hm : ∀ v, ⟪m, W v⟫ = 0) (Br Bl : E → E →L[ℝ] F) (hB : ∀ v w, Bl w v = Br v w) :
    ∑ i, Br (t i) (W (t i)) = ∑ i, Br (W (t i)) (t i) := by
  have h1 : ∀ i, Br (t i) (W (t i)) = ∑ k, ⟪t k, W (t i)⟫ • Br (t i) (t k) := fun i =>
    (frame_map ht (Br (t i)) (hm _)).symm
  have h2 : ∀ i, Br (W (t i)) (t i) = ∑ k, ⟪t k, W (t i)⟫ • Br (t k) (t i) := by
    intro i
    rw [← hB, ← frame_map ht (Bl (t i)) (hm (t i))]
    exact Finset.sum_congr rfl fun k _ => by rw [hB]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← hW (t k) (t i), real_inner_comm (t i) (W (t k))]

/-! ### 2. Clifford の恒等式 -/

variable {γ : E →L[ℝ] S →L[ℝ] S}

/-- 補題（軽）：γ(v)² = |v|² -/
theorem cliff_sq (hγ : IsCliff γ) (v : E) (s : S) : γ v (γ v s) = ‖v‖ ^ 2 • s := by
  apply eq_of_two
  rw [hγ.rel v v s, real_inner_self_eq_norm_sq, mul_smul]

/-- 補題（軽）：直交する v, w で γ(v)γ(w) = −γ(w)γ(v) -/
theorem cliff_swap (hγ : IsCliff γ) {v w : E} (h : ⟪v, w⟫ = 0) (s : S) : γ v (γ w s) = -γ w (γ v s) := by
  have k := hγ.rel v w s
  rw [h, mul_zero, zero_smul] at k
  exact eq_neg_of_add_eq_zero_left k

/-- 補題（軽）：直交する v, w で ⟨s, γ(v)γ(w)s⟩ = 0（γ(v)γ(w) は反対称） -/
theorem cliff_orth (hγ : IsCliff γ) {v w : E} (h : ⟪v, w⟫ = 0) (s : S) : ⟪s, γ v (γ w s)⟫ = 0 := by
  have h1 : ⟪γ v s, γ w s⟫ = ⟪s, γ v (γ w s)⟫ := hγ.symm v s (γ w s)
  have h2 : ⟪γ w s, γ v s⟫ = ⟪s, γ w (γ v s)⟫ := hγ.symm w s (γ v s)
  have h3 : ⟪s, γ v (γ w s)⟫ = -⟪s, γ w (γ v s)⟫ := by rw [cliff_swap hγ h s, inner_neg_right]
  have h4 : ⟪γ v s, γ w s⟫ = ⟪γ w s, γ v s⟫ := real_inner_comm _ _
  linarith

/-- 補題（軽）：|γ(v)s|² = |v|²|s|² -/
theorem cliff_norm (hγ : IsCliff γ) (v : E) (s : S) : ‖γ v s‖ ^ 2 = ‖v‖ ^ 2 * ‖s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (γ v s), hγ.symm, cliff_sq hγ, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- 補題（中）：B_ij が対称で Σ_j⟨t_j, t_i⟩B_ij = B_ii なら Σ_ij γ(t_i)γ(t_j)B_ij = Σ_i B_ii -/
theorem double_trace (hγ : IsCliff γ) {t : ι → E} (B : ι → ι → S) (hB : ∀ i j, B i j = B j i)
    (hr : ∀ i, ∑ j, ⟪t j, t i⟫ • B i j = B i i) : ∑ i, ∑ j, γ (t i) (γ (t j) (B i j)) = ∑ i, B i i := by
  have h1 : ∑ i, ∑ j, γ (t i) (γ (t j) (B i j)) = ∑ i, ∑ j, γ (t j) (γ (t i) (B i j)) := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB j i]
  apply eq_of_two
  nth_rewrite 2 [h1]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← hr i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hγ.rel, real_inner_comm (t j) (t i), mul_smul]

/-- 補題（中）：W が対称で値が接ベクトルなら Σ_i γ(t_i)γ(Wt_i)s = (Σ_i⟨Wt_i, t_i⟩)s -/
theorem cliff_trace (hγ : IsCliff γ) {m : E} {t : ι → E} (ht : IsTFrame m t) {W : E →L[ℝ] E}
    (hW : ∀ v w, ⟪W v, w⟫ = ⟪v, W w⟫) (hm : ∀ v, ⟪m, W v⟫ = 0) (s : S) :
    ∑ i, γ (t i) (γ (W (t i)) s) = (∑ i, ⟪W (t i), t i⟫) • s := by
  have h := double_trace hγ (t := t) (fun i j => ⟪W (t i), t j⟫ • s)
    (fun i j => by
      show ⟪W (t i), t j⟫ • s = ⟪W (t j), t i⟫ • s
      rw [hW, real_inner_comm (W (t j)) (t i)])
    (fun i => by
      show ∑ j, ⟪t j, t i⟫ • ⟪W (t i), t j⟫ • s = ⟪W (t i), t i⟫ • s
      have k : ∑ j, ⟪t j, t i⟫ • ⟪W (t i), t j⟫ = ⟪W (t i), t i⟫ :=
        frame_map ht (innerSL ℝ (W (t i))) (ht.perp i)
      rw [← k, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_smul])
  rw [Finset.sum_smul, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k : ∑ j, ⟪t j, W (t i)⟫ • γ (t j) s = γ (W (t i)) s := frame_map ht (γ.flip s) (hm (t i))
  rw [← k, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, map_smul, real_inner_comm (W (t i)) (t j)]

/-! ### 3. Lichnerowicz の等式の代数の部分 -/

/-- 定理（重）：D(Dψ) の式の整理。s = ψ(p)、L = Dψ(p)、B = D²ψ(p)、H = tr W。
    中の和 Σγ(t_i)B(t_j, t_i) − … は Dψ を t_j の方向に微分したもの（後のモジュールで示す）、d_j は ½∂_jH -/
theorem dirac_square_algebra (hγ : IsCliff γ) {m : E} {t : ι → E} (ht : IsTFrame m t) (hm : ‖m‖ = 1)
    {W : E →L[ℝ] E} (hW : ∀ v w, ⟪W v, w⟫ = ⟪v, W w⟫) (hWm : ∀ v, ⟪m, W v⟫ = 0) (L : E →L[ℝ] S)
    (B : E →L[ℝ] E →L[ℝ] S) (hB : ∀ v w, B v w = B w v) (d : ι → ℝ) (H : ℝ) (hH : H = ∑ i, ⟪W (t i), t i⟫) (s : S) :
    ∑ j, γ (t j) (∑ i, γ (t i) (B (t j) (t i)) - γ (W (t j)) (L m) - γ m (L (W (t j))) - d j • γ m s
          - (H / 2) • γ (W (t j)) s - (H / 2) • γ m (L (t j)))
        - (H / 2) • γ m (∑ i, γ (t i) (L (t i)) - (H / 2) • γ m s)
      = ∑ j, B (t j) (t j) - H • L m - ∑ j, γ (t j) (γ m (L (W (t j)))) - ∑ j, d j • γ (t j) (γ m s)
        - (H ^ 2 / 4) • s := by
  have e : ∀ j, γ (t j) (∑ i, γ (t i) (B (t j) (t i)) - γ (W (t j)) (L m) - γ m (L (W (t j))) - d j • γ m s
        - (H / 2) • γ (W (t j)) s - (H / 2) • γ m (L (t j)))
      = ∑ i, γ (t j) (γ (t i) (B (t j) (t i))) - γ (t j) (γ (W (t j)) (L m)) - γ (t j) (γ m (L (W (t j))))
        - d j • γ (t j) (γ m s) - (H / 2) • γ (t j) (γ (W (t j)) s) - (H / 2) • γ (t j) (γ m (L (t j))) := by
    intro j
    rw [map_sub, map_sub, map_sub, map_sub, map_sub, map_sum, map_smul, map_smul, map_smul]
  have a1 : ∑ j, ∑ i, γ (t j) (γ (t i) (B (t j) (t i))) = ∑ j, B (t j) (t j) :=
    double_trace hγ (fun j i => B (t j) (t i)) (fun i j => hB _ _) (fun i => frame_map ht (B (t i)) (ht.perp i))
  have a2 : ∀ u : S, ∑ j, γ (t j) (γ (W (t j)) u) = H • u := fun u => by rw [cliff_trace hγ ht hW hWm u, hH]
  have a3 : ∑ j, γ (t j) (γ m (L (t j))) = -γ m (∑ j, γ (t j) (L (t j))) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact cliff_swap hγ ((real_inner_comm m (t j)).trans (ht.perp j)) _
  have a4 : γ m (γ m s) = s := by rw [cliff_sq hγ, hm, one_pow, one_smul]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, a1, a2, a2, a3, map_sub,
    map_smul, a4]
  module

/-- 補題（中）：Σ⟨s, γ(t_j)γ(m)L(Wt_j)⟩ = −Σ⟨Lt_j, γ(Wt_j)γ(m)s⟩ -/
theorem cross_term (hγ : IsCliff γ) {m : E} {t : ι → E} (ht : IsTFrame m t) {W : E →L[ℝ] E}
    (hW : ∀ v w, ⟪W v, w⟫ = ⟪v, W w⟫) (hWm : ∀ v, ⟪m, W v⟫ = 0) (L : E →L[ℝ] S) (s : S) :
    ⟪s, ∑ j, γ (t j) (γ m (L (W (t j))))⟫ = -∑ j, ⟪L (t j), γ (W (t j)) (γ m s)⟫ := by
  have k : ∑ j, γ (t j) (γ m (L (W (t j)))) = ∑ j, γ (W (t j)) (γ m (L (t j))) :=
    trace_swap ht hW hWm (fun v => (γ v).comp ((γ m).comp L)) (fun w => γ.flip (γ m (L w))) (fun v w => rfl)
  rw [k, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hγ.symm, ← hγ.symm, cliff_swap hγ (hWm (t j)) s, inner_neg_left, real_inner_comm]

/-- 定理（重）：Lichnerowicz の等式の代数の部分（説明はファイルの先頭） -/
theorem bochner_algebra (hγ : IsCliff γ) {m : E} {t : ι → E} (ht : IsTFrame m t) (hm : ‖m‖ = 1)
    {W : E →L[ℝ] E} (hW : ∀ v w, ⟪W v, w⟫ = ⟪v, W w⟫) (hWm : ∀ v, ⟪m, W v⟫ = 0) (L : E →L[ℝ] S)
    (B : E →L[ℝ] E →L[ℝ] S) (hB : ∀ v w, B v w = B w v) (d : ι → ℝ) (H : ℝ) (hH : H = ∑ i, ⟪W (t i), t i⟫) (s : S) :
    ∑ j, ‖L (t j)‖ ^ 2 + ⟪s, ∑ j, B (t j) (t j)⟫ - H * ⟪s, L m⟫
      = ∑ j, ‖L (t j) - (1 / 2 : ℝ) • γ (W (t j)) (γ m s)‖ ^ 2 + (H ^ 2 - ∑ j, ‖W (t j)‖ ^ 2) / 4 * ‖s‖ ^ 2
        + ⟪s, ∑ j, γ (t j) (∑ i, γ (t i) (B (t j) (t i)) - γ (W (t j)) (L m) - γ m (L (W (t j))) - d j • γ m s
              - (H / 2) • γ (W (t j)) s - (H / 2) • γ m (L (t j)))
            - (H / 2) • γ m (∑ i, γ (t i) (L (t i)) - (H / 2) • γ m s)⟫ := by
  have hp : ∀ j, ⟪t j, m⟫ = 0 := fun j => (real_inner_comm m (t j)).trans (ht.perp j)
  have z : ⟪s, ∑ j, d j • γ (t j) (γ m s)⟫ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_right, cliff_orth hγ (hp j) s, mul_zero]
  have n : ∀ j, ‖L (t j) - (1 / 2 : ℝ) • γ (W (t j)) (γ m s)‖ ^ 2
      = ‖L (t j)‖ ^ 2 - ⟪L (t j), γ (W (t j)) (γ m s)⟫ + ‖s‖ ^ 2 / 4 * ‖W (t j)‖ ^ 2 := by
    intro j
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, cliff_norm hγ, cliff_norm hγ, hm,
      Real.norm_eq_abs, sq_abs]
    ring1
  rw [dirac_square_algebra hγ ht hm hW hWm L B hB d H hH s, Finset.sum_congr rfl fun j _ => n j,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, inner_sub_right, inner_sub_right, inner_sub_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, z, cross_term hγ ht hW hWm L s,
    real_inner_self_eq_norm_sq]
  ring1

end CFT.EllipsoidDirac
