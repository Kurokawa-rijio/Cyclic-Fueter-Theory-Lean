/-
  球面の立体射影の座標と、その座標での計量の 2 階までの微分（X.10-B）。

  単位ベクトル ω と、ω に直交する正規直交系 b_1,…,b_n（`IsFr ω b`）について、ω を中心とする立体射影の座標
      Φ(y) = (2σ − 1)ω + σ Σ y_i b_i、σ = 1/(1 + |y|²/4)
  をとる（σ(0) = 1 になるように |y| の単位を選んだもの）。
  * Φ(y) は単位球面の上にあり、∂_iΦ は接ベクトルで、⟨∂_iΦ, ∂_jΦ⟩ = σ² δ_ij（`Phi_sphere`・`Phi_tangent`・`Phi_conformal`）
  * 球面の上の計量 G(x)(u,v) の座標での成分 `pull G ω b y i j = G(Φ(y))(∂_iΦ, ∂_jΦ)`
  * G が ℝ^{n+1} の上の双線形形式の場 K の制限のとき、y = 0 でのスカラー曲率は、K の 2 階までの微分から作る
    `jet K ω b` の代数的な式である（`scalC_pull`）。
-/
import CFT.Unification.SphereCurvature
import CFT.Unification.SphereRadialDeformation

namespace CFT.SphereVar -- 立体射影の座標（X.10-B）。監査ずみの組。

open Finset Filter Topology

section chart

variable {n : ℕ}

/-- ω を中心とする正規直交の枠（定義） -/
structure IsFr (ω : V (n + 1)) (b : Fin n → V (n + 1)) : Prop where
  unit : ‖ω‖ = 1
  orth : ∀ i, ip ω (b i) = 0
  ortho : ∀ i j, ip (b i) (b j) = if i = j then 1 else 0

/-- σ(y) = 1/(1 + |y|²/4)（定義） -/
noncomputable def sg (y : V n) : ℝ := (1 + ip y y / 4)⁻¹

/-- Σ y_i b_i（定義） -/
noncomputable def ell (b : Fin n → V (n + 1)) (y : V n) : V (n + 1) := ∑ i, y i • b i

/-- 立体射影の逆写像 Φ(y) = (2σ − 1)ω + σ Σ y_i b_i（定義） -/
noncomputable def Phi (ω : V (n + 1)) (b : Fin n → V (n + 1)) (y : V n) : V (n + 1) :=
  (2 * sg y - 1) • ω + sg y • ell b y

/-- ∂_c σ（定義、`hasDerivAt_sg`） -/
noncomputable def s1 (c : Fin n) (y : V n) : ℝ := -(y c / 2) * sg y ^ 2

/-- ∂_x ∂_c σ（定義、`hasDerivAt_s1`） -/
noncomputable def s2 (x c : Fin n) (y : V n) : ℝ :=
  -((if c = x then 1 else 0) / 2) * sg y ^ 2 + y c * y x / 2 * sg y ^ 3

/-- ∂_c Φ（定義、`pd_Phi`） -/
noncomputable def P1 (ω : V (n + 1)) (b : Fin n → V (n + 1)) (c : Fin n) (y : V n) : V (n + 1) :=
  (2 * s1 c y) • ω + (s1 c y • ell b y + sg y • b c)

/-- ∂_x ∂_c Φ（定義、`hasDerivAt_P1`） -/
noncomputable def P2 (ω : V (n + 1)) (b : Fin n → V (n + 1)) (x c : Fin n) (y : V n) : V (n + 1) :=
  (2 * s2 x c y) • ω + (s2 x c y • ell b y + s1 c y • b x + s1 x y • b c)

/-- 座標での計量の成分（定義） -/
noncomputable def pull (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) (ω : V (n + 1)) (b : Fin n → V (n + 1))
    (y : V n) (i j : Fin n) : ℝ := G (Phi ω b y) (pd i (Phi ω b) y) (pd j (Phi ω b) y)

/-- 補題（軽）：直線に沿う座標 -/
theorem line_coord (y : V n) (c i : Fin n) (s : ℝ) : (y + s • e c) i = y i + s * if i = c then 1 else 0 := by
  rw [PiLp.add_apply, PiLp.smul_apply, e_apply, smul_eq_mul]

/-- 補題（軽）：座標の微分 -/
theorem hasDerivAt_lineCoord (y : V n) (c i : Fin n) :
    HasDerivAt (fun s : ℝ => (y + s • e c) i) (if i = c then 1 else 0) 0 := by
  have h : (fun s : ℝ => (y + s • e c) i) = fun s => y i + s * if i = c then 1 else 0 :=
    funext fun s => line_coord y c i s
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = c then (1 : ℝ) else 0)).const_add (y i)

/-- 補題（軽）：1 + |y|²/4 > 0 -/
theorem one_add_pos (y : V n) : 0 < 1 + ip y y / 4 := by
  have : 0 ≤ ip y y := by
    rw [ip_self]
    positivity
  linarith

/-- 補題（軽）：σ(1 + |y|²/4) = 1 -/
theorem sg_mul (y : V n) : sg y * (1 + ip y y / 4) = 1 := inv_mul_cancel₀ (one_add_pos y).ne'

/-- 補題（軽）：直線に沿う点は s = 0 で y -/
theorem line_zero (y : V n) (c : Fin n) : y + (0 : ℝ) • e c = y := by rw [zero_smul, add_zero]

/-- 補題（中）：∂_c σ = −(y_c/2)σ² -/
theorem hasDerivAt_sg (y : V n) (c : Fin n) : HasDerivAt (fun s : ℝ => sg (y + s • e c)) (s1 c y) 0 := by
  have h1 : ∀ s : ℝ, ip (y + s • e c) (y + s • e c) = ip y y + s * (2 * y c) + s ^ 2 := by
    intro s
    have h2 : ip (e c : V n) (e c) = 1 := by rw [ip_e, e_apply, if_pos rfl]
    have h3 : ip y (e c) = y c := by rw [ip_comm, ip_e]
    rw [ip_add_left, ip_add_r, ip_add_r, ip_smul_left, ip_smul_left, ip_smul_r, ip_smul_r, h2, h3, ip_e]
    ring
  have h4 : HasDerivAt (fun s : ℝ => 1 + ip (y + s • e c) (y + s • e c) / 4) (y c / 2) 0 := by
    have h5 : (fun s : ℝ => 1 + ip (y + s • e c) (y + s • e c) / 4)
        = fun s => 1 + (ip y y + s * (2 * y c) + s ^ 2) / 4 := funext fun s => by rw [h1]
    rw [h5]
    have h6 := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * y c)).const_add (ip y y)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).div_const 4 |>.const_add 1
    refine h6.congr_deriv ?_
    simp only [id_eq, Nat.reduceSub, pow_one]
    push_cast
    ring
  have h7 := h4.inv (by
    show 1 + ip (y + (0 : ℝ) • e c) (y + (0 : ℝ) • e c) / 4 ≠ 0
    exact (one_add_pos _).ne')
  refine h7.congr_deriv ?_
  rw [line_zero]
  unfold s1 sg
  rw [inv_pow, div_eq_mul_inv]

/-- 補題（中）：∂_x ∂_c σ -/
theorem hasDerivAt_s1 (y : V n) (x c : Fin n) : HasDerivAt (fun s : ℝ => s1 c (y + s • e x)) (s2 x c y) 0 := by
  have h := ((hasDerivAt_lineCoord y x c).div_const 2).neg.mul ((hasDerivAt_sg y x).pow 2)
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, Nat.reduceSub, pow_one]
  unfold s2 s1
  push_cast
  ring

/-- 補題（中）：y = 0 で ∂_z ∂_x ∂_c σ = 0 -/
theorem hasDerivAt_s2 (z x c : Fin n) : HasDerivAt (fun s : ℝ => s2 x c ((0 : V n) + s • e z)) 0 0 := by
  have h1 := ((hasDerivAt_sg (0 : V n) z).pow 2).const_mul (-((if c = x then (1 : ℝ) else 0) / 2))
  have h2 := (((hasDerivAt_lineCoord (0 : V n) z c).mul (hasDerivAt_lineCoord (0 : V n) z x)).div_const 2).mul
    ((hasDerivAt_sg (0 : V n) z).pow 3)
  refine (h1.add h2).congr_deriv ?_
  simp only [zero_smul, add_zero, PiLp.zero_apply, s1]
  ring

/-- 補題（軽）：∂_c(Σ y_i b_i) = b_c -/
theorem hasDerivAt_ell (b : Fin n → V (n + 1)) (y : V n) (c : Fin n) :
    HasDerivAt (fun s : ℝ => ell b (y + s • e c)) (b c) 0 := by
  have h : HasDerivAt (fun s : ℝ => ell b (y + s • e c)) (∑ i, (if i = c then (1 : ℝ) else 0) • b i) 0 :=
    HasDerivAt.sum fun i _ => (hasDerivAt_lineCoord y c i).smul_const (b i)
  refine h.congr_deriv ?_
  simp only [ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq' univ c, if_pos (mem_univ c)]

/-- 補題（中）：∂_c Φ -/
theorem hasDerivAt_Phi (ω : V (n + 1)) (b : Fin n → V (n + 1)) (y : V n) (c : Fin n) :
    HasDerivAt (fun s : ℝ => Phi ω b (y + s • e c)) (P1 ω b c y) 0 := by
  have h := ((((hasDerivAt_sg y c).const_mul 2).sub_const 1).smul_const ω).add
    ((hasDerivAt_sg y c).smul (hasDerivAt_ell b y c))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero]
  unfold P1
  rw [add_comm (s1 c y • ell b y)]

/-- 定理（中）：座標の微分 ∂_cΦ = `P1` -/
theorem pd_Phi (ω : V (n + 1)) (b : Fin n → V (n + 1)) (c : Fin n) (y : V n) :
    pd c (Phi ω b) y = P1 ω b c y := (hasDerivAt_Phi ω b y c).deriv

/-- 補題（中）：∂_x ∂_c Φ -/
theorem hasDerivAt_P1 (ω : V (n + 1)) (b : Fin n → V (n + 1)) (y : V n) (x c : Fin n) :
    HasDerivAt (fun s : ℝ => P1 ω b c (y + s • e x)) (P2 ω b x c y) 0 := by
  have h := (((hasDerivAt_s1 y x c).const_mul 2).smul_const ω).add
    (((hasDerivAt_s1 y x c).smul (hasDerivAt_ell b y x)).add ((hasDerivAt_sg y x).smul_const (b c)))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero]
  unfold P2
  rw [add_comm (s2 x c y • ell b y)]

/-- 補題（軽）：σ(0) = 1 -/
theorem sg_zero : sg (0 : V n) = 1 := by
  have h : ip (0 : V n) 0 = 0 := by rw [ip_self, norm_zero, zero_pow two_ne_zero]
  unfold sg
  rw [h]
  norm_num

/-- 補題（軽）：原点での値 -/
theorem ell_zero (b : Fin n → V (n + 1)) : ell b 0 = 0 := by
  unfold ell
  exact sum_eq_zero fun i _ => by rw [PiLp.zero_apply, zero_smul]

/-- 補題（軽）：原点での値 -/
theorem s1_zero (c : Fin n) : s1 c (0 : V n) = 0 := by
  unfold s1
  rw [PiLp.zero_apply]
  ring

/-- 補題（軽）：原点での値 -/
theorem s2_zero (x c : Fin n) : s2 x c (0 : V n) = -((if c = x then 1 else 0) / 2) := by
  unfold s2
  rw [PiLp.zero_apply, sg_zero]
  ring

/-- 補題（軽）：Φ(0) = ω -/
theorem Phi_zero (ω : V (n + 1)) (b : Fin n → V (n + 1)) : Phi ω b 0 = ω := by
  unfold Phi
  rw [ell_zero, sg_zero, smul_zero, add_zero]
  norm_num

/-- 補題（軽）：∂_cΦ(0) = b_c -/
theorem P1_zero (ω : V (n + 1)) (b : Fin n → V (n + 1)) (c : Fin n) : P1 ω b c 0 = b c := by
  unfold P1
  rw [ell_zero, sg_zero, s1_zero]
  simp

/-- −⟨u,v⟩ω（定義） -/
noncomputable def q2 (ω u v : V (n + 1)) : V (n + 1) := (-(ip u v)) • ω

/-- −½(⟨v,w⟩u + ⟨u,w⟩v + ⟨u,v⟩w)（定義） -/
noncomputable def q3 (u v w : V (n + 1)) : V (n + 1) := (-(1 / 2) : ℝ) • (ip v w • u + ip u w • v + ip u v • w)

/-- 補題（軽）：∂_x∂_cΦ(0) = −δ_xc ω -/
theorem P2_zero {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (x c : Fin n) :
    P2 ω b x c 0 = q2 ω (b x) (b c) := by
  unfold P2 q2
  rw [ell_zero, s1_zero, s1_zero, s2_zero, hb.ortho]
  by_cases h : c = x
  · subst h
    simp only [eq_self_iff_true, if_true, smul_zero, zero_smul, add_zero]
    congr 1
    norm_num
  · have h' : ¬x = c := fun h1 => h h1.symm
    simp [h, h']

/-- 補題（中）：∂_z∂_x∂_cΦ(0) -/
theorem hasDerivAt_P2 {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (z x c : Fin n) :
    HasDerivAt (fun s : ℝ => P2 ω b x c ((0 : V n) + s • e z)) (q3 (b z) (b x) (b c)) 0 := by
  have h := (((hasDerivAt_s2 z x c).const_mul 2).smul_const ω).add
    ((((hasDerivAt_s2 z x c).smul (hasDerivAt_ell b 0 z)).add ((hasDerivAt_s1 0 z c).smul_const (b x))).add
      ((hasDerivAt_s1 0 z x).smul_const (b c)))
  refine h.congr_deriv ?_
  have hxc : ip (b x) (b c) = if c = x then 1 else 0 := by rw [ip_comm, hb.ortho]
  have hzc : ip (b z) (b c) = if c = z then 1 else 0 := by rw [ip_comm, hb.ortho]
  have hzx : ip (b z) (b x) = if x = z then 1 else 0 := by rw [ip_comm, hb.ortho]
  simp only [zero_smul, add_zero, s2_zero, ell_zero, mul_zero, smul_zero, zero_add]
  unfold q3
  rw [hxc, hzc, hzx]
  module

/-- 補題（中）：Φ は連続 -/
theorem continuous_Phi (ω : V (n + 1)) (b : Fin n → V (n + 1)) : Continuous (Phi ω b) := by
  have h1 : Continuous fun y : V n => ip y y := continuous_id.inner continuous_id
  have h2 : Continuous fun y : V n => sg y :=
    (continuous_const.add (h1.div_const 4)).inv₀ fun y => (one_add_pos y).ne'
  have h3 : Continuous fun y : V n => ell b y :=
    continuous_finset_sum _ fun i _ => (cont_coord i).smul continuous_const
  exact (((continuous_const.mul h2).sub continuous_const).smul continuous_const).add (h2.smul h3)

/-- 補題（軽）：⟨ω, Σy_ib_i⟩ = 0 -/
theorem ip_ell {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (y : V n) : ip ω (ell b y) = 0 := by
  unfold ell ip
  rw [inner_sum]
  refine sum_eq_zero fun i _ => ?_
  have := hb.orth i
  unfold ip at this
  rw [real_inner_smul_right, this, mul_zero]

/-- 補題（軽）：⟨Σy_ib_i, b_c⟩ = y_c -/
theorem ip_ell_b {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (y : V n) (c : Fin n) :
    ip (b c) (ell b y) = y c := by
  have h : ∀ i, @inner ℝ (V (n + 1)) _ (b c) (y i • b i) = if c = i then y i else 0 := by
    intro i
    have := hb.ortho c i
    unfold ip at this
    rw [real_inner_smul_right, this, mul_ite, mul_one, mul_zero]
  unfold ell ip
  rw [inner_sum, sum_congr rfl fun i _ => h i, sum_ite_eq, if_pos (mem_univ c)]

/-- 補題（軽）：|Σy_ib_i|² = |y|² -/
theorem ip_ell_ell {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (y : V n) :
    ip (ell b y) (ell b y) = ip y y := by
  have h : ip (ell b y) (ell b y) = ∑ i, y i * ip (b i) (ell b y) := by
    conv_lhs => unfold ell ip
    rw [sum_inner]
    exact sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  rw [h, ip_eq]
  exact sum_congr rfl fun i _ => by rw [ip_ell_b hb]

/-- 定理（中）：Φ(y) は単位球面の上にある -/
theorem Phi_sphere {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (y : V n) : ‖Phi ω b y‖ = 1 := by
  have h0 : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have h1 : ip (ell b y) ω = 0 := by rw [ip_comm, ip_ell hb]
  have h : ‖Phi ω b y‖ ^ 2 = 1 ^ 2 := by
    rw [← ip_self]
    unfold Phi
    simp only [ip_add_left, ip_add_r, ip_smul_left, ip_smul_r, h0, h1, ip_ell hb, ip_ell_ell hb]
    linear_combination (4 * sg y) * sg_mul y
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h

/-- 定理（中）：∂_cΦ は球面に接する -/
theorem Phi_tangent {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (y : V n) (c : Fin n) :
    ip (Phi ω b y) (P1 ω b c y) = 0 := by
  have h0 : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have h1 : ip (ell b y) ω = 0 := by rw [ip_comm, ip_ell hb]
  have h2 : ip (ell b y) (b c) = y c := by rw [ip_comm, ip_ell_b hb]
  unfold Phi P1 s1
  simp only [ip_add_left, ip_add_r, ip_smul_left, ip_smul_r, h0, h1, h2, hb.orth, ip_ell hb, ip_ell_ell hb]
  linear_combination (-2 * y c * sg y ^ 2) * sg_mul y

/-- 定理（中）：立体射影は等角 ⟨∂_iΦ, ∂_jΦ⟩ = σ²δ_ij（丸い球面の計量は座標で平坦な計量の共形倍） -/
theorem Phi_conformal {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) (y : V n) (i j : Fin n) :
    ip (P1 ω b i y) (P1 ω b j y) = sg y ^ 2 * if i = j then 1 else 0 := by
  have h0 : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have h1 : ip (ell b y) ω = 0 := by rw [ip_comm, ip_ell hb]
  have h2 : ∀ c, ip (ell b y) (b c) = y c := fun c => by rw [ip_comm, ip_ell_b hb]
  have h3 : ∀ c, ip (b c) ω = 0 := fun c => by rw [ip_comm, hb.orth]
  unfold P1 s1
  simp only [ip_add_left, ip_add_r, ip_smul_left, ip_smul_r, h0, h1, h2, h3, hb.orth, hb.ortho, ip_ell hb, ip_ell_b hb,
    ip_ell_ell hb]
  linear_combination (y i * y j * sg y ^ 3) * sg_mul y

/-- 補題（軽）：接ベクトルの上で等しい計量は、座標での成分も等しい -/
theorem pull_congr {G G' : V (n + 1) → V (n + 1) → V (n + 1) → ℝ} {ω : V (n + 1)} {b : Fin n → V (n + 1)}
    (hb : IsFr ω b) (h : ∀ x u v : V (n + 1), ‖x‖ = 1 → ip x u = 0 → ip x v = 0 → G x u v = G' x u v) :
    pull G ω b = pull G' ω b := by
  funext y i j
  unfold pull
  rw [pd_Phi, pd_Phi]
  exact h _ _ _ (Phi_sphere hb y) (Phi_tangent hb y i) (Phi_tangent hb y j)

end chart

set_option synthInstance.maxHeartbeats 200000

section jets

variable {n : ℕ}

/-- 双線形形式の空間（定義） -/
abbrev BF (N : ℕ) := V N →L[ℝ] V N →L[ℝ] ℝ

/-- 座標での ∂g の値（定義、`scalC_pull`） -/
noncomputable def tau1 (K : V (n + 1) → BF (n + 1)) (ω w u v : V (n + 1)) : ℝ :=
  fderiv ℝ K ω w u v + K ω (q2 ω w u) v + K ω u (q2 ω w v)

/-- 座標での ∂∂g の値（定義、`scalC_pull`） -/
noncomputable def tau2 (K : V (n + 1) → BF (n + 1)) (ω x w u v : V (n + 1)) : ℝ :=
  (fderiv ℝ (fderiv ℝ K) ω x w u v + fderiv ℝ K ω (q2 ω x w) u v + fderiv ℝ K ω w (q2 ω x u) v
      + fderiv ℝ K ω w u (q2 ω x v))
    + (fderiv ℝ K ω x (q2 ω w u) v + K ω (q3 x w u) v + K ω (q2 ω w u) (q2 ω x v))
    + (fderiv ℝ K ω x u (q2 ω w v) + K ω (q2 ω x u) (q2 ω w v) + K ω u (q3 x w v))

/-- ω を中心とする座標の y = 0 での (g, ∂g, ∂∂g)（定義） -/
noncomputable def jet (K : V (n + 1) → BF (n + 1)) (ω : V (n + 1)) (b : Fin n → V (n + 1)) : JetE n :=
  (fun i j => K ω (b i) (b j), fun c i j => tau1 K ω (b c) (b i) (b j),
    fun x c i j => tau2 K ω (b x) (b c) (b i) (b j))

/-- 補題（中）：L(p(s))(c(s)) の微分 -/
theorem chain1 {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : V N → V N →L[ℝ] F}
    {L' : V N →L[ℝ] V N →L[ℝ] F} {p c : ℝ → V N} {p' c' : V N} (hL : HasFDerivAt L L' (p 0))
    (hp : HasDerivAt p p' 0) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun s => L (p s) (c s)) (L' p' (c 0) + L (p 0) c') 0 := by
  have h1 := hL.comp_hasDerivAt (0 : ℝ) hp
  exact h1.clm_apply hc

/-- 補題（中）：K(p(s))(a(s), b(s)) の微分 -/
theorem chain2 {N : ℕ} {K : V N → BF N} {K' : V N →L[ℝ] BF N} {p a b : ℝ → V N} {p' a' b' : V N}
    (hK : HasFDerivAt K K' (p 0)) (hp : HasDerivAt p p' 0) (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun s => K (p s) (a s) (b s)) (K' p' (a 0) (b 0) + K (p 0) a' (b 0) + K (p 0) (a 0) b') 0 := by
  have h1 := chain1 (F := V N →L[ℝ] ℝ) (L := K) (L' := K') hK hp ha
  exact h1.clm_apply hb

/-- 補題（中）：L(p(s))(c(s), a(s), b(s)) の微分 -/
theorem chain3 {N : ℕ} {L : V N → V N →L[ℝ] BF N} {L' : V N →L[ℝ] V N →L[ℝ] BF N} {p c a b : ℝ → V N}
    {p' c' a' b' : V N} (hL : HasFDerivAt L L' (p 0)) (hp : HasDerivAt p p' 0) (hc : HasDerivAt c c' 0)
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun s => L (p s) (c s) (a s) (b s))
      (L' p' (c 0) (a 0) (b 0) + L (p 0) c' (a 0) (b 0) + L (p 0) (c 0) a' (b 0) + L (p 0) (c 0) (a 0) b') 0 := by
  have h1 := chain1 (F := BF N) (L := L) (L' := L') hL hp hc
  exact (h1.clm_apply ha).clm_apply hb

/-- 定理（重）：y = 0 でのスカラー曲率は `jet K ω b` の代数的な式 -/
theorem scalC_pull {K : V (n + 1) → BF (n + 1)} {ω : V (n + 1)} (hK : ContDiffAt ℝ 2 K ω)
    {b : Fin n → V (n + 1)} (hb : IsFr ω b) (hdet : mDet (jet K ω b).1 ≠ 0) :
    (∀ i j, pull (fun x u v => K x u v) ω b 0 i j = K ω (b i) (b j)) ∧
    scalC (pull (fun x u v => K x u v) ω b) 0
      = jScal (mInv (jet K ω b).1) (jet K ω b).2.1 (jet K ω b).2.2 := by
  have hg0 : ∀ i j, pull (fun x u v => K x u v) ω b 0 i j = K ω (b i) (b j) := by
    intro i j
    unfold pull
    rw [pd_Phi, pd_Phi, Phi_zero, P1_zero, P1_zero]
  refine ⟨hg0, ?_⟩
  have hg0' : pull (fun x u v => K x u v) ω b 0 = (jet K ω b).1 := funext fun i => funext fun j => hg0 i j
  -- 0 の近くでの ∂g
  let D : V n → Fin n → Fin n → Fin n → ℝ := fun y c i j =>
    fderiv ℝ K (Phi ω b y) (P1 ω b c y) (P1 ω b i y) (P1 ω b j y)
      + K (Phi ω b y) (P2 ω b c i y) (P1 ω b j y) + K (Phi ω b y) (P1 ω b i y) (P2 ω b c j y)
  have hdK : ∀ᶠ x in 𝓝 ω, HasFDerivAt K (fderiv ℝ K x) x := by
    filter_upwards [hK.eventually (by simp)] with x hx
    exact (hx.differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) ω) ω :=
    ((hK.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hPhi : Tendsto (Phi ω b) (𝓝 0) (𝓝 ω) := by
    have h := (continuous_Phi ω b).tendsto 0
    rwa [Phi_zero] at h
  have h1 : ∀ᶠ y in 𝓝 (0 : V n), ∀ c i j,
      HasDerivAt (fun s : ℝ => pull (fun x u v => K x u v) ω b (y + s • e c) i j) (D y c i j) 0 := by
    filter_upwards [hPhi.eventually hdK] with y hy c i j
    have h2 : (fun s : ℝ => pull (fun x u v => K x u v) ω b (y + s • e c) i j)
        = fun s : ℝ => K (Phi ω b (y + s • e c)) (P1 ω b i (y + s • e c)) (P1 ω b j (y + s • e c)) := by
      funext s
      unfold pull
      rw [pd_Phi, pd_Phi]
    rw [h2]
    have h3 := chain2 (K := K) (K' := fderiv ℝ K (Phi ω b y)) (p := fun s : ℝ => Phi ω b (y + s • e c))
      (a := fun s : ℝ => P1 ω b i (y + s • e c)) (b := fun s : ℝ => P1 ω b j (y + s • e c))
      (by
        show HasFDerivAt K (fderiv ℝ K (Phi ω b y)) (Phi ω b (y + (0 : ℝ) • e c))
        rw [line_zero]
        exact hy)
      (hasDerivAt_Phi ω b y c) (hasDerivAt_P1 ω b y c i) (hasDerivAt_P1 ω b y c j)
    simp only [line_zero] at h3
    exact h3
  have h4 : ∀ x c i j, HasDerivAt (fun s : ℝ => D (s • e x) c i j) ((jet K ω b).2.2 x c i j) 0 := by
    intro x c i j
    have z : ((0 : V n) + (0 : ℝ) • e x) = 0 := line_zero 0 x
    have dK0 : HasFDerivAt K (fderiv ℝ K ω) (Phi ω b ((0 : V n) + (0 : ℝ) • e x)) := by
      rw [z, Phi_zero]
      exact hdK.self_of_nhds
    have dK1 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) ω) (Phi ω b ((0 : V n) + (0 : ℝ) • e x)) := by
      rw [z, Phi_zero]
      exact hd2
    have t1 := chain3 (L := fderiv ℝ K) (p := fun s : ℝ => Phi ω b ((0 : V n) + s • e x))
      (c := fun s : ℝ => P1 ω b c ((0 : V n) + s • e x)) (a := fun s : ℝ => P1 ω b i ((0 : V n) + s • e x))
      (b := fun s : ℝ => P1 ω b j ((0 : V n) + s • e x)) dK1
      (hasDerivAt_Phi ω b 0 x) (hasDerivAt_P1 ω b 0 x c) (hasDerivAt_P1 ω b 0 x i) (hasDerivAt_P1 ω b 0 x j)
    have t2 := chain2 (K := K) (p := fun s : ℝ => Phi ω b ((0 : V n) + s • e x))
      (a := fun s : ℝ => P2 ω b c i ((0 : V n) + s • e x)) (b := fun s : ℝ => P1 ω b j ((0 : V n) + s • e x)) dK0
      (hasDerivAt_Phi ω b 0 x) (hasDerivAt_P2 hb x c i) (hasDerivAt_P1 ω b 0 x j)
    have t3 := chain2 (K := K) (p := fun s : ℝ => Phi ω b ((0 : V n) + s • e x))
      (a := fun s : ℝ => P1 ω b i ((0 : V n) + s • e x)) (b := fun s : ℝ => P2 ω b c j ((0 : V n) + s • e x)) dK0
      (hasDerivAt_Phi ω b 0 x) (hasDerivAt_P1 ω b 0 x i) (hasDerivAt_P2 hb x c j)
    have t := (t1.add t2).add t3
    simp only [line_zero, Phi_zero, P1_zero, P2_zero hb] at t
    simp only [zero_add] at t
    exact t
  have h5 := scalC_eq (g := pull (fun x u v => K x u v) ω b) (D := D) (H := (jet K ω b).2.2)
    (by rw [hg0']; exact hdet) h1 h4
  have h6 : D 0 = (jet K ω b).2.1 := by
    funext c i j
    show fderiv ℝ K (Phi ω b 0) (P1 ω b c 0) (P1 ω b i 0) (P1 ω b j 0)
      + K (Phi ω b 0) (P2 ω b c i 0) (P1 ω b j 0) + K (Phi ω b 0) (P1 ω b i 0) (P2 ω b c j 0) = _
    rw [Phi_zero, P1_zero, P1_zero, P1_zero, P2_zero hb, P2_zero hb]
    rfl
  rw [h5, h6, hg0']

end jets

end CFT.SphereVar
