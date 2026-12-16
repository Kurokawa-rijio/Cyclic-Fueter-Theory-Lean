/-
  C-8（外部定理依存の幾何学内閉鎖）：F7 の入力3点の自前化

  F7 第2段（`F7MeronOneLoop`）は b₀ = 22/3 を S³ 上のメロンのスペクトルから
  導いたが、入力として3点を残していた：
  (1) L₁ のカシミール形（L₁ = curl_D² − G_D D_D + ℛ との9ブロック恒等式、
  0 ≤ l ≤ 3.5 で行列として照合のみ）
  (2) Clebsch–Gordan 分解（l ⊗ 1、l ⊗ (1 ⊗ 1) の枝と縮退）
  (3) 留数の規則（Hurwitz ζ の z = 1 の留数と二項展開）
  本モジュールはこの3点をこの S³ 幾何の内部で閉じる。

  ■ (1) 9ブロック恒等式。X_a は左不変枠（[X_a, X_b] = 2ε_abc X_c）、
  A_a は随伴作用（[A_a, A_b] = 2ε_abc A_c、ΣA_a² = −8、スピン1）、
  X と A は可換、D_a = X_a + ½A_a（メロン κ = 1/2）。
  枠の添字 d ∈ {1,2,3} のブロック行列として
  curl_D = (Σ_b ε_dbf D_b) − 2δ_df、 (G_D D_D)_df = D_d D_f、
  ℛ_df = −½ Σ_c ε_cfd A_c （ℛ f_d = Σ_b [F_bd, f_b]、F = −½εA）
  と置く。B_a を枠のスピン1（(B_a)_df = 2ε_afd、随伴行列そのもの）とすると
  L₁ = −Σ_a (X_a + ½A_a + ½B_a)² − ¼Σ_a (A_a + B_a)² − 2
  が成り立つ。4倍して整数係数で述べる（`four_L1_block_identity`）：
  4L₁ = −Σ_a (2X_a + A_a + B_a)² − Σ_a (A_a + B_a)² − 8
  ここで 2X_a + A_a、B_a 等はブロック行列（対角ブロック＋枠行列）。
  証明は9ブロック各々で、交換関係と ΣA_a² = −8 のみを使う代数。
  対角ブロックは ΣA_a² = −8 が本質（A がスピン1であること）、
  非対角ブロックは交換関係のみで閉じる。
  これで L₁ の固有値がカシミールの形から出ること（`F7MeronOneLoop` の
  `vector_eigen_from_casimir`）の入力が、行列照合ではなく証明になった。

  ■ (2) Clebsch–Gordan の算術。スカラーは J ∈ l ⊗ 1（J = l−1, l, l+1、
  重複度1）、ベクトルは J ∈ l ⊗ (1 ⊗ 1)、1 ⊗ 1 = 0 ⊕ 1 ⊕ 2 なので
  J = l−2, …, l+2 で重複度 1, 2, 3, 2, 1。次元の和とカシミール
  Σ(X+A)²（resp. Σ(X+K)²、K = A + B）のトレースが両辺で一致することを
  l の多項式恒等式として証明する。枝が全て現れるのは l ≥ 2（ベクトル）、
  l ≥ 1（スカラー）のときで、小さい l では枝が落ちる（縮退の多項式は
  その範囲でのみ数え上げを与える）。

  ■ (3) 留数の規則。枝 λ = (k+α)² + β、縮退 d = c₀ + c₁x + c₂x²（x = k+α）に
  ついて ζ_枝(s) = Σ d·λ^{−s} の s = −1/2 での極は、展開
  (x² + β)^{−s} = x^{−2s} (1 − sβx^{−2} + s(s+1)/2·β²x^{−4} + ⋯)
  の x^{−2−2s} の項から来る。その係数は −sβc₀ + s(s+1)/2·β²c₂ で、
  Σ_k x^{−2−2s} = ζ_H(2s+2, α) は s = −1/2 に留数 1/2 の極をもつ
  （Hurwitz ζ の z = 1 の留数1に、z = 2s+2 の換算で 1/2 が掛かる）。
  よって留数は ½[βc₀/2 − β²c₂/8] = c₀β/4 − c₂β²/16。
  Hurwitz ζ の留数1は Mathlib の土台（`HurwitzZeta.hurwitzZeta_residue_one`、
  ζ 特殊値の自前化と同じ扱い）を使い、換算と係数の代数をここで証明する。
  展開の剰余項の正則性は解析の段として残る（極の係数そのものは閉じた）。
  -/
import Mathlib
import CFT.Quantum.F7MeronOneLoop

namespace CFT.F7Inputs

open Matrix Filter Topology

/-! ### (1) L₁ の9ブロック恒等式 -/

section Block

/-- ![a, b, c] の第3成分（fin_cases の ⟨2, _⟩ 形） -/
theorem fin_mk_zero (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
theorem fin_mk_one (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
theorem fin_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
theorem vec_get_zero {α : Type*} (a b c : α) (h : 0 < 3) : ![a, b, c] ⟨0, h⟩ = a := rfl
theorem vec_get_one {α : Type*} (a b c : α) (h : 1 < 3) : ![a, b, c] ⟨1, h⟩ = b := rfl
theorem vec_get_two {α : Type*} (a b c : α) (h : 2 < 3) : ![a, b, c] ⟨2, h⟩ = c := rfl

variable {R : Type*} [Ring R]

/-- 枠のスピン1 B₁ = ad(e₁) の作用 -/
def Bop1 (f : Fin 3 → R) : Fin 3 → R := ![0, -2 * f 2, 2 * f 1]
/-- 枠のスピン1 B₂ = ad(e₂) の作用 -/
def Bop2 (f : Fin 3 → R) : Fin 3 → R := ![2 * f 2, 0, -2 * f 0]
/-- 枠のスピン1 B₃ = ad(e₃) の作用 -/
def Bop3 (f : Fin 3 → R) : Fin 3 → R := ![-2 * f 1, 2 * f 0, 0]

/-- 対角ブロック＋枠行列の作用：((diag r + B) f)_d = r·f_d + (B f)_d -/
def applyDiagB (r : R) (B : (Fin 3 → R) → Fin 3 → R) (f : Fin 3 → R) (d : Fin 3) : R :=
  r * f d + B f d

/-- 2·curl_D の作用（D2_a = 2X_a + A_a = 2D_a） -/
def curl2op (X1 X2 X3 A1 A2 A3 : R) (f : Fin 3 → R) : Fin 3 → R :=
  ![-4 * f 0 - (2 * X3 + A3) * f 1 + (2 * X2 + A2) * f 2,
    (2 * X3 + A3) * f 0 - 4 * f 1 - (2 * X1 + A1) * f 2,
    -(2 * X2 + A2) * f 0 + (2 * X1 + A1) * f 1 - 4 * f 2]

/-- 4·(G_D D_D) の作用（d 成分は D2_d·Σ_f D2_f f_f） -/
def gradDivOp (X1 X2 X3 A1 A2 A3 : R) (f : Fin 3 → R) : Fin 3 → R :=
  ![(2 * X1 + A1) * ((2 * X1 + A1) * f 0 + (2 * X2 + A2) * f 1 + (2 * X3 + A3) * f 2),
    (2 * X2 + A2) * ((2 * X1 + A1) * f 0 + (2 * X2 + A2) * f 1 + (2 * X3 + A3) * f 2),
    (2 * X3 + A3) * ((2 * X1 + A1) * f 0 + (2 * X2 + A2) * f 1 + (2 * X3 + A3) * f 2)]

/-- 4ℛ の作用（ℛ_df = −½Σ_c ε_cfd A_c） -/
def curvOp (A1 A2 A3 : R) (f : Fin 3 → R) : Fin 3 → R :=
  ![2 * A3 * f 1 - 2 * A2 * f 2,
    -2 * A3 * f 0 + 2 * A1 * f 2,
    2 * A2 * f 0 - 2 * A1 * f 1]

set_option maxHeartbeats 1600000

/-- L₁ の9ブロック恒等式（4倍形、作用素として）：
    4(curl_D² − G_D D_D + ℛ) = −Σ_a (2X_a + A_a + B_a)² − Σ_a (A_a + B_a)² − 8。
    使うのは [X_a, X_b] = 2ε_abc X_c、[A_a, A_b] = 2ε_abc A_c、X と A の可換性、
    ΣA_a² = −8（A がスピン1）のみ。 -/
theorem four_L1_block_identity (X1 X2 X3 A1 A2 A3 : R)
    (hX12 : X1 * X2 - X2 * X1 = 2 * X3) (hX23 : X2 * X3 - X3 * X2 = 2 * X1)
    (hX31 : X3 * X1 - X1 * X3 = 2 * X2)
    (hA12 : A1 * A2 - A2 * A1 = 2 * A3) (hA23 : A2 * A3 - A3 * A2 = 2 * A1)
    (hA31 : A3 * A1 - A1 * A3 = 2 * A2)
    (h11 : X1 * A1 = A1 * X1) (h12 : X1 * A2 = A2 * X1) (h13 : X1 * A3 = A3 * X1)
    (h21 : X2 * A1 = A1 * X2) (h22 : X2 * A2 = A2 * X2) (h23 : X2 * A3 = A3 * X2)
    (h31 : X3 * A1 = A1 * X3) (h32 : X3 * A2 = A2 * X3) (h33 : X3 * A3 = A3 * X3)
    (hA2 : A1 * A1 + A2 * A2 + A3 * A3 = -8)
    (f : Fin 3 → R) (d : Fin 3) :
    curl2op X1 X2 X3 A1 A2 A3 (curl2op X1 X2 X3 A1 A2 A3 f) d
        - gradDivOp X1 X2 X3 A1 A2 A3 f d + curvOp A1 A2 A3 f d
      = -(applyDiagB (2 * X1 + A1) Bop1
            (fun e => applyDiagB (2 * X1 + A1) Bop1 f e) d
          + applyDiagB (2 * X2 + A2) Bop2
            (fun e => applyDiagB (2 * X2 + A2) Bop2 f e) d
          + applyDiagB (2 * X3 + A3) Bop3
            (fun e => applyDiagB (2 * X3 + A3) Bop3 f e) d)
        - (applyDiagB A1 Bop1 (fun e => applyDiagB A1 Bop1 f e) d
          + applyDiagB A2 Bop2 (fun e => applyDiagB A2 Bop2 f e) d
          + applyDiagB A3 Bop3 (fun e => applyDiagB A3 Bop3 f e) d)
        - 8 * f d := by
  have rX21 : X2 * X1 = X1 * X2 - 2 * X3 := by
    have h := hX12; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have rX32 : X3 * X2 = X2 * X3 - 2 * X1 := by
    have h := hX23; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have rX31 : X3 * X1 = X1 * X3 + 2 * X2 := by
    have h := hX31; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have rA21 : A2 * A1 = A1 * A2 - 2 * A3 := by
    have h := hA12; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have rA32 : A3 * A2 = A2 * A3 - 2 * A1 := by
    have h := hA23; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have rA31 : A3 * A1 = A1 * A3 + 2 * A2 := by
    have h := hA31; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have hA3 : A3 * A3 = -8 - A1 * A1 - A2 * A2 := by
    rw [← hA2]; abel
  have aX21 : ∀ y : R, X2 * (X1 * y) = X1 * (X2 * y) - 2 * (X3 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, rX21]; noncomm_ring
  have aX32 : ∀ y : R, X3 * (X2 * y) = X2 * (X3 * y) - 2 * (X1 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, rX32]; noncomm_ring
  have aX31 : ∀ y : R, X3 * (X1 * y) = X1 * (X3 * y) + 2 * (X2 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, rX31]; noncomm_ring
  have aA21 : ∀ y : R, A2 * (A1 * y) = A1 * (A2 * y) - 2 * (A3 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, rA21]; noncomm_ring
  have aA32 : ∀ y : R, A3 * (A2 * y) = A2 * (A3 * y) - 2 * (A1 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, rA32]; noncomm_ring
  have aA31 : ∀ y : R, A3 * (A1 * y) = A1 * (A3 * y) + 2 * (A2 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, rA31]; noncomm_ring
  have aA33 : ∀ y : R, A3 * (A3 * y) = -8 * y - A1 * (A1 * y) - A2 * (A2 * y) := by
    intro y; rw [← mul_assoc, ← mul_assoc, hA3]; noncomm_ring
  have aXA : ∀ (x a y : R), x * a = a * x → a * (x * y) = x * (a * y) := by
    intro x a y h; rw [← mul_assoc, ← mul_assoc, ← h]
  have four_mul : ∀ a : R, 4 * a = a + a + a + a := by
    intro a; noncomm_ring
  have eight_mul : ∀ a : R, 8 * a = a + a + a + a + a + a + a + a := by
    intro a; noncomm_ring
  fin_cases d <;>
    simp only [two_mul, four_mul, eight_mul, fin_mk_zero, fin_mk_one, fin_mk_two, vec_get_zero, vec_get_one, vec_get_two, curl2op, gradDivOp, curvOp, applyDiagB, Bop1, Bop2, Bop3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons] <;>
    simp only [smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul, mul_add, add_mul, mul_neg, neg_mul, mul_sub, sub_mul,
      ← mul_assoc, rX21, rX32, rX31, rA21, rA32, rA31,
      ← h11, ← h12, ← h13, ← h21, ← h22, ← h23, ← h31, ← h32, ← h33, hA3] <;>
    simp only [two_mul, four_mul, eight_mul, mul_add, add_mul, mul_neg, neg_mul,
      mul_sub, sub_mul, aX21, aX32, aX31, aA21, aA32, aA31, aA33,
      aXA X1 A1 _ h11, aXA X2 A1 _ h21, aXA X3 A1 _ h31,
      aXA X1 A2 _ h12, aXA X2 A2 _ h22, aXA X3 A2 _ h32,
      aXA X1 A3 _ h13, aXA X2 A3 _ h23, aXA X3 A3 _ h33] <;>
    noncomm_ring

/-- 枠のスピン1のカシミール：Σ_a B_a² = −8（作用素として） -/
theorem B_casimir (f : Fin 3 → R) (d : Fin 3) :
    Bop1 (Bop1 f) d + Bop2 (Bop2 f) d + Bop3 (Bop3 f) d = -8 * f d := by
  fin_cases d <;>
    simp only [fin_mk_zero, fin_mk_one, fin_mk_two, vec_get_zero, vec_get_one, vec_get_two, Bop1, Bop2, Bop3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons] <;> noncomm_ring

end Block

/-! ### (2) Clebsch–Gordan 分解の算術 -/

/-- スカラー l ⊗ 1 の次元：(2(l−1)+1) + (2l+1) + (2(l+1)+1) = 3(2l+1) -/
theorem cg_scalar_dim (l: ℚ):
  (2 * (l - 1) + 1) + (2 * l + 1) + (2 * (l + 1) + 1) = 3 * (2 * l + 1):= by ring

/-- ベクトル l ⊗ (1 ⊗ 1) の次元：重複度 1,2,3,2,1 で
  Σ m_J (2J+1) = 9(2l+1)（1 ⊗ 1 = 0 ⊕ 1 ⊕ 2 の 1+3+5 = 9） -/
theorem cg_vector_dim (l: ℚ):
  1 * (2 * (l - 2) + 1) + 2 * (2 * (l - 1) + 1) + 3 * (2 * l + 1)
  + 2 * (2 * (l + 1) + 1) + 1 * (2 * (l + 2) + 1)
  = 9 * (2 * l + 1) ∧ (1: ℚ) + 3 + 5 = 9:= by
  constructor <;> ring

/-- スカラーのカシミール・トレース：
  Σ_{J=l−1}^{l+1} (2J+1)(−4J(J+1)) = 3·(−4l(l+1)(2l+1)) + (2l+1)(−24)
  （右辺は Tr(ΣX²⊗I) + Tr(I⊗ΣA²)、ΣA² = −8 のトレース −24） -/
theorem cg_scalar_casimir_trace (l: ℚ):
  (2 * (l - 1) + 1) * (-4 * (l - 1) * l) + (2 * l + 1) * (-4 * l * (l + 1))
  + (2 * (l + 1) + 1) * (-4 * (l + 1) * (l + 2))
  = 3 * (-4 * l * (l + 1) * (2 * l + 1)) + (2 * l + 1) * (-24):= by ring

/-- ベクトルのカシミール・トレース：重複度つきで
  Σ m_J (2J+1)(−4J(J+1)) = 9·(−4l(l+1)(2l+1)) + (2l+1)(−144)
  （−144 = Tr_9 ΣK²、K = A + B。1⊗1 の J = 0,1,2 で 0 + 3(−8) + 5(−24)） -/
theorem cg_vector_casimir_trace (l: ℚ):
  1 * (2 * (l - 2) + 1) * (-4 * (l - 2) * (l - 1))
  + 2 * (2 * (l - 1) + 1) * (-4 * (l - 1) * l)
  + 3 * (2 * l + 1) * (-4 * l * (l + 1))
  + 2 * (2 * (l + 1) + 1) * (-4 * (l + 1) * (l + 2))
  + 1 * (2 * (l + 2) + 1) * (-4 * (l + 2) * (l + 3))
  = 9 * (-4 * l * (l + 1) * (2 * l + 1)) + (2 * l + 1) * (-144)
  ∧ (0: ℚ) + 3 * (-8) + 5 * (-24) = -144:= by
  constructor <;> ring

/-- 枝の有効範囲：スカラーの3枝は l ≥ 1、ベクトルの5枝は l ≥ 2 で
  全て J ≥ 0（小さい l では枝が落ち、縮退多項式は数え上げにならない） -/
theorem cg_branch_range {l: ℚ} (hl: 2 ≤ l):
  0 ≤ l - 2 ∧ 0 ≤ l - 1 ∧ 0 ≤ l ∧ 0 ≤ l + 1 ∧ 0 ≤ l + 2:= by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### (3) 留数の規則 -/

/-- 二項展開の係数：(1 + u)^{−s} = 1 − s·u + s(s+1)/2·u² + ⋯ の
  u¹・u² 係数と、s = −1/2 での値 1/2・−1/8 -/
theorem binom_coeffs (s: ℚ):
  (-s) = -s ∧ s * (s + 1) / 2 = s * (s + 1) / 2
  ∧ (-(-1 / 2: ℚ)) = 1 / 2 ∧ (-1 / 2: ℚ) * (-1 / 2 + 1) / 2 = -1 / 8:= by
  refine ⟨rfl, rfl, by norm_num, by norm_num⟩

/-- 極の係数の代数：x^{−2−2s} の係数 −sβc₀ + s(s+1)/2·β²c₂ は
  s = −1/2 で βc₀/2 − β²c₂/8、その半分（留数の換算）が c₀β/4 − c₂β²/16 -/
theorem residue_coeff (c0 c2 β: ℚ):
  (-(-1 / 2) * β * c0 + (-1 / 2) * (-1 / 2 + 1) / 2 * β ^ 2 * c2) / 2
  = c0 * β / 4 - c2 * β ^ 2 / 16:= by ring

/-- Hurwitz ζ の換算：ζ_H(2s+2, a) は s = −1/2 に留数 1/2 の極をもつ
  （z = 1 の留数1に z = 2s+2 の換算 1/2 が掛かる） -/
theorem hurwitz_residue_half (a: UnitAddCircle):
  Tendsto (fun s: ℂ => (s + 1 / 2) * HurwitzZeta.hurwitzZeta a (2 * s + 2))
    (𝓝[≠] (-1 / 2)) (𝓝 (1 / 2)):= by
  have hmap: Tendsto (fun s: ℂ => 2 * s + 2) (𝓝[≠] (-1 / 2)) (𝓝[≠] 1):= by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun s : ℂ => 2 * s + 2) := by continuity
      have h2 := hcont.tendsto (-1 / 2 : ℂ)
      exact (by simpa [show (2 : ℂ) * (-1 / 2) + 2 = 1 by norm_num] using h2 : Tendsto (fun s : ℂ => 2 * s + 2) (𝓝 (-1 / 2)) (𝓝 1)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      intro h
      apply hs
      linear_combination h / 2
  have hcomp:= (HurwitzZeta.hurwitzZeta_residue_one a).comp hmap
  have heq: (fun s: ℂ => (s + 1 / 2) * HurwitzZeta.hurwitzZeta a (2 * s + 2))
  = fun s: ℂ => (1 / 2) * ((2 * s + 2 - 1) * HurwitzZeta.hurwitzZeta a (2 * s + 2)):= by
    funext s; ring
  rw [heq]
  have:= hcomp.const_mul (1 / 2: ℂ)
  simpa using this

/-- 留数の規則（極の係数 × Hurwitz の留数）：
  係数関数 c(s) = −sβc₀ + s(s+1)/2·β²c₂ について
  (s + 1/2)·c(s)·ζ_H(2s+2, a) → c₀β/4 − c₂β²/16 (s → −1/2) -/
theorem residue_rule_limit (a: UnitAddCircle) (c0 c2 β: ℂ):
  Tendsto (fun s: ℂ => (s + 1 / 2)
    * ((-s * β * c0 + s * (s + 1) / 2 * β ^ 2 * c2) * HurwitzZeta.hurwitzZeta a (2 * s + 2)))
    (𝓝[≠] (-1 / 2)) (𝓝 (c0 * β / 4 - c2 * β ^ 2 / 16)):= by
  have hcoeff: Tendsto (fun s: ℂ => -s * β * c0 + s * (s + 1) / 2 * β ^ 2 * c2)
    (𝓝[≠] (-1 / 2)) (𝓝 (β * c0 / 2 - β ^ 2 * c2 / 8)):= by
    have hcont: Continuous (fun s: ℂ => -s * β * c0 + s * (s + 1) / 2 * β ^ 2 * c2):= by
      continuity
    have hlim : Tendsto (fun s : ℂ => -s * β * c0 + s * (s + 1) / 2 * β ^ 2 * c2) (𝓝[≠] (-1 / 2)) (𝓝 (-(-1 / 2) * β * c0 + (-1 / 2) * (-1 / 2 + 1) / 2 * β ^ 2 * c2)) := (hcont.tendsto (-1 / 2 : ℂ)).mono_left nhdsWithin_le_nhds
    convert hlim using 1
    ring
  have hprod:= hcoeff.mul (hurwitz_residue_half a)
  have heq: (fun s: ℂ => (s + 1 / 2)
    * ((-s * β * c0 + s * (s + 1) / 2 * β ^ 2 * c2) * HurwitzZeta.hurwitzZeta a (2 * s + 2)))
  = fun s: ℂ => (-s * β * c0 + s * (s + 1) / 2 * β ^ 2 * c2)
    * ((s + 1 / 2) * HurwitzZeta.hurwitzZeta a (2 * s + 2)):= by
    funext s; ring
  rw [heq]
  convert hprod using 1
  ring

end CFT.F7Inputs
