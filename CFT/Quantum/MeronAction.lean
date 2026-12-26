import CFT.Quantum.MeronSpectrum

/-!
# メロンの背景のまわりの Yang–Mills の作用の二次の変分（V.7′ の部品）

静的な宇宙 ℝ × S³ の SU(2) 場。N は S³ の上の su(2) 値の関数の空間で、使う性質だけを `Fields` に並べる：
左不変な枠の微分 X_i、括弧 br、不変な内積の積分 P、定数の切断 e_i（[e_i, e_j] = 2ε_ijk e_k、X_i e_j = 0）。
接続 A_i の磁場は 𝔅₃ = X₁A₂ − X₂A₁ − 2A₃ + [A₁, A₂]（巡回）。メロンは A_i = ½e_i。
A_i = ½e_i + s a_i を代入し、背景ゲージの固定項を足すと、s の一次の項は 0（メロンは方程式をみたす）で、
二次の項は ½⟨a, L₁a⟩（空間成分）、−½⟨a₀, L₀a₀⟩（時間成分）になる。L₀・L₁ は `MeronSpectrum` の作用素。
-/

namespace CFT.MeronAction

open CFT.MeronSpectrum

/-- 場の空間の性質（定義） -/
structure Fields (N : Type*) [AddCommGroup N] [Module ℂ N] where
  X1 : Module.End ℂ N
  X2 : Module.End ℂ N
  X3 : Module.End ℂ N
  br : N →ₗ[ℂ] N →ₗ[ℂ] N
  P : N →ₗ[ℂ] N →ₗ[ℂ] ℂ
  e1 : N
  e2 : N
  e3 : N
  symm : ∀ u v, P u v = P v u
  skew : ∀ u v, br u v = -br v u
  inv : ∀ u v w, P (br u v) w = P u (br v w)
  ibp1 : ∀ u v, P (X1 u) v = -P u (X1 v)
  ibp2 : ∀ u v, P (X2 u) v = -P u (X2 v)
  ibp3 : ∀ u v, P (X3 u) v = -P u (X3 v)
  br12 : br e1 e2 = (2 : ℂ) • e3
  br23 : br e2 e3 = (2 : ℂ) • e1
  br31 : br e3 e1 = (2 : ℂ) • e2
  const : X1 e1 = 0 ∧ X1 e2 = 0 ∧ X1 e3 = 0 ∧ X2 e1 = 0 ∧ X2 e2 = 0 ∧ X2 e3 = 0 ∧ X3 e1 = 0 ∧ X3 e2 = 0 ∧ X3 e3 = 0

variable {N : Type*} [AddCommGroup N] [Module ℂ N] (Φ : Fields N)

namespace Fields

/-- 磁場（定義）：接続 (A₁, A₂, A₃) の曲率の枠の成分 -/
def B1 (A1 A2 A3 : N) : N := Φ.X2 A3 - Φ.X3 A2 - (2 : ℂ) • A1 + Φ.br A2 A3
def B2 (A1 A2 A3 : N) : N := Φ.X3 A1 - Φ.X1 A3 - (2 : ℂ) • A2 + Φ.br A3 A1
def B3 (A1 A2 A3 : N) : N := Φ.X1 A2 - Φ.X2 A1 - (2 : ℂ) • A3 + Φ.br A1 A2

/-- 磁場のエネルギー（定義、g = 1）：½Σ⟨𝔅_i, 𝔅_i⟩ -/
noncomputable def mag (A1 A2 A3 : N) : ℂ :=
  1 / 2 * (Φ.P (Φ.B1 A1 A2 A3) (Φ.B1 A1 A2 A3) + Φ.P (Φ.B2 A1 A2 A3) (Φ.B2 A1 A2 A3) + Φ.P (Φ.B3 A1 A2 A3) (Φ.B3 A1 A2 A3))

/-- メロンの共変微分 D_i = X_i + ½[e_i, ·]（定義） -/
noncomputable def D1 : Module.End ℂ N := Φ.X1 + (1 / 2 : ℂ) • Φ.br Φ.e1
noncomputable def D2 : Module.End ℂ N := Φ.X2 + (1 / 2 : ℂ) • Φ.br Φ.e2
noncomputable def D3 : Module.End ℂ N := Φ.X3 + (1 / 2 : ℂ) • Φ.br Φ.e3

theorem br_skewP (e u v : N) : Φ.P (Φ.br e u) v = -Φ.P u (Φ.br e v) := by
  rw [Φ.skew e u, map_neg, LinearMap.neg_apply, Φ.inv]

theorem D1_ibp (u v : N) : Φ.P (Φ.D1 u) v = -Φ.P u (Φ.D1 v) := by
  simp only [D1, LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, smul_eq_mul]
  linear_combination Φ.ibp1 u v + 1 / 2 * Φ.br_skewP Φ.e1 u v
theorem D2_ibp (u v : N) : Φ.P (Φ.D2 u) v = -Φ.P u (Φ.D2 v) := by
  simp only [D2, LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, smul_eq_mul]
  linear_combination Φ.ibp2 u v + 1 / 2 * Φ.br_skewP Φ.e2 u v
theorem D3_ibp (u v : N) : Φ.P (Φ.D3 u) v = -Φ.P u (Φ.D3 v) := by
  simp only [D3, LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, smul_eq_mul]
  linear_combination Φ.ibp3 u v + 1 / 2 * Φ.br_skewP Φ.e3 u v

/-- curl_D（定義） -/
noncomputable def c1 (a1 a2 a3 : N) : N := Φ.D2 a3 - Φ.D3 a2 - (2 : ℂ) • a1
noncomputable def c2 (a1 a2 a3 : N) : N := Φ.D3 a1 - Φ.D1 a3 - (2 : ℂ) • a2
noncomputable def c3 (a1 a2 a3 : N) : N := Φ.D1 a2 - Φ.D2 a1 - (2 : ℂ) • a3

/-- 背景の発散 Σ D_i a_i（定義） -/
noncomputable def dv (a1 a2 a3 : N) : N := Φ.D1 a1 + Φ.D2 a2 + Φ.D3 a3

/-- 定理（中）：A = ½e + s a の磁場は −½e_i + s (curl_D a)_i + s² [a, a]_i -/
theorem B_expand (a1 a2 a3 : N) (s : ℂ) :
    Φ.B1 ((1 / 2 : ℂ) • Φ.e1 + s • a1) ((1 / 2 : ℂ) • Φ.e2 + s • a2) ((1 / 2 : ℂ) • Φ.e3 + s • a3)
        = (-(1 / 2) : ℂ) • Φ.e1 + s • Φ.c1 a1 a2 a3 + s ^ 2 • Φ.br a2 a3 ∧
    Φ.B2 ((1 / 2 : ℂ) • Φ.e1 + s • a1) ((1 / 2 : ℂ) • Φ.e2 + s • a2) ((1 / 2 : ℂ) • Φ.e3 + s • a3)
        = (-(1 / 2) : ℂ) • Φ.e2 + s • Φ.c2 a1 a2 a3 + s ^ 2 • Φ.br a3 a1 ∧
    Φ.B3 ((1 / 2 : ℂ) • Φ.e1 + s • a1) ((1 / 2 : ℂ) • Φ.e2 + s • a2) ((1 / 2 : ℂ) • Φ.e3 + s • a3)
        = (-(1 / 2) : ℂ) • Φ.e3 + s • Φ.c3 a1 a2 a3 + s ^ 2 • Φ.br a1 a2 := by
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := Φ.const
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [B1, B2, B3, c1, c2, c3, D1, D2, D3, map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply, h11, h12, h13, h21, h22, h23,
      h31, h32, h33, Φ.br12, Φ.br23, Φ.br31, Φ.skew a1 Φ.e2, Φ.skew a1 Φ.e3, Φ.skew a2 Φ.e1, Φ.skew a2 Φ.e3, Φ.skew a3 Φ.e1, Φ.skew a3 Φ.e2] <;>
    module

/-- L₁a の成分（定義）：curl_D(curl_D a) − D_i(D·a) + (ℛa)_i、(ℛa)₁ = ½[e₃, a₂] − ½[e₂, a₃] -/
noncomputable def l1 (a1 a2 a3 : N) : N := Φ.c1 (Φ.c1 a1 a2 a3) (Φ.c2 a1 a2 a3) (Φ.c3 a1 a2 a3) - Φ.D1 (Φ.dv a1 a2 a3)
  + (1 / 2 : ℂ) • Φ.br Φ.e3 a2 - (1 / 2 : ℂ) • Φ.br Φ.e2 a3
noncomputable def l2 (a1 a2 a3 : N) : N := Φ.c2 (Φ.c1 a1 a2 a3) (Φ.c2 a1 a2 a3) (Φ.c3 a1 a2 a3) - Φ.D2 (Φ.dv a1 a2 a3)
  + (1 / 2 : ℂ) • Φ.br Φ.e1 a3 - (1 / 2 : ℂ) • Φ.br Φ.e3 a1
noncomputable def l3 (a1 a2 a3 : N) : N := Φ.c3 (Φ.c1 a1 a2 a3) (Φ.c2 a1 a2 a3) (Φ.c3 a1 a2 a3) - Φ.D3 (Φ.dv a1 a2 a3)
  + (1 / 2 : ℂ) • Φ.br Φ.e2 a1 - (1 / 2 : ℂ) • Φ.br Φ.e1 a2

/-- 補題（重）：二次の項 -/
theorem quad (a1 a2 a3 : N) :
    Φ.P (Φ.c1 a1 a2 a3) (Φ.c1 a1 a2 a3) + Φ.P (Φ.c2 a1 a2 a3) (Φ.c2 a1 a2 a3) + Φ.P (Φ.c3 a1 a2 a3) (Φ.c3 a1 a2 a3)
      - (Φ.P Φ.e1 (Φ.br a2 a3) + Φ.P Φ.e2 (Φ.br a3 a1) + Φ.P Φ.e3 (Φ.br a1 a2)) + Φ.P (Φ.dv a1 a2 a3) (Φ.dv a1 a2 a3)
      = Φ.P a1 (Φ.l1 a1 a2 a3) + Φ.P a2 (Φ.l2 a1 a2 a3) + Φ.P a3 (Φ.l3 a1 a2 a3) := by
  have k : ∀ e u v : N, Φ.P u (Φ.br e v) = -Φ.P e (Φ.br u v) := fun e u v => by rw [← Φ.inv e u v, Φ.br_skewP, neg_neg]
  have k' : ∀ e u v : N, Φ.P u (Φ.br e v) = Φ.P e (Φ.br v u) := fun e u v => by rw [k, Φ.skew u v, map_neg, neg_neg]
  unfold l1 l2 l3
  generalize hC1 : Φ.c1 a1 a2 a3 = C1
  generalize hC2 : Φ.c2 a1 a2 a3 = C2
  generalize hC3 : Φ.c3 a1 a2 a3 = C3
  generalize hV : Φ.dv a1 a2 a3 = V
  have f1 : Φ.P C1 C1 = Φ.P (Φ.D2 a3) C1 - Φ.P (Φ.D3 a2) C1 - 2 * Φ.P a1 C1 := by
    conv_lhs => rw [← hC1]
    rw [hC1]; simp only [c1, map_sub, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have f2 : Φ.P C2 C2 = Φ.P (Φ.D3 a1) C2 - Φ.P (Φ.D1 a3) C2 - 2 * Φ.P a2 C2 := by
    conv_lhs => rw [← hC2]
    rw [hC2]; simp only [c2, map_sub, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have f3 : Φ.P C3 C3 = Φ.P (Φ.D1 a2) C3 - Φ.P (Φ.D2 a1) C3 - 2 * Φ.P a3 C3 := by
    conv_lhs => rw [← hC3]
    rw [hC3]; simp only [c3, map_sub, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have f4 : Φ.P V V = Φ.P (Φ.D1 a1) V + Φ.P (Φ.D2 a2) V + Φ.P (Φ.D3 a3) V := by
    conv_lhs => rw [← hV]
    rw [hV]; simp only [dv, map_add, LinearMap.add_apply]
  rw [f1, f2, f3, f4]
  simp only [c1, c2, c3, map_add, map_sub, _root_.map_smul, smul_eq_mul, Φ.D1_ibp, Φ.D2_ibp, Φ.D3_ibp]
  linear_combination (-(1 / 2) : ℂ) * k Φ.e3 a1 a2 + 1 / 2 * k' Φ.e2 a1 a3 - 1 / 2 * k Φ.e1 a2 a3 + 1 / 2 * k' Φ.e3 a2 a1
    - 1 / 2 * k Φ.e2 a3 a1 + 1 / 2 * k' Φ.e1 a3 a2

/-- 補題（中）：一次の項は 0（メロンは静的な Yang–Mills の方程式をみたす） -/
theorem linear_zero (a1 a2 a3 : N) :
    Φ.P Φ.e1 (Φ.c1 a1 a2 a3) + Φ.P Φ.e2 (Φ.c2 a1 a2 a3) + Φ.P Φ.e3 (Φ.c3 a1 a2 a3) = 0 := by
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := Φ.const
  have g1 : ∀ v u, Φ.P u (Φ.D1 v) = -Φ.P (Φ.D1 u) v := fun v u => by rw [Φ.D1_ibp, neg_neg]
  have g2 : ∀ v u, Φ.P u (Φ.D2 v) = -Φ.P (Φ.D2 u) v := fun v u => by rw [Φ.D2_ibp, neg_neg]
  have g3 : ∀ v u, Φ.P u (Φ.D3 v) = -Φ.P (Φ.D3 u) v := fun v u => by rw [Φ.D3_ibp, neg_neg]
  simp only [c1, c2, c3, map_sub, _root_.map_smul, smul_eq_mul, g1, g2, g3]
  simp only [D1, D2, D3, LinearMap.add_apply, LinearMap.smul_apply, h12, h13, h21, h23, h31, h32, zero_add, Φ.br12, Φ.br23, Φ.br31,
    Φ.skew Φ.e2 Φ.e1, Φ.skew Φ.e3 Φ.e2, Φ.skew Φ.e1 Φ.e3, map_neg, _root_.map_smul, LinearMap.neg_apply, smul_eq_mul]
  ring

/-- 定理（重・主）：磁場のエネルギーに背景ゲージの項 ½s²|D·a|² を足したものは、s について
    E₀ + ½s²⟨a, L₁a⟩ + s³C₃ + s⁴C₄。一次の項はない -/
theorem mag_expand (a1 a2 a3 : N) (s : ℂ) :
    Φ.mag ((1 / 2 : ℂ) • Φ.e1 + s • a1) ((1 / 2 : ℂ) • Φ.e2 + s • a2) ((1 / 2 : ℂ) • Φ.e3 + s • a3) + 1 / 2 * s ^ 2 * Φ.P (Φ.dv a1 a2 a3) (Φ.dv a1 a2 a3)
      = 1 / 8 * (Φ.P Φ.e1 Φ.e1 + Φ.P Φ.e2 Φ.e2 + Φ.P Φ.e3 Φ.e3)
        + 1 / 2 * s ^ 2 * (Φ.P a1 (Φ.l1 a1 a2 a3) + Φ.P a2 (Φ.l2 a1 a2 a3) + Φ.P a3 (Φ.l3 a1 a2 a3))
        + s ^ 3 * (Φ.P (Φ.c1 a1 a2 a3) (Φ.br a2 a3) + Φ.P (Φ.c2 a1 a2 a3) (Φ.br a3 a1) + Φ.P (Φ.c3 a1 a2 a3) (Φ.br a1 a2))
        + s ^ 4 * (1 / 2 * (Φ.P (Φ.br a2 a3) (Φ.br a2 a3) + Φ.P (Φ.br a3 a1) (Φ.br a3 a1) + Φ.P (Φ.br a1 a2) (Φ.br a1 a2))) := by
  obtain ⟨b1, b2, b3⟩ := Φ.B_expand a1 a2 a3 s
  have q := Φ.quad a1 a2 a3
  have l := Φ.linear_zero a1 a2 a3
  unfold mag
  rw [b1, b2, b3]
  generalize Φ.c1 a1 a2 a3 = C1 at *
  generalize Φ.c2 a1 a2 a3 = C2 at *
  generalize Φ.c3 a1 a2 a3 = C3 at *
  simp only [map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Φ.symm C1 Φ.e1, Φ.symm C2 Φ.e2, Φ.symm C3 Φ.e3,
    Φ.symm (Φ.br a2 a3) Φ.e1, Φ.symm (Φ.br a3 a1) Φ.e2, Φ.symm (Φ.br a1 a2) Φ.e3, Φ.symm (Φ.br a2 a3) C1, Φ.symm (Φ.br a3 a1) C2, Φ.symm (Φ.br a1 a2) C3]
  linear_combination (1 / 2 * s ^ 2) * q - (1 / 2 * s) * l

/-- L₀ = −Σ D_i²（定義） -/
noncomputable def l0 (u : N) : N := -(Φ.D1 (Φ.D1 u) + Φ.D2 (Φ.D2 u) + Φ.D3 (Φ.D3 u))

/-- 電場（定義）：F_{0i} = ∂_t A_i − (X_i A₀ + [A_i, A₀])。v = ∂_t A_i、z = A₀ -/
def el (X : Module.End ℂ N) (A v z : N) : N := v - (X z + Φ.br A z)

/-- ラグランジアン（定義、g = 1）：½|電場|² − 磁場のエネルギー − ½|χ|²、χ = −∂_t a₀ + D·a（背景ファインマンゲージ） -/
noncomputable def lag (a1 a2 a3 v1 v2 v3 z w : N) (s : ℂ) : ℂ :=
  1 / 2 * (Φ.P (Φ.el Φ.X1 ((1 / 2 : ℂ) • Φ.e1 + s • a1) (s • v1) (s • z)) (Φ.el Φ.X1 ((1 / 2 : ℂ) • Φ.e1 + s • a1) (s • v1) (s • z))
      + Φ.P (Φ.el Φ.X2 ((1 / 2 : ℂ) • Φ.e2 + s • a2) (s • v2) (s • z)) (Φ.el Φ.X2 ((1 / 2 : ℂ) • Φ.e2 + s • a2) (s • v2) (s • z))
      + Φ.P (Φ.el Φ.X3 ((1 / 2 : ℂ) • Φ.e3 + s • a3) (s • v3) (s • z)) (Φ.el Φ.X3 ((1 / 2 : ℂ) • Φ.e3 + s • a3) (s • v3) (s • z)))
    - Φ.mag ((1 / 2 : ℂ) • Φ.e1 + s • a1) ((1 / 2 : ℂ) • Φ.e2 + s • a2) ((1 / 2 : ℂ) • Φ.e3 + s • a3)
    - 1 / 2 * Φ.P (s • (Φ.dv a1 a2 a3 - w)) (s • (Φ.dv a1 a2 a3 - w))

set_option maxHeartbeats 1000000 in
/-- 定理（重・主）：Yang–Mills のラグランジアンの二次の変分（背景ファインマンゲージ）。v = ∂_t a、w = ∂_t a₀、z = a₀ のとき、s² の係数は
    ½|∂_t a|² − ½⟨a, L₁a⟩ − (½|∂_t a₀|² − ½⟨a₀, L₀a₀⟩) + 時間の全微分 ∂_t⟨D·a, a₀⟩。一次の項はない -/
theorem lag_expand (a1 a2 a3 v1 v2 v3 z w : N) : ∃ C3 C4 : ℂ, ∀ s : ℂ, Φ.lag a1 a2 a3 v1 v2 v3 z w s
    = -(1 / 8 * (Φ.P Φ.e1 Φ.e1 + Φ.P Φ.e2 Φ.e2 + Φ.P Φ.e3 Φ.e3))
      + s ^ 2 * (1 / 2 * (Φ.P v1 v1 + Φ.P v2 v2 + Φ.P v3 v3) - 1 / 2 * (Φ.P a1 (Φ.l1 a1 a2 a3) + Φ.P a2 (Φ.l2 a1 a2 a3) + Φ.P a3 (Φ.l3 a1 a2 a3))
        - (1 / 2 * Φ.P w w - 1 / 2 * Φ.P z (Φ.l0 z)) + (Φ.P (Φ.dv v1 v2 v3) z + Φ.P (Φ.dv a1 a2 a3) w))
      + s ^ 3 * C3 + s ^ 4 * C4 := by
  have e : ∀ (X : Module.End ℂ N) (e a v : N) (s : ℂ), Φ.el X ((1 / 2 : ℂ) • e + s • a) (s • v) (s • z)
      = s • (v - (X + (1 / 2 : ℂ) • Φ.br e) z) - s ^ 2 • Φ.br a z := fun X e a v s => by
    simp only [el, map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    module
  have m := fun s => Φ.mag_expand a1 a2 a3 s
  have i1 := Φ.D1_ibp v1 z
  have i2 := Φ.D2_ibp v2 z
  have i3 := Φ.D3_ibp v3 z
  have j1 := Φ.D1_ibp z (Φ.D1 z)
  have j2 := Φ.D2_ibp z (Φ.D2 z)
  have j3 := Φ.D3_ibp z (Φ.D3 z)
  refine ⟨-(Φ.P v1 (Φ.br a1 z) - Φ.P (Φ.D1 z) (Φ.br a1 z) + (Φ.P v2 (Φ.br a2 z) - Φ.P (Φ.D2 z) (Φ.br a2 z)) + (Φ.P v3 (Φ.br a3 z) - Φ.P (Φ.D3 z) (Φ.br a3 z)))
      - (Φ.P (Φ.c1 a1 a2 a3) (Φ.br a2 a3) + Φ.P (Φ.c2 a1 a2 a3) (Φ.br a3 a1) + Φ.P (Φ.c3 a1 a2 a3) (Φ.br a1 a2)),
    1 / 2 * (Φ.P (Φ.br a1 z) (Φ.br a1 z) + Φ.P (Φ.br a2 z) (Φ.br a2 z) + Φ.P (Φ.br a3 z) (Φ.br a3 z))
      - 1 / 2 * (Φ.P (Φ.br a2 a3) (Φ.br a2 a3) + Φ.P (Φ.br a3 a1) (Φ.br a3 a1) + Φ.P (Φ.br a1 a2) (Φ.br a1 a2)), fun s => ?_⟩
  · unfold lag
    rw [e, e, e, show Φ.X1 + (1 / 2 : ℂ) • Φ.br Φ.e1 = Φ.D1 from rfl, show Φ.X2 + (1 / 2 : ℂ) • Φ.br Φ.e2 = Φ.D2 from rfl,
      show Φ.X3 + (1 / 2 : ℂ) • Φ.br Φ.e3 = Φ.D3 from rfl, eq_sub_of_add_eq (m s)]
    have dvv : Φ.P (Φ.dv v1 v2 v3) z = Φ.P (Φ.D1 v1) z + Φ.P (Φ.D2 v2) z + Φ.P (Φ.D3 v3) z := by simp only [dv, map_add, LinearMap.add_apply]
    have lz : Φ.P z (Φ.l0 z) = -(Φ.P z (Φ.D1 (Φ.D1 z)) + Φ.P z (Φ.D2 (Φ.D2 z)) + Φ.P z (Φ.D3 (Φ.D3 z))) := by simp only [l0, map_neg, map_add]
    rw [dvv, lz, i1, i2, i3]
    generalize Φ.dv a1 a2 a3 = V
    simp only [map_sub, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Φ.symm (Φ.D1 z) v1, Φ.symm (Φ.D2 z) v2,
      Φ.symm (Φ.D3 z) v3, Φ.symm w V, j1, j2, j3, Φ.symm (Φ.br a1 z) v1, Φ.symm (Φ.br a2 z) v2,
      Φ.symm (Φ.br a3 z) v3, Φ.symm (Φ.br a1 z) (Φ.D1 z), Φ.symm (Φ.br a2 z) (Φ.D2 z), Φ.symm (Φ.br a3 z) (Φ.D3 z)]
    ring

/-- 定理（易）：ゴーストの作用素。ゲージ変換 δa₀ = ċ、δa_i = D_i c で、固定項 χ = −∂_t a₀ + D·a の変化は −(∂_t²c + L₀c) -/
theorem ghost (c cdd : N) : -cdd + Φ.dv (Φ.D1 c) (Φ.D2 c) (Φ.D3 c) = -(cdd + Φ.l0 c) := by
  simp only [dv, l0]; abel

/-! ### `MeronSpectrum` の作用素との一致 -/

set_option maxHeartbeats 2000000 in
/-- 定理（中・主）：L₀ と L₁ は `MeronSpectrum` の行列の形（2D_i = 2X_i + A_i、A_i = [e_i, ·]）と同じ -/
theorem operators (a1 a2 a3 : N) :
    (∀ u, (4 : ℂ) • Φ.l0 u = -((2 * Φ.X1 + Φ.br Φ.e1) ((2 * Φ.X1 + Φ.br Φ.e1) u) + (2 * Φ.X2 + Φ.br Φ.e2) ((2 * Φ.X2 + Φ.br Φ.e2) u)
      + (2 * Φ.X3 + Φ.br Φ.e3) ((2 * Φ.X3 + Φ.br Φ.e3) u))) ∧
    (∀ hX : Su2 Φ.X1 Φ.X2 Φ.X3, Su2 (Φ.br Φ.e1 : Module.End ℂ N) (Φ.br Φ.e2) (Φ.br Φ.e3) →
      (∀ u, Φ.X1 (Φ.br Φ.e2 u) = Φ.br Φ.e2 (Φ.X1 u)) → (∀ u, Φ.X2 (Φ.br Φ.e1 u) = Φ.br Φ.e1 (Φ.X2 u)) →
      (∀ u, Φ.X2 (Φ.br Φ.e3 u) = Φ.br Φ.e3 (Φ.X2 u)) → (∀ u, Φ.X3 (Φ.br Φ.e2 u) = Φ.br Φ.e2 (Φ.X3 u)) →
      (∀ u, Φ.X3 (Φ.br Φ.e1 u) = Φ.br Φ.e1 (Φ.X3 u)) → (∀ u, Φ.X1 (Φ.br Φ.e3 u) = Φ.br Φ.e3 (Φ.X1 u)) →
      act (fun d c => sqE (curlE Φ.X1 Φ.X2 Φ.X3 (Φ.br Φ.e1) (Φ.br Φ.e2) (Φ.br Φ.e3)) d c - gradDiv Φ.X1 Φ.X2 Φ.X3 (Φ.br Φ.e1) (Φ.br Φ.e2) (Φ.br Φ.e3) d c
        + curvF Φ.X1 Φ.X2 Φ.X3 (Φ.br Φ.e1) (Φ.br Φ.e2) (Φ.br Φ.e3) d c) ![a1, a2, a3]
      = (4 : ℂ) • ![Φ.l1 a1 a2 a3, Φ.l2 a1 a2 a3, Φ.l3 a1 a2 a3]) := by
  have t : ∀ (X A : Module.End ℂ N) u, (2 * X + A) u = (2 : ℂ) • (X + (1 / 2 : ℂ) • A) u := fun X A u => by
    have h : (2 * X) u = (2 : ℂ) • X u := two_end (X u)
    rw [LinearMap.add_apply, h, LinearMap.add_apply, LinearMap.smul_apply]
    module
  refine ⟨fun u => ?_, fun hX hA c12 c21 c23 c32 c31 c13 => ?_⟩
  · simp only [t, _root_.map_smul, l0, D1, D2, D3]
    module
  · have f4 : ∀ w : N, (4 : Module.End ℂ N) w = (4 : ℂ) • w := fun w => CFT.Sl2Strings.four_app w
    -- 曲率：[D_b, D_d] − 2ε D = −½ε A
    have r12 : ∀ u, Φ.D1 (Φ.D2 u) - Φ.D2 (Φ.D1 u) = (2 : ℂ) • Φ.D3 u - (1 / 2 : ℂ) • Φ.br Φ.e3 u := fun u => by
      have h1 := LinearMap.congr_fun hX.r12 u
      have h2 := LinearMap.congr_fun hA.r12 u
      simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end] at h1 h2
      rw [sub_eq_iff_eq_add] at h1 h2
      simp only [D1, D2, D3, LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, c12, c21, h1, h2]
      module
    have r23 : ∀ u, Φ.D2 (Φ.D3 u) - Φ.D3 (Φ.D2 u) = (2 : ℂ) • Φ.D1 u - (1 / 2 : ℂ) • Φ.br Φ.e1 u := fun u => by
      have h1 := LinearMap.congr_fun hX.r23 u
      have h2 := LinearMap.congr_fun hA.r23 u
      simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end] at h1 h2
      rw [sub_eq_iff_eq_add] at h1 h2
      simp only [D1, D2, D3, LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, c23, c32, h1, h2]
      module
    have r31 : ∀ u, Φ.D3 (Φ.D1 u) - Φ.D1 (Φ.D3 u) = (2 : ℂ) • Φ.D2 u - (1 / 2 : ℂ) • Φ.br Φ.e2 u := fun u => by
      have h1 := LinearMap.congr_fun hX.r31 u
      have h2 := LinearMap.congr_fun hA.r31 u
      simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end] at h1 h2
      rw [sub_eq_iff_eq_add] at h1 h2
      simp only [D1, D2, D3, LinearMap.add_apply, LinearMap.smul_apply, map_add, _root_.map_smul, c31, c13, h1, h2]
      module
    have tt1 : ∀ u, (2 * Φ.X1 + Φ.br Φ.e1) u = (2 : ℂ) • Φ.D1 u := t _ _
    have tt2 : ∀ u, (2 * Φ.X2 + Φ.br Φ.e2) u = (2 : ℂ) • Φ.D2 u := t _ _
    have tt3 : ∀ u, (2 * Φ.X3 + Φ.br Φ.e3) u = (2 : ℂ) • Φ.D3 u := t _ _
    have s12 : ∀ u, Φ.br Φ.e3 u = (4 : ℂ) • Φ.D3 u - (2 : ℂ) • (Φ.D1 (Φ.D2 u) - Φ.D2 (Φ.D1 u)) := fun u => by rw [r12]; module
    have s23 : ∀ u, Φ.br Φ.e1 u = (4 : ℂ) • Φ.D1 u - (2 : ℂ) • (Φ.D2 (Φ.D3 u) - Φ.D3 (Φ.D2 u)) := fun u => by rw [r23]; module
    have s31 : ∀ u, Φ.br Φ.e2 u = (4 : ℂ) • Φ.D2 u - (2 : ℂ) • (Φ.D3 (Φ.D1 u) - Φ.D1 (Φ.D3 u)) := fun u => by rw [r31]; module
    funext d
    rw [act_apply]
    fin_cases d
    · show _ = (4 : ℂ) • Φ.l1 a1 a2 a3
      simp [sqE, curlE, gradDiv, curvF, -LinearMap.add_apply, tt1, tt2, tt3, f4]
      simp only [l1, c1, c2, c3, dv, s12, s31, map_add, map_sub, _root_.map_smul]
      module
    · show _ = (4 : ℂ) • Φ.l2 a1 a2 a3
      simp [sqE, curlE, gradDiv, curvF, -LinearMap.add_apply, tt1, tt2, tt3, f4]
      simp only [l2, c1, c2, c3, dv, s12, s23, map_add, map_sub, _root_.map_smul]
      module
    · show _ = (4 : ℂ) • Φ.l3 a1 a2 a3
      simp [sqE, curlE, gradDiv, curvF, -LinearMap.add_apply, tt1, tt2, tt3, f4]
      simp only [l3, c1, c2, c3, dv, s23, s31, map_add, map_sub, _root_.map_smul]
      module

end Fields

end CFT.MeronAction
