/-
  鍵 K3（XII.3 の土台）：4 次元の so(3,1) の接続の自己双対の部分と、その曲率・拘束。

  M^A_B を so(3,1) の元（η_A M^A_B + η_B M^B_A = 0、η = diag(−1, 1, 1, 1)）として、自己双対の部分を
      M^a₍₊₎ = −½ ε_abc M^b_c + i M^a_0 （`sd`、a = 1, 2, 3）
  とおく。接続なら Γ^a + iK^a（Γ は回転、K はブースト）。
  * 曲率 R = dω + ω ∧ ω の自己双対の部分は、A = Γ + iK の曲率 F^a = dA^a + ½ε_abc A^b ∧ A^c に等しい（`sd_curv`）。
  * Riemann テンソルの対称性（二つの反対称と第一 Bianchi）をもつ R_ABCD について、F^a_CD を R の自己双対の部分とすると
      ε_abc F^a_bc = −2 G_00、 F^a_ab = i G_0b （`scalar_constraint`、`vector_constraint`）。
    したがって、自己双対の変数での拘束 ⇔ Einstein 方程式の 00 成分と 0b 成分（`constraints_iff`）。
  種類：定理（代数）。外部の定理は使わない。
-/
import CFT.Quantum.NeckSpinConnection
import CFT.Quantum.UniformEinsteinYangMills
import Mathlib.Data.Complex.Basic

namespace CFT.SelfDual4

open Complex hiding eta
open CFT.YMAnsatz CFT.NeckSpin

/-- 自己双対の部分 M^a₍₊₎ = −½ ε_abc M^b_c + i M^a_0（定義） -/
noncomputable def sd (M : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℂ :=
  ![((-(1 / 2) * (M 2 3 - M 3 2) : ℝ) : ℂ) + I * ((M 1 0 : ℝ) : ℂ),
    ((-(1 / 2) * (M 3 1 - M 1 3) : ℝ) : ℂ) + I * ((M 2 0 : ℝ) : ℂ),
    ((-(1 / 2) * (M 1 2 - M 2 1) : ℝ) : ℂ) + I * ((M 3 0 : ℝ) : ℂ)]

/-- `sd` は ε_abc で書いた式に等しい -/
theorem sd_eps (M : Fin 4 → Fin 4 → ℝ) (a : Fin 3) :
    sd M a = ((-(1 / 2) * ∑ b : Fin 3, ∑ c : Fin 3, eps a b c * M b.succ c.succ : ℝ) : ℂ)
      + I * ((M a.succ 0 : ℝ) : ℂ) := by
  simp only [Fin.sum_univ_three]
  fin_cases a
  · show _ = ((-(1 / 2) * (0 * M 1 1 + 0 * M 1 2 + 0 * M 1 3 + (0 * M 2 1 + 0 * M 2 2 + 1 * M 2 3)
      + (0 * M 3 1 + -1 * M 3 2 + 0 * M 3 3)) : ℝ) : ℂ) + I * ((M 1 0 : ℝ) : ℂ)
    show ((-(1 / 2) * (M 2 3 - M 3 2) : ℝ) : ℂ) + I * ((M 1 0 : ℝ) : ℂ) = _
    push_cast
    ring
  · show _ = ((-(1 / 2) * (0 * M 1 1 + 0 * M 1 2 + -1 * M 1 3 + (0 * M 2 1 + 0 * M 2 2 + 0 * M 2 3)
      + (1 * M 3 1 + 0 * M 3 2 + 0 * M 3 3)) : ℝ) : ℂ) + I * ((M 2 0 : ℝ) : ℂ)
    show ((-(1 / 2) * (M 3 1 - M 1 3) : ℝ) : ℂ) + I * ((M 2 0 : ℝ) : ℂ) = _
    push_cast
    ring
  · show _ = ((-(1 / 2) * (0 * M 1 1 + 1 * M 1 2 + 0 * M 1 3 + (-1 * M 2 1 + 0 * M 2 2 + 0 * M 2 3)
      + (0 * M 3 1 + 0 * M 3 2 + 0 * M 3 3)) : ℝ) : ℂ) + I * ((M 3 0 : ℝ) : ℂ)
    show ((-(1 / 2) * (M 1 2 - M 2 1) : ℝ) : ℂ) + I * ((M 3 0 : ℝ) : ℂ) = _
    push_cast
    ring

/-- 複素の外積 (u × v)^a = ε_abc u^b v^c（定義） -/
noncomputable def ccr (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- so(3,1) の元であること（定義） -/
def IsSo (u : Fin 4 → Fin 4 → ℝ) : Prop := ∀ A B, eta A * u A B + eta B * u B A = 0

/-- so(3,1) の元の成分の関係 -/
theorem so_table {u : Fin 4 → Fin 4 → ℝ} (h : IsSo u) :
    (u 0 0 = 0 ∧ u 1 1 = 0 ∧ u 2 2 = 0 ∧ u 3 3 = 0) ∧ (u 0 1 = u 1 0 ∧ u 0 2 = u 2 0 ∧ u 0 3 = u 3 0) ∧
      (u 2 1 = -u 1 2 ∧ u 3 1 = -u 1 3 ∧ u 3 2 = -u 2 3) := by
  have a00 : (-1 : ℝ) * u 0 0 + -1 * u 0 0 = 0 := h 0 0
  have a11 : (1 : ℝ) * u 1 1 + 1 * u 1 1 = 0 := h 1 1
  have a22 : (1 : ℝ) * u 2 2 + 1 * u 2 2 = 0 := h 2 2
  have a33 : (1 : ℝ) * u 3 3 + 1 * u 3 3 = 0 := h 3 3
  have a01 : (-1 : ℝ) * u 0 1 + 1 * u 1 0 = 0 := h 0 1
  have a02 : (-1 : ℝ) * u 0 2 + 1 * u 2 0 = 0 := h 0 2
  have a03 : (-1 : ℝ) * u 0 3 + 1 * u 3 0 = 0 := h 0 3
  have a12 : (1 : ℝ) * u 1 2 + 1 * u 2 1 = 0 := h 1 2
  have a13 : (1 : ℝ) * u 1 3 + 1 * u 3 1 = 0 := h 1 3
  have a23 : (1 : ℝ) * u 2 3 + 1 * u 3 2 = 0 := h 2 3
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

/-- 種類：定理（重）。曲率の自己双対の部分 = 自己双対の接続の曲率（1 点、添字 μ, ν を固定した形）。
    a, b は ∂_μω_ν, ∂_νω_μ、u, v は ω_μ, ω_ν。仮定：u, v は so(3,1) の元 -/
theorem sd_curv {u v : Fin 4 → Fin 4 → ℝ} (hu : IsSo u) (hv : IsSo v) (a b : Fin 4 → Fin 4 → ℝ) (i : Fin 3) :
    sd (fun A B => a A B - b A B + ∑ C, (u A C * v C B - v A C * u C B)) i
      = sd a i - sd b i + ccr (sd u) (sd v) i := by
  obtain ⟨⟨u00, u11, u22, u33⟩, ⟨u01, u02, u03⟩, ⟨u21, u31, u32⟩⟩ := so_table hu
  obtain ⟨⟨v00, v11, v22, v33⟩, ⟨v01, v02, v03⟩, ⟨v21, v31, v32⟩⟩ := so_table hv
  have hI := Complex.I_sq
  simp only [Fin.sum_univ_four]
  fin_cases i
  · show ((-(1 / 2) * ((a 2 3 - b 2 3 + ((u 2 0 * v 0 3 - v 2 0 * u 0 3) + (u 2 1 * v 1 3 - v 2 1 * u 1 3) + (u 2 2 * v 2 3 - v 2 2 * u 2 3) + (u 2 3 * v 3 3 - v 2 3 * u 3 3)))
        - (a 3 2 - b 3 2 + ((u 3 0 * v 0 2 - v 3 0 * u 0 2) + (u 3 1 * v 1 2 - v 3 1 * u 1 2) + (u 3 2 * v 2 2 - v 3 2 * u 2 2) + (u 3 3 * v 3 2 - v 3 3 * u 3 2)))) : ℝ) : ℂ)
        + I * ((a 1 0 - b 1 0 + ((u 1 0 * v 0 0 - v 1 0 * u 0 0) + (u 1 1 * v 1 0 - v 1 1 * u 1 0) + (u 1 2 * v 2 0 - v 1 2 * u 2 0) + (u 1 3 * v 3 0 - v 1 3 * u 3 0)) : ℝ) : ℂ)
      = (((-(1 / 2) * (a 2 3 - a 3 2) : ℝ) : ℂ) + I * ((a 1 0 : ℝ) : ℂ))
        - (((-(1 / 2) * (b 2 3 - b 3 2) : ℝ) : ℂ) + I * ((b 1 0 : ℝ) : ℂ))
        + ((((-(1 / 2) * (u 3 1 - u 1 3) : ℝ) : ℂ) + I * ((u 2 0 : ℝ) : ℂ))
            * (((-(1 / 2) * (v 1 2 - v 2 1) : ℝ) : ℂ) + I * ((v 3 0 : ℝ) : ℂ))
          - (((-(1 / 2) * (u 1 2 - u 2 1) : ℝ) : ℂ) + I * ((u 3 0 : ℝ) : ℂ))
            * (((-(1 / 2) * (v 3 1 - v 1 3) : ℝ) : ℂ) + I * ((v 2 0 : ℝ) : ℂ)))
    simp only [u00, u11, u22, u33, u01, u02, u03, u21, u31, u32, v00, v11, v22, v33, v01, v02, v03, v21, v31, v32]
    push_cast
    linear_combination (-((u 2 0 : ℂ) * (v 3 0 : ℂ) - (u 3 0 : ℂ) * (v 2 0 : ℂ))) * hI
  · show ((-(1 / 2) * ((a 3 1 - b 3 1 + ((u 3 0 * v 0 1 - v 3 0 * u 0 1) + (u 3 1 * v 1 1 - v 3 1 * u 1 1) + (u 3 2 * v 2 1 - v 3 2 * u 2 1) + (u 3 3 * v 3 1 - v 3 3 * u 3 1)))
        - (a 1 3 - b 1 3 + ((u 1 0 * v 0 3 - v 1 0 * u 0 3) + (u 1 1 * v 1 3 - v 1 1 * u 1 3) + (u 1 2 * v 2 3 - v 1 2 * u 2 3) + (u 1 3 * v 3 3 - v 1 3 * u 3 3)))) : ℝ) : ℂ)
        + I * ((a 2 0 - b 2 0 + ((u 2 0 * v 0 0 - v 2 0 * u 0 0) + (u 2 1 * v 1 0 - v 2 1 * u 1 0) + (u 2 2 * v 2 0 - v 2 2 * u 2 0) + (u 2 3 * v 3 0 - v 2 3 * u 3 0)) : ℝ) : ℂ)
      = (((-(1 / 2) * (a 3 1 - a 1 3) : ℝ) : ℂ) + I * ((a 2 0 : ℝ) : ℂ))
        - (((-(1 / 2) * (b 3 1 - b 1 3) : ℝ) : ℂ) + I * ((b 2 0 : ℝ) : ℂ))
        + ((((-(1 / 2) * (u 1 2 - u 2 1) : ℝ) : ℂ) + I * ((u 3 0 : ℝ) : ℂ))
            * (((-(1 / 2) * (v 2 3 - v 3 2) : ℝ) : ℂ) + I * ((v 1 0 : ℝ) : ℂ))
          - (((-(1 / 2) * (u 2 3 - u 3 2) : ℝ) : ℂ) + I * ((u 1 0 : ℝ) : ℂ))
            * (((-(1 / 2) * (v 1 2 - v 2 1) : ℝ) : ℂ) + I * ((v 3 0 : ℝ) : ℂ)))
    simp only [u00, u11, u22, u33, u01, u02, u03, u21, u31, u32, v00, v11, v22, v33, v01, v02, v03, v21, v31, v32]
    push_cast
    linear_combination (-((u 3 0 : ℂ) * (v 1 0 : ℂ) - (u 1 0 : ℂ) * (v 3 0 : ℂ))) * hI
  · show ((-(1 / 2) * ((a 1 2 - b 1 2 + ((u 1 0 * v 0 2 - v 1 0 * u 0 2) + (u 1 1 * v 1 2 - v 1 1 * u 1 2) + (u 1 2 * v 2 2 - v 1 2 * u 2 2) + (u 1 3 * v 3 2 - v 1 3 * u 3 2)))
        - (a 2 1 - b 2 1 + ((u 2 0 * v 0 1 - v 2 0 * u 0 1) + (u 2 1 * v 1 1 - v 2 1 * u 1 1) + (u 2 2 * v 2 1 - v 2 2 * u 2 1) + (u 2 3 * v 3 1 - v 2 3 * u 3 1)))) : ℝ) : ℂ)
        + I * ((a 3 0 - b 3 0 + ((u 3 0 * v 0 0 - v 3 0 * u 0 0) + (u 3 1 * v 1 0 - v 3 1 * u 1 0) + (u 3 2 * v 2 0 - v 3 2 * u 2 0) + (u 3 3 * v 3 0 - v 3 3 * u 3 0)) : ℝ) : ℂ)
      = (((-(1 / 2) * (a 1 2 - a 2 1) : ℝ) : ℂ) + I * ((a 3 0 : ℝ) : ℂ))
        - (((-(1 / 2) * (b 1 2 - b 2 1) : ℝ) : ℂ) + I * ((b 3 0 : ℝ) : ℂ))
        + ((((-(1 / 2) * (u 2 3 - u 3 2) : ℝ) : ℂ) + I * ((u 1 0 : ℝ) : ℂ))
            * (((-(1 / 2) * (v 3 1 - v 1 3) : ℝ) : ℂ) + I * ((v 2 0 : ℝ) : ℂ))
          - (((-(1 / 2) * (u 3 1 - u 1 3) : ℝ) : ℂ) + I * ((u 2 0 : ℝ) : ℂ))
            * (((-(1 / 2) * (v 2 3 - v 3 2) : ℝ) : ℂ) + I * ((v 1 0 : ℝ) : ℂ)))
    simp only [u00, u11, u22, u33, u01, u02, u03, u21, u31, u32, v00, v11, v22, v33, v01, v02, v03, v21, v31, v32]
    push_cast
    linear_combination (-((u 1 0 : ℂ) * (v 2 0 : ℂ) - (u 2 0 : ℂ) * (v 1 0 : ℂ))) * hI

/-! ### 拘束 -/

/-- Riemann テンソルの代数的な対称性（定義、添字はすべて下）：二つの反対称と第一 Bianchi -/
structure IsCurv (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  anti1 : ∀ a b c d, R a b c d = -R b a c d
  anti2 : ∀ a b c d, R a b c d = -R a b d c
  bianchi : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0

/-- Ricci テンソル R_bd = η^aa R_abad（定義） -/
noncomputable def ric (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) : ℝ :=
  -R 0 b 0 d + R 1 b 1 d + R 2 b 2 d + R 3 b 3 d

/-- スカラー曲率（定義） -/
noncomputable def scal (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -ric R 0 0 + ric R 1 1 + ric R 2 2 + ric R 3 3

/-- Einstein テンソル G_bd = R_bd − ½ η_bd R（定義） -/
noncomputable def ein (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) : ℝ :=
  ric R b d - 1 / 2 * (if b = d then eta b else 0) * scal R

/-- 曲率の自己双対の部分 F^a_CD（定義）。R^A_B CD = η_A R_ABCD -/
noncomputable def sdR (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a : Fin 3) (c d : Fin 4) : ℂ :=
  sd (fun A B => eta A * R A B c d) a

/-- スカラーの拘束 ε_abc F^a_bc（定義） -/
noncomputable def sCon (F : Fin 3 → Fin 4 → Fin 4 → ℂ) : ℂ :=
  F 0 2 3 - F 0 3 2 + (F 1 3 1 - F 1 1 3) + (F 2 1 2 - F 2 2 1)

/-- ベクトルの拘束 F^a_ab（定義） -/
noncomputable def vCon (F : Fin 3 → Fin 4 → Fin 4 → ℂ) (b : Fin 3) : ℂ :=
  F 0 1 b.succ + F 1 2 b.succ + F 2 3 b.succ

theorem sdR_vals (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (c d : Fin 4) :
    sdR R 0 c d = ((-(1 / 2) * (R 2 3 c d - R 3 2 c d) : ℝ) : ℂ) + I * ((R 1 0 c d : ℝ) : ℂ) ∧
    sdR R 1 c d = ((-(1 / 2) * (R 3 1 c d - R 1 3 c d) : ℝ) : ℂ) + I * ((R 2 0 c d : ℝ) : ℂ) ∧
    sdR R 2 c d = ((-(1 / 2) * (R 1 2 c d - R 2 1 c d) : ℝ) : ℂ) + I * ((R 3 0 c d : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · show ((-(1 / 2) * (1 * R 2 3 c d - 1 * R 3 2 c d) : ℝ) : ℂ) + I * ((1 * R 1 0 c d : ℝ) : ℂ) = _
    simp only [one_mul]
  · show ((-(1 / 2) * (1 * R 3 1 c d - 1 * R 1 3 c d) : ℝ) : ℂ) + I * ((1 * R 2 0 c d : ℝ) : ℂ) = _
    simp only [one_mul]
  · show ((-(1 / 2) * (1 * R 1 2 c d - 1 * R 2 1 c d) : ℝ) : ℂ) + I * ((1 * R 3 0 c d : ℝ) : ℂ) = _
    simp only [one_mul]

/-- 種類：定理。対の入れ替えの対称性は、三つの対称性から出る -/
theorem IsCurv.pair {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : IsCurv R) (a b c d : Fin 4) :
    R a b c d = R c d a b := by
  have b1 := h.bianchi a b c d
  have b2 := h.bianchi b c d a
  have b3 := h.bianchi c d a b
  have b4 := h.bianchi d a b c
  linarith [h.anti1 a b c d, h.anti1 a c b d, h.anti2 a c b d, h.anti1 a d b c, h.anti1 b c d a
    , h.anti2 b d a c, h.anti1 b d c a, h.anti1 c d a b]

theorem ein_00 (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ein R 0 0 = ric R 0 0 + 1 / 2 * scal R := by
  show ric R 0 0 - 1 / 2 * (if (0 : Fin 4) = 0 then (-1 : ℝ) else 0) * scal R = _
  rw [if_pos rfl]
  ring

theorem ein_0 (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b : Fin 3) : ein R 0 b.succ = ric R 0 b.succ := by
  unfold ein
  rw [if_neg (Fin.succ_ne_zero b).symm]
  ring

/-- 種類：定理（重）。スカラーの拘束の左辺：ε_abc F^a_bc = −2 G_00。虚部は第一 Bianchi で消える -/
theorem scalar_constraint {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : IsCurv R) :
    sCon (sdR R) = ((-2 * ein R 0 0 : ℝ) : ℂ) := by
  have er : (-(1 / 2) * (R 2 3 2 3 - R 3 2 2 3)) + -(-(1 / 2) * (R 2 3 3 2 - R 3 2 3 2)) + (-(1 / 2) * (R 3 1 3 1 - R 1 3 3 1)) + -(-(1 / 2) * (R 3 1 1 3 - R 1 3 1 3)) + (-(1 / 2) * (R 1 2 1 2 - R 2 1 1 2)) + -(-(1 / 2) * (R 1 2 2 1 - R 2 1 2 1))
      = -2 * ein R 0 0 := by
    rw [ein_00]
    unfold scal ric
    linear_combination (1/2 : ℝ) * h.anti1 3 2 2 3 + (1/2 : ℝ) * h.anti2 2 3 3 2 + (1/2 : ℝ) * h.anti1 3 2 3 2
       + (1/2 : ℝ) * h.anti1 3 1 3 1 + (1/2 : ℝ) * h.anti1 3 1 1 3 + (1/2 : ℝ) * h.anti1 2 1 1 2
       + (1/2 : ℝ) * h.anti2 1 2 2 1 + (1/2 : ℝ) * h.anti1 2 1 2 1 + (-1/2 : ℝ) * h.anti1 0 0 0 0
       + (1 : ℝ) * h.anti1 1 0 1 0 + (1 : ℝ) * h.anti1 2 0 2 0 + (1 : ℝ) * h.anti1 3 0 3 0
       + (1/2 : ℝ) * h.anti1 1 1 1 1 + (1/2 : ℝ) * h.anti1 2 2 2 2 + (1/2 : ℝ) * h.anti1 3 3 3 3
       + (-1/2 : ℝ) * h.anti2 2 3 3 2 + (-1/2 : ℝ) * h.anti2 1 2 2 1 + (-1 : ℝ) * h.anti2 0 1 1 0
       + (-1 : ℝ) * h.anti2 0 2 2 0 + (-1 : ℝ) * h.anti2 0 3 3 0
  have ei : R 1 0 2 3 + -R 1 0 3 2 + R 2 0 3 1 + -R 2 0 1 3 + R 3 0 1 2 + -R 3 0 2 1 = 0 := by
    linear_combination (1 : ℝ) * h.anti1 1 0 2 3 + (-1 : ℝ) * h.anti1 1 0 3 2 + (1 : ℝ) * h.anti1 2 0 3 1
       + (-1 : ℝ) * h.anti1 2 0 1 3 + (1 : ℝ) * h.anti1 3 0 1 2 + (-1 : ℝ) * h.anti1 3 0 2 1
       + (1 : ℝ) * h.anti2 0 1 3 2 + (-1 : ℝ) * h.anti2 0 2 3 1 + (1 : ℝ) * h.anti2 0 3 2 1
       + (-2 : ℝ) * h.bianchi 0 1 2 3 + (2 : ℝ) * h.anti2 0 2 3 1
  unfold sCon
  rw [(sdR_vals R 2 3).1, (sdR_vals R 3 2).1, (sdR_vals R 3 1).2.1, (sdR_vals R 1 3).2.1, (sdR_vals R 1 2).2.2, (sdR_vals R 2 1).2.2]
  have er' := congrArg (fun x : ℝ => (x : ℂ)) er
  have ei' := congrArg (fun x : ℝ => (x : ℂ)) ei
  beta_reduce at er' ei'
  push_cast at er' ei' ⊢
  linear_combination er' + I * ei'

/-- 種類：定理（重）。ベクトルの拘束の左辺：F^a_ab = i G_0b。実部は対の対称性で消える -/
theorem vector_constraint {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : IsCurv R) (b : Fin 3) :
    vCon (sdR R) b = I * ((ein R 0 b.succ : ℝ) : ℂ) := by
  rw [ein_0]
  fin_cases b
  · show sdR R 0 1 1 + sdR R 1 2 1 + sdR R 2 3 1 = I * ((ric R 0 1 : ℝ) : ℂ)
    have er : (-(1 / 2) * (R 2 3 1 1 - R 3 2 1 1)) + (-(1 / 2) * (R 3 1 2 1 - R 1 3 2 1)) + (-(1 / 2) * (R 1 2 3 1 - R 2 1 3 1)) = 0 := by
      linear_combination (-1/4 : ℝ) * h.anti2 2 3 1 1 + (1/4 : ℝ) * h.anti2 3 2 1 1 + (-1/2 : ℝ) * h.anti1 3 1 2 1
         + (1 : ℝ) * h.anti2 1 3 2 1 + (-1/2 : ℝ) * h.anti2 1 2 3 1 + (1/2 : ℝ) * h.anti1 2 1 3 1
         + (-1 : ℝ) * h.pair 1 3 1 2 + (-1/2 : ℝ) * h.anti2 1 2 3 1
    have ei : R 1 0 1 1 + R 2 0 2 1 + R 3 0 3 1 = ric R 0 1 := by
      unfold ric
      linear_combination (1/2 : ℝ) * h.anti1 0 0 0 1
    rw [(sdR_vals R 1 1).1, (sdR_vals R 2 1).2.1, (sdR_vals R 3 1).2.2]
    have er' := congrArg (fun x : ℝ => (x : ℂ)) er
    have ei' := congrArg (fun x : ℝ => (x : ℂ)) ei
    beta_reduce at er' ei'
    push_cast at er' ei' ⊢
    linear_combination er' + I * ei'
  · show sdR R 0 1 2 + sdR R 1 2 2 + sdR R 2 3 2 = I * ((ric R 0 2 : ℝ) : ℂ)
    have er : (-(1 / 2) * (R 2 3 1 2 - R 3 2 1 2)) + (-(1 / 2) * (R 3 1 2 2 - R 1 3 2 2)) + (-(1 / 2) * (R 1 2 3 2 - R 2 1 3 2)) = 0 := by
      linear_combination (-1/2 : ℝ) * h.pair 2 3 1 2 + (1/2 : ℝ) * h.anti1 3 2 1 2 + (-1/4 : ℝ) * h.anti2 3 1 2 2
         + (1/4 : ℝ) * h.anti2 1 3 2 2 + (-1/2 : ℝ) * h.anti2 1 2 3 2 + (1/2 : ℝ) * h.anti1 2 1 3 2
         + (-1/2 : ℝ) * h.pair 2 3 1 2 + (-1/2 : ℝ) * h.anti2 1 2 3 2
    have ei : R 1 0 1 2 + R 2 0 2 2 + R 3 0 3 2 = ric R 0 2 := by
      unfold ric
      linear_combination (1/2 : ℝ) * h.anti1 0 0 0 2
    rw [(sdR_vals R 1 2).1, (sdR_vals R 2 2).2.1, (sdR_vals R 3 2).2.2]
    have er' := congrArg (fun x : ℝ => (x : ℂ)) er
    have ei' := congrArg (fun x : ℝ => (x : ℂ)) ei
    beta_reduce at er' ei'
    push_cast at er' ei' ⊢
    linear_combination er' + I * ei'
  · show sdR R 0 1 3 + sdR R 1 2 3 + sdR R 2 3 3 = I * ((ric R 0 3 : ℝ) : ℂ)
    have er : (-(1 / 2) * (R 2 3 1 3 - R 3 2 1 3)) + (-(1 / 2) * (R 3 1 2 3 - R 1 3 2 3)) + (-(1 / 2) * (R 1 2 3 3 - R 2 1 3 3)) = 0 := by
      linear_combination (-1/2 : ℝ) * h.pair 2 3 1 3 + (1/2 : ℝ) * h.anti1 3 2 1 3 + (-1/2 : ℝ) * h.anti1 3 1 2 3
         + (-1/4 : ℝ) * h.anti2 1 2 3 3 + (1/4 : ℝ) * h.anti2 2 1 3 3 + (-1/2 : ℝ) * h.pair 2 3 1 3
    have ei : R 1 0 1 3 + R 2 0 2 3 + R 3 0 3 3 = ric R 0 3 := by
      unfold ric
      linear_combination (1/2 : ℝ) * h.anti1 0 0 0 3
    rw [(sdR_vals R 1 3).1, (sdR_vals R 2 3).2.1, (sdR_vals R 3 3).2.2]
    have er' := congrArg (fun x : ℝ => (x : ℂ)) er
    have ei' := congrArg (fun x : ℝ => (x : ℂ)) ei
    beta_reduce at er' ei'
    push_cast at er' ei' ⊢
    linear_combination er' + I * ei'

/-- 種類：定理（Ashtekar の拘束の左辺と G_00・G_0b の恒等式から出る同値。1 点の代数で、位相空間の形式は含まない）。密度 ρ と流れ j について、自己双対の変数での
    スカラーとベクトルの拘束 ⇔ Einstein 方程式の 00 成分と 0b 成分。
    仮定：R は Riemann テンソルの代数的な対称性をもつ。j_b は T_0b の値（運動量密度とは規約で符号が違いうる） -/
theorem constraints_iff {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : IsCurv R) (G ρ : ℝ) (j : Fin 3 → ℝ) :
    (sCon (sdR R) = ((-(16 * Real.pi * G * ρ) : ℝ) : ℂ) ∧ ∀ b, vCon (sdR R) b = I * ((8 * Real.pi * G * j b : ℝ) : ℂ)) ↔
      (ein R 0 0 = 8 * Real.pi * G * ρ ∧ ∀ b : Fin 3, ein R 0 b.succ = 8 * Real.pi * G * j b) := by
  rw [scalar_constraint h]
  refine and_congr ?_ (forall_congr' fun b => ?_)
  · rw [Complex.ofReal_inj]
    constructor <;> intro k <;> linarith
  · rw [vector_constraint h, mul_right_inj' Complex.I_ne_zero, Complex.ofReal_inj]

end CFT.SelfDual4
