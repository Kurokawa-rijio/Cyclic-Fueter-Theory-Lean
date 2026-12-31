import CFT.Foundations.HypothesisType
import CFT.Cartan.SecondStageHeadline
import CFT.Cartan.SecondStageEliminant
import CFT.Cartan.SecondStageExhaust
import CFT.Cartan.SecondStageProlong
import CFT.Cartan.SecondStageNondegenerate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# II.5 の定理の仮定をみたす例

C2 枠の例は複素数のもの（R = ℂ、e_k = 0、w² = w − 1、λ = (−2w, 2w − 2, 2)）。
この点では α = β = γ = 0、η ≠ 0 で、係数行列の階数は 12、f = 0、E = 0 が 21 本の式の解である。
実の点をもつ C2 枠の例ではない（あるかどうかは、ここでは未解決）。
-/

namespace CFT.NonemptyII5

set_option maxHeartbeats 4000000

open CFT.Cartan CFT.Cartan.Jet

/-- 接続係数（定義） -/
def Gw (w : ℂ) : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 0, 2, 1 => w
  | 2, 0, 1 => -w
  | 1, 2, 0 => (w - 1)
  | 2, 1, 0 => (1 - w)
  | _, _, _ => 0

/-- 固有値（定義） -/
def lw (w : ℂ) : Fin 3 → ℂ
  | 0 => -2 * w
  | 1 => 2 * w - 2
  | 2 => 2

theorem Gw_anti (w : ℂ) : ∀ i j k, Gw w i j k = -Gw w j i k
  | 0, 0, 0 => show (0 : ℂ) = -(0) by ring
  | 0, 0, 1 => show (0 : ℂ) = -(0) by ring
  | 0, 0, 2 => show (0 : ℂ) = -(0) by ring
  | 0, 1, 0 => show (0 : ℂ) = -(0) by ring
  | 0, 1, 1 => show (0 : ℂ) = -(0) by ring
  | 0, 1, 2 => show (1 : ℂ) = -(-1) by ring
  | 0, 2, 0 => show (0 : ℂ) = -(0) by ring
  | 0, 2, 1 => show (w : ℂ) = -(-w) by ring
  | 0, 2, 2 => show (0 : ℂ) = -(0) by ring
  | 1, 0, 0 => show (0 : ℂ) = -(0) by ring
  | 1, 0, 1 => show (0 : ℂ) = -(0) by ring
  | 1, 0, 2 => show (-1 : ℂ) = -(1) by ring
  | 1, 1, 0 => show (0 : ℂ) = -(0) by ring
  | 1, 1, 1 => show (0 : ℂ) = -(0) by ring
  | 1, 1, 2 => show (0 : ℂ) = -(0) by ring
  | 1, 2, 0 => show ((w - 1) : ℂ) = -((1 - w)) by ring
  | 1, 2, 1 => show (0 : ℂ) = -(0) by ring
  | 1, 2, 2 => show (0 : ℂ) = -(0) by ring
  | 2, 0, 0 => show (0 : ℂ) = -(0) by ring
  | 2, 0, 1 => show (-w : ℂ) = -(w) by ring
  | 2, 0, 2 => show (0 : ℂ) = -(0) by ring
  | 2, 1, 0 => show ((1 - w) : ℂ) = -((w - 1)) by ring
  | 2, 1, 1 => show (0 : ℂ) = -(0) by ring
  | 2, 1, 2 => show (0 : ℂ) = -(0) by ring
  | 2, 2, 0 => show (0 : ℂ) = -(0) by ring
  | 2, 2, 1 => show (0 : ℂ) = -(0) by ring
  | 2, 2, 2 => show (0 : ℂ) = -(0) by ring

/-- 枠（定義）：導分は 0 -/
noncomputable def fw (w : ℂ) : Frame ℂ where
  e := fun _ => 0
  Γ := Gw w
  metric := Gw_anti w
  torsion := fun k m f => by simp

theorem ric_w {w : ℂ} (hw : w * w - w + 1 = 0) : ∀ j m, (fw w).Ric j m = ricD (lw w) j m
  | 0, 0 => by
    have e : ricD (lw w) 0 0 = (-2 * w) := if_pos rfl
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (-w) * ((w - 1)))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((-w) - ((1 - w))) * (-1))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (-1) * ((1 - w))) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((-1) - ((w - 1))) * (-w) + ((0) - (0)) * (0)))) = (-2 * w)
    linear_combination (0) * hw
  | 0, 1 => by
    have e : ricD (lw w) 0 1 = 0 := if_neg (by decide)
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((-w) * (0) - (0) * (w))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + (((1 - w)) - (-w)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((-w) * (0) - (-w) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (-1))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (-w)) + ((0) * (0) - (-1) * (0)) + ((-w) * (0) - (0) * (0))) - (((1) - (w)) * (0) + ((0) - (0)) * (-w) + ((0) - (0)) * (0)))) = 0
    linear_combination (0) * hw
  | 0, 2 => by
    have e : ricD (lw w) 0 2 = 0 := if_neg (by decide)
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((-1) * (0) - (0) * (1)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + (((w - 1)) - (-1)) * (0) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (-1)) + ((-1) * (0) - (0) * (0)) + ((0) * (0) - (-w) * (0))) - (((w) - (1)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (-1))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((-1) * (0) - (-1) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (-w) + ((0) - (0)) * (0)))) = 0
    linear_combination (0) * hw
  | 1, 0 => by
    have e : ricD (lw w) 1 0 = 0 := if_neg (by decide)
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + (((1 - w)) * (0) - ((1 - w)) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (1))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + (((1 - w)) * (0) - (0) * ((w - 1)))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((-w) - ((1 - w))) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (1) * (0)) + ((0) * (0) - (0) * ((1 - w))) + (((1 - w)) * (0) - (0) * (0))) - (((0) - (0)) * ((1 - w)) + ((-1) - ((w - 1))) * (0) + ((0) - (0)) * (0)))) = 0
    linear_combination (0) * hw
  | 1, 1 => by
    have e : ricD (lw w) 1 1 = (2 * w - 2) := if_pos rfl
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - ((1 - w)) * (w))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + (((1 - w)) - (-w)) * (1))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (1) * (-w)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((1) - (w)) * ((1 - w)) + ((0) - (0)) * (0) + ((0) - (0)) * (0)))) = (2 * w - 2)
    linear_combination (0) * hw
  | 1, 2 => by
    have e : ricD (lw w) 1 2 = 0 := if_neg (by decide)
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((1) * (0) - (0) * (0)) + ((0) * (0) - (0) * (1)) + ((0) * (0) - ((1 - w)) * (0))) - (((0) - (0)) * (0) + (((w - 1)) - (-1)) * (0) + ((0) - (0)) * (1))) + ((0 : ℂ) - 0 + (((1) * (0) - (0) * (-1)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((w) - (1)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((1) * (0) - (1) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * ((1 - w)) + ((0) - (0)) * (0) + ((0) - (0)) * (0)))) = 0
    linear_combination (0) * hw
  | 2, 0 => by
    have e : ricD (lw w) 2 0 = 0 := if_neg (by decide)
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + (((w - 1)) * (0) - ((w - 1)) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (w) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (w) * (0)) + (((w - 1)) * (0) - (0) * (0)) + ((0) * (0) - (0) * ((w - 1)))) - (((0) - (0)) * ((w - 1)) + ((0) - (0)) * (0) + ((-w) - ((1 - w))) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + (((w - 1)) * (0) - (0) * ((1 - w))) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((-1) - ((w - 1))) * (0) + ((0) - (0)) * (0)))) = 0
    linear_combination (0) * hw
  | 2, 1 => by
    have e : ricD (lw w) 2 1 = 0 := if_neg (by decide)
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((w) * (0) - (0) * (0)) + ((0) * (0) - ((w - 1)) * (0)) + ((0) * (0) - (0) * (w))) - (((0) - (0)) * (0) + ((0) - (0)) * (w) + (((1 - w)) - (-w)) * (0))) + ((0 : ℂ) - 0 + (((w) * (0) - (w) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * ((w - 1)) + ((0) - (0)) * (0) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((w) * (0) - (0) * (-w)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((1) - (w)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (0)))) = 0
    linear_combination (0) * hw
  | 2, 2 => by
    have e : ricD (lw w) 2 2 = 2 := if_pos rfl
    rw [e]
    unfold Frame.Ric Frame.Riem Frame.br
    simp only [Fin.sum_univ_three]
    show (((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - ((w - 1)) * (1)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + (((w - 1)) - (-1)) * (w) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (w) * (-1)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((w) - (1)) * ((w - 1)) + ((0) - (0)) * (0) + ((0) - (0)) * (0))) + ((0 : ℂ) - 0 + (((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0)) + ((0) * (0) - (0) * (0))) - (((0) - (0)) * (0) + ((0) - (0)) * (0) + ((0) - (0)) * (0)))) = 2
    linear_combination (-2) * hw

theorem nab_w (w : ℂ) (k i j : Fin 3) : (fw w).nablaRic (lw w) k i j = Gw w i j k * (lw w j - lw w i) := by
  have a : ∑ x, (fw w).Γ x i k * ricD (lw w) x j = Gw w j i k * lw w j := by
    simp [ricD, fw]
  have b : ∑ x, (fw w).Γ x j k * ricD (lw w) i x = Gw w i j k * lw w i := by
    simp [ricD, fw]
  have z : (fw w).e k (ricD (lw w) i j) = 0 := rfl
  unfold Frame.nablaRic
  rw [a, b, z, Gw_anti w j i k]
  ring

theorem cod_w {w : ℂ} (hw : w * w - w + 1 = 0) : ∀ k i j, Gw w i j k * (lw w j - lw w i) = Gw w k j i * (lw w j - lw w k)
  | 0, 0, 0 => show (0 : ℂ) * ((-2 * w) - (-2 * w)) = (0) * ((-2 * w) - (-2 * w)) by linear_combination (0) * hw
  | 0, 0, 1 => show (0 : ℂ) * ((2 * w - 2) - (-2 * w)) = (0) * ((2 * w - 2) - (-2 * w)) by linear_combination (0) * hw
  | 0, 0, 2 => show (0 : ℂ) * (2 - (-2 * w)) = (0) * (2 - (-2 * w)) by linear_combination (0) * hw
  | 0, 1, 0 => show (0 : ℂ) * ((-2 * w) - (2 * w - 2)) = (0) * ((-2 * w) - (-2 * w)) by linear_combination (0) * hw
  | 0, 1, 1 => show (0 : ℂ) * ((2 * w - 2) - (2 * w - 2)) = (0) * ((2 * w - 2) - (-2 * w)) by linear_combination (0) * hw
  | 0, 1, 2 => show ((w - 1) : ℂ) * (2 - (2 * w - 2)) = (w) * (2 - (-2 * w)) by linear_combination (-4) * hw
  | 0, 2, 0 => show (0 : ℂ) * ((-2 * w) - 2) = (0) * ((-2 * w) - (-2 * w)) by linear_combination (0) * hw
  | 0, 2, 1 => show ((1 - w) : ℂ) * ((2 * w - 2) - 2) = (1) * ((2 * w - 2) - (-2 * w)) by linear_combination (-2) * hw
  | 0, 2, 2 => show (0 : ℂ) * (2 - 2) = (0) * (2 - (-2 * w)) by linear_combination (0) * hw
  | 1, 0, 0 => show (0 : ℂ) * ((-2 * w) - (-2 * w)) = (0) * ((-2 * w) - (2 * w - 2)) by linear_combination (0) * hw
  | 1, 0, 1 => show (0 : ℂ) * ((2 * w - 2) - (-2 * w)) = (0) * ((2 * w - 2) - (2 * w - 2)) by linear_combination (0) * hw
  | 1, 0, 2 => show (w : ℂ) * (2 - (-2 * w)) = ((w - 1)) * (2 - (2 * w - 2)) by linear_combination (4) * hw
  | 1, 1, 0 => show (0 : ℂ) * ((-2 * w) - (2 * w - 2)) = (0) * ((-2 * w) - (2 * w - 2)) by linear_combination (0) * hw
  | 1, 1, 1 => show (0 : ℂ) * ((2 * w - 2) - (2 * w - 2)) = (0) * ((2 * w - 2) - (2 * w - 2)) by linear_combination (0) * hw
  | 1, 1, 2 => show (0 : ℂ) * (2 - (2 * w - 2)) = (0) * (2 - (2 * w - 2)) by linear_combination (0) * hw
  | 1, 2, 0 => show (-w : ℂ) * ((-2 * w) - 2) = (-1) * ((-2 * w) - (2 * w - 2)) by linear_combination (2) * hw
  | 1, 2, 1 => show (0 : ℂ) * ((2 * w - 2) - 2) = (0) * ((2 * w - 2) - (2 * w - 2)) by linear_combination (0) * hw
  | 1, 2, 2 => show (0 : ℂ) * (2 - 2) = (0) * (2 - (2 * w - 2)) by linear_combination (0) * hw
  | 2, 0, 0 => show (0 : ℂ) * ((-2 * w) - (-2 * w)) = (0) * ((-2 * w) - 2) by linear_combination (0) * hw
  | 2, 0, 1 => show (1 : ℂ) * ((2 * w - 2) - (-2 * w)) = ((1 - w)) * ((2 * w - 2) - 2) by linear_combination (2) * hw
  | 2, 0, 2 => show (0 : ℂ) * (2 - (-2 * w)) = (0) * (2 - 2) by linear_combination (0) * hw
  | 2, 1, 0 => show (-1 : ℂ) * ((-2 * w) - (2 * w - 2)) = (-w) * ((-2 * w) - 2) by linear_combination (-2) * hw
  | 2, 1, 1 => show (0 : ℂ) * ((2 * w - 2) - (2 * w - 2)) = (0) * ((2 * w - 2) - 2) by linear_combination (0) * hw
  | 2, 1, 2 => show (0 : ℂ) * (2 - (2 * w - 2)) = (0) * (2 - 2) by linear_combination (0) * hw
  | 2, 2, 0 => show (0 : ℂ) * ((-2 * w) - 2) = (0) * ((-2 * w) - 2) by linear_combination (0) * hw
  | 2, 2, 1 => show (0 : ℂ) * ((2 * w - 2) - 2) = (0) * ((2 * w - 2) - 2) by linear_combination (0) * hw
  | 2, 2, 2 => show (0 : ℂ) * (2 - 2) = (0) * (2 - 2) by linear_combination (0) * hw

theorem c2_w {w : ℂ} (hw : w * w - w + 1 = 0) : C2 (fw w) (lw w) where
  ric_diag := fun j => (ric_w hw j j).trans (if_pos rfl)
  ric_off := fun j m h => (ric_w hw j m).trans (if_neg h)
  sig1 := fun _ => rfl
  sig2 := fun _ => rfl
  codazzi := fun k i j => by rw [nab_w, nab_w, cod_w hw]
  u01 := isUnit_iff_ne_zero.mpr fun h => by
    have h : -2 * w - (2 * w - 2) = 0 := h
    have : (-12 : ℂ) = 0 := by linear_combination (2 - 4 * w) * h - 16 * hw
    norm_num at this
  u02 := isUnit_iff_ne_zero.mpr fun h => by
    have h : -2 * w - 2 = 0 := h
    have : (6 : ℂ) = 0 := by linear_combination (w - 2) * h + 2 * hw
    norm_num at this
  u12 := isUnit_iff_ne_zero.mpr fun h => by
    have h : 2 * w - 2 - 2 = 0 := h
    have : (-6 : ℂ) = 0 := by linear_combination (w + 1) * h - 2 * hw
    norm_num at this

/-- w = (1 − √3 i)/2（定義） -/
noncomputable def w0 : ℂ := (1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem w0_eq : w0 * w0 - w0 + 1 = 0 := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have i := Complex.I_mul_I
  unfold w0
  linear_combination (Complex.I * Complex.I / 4) * h + (3 / 4) * i

/-- C2 枠の例 -/
theorem H0 : C2 (fw w0) (lw w0) := c2_w w0_eq

/-- 点 x の値（定義） -/
noncomputable def x0 : Fin 7 → ℂ := xv (fw w0) (lw w0) (RingHom.id ℂ)
noncomputable def f0 : Fin 4 → ℂ := fv (fw w0) (lw w0) (RingHom.id ℂ)
noncomputable def E0 : Fin 3 → Fin 4 → ℂ := Ev (fw w0) (lw w0) (RingHom.id ℂ)

theorem x0_dist : Dist x0 := dist_frame H0 _
theorem x0_B : BjX x0 = 0 := B_frame H0 _
theorem x0_L (k : Fin 3) : Lw (pt x0 f0) k = 0 := L_frame H0 _ k
theorem x0_Sys (ρ : Row) : Sys x0 f0 E0 ρ = 0 := Sys_frame H0 _ ρ

theorem x0_3 : x0 3 = 0 := by
  show (0 : ℂ) * _ = 0
  exact zero_mul _

theorem x0_4 : x0 4 = 0 := by
  show (0 : ℂ) * _ = 0
  exact zero_mul _

theorem x0_5 : x0 5 = 0 := by
  show (0 : ℂ) * _ = 0
  exact zero_mul _

theorem x0_6 : x0 6 ≠ 0 := by
  show (1 : ℂ) * (inv02 (lw w0) * inv12 (lw w0)) ≠ 0
  have a : inv02 (lw w0) ≠ 0 := right_ne_zero_of_mul_eq_one H0.h02
  have b : inv12 (lw w0) ≠ 0 := right_ne_zero_of_mul_eq_one H0.h12
  exact mul_ne_zero one_ne_zero (mul_ne_zero a b)

/-- この点では階数 12 -/
theorem x0_rank : (Amat x0).rank = 12 := by
  refine (rank_iff x0_dist).mpr ?_
  obtain ⟨p, q, r⟩ := x0_dist
  have a : gA x0 = 0 := by unfold gA; rw [x0_3, mul_zero]
  have b : gB x0 = 0 := by unfold gB; rw [x0_4, mul_zero]
  have c : gC x0 = 0 := by unfold gC; rw [x0_5, mul_zero]
  have d : gD x0 ≠ 0 := by
    unfold gD
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 p)) (pow_ne_zero 2 q)) (pow_ne_zero 2 r)) x0_6
  have e : Dlt x0 = (gD x0 ^ 2 * (x0 0 - x0 1) * (x0 0 - x0 2) * (x0 1 - x0 2)) ^ 2 := by
    unfold Dlt Dl
    rw [a, b, c]
    ring
  rw [e]
  exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 d) p) q) r)

theorem exBj : hyp% CFT.Cartan.C2.Bj_frame := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, trivial⟩

theorem exBB : hyp% CFT.Cartan.Jet.e_BB_Lw := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, 0, trivial⟩

theorem exLw : hyp% CFT.Cartan.Jet.e_Lw := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, 0, 0, trivial⟩

theorem exQuad : hyp% CFT.Cartan.Jet.Bj_quad := ⟨ℚ, inferInstance, inferInstance, 0, 0, 0, 0, 0, 0, 0, trivial⟩

theorem exRank : hyp% CFT.Cartan.Jet.rank_iff := ⟨ℂ, inferInstance, inferInstance, x0, x0_dist, trivial⟩

theorem exCond : hyp% CFT.Cartan.Jet.cond_rank :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, x0_B, (rank_iff x0_dist).mp x0_rank, trivial⟩

theorem star_B : Bj (0 : ℝ) (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 0 := by
  rw [Bj_quad]
  unfold schur
  norm_num

theorem exHeadline : hyp% CFT.Cartan.Jet.ii5_headline := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, 0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, 0, 0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, ℂ, inferInstance, inferInstance, inferInstance, RingHom.id ℂ, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, ℂ, inferInstance, inferInstance, inferInstance, RingHom.id ℂ, 0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, ℂ, inferInstance, inferInstance, inferInstance, RingHom.id ℂ, .inl 0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, f0, E0, .inl 0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, trivial⟩
  · exact trivial
  · refine ⟨![0, -4, -2, -1 / 32, -1 / 32, -1 / 16, 3 / 32], ⟨?_, ?_, ?_⟩, star_B, trivial⟩
    · show (0 : ℝ) - -4 ≠ 0
      norm_num
    · show (0 : ℝ) - -2 ≠ 0
      norm_num
    · show (-4 : ℝ) - -2 ≠ 0
      norm_num
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, f0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, f0, x0_rank, E0, E0, x0_Sys, x0_Sys, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, x0_B, x0_rank, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, x0_B, x0_rank, .inl 0, trivial⟩
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, x0_B, x0_rank, .inl 0, f0, x0_L, trivial⟩
  · exact ⟨0, -4, -2, -1 / 32, -1 / 32, -1 / 16, 3 / 32, by norm_num, by norm_num, by norm_num, star_B, Or.inl (by norm_num), trivial⟩

theorem exElim : hyp% CFT.Cartan.Jet.eliminant_zero :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, f0, E0, x0_Sys, x0_L, trivial⟩

theorem exC2iff : hyp% CFT.Cartan.Jet.c2_iff := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0.u01, H0.u02, H0.u12, trivial⟩

theorem exExhaust : hyp% CFT.Cartan.Jet.exhaust_iff := ⟨ℂ, inferInstance, inferInstance, inferInstance, x0, x0_dist, f0, E0, trivial⟩

theorem exSecond : hyp% CFT.Cartan.Jet.second_frame :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, RingHom.id ℂ, trivial⟩

/-- 例の点は、1 段目の式と 2 階の条件をみたす（e_k = 0 なので s = 0 の自明な例） -/
theorem x0_second : FirstStage (fw w0) (lw w0) ∧ ∃ s, SecondStage (pt x0 f0) E0 s :=
  ⟨(c2_iff H0.u01 H0.u02 H0.u12).1 H0, (exhaust_iff x0_dist f0 E0).2 x0_Sys⟩

/-- e_k = 0 の C2 枠の例。両辺とも自明に成り立つ -/
theorem exProlong : hyp% CFT.Cartan.Jet.prolong_iff :=
  ⟨ℂ, inferInstance, inferInstance, ℂ, inferInstance, inferInstance, fw w0, lw w0, RingHom.id ℂ, H0.u01, H0.u02, H0.u12, (firstAt_frame H0 (RingHom.id ℂ)).1, trivial⟩

/-- e_k = 0 の C2 枠の例。両辺とも自明に成り立つ -/
theorem exProlongFull : hyp% CFT.Cartan.Jet.prolong_full :=
  ⟨ℂ, inferInstance, inferInstance, ℂ, inferInstance, inferInstance, fw w0, lw w0, RingHom.id ℂ, H0.u01, H0.u02, H0.u12, (firstAt_frame H0 (RingHom.id ℂ)).1, trivial⟩

/-- α = β = γ = η = 0、f = 0 の自明な例 -/
theorem exRicP : hyp% CFT.Cartan.Jet.RicP_off :=
  ⟨ℚ, inferInstance, inferInstance, ⟨1 / 2, 1, 2, 1, 1, 1 / 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, by norm_num, by norm_num, by norm_num, by norm_num, 0, 1, by decide, trivial⟩

/-- e_k = 0 の C2 枠の自明な例 -/
theorem exRicPt : hyp% CFT.Cartan.Jet.Ric_pt :=
  ⟨ℂ, inferInstance, inferInstance, ℂ, inferInstance, inferInstance, fw w0, lw w0, RingHom.id ℂ, (firstAt_frame H0 (RingHom.id ℂ)).1,
    ((prolong_full H0.u01 H0.u02 H0.u12 (firstAt_frame H0 (RingHom.id ℂ)).1).1 (allDeriv_frame H0 (RingHom.id ℂ))).1, 0, 1, trivial⟩

/-- 例の枠（e_k = 0）では α = β = γ = 0 -/
theorem abc0 (k : Fin 3) : abc (fw w0) (lw w0) k = 0 := (coef_iff' H0 k).2 fun _ => rfl

theorem exAllZero : hyp% CFT.Cartan.Jet.all_zero := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, abc0 0, abc0 1, abc0 2, trivial⟩

theorem exSingleQ : hyp% CFT.Cartan.Jet.single_Q := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, abc0 0, abc0 1, trivial⟩

theorem exGaZ : hyp% CFT.Cartan.Jet.ga_Z := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, abc0 2, trivial⟩

theorem exC2Perm : hyp% CFT.Cartan.Jet.C2_perm := ⟨ℂ, inferInstance, inferInstance, fw w0, lw w0, H0, Equiv.swap 0 2, trivial⟩

end CFT.NonemptyII5

