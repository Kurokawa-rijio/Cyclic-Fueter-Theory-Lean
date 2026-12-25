/-
  鍵 K3（XV.10-T の選択則）：重力波の TT テンソルと同じ量子数をもつゲージ場の摂動は、ちょうど一つ。

  左不変な枠で、ゲージ場の摂動 δA^i = φ_ia θ^a は添字 2 個の場 φ_ia。使う回転は
  * Y_k：反対側の枠の微分（左不変な枠と可換）
  * 𝒥_k：X_k に、枠の添字とゲージの添字を一緒に回す項を足したもの（`TTS3.jd`）
  の二組。背景のゲージ場 A^i = −(1 + f)θ^i（f は時間だけの関数）と背景の計量はこの二組で不変（`background_invariant`）で、
  φ_ia への作用は重力波 q_ab への作用と同じ形になる。
  * `mult_iff`：なめらかな添字 2 個の場（対称性、トレース、発散について何も仮定しない）で、二つの Casimir の値が
    ΣY_k² = −(c − 1)(c − 3)、Σ𝒥_k² = −(c + 1)(c + 3) であるもの ⇔ TT テンソルで Cq = cq（c ≠ 0, ±1）。
  * `same_numbers`：c = ±n（n ≥ 3）では、その全体の次元は (n − 2)(n + 2)、つまり多重項一つ分。
  * `lower_index_none`：添字 0 個・1 個の場（ラプス、シフト、δA^i_0、ゲージ変換のパラメータ）は、この量子数の成分を含まない。
  * `selection_rule`：(h, φ) の組に作用する線形作用素が回転と可換なら、V_c = {TT, Cq = cq} ごとに 2 × 2 の数の行列で書ける。
  線形化した Einstein–Yang–Mills の方程式そのものは次のモジュールで扱う。
  表現の分解の一般論（Peter–Weyl、Clebsch–Gordan）は使わない。
-/
import CFT.Quantum.TTTensorMultiplicity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

namespace CFT.Mixing

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.Sl2Mult Module

/-! ### 道具 -/

/-- ΣX_a² は X_a と可換 -/
theorem lap_Xd {f : S3 → ℂ} (h : Sm f) (a : Fin 3) (p : S3) : lap (Xd a f) p = Xd a (lap f) p := by
  have e : ∀ k, Yd k (Yd k (Xd a f)) p = Xd a (Yd k (Yd k f)) p := fun k => by
    rw [show Yd k (Xd a f) = Xd a (Yd k f) from funext fun p => (XY_comm h a k p).symm, XY_comm (Sm.yd h k) a k p]
  have l : lap f = fun p => (Yd 0 (Yd 0 f) p + Yd 1 (Yd 1 f) p) + Yd 2 (Yd 2 f) p := funext fun p => (lapY_eq h p).symm
  rw [← lapY_eq (h.xd a), e, e, e, l, Xd_add ((Sm.yd (Sm.yd h 0) 0).add (Sm.yd (Sm.yd h 1) 1)) (Sm.yd (Sm.yd h 2) 2),
    Xd_add (Sm.yd (Sm.yd h 0) 0) (Sm.yd (Sm.yd h 1) 1)]

theorem frame_curl_sm {q : T3} (h : ∀ a b, Sm (q a b)) (a b : Fin 3) : Sm (dT q a b) := by
  have k : ∀ {f g : S3 → ℂ}, Sm f → Sm g → Sm fun p => f p - g p := fun {f g} hf hg => by
    rw [show (fun p => f p - g p) = fun p => f p + (-1) * g p from funext fun p => by ring]
    exact hf.add (hg.cmul (-1))
  rcases fin3 a with rfl | rfl | rfl
  · exact k ((h 2 b).xd 1) ((h 1 b).xd 2)
  · exact k ((h 0 b).xd 2) ((h 2 b).xd 0)
  · exact k ((h 1 b).xd 0) ((h 0 b).xd 1)

/-- 転置（定義） -/
def tp (q : T3) : T3 := fun a b => q b a

/-- 種類：定理（重）。添字 2 個の一般のなめらかな場での Casimir：
    Σ𝒥_k²q_ab = ΣX_k²q_ab − 4((Dq)_ab + (Dqᵀ)_ba) − 16q_ab − 8q_ba + 8δ_ab tr q -/
theorem casJ_eq {q : T3} (h : ∀ a b, Sm (q a b)) (a b : Fin 3) (p : S3) :
    jd 0 (jd 0 q) a b p + jd 1 (jd 1 q) a b p + jd 2 (jd 2 q) a b p
      = lap (q a b) p - 4 * (dT q a b p + dT (tp q) b a p) - 16 * q a b p - 8 * q b a p
        + (if a = b then 8 * (q 0 0 p + q 1 1 p + q 2 2 p) else 0) := by
  have t : ∀ i j, tp q i j = q j i := fun _ _ => rfl
  have n01 : ¬ (0 : Fin 3) = 1 := by decide
  have n02 : ¬ (0 : Fin 3) = 2 := by decide
  have n10 : ¬ (1 : Fin 3) = 0 := by decide
  have n12 : ¬ (1 : Fin 3) = 2 := by decide
  have n20 : ¬ (2 : Fin 3) = 0 := by decide
  have n21 : ¬ (2 : Fin 3) = 1 := by decide
  rw [jd_exp 0 (jd 0 q), jd_exp 1 (jd 1 q), jd_exp 2 (jd 2 q), Xd_jd h, Xd_jd h, Xd_jd h, lap_three]
  simp only [jd_exp]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, dT0, dT1, dT2, t, n01, n02, n10, n12, n20, n21, if_true, if_false] <;>
    ring

/-! ### ベクトル場 -/

/-- 補題（重）：Dv = (2c − 2)v、ΣX_a²v = −(c − 1)(c − 3)v をみたすなめらかなベクトル場は、c ≠ 0, ±1 なら 0 -/
theorem vec_zero {c : ℂ} (c0 : c ≠ 0) (c1 : c ≠ 1) (c2 : c ≠ -1) {v : Fin 3 → S3 → ℂ} (hs : ∀ a, Sm (v a))
    (h0 : ∀ p, Xd 1 (v 2) p - Xd 2 (v 1) p = (2 * c - 2) * v 0 p) (h1 : ∀ p, Xd 2 (v 0) p - Xd 0 (v 2) p = (2 * c - 2) * v 1 p)
    (h2 : ∀ p, Xd 0 (v 1) p - Xd 1 (v 0) p = (2 * c - 2) * v 2 p)
    (hl : ∀ a p, lap (v a) p = -((c - 1) * (c - 3)) * v a p) (a : Fin 3) (p : S3) : v a p = 0 := by
  have der : ∀ {f g l : S3 → ℂ}, Sm f → Sm g → Sm l → (∀ p, f p - g p = (2 * c - 2) * l p) → ∀ k p,
      Xd k f p - Xd k g p = (2 * c - 2) * Xd k l p := fun {f g l} hf hg hl' e k p => by
    rw [← Xd_diff hf hg, ← Xd_cmul (2 * c - 2) hl', show (fun p => f p - g p) = fun p => (2 * c - 2) * l p from funext e]
  have d0 := der ((hs 2).xd 1) ((hs 1).xd 2) (hs 0) h0
  have d1 := der ((hs 0).xd 2) ((hs 2).xd 0) (hs 1) h1
  have d2 := der ((hs 1).xd 0) ((hs 0).xd 1) (hs 2) h2
  have c01 := fun i p => comm01 (hs i) p
  have c12 := fun i p => comm12 (hs i) p
  have c20 := fun i p => comm20 (hs i) p
  have dv : ∀ p, Xd 0 (v 0) p + Xd 1 (v 1) p + Xd 2 (v 2) p = 0 := fun p => by
    have k : (2 * c) * (Xd 0 (v 0) p + Xd 1 (v 1) p + Xd 2 (v 2) p) = 0 := by
      linear_combination c01 2 p + c12 0 p + c20 1 p - d0 0 p - d1 1 p - d2 2 p
    exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero two_ne_zero c0)
  have ddv : ∀ k p, Xd k (Xd 0 (v 0)) p + Xd k (Xd 1 (v 1)) p + Xd k (Xd 2 (v 2)) p = 0 := fun k p => by
    have e := Xd_zero_of dv k p
    rwa [Xd_add (((hs 0).xd 0).add ((hs 1).xd 1)) ((hs 2).xd 2), Xd_add ((hs 0).xd 0) ((hs 1).xd 1)] at e
  have ne : 3 * ((c - 1) * (c + 1)) ≠ 0 :=
    mul_ne_zero three_ne_zero (mul_ne_zero (sub_ne_zero.mpr c1) (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr c2))
  have fin : ∀ {x : ℂ}, 3 * ((c - 1) * (c + 1)) * x = 0 → x = 0 := fun {x} e => (mul_eq_zero.mp e).resolve_left ne
  have l0 := hl 0 p
  have l1 := hl 1 p
  have l2 := hl 2 p
  rw [lap_three] at l0 l1 l2
  rcases fin3 a with rfl | rfl | rfl
  · refine fin ?_
    linear_combination (-(2 * c - 2) - 2) * h0 p - d2 1 p + d1 2 p - l0 + ddv 0 p - c01 1 p + c20 2 p
  · refine fin ?_
    linear_combination (-(2 * c - 2) - 2) * h1 p - d0 2 p + d2 0 p - l1 + ddv 1 p - c12 2 p + c01 0 p
  · refine fin ?_
    linear_combination (-(2 * c - 2) - 2) * h2 p - d1 0 p + d0 1 p - l2 + ddv 2 p - c20 0 p + c12 1 p

/-! ### 同じ量子数の場は TT テンソルだけ -/

/-- 種類：定理（重）。添字 2 個のなめらかな場 q（対称性・トレース・発散は仮定しない）について、c ≠ 0, ±1 のとき、
    ΣY_k²q = −(c − 1)(c − 3)q かつ Σ𝒥_k²q = −(c + 1)(c + 3)q ⇔ q は TT テンソルで Cq = cq -/
theorem mult_iff {c : ℂ} (c0 : c ≠ 0) (c1 : c ≠ 1) (c2 : c ≠ -1) (q : T3) :
    ((∀ a b, Sm (q a b)) ∧
      (∀ a b p, Yd 0 (Yd 0 (q a b)) p + Yd 1 (Yd 1 (q a b)) p + Yd 2 (Yd 2 (q a b)) p = -((c - 1) * (c - 3)) * q a b p) ∧
      ∀ a b p, jd 0 (jd 0 q) a b p + jd 1 (jd 1 q) a b p + jd 2 (jd 2 q) a b p = -((c + 1) * (c + 3)) * q a b p)
      ↔ q ∈ eigC c := by
  constructor
  swap
  · intro h
    refine ⟨h.1.sm, fun a b p => ?_, fun a b p => ?_⟩
    · rw [lapY_eq (h.1.sm a b), eigC_lap h]
    · rw [jd_cas h.1, eigC_lap h, eigC_dT h]
      ring
  rintro ⟨hs, hY, hJ⟩
  have hl : ∀ a b p, lap (q a b) p = -((c - 1) * (c - 3)) * q a b p := fun a b p => by rw [← lapY_eq (hs a b), hY]
  -- 二つの Casimir の差（1 階の方程式）
  have E : ∀ a b p, 4 * (dT q a b p + dT (tp q) b a p) = 8 * c * q a b p - 16 * q a b p - 8 * q b a p
      + (if a = b then 8 * (q 0 0 p + q 1 1 p + q 2 2 p) else 0) := fun a b p => by
    have k := casJ_eq hs a b p
    rw [hJ, hl] at k
    linear_combination k
  have tq : ∀ i j, tp q i j = q j i := fun _ _ => rfl
  have E0 : ∀ a b, a ≠ b → ∀ p, 4 * (dT q a b p + dT (tp q) b a p) = 8 * c * q a b p - 16 * q a b p - 8 * q b a p :=
    fun a b hab p => by
      have k := E a b p
      rw [if_neg hab, add_zero] at k
      exact k
  -- トレース
  have tr : ∀ p, q 0 0 p + q 1 1 p + q 2 2 p = 0 := fun p => by
    have e0 := E 0 0 p
    have e1 := E 1 1 p
    have e2 := E 2 2 p
    rw [if_pos rfl] at e0 e1 e2
    simp only [dT0, dT1, dT2, tq] at e0 e1 e2
    have k : (8 * c) * (q 0 0 p + q 1 1 p + q 2 2 p) = 0 := by linear_combination -e0 - e1 - e2
    exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero (by norm_num) c0)
  -- 反対称な部分
  have df : ∀ {f g : S3 → ℂ}, Sm f → Sm g → Sm fun p => f p - g p := fun {f g} hf hg => by
    rw [show (fun p => f p - g p) = fun p => f p + (-1) * g p from funext fun p => by ring]
    exact hf.add (hg.cmul (-1))
  have ldf : ∀ {f g : S3 → ℂ}, Sm f → Sm g → ∀ p, lap (fun p => f p - g p) p = lap f p - lap g p := fun {f g} hf hg p => by
    have e : ∀ k, Xd k (fun p => f p - g p) = fun p => Xd k f p - Xd k g p := fun k => funext fun p => Xd_diff hf hg k p
    rw [lap_three, lap_three, lap_three, e, e, e, Xd_diff (hf.xd 0) (hg.xd 0), Xd_diff (hf.xd 1) (hg.xd 1),
      Xd_diff (hf.xd 2) (hg.xd 2)]
    ring
  let v : Fin 3 → S3 → ℂ := ![fun p => q 1 2 p - q 2 1 p, fun p => q 2 0 p - q 0 2 p, fun p => q 0 1 p - q 1 0 p]
  have x0 : ∀ k p, Xd k (v 0) p = Xd k (q 1 2) p - Xd k (q 2 1) p := fun k p => Xd_diff (hs 1 2) (hs 2 1) k p
  have x1 : ∀ k p, Xd k (v 1) p = Xd k (q 2 0) p - Xd k (q 0 2) p := fun k p => Xd_diff (hs 2 0) (hs 0 2) k p
  have x2 : ∀ k p, Xd k (v 2) p = Xd k (q 0 1) p - Xd k (q 1 0) p := fun k p => Xd_diff (hs 0 1) (hs 1 0) k p
  have vz : ∀ a p, v a p = 0 := by
    refine vec_zero c0 c1 c2 (fun a => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun a p => ?_)
    · rcases fin3 a with rfl | rfl | rfl
      · exact df (hs 1 2) (hs 2 1)
      · exact df (hs 2 0) (hs 0 2)
      · exact df (hs 0 1) (hs 1 0)
    · rw [x2, x1]
      show _ = (2 * c - 2) * (q 1 2 p - q 2 1 p)
      have a1 := E0 1 2 (by decide) p
      have a2 := E0 2 1 (by decide) p
      simp only [dT0, dT1, dT2, tq] at a1 a2
      linear_combination (1 / 4 : ℂ) * a1 - (1 / 4 : ℂ) * a2
    · rw [x0, x2]
      show _ = (2 * c - 2) * (q 2 0 p - q 0 2 p)
      have a1 := E0 2 0 (by decide) p
      have a2 := E0 0 2 (by decide) p
      simp only [dT0, dT1, dT2, tq] at a1 a2
      linear_combination (1 / 4 : ℂ) * a1 - (1 / 4 : ℂ) * a2
    · rw [x1, x0]
      show _ = (2 * c - 2) * (q 0 1 p - q 1 0 p)
      have a1 := E0 0 1 (by decide) p
      have a2 := E0 1 0 (by decide) p
      simp only [dT0, dT1, dT2, tq] at a1 a2
      linear_combination (1 / 4 : ℂ) * a1 - (1 / 4 : ℂ) * a2
    · rcases fin3 a with rfl | rfl | rfl
      · show lap (fun p => q 1 2 p - q 2 1 p) p = -((c - 1) * (c - 3)) * (q 1 2 p - q 2 1 p)
        rw [ldf (hs 1 2) (hs 2 1), hl, hl]
        ring
      · show lap (fun p => q 2 0 p - q 0 2 p) p = -((c - 1) * (c - 3)) * (q 2 0 p - q 0 2 p)
        rw [ldf (hs 2 0) (hs 0 2), hl, hl]
        ring
      · show lap (fun p => q 0 1 p - q 1 0 p) p = -((c - 1) * (c - 3)) * (q 0 1 p - q 1 0 p)
        rw [ldf (hs 0 1) (hs 1 0), hl, hl]
        ring
  have s21 : q 2 1 = q 1 2 := funext fun p => (sub_eq_zero.mp (vz 0 p)).symm
  have s20 : q 2 0 = q 0 2 := funext fun p => sub_eq_zero.mp (vz 1 p)
  have s10 : q 1 0 = q 0 1 := funext fun p => (sub_eq_zero.mp (vz 2 p)).symm
  have sy : ∀ a b, q a b = q b a := fun a b => by
    rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
      first | rfl | exact s10 | exact s20 | exact s21 | exact s10.symm | exact s20.symm | exact s21.symm
  have tpq : tp q = q := funext fun a => funext fun b => sy b a
  have F : ∀ a b p, dT q a b p + dT q b a p = (2 * c - 6) * q a b p := fun a b p => by
    have k := E a b p
    rw [tpq, tr p, mul_zero, ite_self, sy b a] at k
    linear_combination (1 / 4 : ℂ) * k
  -- 発散
  have dt : ∀ k p, Xd k (q 0 0) p + Xd k (q 1 1) p + Xd k (q 2 2) p = 0 := fun k p => by
    have e := Xd_zero_of tr k p
    rwa [Xd_add ((hs 0 0).add (hs 1 1)) (hs 2 2), Xd_add (hs 0 0) (hs 1 1)] at e
  let w : Fin 3 → S3 → ℂ := fun b p => (Xd 0 (q 0 b) p + Xd 1 (q 1 b) p) + Xd 2 (q 2 b) p
  have wx : ∀ k b p, Xd k (w b) p = (Xd k (Xd 0 (q 0 b)) p + Xd k (Xd 1 (q 1 b)) p) + Xd k (Xd 2 (q 2 b)) p := fun k b p => by
    show Xd k (fun p => (Xd 0 (q 0 b) p + Xd 1 (q 1 b) p) + Xd 2 (q 2 b) p) p = _
    rw [Xd_add (((hs 0 b).xd 0).add ((hs 1 b).xd 1)) ((hs 2 b).xd 2), Xd_add ((hs 0 b).xd 0) ((hs 1 b).xd 1)]
  have dE : ∀ k a b p, Xd k (dT q a b) p + Xd k (dT q b a) p = (2 * c - 6) * Xd k (q a b) p := fun k a b p => by
    rw [← Xd_add (frame_curl_sm hs a b) (frame_curl_sm hs b a), ← Xd_cmul (2 * c - 6) (hs a b),
      show (fun p => dT q a b p + dT q b a p) = fun p => (2 * c - 6) * q a b p from funext (F a b)]
  have d0 : ∀ k b p, Xd k (dT q 0 b) p = Xd k (Xd 1 (q 2 b)) p - Xd k (Xd 2 (q 1 b)) p := fun k b p =>
    Xd_diff ((hs 2 b).xd 1) ((hs 1 b).xd 2) k p
  have d1 : ∀ k b p, Xd k (dT q 1 b) p = Xd k (Xd 2 (q 0 b)) p - Xd k (Xd 0 (q 2 b)) p := fun k b p =>
    Xd_diff ((hs 0 b).xd 2) ((hs 2 b).xd 0) k p
  have d2 : ∀ k b p, Xd k (dT q 2 b) p = Xd k (Xd 0 (q 1 b)) p - Xd k (Xd 1 (q 0 b)) p := fun k b p =>
    Xd_diff ((hs 1 b).xd 0) ((hs 0 b).xd 1) k p
  have wz : ∀ a p, w a p = 0 := by
    have ws : ∀ a, Sm (w a) := fun a => (((hs 0 a).xd 0).add ((hs 1 a).xd 1)).add ((hs 2 a).xd 2)
    refine vec_zero c0 c1 c2 ws (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun a p => ?_)
    · have c01 := fun i j => comm01 (hs i j) p
      have c12 := fun i j => comm12 (hs i j) p
      have c20 := fun i j => comm20 (hs i j) p
      have e1 := dE 0 0 0 p
      have e2 := dE 1 0 1 p
      have e3 := dE 2 0 2 p
      rw [wx, wx]
      show _ = (2 * c - 2) * ((Xd 0 (q 0 0) p + Xd 1 (q 1 0) p) + Xd 2 (q 2 0) p)
      simp only [d0, d1, d2, s10, s20, s21] at e1 e2 e3 ⊢
      linear_combination e1 + e2 + e3 - 2 * dt 0 p - 2 * c01 0 2 - c12 0 0 + c12 1 1 + c12 2 2 - 2 * c20 0 1
    · have c01 := fun i j => comm01 (hs i j) p
      have c12 := fun i j => comm12 (hs i j) p
      have c20 := fun i j => comm20 (hs i j) p
      have e1 := dE 0 0 1 p
      have e2 := dE 1 1 1 p
      have e3 := dE 2 1 2 p
      rw [wx, wx]
      show _ = (2 * c - 2) * ((Xd 0 (q 0 1) p + Xd 1 (q 1 1) p) + Xd 2 (q 2 1) p)
      simp only [d0, d1, d2, s10, s20, s21] at e1 e2 e3 ⊢
      linear_combination e1 + e2 + e3 - 2 * dt 1 p - 2 * c01 1 2 - 2 * c12 0 1 + c20 0 0 - c20 1 1 + c20 2 2
    · have c01 := fun i j => comm01 (hs i j) p
      have c12 := fun i j => comm12 (hs i j) p
      have c20 := fun i j => comm20 (hs i j) p
      have e1 := dE 0 0 2 p
      have e2 := dE 1 1 2 p
      have e3 := dE 2 2 2 p
      rw [wx, wx]
      show _ = (2 * c - 2) * ((Xd 0 (q 0 2) p + Xd 1 (q 1 2) p) + Xd 2 (q 2 2) p)
      simp only [d0, d1, d2, s10, s20, s21] at e1 e2 e3 ⊢
      linear_combination e1 + e2 + e3 - 2 * dt 2 p + c01 0 0 + c01 1 1 - c01 2 2 - 2 * c12 0 2 - 2 * c20 1 2
    · have ladd : ∀ {f g : S3 → ℂ}, Sm f → Sm g → ∀ p, lap (fun p => f p + g p) p = lap f p + lap g p := fun {f g} hf hg p => by
        have e : ∀ k, Xd k (fun p => f p + g p) = fun p => Xd k f p + Xd k g p := fun k => funext fun p => Xd_add hf hg k p
        rw [lap_three, lap_three, lap_three, e, e, e, Xd_add (hf.xd 0) (hg.xd 0), Xd_add (hf.xd 1) (hg.xd 1),
          Xd_add (hf.xd 2) (hg.xd 2)]
        ring
      have lx : ∀ k i j, lap (Xd k (q i j)) p = -((c - 1) * (c - 3)) * Xd k (q i j) p := fun k i j => by
        rw [lap_Xd (hs i j), show lap (q i j) = fun p => -((c - 1) * (c - 3)) * q i j p from funext (hl i j), Xd_cmul _ (hs i j)]
      show lap (fun p => (Xd 0 (q 0 a) p + Xd 1 (q 1 a) p) + Xd 2 (q 2 a) p) p
        = -((c - 1) * (c - 3)) * ((Xd 0 (q 0 a) p + Xd 1 (q 1 a) p) + Xd 2 (q 2 a) p)
      rw [ladd (((hs 0 a).xd 0).add ((hs 1 a).xd 1)) ((hs 2 a).xd 2), ladd ((hs 0 a).xd 0) ((hs 1 a).xd 1), lx, lx, lx]
      ring
  have H : IsTT q := ⟨hs, sy, tr, fun b p => wz b p⟩
  refine mem_of_dT H fun a b p => ?_
  have k := F a b p
  rw [show dT q b a p = dT q a b p from congrFun ((dT_tt H).symm b a) p] at k
  linear_combination (1 / 2 : ℂ) * k

/-! ### Schur の補題 -/

section generic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 三つ組は不変な部分空間に制限できる -/
theorem triple_restrict {A B H : End ℂ V} {d : ℕ} (t : Triple (eOp A B) (fOp A B) H d) {K : Submodule ℂ V}
    (hA : ∀ v ∈ K, A v ∈ K) (hB : ∀ v ∈ K, B v ∈ K) (hH : ∀ v ∈ K, H v ∈ K) :
    Triple (eOp (A.restrict hA) (B.restrict hB)) (fOp (A.restrict hA) (B.restrict hB)) (H.restrict hH) d where
  he v := Subtype.ext (t.he v.1)
  hf v := Subtype.ext (t.hf v.1)
  ef v := Subtype.ext (t.ef v.1)
  cas v := Subtype.ext (t.cas v.1)

/-- 種類：定理（重、線形代数）。可換な二組の sl(2) が作用する空間で dim V = (d + 1)(d′ + 1) なら（既約）、
    0 でない不変な部分空間は全体だけ -/
theorem invariant_top [FiniteDimensional ℂ V] {β : V → V → ℂ} {A₁ B₁ H₁ A₂ B₂ H₂ : End ℂ V} {d d' : ℕ}
    (t₁ : Triple (eOp A₁ B₁) (fOp A₁ B₁) H₁ d) (t₂ : Triple (eOp A₂ B₂) (fOp A₂ B₂) H₂ d') (h : HForm β)
    (a₁ : ∀ u v, β (A₁ u) v = -β u (A₁ v)) (b₁ : ∀ u v, β (B₁ u) v = β u (B₁ v))
    (a₂ : ∀ u v, β (A₂ u) v = -β u (A₂ v)) (b₂ : ∀ u v, β (B₂ u) v = β u (B₂ v))
    (cAA : ∀ v, A₂ (A₁ v) = A₁ (A₂ v)) (cAB : ∀ v, A₂ (B₁ v) = B₁ (A₂ v)) (cBA : ∀ v, B₂ (A₁ v) = A₁ (B₂ v))
    (cBB : ∀ v, B₂ (B₁ v) = B₁ (B₂ v)) (cHA : ∀ v, H₂ (A₁ v) = A₁ (H₂ v)) (cHB : ∀ v, H₂ (B₁ v) = B₁ (H₂ v))
    (hf : finrank ℂ V = (d + 1) * (d' + 1)) (K : Submodule ℂ V) (iA₁ : ∀ v ∈ K, A₁ v ∈ K) (iB₁ : ∀ v ∈ K, B₁ v ∈ K)
    (iH₁ : ∀ v ∈ K, H₁ v ∈ K) (iA₂ : ∀ v ∈ K, A₂ v ∈ K) (iB₂ : ∀ v ∈ K, B₂ v ∈ K) (iH₂ : ∀ v ∈ K, H₂ v ∈ K)
    {u : V} (hu : u ∈ K) (u0 : u ≠ 0) : K = ⊤ := by
  haveI : Nontrivial K := ⟨⟨⟨u, hu⟩, 0, fun e => u0 (congrArg Subtype.val e)⟩⟩
  have form : HForm (V := K) fun u v => β u.1 v.1 :=
    ⟨fun u v w => h.add_left u.1 v.1 w.1, fun t u v => h.smul_left t u.1 v.1, fun u v w => h.add_right u.1 v.1 w.1,
      fun t u v => h.smul_right t u.1 v.1, fun v e => Subtype.ext (h.pos v.1 e)⟩
  have key := finrank_double (triple_restrict t₁ iA₁ iB₁ iH₁) (triple_restrict t₂ iA₂ iB₂ iH₂) form
    (fun u v => a₁ u.1 v.1) (fun u v => b₁ u.1 v.1) (fun u v => a₂ u.1 v.1) (fun u v => b₂ u.1 v.1)
    (fun v => Subtype.ext (cAA v.1)) (fun v => Subtype.ext (cAB v.1)) (fun v => Subtype.ext (cBA v.1))
    (fun v => Subtype.ext (cBB v.1)) (fun v => Subtype.ext (cHA v.1)) (fun v => Subtype.ext (cHB v.1))
  have pos : 0 < finrank ℂ K := finrank_pos
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le K) ?_)
  rw [hf]
  generalize finrank ℂ (LinearMap.ker (eOp (A₁.restrict iA₁) (B₁.restrict iB₁)) ⊓
    LinearMap.ker (eOp (A₂.restrict iA₂) (B₂.restrict iB₂)) : Submodule ℂ K) = m at key
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero, mul_zero] at key
      omega
    · exact h
  rw [key]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hm)

end generic

/-- 種類：定理（重）。V_c（c = ±n、n ≥ 3 を含む）の上の線形作用素が 𝒥_k と Y_k に可換なら、定数倍 -/
theorem schur_of {c : ℂ} {d N : ℕ} (hd : (c + 1) * (c + 3) = (d : ℂ) * ((d : ℂ) + 2))
    (hN : (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2)) (hf : finrank ℂ (eigC c) = (d + 1) * (N + 1))
    (A : End ℂ (eigC c)) (hJ : ∀ k v, A (opJ c k v) = opJ c k (A v)) (hY : ∀ k v, A (opY c k v) = opY c k (A v)) :
    ∃ μ : ℂ, ∀ v, A v = μ • v := by
  haveI := eigC_finite hN
  haveI : Nontrivial (eigC c) := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hf]; positivity)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
  refine ⟨μ, ?_⟩
  let K : Submodule ℂ (eigC c) := LinearMap.ker (A - μ • (1 : End ℂ (eigC c)))
  have mK : ∀ v, v ∈ K ↔ A v = μ • v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have iJ : ∀ k, ∀ v ∈ K, opJ c k v ∈ K := fun k v hv => by
    rw [mK] at hv ⊢
    rw [hJ, hv, map_smul]
  have iY : ∀ k, ∀ v ∈ K, opY c k v ∈ K := fun k v hv => by
    rw [mK] at hv ⊢
    rw [hY, hv, map_smul]
  have iS : ∀ (x : ℂ) (T : End ℂ (eigC c)), (∀ v ∈ K, T v ∈ K) → ∀ v ∈ K, (x • T) v ∈ K := fun x T h v hv => K.smul_mem x (h v hv)
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have uK : u ∈ K := (mK u).mpr hu.apply_eq_smul
  have aJ := adjJ c
  have aY := adjY c
  have co : ∀ (k l : Fin 3) (v : eigC c), opY c l (opJ c k v) = opJ c k (opY c l v) := fun k l v =>
    eigC_ext fun a b p => (jd_yd v.2.1 k l a b p).symm
  have top : K = ⊤ := invariant_top (tripleJ hd) (tripleY hN) (formV c) aJ.1 aJ.2 aY.1 aY.2
    (fun v => co 0 1 v)
    (fun v => by
      show opY c 1 (Complex.I • opJ c 1 v) = Complex.I • opJ c 1 (opY c 1 v)
      rw [map_smul, co])
    (fun v => by
      show Complex.I • opY c 0 (opJ c 0 v) = opJ c 0 (Complex.I • opY c 0 v)
      rw [map_smul, co])
    (fun v => by
      show Complex.I • opY c 0 (Complex.I • opJ c 1 v) = Complex.I • opJ c 1 (Complex.I • opY c 0 v)
      rw [map_smul, map_smul, co])
    (fun v => by
      show -Complex.I • opY c 2 (opJ c 0 v) = opJ c 0 (-Complex.I • opY c 2 v)
      rw [map_smul, co])
    (fun v => by
      show -Complex.I • opY c 2 (Complex.I • opJ c 1 v) = Complex.I • opJ c 1 (-Complex.I • opY c 2 v)
      rw [map_smul, map_smul, co, smul_comm])
    hf K (iJ 0) (iS Complex.I _ (iJ 1)) (iS (-Complex.I) _ (iJ 2)) (iY 1) (iS Complex.I _ (iY 0)) (iS (-Complex.I) _ (iY 2)) uK hu.2
  intro v
  exact (mK v).mp (by rw [top]; exact Submodule.mem_top)

/-- V_c の c = ±n での数 d, N -/
theorem dims {n : ℕ} (hn : 3 ≤ n) {c : ℂ} (hc : c = n ∨ c = -(n : ℂ)) : ∃ d N : ℕ,
    (c + 1) * (c + 3) = (d : ℂ) * ((d : ℂ) + 2) ∧ (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2) ∧
      finrank ℂ (eigC c) = (d + 1) * (N + 1) ∧ c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : ((3 + M : ℕ) : ℂ) = (M : ℂ) + 3 := by push_cast; ring
  have ne : ∀ j : ℕ, j < 3 → ((3 + M : ℕ) : ℂ) ≠ j := fun j hj h => by
    have := Nat.cast_injective (R := ℂ) h
    omega
  have n0 : ((3 + M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne 0 (by norm_num)
  have n1 : ((3 + M : ℕ) : ℂ) ≠ 1 := by exact_mod_cast ne 1 (by norm_num)
  have n2 : ((3 + M : ℕ) : ℂ) ≠ -1 := fun h => by
    have h2 : ((3 + M + 1 : ℕ) : ℂ) = 0 := by rw [Nat.cast_add, h]; norm_num
    exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h2)
  rcases hc with rfl | rfl
  · refine ⟨M + 4, M, by rw [e]; push_cast; ring, by rw [e]; ring, ?_, n0, n1, n2⟩
    rw [e, finrank_plus]
  · refine ⟨M, M + 4, by rw [e]; ring, by rw [e]; push_cast; ring, ?_, neg_ne_zero.mpr n0, fun h => n2 (by rw [← h, neg_neg]),
      fun h => n1 (neg_injective h)⟩
    rw [e, finrank_minus]

/-- 種類：定理（重、同じ量子数の多重項はちょうど一つ）。c = ±n（n ≥ 3）と同じ Casimir の値をもつ、添字 2 個の
    なめらかな場の全体は V_c = {TT, Cq = cq} に等しく、その次元は (n − 2)(n + 2)（一つの既約な多重項の次元） -/
theorem same_numbers {n : ℕ} (hn : 3 ≤ n) {c : ℂ} (hc : c = n ∨ c = -(n : ℂ)) :
    {q : T3 | (∀ a b, Sm (q a b)) ∧
      (∀ a b p, Yd 0 (Yd 0 (q a b)) p + Yd 1 (Yd 1 (q a b)) p + Yd 2 (Yd 2 (q a b)) p = -((c - 1) * (c - 3)) * q a b p) ∧
      ∀ a b p, jd 0 (jd 0 q) a b p + jd 1 (jd 1 q) a b p + jd 2 (jd 2 q) a b p = -((c + 1) * (c + 3)) * q a b p}
      = (eigC c : Set T3) ∧ finrank ℂ (eigC c) = (n - 2) * (n + 2) := by
  obtain ⟨-, -, -, -, -, c0, c1, c2⟩ := dims hn hc
  refine ⟨Set.ext fun q => mult_iff c0 c1 c2 q, ?_⟩
  obtain ⟨e1, e2, e3⟩ := finrank_eigC hn
  rcases hc with rfl | rfl
  · rw [e1, e3]
  · rw [e2, e3]

/-! ### 背景と、添字 0 個・1 個の場 -/

/-- 種類：定理。背景のゲージ場 A^i = α θ^i（α は S³ の上で定数、α = −(1 + f)）と、背景の計量 δ_ab は、𝒥_k と Y_k で不変 -/
theorem background_invariant (α : ℂ) (k : Fin 3) :
    jd k (fun a b _ => if a = b then α else 0) = 0 ∧ yd k (fun a b _ => if a = b then α else 0) = 0 := by
  have n01 : ¬ (0 : Fin 3) = 1 := by decide
  have n02 : ¬ (0 : Fin 3) = 2 := by decide
  have n10 : ¬ (1 : Fin 3) = 0 := by decide
  have n12 : ¬ (1 : Fin 3) = 2 := by decide
  have n20 : ¬ (2 : Fin 3) = 0 := by decide
  have n21 : ¬ (2 : Fin 3) = 1 := by decide
  refine ⟨funext fun a => funext fun b => funext fun p => ?_, funext fun a => funext fun b => funext fun p => Yd_const _ k p⟩
  show jd k (fun a b _ => if a = b then α else 0) a b p = 0
  rw [jd_exp, show Xd k ((fun (a b : Fin 3) (_ : S3) => if a = b then α else 0) a b) p = 0 from Xd_const _ k p]
  rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, n01, n02, n10, n12, n20, n21, if_true, if_false] <;> ring

/-- 添字 1 個の場への 𝒥_k（定義）：X_k v_a + 2ε_kad v_d -/
noncomputable def jv (k : Fin 3) (v : Fin 3 → S3 → ℂ) (a : Fin 3) (p : S3) : ℂ :=
  Xd k (v a) p + 2 * (ec k a 0 * v 0 p + ec k a 1 * v 1 p + ec k a 2 * v 2 p)

/-- 種類：定理（重）。添字 1 個の場（シフト N^a、ゲージ場の時間成分 δA^i_0、ゲージ変換のパラメータ）と、添字 0 個の場（ラプス）は、
    重力波の c = ±n（n ≥ 3）と同じ量子数の成分を含まない -/
theorem lower_index_none {n : ℕ} (hn : 3 ≤ n) {c : ℂ} (hc : c = n ∨ c = -(n : ℂ)) :
    (∀ v : Fin 3 → S3 → ℂ, (∀ a, Sm (v a)) →
      (∀ a p, Yd 0 (Yd 0 (v a)) p + Yd 1 (Yd 1 (v a)) p + Yd 2 (Yd 2 (v a)) p = -((c - 1) * (c - 3)) * v a p) →
      (∀ a p, jv 0 (jv 0 v) a p + jv 1 (jv 1 v) a p + jv 2 (jv 2 v) a p = -((c + 1) * (c + 3)) * v a p) → v = 0) ∧
    ∀ u : S3 → ℂ, Sm u → (∀ p, Yd 0 (Yd 0 u) p + Yd 1 (Yd 1 u) p + Yd 2 (Yd 2 u) p = -((c - 1) * (c - 3)) * u p) →
      (∀ p, Xd 0 (Xd 0 u) p + Xd 1 (Xd 1 u) p + Xd 2 (Xd 2 u) p = -((c + 1) * (c + 3)) * u p) → u = 0 := by
  obtain ⟨-, -, -, -, -, c0, c1, c2⟩ := dims hn hc
  constructor
  · intro v hs hY hJ
    have hl : ∀ a p, lap (v a) p = -((c - 1) * (c - 3)) * v a p := fun a p => by rw [← lapY_eq (hs a), hY]
    have X : ∀ l k a p, Xd l (jv k v a) p = Xd l (Xd k (v a)) p
        + 2 * (ec k a 0 * Xd l (v 0) p + ec k a 1 * Xd l (v 1) p + ec k a 2 * Xd l (v 2) p) := fun l k a p => by
      show Xd l (fun p => Xd k (v a) p + 2 * (ec k a 0 * v 0 p + ec k a 1 * v 1 p + ec k a 2 * v 2 p)) p = _
      rw [Xd_add ((hs a).xd k) (sm3 (hs 0) (hs 1) (hs 2) _ _ _), Xd3 (hs 0) (hs 1) (hs 2)]
    have u : ∀ k (w : Fin 3 → S3 → ℂ) a p, jv k w a p
        = Xd k (w a) p + 2 * (ec k a 0 * w 0 p + ec k a 1 * w 1 p + ec k a 2 * w 2 p) := fun _ _ _ _ => rfl
    have C0 : ∀ p, jv 0 (jv 0 v) 0 p + jv 1 (jv 1 v) 0 p + jv 2 (jv 2 v) 0 p
        = lap (v 0) p - 4 * (Xd 1 (v 2) p - Xd 2 (v 1) p) - 8 * v 0 p := fun p => by
      rw [u 0 (jv 0 v), u 1 (jv 1 v), u 2 (jv 2 v), X, X, X, lap_three]
      simp only [u, ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222]
      ring
    have C1 : ∀ p, jv 0 (jv 0 v) 1 p + jv 1 (jv 1 v) 1 p + jv 2 (jv 2 v) 1 p
        = lap (v 1) p - 4 * (Xd 2 (v 0) p - Xd 0 (v 2) p) - 8 * v 1 p := fun p => by
      rw [u 0 (jv 0 v), u 1 (jv 1 v), u 2 (jv 2 v), X, X, X, lap_three]
      simp only [u, ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222]
      ring
    have C2 : ∀ p, jv 0 (jv 0 v) 2 p + jv 1 (jv 1 v) 2 p + jv 2 (jv 2 v) 2 p
        = lap (v 2) p - 4 * (Xd 0 (v 1) p - Xd 1 (v 0) p) - 8 * v 2 p := fun p => by
      rw [u 0 (jv 0 v), u 1 (jv 1 v), u 2 (jv 2 v), X, X, X, lap_three]
      simp only [u, ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222]
      ring
    funext a p
    refine vec_zero c0 c1 c2 hs (fun p => ?_) (fun p => ?_) (fun p => ?_) hl a p
    · have k := C0 p
      rw [hJ, hl] at k
      linear_combination (1 / 4 : ℂ) * k
    · have k := C1 p
      rw [hJ, hl] at k
      linear_combination (1 / 4 : ℂ) * k
    · have k := C2 p
      rw [hJ, hl] at k
      linear_combination (1 / 4 : ℂ) * k
  · intro u hs hY hX
    funext p
    have k1 := hX p
    rw [← lap_three, ← lapY_eq hs, hY] at k1
    have k : (8 * c) * u p = 0 := by linear_combination k1
    exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero (by norm_num) c0)

/-! ### 選択則 -/

/-- 添字 2 個のなめらかな場の空間（定義） -/
noncomputable def SmT : Submodule ℂ T3 where
  carrier := {q | ∀ a b, Sm (q a b)}
  zero_mem' := fun _ _ => Sm.const 0
  add_mem' := fun h k a b => (h a b).add (k a b)
  smul_mem' := fun t _ h a b => (h a b).cmul t

/-- なめらかな場の空間の上の 𝒥_k（定義） -/
noncomputable def jS (k : Fin 3) : SmT →ₗ[ℂ] SmT where
  toFun q := ⟨jd k q.1, jd_sm q.2 k⟩
  map_add' q r := Subtype.ext (funext fun a => funext fun b => funext fun p => by
    show jd k (q.1 + r.1) a b p = jd k q.1 a b p + jd k r.1 a b p
    rw [jd_exp, jd_exp, jd_exp, show Xd k ((q.1 + r.1) a b) p = Xd k (q.1 a b) p + Xd k (r.1 a b) p from Xd_add (q.2 a b) (r.2 a b) k p]
    simp only [Pi.add_apply]
    ring)
  map_smul' t q := Subtype.ext (funext fun a => funext fun b => funext fun p => by
    show jd k (t • q.1) a b p = t * jd k q.1 a b p
    rw [jd_exp, jd_exp, show Xd k ((t • q.1) a b) p = t * Xd k (q.1 a b) p from Xd_cmul t (q.2 a b) k p]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring)

/-- なめらかな場の空間の上の Y_k（定義） -/
noncomputable def yS (k : Fin 3) : SmT →ₗ[ℂ] SmT where
  toFun q := ⟨yd k q.1, fun a b => Sm.yd (q.2 a b) k⟩
  map_add' q r := Subtype.ext (funext fun a => funext fun b => funext fun p => Yd_add (q.2 a b) (r.2 a b) k p)
  map_smul' t q := Subtype.ext (funext fun a => funext fun b => funext fun p => Yd_cmul t (q.2 a b) k p)

/-- 回転と可換な線形作用素（定義）：なめらかな場の空間の上で 𝒥_k と Y_k に可換 -/
structure Equivariant (L : SmT →ₗ[ℂ] SmT) : Prop where
  hJ : ∀ k q, L (jS k q) = jS k (L q)
  hY : ∀ k q, L (yS k q) = yS k (L q)

/-- V_c の元をなめらかな場とみる（定義） -/
noncomputable def inc (c : ℂ) : eigC c →ₗ[ℂ] SmT where
  toFun q := ⟨q.1, q.2.1.sm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 種類：定理（重）。回転と可換な線形作用素は V_c（c = ±n）を V_c に移し、その上で定数倍 -/
theorem equivariant_scalar {n : ℕ} (hn : 3 ≤ n) {c : ℂ} (hc : c = n ∨ c = -(n : ℂ)) {L : SmT →ₗ[ℂ] SmT} (hL : Equivariant L) :
    ∃ μ : ℂ, ∀ q : SmT, q.1 ∈ eigC c → L q = μ • q := by
  obtain ⟨d, N, hd, hN, hf, c0, c1, c2⟩ := dims hn hc
  have pres : ∀ q : SmT, q.1 ∈ eigC c → (L q).1 ∈ eigC c := fun q hq => by
    obtain ⟨-, y, j⟩ := (mult_iff c0 c1 c2 q.1).mpr hq
    have ey : yS 0 (yS 0 q) + yS 1 (yS 1 q) + yS 2 (yS 2 q) = (-((c - 1) * (c - 3))) • q :=
      Subtype.ext (funext fun a => funext fun b => funext fun p => y a b p)
    have ej : jS 0 (jS 0 q) + jS 1 (jS 1 q) + jS 2 (jS 2 q) = (-((c + 1) * (c + 3))) • q :=
      Subtype.ext (funext fun a => funext fun b => funext fun p => j a b p)
    have ky := congrArg L ey
    have kj := congrArg L ej
    rw [map_add, map_add, map_smul, hL.hY, hL.hY, hL.hY, hL.hY, hL.hY, hL.hY] at ky
    rw [map_add, map_add, map_smul, hL.hJ, hL.hJ, hL.hJ, hL.hJ, hL.hJ, hL.hJ] at kj
    exact (mult_iff c0 c1 c2 (L q).1).mp ⟨(L q).2,
      fun a b p => congrFun (congrFun (congrFun (congrArg Subtype.val ky) a) b) p,
      fun a b p => congrFun (congrFun (congrFun (congrArg Subtype.val kj) a) b) p⟩
  let A : End ℂ (eigC c) :=
    { toFun := fun v => ⟨(L (inc c v)).1, pres _ v.2⟩
      map_add' := fun u v => Subtype.ext (by
        show (L (inc c (u + v))).1 = (L (inc c u)).1 + (L (inc c v)).1
        rw [map_add, map_add]
        rfl)
      map_smul' := fun t v => Subtype.ext (by
        show (L (inc c (t • v))).1 = t • (L (inc c v)).1
        rw [map_smul, map_smul]
        rfl) }
  obtain ⟨μ, h⟩ := schur_of hd hN hf A
    (fun k v => by
      have e : (L (jS k (inc c v))).1 = (jS k (L (inc c v))).1 := congrArg Subtype.val (hL.hJ k (inc c v))
      exact Subtype.ext e)
    (fun k v => by
      have e : (L (yS k (inc c v))).1 = (yS k (L (inc c v))).1 := congrArg Subtype.val (hL.hY k (inc c v))
      exact Subtype.ext e)
  refine ⟨μ, fun q hq => ?_⟩
  have e : (A ⟨q.1, hq⟩).1 = (μ • (⟨q.1, hq⟩ : eigC c)).1 := congrArg Subtype.val (h ⟨q.1, hq⟩)
  exact Subtype.ext e

/-- 種類：定理（重、混合の選択則）。(重力波, ゲージ場) の組 (q₀, q₁) に線形に作用し、回転と可換な作用素 (Σ_j L_0j q_j, Σ_j L_1j q_j) は、
    V_c（c = n または −n）の元の組の上で 2 × 2 の数の行列 M になる。どちらの成分も V_c に戻るので、混合はヘリシティ c ごと -/
theorem selection_rule {n : ℕ} (hn : 3 ≤ n) {c : ℂ} (hc : c = n ∨ c = -(n : ℂ)) {L : Fin 2 → Fin 2 → SmT →ₗ[ℂ] SmT}
    (hL : ∀ i j, Equivariant (L i j)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ q : Fin 2 → SmT, (∀ j, (q j).1 ∈ eigC c) →
      ∀ i, ∑ j, L i j (q j) = ∑ j, M i j • q j ∧ (∑ j, L i j (q j)).1 ∈ eigC c := by
  choose M hM using fun i j => equivariant_scalar hn hc (hL i j)
  refine ⟨M, fun q hq i => ?_⟩
  have e : ∑ j, L i j (q j) = ∑ j, M i j • q j := Finset.sum_congr rfl fun j _ => hM i j (q j) (hq j)
  refine ⟨e, ?_⟩
  rw [e, Fin.sum_univ_two]
  exact (eigC c).add_mem ((eigC c).smul_mem _ (hq 0)) ((eigC c).smul_mem _ (hq 1))

/-- 種類：定理。c = n と c = −n の空間は 0 しか共有しない（作用素が V_c を V_c に移すことは `selection_rule`） -/
theorem helicity_disjoint {n : ℕ} (hn : 3 ≤ n) {q : T3} (h1 : q ∈ eigC (n : ℂ)) (h2 : q ∈ eigC (-(n : ℂ))) : q = 0 := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext a b p
  have x := h1.2 a b p
  have y := h2.2 a b p
  have z : (2 * (n : ℂ)) * q a b p = 0 := by linear_combination y - x
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero two_ne_zero n0)

end CFT.Mixing
