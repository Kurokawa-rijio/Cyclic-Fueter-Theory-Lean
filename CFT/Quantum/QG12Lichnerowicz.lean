/-
  QG12 負モードの有無・第3段 (b-2) (2026-11-22 夜間):
  Riemann = g ⊙ P の分解と TT テンソルへの Lichnerowicz 作用素の表示

  命題帳 QG12-3b: U_β の橋の TT スペクトル (Lichnerowicz 作用素の負固有値
  の有無・個数)。前段 (3b-1) で Ricci テンソルを U から書き下した。
  この段では共形平坦性 (Weyl = 0) のもとでの Riemann テンソルの分解と、
  TT テンソルに対する Lichnerowicz 作用素の曲率項を形式化する。

  規約 (このモジュール全体で固定):
  * 正規直交枠 (g_ij = δ_ij) での成分で考える。R = tr Ric。
  * Schouten テンソル (n = 4): P = (1/2)(Ric - (R/6)δ)。
  * Kulkarni–Nomizu 積:
      (g ⊙ P)_{ijkl} = δ_{ik} P_{jl} + δ_{jl} P_{ik} - δ_{il} P_{jk} - δ_{jk} P_{il}
    この符号では Ric の縮約 Ric_{jl} = Σ_i R_{ijil} が Ric 自身を再現する
    (qg12_kn_ricci_of_schouten)。Weyl = 0 (共形平坦) のとき
    Riemann = g ⊙ P が Riemann テンソルそのもの。
  * Lichnerowicz 作用素の二次形式 (TT テンソル h に対して):
      Q_L(h) = ‖∇h‖² + 2 T(h) - 2 tr(Ric h²),
      T(h) = Σ_{i,j,k,l} R_{iklj} h_{ij} h_{kl}
    ここで 2 R_{iklj} h^{kl} - R_{ik} h^k_j - R_{jk} h^k_i が
    Δ_L h = ∇*∇h + 2 Riem(h) - 2 Ric(h) の曲率部。
    上の Q_L の形は、この Riemann の符号規約と対になる定義である。
  * 主結果: TT (対称・tr h = 0) なら曲率部は
      2 T(h) - 2 tr(Ric h²) = -(R/3) tr(h²)。
    橋は R = 0 なので曲率部は 0 になり、Q_L(h) は勾配項 ‖∇h‖² のみ
    (≥ 0) になる。すなわち TT 部門には曲率由来の負モードはなく、
    負モードはすべて共形方向 (QG12-2b の無限個) で、輪郭回転で除かれる。
    勾配項の正値性そのもの (rough Laplacian の解析) はこのモジュールでは
    形式化せず、上の代数恒等式が本体である。
  * 対照例: 球面 (Ric = 12δ, R = 48) では曲率部は -16 tr(h²) < 0。

  検証 (sympy, /tmp/qg12_3b2_check.py, /tmp/qg12_3b2_gen.py, 有理数で厳密):
  * Ric(KN) = 2P + trP·δ、tr Ric(KN) = 6 trP。
  * TT: T(h) = 2 tr(P h²)、C(h) = -(R/3) tr(h²)。
  * Tolman (正規直交枠 Ric = diag(-3/4,1/4,1/4,1/4), R = 0):
    P = Ric/2、TT h = diag(1,-1,0,0) で T = tr(Ric h²) = -1/2、C = 0。
  * 球面 h = diag(1,-1,0,0): T = 8、tr(Ric h²) = 24、C = -32 = -(48/3)·2。

  定理 14 件、定義 5 件。
-/
import CFT.Quantum.QG12RicciBridge
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Finset

namespace CFT.QG12

/-- Schouten テンソル (n = 4, 正規直交枠): P = (1/2)(Ric - (R/6)δ)、R = tr Ric。 -/
noncomputable def qg12Schouten (Ric : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (Ric - (Matrix.trace Ric / 6) • (1 : Matrix (Fin 4) (Fin 4) ℝ))

/-- Kulkarni–Nomizu 積 (g ⊙ P)_{ijkl} (g = δ の正規直交枠)。 -/
noncomputable def qg12KN (P : Matrix (Fin 4) (Fin 4) ℝ) (i j k l : Fin 4) : ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) i k * P j l
    + (1 : Matrix (Fin 4) (Fin 4) ℝ) j l * P i k
    - (1 : Matrix (Fin 4) (Fin 4) ℝ) i l * P j k
    - (1 : Matrix (Fin 4) (Fin 4) ℝ) j k * P i l

/-- 曲率の二次形式 T(h) = Σ_{i,j,k,l} R_{iklj} h_{ij} h_{kl}。 -/
noncomputable def qg12CurvQuad (Riem : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Riem i k l j * h i j * h k l

/-- Lichnerowicz 作用素の二次形式の曲率部: 2 T(h) - 2 tr(Ric h²)。 -/
noncomputable def qg12LichCurvPart (Riem : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Ric h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  2 * qg12CurvQuad Riem h - 2 * Matrix.trace (Ric * h * h)

/-- Tolman プロファイルの Ricci テンソル (正規直交枠、ℓ = 2、点 (1,0,0,0))。
    δ-枠の diag(-3,1,1,1) (QG12-3b-1) に U⁻² = 1/4 を掛けたもの。 -/
noncomputable def qg12TolmanRicOrtho : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(-3 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4]

/-- Schouten テンソルのトレース: tr P = R/6。 -/
theorem qg12_schouten_trace (Ric : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (qg12Schouten Ric) = Matrix.trace Ric / 6 := by
  have h4 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℝ) = 4 := by
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  rw [qg12Schouten, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, h4]
  simp only [smul_eq_mul]
  ring

/-- Schouten テンソルは Ric が対称なら対称。 -/
theorem qg12_schouten_symm (Ric : Matrix (Fin 4) (Fin 4) ℝ)
    (hRic : ∀ i j, Ric i j = Ric j i) (i j : Fin 4) :
    qg12Schouten Ric i j = qg12Schouten Ric j i := by
  have hd : (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
      = (1 : Matrix (Fin 4) (Fin 4) ℝ) j i := by
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [Matrix.one_apply, h, h']
  simp only [qg12Schouten, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [hRic i j, hd]

/-- Kulkarni–Nomizu 積の Ricci 縮約: Σ_i R_{ijil} = 2 P_{jl} + trP · δ_{jl}。 -/
theorem qg12_kn_ricci_apply (P : Matrix (Fin 4) (Fin 4) ℝ) (j l : Fin 4) :
    ∑ i, qg12KN P i j i l
      = 2 * P j l
        + Matrix.trace P * (1 : Matrix (Fin 4) (Fin 4) ℝ) j l := by
  have h1 : ∑ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) i i * P j l = 4 * P j l := by
    simp [Matrix.one_apply_eq]
  have h2 : ∑ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) j l * P i i
      = (1 : Matrix (Fin 4) (Fin 4) ℝ) j l * Matrix.trace P := by
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
  have h3 : ∑ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l * P j i = P j l := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ l (fun i => P j i)]
    simp
  have h4 : ∑ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) j i * P i l = P j l := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => P i l)]
    simp
  simp only [qg12KN, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- Kulkarni–Nomizu 積のスカラー曲率: tr Ric(KN) = 6 trP。 -/
theorem qg12_kn_scalar (P : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ j, ∑ i, qg12KN P i j i j = 6 * Matrix.trace P := by
  simp_rw [qg12_kn_ricci_apply]
  simp only [Matrix.one_apply_eq, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ht : ∑ j, P j j = Matrix.trace P := rfl
  rw [ht, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Schouten テンソルから作った KN 積は Ric を再現する: Riemann = g ⊙ P。 -/
theorem qg12_kn_ricci_of_schouten (Ric : Matrix (Fin 4) (Fin 4) ℝ) (j l : Fin 4) :
    ∑ i, qg12KN (qg12Schouten Ric) i j i l = Ric j l := by
  rw [qg12_kn_ricci_apply, qg12_schouten_trace]
  simp only [qg12Schouten, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- R = 0 なら Schouten テンソルは P = Ric/2。 -/
theorem qg12_schouten_of_trace_zero (Ric : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : Matrix.trace Ric = 0) :
    qg12Schouten Ric = (1 / 2 : ℝ) • Ric := by
  rw [qg12Schouten, hR]
  simp

/-- Tolman の Ricci (正規直交枠) はトレースレス: R = 0。 -/
theorem qg12_tolman_ric_ortho_trace :
    Matrix.trace qg12TolmanRicOrtho = 0 := by
  norm_num [qg12TolmanRicOrtho, Matrix.trace_diagonal, Fin.sum_univ_four]

/-- Tolman の Schouten テンソルは P = Ric/2。 -/
theorem qg12_tolman_schouten :
    qg12Schouten qg12TolmanRicOrtho = (1 / 2 : ℝ) • qg12TolmanRicOrtho :=
  qg12_schouten_of_trace_zero _ qg12_tolman_ric_ortho_trace

/-- Tolman の KN 積は Ricci を再現する。 -/
theorem qg12_tolman_kn_ricci (j l : Fin 4) :
    ∑ i, qg12KN (qg12Schouten qg12TolmanRicOrtho) i j i l
      = qg12TolmanRicOrtho j l :=
  qg12_kn_ricci_of_schouten _ j l

/-- 曲率の二次形式の一般恒等式 (h 対称):
    T(h) = 2 tr(P h²) - 2 tr(h) tr(P h)。
    KN 積の 4 項を δ の崩壊で三重和に落とし、トレースと照合する。 -/
theorem qg12_curv_quad_eq (P h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : ∀ i j, h i j = h j i) :
    qg12CurvQuad (qg12KN P) h
      = 2 * Matrix.trace (P * h * h)
        - 2 * Matrix.trace h * Matrix.trace (P * h) := by
  have hD : ∀ (a : Fin 4 → ℝ) (i : Fin 4),
      ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l * a l = a i := by
    intro a i
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ i a]
    simp
  -- 4 項への分解後の各項を三重和に落とす
  have c1 : ∑ i, ∑ j, ∑ k, ∑ l,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i l * P k j * h i j * h k l
      = ∑ i, ∑ j, ∑ k, P k j * h i j * h k i := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hrw : ∀ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l * P k j * h i j * h k l
        = (P k j * h i j) * ((1 : Matrix (Fin 4) (Fin 4) ℝ) i l * h k l) := by
      intro l; ring
    rw [Finset.sum_congr rfl (fun l _ => hrw l), ← Finset.mul_sum, hD]
  have hD2 : ∀ (a : Fin 4 → ℝ) (j : Fin 4),
      ∑ k, (1 : Matrix (Fin 4) (Fin 4) ℝ) k j * a k = a j := by
    intro a j
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ j a]
    simp
  have c2 : ∑ i, ∑ j, ∑ k, ∑ l,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) k j * P i l * h i j * h k l
      = ∑ i, ∑ k, ∑ l, P i l * h k l * h i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : ∀ j, ∑ k, ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) k j * P i l * h i j * h k l
        = h i j * ∑ l, P i l * h j l := by
      intro j
      have s1 : ∀ k, ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) k j * P i l * h i j * h k l
          = ((1 : Matrix (Fin 4) (Fin 4) ℝ) k j * h i j) * (∑ l, P i l * h k l) := by
        intro k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun k _ => s1 k)]
      have s2 : ∀ k, ((1 : Matrix (Fin 4) (Fin 4) ℝ) k j * h i j) * (∑ l, P i l * h k l)
          = (1 : Matrix (Fin 4) (Fin 4) ℝ) k j * (h i j * ∑ l, P i l * h k l) := by
        intro k; ring
      rw [Finset.sum_congr rfl (fun k _ => s2 k), hD2]
    rw [Finset.sum_congr rfl (fun j _ => e2 j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have c3 : ∑ i, ∑ j, ∑ k, ∑ l,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * P k l * h i j * h k l
      = ∑ i, ∑ k, ∑ l, P k l * h k l * h i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have s1 : ∀ j k, ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * P k l * h i j * h k l
        = ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j * h i j) * (∑ l, P k l * h k l) := by
      intro j k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => s1 j k))]
    have s2 : ∀ j, ∑ k, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j * h i j) * (∑ l, P k l * h k l)
        = ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j * h i j) * (∑ k, ∑ l, P k l * h k l) := by
      intro j
      rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j _ => s2 j)]
    have s3 : ∀ j, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j * h i j) * (∑ k, ∑ l, P k l * h k l)
        = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * (h i j * (∑ k, ∑ l, P k l * h k l)) := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => s3 j), hD]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have c4 : ∑ i, ∑ j, ∑ k, ∑ l,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) k l * P i j * h i j * h k l
      = ∑ i, ∑ j, ∑ k, P i j * h i j * h k k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hrw : ∀ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) k l * P i j * h i j * h k l
        = (P i j * h i j) * ((1 : Matrix (Fin 4) (Fin 4) ℝ) k l * h k l) := by
      intro l; ring
    rw [Finset.sum_congr rfl (fun l _ => hrw l), ← Finset.mul_sum, hD]
  -- 三重和とトレースの照合
  have u1 : ∑ i, ∑ j, ∑ k, P k j * h i j * h k i
      = Matrix.trace (P * h * h) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hh 1 0, hh 2 0, hh 2 1, hh 3 0, hh 3 1, hh 3 2]
    ring
  have u2 : ∑ i, ∑ k, ∑ l, P i l * h k l * h i k
      = Matrix.trace (P * h * h) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hh 1 0, hh 2 0, hh 2 1, hh 3 0, hh 3 1, hh 3 2]
    ring
  have hS : ∑ k, ∑ l, P k l * h k l = Matrix.trace (P * h) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hh 1 0, hh 2 0, hh 2 1, hh 3 0, hh 3 1, hh 3 2]
  have step : ∑ i, ∑ k, ∑ l, P k l * h k l * h i i
      = Matrix.trace h * (∑ k, ∑ l, P k l * h k l) := by
    show ∑ i, ∑ k, ∑ l, P k l * h k l * h i i
      = (∑ i, h i i) * (∑ k, ∑ l, P k l * h k l)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have u3 : ∑ i, ∑ k, ∑ l, P k l * h k l * h i i
      = Matrix.trace h * Matrix.trace (P * h) := by
    rw [step, ← hS]
  have step4 : ∑ i, ∑ j, ∑ k, P i j * h i j * h k k
      = (∑ i, ∑ j, P i j * h i j) * (∑ k, h k k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have u4 : ∑ i, ∑ j, ∑ k, P i j * h i j * h k k
      = Matrix.trace h * Matrix.trace (P * h) := by
    rw [step4]
    rw [show (∑ i, ∑ j, P i j * h i j) = Matrix.trace (P * h) from hS]
    rw [show (∑ k, h k k) = Matrix.trace h from rfl]
    ring
  -- KN 積の 4 項への分解
  have split : qg12CurvQuad (qg12KN P) h
      = (∑ i, ∑ j, ∑ k, ∑ l,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) i l * P k j * h i j * h k l)
        + (∑ i, ∑ j, ∑ k, ∑ l,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) k j * P i l * h i j * h k l)
        - (∑ i, ∑ j, ∑ k, ∑ l,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * P k l * h i j * h k l)
        - (∑ i, ∑ j, ∑ k, ∑ l,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) k l * P i j * h i j * h k l) := by
    simp only [qg12CurvQuad, qg12KN, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [split, c1, c2, c3, c4, u1, u2, u3, u4]
  ring

/-- TT (tr h = 0) なら T(h) = 2 tr(P h²)。 -/
theorem qg12_curv_quad_tt (P h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : ∀ i j, h i j = h j i)
    (htr : Matrix.trace h = 0) :
    qg12CurvQuad (qg12KN P) h = 2 * Matrix.trace (P * h * h) := by
  rw [qg12_curv_quad_eq P h hh, htr]
  simp

/-- TT テンソルに対する Lichnerowicz 曲率部:
    2 T(h) - 2 tr(Ric h²) = -(R/3) tr(h²)。 -/
theorem qg12_lich_curv_tt (Ric h : Matrix (Fin 4) (Fin 4) ℝ)
    (hRic : ∀ i j, Ric i j = Ric j i) (hh : ∀ i j, h i j = h j i)
    (htr : Matrix.trace h = 0) :
    qg12LichCurvPart (qg12KN (qg12Schouten Ric)) Ric h
      = -(Matrix.trace Ric / 3) * Matrix.trace (h * h) := by
  simp only [qg12LichCurvPart]
  rw [qg12_curv_quad_tt _ h hh htr]
  have htrPh : Matrix.trace (qg12Schouten Ric * h * h)
      = (1 / 2 : ℝ) * Matrix.trace (Ric * h * h)
        - (Matrix.trace Ric / 12) * Matrix.trace (h * h) := by
    have e : qg12Schouten Ric * h * h
        = (1 / 2 : ℝ) • (Ric * h * h
          - (Matrix.trace Ric / 6) • (h * h)) := by
      rw [qg12Schouten]
      simp only [smul_mul_assoc, sub_mul, one_mul]
    rw [e, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul]
    simp only [smul_eq_mul]
    ring
  rw [htrPh]
  ring

/-- 橋は R = 0 なので、TT に対する Lichnerowicz 曲率部は 0。 -/
theorem qg12_lich_curv_bridge (Ric h : Matrix (Fin 4) (Fin 4) ℝ)
    (hRic : ∀ i j, Ric i j = Ric j i) (hh : ∀ i j, h i j = h j i)
    (htr : Matrix.trace h = 0) (hR : Matrix.trace Ric = 0) :
    qg12LichCurvPart (qg12KN (qg12Schouten Ric)) Ric h = 0 := by
  rw [qg12_lich_curv_tt Ric h hRic hh htr, hR]
  simp

/-- 対照例: 球面 (Ric = 12δ, R = 48) では曲率部は -16 tr(h²)。 -/
theorem qg12_lich_curv_sphere (h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : ∀ i j, h i j = h j i) (htr : Matrix.trace h = 0) :
    qg12LichCurvPart
        (qg12KN (qg12Schouten ((12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))))
        ((12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) h
      = -16 * Matrix.trace (h * h) := by
  have hRic : ∀ i j, ((12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j
      = ((12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) j i := by
    intro i j
    simp [Matrix.one_apply, eq_comm]
  have htrR : Matrix.trace ((12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 48 := by
    have h1 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℝ) = 4 := by
      norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    rw [Matrix.trace_smul, h1]
    norm_num
  rw [qg12_lich_curv_tt _ h hRic hh htr, htrR]
  norm_num

end CFT.QG12
