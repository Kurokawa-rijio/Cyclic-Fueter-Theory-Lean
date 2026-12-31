/-
  ダンベルの切り口の曲率・捩れ・エネルギーを、単位四元数 q と θ = q̄ dq の積から計算する

  点を (s, q)(q は単位四元数)で表す。ホップ写像 n = q i q̄ で S² に落ちる(q は S² の上のホップ束の点で、
  帽子の S³ の点ではない)。θ = q̄ dq を i の成分 θ_i と残り θ_⊥(j, k の成分)に分ける。
  入力は、球対称の形と二つの関数 r(s)、W(s):
    接続  A = θ_i + W(s) θ_⊥、 枠  E = i ds − 2 r(s) i θ_⊥
  その先は四元数の積 ij = k だけで出る。外微分は、ℝ × ℍ の直線に沿った本当の微分で定義する。

  定理:
    * frame_is_radial、metric_eq:q E q̄ = n ds + r dn。だから |E|² = ds² + r²|dn|² で、S² の半径は r
    * maurer_cartan:W = 1 では A = θ で、曲率 dθ + θ∧θ = 0
    * monopole_part:q(A − θ)q̄ = −((1 − W)/2) n dn(W = 0 が首の単極子)
    * curv_*:F = dA + A∧A の成分は、W' と 1 − W² だけ。i の向き(ホップ写像のファイバー)の成分は 0
    * torsion_formula、lock_iff:捩れ dE + A∧E + E∧A は −2(r' − W) に比例し、捩れ 0 ⟺ W = r'(ロック)。
      すなわち W = r' は、A が枠 E のスピン接続であること
    * scal_eq、energy_eq:ロック W = r' の曲率から作ったスカラー曲率 ³R と、基底 i/2、j/2、k/2 での F の成分の二乗和は
        2(1 − r'² − 2rr'')/r²、 (1 − W²)²/r⁴ + 2W'²/r²
      (e2HamC で定義として置いていた二つの式)
    * slice_iff:四元数で書いた拘束 ³R = K Σ|2F|² は e2HamC と同値
    * exists_smooth_dumbbell_quaternion:角のあるダンベルに近づく滑らかなダンベルの族を、四元数の拘束で述べたもの
      (K = 2 は首の半径 1)。ロックの破れ |r' − W| は 2Cδ 以下。折り返しの対称性は exists_smooth_dumbbell にある

  断り:
    * 時間対称で電場なしの切り口だけ。拘束の形「³R = K Σ|2F|²」(K = 2ℓ²)そのものは入力(EYM の作用から来る)
    * r = 0 では SliceH は 0 = 0 となり、中身がない(極は含めない)
    * 座標成分での「スピン接続 = W = r'」は CFT/Unification/ActionSpinConnection.lean にもある
-/
import CFT.Junction.SmoothDumbbell
import Mathlib.Analysis.Quaternion

namespace CFT.QSlice

open Quaternion

/-- 虚数単位 i、j、k -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- i の成分 -/
def Pi (x : ℍ[ℝ]) : ℍ[ℝ] := ⟨0, x.imI, 0, 0⟩

/-- j, k の成分 -/
def Pp (x : ℍ[ℝ]) : ℍ[ℝ] := ⟨0, 0, x.imJ, x.imK⟩

/-- 接続 A = θ_i + W θ_⊥。u = (ds, dq) -/
noncomputable def conA (W : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (u : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  Pi (star q * u.2) + W s • Pp (star q * u.2)

/-- 枠 E = i ds − 2r i θ_⊥ -/
noncomputable def frE (r : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (u : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  u.1 • qi - r s • ((2 : ℝ) • (qi * Pp (star q * u.2)))

/-- 外微分(直線に沿った本当の微分) -/
noncomputable def dex (f : ℝ → ℍ[ℝ] → ℝ × ℍ[ℝ] → ℍ[ℝ]) (s : ℝ) (q : ℍ[ℝ]) (u v : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  deriv (fun t : ℝ => f (s + t * u.1) (q + t • u.2) v) 0 - deriv (fun t : ℝ => f (s + t * v.1) (q + t • v.2) u) 0

/-- 曲率 F = dA + A∧A -/
noncomputable def curv (W : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (u v : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  dex (conA W) s q u v + (conA W s q u * conA W s q v - conA W s q v * conA W s q u)

/-- 捩れ T = dE + A∧E + E∧A -/
noncomputable def tors (W r : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (u v : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  dex (frE r) s q u v + (conA W s q u * frE r s q v - frE r s q v * conA W s q u)
    - (conA W s q v * frE r s q u - frE r s q u * conA W s q v)

/-! ### 外微分の計算 -/

theorem Pi_line (x y : ℍ[ℝ]) (t : ℝ) : Pi (x + t • y) = Pi x + t • Pi y := by ext <;> simp [Pi]
theorem Pp_line (x y : ℍ[ℝ]) (t : ℝ) : Pp (x + t • y) = Pp x + t • Pp y := by ext <;> simp [Pp]

theorem line_mul (q p b : ℍ[ℝ]) (t : ℝ) : star (q + t • p) * b = star q * b + t • (star p * b) := by
  rw [star_add, Quaternion.star_smul, add_mul, smul_mul_assoc]

theorem along {f : ℝ → ℝ} {f1 s : ℝ} (hf : HasDerivAt f f1 s) (a : ℝ) : HasDerivAt (fun t : ℝ => f (s + t * a)) (f1 * a) 0 := by
  have h : HasDerivAt (fun t : ℝ => s + t * a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add s
  have hf' : HasDerivAt f f1 (s + 0 * a) := by simpa using hf
  exact hf'.comp 0 h

/-- f(s + ta)•(X + tY) の微分 -/
theorem line_smul {f : ℝ → ℝ} {f1 s : ℝ} (hf : HasDerivAt f f1 s) (a : ℝ) (X Y : ℍ[ℝ]) :
    HasDerivAt (fun t : ℝ => f (s + t * a) • (X + t • Y)) ((f1 * a) • X + f s • Y) 0 := by
  have h1 := along hf a
  have h2 : HasDerivAt (fun t : ℝ => X + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add X
  refine (h1.smul h2).congr_deriv ?_
  simp [add_comm]

theorem conA_line {W : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) (q : ℍ[ℝ]) (u v : ℝ × ℍ[ℝ]) :
    HasDerivAt (fun t : ℝ => conA W (s + t * u.1) (q + t • u.2) v)
      (Pi (star u.2 * v.2) + ((W1 * u.1) • Pp (star q * v.2) + W s • Pp (star u.2 * v.2))) 0 := by
  have e : (fun t : ℝ => conA W (s + t * u.1) (q + t • u.2) v) = fun t : ℝ =>
      (Pi (star q * v.2) + t • Pi (star u.2 * v.2)) + W (s + t * u.1) • (Pp (star q * v.2) + t • Pp (star u.2 * v.2)) := by
    funext t; unfold conA; rw [line_mul, Pi_line, Pp_line]
  rw [e]
  have h2 : HasDerivAt (fun t : ℝ => Pi (star q * v.2) + t • Pi (star u.2 * v.2)) (Pi (star u.2 * v.2)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi (star u.2 * v.2))).const_add (Pi (star q * v.2))
  exact h2.add (line_smul hW u.1 _ _)

theorem frE_line {r : ℝ → ℝ} {r1 s : ℝ} (hr : HasDerivAt r r1 s) (q : ℍ[ℝ]) (u v : ℝ × ℍ[ℝ]) :
    HasDerivAt (fun t : ℝ => frE r (s + t * u.1) (q + t • u.2) v)
      (-((r1 * u.1) • ((2 : ℝ) • (qi * Pp (star q * v.2))) + r s • ((2 : ℝ) • (qi * Pp (star u.2 * v.2))))) 0 := by
  have e : (fun t : ℝ => frE r (s + t * u.1) (q + t • u.2) v) = fun t : ℝ =>
      v.1 • qi - r (s + t * u.1) • ((2 : ℝ) • (qi * Pp (star q * v.2)) + t • ((2 : ℝ) • (qi * Pp (star u.2 * v.2)))) := by
    funext t; unfold frE
    rw [line_mul, Pp_line, mul_add, smul_add, mul_smul_comm, smul_comm (2 : ℝ) t]
  rw [e]
  exact (line_smul hr u.1 _ _).const_sub _

/-! ### 単位四元数の上の接ベクトル q x(x は純虚) -/

theorem left_cancel {q : ℍ[ℝ]} (hq : star q * q = 1) (x : ℍ[ℝ]) : star q * (q * x) = x := by
  rw [← mul_assoc, hq, one_mul]
theorem pair_cancel {q : ℍ[ℝ]} (hq : star q * q = 1) (x y : ℍ[ℝ]) : star (q * x) * (q * y) = star x * y := by
  rw [star_mul, mul_assoc, left_cancel hq]

/-- 接ベクトルの上の曲率 -/
theorem curv_eq {W : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) {q : ℍ[ℝ]} (hq : star q * q = 1) (a b : ℝ) (x y : ℍ[ℝ]) :
    curv W s q (a, q * x) (b, q * y) =
      (Pi (star x * y) + ((W1 * a) • Pp y + W s • Pp (star x * y)))
        - (Pi (star y * x) + ((W1 * b) • Pp x + W s • Pp (star y * x)))
        + ((Pi x + W s • Pp x) * (Pi y + W s • Pp y) - (Pi y + W s • Pp y) * (Pi x + W s • Pp x)) := by
  unfold curv dex
  rw [(conA_line hW q _ _).deriv, (conA_line hW q _ _).deriv]
  simp only [conA, left_cancel hq, pair_cancel hq]

/-- 捩れは r' − W に比例する。W = r' ⟺ A は枠 E のスピン接続(ロック) -/
theorem torsion_formula {W r : ℝ → ℝ} {r1 s : ℝ} (hr : HasDerivAt r r1 s) {q : ℍ[ℝ]}
    (hq : star q * q = 1) (a b : ℝ) {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0) :
    tors W r s q (a, q * x) (b, q * y) = (-2 * (r1 - W s)) • (qi * (a • Pp y - b • Pp x)) := by
  unfold tors dex
  rw [(frE_line hr q _ _).deriv, (frE_line hr q _ _).deriv]
  simp only [conA, frE, left_cancel hq, pair_cancel hq]
  ext <;> simp [Pi, Pp, qi, hx, hy] <;> ring

theorem lock_torsion_free {r : ℝ → ℝ} {r1 : ℝ → ℝ} {s : ℝ} (hr : HasDerivAt r (r1 s) s) {q : ℍ[ℝ]}
    (hq : star q * q = 1) (a b : ℝ) {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0) :
    tors r1 r s q (a, q * x) (b, q * y) = 0 := by
  rw [torsion_formula hr hq a b hx hy, sub_self, mul_zero, zero_smul]

/-- θ = q̄ dq の曲率は 0(dθ = −θ∧θ) -/
theorem maurer_cartan {s : ℝ} {q : ℍ[ℝ]} (hq : star q * q = 1) (a b : ℝ) {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0) :
    curv (fun _ => 1) s q (a, q * x) (b, q * y) = 0 := by
  rw [curv_eq (hasDerivAt_const s (1 : ℝ)) hq]
  ext <;> simp [Pi, Pp, hx, hy] <;> ring

/-! ### 正規直交枠の成分 -/

/-- ホップ写像 n = q i q̄ -/
def hopf (q : ℍ[ℝ]) : ℍ[ℝ] := q * qi * star q

/-- dn = p i q̄ + q i p̄（定義。hopf の微分であることは、ここでは示していない） -/
def dhopf (q p : ℍ[ℝ]) : ℍ[ℝ] := p * qi * star q + q * qi * star p

theorem dhopf_eq (q : ℍ[ℝ]) {x : ℍ[ℝ]} (hx : x.re = 0) : dhopf q (q * x) = q * (-((2 : ℝ) • (qi * Pp x))) * star q := by
  have k : x * qi + qi * star x = -((2 : ℝ) • (qi * Pp x)) := by ext <;> simp [Pp, qi, hx] <;> ring
  rw [← k]
  unfold dhopf
  rw [star_mul]
  simp only [mul_add, add_mul, mul_assoc]

/-- 枠は q E q̄ = n ds + r dn:切り口の計量が ds² + r² dΩ² であること -/
theorem frame_is_radial {r : ℝ → ℝ} {s : ℝ} {q : ℍ[ℝ]} (hq : star q * q = 1) (a : ℝ) {x : ℍ[ℝ]} (hx : x.re = 0) :
    q * frE r s q (a, q * x) * star q = a • hopf q + r s • dhopf q (q * x) := by
  rw [dhopf_eq q hx]
  unfold frE hopf
  rw [left_cancel hq]
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul, smul_neg, mul_assoc]

/-- |E|² = ds² + r² |dn|² -/
theorem metric_eq {r : ℝ → ℝ} {s : ℝ} {q : ℍ[ℝ]} (hq : star q * q = 1) (a : ℝ) {x : ℍ[ℝ]} (hx : x.re = 0) :
    normSq (frE r s q (a, q * x)) = a ^ 2 + r s ^ 2 * normSq (dhopf q (q * x)) := by
  have n1 : normSq q = 1 := by
    have h := congrArg normSq hq
    rw [map_mul, normSq_star, map_one] at h
    nlinarith [normSq_nonneg (a := q)]
  rw [dhopf_eq q hx, map_mul, map_mul, normSq_star, n1, one_mul, mul_one]
  unfold frE
  rw [left_cancel hq]
  simp only [normSq_def']
  simp [Pp, qi]
  ring

/-- q(A − θ)q̄ = −((1 − W)/2) n dn。左辺は A のゲージ変換 qAq̄ − dq q̄ にあたる（この読みは Lean の外） -/
theorem monopole_part {W : ℝ → ℝ} {s : ℝ} {q : ℍ[ℝ]} (hq : star q * q = 1) (a : ℝ) {x : ℍ[ℝ]} (hx : x.re = 0) :
    q * (conA W s q (a, q * x) - x) * star q = (-((1 - W s) / 2)) • (hopf q * dhopf q (q * x)) := by
  rw [dhopf_eq q hx]
  have e : hopf q * (q * (-((2 : ℝ) • (qi * Pp x))) * star q) = q * (qi * (-((2 : ℝ) • (qi * Pp x)))) * star q := by
    unfold hopf
    calc q * qi * star q * (q * (-((2 : ℝ) • (qi * Pp x))) * star q)
        = q * qi * (star q * q) * (-((2 : ℝ) • (qi * Pp x))) * star q := by simp only [mul_assoc]
      _ = _ := by rw [hq, mul_one]; simp only [mul_assoc]
  rw [e, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  unfold conA
  rw [left_cancel hq]
  ext <;> simp [Pi, Pp, qi, hx] <;> ring

/-- A = θ_i + W θ_⊥ の形の中で、捩れ 0 ⟺ W = r' -/
theorem lock_iff {W r : ℝ → ℝ} {r1 s : ℝ} (hr : HasDerivAt r r1 s) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    (∀ (a b : ℝ) (x y : ℍ[ℝ]), x.re = 0 → y.re = 0 → tors W r s q (a, q * x) (b, q * y) = 0) ↔ W s = r1 := by
  constructor
  · intro h
    have k := h 1 0 0 qj rfl rfl
    rw [torsion_formula hr hq 1 0 rfl rfl] at k
    have k3 := congrArg QuaternionAlgebra.imK k
    simp [Pp, qi, qj] at k3
    linarith
  · intro h a b x y hx hy
    rw [torsion_formula hr hq a b hx hy, h, sub_self, mul_zero, zero_smul]

/-- 切り口に沿った単位ベクトル -/
def e1 : ℝ × ℍ[ℝ] := (1, 0)
/-- S² の向きの単位ベクトル q j/(2r)、q k/(2r) -/
noncomputable def e2 (r : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) : ℝ × ℍ[ℝ] := (0, q * ((2 * r s)⁻¹ • qj))
noncomputable def e3 (r : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) : ℝ × ℍ[ℝ] := (0, q * ((2 * r s)⁻¹ • qk))

/-- 枠の値は i、−k、j:正規直交 -/
theorem frame_values {r : ℝ → ℝ} {s : ℝ} (r0 : r s ≠ 0) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    frE r s q e1 = qi ∧ frE r s q (e2 r s q) = -qk ∧ frE r s q (e3 r s q) = qj := by
  refine ⟨?_, ?_, ?_⟩
  · unfold frE e1; ext <;> simp [Pp, qi]
  · unfold frE e2; rw [left_cancel hq]
    ext <;> simp [Pp, qi, qj, qk]
    field_simp
  · unfold frE e3; rw [left_cancel hq]
    ext <;> simp [Pp, qi, qj, qk]
    field_simp

/-- ホップ写像のファイバーの向き q i の成分は 0(切り口に落ちる) -/
theorem curv_fibre {W : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) {q : ℍ[ℝ]} (hq : star q * q = 1) (b : ℝ) {y : ℍ[ℝ]}
    (hy : y.re = 0) : curv W s q (0, q * qi) (b, q * y) = 0 := by
  rw [curv_eq hW hq]
  ext <;> simp [Pi, Pp, qi, hy] <;> ring

theorem curv_12 {W r : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    curv W s q e1 (e2 r s q) = (W1 * (2 * r s)⁻¹) • qj := by
  have h := curv_eq hW hq 1 0 0 ((2 * r s)⁻¹ • qj)
  rw [mul_zero] at h
  unfold e1 e2; rw [h]
  ext <;> simp [Pi, Pp, qj]

theorem curv_13 {W r : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    curv W s q e1 (e3 r s q) = (W1 * (2 * r s)⁻¹) • qk := by
  have h := curv_eq hW hq 1 0 0 ((2 * r s)⁻¹ • qk)
  rw [mul_zero] at h
  unfold e1 e3; rw [h]
  ext <;> simp [Pi, Pp, qk]

theorem curv_23 {W r : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    curv W s q (e2 r s q) (e3 r s q) = (-2 * (1 - W s ^ 2) * (2 * r s)⁻¹ ^ 2) • qi := by
  unfold e2 e3; rw [curv_eq hW hq]
  ext <;> simp [Pi, Pp, qi, qj, qk]
  ring

/-- 断面曲率の係数の由来:曲率 F は枠の値に [F, ·] で作用し、⟨[F, E_b], E_a⟩ = 2 Re(F E_a E_b)(⟨x, y⟩ = −Re(xy))。
純虚の四元数の恒等式。D²E = [F, E] と、`scal` が断面曲率の和であることは標準の事実として使い、ここでは示していない -/
theorem sectional {F Ea Eb : ℍ[ℝ]} (hF : F.re = 0) (ha : Ea.re = 0) (hb : Eb.re = 0) :
    -((F * Eb - Eb * F) * Ea).re = 2 * (F * (Ea * Eb)).re := by
  simp [hF, ha, hb]; ring

/-- ロックの曲率から作ったスカラー曲率 ³R = 2Σ K_ab、K_ab = 2 Re(F(e_a, e_b)·E(e_a)E(e_b)) -/
noncomputable def scal (r r1 : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) : ℝ :=
  4 * ((curv r1 s q e1 (e2 r s q) * (frE r s q e1 * frE r s q (e2 r s q))).re
    + (curv r1 s q e1 (e3 r s q) * (frE r s q e1 * frE r s q (e3 r s q))).re
    + (curv r1 s q (e2 r s q) (e3 r s q) * (frE r s q (e2 r s q) * frE r s q (e3 r s q))).re)

/-- ゲージ場の大きさ Σ|2F(e_a, e_b)|²(2F の係数は、基底 i/2、j/2、k/2 での F の成分) -/
noncomputable def energy (W r : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) : ℝ :=
  4 * (normSq (curv W s q e1 (e2 r s q)) + normSq (curv W s q e1 (e3 r s q)) + normSq (curv W s q (e2 r s q) (e3 r s q)))

theorem scal_eq {r r1 : ℝ → ℝ} {r2 s : ℝ} (h1 : HasDerivAt r1 r2 s) (r0 : r s ≠ 0) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    scal r r1 s q = 2 * (1 - r1 s ^ 2 - 2 * r s * r2) / r s ^ 2 := by
  obtain ⟨a, b, c⟩ := frame_values r0 hq
  unfold scal
  rw [curv_12 h1 hq, curv_13 h1 hq, curv_23 h1 hq, a, b, c]
  simp [qi, qj, qk]
  field_simp
  ring

theorem energy_eq {W r : ℝ → ℝ} {W1 s : ℝ} (hW : HasDerivAt W W1 s) (r0 : r s ≠ 0) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    energy W r s q = (1 - W s ^ 2) ^ 2 / r s ^ 4 + 2 * W1 ^ 2 / r s ^ 2 := by
  unfold energy
  rw [curv_12 hW hq, curv_13 hW hq, curv_23 hW hq]
  simp only [normSq_def']
  simp [qi, qj, qk]
  field_simp
  ring

/-! ### 拘束 -/

/-- 四元数で書いた切り口の拘束:³R(枠 E のスピン接続の曲率)= K·Σ|2F(A)|²、すべての単位四元数 q で -/
def SliceH (K : ℝ) (r W : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ q : ℍ[ℝ], star q * q = 1 → scal r (deriv r) s q = K * energy W r s q

/-- 四元数の拘束は、一般の拘束 e2HamC と同値 -/
theorem slice_iff {K : ℝ} {r W : ℝ → ℝ} {s : ℝ} (r0 : r s ≠ 0) (h2 : DifferentiableAt ℝ (deriv r) s)
    (hW : DifferentiableAt ℝ W s) :
    SliceH K r W s ↔ CFT.E2.e2HamC K (r s) (deriv r s) (deriv (deriv r) s) (W s) (deriv W s) := by
  unfold SliceH CFT.E2.e2HamC
  constructor
  · intro h
    have k := h 1 (by simp)
    rwa [scal_eq h2.hasDerivAt r0 (by simp), energy_eq hW.hasDerivAt r0 (by simp)] at k
  · intro h q hq
    rw [scal_eq h2.hasDerivAt r0 hq, energy_eq hW.hasDerivAt r0 hq]; exact h

open Set CFT.TwistDirac.Dumbbell in
/-- 【J2・J3、四元数の形】θ = q̄ dq から作った枠と接続で、拘束を厳密にみたす C^∞ のダンベルの族が、
角のあるダンベル(ロック W = r')に近づく。ロックの破れ |r' − W| は 2Cδ 以下 -/
theorem exists_smooth_dumbbell_quaternion {L : ℝ} (hL : 0 < L) :
    ∃ C δ0 : ℝ, 0 < C ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ δ, 0 < δ → δ < δ0 → ∃ r W : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧
      (∀ ρ ∈ Ioo 0 (Real.pi + L), 0 < r ρ ∧ SliceH 2 r W ρ) ∧
      (∀ ρ, δ ≤ |ρ - Real.pi / 2| → δ ≤ |ρ - (Real.pi / 2 + L)| → r ρ = rD L ρ ∧ W ρ = WD L ρ) ∧
      ∀ ρ, |r ρ - rD L ρ| ≤ C * δ ^ 2 ∧ |deriv r ρ - WD L ρ| ≤ C * δ ∧ |W ρ - WD L ρ| ≤ C * δ ∧
        |deriv r ρ - W ρ| ≤ 2 * C * δ ∧ |deriv (deriv r) ρ| ≤ C ∧ |deriv W ρ| ≤ C := by
  obtain ⟨C, δ0, C0, d0, d1, H⟩ := CFT.SmoothJunction.exists_smooth_dumbbell hL
  refine ⟨C, δ0, C0, d0, d1, fun δ h h' => ?_⟩
  obtain ⟨r, W, rs, Ws, hc, hex, hb, -⟩ := H δ h h'
  refine ⟨r, W, rs, Ws, fun ρ hρ => ⟨(hc ρ hρ).1, (slice_iff (hc ρ hρ).1.ne' ?_ ?_).mpr (hc ρ hρ).2⟩, hex, fun ρ => ?_⟩
  · exact ((contDiff_infty_iff_deriv.mp rs).2.differentiable (by simp)) ρ
  · exact (Ws.differentiable (by simp)) ρ
  · obtain ⟨a, b, c, d, e⟩ := hb ρ
    refine ⟨a, b, c, ?_, d, e⟩
    calc |deriv r ρ - W ρ| = |(deriv r ρ - WD L ρ) - (W ρ - WD L ρ)| := by ring_nf
      _ ≤ |deriv r ρ - WD L ρ| + |W ρ - WD L ρ| := abs_sub _ _
      _ ≤ 2 * C * δ := by linarith

end CFT.QSlice
