/-
  XV.13 の部品：球対称な SU(2) の接続の空間成分 (w = u + iv, a) と、重力の側の二つの拘束の式を、
  θ = q̄ dq で書いた形から四元数の積で計算する。関数 u, v, a, r, k, b と、A・G・K の形は入力。

  点は (s, q)、q は単位四元数。θ を i の成分 θ_i と残り θ_⊥ に分け、一つの形
    A = θ_i + α i ds + (u + v i) θ_⊥      （`conB 1 α u v`）
  だけを使う。計算は四元数の積 ij = k と、直線に沿った本当の微分（`QSlice.dex`）だけで行う。

  ゲージ場としての読み方（α = −a/2）：
    * `curvB_eq`：曲率は (u′ − 2αv) + (v′ + 2αu) i = Dw（Dw = w′ − iaw）と 1 − |w|² だけでできる
    * `cs_density`：首の接続 θ_i（w = 0、a = 0）を基準にした Chern–Simons 形式は −2(a(1 − |w|²) + Im(w̄ w′))。
      値は (∂_s, qj, qk) で評価したもの。二つの Chern–Simons 形式の単純な差とは、完全形式の分だけ違う
    * `S_from_quaternion`：`SelfDual.S` は、その −1/2 倍の s についての積分（a の微分可能性を仮定）
    * `Bm_from_quaternion`：`SelfDual.Bm` は −Re(δA ∧ F) の積分。S の一次の変化になるのは、端で h_u = h_v = 0 のとき（`S_expand`）
    * `energyB_eq`：磁場の側の大きさ Σ|2F|²。電場は含まない
  重力としての読み方（実の部分 G と、外への曲がり方 K の組。G + ιK で、ι は i, j, k と可換な虚数単位）：
    G = θ_i + r′ θ_⊥、 K = −(k/2) i ds + b i θ_⊥
    * `extr_frame`：b = r·κ のとき K = −(1/2)(k E_∥ + κ E_⊥)。E は切り口の枠 `QSlice.frE`
    * `ham_eq`・`mom_eq`：G + ιK の曲率を枠で縮めると、実の部分は 2(1 − r′² + b² − 2r(r″ − kb))/r²、
      虚の部分は 2(b′ − k r′)/r。Hamilton の拘束と運動量の拘束（動径成分）の、重力の側である。
      型の r1 は任意の関数で、拘束と読めるのは r1 = r′ のとき。虚の部分の全体の符号は K の向きの約束による

  断り：
    * 球対称の形は入力。拘束の右辺（物質）、作用、量子化の規則 Π = −iħδ は、ここからは出ていない
    * k、b が切り口の外的曲率であることは、枠の成分での定義である。時間の向きの計量からは導いていない
-/
import CFT.Junction.SliceFromQuaternions
import CFT.Quantum.SelfDualState

namespace CFT.QField

open Quaternion CFT.QSlice

/-- 一つの形 c θ_i + α i ds + (u + v i) θ_⊥ -/
noncomputable def conB (c : ℝ) (α u v : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (w : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  (c • Pi (star q * w.2) + (α s * w.1) • qi) + (u s • Pp (star q * w.2) + v s • (qi * Pp (star q * w.2)))

/-- P ∧ Q（1 形式どうし） -/
noncomputable def wedge (P Q : ℝ × ℍ[ℝ] → ℍ[ℝ]) (x y : ℝ × ℍ[ℝ]) : ℍ[ℝ] := P x * Q y - P y * Q x

/-- 1 形式と 2 形式の外積 -/
noncomputable def wedge3 (P : ℝ × ℍ[ℝ] → ℍ[ℝ]) (F : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] → ℍ[ℝ]) (x y z : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  P x * F y z - P y * F x z + P z * F x y

/-- 曲率 dA + A∧A -/
noncomputable def curvB (α u v : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (x y : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  dex (conB 1 α u v) s q x y + wedge (conB 1 α u v s q) (conB 1 α u v s q) x y

/-- a = 0、v = 0 なら、切り口の接続 `conA` -/
theorem conB_real (W : ℝ → ℝ) : conB 1 (fun _ => 0) W (fun _ => 0) = conA W := by
  funext s q w; unfold conB conA; simp

theorem conB_line (c : ℝ) {α u v : ℝ → ℝ} {α1 u1 v1 s : ℝ} (hα : HasDerivAt α α1 s) (hu : HasDerivAt u u1 s) (hv : HasDerivAt v v1 s)
    (q : ℍ[ℝ]) (x y : ℝ × ℍ[ℝ]) :
    HasDerivAt (fun t : ℝ => conB c α u v (s + t * x.1) (q + t • x.2) y)
      ((c • Pi (star x.2 * y.2) + (α1 * x.1 * y.1) • qi)
        + (((u1 * x.1) • Pp (star q * y.2) + u s • Pp (star x.2 * y.2))
          + ((v1 * x.1) • (qi * Pp (star q * y.2)) + v s • (qi * Pp (star x.2 * y.2))))) 0 := by
  have e : (fun t : ℝ => conB c α u v (s + t * x.1) (q + t • x.2) y) = fun t : ℝ =>
      ((c • Pi (star q * y.2) + t • (c • Pi (star x.2 * y.2))) + (α (s + t * x.1) * y.1) • qi)
        + (u (s + t * x.1) • (Pp (star q * y.2) + t • Pp (star x.2 * y.2))
          + v (s + t * x.1) • (qi * Pp (star q * y.2) + t • (qi * Pp (star x.2 * y.2)))) := by
    funext t; unfold conB
    rw [line_mul, Pi_line, Pp_line, mul_add, mul_smul_comm, smul_add, smul_comm c t]
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => c • Pi (star q * y.2) + t • (c • Pi (star x.2 * y.2))) (c • Pi (star x.2 * y.2)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (c • Pi (star x.2 * y.2))).const_add (c • Pi (star q * y.2))
  have h2 : HasDerivAt (fun t : ℝ => (α (s + t * x.1) * y.1) • qi) ((α1 * x.1 * y.1) • qi) 0 :=
    ((along hα x.1).mul_const y.1).smul_const qi
  exact (h1.add h2).add ((line_smul hu x.1 _ _).add (line_smul hv x.1 _ _))

/-- 接ベクトルの上の外微分 -/
theorem dex_eq (c : ℝ) {α u v : ℝ → ℝ} {α1 u1 v1 s : ℝ} (hα : HasDerivAt α α1 s) (hu : HasDerivAt u u1 s) (hv : HasDerivAt v v1 s)
    {q : ℍ[ℝ]} (hq : star q * q = 1) (a b : ℝ) (x y : ℍ[ℝ]) :
    dex (conB c α u v) s q (a, q * x) (b, q * y) =
      ((c • Pi (star x * y) + (α1 * a * b) • qi)
        + (((u1 * a) • Pp y + u s • Pp (star x * y)) + ((v1 * a) • (qi * Pp y) + v s • (qi * Pp (star x * y)))))
      - ((c • Pi (star y * x) + (α1 * b * a) • qi)
        + (((u1 * b) • Pp x + u s • Pp (star y * x)) + ((v1 * b) • (qi * Pp x) + v s • (qi * Pp (star y * x))))) := by
  unfold dex
  rw [(conB_line c hα hu hv q _ _).deriv, (conB_line c hα hu hv q _ _).deriv]
  simp only [left_cancel hq, pair_cancel hq]

theorem conB_val (c : ℝ) (α u v : ℝ → ℝ) (s : ℝ) {q : ℍ[ℝ]} (hq : star q * q = 1) (a : ℝ) (x : ℍ[ℝ]) :
    conB c α u v s q (a, q * x) = (c • Pi x + (α s * a) • qi) + (u s • Pp x + v s • (qi * Pp x)) := by
  unfold conB; simp only [left_cancel hq]

/-- 曲率：動径の向きは Dw = (u′ − 2αv) + (v′ + 2αu) i、球面の向きは 1 − |w|²。ほかの成分はない -/
theorem curvB_eq {α u v : ℝ → ℝ} {α1 u1 v1 s : ℝ} (hα : HasDerivAt α α1 s) (hu : HasDerivAt u u1 s) (hv : HasDerivAt v v1 s)
    {q : ℍ[ℝ]} (hq : star q * q = 1) (a b : ℝ) {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0) :
    curvB α u v s q (a, q * x) (b, q * y) =
      (((u1 - 2 * α s * v s) • (1 : ℍ[ℝ]) + (v1 + 2 * α s * u s) • qi) * (a • Pp y - b • Pp x))
        + (-2 * (1 - u s ^ 2 - v s ^ 2) * (x.imJ * y.imK - x.imK * y.imJ)) • qi := by
  unfold curvB wedge
  rw [dex_eq 1 hα hu hv hq, conB_val 1 α u v s hq, conB_val 1 α u v s hq]
  ext <;> simp [Pi, Pp, qi, hx, hy] <;> ring

/-! ### ゲージ場としての読み方 -/

/-- 基準の接続 θ_i（首：w = 0、a = 0）を引いた残り -/
theorem sub_neck (α u v : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (w : ℝ × ℍ[ℝ]) :
    conB 1 α u v s q w - conB 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) s q w = conB 0 α u v s q w := by
  unfold conB; simp; abel

/-- 首の接続 θ_i を基準にした Chern–Simons 形式 Re(2B∧F₀ + B∧D₀B + (2/3)B∧B∧B)、B = A − θ_i -/
noncomputable def csRel (α u v : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (x y z : ℝ × ℍ[ℝ]) : ℝ :=
  let o : ℝ → ℝ := fun _ => 0
  let B := conB 0 α u v s q
  let N := conB 1 o o o s q
  (2 * (wedge3 B (curvB o o o s q) x y z).re
    + (wedge3 B (fun x y => dex (conB 0 α u v) s q x y + (wedge N B x y + wedge B N x y)) x y z).re
    + 2 / 3 * (wedge3 B (wedge B B) x y z).re)

theorem tangent0 (q : ℍ[ℝ]) : ((1, 0) : ℝ × ℍ[ℝ]) = (1, q * 0) := by rw [mul_zero]

/-- Chern–Simons 形式の値：−2(a(1 − |w|²) + Im(w̄ w′))、α = −a/2 -/
theorem cs_density {a u v : ℝ → ℝ} {a1 u1 v1 s : ℝ} (ha : HasDerivAt a a1 s) (hu : HasDerivAt u u1 s) (hv : HasDerivAt v v1 s)
    {q : ℍ[ℝ]} (hq : star q * q = 1) :
    csRel (fun s => -(a s) / 2) u v s q (1, 0) (0, q * qj) (0, q * qk)
      = -2 * (a s * (1 - u s ^ 2 - v s ^ 2) + (u s * v1 - v s * u1)) := by
  have hα : HasDerivAt (fun s => -(a s) / 2) (-a1 / 2) s := ha.neg.div_const 2
  have h0 := hasDerivAt_const s (0 : ℝ)
  rw [tangent0 q]
  unfold csRel wedge3
  simp only [curvB, wedge, dex_eq 0 hα hu hv hq, dex_eq 1 h0 h0 h0 hq, conB_val _ _ _ _ s hq]
  simp [Pi, Pp, qi, qj, qk]
  ring

/-- δA ∧ F の値 -/
theorem var_density {a u v : ℝ → ℝ} {a1 u1 v1 s : ℝ} (ha : HasDerivAt a a1 s) (hu : HasDerivAt u u1 s) (hv : HasDerivAt v v1 s)
    (da du dv : ℝ → ℝ) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    (wedge3 (conB 0 (fun s => -(da s) / 2) du dv s q) (curvB (fun s => -(a s) / 2) u v s q) (1, 0) (0, q * qj) (0, q * qk)).re
      = -(2 * du s * (v1 - a s * u s) - 2 * dv s * (u1 + a s * v s) + da s * (1 - u s ^ 2 - v s ^ 2)) := by
  have hα : HasDerivAt (fun s => -(a s) / 2) (-a1 / 2) s := ha.neg.div_const 2
  rw [tangent0 q]
  unfold wedge3
  rw [curvB_eq hα hu hv hq _ _ rfl rfl, curvB_eq hα hu hv hq _ _ rfl rfl, curvB_eq hα hu hv hq _ _ rfl rfl]
  simp only [conB_val _ _ _ _ s hq]
  simp [Pi, Pp, qi, qj, qk]
  ring

open CFT.SelfDual in
/-- 自己双対の状態の指数 S は、θ = q̄ dq から作った Chern–Simons 形式の −1/2 倍の積分（q によらない） -/
theorem S_from_quaternion (z : Fd) (da : Differentiable ℝ z.a) (p p' : ℝ) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    S p p' z = ∫ s in p..p', -(1 / 2) * csRel (fun s => -(z.a s) / 2) z.u z.v s q (1, 0) (0, q * qj) (0, q * qk) := by
  unfold S
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  rw [cs_density (da s).hasDerivAt (z.hu s) (z.hv s) hq]
  ring

open CFT.SelfDual in
/-- S の一次の変化 B[h] は −Re(δA ∧ F) の積分 -/
theorem Bm_from_quaternion (z h : Fd) (da : Differentiable ℝ z.a) (p p' : ℝ) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    Bm p p' z h = ∫ s in p..p', -(wedge3 (conB 0 (fun s => -(h.a s) / 2) h.u h.v s q) (curvB (fun s => -(z.a s) / 2) z.u z.v s q)
      (1, 0) (0, q * qj) (0, q * qk)).re := by
  unfold Bm
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  rw [var_density (da s).hasDerivAt (z.hu s) (z.hv s) h.a h.u h.v hq]
  ring

/-! ### 重力としての読み方 -/

/-- 外への曲がり方 K = −(k/2) i ds + b i θ_⊥ -/
noncomputable def extr (k b : ℝ → ℝ) : ℝ → ℍ[ℝ] → ℝ × ℍ[ℝ] → ℍ[ℝ] := conB 0 (fun s => -(k s) / 2) (fun _ => 0) b

/-- K は枠 E の i の部分と残りに、k と κ = b/r を掛けて −1/2 倍したもの -/
theorem extr_frame (k κ r : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (w : ℝ × ℍ[ℝ]) :
    extr k (fun s => r s * κ s) s q w = (-(1 / 2 : ℝ)) • (k s • Pi (frE r s q w) + κ s • Pp (frE r s q w)) := by
  unfold extr conB frE
  ext <;> simp [Pi, Pp, qi] <;> ring

/-- (G + ιK) の曲率の実の部分 dG + G∧G − K∧K -/
noncomputable def curvRe (g k b : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (x y : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  curv g s q x y - wedge (extr k b s q) (extr k b s q) x y

/-- (G + ιK) の曲率の虚の部分 dK + G∧K + K∧G -/
noncomputable def curvIm (g k b : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) (x y : ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  dex (extr k b) s q x y + (wedge (conA g s q) (extr k b s q) x y + wedge (extr k b s q) (conA g s q) x y)

theorem curvRe_eq {g : ℝ → ℝ} (k b : ℝ → ℝ) {g1 s : ℝ} (hg : HasDerivAt g g1 s) {q : ℍ[ℝ]} (hq : star q * q = 1)
    (c d : ℝ) {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0) :
    curvRe g k b s q (c, q * x) (d, q * y) =
      (g1 - k s * b s) • (c • Pp y - d • Pp x) + (-2 * (1 - g s ^ 2 + b s ^ 2) * (x.imJ * y.imK - x.imK * y.imJ)) • qi := by
  unfold curvRe wedge extr
  rw [curv_eq hg hq, conB_val _ _ _ _ s hq, conB_val _ _ _ _ s hq]
  ext <;> simp [Pi, Pp, qi, hx, hy] <;> ring

theorem curvIm_eq (g : ℝ → ℝ) {k b : ℝ → ℝ} {k1 b1 s : ℝ} (hk : HasDerivAt k k1 s) (hb : HasDerivAt b b1 s) {q : ℍ[ℝ]}
    (hq : star q * q = 1) (c d : ℝ) {x y : ℍ[ℝ]} (hx : x.re = 0) (hy : y.re = 0) :
    curvIm g k b s q (c, q * x) (d, q * y) = (b1 - k s * g s) • (qi * (c • Pp y - d • Pp x)) := by
  have hα : HasDerivAt (fun s => -(k s) / 2) (-k1 / 2) s := hk.neg.div_const 2
  unfold curvIm wedge extr
  rw [dex_eq 0 hα (hasDerivAt_const s (0 : ℝ)) hb hq, conB_val _ _ _ _ s hq, conB_val _ _ _ _ s hq]
  simp only [conA, left_cancel hq]
  ext <;> simp [Pi, Pp, qi, hx, hy] <;> ring

/-- 実の部分を枠で縮めたもの（`QSlice.scal` と同じ縮め方） -/
noncomputable def ham (r r1 k b : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) : ℝ :=
  4 * ((curvRe r1 k b s q e1 (e2 r s q) * (frE r s q e1 * frE r s q (e2 r s q))).re
    + (curvRe r1 k b s q e1 (e3 r s q) * (frE r s q e1 * frE r s q (e3 r s q))).re
    + (curvRe r1 k b s q (e2 r s q) (e3 r s q) * (frE r s q (e2 r s q) * frE r s q (e3 r s q))).re)

/-- 虚の部分を枠で縮めたもの -/
noncomputable def mom (r r1 k b : ℝ → ℝ) (s : ℝ) (q : ℍ[ℝ]) : ℝ :=
  2 * ((curvIm r1 k b s q e1 (e2 r s q) * frE r s q (e2 r s q)).re + (curvIm r1 k b s q e1 (e3 r s q) * frE r s q (e3 r s q)).re)

/-- r1 は任意の関数。r1 = r′ のとき、Hamilton の拘束の重力の側 ³R + K² − K_ijK^ij = ³R + 2(κ² + 2kκ)、κ = b/r -/
theorem ham_eq {r r1 : ℝ → ℝ} (k b : ℝ → ℝ) {r2 s : ℝ} (h1 : HasDerivAt r1 r2 s) (r0 : r s ≠ 0) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    ham r r1 k b s q = 2 * (1 - r1 s ^ 2 + b s ^ 2 - 2 * r s * (r2 - k s * b s)) / r s ^ 2 := by
  obtain ⟨A, B, C⟩ := frame_values r0 hq
  unfold ham
  rw [A, B, C]
  unfold e1 e2 e3
  rw [tangent0 q, curvRe_eq k b h1 hq _ _ rfl (by simp [qj]), curvRe_eq k b h1 hq _ _ rfl (by simp [qk]),
    curvRe_eq k b h1 hq _ _ (by simp [qj]) (by simp [qk])]
  simp [Pp, qi, qj, qk]
  field_simp
  ring

/-- r1 = r′ のとき、運動量の拘束の重力の側の動径成分 D_sK − D^jK_sj（全体の符号は K の向きの約束による） -/
theorem mom_eq {r : ℝ → ℝ} (r1 : ℝ → ℝ) {k b : ℝ → ℝ} {k1 b1 s : ℝ} (hk : HasDerivAt k k1 s) (hb : HasDerivAt b b1 s) (r0 : r s ≠ 0)
    {q : ℍ[ℝ]} (hq : star q * q = 1) : mom r r1 k b s q = 2 * (b1 - k s * r1 s) / r s := by
  obtain ⟨-, B, C⟩ := frame_values r0 hq
  unfold mom
  rw [B, C]
  unfold e1 e2 e3
  rw [tangent0 q, curvIm_eq r1 hk hb hq _ _ rfl (by simp [qj]), curvIm_eq r1 hk hb hq _ _ rfl (by simp [qk])]
  simp [Pp, qi, qj, qk]
  field_simp
  ring

/-- ゲージ場の大きさ Σ|2F|² = (1 − |w|²)²/r⁴ + 2|Dw|²/r² -/
theorem energyB_eq {a u v r : ℝ → ℝ} {a1 u1 v1 s : ℝ} (ha : HasDerivAt a a1 s) (hu : HasDerivAt u u1 s) (hv : HasDerivAt v v1 s)
    (r0 : r s ≠ 0) {q : ℍ[ℝ]} (hq : star q * q = 1) :
    4 * (normSq (curvB (fun s => -(a s) / 2) u v s q e1 (e2 r s q)) + normSq (curvB (fun s => -(a s) / 2) u v s q e1 (e3 r s q))
        + normSq (curvB (fun s => -(a s) / 2) u v s q (e2 r s q) (e3 r s q)))
      = (1 - u s ^ 2 - v s ^ 2) ^ 2 / r s ^ 4 + 2 * ((u1 + a s * v s) ^ 2 + (v1 - a s * u s) ^ 2) / r s ^ 2 := by
  have hα : HasDerivAt (fun s => -(a s) / 2) (-a1 / 2) s := ha.neg.div_const 2
  unfold e1 e2 e3
  rw [tangent0 q, curvB_eq hα hu hv hq _ _ rfl (by simp [qj]), curvB_eq hα hu hv hq _ _ rfl (by simp [qk]),
    curvB_eq hα hu hv hq _ _ (by simp [qj]) (by simp [qk])]
  simp only [normSq_def']
  simp [Pp, qi, qj, qk]
  field_simp
  ring

end CFT.QField
