/-
  XI.7-B の重力の部分、6 段目の後半:Einstein の 16 成分と、4 次元の方程式の解の存在

  RadialEYMH の解 (W, h, m, σ) から L = √N σ、A = 1/√N を作ると、
    G_tt、G_rr、G_θθ、G_φφ が 2α²(T^YM + T^Φ) に等しく、ほかの成分は両辺とも 0。
  G_θθ には L'' が要る。W''、h'' は Yang–Mills と Higgs の式から、m''、σ'' は m'、σ' の式の微分から出る。

  定理:
    * four_dim_of_radial:RadialEYMH の解は、すべての r > 0 と sin θ ≠ 0 で EYMH4 の全成分をみたす
    * exists_gravitating_four_dim:小さい結合で、RadialEYMH と EYMH4 の両方をみたす解があり、W、h、m は平坦な単極子に
      O(ε²) で近い(RadialEYMH が W、h、m、σ の微分可能性を保証する。EYMH4 は deriv で書いてあり、それだけでは保証しない)

  断り:逆向きは述べていない。r = 0 と極 sin θ = 0 を除いた点での方程式。中心での滑らかさは MonopoleSmooth。
-/
import CFT.Quantum.MonopoleFourDim
import CFT.Quantum.MonopoleGravity

namespace CFT.MonopoleFourDim

open Real Set Filter Topology CFT.DiagonalMetricCurvature CFT.YMAnsatz
open CFT.PsMonopole (RadialEYMH Near Rough exists_gravitating)

/-! ### Einstein テンソルの表(QuarticMaxwellBlackHole の einSph_static と同じもの) -/

/-- 静的な場合の Einstein テンソルの表（定義） -/
noncomputable def einTab (N A r s N1 A1 N2 : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![(A ^ 3 * N ^ 2 - A * N ^ 2 + 2 * A1 * N ^ 2 * r) / (A ^ 3 * r ^ 2), 0, 0, 0],
    ![0, -(A ^ 2 * N ^ 3 - N ^ 3 - 2 * N ^ 2 * N1 * r) / (N ^ 3 * r ^ 2), 0, 0],
    ![0, 0, r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
      / (A ^ 3 * N ^ 3), 0],
    ![0, 0, 0, s ^ 2 * (r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
      / (A ^ 3 * N ^ 3))]]

/-- 補題（中）：静的な場合の `einSph` は表 `einTab` -/
theorem einSph_static (N A r s c N1 A1 N2 A2 : ℝ) :
    einSph N A r s c 0 N1 0 A1 0 1 0 0 N2 0 0 A2 0 0 0 = einTab N A r s N1 A1 N2 := by
  have h00 : (A ^ 3 * N ^ 2 + A ^ 3 * 0 ^ 2 + 2 * A ^ 2 * 0 * r * 0 - 2 * A * N ^ 2 * r * 0
      - A * N ^ 2 * 1 ^ 2 + 2 * A1 * N ^ 2 * r * 1) / (A ^ 3 * r ^ 2)
      = (A ^ 3 * N ^ 2 - A * N ^ 2 + 2 * A1 * N ^ 2 * r) / (A ^ 3 * r ^ 2) := by ring1
  have h01 : -2 * (A * N * 0 - A * N1 * 0 - 0 * N * 1) / (A * N * r) = 0 := by ring1
  have h11 : -(A ^ 2 * N ^ 3 + 2 * A ^ 2 * N * r * 0 + A ^ 2 * N * 0 ^ 2
      - 2 * A ^ 2 * 0 * r * 0 - N ^ 3 * 1 ^ 2 - 2 * N ^ 2 * N1 * r * 1) / (N ^ 3 * r ^ 2)
      = -(A ^ 2 * N ^ 3 - N ^ 3 - 2 * N ^ 2 * N1 * r) / (N ^ 3 * r ^ 2) := by ring1
  have h22 : -r * (A ^ 3 * N * 0 - A ^ 3 * 0 * 0 + A ^ 2 * 0 * N * 0 - A ^ 2 * 0 * 0 * r
      + A ^ 2 * 0 * N * r - A * N ^ 3 * 0 - A * N ^ 2 * N1 * 1 - A * N ^ 2 * N2 * r
      + A1 * N ^ 3 * 1 + A1 * N ^ 2 * N1 * r) / (A ^ 3 * N ^ 3)
      = r * (A * N ^ 2 * N1 + A * N ^ 2 * N2 * r - A1 * N ^ 3 - A1 * N ^ 2 * N1 * r)
        / (A ^ 3 * N ^ 3) := by ring1
  have h33 := congrArg (fun z => s ^ 2 * z) h22
  funext i j
  have hz : (0 : ℝ) = 0 := rfl
  fin_cases i <;> fin_cases j
  exacts [h00, h01, hz, hz, h01, h11, hz, hz, hz, hz, h22, hz, hz, hz, hz, h33]

/-! ### 代数の部分 -/

/-- m'/α² -/
noncomputable def enE (r n W W1 h h1 : ℝ) : ℝ :=
  n * W1 ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r ^ 2) + r ^ 2 * n * h1 ^ 2 / 2 + W ^ 2 * h ^ 2
/-- σ'/σ -/
noncomputable def enS (al r W1 h1 : ℝ) : ℝ := al * (2 * W1 ^ 2 / r + r * h1 ^ 2)
/-- N' -/
noncomputable def enN (al r n W W1 h h1 : ℝ) : ℝ := (1 - n) / r - 2 * (al * enE r n W W1 h h1) / r
/-- W'' -/
noncomputable def enW2 (al r n W W1 h h1 : ℝ) : ℝ :=
  (W * (W ^ 2 - 1) / r ^ 2 + W * h ^ 2 - enN al r n W W1 h h1 * W1 - n * enS al r W1 h1 * W1) / n
/-- h'' -/
noncomputable def enH2 (al r n W W1 h h1 : ℝ) : ℝ :=
  (2 * W ^ 2 * h - 2 * r * n * h1 - r ^ 2 * enN al r n W W1 h h1 * h1 - r ^ 2 * n * enS al r W1 h1 * h1)
    / (r ^ 2 * n)
/-- (m'/α²)' -/
noncomputable def enE1 (al r n W W1 h h1 : ℝ) : ℝ :=
  enN al r n W W1 h h1 * W1 ^ 2 + n * (2 * W1 * enW2 al r n W W1 h h1)
    - 2 * (1 - W ^ 2) * W * W1 / r ^ 2 - (1 - W ^ 2) ^ 2 / r ^ 3
    + (r * n * h1 ^ 2 + r ^ 2 * enN al r n W W1 h h1 * h1 ^ 2 / 2 + r ^ 2 * n * h1 * enH2 al r n W W1 h h1)
    + (2 * W * W1 * h ^ 2 + 2 * W ^ 2 * h * h1)
/-- N'' -/
noncomputable def enN2 (al r n W W1 h h1 : ℝ) : ℝ :=
  -(enN al r n W W1 h h1) / r - (1 - n) / r ^ 2 - 2 * al * enE1 al r n W W1 h h1 / r
    + 2 * (al * enE r n W W1 h h1) / r ^ 2
/-- (σ'/σ)' -/
noncomputable def enS1 (al r n W W1 h h1 : ℝ) : ℝ :=
  al * (4 * W1 * enW2 al r n W W1 h h1 / r - 2 * W1 ^ 2 / r ^ 2 + h1 ^ 2
    + 2 * r * h1 * enH2 al r n W W1 h h1)

set_option maxHeartbeats 2000000 in
/-- θθ 成分の恒等式 -/
theorem thth_core (al W W1 h h1 : ℝ) {r n : ℝ} (hr : r ≠ 0) (hn : n ≠ 0) :
    r * (enN al r n W W1 h h1 + n * enS al r W1 h1
      + r * (3 / 2 * enS al r W1 h1 * enN al r n W W1 h h1 + n * enS al r W1 h1 ^ 2
        + enN2 al r n W W1 h h1 / 2 + n * enS1 al r n W W1 h h1))
      = 2 * al * ((1 - W ^ 2) ^ 2 / (2 * r ^ 2) - r ^ 2 * n * h1 ^ 2 / 2) := by
  have hW2 : n * enW2 al r n W W1 h h1 = W * (W ^ 2 - 1) / r ^ 2 + W * h ^ 2
      - enN al r n W W1 h h1 * W1 - n * enS al r W1 h1 * W1 := by
    unfold enW2; exact mul_div_cancel₀ _ hn
  have hH2 : r ^ 2 * n * enH2 al r n W W1 h h1 = 2 * W ^ 2 * h - 2 * r * n * h1
      - r ^ 2 * enN al r n W W1 h h1 * h1 - r ^ 2 * n * enS al r W1 h1 * h1 := by
    unfold enH2; exact mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hr) hn)
  unfold enN2 enS1 enE1
  generalize enW2 al r n W W1 h h1 = w2 at *
  generalize enH2 al r n W W1 h h1 = h2 at *
  have key : r * (enN al r n W W1 h h1 + n * enS al r W1 h1
      + r * (3 / 2 * enS al r W1 h1 * enN al r n W W1 h h1 + n * enS al r W1 h1 ^ 2
        + (-(enN al r n W W1 h h1) / r - (1 - n) / r ^ 2 - 2 * al * (enN al r n W W1 h h1 * W1 ^ 2
          + n * (2 * W1 * w2) - 2 * (1 - W ^ 2) * W * W1 / r ^ 2 - (1 - W ^ 2) ^ 2 / r ^ 3
          + (r * n * h1 ^ 2 + r ^ 2 * enN al r n W W1 h h1 * h1 ^ 2 / 2 + r ^ 2 * n * h1 * h2)
          + (2 * W * W1 * h ^ 2 + 2 * W ^ 2 * h * h1)) / r
          + 2 * (al * enE r n W W1 h h1) / r ^ 2) / 2
        + n * (al * (4 * W1 * w2 / r - 2 * W1 ^ 2 / r ^ 2 + h1 ^ 2 + 2 * r * h1 * h2))))
      - 2 * al * ((1 - W ^ 2) ^ 2 / (2 * r ^ 2) - r ^ 2 * n * h1 ^ 2 / 2)
      = 2 * al * r * W1 * (n * w2 - (W * (W ^ 2 - 1) / r ^ 2 + W * h ^ 2
          - enN al r n W W1 h h1 * W1 - n * enS al r W1 h1 * W1))
        + al * r * h1 * (r ^ 2 * n * h2 - (2 * W ^ 2 * h - 2 * r * n * h1
          - r ^ 2 * enN al r n W W1 h h1 * h1 - r ^ 2 * n * enS al r W1 h1 * h1)) := by
    unfold enN enS enE
    field_simp
    ring
  rw [hW2, hH2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at key
  linarith

/-! ### 微分 -/

section
variable {al : ℝ} {W W1 h h1 m σ : ℝ → ℝ} {r : ℝ}

/-- N = 1 − 2m/r -/
noncomputable def nn (m : ℝ → ℝ) (t : ℝ) : ℝ := 1 - 2 * m t / t
/-- L = √N σ -/
noncomputable def lap (m σ : ℝ → ℝ) (t : ℝ) : ℝ := √(nn m t) * σ t
/-- A = 1/√N -/
noncomputable def rad (m : ℝ → ℝ) (t : ℝ) : ℝ := (√(nn m t))⁻¹
/-- L'(t) の式 -/
noncomputable def lap1 (al : ℝ) (W W1 h h1 m σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  σ t * (enN al t (nn m t) (W t) (W1 t) (h t) (h1 t) / (2 * √(nn m t))
    + √(nn m t) * enS al t (W1 t) (h1 t))

variable (H : RadialEYMH al W W1 h h1 m σ)
include H

theorem d_nn (hr : 0 < r) :
    HasDerivAt (nn m) (enN al r (nn m r) (W r) (W1 r) (h r) (h1 r)) r := by
  have h2 := (((H.mass r hr).const_mul 2).div (hasDerivAt_id' r) hr.ne').const_sub 1
  have hr' := hr.ne'
  convert h2 using 1
  unfold enN enE nn
  field_simp; ring

theorem d_sig (hr : 0 < r) : HasDerivAt σ (σ r * enS al r (W1 r) (h1 r)) r := H.lapse r hr

theorem d_W1 (hr : 0 < r) :
    HasDerivAt W1 (enW2 al r (nn m r) (W r) (W1 r) (h r) (h1 r)) r := by
  have hn : nn m r ≠ 0 := (H.Npos r hr).ne'
  have hs := (H.σpos r hr).ne'
  have h2 := (H.ym r hr).div ((d_nn H hr).mul (d_sig H hr)) (mul_ne_zero hn hs)
  have h3 := h2.congr_of_eventuallyEq (f₁ := W1) (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have a1 : nn m t ≠ 0 := (H.Npos t ht).ne'
    have a2 := (H.σpos t ht).ne'
    show W1 t = nn m t * σ t * W1 t / (nn m t * σ t)
    field_simp)
  convert h3 using 1
  show _ = (σ r * (W r * (W r ^ 2 - 1) / r ^ 2 + W r * h r ^ 2) * (nn m r * σ r)
    - nn m r * σ r * W1 r * (enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) * σ r
      + nn m r * (σ r * enS al r (W1 r) (h1 r)))) / (nn m r * σ r) ^ 2
  unfold enW2
  generalize enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) = x
  generalize enS al r (W1 r) (h1 r) = y
  generalize W r * (W r ^ 2 - 1) / r ^ 2 + W r * h r ^ 2 = v
  generalize nn m r = n at *
  field_simp; ring

theorem d_h1 (hr : 0 < r) :
    HasDerivAt h1 (enH2 al r (nn m r) (W r) (W1 r) (h r) (h1 r)) r := by
  have hr' := hr.ne'
  have hn : nn m r ≠ 0 := (H.Npos r hr).ne'
  have hs := (H.σpos r hr).ne'
  have h2 := (H.higgs r hr).div ((hasDerivAt_pow 2 r).mul ((d_nn H hr).mul (d_sig H hr)))
    (mul_ne_zero (pow_ne_zero 2 hr') (mul_ne_zero hn hs))
  have h3 := h2.congr_of_eventuallyEq (f₁ := h1) (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have a1 : nn m t ≠ 0 := (H.Npos t ht).ne'
    have a2 := (H.σpos t ht).ne'
    have a3 : t ≠ 0 := ne_of_gt ht
    show h1 t = t ^ 2 * (nn m t * σ t) * h1 t / (t ^ 2 * (nn m t * σ t))
    field_simp)
  convert h3 using 1
  show _ = (2 * σ r * W r ^ 2 * h r * (r ^ 2 * (nn m r * σ r))
    - r ^ 2 * (nn m r * σ r) * h1 r * (((2 : ℕ) : ℝ) * r ^ (2 - 1) * (nn m r * σ r)
      + r ^ 2 * (enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) * σ r
        + nn m r * (σ r * enS al r (W1 r) (h1 r))))) / (r ^ 2 * (nn m r * σ r)) ^ 2
  unfold enH2
  generalize enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) = x
  generalize enS al r (W1 r) (h1 r) = y
  generalize nn m r = n at *
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp; ring

theorem d_enE (hr : 0 < r) :
    HasDerivAt (fun t => enE t (nn m t) (W t) (W1 t) (h t) (h1 t))
      (enE1 al r (nn m r) (W r) (W1 r) (h r) (h1 r)) r := by
  have hr' := hr.ne'
  have a1 := (d_nn H hr).mul ((d_W1 H hr).pow 2)
  have a2 := ((((H.dW r hr).pow 2).const_sub 1).pow 2).div ((hasDerivAt_pow 2 r).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr'))
  have a3 := (((hasDerivAt_pow 2 r).mul (d_nn H hr)).mul ((d_h1 H hr).pow 2)).div_const 2
  have a4 := ((H.dW r hr).pow 2).mul ((H.dh r hr).pow 2)
  have a5 := ((a1.add a2).add a3).add a4
  convert a5 using 1
  unfold enE1
  generalize enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) = x
  generalize enW2 al r (nn m r) (W r) (W1 r) (h r) (h1 r) = w2
  generalize enH2 al r (nn m r) (W r) (W1 r) (h r) (h1 r) = h2
  generalize nn m r = n
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp; ring

theorem d_enN (hr : 0 < r) :
    HasDerivAt (fun t => enN al t (nn m t) (W t) (W1 t) (h t) (h1 t))
      (enN2 al r (nn m r) (W r) (W1 r) (h r) (h1 r)) r := by
  have hr' := hr.ne'
  have a1 := ((d_nn H hr).const_sub 1).div (hasDerivAt_id' r) hr'
  have a2 := (((d_enE H hr).const_mul al).const_mul 2).div (hasDerivAt_id' r) hr'
  have a3 := a1.sub a2
  convert a3 using 1
  unfold enN2
  generalize enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) = x
  generalize enE1 al r (nn m r) (W r) (W1 r) (h r) (h1 r) = e1
  generalize enE r (nn m r) (W r) (W1 r) (h r) (h1 r) = e0
  field_simp; ring

theorem d_enS (hr : 0 < r) :
    HasDerivAt (fun t => enS al t (W1 t) (h1 t)) (enS1 al r (nn m r) (W r) (W1 r) (h r) (h1 r)) r := by
  have hr' := hr.ne'
  have a1 := (((d_W1 H hr).pow 2).const_mul 2).div (hasDerivAt_id' r) hr'
  have a2 := (hasDerivAt_id' r).mul ((d_h1 H hr).pow 2)
  have a3 := (a1.add a2).const_mul al
  convert a3 using 1
  unfold enS1
  generalize enW2 al r (nn m r) (W r) (W1 r) (h r) (h1 r) = w2
  generalize enH2 al r (nn m r) (W r) (W1 r) (h r) (h1 r) = h2
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp; ring

theorem d_sqrt (hr : 0 < r) : HasDerivAt (fun t => √(nn m t))
    (enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) / (2 * √(nn m r))) r :=
  (d_nn H hr).sqrt (H.Npos r hr).ne'

theorem d_lap (hr : 0 < r) : HasDerivAt (lap m σ) (lap1 al W W1 h h1 m σ r) r := by
  have h2 := (d_sqrt H hr).mul (d_sig H hr)
  convert h2 using 1
  unfold lap1; ring

theorem d_lap1 (hr : 0 < r) : HasDerivAt (lap1 al W W1 h h1 m σ)
    (σ r * enS al r (W1 r) (h1 r) * (enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) / (2 * √(nn m r))
        + √(nn m r) * enS al r (W1 r) (h1 r))
      + σ r * (enN2 al r (nn m r) (W r) (W1 r) (h r) (h1 r) / (2 * √(nn m r))
        - enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) ^ 2 / (4 * √(nn m r) ^ 3)
        + enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) / (2 * √(nn m r)) * enS al r (W1 r) (h1 r)
        + √(nn m r) * enS1 al r (nn m r) (W r) (W1 r) (h r) (h1 r))) r := by
  have hq : √(nn m r) ≠ 0 := (sqrt_pos.mpr (H.Npos r hr)).ne'
  have a1 := (d_enN H hr).div ((d_sqrt H hr).const_mul 2) (mul_ne_zero two_ne_zero hq)
  have a2 := (d_sig H hr).mul (a1.add ((d_sqrt H hr).mul (d_enS H hr)))
  convert a2 using 1
  generalize enN2 al r (nn m r) (W r) (W1 r) (h r) (h1 r) = x2
  generalize enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) = x
  generalize enS al r (W1 r) (h1 r) = y
  generalize √(nn m r) = q at *
  field_simp; ring

theorem d_rad (hr : 0 < r) : HasDerivAt (rad m)
    (-(enN al r (nn m r) (W r) (W1 r) (h r) (h1 r) / (2 * √(nn m r))) / √(nn m r) ^ 2) r :=
  (d_sqrt H hr).inv (sqrt_pos.mpr (H.Npos r hr)).ne'

/-- Einstein の 16 成分 -/
theorem einstein_all (hr : 0 < r) {θ : ℝ} (hs : sin θ ≠ 0) (i j : Fin 4) :
    einG (lap m σ) (rad m) (fun y => y) r (sin θ) (cos θ) i j
      = 2 * al * stress (lap m σ r) (rad m r) r (W r) (W1 r) (h r) (h1 r) (sin θ) (cos θ) i j := by
  have hr' := hr.ne'
  have hnp : 0 < nn m r := H.Npos r hr
  have hqp : 0 < √(nn m r) := sqrt_pos.mpr hnp
  have hq := hqp.ne'
  have hs0 := (H.σpos r hr).ne'
  have hL : lap m σ r ≠ 0 := mul_ne_zero hq hs0
  have hA : rad m r ≠ 0 := inv_ne_zero hq
  have e1 : deriv (lap m σ) r = lap1 al W W1 h h1 m σ r := (d_lap H hr).deriv
  have hev : deriv (lap m σ) =ᶠ[𝓝 r] lap1 al W W1 h h1 m σ := by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (d_lap H ht).deriv
  have e2 := hev.deriv_eq.trans (d_lap1 H hr).deriv
  have e3 := (d_rad H hr).deriv
  have e4 : deriv (fun y : ℝ => y) = fun _ => 1 := by funext y; exact (hasDerivAt_id' y).deriv
  have e5 : deriv (fun _ : ℝ => (1 : ℝ)) r = 0 := deriv_const r 1
  rw [stress_eq _ _ _ _ _ _ _ _ _ hL hA hr' hs]
  unfold einG
  rw [e4]
  beta_reduce
  rw [e5, einsteinOf_sphJet (hN := hL) (hA := hA) (hR := hr') (hs := hs),
    einSph_static, e2, e1, e3]
  have hq2 : √(nn m r) ^ 2 = nn m r := sq_sqrt hnp.le
  have hn0 : nn m r ≠ 0 := hnp.ne'
  have core := thth_core al (W r) (W1 r) (h r) (h1 r) hr' hn0
  have hE : enN al r (nn m r) (W r) (W1 r) (h r) (h1 r)
      = (1 - nn m r) / r - 2 * (al * enE r (nn m r) (W r) (W1 r) (h r) (h1 r)) / r := rfl
  have hEE : enE r (nn m r) (W r) (W1 r) (h r) (h1 r) = nn m r * W1 r ^ 2 + (1 - W r ^ 2) ^ 2 / (2 * r ^ 2)
      + r ^ 2 * nn m r * h1 r ^ 2 / 2 + W r ^ 2 * h r ^ 2 := rfl
  have hSS : enS al r (W1 r) (h1 r) = al * (2 * W1 r ^ 2 / r + r * h1 r ^ 2) := rfl
  unfold lap1 lap rad
  rw [← hq2] at core hE hEE ⊢
  generalize enN2 al r (√(nn m r) ^ 2) (W r) (W1 r) (h r) (h1 r) = n2 at *
  generalize enS1 al r (√(nn m r) ^ 2) (W r) (W1 r) (h r) (h1 r) = s1 at *
  generalize enN al r (√(nn m r) ^ 2) (W r) (W1 r) (h r) (h1 r) = n1 at *
  generalize enE r (√(nn m r) ^ 2) (W r) (W1 r) (h r) (h1 r) = E at *
  generalize enS al r (W1 r) (h1 r) = S at *
  rw [sqrt_sq hqp.le] at *
  generalize √(nn m r) = q at *
  generalize σ r = sg at *
  generalize W r = w at *
  generalize W1 r = w1 at *
  generalize h r = hh at *
  generalize h1 r = hh1 at *
  have g00 : ((q⁻¹) ^ 3 * (q * sg) ^ 2 - q⁻¹ * (q * sg) ^ 2 + 2 * (-(n1 / (2 * q)) / q ^ 2) * (q * sg) ^ 2 * r)
      / ((q⁻¹) ^ 3 * r ^ 2) = 2 * al * ((q * sg) ^ 2 * (w1 ^ 2 / ((q⁻¹) ^ 2 * r ^ 2)
        + (1 - w ^ 2) ^ 2 / (2 * r ^ 4) + hh1 ^ 2 / (2 * (q⁻¹) ^ 2) + w ^ 2 * hh ^ 2 / r ^ 2)) := by
    rw [hE, hEE]; field_simp; ring
  have g11 : -((q⁻¹) ^ 2 * (q * sg) ^ 3 - (q * sg) ^ 3 - 2 * (q * sg) ^ 2 * (sg * (n1 / (2 * q) + q * S)) * r)
      / ((q * sg) ^ 3 * r ^ 2) = 2 * al * ((q⁻¹) ^ 2 * (w1 ^ 2 / ((q⁻¹) ^ 2 * r ^ 2)
        - (1 - w ^ 2) ^ 2 / (2 * r ^ 4) + hh1 ^ 2 / (2 * (q⁻¹) ^ 2) - w ^ 2 * hh ^ 2 / r ^ 2)) := by
    rw [hE, hEE, hSS]; field_simp; ring
  have g22 : r * (q⁻¹ * (q * sg) ^ 2 * (sg * (n1 / (2 * q) + q * S))
        + q⁻¹ * (q * sg) ^ 2 * (sg * S * (n1 / (2 * q) + q * S)
          + sg * (n2 / (2 * q) - n1 ^ 2 / (4 * q ^ 3) + n1 / (2 * q) * S + q * s1)) * r
        - -(n1 / (2 * q)) / q ^ 2 * (q * sg) ^ 3
        - -(n1 / (2 * q)) / q ^ 2 * (q * sg) ^ 2 * (sg * (n1 / (2 * q) + q * S)) * r)
      / ((q⁻¹) ^ 3 * (q * sg) ^ 3)
      = 2 * al * ((1 - w ^ 2) ^ 2 / (2 * r ^ 2) - r ^ 2 * hh1 ^ 2 / (2 * (q⁻¹) ^ 2)) := by
    have k1 : r ^ 2 * hh1 ^ 2 / (2 * (q⁻¹) ^ 2) = r ^ 2 * q ^ 2 * hh1 ^ 2 / 2 := by field_simp; ring
    rw [k1, ← core]
    field_simp; ring
  have g33 : ∀ {x y : ℝ}, x = 2 * al * y → sin θ ^ 2 * x = 2 * al * (sin θ ^ 2 * y) := by
    intro x y hxy; rw [hxy]; ring
  have z : (0 : ℝ) = 2 * al * 0 := by ring
  fin_cases i <;> fin_cases j
  exacts [g00, z, z, z, z, g11, z, z, z, z, g22, z, z, z, z, g33 g22]

/-- 動径の方程式の解は、4 次元の方程式の全成分をみたす -/
theorem four_dim_of_radial (hr : 0 < r) : EYMH4 al (lap m σ) (rad m) W h r := by
  have hdW : ∀ t, 0 < t → deriv W t = W1 t := fun t ht => (H.dW t ht).deriv
  have hdh : ∀ t, 0 < t → deriv h t = h1 t := fun t ht => (H.dh t ht).deriv
  have hq : ∀ t, 0 < t → √(nn m t) ≠ 0 := fun t ht => (sqrt_pos.mpr (H.Npos t ht)).ne'
  have hL : ∀ t, 0 < t → lap m σ t ≠ 0 := fun t ht => mul_ne_zero (hq t ht) (H.σpos t ht).ne'
  have hA : ∀ t, 0 < t → rad m t ≠ 0 := fun t ht => inv_ne_zero (hq t ht)
  have hLA : ∀ t, 0 < t → lap m σ t * rad m t = σ t := fun t ht => by
    unfold lap rad
    rw [mul_comm (√(nn m t)) (σ t), mul_assoc, mul_inv_cancel₀ (hq t ht), mul_one]
  have hLd : ∀ t, 0 < t → lap m σ t / rad m t = nn m t * σ t := fun t ht => by
    unfold lap rad
    rw [div_inv_eq_mul]
    have h2 : √(nn m t) * √(nn m t) = nn m t := mul_self_sqrt (H.Npos t ht).le
    linear_combination σ t * h2
  intro θ hs
  refine ⟨fun i j => ?_, fun a j => ?_, fun a => ?_⟩
  · rw [hdW r hr, hdh r hr]; exact einstein_all H hr hs i j
  · refine ym_all hr hL hA hs ?_ a j
    rw [hLA r hr]
    refine (H.ym r hr).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    show lap m σ t * deriv W t / rad m t = nn m t * σ t * W1 t
    rw [hdW t ht, ← hLd t ht]; ring
  · refine hRes_zero hr hA hs ?_ a
    rw [hLA r hr]
    refine (H.higgs r hr).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    show lap m σ t * t ^ 2 * deriv h t / rad m t = t ^ 2 * (nn m t * σ t) * h1 t
    rw [hdh t ht, ← hLd t ht]; ring

end

/-- 小さい結合での、4 次元の Einstein–Yang–Mills–Higgs の方程式の解 -/
theorem exists_gravitating_four_dim : ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 ≤ K ∧ ∀ ε, 0 < ε → ε < ε₀ →
    ∃ W W1 h h1 m σ : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ ∧
      (∀ r, 0 < r → EYMH4 (ε ^ 2) (lap m σ) (rad m) W h r) ∧ Near (K * ε ^ 2) W h m ∧
      (∀ r, 0 < r → 1 / 2 ≤ nn m r ∧ 0 < σ r) ∧ Tendsto σ atTop (𝓝 1) ∧ Rough W1 h1 σ := by
  obtain ⟨ε₀, K, h0, hK, H⟩ := exists_gravitating
  refine ⟨ε₀, K, h0, hK, fun ε he he1 => ?_⟩
  obtain ⟨W, W1, h, h1, m, σ, a1, a2, a3, a4, a5⟩ := H ε he he1
  exact ⟨W, W1, h, h1, m, σ, a1, fun r hr => four_dim_of_radial a1 hr, a2, fun r hr => ⟨a3 r hr, a1.σpos r hr⟩, a4, a5⟩

end CFT.MonopoleFourDim
