import CFT.Junction.E2DiffSystemIdentify
import CFT.Junction.E2DiffVolterraB23
import CFT.Spherical.WedgeUniqueness

/-
  R1-5 の局所化・第5段 (2026-12-03 深掘り): 微分した方程式の
  `WedgeEqsOn` 版 (16c-2 (b) 側)。

  監査のまとめ (deep_log.md 2026-12-03 06:26 の節が正本):
  大域の発展方程式 `WedgeEvolutionEqs F` が使われる箇所は次のとおり。
  - `e2_diff_r_eq` / `e2_diff_W_eq` / `e2_diff_Om_eq`:
    `hev` は `Filter.EventuallyEq.deriv_eq` 経由で、点 (u, v) の
    u 方向の近傍でのみ使う。よって `WedgeEqsOn ε ε F` + `u ∈ Ioo 0 ε`
    + `v ∈ Icc 0 ε` で置き換えられる (このモジュール)。
  - `e2_diff_triple_row0/1/2` / `e2_diff_triple_system`:
    上の三つの方程式だけを使うので、同じ置き換えで局所化できる
    (このモジュール)。
  - `e2_volterra_duv_eq_rhsF`: 点 (u, v) でのみ使うので、
    `WedgeEqsOn a b F` + 所属で置き換えられる (このモジュール)。
  - `e2_volterra_b2` / `b3`: `duv_eq_rhsF` (点) と
    `e2_volterra_duv_sub_le` (点) 経由でのみ使う。
    `duv_sub_le` は `e2_rhsR/W/Om_cand_le` を使い、
    それらは `e2_ruv_diff_le` (B4Lip、点 (u, v) でのみ使用) 経由で
    `hev` を使う。よって局所化は見込みありだが、Lipschitz 評価の
    写しが必要でこの回では行わない (次の一手)。
  - `e2_volterra_b4`: `e2_resOm_deriv_abs_le` (点) と
    `e2_volterra_res_neck_family` (首 (0, v)、v ∈ Icc 0 b) 経由。
    首の部分は `WedgeEqsOn` + `WedgeDataOn` の範囲内なので
    局所化は見込みあり (次の一手)。
  - `e2_diff_system_exists_ray_data` → `e2_diff_ray_data_c1`:
    首の ODE (`e2_neck_du_Om_ode` ほか) をすべての x ∈ ℝ で使う。
    さらに `goursat_exists_uv` / `e2_diff_system_exists_rect` が
    光線データの C¹ 性をすべての x で要求する (hφ・hψ : ∀ i x)。
    これが局所化の残る核心: 長方形の上だけのデータ C¹ 性で済む
    `goursat_exists_uv` の長方形版が要る (Uof_C2 が φ'・ψ' を
    [0, a]・[0, b] の外で使うかの確認から)。
  - `e2_background_regularity_of_globalC2`: `hev` を使わない。
  - `wedge_local_existence` の実際の解は `⟨U 0, U 1, U 2⟩`
    (U は大域の Goursat 解) なので、場そのものは大域 C² である。
    ただし定理の結論は C2On に弱めてあり、GlobalC2 の証人は
    隠れている。最終的な適用には、証人を露出させる形での
    `wedge_local_existence` の companion が別に要る (次の一手)。

  このモジュールは上の (b) 側 (実際の三つ組が微分した系を満たすこと)
  と Volterra の点ごとの恒等式を `WedgeEqsOn` 版で固定する。
  既存の定理名・名前空間は変更しない (追加のみ)。
-/

open Real Set

namespace CFT.E2

/-- r 方程式を u で微分した方程式の `WedgeEqsOn` 版。
    `hev` の使用箇所は `hstep2` の `EventuallyEq.deriv_eq` のみで、
    そこでは (u', v) (u' は u の近傍) での r 方程式だけが要る。
    `u ∈ Ioo 0 ε` なら `Ioo 0 ε` が u の近傍になり、
    `WedgeEqsOn ε ε` がその上で方程式を与える。 -/
theorem e2_diff_r_eq_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hComm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = ((1 / 2) * ((1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 2 - 1) / (F.r u v))
          * CFT.Wedge.Du F.Om u v
        + (-2 * (F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.W u v
        + (-(CFT.Wedge.Dv F.r u v) / (F.r u v)) * CFT.Wedge.Duu F.r u v
        + (-(CFT.Wedge.Du F.r u v) / (F.r u v)) * CFT.Wedge.Duv F.r u v
        + (((1 / 2) * (F.Om u v)
            * (1 / (F.r u v) ^ 2 - 3 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
            + (CFT.Wedge.Du F.r u v) * (CFT.Wedge.Dv F.r u v) / (F.r u v) ^ 2))
          * CFT.Wedge.Du F.r u v := by
  have hstep1 : CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = deriv (fun u' => CFT.Wedge.Duv F.r u' v) u := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.r u' v) :=
      funext fun u' => hComm u'
    show deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v) u
        = deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
    rw [hfun]
  have hstep2 : deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
      = deriv (fun u' => CFT.Wedge.rhsR (F.Om u' v) (F.W u' v)
          (CFT.Wedge.Du F.r u' v) (CFT.Wedge.Dv F.r u' v) (F.r u' v)) u := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
    exact (hEv u' ⟨le_of_lt hu'.1, le_of_lt hu'.2⟩ v hv).1
  rw [hstep1, hstep2]
  exact e2_rhsR_chain_rule_wedge hOm hW hr hDu hDv hr0

/-- W 方程式を u で微分した方程式の `WedgeEqsOn` 版。
    `hev` の使用箇所は `hstep2` のみで、(u', v) での W 方程式だけが要る。 -/
theorem e2_diff_W_eq_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') u v
      = ((1 / 2) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 2)
          * CFT.Wedge.Du F.Om u v
        + ((1 / 2) * (F.Om u v) * (1 - 3 * (F.W u v) ^ 2) / (F.r u v) ^ 2)
          * CFT.Wedge.Du F.W u v
        + (-(F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3)
          * CFT.Wedge.Du F.r u v := by
  have hstep1 : CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') u v
      = deriv (fun u' => CFT.Wedge.Duv F.W u' v) u := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.W u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.W u' v) :=
      funext fun u' => hCommW u'
    show deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.W u'' v'') u' v) u
        = deriv (fun u' => CFT.Wedge.Duv F.W u' v) u
    rw [hfun]
  have hstep2 : deriv (fun u' => CFT.Wedge.Duv F.W u' v) u
      = deriv (fun u' => CFT.Wedge.rhsW (F.Om u' v) (F.W u' v) (F.r u' v)) u := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
    exact (hEv u' ⟨le_of_lt hu'.1, le_of_lt hu'.2⟩ v hv).2.2
  rw [hstep1, hstep2]
  exact e2_rhsW_chain_rule_wedge hOm hW hr hr0

/-- Om 方程式を u で微分した方程式の `WedgeEqsOn` 版。
    `hev` の使用箇所は `hstep2` のみで、(u', v) での Om 方程式だけが要る。 -/
theorem e2_diff_Om_eq_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v
      = (-(CFT.Wedge.Du F.Om u v) * (CFT.Wedge.Dv F.Om u v) / (F.Om u v) ^ 2
          - 2 * (CFT.Wedge.Duv F.r u v) / (F.r u v)
          - 2 * (F.Om u v) * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4)
          * CFT.Wedge.Du F.Om u v
        + ((CFT.Wedge.Dv F.Om u v) / (F.Om u v)) * CFT.Wedge.Duu F.Om u v
        + ((CFT.Wedge.Du F.Om u v) / (F.Om u v)) * CFT.Wedge.Duv F.Om u v
        + (-2 * (F.Om u v) / (F.r u v))
          * CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
        + (2 * (F.Om u v) * (CFT.Wedge.Duv F.r u v) / (F.r u v) ^ 2
            + 4 * (F.Om u v) ^ 2 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 5)
          * CFT.Wedge.Du F.r u v
        + (4 * (F.Om u v) ^ 2 * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 4)
          * CFT.Wedge.Du F.W u v := by
  have hstep1 : CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v
      = deriv (fun u' => CFT.Wedge.Duv F.Om u' v) u := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.Om u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.Om u' v) :=
      funext fun u' => hCommOm u'
    show deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.Om u'' v'') u' v) u
        = deriv (fun u' => CFT.Wedge.Duv F.Om u' v) u
    rw [hfun]
  have hstep2 : deriv (fun u' => CFT.Wedge.Duv F.Om u' v) u
      = deriv (fun u' => CFT.Wedge.rhsOm (F.Om u' v) (CFT.Wedge.Du F.Om u' v)
          (CFT.Wedge.Dv F.Om u' v) (CFT.Wedge.Duv F.r u' v) (F.r u' v)
          (F.W u' v)) u := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
    exact (hEv u' ⟨le_of_lt hu'.1, le_of_lt hu'.2⟩ v hv).2.1
  have hstep3 : deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
      = CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v := by
    have hfun : (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v)
        = (fun u' => CFT.Wedge.Duv F.r u' v) :=
      funext fun u' => hComm_r u'
    show deriv (fun u' => CFT.Wedge.Duv F.r u' v) u
        = deriv (fun u' => CFT.Wedge.Dv (fun u'' v'' => CFT.Wedge.Du F.r u'' v'') u' v) u
    rw [hfun]
  rw [hstep1, hstep2,
    e2_rhsOm_chain_rule_wedge hOm hDuuOm hDvOm hDuvr hr hW hOm0 hr0, hstep3]

/-- 行 0 の同一視の `WedgeEqsOn` 版。 -/
theorem e2_diff_triple_row0_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hComm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    e2DiffDuv F 0 u v = ∑ j, (e2DiffEffA F 0 j u v * e2DiffD F j u v
      + e2DiffEffB F 0 j u v * e2DiffDu F j u v
      + e2DiffEffC F 0 j u v * e2DiffDv F j u v) := by
  have hdv0 : CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = CFT.Wedge.Duv F.r u v := hComm u
  rw [Fin.sum_univ_three]
  simp only [e2DiffD, e2DiffDu, e2DiffDv, e2DiffDuv, e2DiffEffA, e2DiffEffB,
    e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [hdv0, e2_diff_r_eq_on hEv hu hv hComm hOm hW hr hDu hDv hr0]
  ring

/-- 行 1 の同一視の `WedgeEqsOn` 版。 -/
theorem e2_diff_triple_row1_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    e2DiffDuv F 1 u v = ∑ j, (e2DiffEffA F 1 j u v * e2DiffD F j u v
      + e2DiffEffB F 1 j u v * e2DiffDu F j u v
      + e2DiffEffC F 1 j u v * e2DiffDv F j u v) := by
  rw [Fin.sum_univ_three]
  simp only [e2DiffD, e2DiffDu, e2DiffDv, e2DiffDuv, e2DiffEffA, e2DiffEffB,
    e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [e2_diff_W_eq_on hEv hu hv hCommW hOm hW hr hr0]
  ring

/-- 行 2 の同一視の `WedgeEqsOn` 版。
    `e2_diff_Om_eq` の ruv 項 (−2·Om/r)·Duv (Du r) に行 0 を代入する。 -/
theorem e2_diff_triple_row2_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    e2DiffDuv F 2 u v = ∑ j, (e2DiffEffA F 2 j u v * e2DiffD F j u v
      + e2DiffEffB F 2 j u v * e2DiffDu F j u v
      + e2DiffEffC F 2 j u v * e2DiffDv F j u v) := by
  have hdv0 : CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = CFT.Wedge.Duv F.r u v := hComm_r u
  have hdv2 : CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v
      = CFT.Wedge.Duv F.Om u v := hCommOm u
  rw [Fin.sum_univ_three]
  simp only [e2DiffD, e2DiffDu, e2DiffDv, e2DiffDuv, e2DiffEffA, e2DiffEffB,
    e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [hdv0, hdv2,
    e2_diff_Om_eq_on hEv hu hv hCommOm hComm_r hOm hDuuOm hDvOm hDuvr hr hW hr0 hOm0,
    e2_diff_r_eq_on hEv hu hv hComm_r hOm hW hr hDu hDv hr0]
  ring

/-- 系の形の `WedgeEqsOn` 版: 実際の三つ組 (p, q, s) は、長方形の内部の点で
    実効係数による純粋な行列形の系を満たす。 -/
theorem e2_diff_triple_system_on {F : CFT.Wedge.WedgeFields} {ε u v : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hu : u ∈ Ioo (0:ℝ) ε) (hv : v ∈ Icc (0:ℝ) ε)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    ∀ i, e2DiffDuv F i u v = ∑ j, (e2DiffEffA F i j u v * e2DiffD F j u v
      + e2DiffEffB F i j u v * e2DiffDu F j u v
      + e2DiffEffC F i j u v * e2DiffDv F j u v) := by
  intro i
  rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · exact e2_diff_triple_row0_on hEv hu hv hComm_r hOm hW hr hDu hDv hr0
  rcases j.eq_zero_or_eq_succ with rfl | ⟨k, rfl⟩
  · exact e2_diff_triple_row1_on hEv hu hv hCommW hOm hW hr hr0
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  exact e2_diff_triple_row2_on hEv hu hv hComm_r hCommOm hOm hDuuOm hDvOm hDuvr
    hr hW hDu hDv hr0 hOm0

/-- 混合微分 Duv F_i は rhs_i(F) に等しい (発展方程式) の点ごとの
    `WedgeEqsOn` 版。B2・B3 の局所化で使う。 -/
theorem e2_volterra_duv_eq_rhsF_on {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hEv : CFT.WedgeUniq.WedgeEqsOn a b F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    ∀ i, CFT.Wedge.Duv (e2Fields F i) u v = e2RhsF F i u v := by
  apply e2_forall_fin_three
  · rw [e2Fields_zero, e2RhsF_zero]
    show CFT.Wedge.Duv F.r u v
        = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
    exact (hEv u hu v hv).1
  · rw [e2Fields_one, e2RhsF_one]
    show CFT.Wedge.Duv F.W u v
        = CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v)
    exact (hEv u hu v hv).2.2
  · rw [e2Fields_two, e2RhsF_two]
    show CFT.Wedge.Duv F.Om u v
        = CFT.Wedge.rhsOm (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
    exact (hEv u hu v hv).2.1

end CFT.E2
