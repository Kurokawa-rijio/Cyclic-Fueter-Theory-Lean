/-
  R2-L18:W の停留領域の不在の Lean 形式化(2026-12-03)。

  解析の証明(deep_log 2026-12-03 17:28 の節)のうち、Lean で閉じた部分:
  * (i) 代数核:`stationary_value_restriction`——開長方形の上で W が定数 c で
    W の方程式が成り立てば、Ω ≠ 0・r ≠ 0 のもとで c ∈ {0, +1, −1}。
  * (ii) 線形化:`linearised_identity`——ψ = W − c は Duv ψ = b·ψ をみたす
    (b = `linCoeff`、因数分解 W(1−W²) − c(1−c²) = (W−c)(1 − (W² + Wc + c²)) による)。
  * (iii) 伝播:`goursat_propagation`——`CFT.CharUniqueness.char_uniqueness` の系。
    長方形の 2 つの特性辺(u = 0 辺と v = 0 辺)の上で ψ = 0 で、Duv ψ = b·ψ、
    |b| ≤ K なら、長方形全体で ψ = 0(大きさは任意)。
  * (iv) の帽子側:`capW_not_constant`——capW = sin(u/√2) は [0,1] の
    どの部分区間の上でも定数でない。

  残りの葉(本モジュールでは閉じていない):開いた停留領域の内部の辺から
  特性辺の上での消滅を出すステップ。連続なだけの係数 b に対する
  ∂_u∂_v の特性方向の一意接続は一般には偽であり(報告書に反例)、
  この系固有の構造(解の解析性など)を使う別の引き数が要る。
-/
import CFT.Foundations.CharacteristicUniqueness
import CFT.Spherical.WedgeUniqueness

open Real Set Topology
open CFT.Wedge CFT.WedgeUniq

namespace CFT.R2NoStationary

/-! ### 定数シフトと Du / Dv / Duv の両立 -/

/-- Du は定数シフトで変わらない。 -/
theorem du_sub_const (W : ℝ → ℝ → ℝ) (c : ℝ) (u v : ℝ) :
    Du (fun s t => W s t - c) u v = Du W u v :=
  deriv_sub_const c

/-- Dv は定数シフトで変わらない。 -/
theorem dv_sub_const (W : ℝ → ℝ → ℝ) (c : ℝ) (u v : ℝ) :
    Dv (fun s t => W s t - c) u v = Dv W u v :=
  deriv_sub_const c

/-- Duv は定数シフトで変わらない。 -/
theorem duv_sub_const (W : ℝ → ℝ → ℝ) (c : ℝ) (u v : ℝ) :
    Duv (fun s t => W s t - c) u v = Duv W u v := by
  unfold Duv
  congr 1
  funext u'
  exact deriv_sub_const c

/-! ### (i) 代数核:停留値の制限 -/

/-- 開長方形の上で W ≡ c で W の方程式が成り立ち、Ω ≠ 0・r ≠ 0 なら c ∈ {0, 1, −1}。 -/
theorem stationary_value_restriction {F : WedgeFields} {u₁ u₂ v₁ v₂ c : ℝ}
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hW : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂, F.W u v = c)
    (hEq : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂,
      Duv F.W u v = rhsW (F.Om u v) (F.W u v) (F.r u v))
    (hOm : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂, F.Om u v ≠ 0)
    (hr : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂, F.r u v ≠ 0) :
    c = 0 ∨ c = 1 ∨ c = -1 := by
  have hu₀mem : (u₁ + u₂) / 2 ∈ Ioo u₁ u₂ := by constructor <;> linarith
  have hv₀mem : (v₁ + v₂) / 2 ∈ Ioo v₁ v₂ := by constructor <;> linarith
  have hInner : ∀ u' ∈ Ioo u₁ u₂, deriv (fun v' => F.W u' v') ((v₁ + v₂) / 2) = 0 := by
    intro u' hu'
    have hev : (fun v' => F.W u' v') =ᶠ[𝓝 ((v₁ + v₂) / 2)] (fun _ => c) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv₀mem] with v' hv'
      exact hW u' hu' v' hv'
    rw [hev.deriv_eq]
    exact deriv_const _ c
  have hDuv : Duv F.W ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) = 0 := by
    have hev : (fun u' => deriv (fun v' => F.W u' v') ((v₁ + v₂) / 2))
        =ᶠ[𝓝 ((u₁ + u₂) / 2)] (fun _ => 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀mem] with u' hu'
      exact hInner u' hu'
    unfold Duv
    rw [hev.deriv_eq]
    exact deriv_const _ 0
  have h0 := hEq _ hu₀mem _ hv₀mem
  rw [hDuv, hW _ hu₀mem _ hv₀mem] at h0
  have hOm0 := hOm _ hu₀mem _ hv₀mem
  have hr0 := hr _ hu₀mem _ hv₀mem
  have hr2 : (F.r ((u₁ + u₂) / 2) ((v₁ + v₂) / 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hX : (1 / 2 : ℝ) * F.Om ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) * c * (1 - c ^ 2) = 0 := by
    have h0' : (0 : ℝ) = (1 / 2) * F.Om ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) * c * (1 - c ^ 2)
        / (F.r ((u₁ + u₂) / 2) ((v₁ + v₂) / 2)) ^ 2 := h0
    have h := div_eq_zero_iff.mp h0'.symm
    rcases h with h | h
    · exact h
    · exact absurd h hr2
  have hc : c * (1 - c ^ 2) = 0 := by
    have h1 : (1 / 2 : ℝ) * F.Om ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) ≠ 0 :=
      mul_ne_zero (by norm_num) hOm0
    have hrw : (1 / 2 : ℝ) * F.Om ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) * c * (1 - c ^ 2)
        = ((1 / 2) * F.Om ((u₁ + u₂) / 2) ((v₁ + v₂) / 2)) * (c * (1 - c ^ 2)) := by ring
    rw [hrw] at hX
    exact (mul_eq_zero.mp hX).resolve_left h1
  rcases mul_eq_zero.mp hc with h | h
  · exact Or.inl h
  · have hc2 : c ^ 2 = 1 := by linarith
    have hfact : (c - 1) * (c + 1) = 0 := by
      have h2 : (c - 1) * (c + 1) = c ^ 2 - 1 := by ring
      rw [h2, hc2]
      norm_num
    rcases mul_eq_zero.mp hfact with h1 | h1
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (by linarith))

/-- (i) の `WedgeEqsOn` 版:開長方形が存在正方形に含まれていれば方程式の仮定はそちらから取る。 -/
theorem stationary_value_restriction_of_eqsOn {a b : ℝ} {F : WedgeFields}
    {u₁ u₂ v₁ v₂ c : ℝ}
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (huI : Ioo u₁ u₂ ⊆ Icc (0 : ℝ) a) (hvI : Ioo v₁ v₂ ⊆ Icc (0 : ℝ) b)
    (hEq : WedgeEqsOn a b F)
    (hW : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂, F.W u v = c)
    (hOm : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂, F.Om u v ≠ 0)
    (hr : ∀ u ∈ Ioo u₁ u₂, ∀ v ∈ Ioo v₁ v₂, F.r u v ≠ 0) :
    c = 0 ∨ c = 1 ∨ c = -1 :=
  stationary_value_restriction hu hv hW
    (fun u hu' v hv' => (hEq u (huI hu') v (hvI hv')).2.2) hOm hr

/-! ### (ii) 線形化 -/

/-- 線形化した方程式の係数 b(u,v) = (Ω/(2r²))·(1 − (W² + Wc + c²))。 -/
noncomputable def linCoeff (F : WedgeFields) (c : ℝ) : ℝ → ℝ → ℝ :=
  fun u v => (F.Om u v / (2 * (F.r u v) ^ 2))
    * (1 - ((F.W u v) ^ 2 + F.W u v * c + c ^ 2))

/-- ψ = W − c は線形方程式 Duv ψ = b·ψ をみたす(点ごと)。 -/
theorem linearised_identity {F : WedgeFields} {c : ℝ} (hc : c * (1 - c ^ 2) = 0)
    {u v : ℝ} (hr : F.r u v ≠ 0)
    (hEq : Duv F.W u v = rhsW (F.Om u v) (F.W u v) (F.r u v)) :
    Duv (fun s t => F.W s t - c) u v = linCoeff F c u v * (F.W u v - c) := by
  rw [duv_sub_const, hEq]
  have hr2 : (F.r u v) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hr2' : (2 : ℝ) * (F.r u v) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hr2
  have h2 : F.W u v * (1 - F.W u v ^ 2)
      = (F.W u v - c) * (1 - (F.W u v ^ 2 + F.W u v * c + c ^ 2)) := by
    have h3 : F.W u v * (1 - F.W u v ^ 2)
        = (F.W u v - c) * (1 - (F.W u v ^ 2 + F.W u v * c + c ^ 2)) + c * (1 - c ^ 2) := by
      ring
    rw [hc, add_zero] at h3
    exact h3
  unfold rhsW linCoeff
  rw [show (1 / 2) * F.Om u v * F.W u v * (1 - F.W u v ^ 2) / F.r u v ^ 2
      = ((1 / 2) * F.Om u v) * (F.W u v * (1 - F.W u v ^ 2)) / F.r u v ^ 2 by ring]
  rw [h2]
  field_simp
  ring

/-- (ii) の `WedgeEqsOn` 版:正方形の各点で線形化した方程式が成り立つ。 -/
theorem linearised_identity_on {a b : ℝ} {F : WedgeFields} {c : ℝ}
    (hc : c * (1 - c ^ 2) = 0)
    (hEq : WedgeEqsOn a b F)
    (hr : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, F.r u v ≠ 0) :
    ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b,
      Duv (fun s t => F.W s t - c) u v = linCoeff F c u v * (F.W u v - c) :=
  fun u hu v hv => linearised_identity hc (hr u hu v hv) (hEq u hu v hv).2.2

/-- 係数 b は、場が連続で r ≠ 0 の長方形の上で連続。 -/
theorem linCoeff_continuousOn {a b : ℝ} {F : WedgeFields} {c : ℝ}
    (hOm : ContinuousOn (Function.uncurry F.Om) (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b))
    (hW : ContinuousOn (Function.uncurry F.W) (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b))
    (hr : ContinuousOn (Function.uncurry F.r) (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b))
    (hr0 : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, F.r u v ≠ 0) :
    ContinuousOn (Function.uncurry (linCoeff F c)) (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) := by
  have hne : ∀ p ∈ Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b, (2 : ℝ) * (F.r p.1 p.2) ^ 2 ≠ 0 := by
    intro p hp
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr0 p.1 hp.1 p.2 hp.2))
  have key : Function.uncurry (linCoeff F c)
      = (fun p => F.Om p.1 p.2 / (2 * (F.r p.1 p.2) ^ 2))
        * (fun p => 1 - ((F.W p.1 p.2) ^ 2 + F.W p.1 p.2 * c + c ^ 2)) := rfl
  rw [key]
  apply ContinuousOn.mul
  · exact ContinuousOn.div hOm (continuousOn_const.mul (hr.pow 2)) hne
  · apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · exact hW.pow 2
      · exact hW.mul continuousOn_const
    · exact continuousOn_const

/-! ### C2On は定数シフトで保たれる -/

/-- 定数場の C2Data(微分はすべて 0)。 -/
theorem C2Data_const (a b c : ℝ) :
    CFT.CharUniqueness.C2Data a b (fun _ _ => c) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) where
  cont := continuousOn_const
  cont_u := continuousOn_const
  cont_v := continuousOn_const
  cont_uv := continuousOn_const
  deriv_u := fun u _ v _ => hasDerivAt_const u c
  deriv_v := fun u _ v _ => hasDerivAt_const v c
  deriv_uv_u := fun u _ v _ => hasDerivAt_const u 0
  deriv_uv_v := fun u _ v _ => hasDerivAt_const v 0

/-- W の C2On から ψ = W − c の C2On が出る(微分は W のものと一致)。 -/
theorem C2On_sub_const {a b : ℝ} {W : ℝ → ℝ → ℝ} (hC : C2On a b W) (c : ℝ) :
    C2On a b (fun s t => W s t - c) := by
  have e2 : Du (fun s t => W s t - c) = Du W := by
    funext u
    funext v
    exact du_sub_const W c u v
  have e3 : Dv (fun s t => W s t - c) = Dv W := by
    funext u
    funext v
    exact dv_sub_const W c u v
  have e4 : Duv (fun s t => W s t - c) = Duv W := by
    funext u
    funext v
    exact duv_sub_const W c u v
  refine CFT.CharUniqueness.C2Data.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hC.cont.sub continuousOn_const
  · rw [e2]
    exact hC.cont_u
  · rw [e3]
    exact hC.cont_v
  · rw [e4]
    exact hC.cont_uv
  · intro u hu v hv
    rw [e2]
    exact (hC.deriv_u u hu v hv).sub_const c
  · intro u hu v hv
    rw [e3]
    exact (hC.deriv_v u hu v hv).sub_const c
  · intro u hu v hv
    rw [e3, e4]
    exact hC.deriv_uv_u u hu v hv
  · intro u hu v hv
    rw [e2, e4]
    exact hC.deriv_uv_v u hu v hv

/-! ### (iii) Goursat 伝播(特性辺から) -/

/-- ψ が長方形の 2 つの特性辺の上で 0 で、Duv ψ = b·ψ、|b| ≤ K なら ψ ≡ 0。
`CFT.CharUniqueness.char_uniqueness` の n = 1 の場合。長方形の大きさは任意。 -/
theorem goursat_propagation {a b K : ℝ} (hK : 0 ≤ K) {ψ : ℝ → ℝ → ℝ}
    {bnd : ℝ → ℝ → ℝ}
    (hC : C2On a b ψ)
    (hu0 : ∀ u ∈ Icc (0 : ℝ) a, ψ u 0 = 0)
    (hv0 : ∀ v ∈ Icc (0 : ℝ) b, ψ 0 v = 0)
    (hEq : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, Duv ψ u v = bnd u v * ψ u v)
    (hb : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, |bnd u v| ≤ K) :
    ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, ψ u v = 0 := by
  have hlip : ∀ _i : Fin 1, ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b,
      |Duv ψ u v| ≤ K * ∑ _j : Fin 1, (|ψ u v| + |Du ψ u v| + |Dv ψ u v|) := by
    intro _i u hu v hv
    rw [Fin.sum_univ_one]
    rw [hEq u hu v hv, abs_mul]
    have h1 : |bnd u v| * |ψ u v| ≤ K * |ψ u v| :=
      mul_le_mul_of_nonneg_right (hb u hu v hv) (abs_nonneg _)
    have h2 : K * |ψ u v| ≤ K * (|ψ u v| + |Du ψ u v| + |Dv ψ u v|) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have h3 := abs_nonneg (Du ψ u v)
      have h4 := abs_nonneg (Dv ψ u v)
      linarith
    exact h1.trans h2
  have h := CFT.CharUniqueness.char_uniqueness hK (fun _ => ψ) (fun _ => Du ψ)
    (fun _ => Dv ψ) (fun _ => Duv ψ) (fun _ => hC) (fun _ => hu0) (fun _ => hv0) hlip
  exact fun u hu v hv => h 0 u hu v hv

/-- (i)+(ii)+(iii) の組立て:ψ = W − c が正方形の 2 辺で消えれば正方形全体で消える。
2 辺での消滅が、残りの葉(内部の停留領域から特性辺への伝播)の内容そのもの。 -/
theorem psi_eq_zero_of_edge_vanishing {a b K : ℝ} (hK : 0 ≤ K) {F : WedgeFields}
    {c : ℝ}
    (hc : c * (1 - c ^ 2) = 0)
    (hC : C2On a b F.W)
    (hEq : WedgeEqsOn a b F)
    (hr : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, F.r u v ≠ 0)
    (hb : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, |linCoeff F c u v| ≤ K)
    (hu0 : ∀ u ∈ Icc (0 : ℝ) a, F.W u 0 - c = 0)
    (hv0 : ∀ v ∈ Icc (0 : ℝ) b, F.W 0 v - c = 0) :
    ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, F.W u v - c = 0 :=
  goursat_propagation hK (C2On_sub_const hC c) hu0 hv0
    (linearised_identity_on hc hEq hr) hb

/-! ### (iv) の帽子側:capW は区間の上で定数でない -/

/-- capW = sin(u/√2) は [0,1] 上で狭義単調増加。 -/
theorem capW_strictMonoOn : StrictMonoOn capW (Icc (0 : ℝ) 1) := by
  have hsqrt : (1 : ℝ) ≤ sqrt 2 :=
    (Real.le_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num)).mpr
      (show (1 : ℝ) ^ 2 ≤ 2 by norm_num)
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · have hcont : Continuous capW :=
      Real.continuous_sin.comp (continuous_id.div_const _)
    exact hcont.continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have hd : deriv capW u = cos (u / sqrt 2) * (1 / sqrt 2) := by
      have hlin : HasDerivAt (fun x => x / sqrt 2) (1 / sqrt 2) u := by
        simpa using (hasDerivAt_id u).div_const (sqrt 2)
      have h := (hasDerivAt_sin (u / sqrt 2)).comp u hlin
      have hderiv := h.deriv
      simpa only [capW] using hderiv
    rw [hd]
    apply mul_pos _ (by positivity)
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h1 : (0 : ℝ) ≤ u / sqrt 2 := div_nonneg hu.1.le (Real.sqrt_nonneg 2)
      have h2 : (0 : ℝ) < π / 2 := by linarith [Real.pi_pos]
      linarith
    · have hsp : (0 : ℝ) < sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h3 : u / sqrt 2 ≤ 1 / sqrt 2 := by
        apply (div_le_div_right hsp).mpr
        exact hu.2.le
      have h4 : 1 / sqrt 2 ≤ 1 := by
        rw [div_le_one hsp]
        exact hsqrt
      have h5 : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
      linarith

/-- capW は [0,1] の部分区間 [u₁,u₂](u₁ < u₂)の上で定数にならない。 -/
theorem capW_not_constant {u₁ u₂ c : ℝ} (h1 : 0 ≤ u₁) (h2 : u₁ < u₂) (h3 : u₂ ≤ 1)
    (h : ∀ u ∈ Icc u₁ u₂, capW u = c) : False := by
  have hm := capW_strictMonoOn (show u₁ ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)
    (show u₂ ∈ Icc (0 : ℝ) 1 by constructor <;> linarith) h2
  have e1 := h u₁ ⟨le_rfl, h2.le⟩
  have e2 := h u₂ ⟨h2.le, le_rfl⟩
  rw [e1] at hm
  rw [e2] at hm
  exact lt_irrefl _ hm

/-- 帽子辺の上で W が定数になることはない(データと capW の非定数性から直接)。 -/
theorem no_constant_on_cap_edge {a b : ℝ} {F : WedgeFields} (ha : 0 < a) (ha1 : a ≤ 1)
    (hData : WedgeDataOn a b F) {c : ℝ} (hW : ∀ u ∈ Icc (0 : ℝ) a, F.W u 0 = c) :
    False := by
  apply capW_not_constant (u₁ := 0) (u₂ := a) (c := c) le_rfl ha ha1
  intro u hu
  have h1 := (hData.1 u hu).2.2
  rw [← h1]
  exact hW u hu

/-- (iv) の条件付きの形:ψ = W − c が正方形の 2 辺で消えれば、帽子データと矛盾する。
内部の停留領域が与えるのは内部の辺での消滅であり、ここで仮定する
「正方形の 2 辺での消滅」へつなぐステップが残りの葉である。 -/
theorem no_stationary_square {a b K : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) {F : WedgeFields} {c : ℝ}
    (hc : c * (1 - c ^ 2) = 0)
    (hC : C2On a b F.W)
    (hEq : WedgeEqsOn a b F)
    (hData : WedgeDataOn a b F)
    (hr : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, F.r u v ≠ 0)
    (hb : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b, |linCoeff F c u v| ≤ K)
    (hu0 : ∀ u ∈ Icc (0 : ℝ) a, F.W u 0 - c = 0)
    (hv0 : ∀ v ∈ Icc (0 : ℝ) b, F.W 0 v - c = 0) :
    False := by
  have hψ := psi_eq_zero_of_edge_vanishing hK hc hC hEq hr hb hu0 hv0
  apply capW_not_constant (u₁ := 0) (u₂ := a) (c := c) le_rfl ha ha1
  intro u hu
  have h0b : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb0⟩
  have e1 := sub_eq_zero.mp (hψ u hu 0 h0b)
  have e2 := (hData.1 u hu).2.2
  rw [← e2]
  exact e1

end CFT.R2NoStationary
