/-
  命題帳 R1（拘束の伝播を実際の解に当てはめる：データが一段滑らかなら
  解も一段滑らか、r_uu が存在）第1段 (2026-11-24)。

  棚卸しの結論:
  * 伝播の式そのものは済: `CFT.WedgePropagation.wedge_cu_propagation`
    （導分代数版 ∂_v C_u = -(r_v/r) C_u）と、その解析版
    `CFT.WedgeTransportAnalytic.wedge_cu_times_r_const_analytic`
    （C_u * r は v-定数）。
  * 実際の解は `CFT.WedgeExist.wedge_local_existence` が与えるが、その
    正則性 `C2On` は混合 C²（Du, Dv, Duv のみ）で、Duu は含まない。
    だから R1 の本体は「C_u = 0 を Duu r の公式に読み替え、C_u = 0 を
    初期面から伝播で運ぶ」組立てである。
  * 撤回記録 (2026-11-20) の教訓: 積分形の拘束で r_uu を避ける近道は
    不成立。r_u r_v / r の u 微分に r_uu が係数 r_v/r で現れることを、
    本ファイルの `cross_deriv_*` で代数的に固定する。

  この段で閉じる範囲:
  (1) C_u = 0 ⟺ r_uu = 候補式（1階量だけの式）の代数（実数版・導分版）。
  (2) 輸送方程式からの一意性・保存: 初期面で C_u = 0 なら全域 0、
      明示形 C_u(u,v) = C_u(u,0) r(u,0) / r(u,v)、2解の一意性。
  (3) 組立て: 輸送＋初期 0 の下で Duu r = 候補式（全域）、候補式の連続性
      （1階量が連続なら r_uu の候補は連続）。
  (4) 近道の反証の代数核: ∂_u(r_u r_v/r) は r_uu に係数 r_v/r で線形、
      r_v ≠ 0 なら r_uu はこの微分から復元できる（避けられない）。

  残る部分（正直な記録）: 実際の解について「解析版 C_u が輸送方程式を
  満たす」ことの導出そのものは、発展方程式を u で微分する操作
  （E2 の微分した系 `CFT.E2.e2_diff_system_exists` の解との同一視、
  E2DiffSystemApply の頭注で残件と明記）を含むため、この段では
  輸送方程式を仮説として組立て、橋渡しは次段に残す。
  代数の照合: sympy で C_u の反転公式、輸送方程式の一般解
  λ/r の残差 0、∂_u(r_u r_v/r) の r_uu 係数 = r_v/r を確認済み。
-/
import CFT.Spherical.WedgeTransportAnalytic
import CFT.Spherical.WedgeExistence
import CFT.Spherical.WedgeConstraintPropagation

open CFT.Wedge

namespace CFT.R1

/-! ### (1) C_u の反転公式（代数） -/

/-- r_uu の候補式（1階量だけから作る）。 -/
noncomputable def candRuu (F : WedgeFields) (u v : ℝ) : ℝ :=
  (Du F.Om u v / F.Om u v) * Du F.r u v - 2 * (Du F.W u v) ^ 2 / F.r u v

/-- r_vv の候補式。 -/
noncomputable def candRvv (F : WedgeFields) (u v : ℝ) : ℝ :=
  (Dv F.Om u v / F.Om u v) * Dv F.r u v - 2 * (Dv F.W u v) ^ 2 / F.r u v

/-- 解析版の拘束 C_u（WedgeConstraints の第1成分の左辺）。 -/
noncomputable def cuA (F : WedgeFields) (u v : ℝ) : ℝ :=
  Duu F.r u v - (Du F.Om u v / F.Om u v) * Du F.r u v + 2 * (Du F.W u v) ^ 2 / F.r u v

/-- 解析版の拘束 C_v。 -/
noncomputable def cvA (F : WedgeFields) (u v : ℝ) : ℝ :=
  Dvv F.r u v - (Dv F.Om u v / F.Om u v) * Dv F.r u v + 2 * (Dv F.W u v) ^ 2 / F.r u v

/-- C_u は「Duu r − 候補式」に等しい。 -/
theorem cuA_eq (F : WedgeFields) (u v : ℝ) :
    cuA F u v = Duu F.r u v - candRuu F u v := by
  simp only [cuA, candRuu]
  ring

/-- C_v は「Dvv r − 候補式」に等しい。 -/
theorem cvA_eq (F : WedgeFields) (u v : ℝ) :
    cvA F u v = Dvv F.r u v - candRvv F u v := by
  simp only [cvA, candRvv]
  ring

/-- C_u = 0 ⟺ Duu r = 候補式。 -/
theorem cuA_eq_zero_iff (F : WedgeFields) (u v : ℝ) :
    cuA F u v = 0 ↔ Duu F.r u v = candRuu F u v := by
  rw [cuA_eq]
  exact sub_eq_zero

/-- C_v = 0 ⟺ Dvv r = 候補式。 -/
theorem cvA_eq_zero_iff (F : WedgeFields) (u v : ℝ) :
    cvA F u v = 0 ↔ Dvv F.r u v = candRvv F u v := by
  rw [cvA_eq]
  exact sub_eq_zero

/-- 実数版の反転公式: C_u の値から r_uu が復元できる。 -/
theorem ruu_of_cu (cu ruu Ou Om ru Wu r : ℝ) :
    ruu = cu + (Ou / Om) * ru - 2 * Wu ^ 2 / r →
    cu = ruu - (Ou / Om) * ru + 2 * Wu ^ 2 / r := by
  intro h
  linarith

/-- 導分代数版: wedgeCu = 0 ⟺ du(du r) = 候補式。 -/
theorem wedgeCu_eq_zero_iff {S : Type*} [Field S] [CharZero S]
    (du : Derivation ℤ S S) (r Om W : S) :
    CFT.WedgePropagation.wedgeCu du r Om W = 0 ↔
      du (du r) = du Om * Om⁻¹ * du r - 2 * (du W) ^ 2 * r⁻¹ := by
  simp only [CFT.WedgePropagation.wedgeCu]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-! ### (2) 輸送方程式からの一意性・保存 -/

/-- 初期面で C_u = 0 なら、輸送の下で全域 C_u = 0（v 方向）。 -/
theorem cu_zero_of_initial {C r : ℝ → ℝ → ℝ}
    (hC : ∀ u, Differentiable ℝ (fun v => C u v))
    (hr : ∀ u, Differentiable ℝ (fun v => r u v))
    (hr0 : ∀ u v, r u v ≠ 0)
    (heq : ∀ u v, Dv C u v = -(Dv r u v / r u v) * C u v)
    (hinit : ∀ u, C u 0 = 0) (u v : ℝ) : C u v = 0 := by
  have h := CFT.WedgeTransportAnalytic.wedge_cu_times_r_const_analytic
    hC hr hr0 heq u 0 v
  rw [hinit u, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (hr0 u v)

/-- 初期面で C_v = 0 なら、輸送の下で全域 C_v = 0（u 方向）。 -/
theorem cv_zero_of_initial {C r : ℝ → ℝ → ℝ}
    (hC : ∀ v, Differentiable ℝ (fun u => C u v))
    (hr : ∀ v, Differentiable ℝ (fun u => r u v))
    (hr0 : ∀ u v, r u v ≠ 0)
    (heq : ∀ u v, Du C u v = -(Du r u v / r u v) * C u v)
    (hinit : ∀ v, C 0 v = 0) (u v : ℝ) : C u v = 0 := by
  have h := CFT.WedgeTransportAnalytic.wedge_cv_times_r_const_analytic
    hC hr hr0 heq v 0 u
  rw [hinit v, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (hr0 u v)

/-- 輸送方程式の明示形: C(u,v) = C(u,0) * r(u,0) / r(u,v)。 -/
theorem cu_explicit {C r : ℝ → ℝ → ℝ}
    (hC : ∀ u, Differentiable ℝ (fun v => C u v))
    (hr : ∀ u, Differentiable ℝ (fun v => r u v))
    (hr0 : ∀ u v, r u v ≠ 0)
    (heq : ∀ u v, Dv C u v = -(Dv r u v / r u v) * C u v)
    (u v : ℝ) : C u v = C u 0 * r u 0 / r u v := by
  have h := CFT.WedgeTransportAnalytic.wedge_cu_times_r_const_analytic
    hC hr hr0 heq u 0 v
  rw [eq_div_iff (hr0 u v)]
  linarith [h]

/-- 輸送方程式の解の一意性: 同じ初期値をもつ2解は一致する。 -/
theorem transport_unique {c₁ c₂ r : ℝ → ℝ}
    (hc₁ : Differentiable ℝ c₁) (hc₂ : Differentiable ℝ c₂)
    (hr : Differentiable ℝ r) (hr0 : ∀ t, r t ≠ 0)
    (heq₁ : ∀ t, deriv c₁ t = -(deriv r t / r t) * c₁ t)
    (heq₂ : ∀ t, deriv c₂ t = -(deriv r t / r t) * c₂ t)
    (t₀ : ℝ) (hinit : c₁ t₀ = c₂ t₀) (t : ℝ) : c₁ t = c₂ t := by
  have h := CFT.WedgeTransportAnalytic.transport_difference_const_analytic
    hc₁ hc₂ hr hr0 heq₁ heq₂ t₀ t
  rw [hinit, sub_self, zero_mul] at h
  have := (mul_eq_zero.mp h).resolve_right (hr0 t)
  exact sub_eq_zero.mp this

/-- 保存量の絶対値版: |C(u,v)| = |C(u,0) * r(u,0)| / |r(u,v)|。 -/
theorem cu_abs_explicit {C r : ℝ → ℝ → ℝ}
    (hC : ∀ u, Differentiable ℝ (fun v => C u v))
    (hr : ∀ u, Differentiable ℝ (fun v => r u v))
    (hr0 : ∀ u v, r u v ≠ 0)
    (heq : ∀ u v, Dv C u v = -(Dv r u v / r u v) * C u v)
    (u v : ℝ) : |C u v| = |C u 0 * r u 0| / |r u v| := by
  have h := CFT.WedgeTransportAnalytic.wedge_cu_times_r_const_analytic
    hC hr hr0 heq u 0 v
  have key : |C u v| * |r u v| = |C u 0 * r u 0| := by
    rw [← abs_mul, h]
  rw [eq_div_iff (abs_ne_zero.mpr (hr0 u v))]
  exact key

/-! ### (3) 組立て: Duu r の公式と候補式の連続性 -/

/-- 組立て主定理（u 側）: 解析版 C_u が輸送方程式を満たし初期面で
    0 なら、Duu r は全域で候補式に等しい。 -/
theorem duu_eq_candidate {F : WedgeFields}
    (hC : ∀ u, Differentiable ℝ (fun v => cuA F u v))
    (hr : ∀ u, Differentiable ℝ (fun v => F.r u v))
    (hr0 : ∀ u v, F.r u v ≠ 0)
    (heq : ∀ u v, Dv (cuA F) u v = -(Dv F.r u v / F.r u v) * cuA F u v)
    (hinit : ∀ u, cuA F u 0 = 0) (u v : ℝ) :
    Duu F.r u v = candRuu F u v :=
  (cuA_eq_zero_iff F u v).mp
    (cu_zero_of_initial hC hr hr0 heq hinit u v)

/-- 組立て主定理（v 側）。 -/
theorem dvv_eq_candidate {F : WedgeFields}
    (hC : ∀ v, Differentiable ℝ (fun u => cvA F u v))
    (hr : ∀ v, Differentiable ℝ (fun u => F.r u v))
    (hr0 : ∀ u v, F.r u v ≠ 0)
    (heq : ∀ u v, Du (cvA F) u v = -(Du F.r u v / F.r u v) * cvA F u v)
    (hinit : ∀ v, cvA F 0 v = 0) (u v : ℝ) :
    Dvv F.r u v = candRvv F u v :=
  (cvA_eq_zero_iff F u v).mp
    (cv_zero_of_initial hC hr hr0 heq hinit u v)

/-- 候補式が微分として実現されれば、それが Duu そのもの
    （「r_uu が存在する」の解析的な言い換えの受け皿）。 -/
theorem duu_eq_of_hasDerivAt {F : WedgeFields} {u v : ℝ} {a : ℝ}
    (h : HasDerivAt (fun u' => Du F.r u' v) a u) :
    Duu F.r u v = a := by
  have h2 : (fun u' => Du F.r u' v) = (fun u' => deriv (fun u'' => F.r u'' v) u') := rfl
  rw [h2] at h
  exact h.deriv

/-- 候補式の連続性: 1階量（Du Ω, Du r, Du W）と場が連続で
    Ω, r が 0 でなければ、r_uu の候補式は連続。 -/
theorem candRuu_continuous {F : WedgeFields}
    (hOu : Continuous (Function.uncurry fun u v => Du F.Om u v))
    (hOm : Continuous (Function.uncurry F.Om))
    (hru : Continuous (Function.uncurry fun u v => Du F.r u v))
    (hWu : Continuous (Function.uncurry fun u v => Du F.W u v))
    (hr : Continuous (Function.uncurry F.r))
    (hOm0 : ∀ u v, F.Om u v ≠ 0) (hr0 : ∀ u v, F.r u v ≠ 0) :
    Continuous (Function.uncurry (candRuu F)) := by
  have e : Function.uncurry (candRuu F)
      = fun p : ℝ × ℝ => (Du F.Om p.1 p.2 / F.Om p.1 p.2) * Du F.r p.1 p.2
          - 2 * (Du F.W p.1 p.2) ^ 2 / F.r p.1 p.2 := rfl
  rw [e]
  exact ((hOu.div hOm fun p => hOm0 p.1 p.2).mul hru).sub
    ((continuous_const.mul (hWu.pow 2)).div hr fun p => hr0 p.1 p.2)

/-- 実際の解の存在（再掲）: `wedge_local_existence` の与える解は
    混合 C² 級までで、Duu は上の組立ての結論として初めて得られる。 -/
theorem actual_solution_exists :
    ∃ ε > 0, ∃ F : WedgeFields,
      CFT.WedgeUniq.WedgeEqsOn ε ε F ∧ CFT.WedgeUniq.WedgeDataOn ε ε F
        ∧ CFT.WedgeUniq.C2On ε ε F.r ∧ CFT.WedgeUniq.C2On ε ε F.Om
        ∧ CFT.WedgeUniq.C2On ε ε F.W
        ∧ ∀ u ∈ Set.Icc (0:ℝ) ε, ∀ v ∈ Set.Icc (0:ℝ) ε,
          0 < F.r u v ∧ 0 < F.Om u v :=
  CFT.WedgeExist.wedge_local_existence

/-! ### (4) 近道の反証の代数核（撤回記録 2026-11-20） -/

/-- ∂_u(r_u r_v / r) の連鎖律展開（r_uu を含む項を分離する前の形）。 -/
noncomputable def crossDeriv (ruu ruv ru rv r : ℝ) : ℝ :=
  ruu * rv / r + ru * ruv / r - ru * rv * ru / r ^ 2

/-- 展開は r_uu に係数 (r_v / r) で線形。 -/
theorem crossDeriv_linear (ruu ruv ru rv r : ℝ) :
    crossDeriv ruu ruv ru rv r
      = ruu * (rv / r) + (ru * ruv / r - ru * rv * ru / r ^ 2) := by
  simp only [crossDeriv]
  ring

/-- r_v ≠ 0（かつ r ≠ 0）なら、展開の値から r_uu が復元できる:
    積分形の拘束を u で微分しても r_uu は避けられない。 -/
theorem ruu_recovered_from_crossDeriv {ruv ru rv r : ℝ} (hr : r ≠ 0)
    (hrv : rv ≠ 0) (x : ℝ) :
    ∃ ruu : ℝ, crossDeriv ruu ruv ru rv r = x ∧
      ruu = (x - (ru * ruv / r - ru * rv * ru / r ^ 2)) / (rv / r) := by
  refine ⟨(x - (ru * ruv / r - ru * rv * ru / r ^ 2)) / (rv / r), ?_, rfl⟩
  rw [crossDeriv_linear]
  have hcoef : rv / r ≠ 0 := div_ne_zero hrv hr
  field_simp
  ring

/-- 係数 r_v / r の一意性: 同じ展開値を与える r_uu は高々1つ。 -/
theorem crossDeriv_injective_ruu {ruv ru rv r : ℝ} (hr : r ≠ 0)
    (hrv : rv ≠ 0) {a b : ℝ}
    (h : crossDeriv a ruv ru rv r = crossDeriv b ruv ru rv r) : a = b := by
  rw [crossDeriv_linear, crossDeriv_linear] at h
  have hcoef : rv / r ≠ 0 := div_ne_zero hrv hr
  have h2 : a * (rv / r) = b * (rv / r) := by linarith [h]
  exact (mul_right_cancel₀ hcoef h2)

end CFT.R1
