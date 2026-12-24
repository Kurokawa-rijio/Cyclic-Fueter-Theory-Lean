/-
  形の変形の作用の第二変分（X.10-B の定理 B）。

  X_ε(ω) = (1 + εf(ω))ω の誘導計量 g_ε = (1 + εf)²g₀ + ε²df⊗df について、座標の Christoffel 記号から作った
  スカラー曲率 R の作用 S(ε) = ∫(R − 2Λ)√g、2Λ = (n−1)(n−2) は
      S′(0) = 0、S″(0) = 2(n−1)(n−2)((k−1)(k+n))∫f²             （`shape_second_variation`）
  をみたす（f は k 次の斉次調和関数で C³、k ≥ 0）。証明は
  * 共形な曲線 (1 + εf)²g₀ の作用は `ehLam` に等しい（定理 A）
  * 二つの曲線の二階微分の差は、df⊗df の方向の一次の変分の 2 倍で、丸い球面の停留性から 0
  体積で規格化した全スカラー曲率 (∫R√g)·Vol^{−(n−2)/n} でも、k ≥ 1 で係数は同じ（`shape_second_variation_normalized`）。
-/
import CFT.Unification.SphereStationary
import CFT.Unification.SphereConformalCurvature
import CFT.Unification.SphereParamVariation
import CFT.Unification.SphereShapeHeadline

namespace CFT.SphereVar -- 形の変形の第二変分（X.10-B）。監査ずみの組。

open Finset Filter Topology MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 3

section linearity

variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- 補題（軽）：微分の線形性 -/
theorem fderiv_lin {A B : V N → F} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (c : ℝ) (x : V N) :
    fderiv ℝ (fun y => A y + c • B y) x = fderiv ℝ A x + c • fderiv ℝ B x :=
  ((hA x).hasFDerivAt.add ((hB x).hasFDerivAt.const_smul c)).fderiv

/-- 補題（軽）：二階微分の線形性 -/
theorem fderiv2_lin {A B : V N → F} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (c : ℝ) (x : V N) :
    fderiv ℝ (fderiv ℝ fun y => A y + c • B y) x = fderiv ℝ (fderiv ℝ A) x + c • fderiv ℝ (fderiv ℝ B) x := by
  have h : (fderiv ℝ fun y => A y + c • B y) = fun y => fderiv ℝ A y + c • fderiv ℝ B y :=
    funext fun y => fderiv_lin (hA.differentiable (by norm_num)) (hB.differentiable (by norm_num)) c y
  rw [h]
  exact fderiv_lin ((hA.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl)
    ((hB.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl) c x

variable {n : ℕ}

/-- 補題（中）：`jet` は K について線形 -/
theorem jet_lin {A B : V (n + 1) → BF (n + 1)} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (c : ℝ) (ω : V (n + 1))
    (b : Fin n → V (n + 1)) : jet (fun y => A y + c • B y) ω b = jet A ω b + c • jet B ω b := by
  have h1 := fderiv_lin (hA.differentiable (by norm_num)) (hB.differentiable (by norm_num)) c ω
  have h2 := fderiv2_lin hA hB c ω
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    rfl
  · funext x i j
    show tau1 (fun y => A y + c • B y) ω (b x) (b i) (b j)
      = tau1 A ω (b x) (b i) (b j) + c * tau1 B ω (b x) (b i) (b j)
    unfold tau1
    rw [h1]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · funext x y i j
    show tau2 (fun y => A y + c • B y) ω (b x) (b y) (b i) (b j)
      = tau2 A ω (b x) (b y) (b i) (b j) + c * tau2 B ω (b x) (b y) (b i) (b j)
    unfold tau2
    rw [h1, h2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

/-- 補題（重）：`jet` は枠の空間の上で連続 -/
theorem continuous_jet {K : V (n + 1) → BF (n + 1)} (hK : ContDiff ℝ 2 K) :
    Continuous fun φ : Fr n => jet K φ.1.1 φ.1.2 := by
  have cω : Continuous fun φ : Fr n => φ.1.1 := continuous_fst.comp continuous_subtype_val
  have cb : ∀ i, Continuous fun φ : Fr n => φ.1.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have k0 : ∀ {u v : Fr n → V (n + 1)}, Continuous u → Continuous v → Continuous fun φ => K φ.1.1 (u φ) (v φ) :=
    fun hu hv => ((hK.continuous.comp cω).clm_apply hu).clm_apply hv
  have c1 : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ K)) := (contDiff_DK hK).continuous_fderiv le_rfl
  have k1 : ∀ {w u v : Fr n → V (n + 1)}, Continuous w → Continuous u → Continuous v →
      Continuous fun φ => fderiv ℝ K φ.1.1 (w φ) (u φ) (v φ) :=
    fun hw hu hv => (((c1.comp cω).clm_apply hw).clm_apply hu).clm_apply hv
  have k2 : ∀ {x w u v : Fr n → V (n + 1)}, Continuous x → Continuous w → Continuous u → Continuous v →
      Continuous fun φ => fderiv ℝ (fderiv ℝ K) φ.1.1 (x φ) (w φ) (u φ) (v φ) :=
    fun hx hw hu hv => ((((c2.comp cω).clm_apply hx).clm_apply hw).clm_apply hu).clm_apply hv
  have ci : ∀ {u v : Fr n → V (n + 1)}, Continuous u → Continuous v → Continuous fun φ => ip (u φ) (v φ) :=
    fun hu hv => hu.inner hv
  have cq2 : ∀ {u v : Fr n → V (n + 1)}, Continuous u → Continuous v → Continuous fun φ : Fr n => q2 φ.1.1 (u φ) (v φ) :=
    fun hu hv => (ci hu hv).neg.smul cω
  have cq3 : ∀ {u v w : Fr n → V (n + 1)}, Continuous u → Continuous v → Continuous w →
      Continuous fun φ : Fr n => q3 (u φ) (v φ) (w φ) := fun hu hv hw =>
    continuous_const.smul ((((ci hv hw).smul hu).add ((ci hu hw).smul hv)).add ((ci hu hv).smul hw))
  refine Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)
  · exact continuous_pi fun i => continuous_pi fun j => k0 (cb i) (cb j)
  · refine continuous_pi fun x => continuous_pi fun i => continuous_pi fun j => ?_
    exact ((k1 (cb x) (cb i) (cb j)).add (k0 (cq2 (cb x) (cb i)) (cb j))).add (k0 (cb i) (cq2 (cb x) (cb j)))
  · refine continuous_pi fun x => continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
    exact ((((k2 (cb x) (cb w) (cb i) (cb j)).add (k1 (cq2 (cb x) (cb w)) (cb i) (cb j))).add
        (k1 (cb w) (cq2 (cb x) (cb i)) (cb j))).add (k1 (cb w) (cb i) (cq2 (cb x) (cb j)))).add
      (((k1 (cb x) (cq2 (cb w) (cb i)) (cb j)).add (k0 (cq3 (cb x) (cb w) (cb i)) (cb j))).add
        (k0 (cq2 (cb w) (cb i)) (cq2 (cb x) (cb j)))) |>.add
      (((k1 (cb x) (cb i) (cq2 (cb w) (cb j))).add (k0 (cq2 (cb x) (cb i)) (cq2 (cb w) (cb j)))).add
        (k0 (cb i) (cq3 (cb x) (cb w) (cb j))))

end linearity

section variation

variable {n : ℕ}

/-- (g, ∂g, ∂∂g) の関数 Φ を枠で評価して球面の上で積分したもの（定義） -/
noncomputable def jetInt (Φ : JetE n → ℝ) (K : V (n + 1) → BF (n + 1)) : ℝ :=
  sint fun x => Φ (jet K x (frameAt x))

/-- 枠の選び方によらない (g, ∂g, ∂∂g) の関数（定義） -/
def FrInv (Φ : JetE n → ℝ) : Prop :=
  ∀ (K : V (n + 1) → BF (n + 1)) (ω : V (n + 1)) (b b' : Fin n → V (n + 1)), IsFr ω b → IsFr ω b' →
    Φ (jet K ω b') = Φ (jet K ω b)

/-- 丸い計量から出る二次の曲線 K_t = g₀ + tK₁ + t²K₂（定義） -/
noncomputable def Kcurve (K1 K2 : V (n + 1) → BF (n + 1)) (t : ℝ) (x : V (n + 1)) : BF (n + 1) :=
  (ipB (n + 1) + t • K1 x) + t ^ 2 • K2 x

variable {K1 K2 : V (n + 1) → BF (n + 1)}

/-- 補題（軽）：滑らかさ -/
theorem contDiff_Kcurve (h1 : ContDiff ℝ 2 K1) (h2 : ContDiff ℝ 2 K2) (t : ℝ) : ContDiff ℝ 2 (Kcurve K1 K2 t) :=
  (contDiff_const.add (contDiff_const.smul h1)).add (contDiff_const.smul h2)

/-- 補題（中）：曲線の `jet` -/
theorem jet_Kcurve (h1 : ContDiff ℝ 2 K1) (h2 : ContDiff ℝ 2 K2) (t : ℝ) {ω : V (n + 1)} {b : Fin n → V (n + 1)}
    (hb : IsFr ω b) : jet (Kcurve K1 K2 t) ω b = j0 n + t • jet K1 ω b + t ^ 2 • jet K2 ω b := by
  have a := jet_lin (contDiff_const.add (contDiff_const.smul h1) : ContDiff ℝ 2 fun x => ipB (n + 1) + t • K1 x)
    h2 (t ^ 2) ω b
  have a' := jet_lin (contDiff_const : ContDiff ℝ 2 fun _ : V (n + 1) => ipB (n + 1)) h1 t ω b
  rw [jet_round hb] at a'
  rw [a'] at a
  exact a

/-- 補題（軽）：丸い球面では det g > 0 -/
theorem j0_pos : 0 < mDet (j0 n).1 := by
  show 0 < mDet (kd : Fin n → Fin n → ℝ)
  rw [mDet_kd]
  exact one_pos

/-- 定理（重）：曲線 K_t に沿う積分の第一変分と第二変分 -/
theorem jetInt_variation {Φ : JetE n → ℝ} (hΦ : ∀ j : JetE n, 0 < mDet j.1 → ContDiffAt ℝ 2 Φ j) (hinv : FrInv Φ)
    (h1 : ContDiff ℝ 2 K1) (h2 : ContDiff ℝ 2 K2) :
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ (ω : V (n + 1)) (b : Fin n → V (n + 1)), IsFr ω b → 0 < mDet (jet (Kcurve K1 K2 t) ω b).1) ∧
    ∃ G1 G2 : Sph (n + 1) → ℝ, Continuous G1 ∧ Continuous G2
      ∧ (∀ φ : Fr n, G1 (frPi n φ) = fderiv ℝ Φ (j0 n) (jet K1 φ.1.1 φ.1.2))
      ∧ (∀ φ : Fr n, G2 (frPi n φ) = fderiv ℝ (fderiv ℝ Φ) (j0 n) (jet K1 φ.1.1 φ.1.2) (jet K1 φ.1.1 φ.1.2)
          + 2 * fderiv ℝ Φ (j0 n) (jet K2 φ.1.1 φ.1.2))
      ∧ HasDerivAt (fun t => jetInt Φ (Kcurve K1 K2 t)) (∫ x, G1 x ∂(sig (n + 1))) 0
      ∧ HasDerivAt (deriv fun t => jetInt Φ (Kcurve K1 K2 t)) (∫ x, G2 x ∂(sig (n + 1))) 0
      ∧ ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => jetInt Φ (Kcurve K1 K2 t)) t := by
  have h := param_variation (E := JetE n) (sig (n + 1)) (continuous_frPi n) (surjective_frPi n)
    (U := {j : JetE n | 0 < mDet j.1}) isOpen_posJet (F := Φ) (fun j hj => (hΦ j hj).contDiffWithinAt)
    (j0 := fun _ => j0 n) (j1 := fun φ => jet K1 φ.1.1 φ.1.2) (j2 := fun φ => jet K2 φ.1.1 φ.1.2) continuous_const
    (continuous_jet h1) (continuous_jet h2) (fun _ => j0_pos)
    (s := fun t (x : Sph (n + 1)) => Φ (jet (Kcurve K1 K2 t) x (frameAt (x : V (n + 1)))))
    (fun t φ => by
      show Φ (jet (Kcurve K1 K2 t) φ.1.1 (frameAt φ.1.1)) = _
      rw [hinv _ _ _ _ φ.2 (isFr_frameAt φ.2.unit), jet_Kcurve h1 h2 t φ.2])
  refine ⟨?_, h.2⟩
  filter_upwards [h.1] with t ht ω b hb
  have := ht ⟨(ω, b), hb⟩
  rw [jet_Kcurve h1 h2 t hb]
  exact this

/-- 補題（中）：作用の密度と体積の密度は枠によらない -/
theorem frInv_Fdens (c : ℝ) : FrInv (Fdens (n := n) c) := fun K _ _ _ hb hb' => Fdens_frame hb hb' K c

/-- 体積の密度（定義） -/
noncomputable def Vdens (j : JetE n) : ℝ := Real.sqrt (mDet j.1)

/-- 補題（中）：体積の密度は滑らか -/
theorem contDiffAt_Vdens {j : JetE n} (h0 : 0 < mDet j.1) : ContDiffAt ℝ 2 (Vdens (n := n)) j := by
  have hdet : ContDiffAt ℝ 2 (fun j : JetE n => mDet j.1) j :=
    ContDiffAt.comp (g := fun M : Fin n → Fin n → ℝ => mDet M) j contDiff_mDet.contDiffAt contDiffAt_fst
  exact hdet.sqrt h0.ne'

/-- 補題（軽）：体積の密度は枠によらない -/
theorem frInv_Vdens : FrInv (Vdens (n := n)) := fun K _ _ _ hb hb' => by
  unfold Vdens
  rw [(jet_frame hb hb' K).1]

/-- 補題（中）：作用と体積は `jet` の積分 -/
theorem tot_eq_jetInt {G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ} {K : V (n + 1) → BF (n + 1)} (h : Restr G K)
    (hK : ContDiff ℝ 2 K) (hdet : ∀ (ω : V (n + 1)) (b : Fin n → V (n + 1)), IsFr ω b → 0 < mDet (jet K ω b).1) :
    totAct n G = jetInt (Fdens (((n : ℝ) - 1) * ((n : ℝ) - 2))) K ∧ totVol n G = jetInt Vdens K
      ∧ totScal n G = jetInt (Fdens 0) K := by
  have a : ∀ x : V (n + 1), ‖x‖ = 1 → _ := fun x hx =>
    scalFr_eq h hK.contDiffAt (isFr_frameAt hx) (hdet x _ (isFr_frameAt hx))
  refine ⟨sint_congr fun x hx => ?_, sint_congr fun x hx => (a x hx).2, sint_congr fun x hx => ?_⟩
  · rw [(a x hx).1, (a x hx).2]
    rfl
  · rw [(a x hx).1, (a x hx).2]
    unfold Fdens
    rw [sub_zero]

/-- 定理（重）：丸い球面は、すべての方向の計量の変分について作用の停留点。K は任意の C² の対称な双線形形式の場。 -/
theorem round_critical {K : V (n + 1) → BF (n + 1)} (hs : SymB K) (hK : ContDiff ℝ 2 K) :
    HasDerivAt (fun t : ℝ => totAct n fun x u v => ip u v + t * K x u v) 0 0 := by
  have z : ContDiff ℝ 2 fun _ : V (n + 1) => (0 : BF (n + 1)) := contDiff_const
  obtain ⟨hpos, G1, _, _, _, g1, _, d1, _, _⟩ := jetInt_variation (n := n)
    (fun j hj => contDiffAt_Fdens (((n : ℝ) - 1) * ((n : ℝ) - 2)) hj) (frInv_Fdens _) hK z
  have hz : ∫ x, G1 x ∂(sig (n + 1)) = 0 := by
    classical
    let G : V (n + 1) → ℝ := fun x => if h : ‖x‖ = 1 then G1 ⟨x, by rw [mem_sphere_zero_iff_norm]; exact h⟩ else 0
    have h1 : sint G = 0 := by
      refine round_stationary hs hK fun ω b hb => ?_
      show (if h : ‖ω‖ = 1 then G1 ⟨ω, by rw [mem_sphere_zero_iff_norm]; exact h⟩ else 0) = _
      rw [dif_pos hb.unit, jet_round hb]
      exact g1 ⟨(ω, b), hb⟩
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show G1 x = if h : ‖(x : V (n + 1))‖ = 1 then G1 ⟨x, by rw [mem_sphere_zero_iff_norm]; exact h⟩ else 0
    rw [dif_pos (norm_sph x)]
  rw [hz] at d1
  refine d1.congr_of_eventuallyEq ?_
  filter_upwards [hpos] with t ht
  have hR : Restr (fun x u v => ip u v + t * K x u v) (Kcurve K (fun _ => 0) t) := by
    intro x u v _ _ _
    unfold Kcurve
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ipB_apply, smul_zero,
      add_zero]
  exact (tot_eq_jetInt hR (contDiff_Kcurve hK z t) ht).1

end variation

section shape

variable {n : ℕ} {f : V (n + 1) → ℝ}

/-- df⊗df（定義） -/
noncomputable def dfdf (f : V (n + 1) → ℝ) (x : V (n + 1)) : BF (n + 1) := (fderiv ℝ f x).smulRight (fderiv ℝ f x)

/-- 補題（軽）：その値 -/
theorem dfdf_apply (f : V (n + 1) → ℝ) (x u v : V (n + 1)) : dfdf f x u v = fderiv ℝ f x u * fderiv ℝ f x v := by
  unfold dfdf
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- 補題（軽）：滑らか（f が C³ のとき） -/
theorem contDiff_dfdf (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (dfdf f) :=
  (hf.fderiv_right (m := 2) (by norm_num)).smulRight (hf.fderiv_right (m := 2) (by norm_num))

/-- 一次の項 2f g₀（定義） -/
noncomputable def Kone (f : V (n + 1) → ℝ) (x : V (n + 1)) : BF (n + 1) := (2 * f x) • ipB (n + 1)

/-- 共形な曲線の二次の項 f²g₀（定義） -/
noncomputable def Ktwo (f : V (n + 1) → ℝ) (x : V (n + 1)) : BF (n + 1) := (f x ^ 2) • ipB (n + 1)

/-- 形の曲線の二次の項 f²g₀ + df⊗df（定義） -/
noncomputable def Kshape (f : V (n + 1) → ℝ) (x : V (n + 1)) : BF (n + 1) := Ktwo f x + (1 : ℝ) • dfdf f x

/-- 補題（軽）：滑らか -/
theorem contDiff_Kone (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (Kone f) := (contDiff_const.mul hf).smul contDiff_const

/-- 補題（軽）：滑らか -/
theorem contDiff_Ktwo (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (Ktwo f) := (hf.pow 2).smul contDiff_const

/-- 補題（中）：誘導計量は曲線 K_ε の制限 -/
theorem restr_shape (hf : Differentiable ℝ f) (ε : ℝ) : Restr (indMetric f ε) (Kcurve (Kone f) (Kshape f) ε) := by
  intro x u v hx hu hv
  rw [indMetric_eq hf ε hx hu hv]
  unfold Kcurve Kone Kshape Ktwo
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ipB_apply, dfdf_apply]
  ring

/-- 補題（中）：共形な計量 (1 + εf)²g₀ は曲線 K_ε の制限 -/
theorem restr_conf (f : V (n + 1) → ℝ) (ε : ℝ) :
    Restr (confU fun x => 1 + ε * f x) (Kcurve (Kone f) (Ktwo f) ε) := by
  intro x u v _ _ _
  unfold Kcurve Kone Ktwo confU
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ipB_apply]
  ring

/-- 誘導計量の座標での成分は、埋め込み X_ε∘Φ の実際の偏微分の内積 -/
theorem pull_indMetric (hf : Differentiable ℝ f) (ε : ℝ) (ω : V (n + 1)) (b : Fin n → V (n + 1)) (y : V n)
    (i j : Fin n) : pull (indMetric f ε) ω b y i j
      = ip (pd i (fun z => radMap f ε (Phi ω b z)) y) (pd j (fun z => radMap f ε (Phi ω b z)) y) := by
  have h : ∀ c, pd c (fun z => radMap f ε (Phi ω b z)) y = fderiv ℝ (radMap f ε) (Phi ω b y) (P1 ω b c y) := by
    intro c
    have hd : HasFDerivAt (radMap f ε) (fderiv ℝ (radMap f ε) (Phi ω b y)) (Phi ω b (y + (0 : ℝ) • e c)) := by
      rw [line_zero]
      exact ((((hf _).const_mul ε).const_add 1).smul differentiableAt_id).hasFDerivAt
    exact (hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_Phi ω b y c)).deriv
  unfold pull indMetric
  rw [pd_Phi, pd_Phi, h, h]

/-- 定理（重）：多項式の因子 u = 1 + tf の共形な計量の作用と体積（u は球面の上だけで正） -/
theorem conf_action (hn : 3 ≤ n) {u : V (n + 1) → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x : V (n + 1), ‖x‖ = 1 → 0 < u x) :
    totAct n (confU u) = ehLam n (fun x => u x ^ (((n : ℝ) - 2) / 2))
      ∧ totVol n (confU u) = yamVol n fun x => u x ^ (((n : ℝ) - 2) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hs : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → _ := fun x hx =>
    conf_scal hu.contDiffAt (hpos x hx) (isFr_frameAt (n := k + 3) hx)
  have ha : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → _ := fun x hx =>
    scalFr_eq (restr_confU u) (contDiffAt_KC hu.contDiffAt) (isFr_frameAt (n := k + 3) hx) (hs x hx).2.2
  have hvol : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → volFr (confU u) x (frameAt x) = u x ^ (k + 3) := fun x hx => by
    rw [(ha x hx).2, (hs x hx).2.1]
  have hk1 : ((k + 3 : ℕ) : ℝ) - 2 = k + 1 := by
    push_cast
    ring
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have wp : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → (u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2)) ^ yp (k + 3) = u x ^ (k + 3) := by
    intro x hx
    rw [← Real.rpow_mul (hpos x hx).le, ← Real.rpow_natCast]
    congr 1
    unfold yp
    rw [hk1]
    field_simp
    ring
  have w2 : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → (u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2)) ^ 2 = u x ^ (k + 1) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x hx).le, ← Real.rpow_natCast]
    congr 1
    rw [hk1]
    push_cast
    ring
  have hV : totVol (k + 3) (confU u) = yamVol (k + 3) fun x => u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2) :=
    sint_congr fun x hx => by rw [hvol x hx, wp x hx]
  refine ⟨?_, hV⟩
  have cu : Continuous u := hu.continuous
  have hd := hu.differentiable (by norm_num)
  let h : V (k + 3 + 1) → ℝ := fun x => u x ^ k
  have hh : ContDiff ℝ 1 h := (hu.of_le (by norm_num)).pow k
  have green := sint_green hh hu
  -- |∇_S w|² と ⟨∇_S h, ∇_S u⟩
  have gw : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → gradSq (fun x => u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2)) x
      = (((k : ℝ) + 1) / 2) ^ 2 * (u x ^ k / u x * gradSq u x) := by
    intro x hx
    have hp := hpos x hx
    have h2 := (hd x).hasFDerivAt.rpow_const (p := (((k + 3 : ℕ) : ℝ) - 2) / 2) (Or.inl hp.ne')
    have h3 := gradSq_of_fderiv (w := fun x => u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2)) (f := u) h2.fderiv
    rw [h3, Real.rpow_sub_one hp.ne', mul_pow, div_pow (u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2)) (u x), w2 x hx, hk1]
    have := hp.ne'
    field_simp
    ring
  have gh : ∀ x : V (k + 3 + 1), ‖x‖ = 1 → gradIp h u x = (k : ℝ) * (u x ^ k / u x) * gradSq u x := by
    intro x hx
    have hp := (hpos x hx).ne'
    have h2 : ∀ v, fderiv ℝ h x v = (k : ℝ) * (u x ^ k / u x) * fderiv ℝ u x v := by
      intro v
      have h3 : HasFDerivAt h ((((k : ℝ) * u x ^ (k - 1))) • fderiv ℝ u x) x :=
        (hasDerivAt_pow k (u x)).comp_hasFDerivAt x (hd x).hasFDerivAt
      rw [h3.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
      congr 1
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hp]
    unfold gradIp gradSq
    simp only [h2]
    rw [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  have cS : ∀ {F : V (k + 3 + 1) → ℝ}, Continuous F → CS F := CS.of
  have cq : CS fun x => u x ^ k / u x * gradSq u x := by
    have h1 : Continuous fun ω : Sph (k + 3 + 1) => u ω := CS.of cu
    exact ((h1.pow k).div h1 fun ω => (hpos ω (norm_sph ω)).ne').mul (CS.of (continuous_gradSq hu))
  have cg : CS fun x => gradIp h u x + h x * sphLap u x := by
    have h1 : Continuous fun ω : Sph (k + 3 + 1) => (k : ℝ) * (u ω ^ k / u ω * gradSq u ω) + u ω ^ k * sphLap u ω :=
      (continuous_const.mul cq).add (((CS.of cu : Continuous fun ω : Sph (k + 3 + 1) => u ω).pow k).mul
        (CS.of (continuous_sphLap hu)))
    have h2 : (fun ω : Sph (k + 3 + 1) => (k : ℝ) * (u ω ^ k / u ω * gradSq u ω) + u ω ^ k * sphLap u ω)
        = fun ω : Sph (k + 3 + 1) => gradIp h u ω + h ω * sphLap u ω := funext fun ω => by
      rw [gh ω (norm_sph ω)]
      ring
    rw [h2] at h1
    exact h1
  have cp1 : CS fun x => u x ^ (k + 1) := cS (cu.pow _)
  have cp3 : CS fun x => u x ^ (k + 3) := cS (cu.pow _)
  have cm : ∀ (c : ℝ) {F : V (k + 3 + 1) → ℝ}, CS F → CS fun x => c * F x := fun c F hF => continuous_const.mul hF
  have hya : ya (k + 3) * (((k : ℝ) + 1) / 2) ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    unfold ya
    rw [hk1]
    push_cast
    field_simp
    ring
  have hN : yamNum (k + 3) (fun x => u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2))
      = sint fun x => ((k : ℝ) + 2) * ((k : ℝ) + 1) * (u x ^ k / u x * gradSq u x)
        + ((k : ℝ) + 3) * ((k : ℝ) + 2) * u x ^ (k + 1) := by
    unfold yamNum
    refine sint_congr fun x hx => ?_
    rw [gw x hx, w2 x hx]
    push_cast
    linear_combination (u x ^ k / u x * gradSq u x) * hya
  have hA : totAct (k + 3) (confU u) = sint fun x => (((k : ℝ) + 2) * ((k : ℝ) + 1) * (u x ^ k / u x * gradSq u x)
        + ((k : ℝ) + 3) * ((k : ℝ) + 2) * u x ^ (k + 1))
      - (2 * ((k : ℝ) + 2) * (gradIp h u x + h x * sphLap u x) + ((k : ℝ) + 2) * ((k : ℝ) + 1) * u x ^ (k + 3)) := by
    refine sint_congr fun x hx => ?_
    rw [hvol x hx, (ha x hx).1, (hs x hx).1, gh x hx]
    show _ = _ - (2 * ((k : ℝ) + 2) * (_ + u x ^ k * sphLap u x) + _)
    have hp := (hpos x hx).ne'
    push_cast
    generalize gradSq u x = P
    generalize sphLap u x = L
    generalize u x = U at hp ⊢
    have h1 : ∀ X : ℝ, X / U ^ 4 * U ^ (k + 3) = X * (U ^ k / U) := by
      intro X
      rw [pow_add]
      field_simp
      ring
    have h2 : U ^ k = U ^ k / U * U := (div_mul_cancel₀ _ hp).symm
    rw [sub_mul, h1, pow_add U k 1, pow_add U k 3]
    generalize U ^ k / U = Z at h2 ⊢
    rw [h2]
    ring
  have c1 : CS fun x => ((k : ℝ) + 2) * ((k : ℝ) + 1) * (u x ^ k / u x * gradSq u x)
      + ((k : ℝ) + 3) * ((k : ℝ) + 2) * u x ^ (k + 1) := Continuous.add (cm _ cq) (cm _ cp1)
  have c2 : CS fun x => 2 * ((k : ℝ) + 2) * (gradIp h u x + h x * sphLap u x)
      + ((k : ℝ) + 2) * ((k : ℝ) + 1) * u x ^ (k + 3) := Continuous.add (cm _ cg) (cm _ cp3)
  have hY : yamVol (k + 3) (fun x => u x ^ ((((k + 3 : ℕ) : ℝ) - 2) / 2)) = sint fun x => u x ^ (k + 3) :=
    sint_congr fun x hx => wp x hx
  unfold ehLam
  rw [hA, sint_sub c1 c2, ← hN, sint_add (cm _ cg) (cm _ cp3), sint_cmul, sint_cmul, green, hY]
  push_cast
  ring

/-- 補題（中）：曲線 1 + tf の作用と体積（小さい t） -/
theorem conf_curve_action (hn : 3 ≤ n) (hf : ContDiff ℝ 2 f) : ∀ᶠ t in 𝓝 (0 : ℝ),
    totAct n (confU fun x => 1 + t * f x) = ehLam n (wCurve f (((n : ℝ) - 2) / 2) t)
      ∧ totVol n (confU fun x => 1 + t * f x) = yamVol n (wCurve f (((n : ℝ) - 2) / 2) t) := by
  obtain ⟨δ, hδ, hpos⟩ := exists_delta (CS.of hf.continuous)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ :=
    ((continuous_abs : Continuous fun x : ℝ => |x|).tendsto 0).eventually (gt_mem_nhds (by rwa [abs_zero]))
  filter_upwards [h0] with t ht
  exact conf_action hn (contDiff_const.add (contDiff_const.mul hf)) (hpos t ht)

/-- 定理（重）：形の曲線と共形な曲線の比較。D は df⊗df の方向の一次の変分の積分。 -/
theorem compare_curves {Φ : JetE n → ℝ} (hΦ : ∀ j : JetE n, 0 < mDet j.1 → ContDiffAt ℝ 2 Φ j) (hinv : FrInv Φ)
    (hf : ContDiff ℝ 3 f) {a c : ℝ}
    (h1 : HasDerivAt (fun t => jetInt Φ (Kcurve (Kone f) (Ktwo f) t)) a 0)
    (h2 : HasDerivAt (deriv fun t => jetInt Φ (Kcurve (Kone f) (Ktwo f) t)) c 0) :
    ∃ D : ℝ, HasDerivAt (fun t => jetInt Φ (Kcurve (Kone f) (Kshape f) t)) a 0
      ∧ HasDerivAt (deriv fun t => jetInt Φ (Kcurve (Kone f) (Kshape f) t)) (c + 2 * D) 0
      ∧ HasDerivAt (fun t => jetInt Φ (Kcurve (dfdf f) (fun _ => 0) t)) D 0 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have k1 := contDiff_Kone hf2
  have k2 := contDiff_Ktwo hf2
  have kd' := contDiff_dfdf hf
  have k3 : ContDiff ℝ 2 (Kshape f) := k2.add (contDiff_const.smul kd')
  have z : ContDiff ℝ 2 fun _ : V (n + 1) => (0 : BF (n + 1)) := contDiff_const
  obtain ⟨_, A1, A2, cA1, cA2, a1, a2, da1, da2, _⟩ := jetInt_variation hΦ hinv k1 k2
  obtain ⟨_, B1, B2, cB1, cB2, b1, b2, db1, db2, _⟩ := jetInt_variation hΦ hinv k1 k3
  obtain ⟨_, C1, _, cC1, _, c1, _, dc1, _, _⟩ := jetInt_variation hΦ hinv kd' z
  have e1 : B1 = A1 := by
    funext x
    obtain ⟨φ, rfl⟩ := surjective_frPi n x
    rw [a1, b1]
  have e2 : B2 = fun x => A2 x + 2 * C1 x := by
    funext x
    obtain ⟨φ, rfl⟩ := surjective_frPi n x
    have hj : jet (Kshape f) φ.1.1 φ.1.2 = jet (Ktwo f) φ.1.1 φ.1.2 + (1 : ℝ) • jet (dfdf f) φ.1.1 φ.1.2 :=
      jet_lin k2 kd' 1 _ _
    show B2 (frPi n φ) = A2 (frPi n φ) + 2 * C1 (frPi n φ)
    rw [a2, b2, c1, hj, one_smul, map_add]
    ring
  have ig : ∀ {g : Sph (n + 1) → ℝ}, Continuous g → Integrable g (sig (n + 1)) := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ x, C1 x ∂(sig (n + 1)), ?_, ?_, dc1⟩
  · rw [e1, ← h1.unique da1] at db1
    exact db1
  · refine db2.congr_deriv ?_
    rw [e2, integral_add (ig cA2) ((ig cC1).const_mul 2), integral_mul_left, ← h2.unique da2]

/-- 補題（中）：二つの曲線の作用と体積は、小さい t で `jet` の積分に等しい -/
theorem shape_eventually (hf : ContDiff ℝ 3 f) : ∀ᶠ t in 𝓝 (0 : ℝ),
    (totAct n (indMetric f t) = jetInt (Fdens (((n : ℝ) - 1) * ((n : ℝ) - 2))) (Kcurve (Kone f) (Kshape f) t)
      ∧ totVol n (indMetric f t) = jetInt Vdens (Kcurve (Kone f) (Kshape f) t)
      ∧ totScal n (indMetric f t) = jetInt (Fdens 0) (Kcurve (Kone f) (Kshape f) t))
    ∧ (totAct n (confU fun x => 1 + t * f x)
        = jetInt (Fdens (((n : ℝ) - 1) * ((n : ℝ) - 2))) (Kcurve (Kone f) (Ktwo f) t)
      ∧ totVol n (confU fun x => 1 + t * f x) = jetInt Vdens (Kcurve (Kone f) (Ktwo f) t)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have k1 := contDiff_Kone hf2
  have k2 := contDiff_Ktwo hf2
  have k3 : ContDiff ℝ 2 (Kshape f) := k2.add (contDiff_const.smul (contDiff_dfdf hf))
  have p2 := (jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens k1 k2).1
  have p3 := (jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens k1 k3).1
  filter_upwards [p2, p3] with t h2 h3
  have a := tot_eq_jetInt (restr_shape (hf.differentiable (by norm_num)) t) (contDiff_Kcurve k1 k3 t) h3
  have b := tot_eq_jetInt (restr_conf f t) (contDiff_Kcurve k1 k2 t) h2
  exact ⟨a, b.1, b.2.1⟩

/-- 補題（軽）：0 の近くで等しい関数の `SecondVar` -/
theorem SecondVar.congr {F F' : ℝ → ℝ} {c : ℝ} (h : SecondVar F c) (e : F' =ᶠ[𝓝 0] F) : SecondVar F' c :=
  ⟨h.1.congr_of_eventuallyEq e, h.2.congr_of_eventuallyEq e.deriv⟩

/-- 補題（軽）：df⊗df は対称 -/
theorem symB_dfdf (f : V (n + 1) → ℝ) : SymB (dfdf f) := fun x u v => by
  rw [dfdf_apply, dfdf_apply, mul_comm]

/-- 補題（中）：作用の df⊗df の方向の一次の変分は 0 -/
theorem dfdf_critical (hf : ContDiff ℝ 3 f) :
    HasDerivAt (fun t => jetInt (Fdens (n := n) (((n : ℝ) - 1) * ((n : ℝ) - 2))) (Kcurve (dfdf f) (fun _ => 0) t)) 0 0 := by
  have z : ContDiff ℝ 2 fun _ : V (n + 1) => (0 : BF (n + 1)) := contDiff_const
  have kd' := contDiff_dfdf hf
  have p := (jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens kd' z).1
  refine (round_critical (symB_dfdf f) kd').congr_of_eventuallyEq ?_
  filter_upwards [p] with t ht
  have hR : Restr (fun x u v => ip u v + t * dfdf f x u v) (Kcurve (dfdf f) (fun _ => 0) t) := by
    intro x u v _ _ _
    unfold Kcurve
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ipB_apply, smul_zero,
      add_zero]
  exact (tot_eq_jetInt hR (contDiff_Kcurve kd' z t) ht).1.symm

/-- 補題（軽）：a m² = (n−1)(n−2)、m = (n−2)/2 -/
theorem ya_m (hn : 3 ≤ n) : ya n * (((n : ℝ) - 2) / 2) ^ 2 = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  unfold ya
  field_simp
  ring

/-- 定理（重、定理 B）：作用 ∫(R − 2Λ)√g の第二変分。共形な曲線 (1 + εf)²g₀ でも、形の変形の誘導計量
    (1 + εf)²g₀ + ε²df⊗df でも、2(n−1)(n−2)((k−1)(k+n))∫f²。 -/
theorem shape_second_variation (hn : 3 ≤ n) {k : ℕ} (hk : Harm k f) (hf : ContDiff ℝ 3 f) :
    SecondVar (fun ε => totAct n (indMetric f ε))
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2))
      ∧ SecondVar (fun ε => totAct n (confU fun x => 1 + ε * f x))
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2)) := by
  have h0 := ehLam_harm hn hk (((n : ℝ) - 2) / 2)
  have hc : 2 * ya n * (((n : ℝ) - 2) / 2) ^ 2 * (((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n) * sint fun x => f x ^ 2)
      = 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2) := by
    linear_combination (2 * (((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2) * ya_m hn
  rw [hc] at h0
  have hconf := h0.congr (F' := fun ε => totAct n (confU fun x => 1 + ε * f x))
    ((conf_curve_action hn hk.smooth).mono fun t ht => ht.1)
  have hJ := hconf.congr (F' := fun t => jetInt (Fdens (((n : ℝ) - 1) * ((n : ℝ) - 2))) (Kcurve (Kone f) (Ktwo f) t))
    ((shape_eventually hf).mono fun t ht => ht.2.1.symm)
  obtain ⟨D, d1, d2, d3⟩ := compare_curves (fun j hj => contDiffAt_Fdens _ hj) (frInv_Fdens _) hf hJ.1 hJ.2
  rw [d3.unique (dfdf_critical hf), mul_zero, add_zero] at d2
  exact ⟨SecondVar.congr ⟨d1, d2⟩ ((shape_eventually hf).mono fun t ht => ht.1.1), hconf⟩

/-- 補題（重、計算）：E = S + cV、E(0) = R₀V(0)、qR₀ = c のとき、E·V^{−q} の第二変分は S″(0)·V(0)^{−q} -/
theorem secondVar_quot {E S I : ℝ → ℝ} {S2 I2 c q R0 : ℝ} (hS : SecondVar S S2) (hI : SecondVar I I2)
    (nS : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ S t) (nI : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ I t)
    (hE : E =ᶠ[𝓝 0] fun t => S t + c * I t) (hI0 : 0 < I 0) (hE0 : E 0 = R0 * I 0) (hq : q * R0 = c) :
    SecondVar (fun t => E t * I t ^ (-q)) (S2 * I 0 ^ (-q)) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
    ((nS.and nI).and (eventually_eventually_nhds.mpr hE))
  have hin : ∀ t : ℝ, |t| < δ → _ := fun t ht => hb (y := t) (by rwa [Real.dist_eq, sub_zero])
  have h := second_quot (E := E) (E1 := fun t => deriv S t + c * deriv I t) (I := I) (I1 := deriv I)
    (E2 := S2 + c * I2) (I2 := I2) (q := q) hδ
    (fun t ht => ((hin t ht).1.1.hasDerivAt.add ((hin t ht).1.2.hasDerivAt.const_mul c)).congr_of_eventuallyEq
      (hin t ht).2)
    (hS.2.add (hI.2.const_mul c)) (fun t ht => (hin t ht).1.2.hasDerivAt) hI.2 hI0
    (by
      show deriv S 0 + c * deriv I 0 = 0
      rw [hS.1.deriv, hI.1.deriv]
      ring) hI.1.deriv
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  rw [hE0, Real.rpow_sub_one hI0.ne']
  have h1 : I 0 * (I 0 ^ (-q) / I 0) = I 0 ^ (-q) := mul_div_cancel₀ _ hI0.ne'
  linear_combination (-(q * R0 * I2)) * h1 - I2 * I 0 ^ (-q) * hq

/-- 定理（重）：体積で規格化した全スカラー曲率 (∫R√g)·Vol^{−(n−2)/n} の、形の変形に沿う第二変分（k ≥ 1） -/
theorem shape_second_variation_normalized (hn : 3 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk : Harm k f) (hf : ContDiff ℝ 3 f) :
    SecondVar (fun ε => totScal n (indMetric f ε) * totVol n (indMetric f ε) ^ (-(((n : ℝ) - 2) / n)))
      (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * vol (n + 1) ^ (-(((n : ℝ) - 2) / n))
        * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hf2 := hk.smooth
  have k1 := contDiff_Kone hf2
  have k2 := contDiff_Ktwo hf2
  have k3 : ContDiff ℝ 2 (Kshape f) := k2.add (contDiff_const.smul (contDiff_dfdf hf))
  -- 体積の微分
  obtain ⟨δ0, _, I1, hδ0, _, hI, _, _, _, hI0, _, hI00⟩ := curve_data hf2 (((n : ℝ) - 2) / 2)
  have hI' := hI 0 (by rwa [abs_zero])
  rw [hI0, harm_mean_zero hk1 (by omega) hk, mul_zero] at hI'
  have evV : (fun t => jetInt Vdens (Kcurve (Kone f) (Ktwo f) t))
      =ᶠ[𝓝 0] fun s => yamVol n (wCurve f (((n : ℝ) - 2) / 2) s) := by
    filter_upwards [shape_eventually hf, conf_curve_action hn hf2] with t h1 h2
    rw [← h1.2.2, h2.2]
  obtain ⟨_, A1, _, _, _, a1, _, da1, _, _⟩ := jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens k1 k2
  obtain ⟨_, B1, B2, _, _, b1, _, db1, db2, dfV⟩ :=
    jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens k1 k3
  have e1 : B1 = A1 := by
    funext x
    obtain ⟨φ, rfl⟩ := surjective_frPi n x
    rw [a1, b1]
  have dV0 : HasDerivAt (fun t => jetInt Vdens (Kcurve (Kone f) (Kshape f) t)) 0 0 := by
    rw [e1, ← (hI'.congr_of_eventuallyEq evV).unique da1] at db1
    exact db1
  set V2 := ∫ x, B2 x ∂(sig (n + 1)) with hV2
  have sV : SecondVar (fun ε => totVol n (indMetric f ε)) V2 :=
    SecondVar.congr ⟨dV0, db2⟩ ((shape_eventually hf).mono fun t ht => ht.1.2.1)
  have sS := (shape_second_variation hn hk hf).1
  set S2 := 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2) with hS2
  set c := ((n : ℝ) - 1) * ((n : ℝ) - 2) with hc
  -- t = 0 での値
  have v0 : totVol n (indMetric f 0) = vol (n + 1) := by
    rw [(shape_eventually hf).self_of_nhds.1.2.1]
    refine sint_congr fun x hx => ?_
    rw [jet_Kcurve k1 k3 0 (isFr_frameAt hx)]
    simp only [zero_smul, add_zero, zero_pow two_ne_zero]
    show Real.sqrt (mDet (kd : Fin n → Fin n → ℝ)) = 1
    rw [mDet_kd, Real.sqrt_one]
  have r0 : totScal n (indMetric f 0) = (n : ℝ) * ((n : ℝ) - 1) * vol (n + 1) := by
    rw [(shape_eventually hf).self_of_nhds.1.2.2]
    unfold vol
    rw [← sint_cmul]
    refine sint_congr fun x hx => ?_
    rw [jet_Kcurve k1 k3 0 (isFr_frameAt hx)]
    simp only [zero_smul, add_zero, zero_pow two_ne_zero]
    show (jScal (mInv (kd : Fin n → Fin n → ℝ)) (fun _ _ _ => 0) H0 - 0) * Real.sqrt (mDet (kd : Fin n → Fin n → ℝ)) = _
    rw [mDet_kd, Real.sqrt_one, mInv_kd, jScal_round, sub_zero]
  -- ∫R√g = S + 2ΛVol（小さい t）
  have evR : (fun ε => totScal n (indMetric f ε))
      =ᶠ[𝓝 0] fun ε => totAct n (indMetric f ε) + c * totVol n (indMetric f ε) := by
    have p3 := (jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens k1 k3).1
    filter_upwards [shape_eventually hf, p3] with t h1 h3
    rw [h1.1.1, h1.1.2.1, h1.1.2.2]
    have cj : ∀ {Φ : JetE n → ℝ}, (∀ j : JetE n, 0 < mDet j.1 → ContDiffAt ℝ 2 Φ j) → FrInv Φ →
        CS fun x : V (n + 1) => Φ (jet (Kcurve (Kone f) (Kshape f) t) x (frameAt x)) := by
      intro Φ hΦ hinv
      refine continuous_descend (continuous_frPi n) (surjective_frPi n)
        (h := fun ω : Sph (n + 1) => Φ (jet (Kcurve (Kone f) (Kshape f) t) ω (frameAt (ω : V (n + 1))))) ?_
      have h4 : (fun φ : Fr n => Φ (jet (Kcurve (Kone f) (Kshape f) t) (frPi n φ) (frameAt (frPi n φ : V (n + 1)))))
          = fun φ => Φ (jet (Kcurve (Kone f) (Kshape f) t) φ.1.1 φ.1.2) :=
        funext fun φ => hinv _ _ _ _ φ.2 (isFr_frameAt φ.2.unit)
      rw [h4, continuous_iff_continuousAt]
      intro φ
      exact ContinuousAt.comp (g := Φ) (hΦ _ (h3 _ _ φ.2)).continuousAt
        (continuous_jet (contDiff_Kcurve k1 k3 t)).continuousAt
    unfold jetInt
    have q1 : CS fun x : V (n + 1) => Fdens c (jet (Kcurve (Kone f) (Kshape f) t) x (frameAt x)) :=
      cj (fun j hj => contDiffAt_Fdens c hj) (frInv_Fdens c)
    have q2 : CS fun x : V (n + 1) => Vdens (jet (Kcurve (Kone f) (Kshape f) t) x (frameAt x)) :=
      cj (fun j hj => contDiffAt_Vdens hj) frInv_Vdens
    have q3 : CS fun x : V (n + 1) => c * Vdens (jet (Kcurve (Kone f) (Kshape f) t) x (frameAt x)) :=
      Continuous.mul continuous_const q2
    rw [← sint_cmul, ← sint_add q1 q3]
    refine sint_congr fun x _ => ?_
    unfold Fdens Vdens
    ring
  -- 0 の近くでの微分可能性
  have dfS := (jetInt_variation (n := n) (fun j hj => contDiffAt_Fdens c hj) (frInv_Fdens c) k1 k3).2
  obtain ⟨_, _, _, _, _, _, _, _, dfS⟩ := dfS
  have trS' : ∀ {F F' : ℝ → ℝ}, F' =ᶠ[𝓝 0] F → (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F t) →
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F' t := by
    intro F F' e h
    filter_upwards [eventually_eventually_nhds.mpr e, h] with t h1 h2
    exact h2.congr_of_eventuallyEq h1
  have nS := trS' ((shape_eventually hf).mono fun t ht => ht.1.1) dfS
  have nV := trS' ((shape_eventually hf).mono fun t ht => ht.1.2.1) dfV
  have hV : 0 < vol (n + 1) := vol_pos (by omega)
  have h := secondVar_quot (q := ((n : ℝ) - 2) / n) sS sV nS nV evR (by rw [v0]; exact hV)
    (R0 := (n : ℝ) * ((n : ℝ) - 1)) (by rw [r0, v0]) (by
      rw [hc]
      field_simp
      ring)
  rw [v0] at h
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  rw [hS2]
  ring

end shape

end CFT.SphereVar
