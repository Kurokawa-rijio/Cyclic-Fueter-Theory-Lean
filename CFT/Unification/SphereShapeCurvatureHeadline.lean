/-
  X.10-B の見出し（曲率の形）：球面 Sⁿ の形の揺らぎの二次の項。

  単位球面 Sⁿ ⊂ ℝ^{n+1}（n ≥ 3）を k 次の斉次調和関数 f で法線の方向に変形する（X_ε(ω) = (1 + εf(ω))ω）。
  スカラー曲率 R は、立体射影の座標での計量の成分の実際の偏微分から、Christoffel 記号を通して作る（`scalC`）。
  1. 共形な計量 w^{4/(n−2)}g₀ の R の式と ∫R√g = `yamNum n w`（定理 A）
  2. 丸い球面は、任意の C² の対称な変分について ∫(R − 2Λ)√g、2Λ = (n−1)(n−2) の停留点
  3. 誘導計量 g_ε = (1 + εf)²g₀ + ε²df⊗df の作用の第二変分は 2(n−1)(n−2)(k−1)(k+n)∫f²（定理 B）
  4. k = 2 は楕円体で、二次の項は c·tr(A²)。S⁹ では 54 個の成分に共通の 11。その理由は SO(10) の対称性：
     作用は回転で不変なので、第二変分の双線形形式は SO(10) で不変で、c·tr(A²) の形に限る。
  R と √det g は、座標（ω に直交する正規直交系）の選び方によらない。
-/
import CFT.Unification.SphereShapeVariation
import CFT.Unification.SphereHarmonicSmooth

namespace CFT.SphereVar -- X.10-B の見出し（曲率から）。監査ずみの組。

open Finset Filter Topology

section rotation

variable {n : ℕ}

/-- 補題（軽）：斉次調和関数は C³（C² の仮定だけから） -/
theorem Harm.contDiff3 (hn : 1 ≤ n) {k : ℕ} {f : V (n + 1) → ℝ} (hk : Harm k f) : ContDiff ℝ 3 f := by
  have h := harmonic_smooth hn hk.smooth hk.harm (m := 3)
  exact_mod_cast h

/-- 補題（軽）：等長変換は内積を保つ -/
theorem ip_iso (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (u v : V (n + 1)) : ip (R u) (R v) = ip u v := R.inner_map_map u v

/-- 補題（軽）：枠の回転 -/
theorem IsFr.rot (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    IsFr (R ω) fun i => R (b i) :=
  ⟨by rw [R.norm_map, hb.unit], fun i => by rw [ip_iso, hb.orth], fun i j => by rw [ip_iso, hb.ortho]⟩

/-- 補題（軽）：座標の回転 -/
theorem ell_rot (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (b : Fin n → V (n + 1)) (y : V n) :
    ell (fun i => R (b i)) y = R (ell b y) := by
  unfold ell
  rw [map_sum]
  exact sum_congr rfl fun i _ => (R.map_smul _ _).symm

/-- 補題（中）：座標の回転 -/
theorem Phi_rot (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (ω : V (n + 1)) (b : Fin n → V (n + 1)) (y : V n) :
    Phi (R ω) (fun i => R (b i)) y = R (Phi ω b y) := by
  unfold Phi
  rw [ell_rot, map_add, R.map_smul, R.map_smul]

/-- 補題（中）：座標の微分の回転 -/
theorem P1_rot (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (ω : V (n + 1)) (b : Fin n → V (n + 1)) (c : Fin n) (y : V n) :
    P1 (R ω) (fun i => R (b i)) c y = R (P1 ω b c y) := by
  unfold P1
  rw [ell_rot, map_add, map_add, R.map_smul, R.map_smul, R.map_smul]

/-- 定理（中）：f∘R の誘導計量の成分は、回転した点での f の誘導計量の成分 -/
theorem pull_rot (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) {f : V (n + 1) → ℝ} (hf : Differentiable ℝ f) (ε : ℝ)
    {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    pull (indMetric (fun y => f (R y)) ε) ω b = pull (indMetric f ε) (R ω) fun i => R (b i) := by
  have hfR : Differentiable ℝ fun y => f (R y) := hf.comp R.toContinuousLinearEquiv.differentiable
  funext y i j
  unfold pull
  rw [pd_Phi, pd_Phi, pd_Phi, pd_Phi, Phi_rot, P1_rot, P1_rot,
    indMetric_eq hfR ε (Phi_sphere hb y) (Phi_tangent hb y i) (Phi_tangent hb y j),
    indMetric_eq hf ε (by rw [R.norm_map]; exact Phi_sphere hb y) (by rw [ip_iso]; exact Phi_tangent hb y i)
      (by rw [ip_iso]; exact Phi_tangent hb y j), ip_iso, fderiv_comp_iso, fderiv_comp_iso]

/-- 補題（重）：小さい ε で、誘導計量の曲率と体積の密度は枠によらない -/
theorem shape_frame {f : V (n + 1) → ℝ} (hf : ContDiff ℝ 3 f) : ∀ᶠ ε in 𝓝 (0 : ℝ),
    ∀ (ω : V (n + 1)) (b b' : Fin n → V (n + 1)), IsFr ω b → IsFr ω b' →
      scalFr (indMetric f ε) ω b' = scalFr (indMetric f ε) ω b
        ∧ volFr (indMetric f ε) ω b' = volFr (indMetric f ε) ω b := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have k1 := contDiff_Kone hf2
  have k3 : ContDiff ℝ 2 (Kshape f) := (contDiff_Ktwo hf2).add (contDiff_const.smul (contDiff_dfdf hf))
  have p := (jetInt_variation (n := n) (fun j hj => contDiffAt_Vdens hj) frInv_Vdens k1 k3).1
  filter_upwards [p] with t ht ω b b' hb hb'
  exact scalFr_frame (restr_shape (hf.differentiable (by norm_num)) t) (contDiff_Kcurve k1 k3 t).contDiffAt hb hb'
    (ht ω b hb)

/-- 定理（重）：形の変形の作用は回転で不変（小さい ε） -/
theorem totAct_rot (R : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) {f : V (n + 1) → ℝ} (hf : ContDiff ℝ 3 f) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), totAct n (indMetric (fun y => f (R y)) ε) = totAct n (indMetric f ε) := by
  filter_upwards [shape_frame hf] with ε h
  have h1 : totAct n (indMetric (fun y => f (R y)) ε)
      = sint fun ω => (fun z => (scalFr (indMetric f ε) z (frameAt z) - ((n : ℝ) - 1) * ((n : ℝ) - 2))
        * volFr (indMetric f ε) z (frameAt z)) (R ω) := by
    refine sint_congr fun ω hω => ?_
    have hb := isFr_frameAt (n := n) hω
    have hRω : ‖R ω‖ = 1 := by rw [R.norm_map, hω]
    obtain ⟨a1, a2⟩ := h (R ω) _ _ (isFr_frameAt hRω) (hb.rot R)
    have a3 := pull_rot R (hf.differentiable (by norm_num)) ε hb
    have a4 : scalFr (indMetric (fun y => f (R y)) ε) ω (frameAt ω)
        = scalFr (indMetric f ε) (R ω) fun i => R (frameAt ω i) := by
      unfold scalFr
      rw [a3]
    have a5 : volFr (indMetric (fun y => f (R y)) ε) ω (frameAt ω)
        = volFr (indMetric f ε) (R ω) fun i => R (frameAt ω i) := by
      unfold volFr
      rw [a3]
    rw [a4, a5, a1, a2]
  rw [h1]
  exact sint_rot R fun z => (scalFr (indMetric f ε) z (frameAt z) - ((n : ℝ) - 1) * ((n : ℝ) - 2))
    * volFr (indMetric f ε) z (frameAt z)

/-- 補題（軽）：第二変分の値は一つ -/
theorem SecondVar.unique {F F' : ℝ → ℝ} {c c' : ℝ} (h : SecondVar F c) (h' : SecondVar F' c') (e : F =ᶠ[𝓝 0] F') :
    c = c' := h.2.unique (h'.congr e).2

/-- 丸い球面の R と √det g -/
theorem round_scal {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    scalFr (fun _ u v => ip u v) ω b = (n : ℝ) * ((n : ℝ) - 1) ∧ volFr (fun _ u v => ip u v) ω b = 1 := by
  have hR : Restr (fun _ u v => ip u v) (fun _ : V (n + 1) => ipB (n + 1)) := fun _ u v _ _ _ => (ipB_apply u v).symm
  have hj := jet_round hb
  obtain ⟨h1, h2⟩ := scalFr_eq hR contDiffAt_const hb (by rw [hj]; exact j0_pos)
  rw [hj] at h1 h2
  constructor
  · rw [h1]
    show jScal (mInv (kd : Fin n → Fin n → ℝ)) (fun _ _ _ => 0) H0 = _
    rw [mInv_kd, jScal_round]
  · rw [h2]
    show Real.sqrt (mDet (kd : Fin n → Fin n → ℝ)) = 1
    rw [mDet_kd, Real.sqrt_one]

end rotation

section symmetry

variable {n : ℕ}

/-- 対称でトレースのない行列（定義） -/
def ST {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop := A.transpose = A ∧ A.trace = 0

/-- 第二変分の双線形形式 2(n−1)(n−2)(n+2)∫⟨x,Ax⟩⟨x,A′x⟩（定義。作用の第二変分であることは `shapeB_second`） -/
noncomputable def shapeB (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ :=
  (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) + 2)) • hessB (n + 1)

/-- 補題（軽）：対称 -/
theorem shapeB_symm (A A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : shapeB n A A' = shapeB n A' A := by
  show _ * hessB (n + 1) A A' = _ * hessB (n + 1) A' A
  rw [hessB_apply, hessB_apply]
  congr 1
  exact sint_congr fun x _ => mul_comm _ _

/-- 定理（重）：`shapeB` の対角は、楕円体の変形 f = ⟨ω,Aω⟩ の作用の第二変分 -/
theorem shapeB_second (hn : 3 ≤ n) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : ST A) :
    SecondVar (fun ε => totAct n (indMetric (quad A) ε)) (shapeB n A A) := by
  have hk := harm_quad hA.2
  have h := (shape_second_variation hn hk (hk.contDiff3 (by omega))).1
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  show _ = 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) + 2) * hessB (n + 1) A A
  rw [hessB_apply]
  have h2 : (sint fun x => quad A x ^ 2) = sint fun x => quad A x * quad A x := sint_congr fun x _ => pow_two _
  rw [h2]
  push_cast
  ring

/-- 補題（軽）：対称でトレースのない行列の共役 -/
theorem ST.conj {N : ℕ} {R A : Matrix (Fin N) (Fin N) ℝ} (hR : R * R.transpose = 1) (hA : ST A) :
    ST (R * A * R.transpose) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hR, Matrix.mul_one, hA.2]

/-- 補題（軽）：和 -/
theorem ST.add {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (hA : ST A) (hB : ST B) : ST (A + B) :=
  ⟨by rw [Matrix.transpose_add, hA.1, hB.1], by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩

/-- 定理（重）：作用の回転不変性から、第二変分の双線形形式は SO(N)（O(N)）で不変。
    ∫ の値の計算は使わず、作用の不変性・第二変分の一意性・極化だけから出す。 -/
theorem shapeB_invariant (hn : 3 ≤ n) {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hR : R * R.transpose = 1)
    {A A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : ST A) (hA' : ST A') :
    shapeB n (R * A * R.transpose) (R * A' * R.transpose) = shapeB n A A' := by
  have hR' : R.transpose.transpose * R.transpose = 1 := by rw [Matrix.transpose_transpose, hR]
  have hq : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, quad (R * M * R.transpose) = fun x => quad M (isoMat hR' x) := by
    intro M
    funext x
    have := quad_matMul M R.transpose x
    rw [Matrix.transpose_transpose] at this
    exact this.symm
  have hd : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ST M →
      shapeB n (R * M * R.transpose) (R * M * R.transpose) = shapeB n M M := by
    intro M hM
    refine (shapeB_second hn (hM.conj hR)).unique (shapeB_second hn hM) ?_
    have h := totAct_rot (isoMat hR') (contDiff_quad M (m := 3))
    filter_upwards [h] with ε hε
    rw [hq M]
    exact hε
  have h1 := hd (A + A') (hA.add hA')
  have h2 := hd A hA
  have h3 := hd A' hA'
  have e1 : R * (A + A') * R.transpose = R * A * R.transpose + R * A' * R.transpose := by
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [e1] at h1
  simp only [map_add, LinearMap.add_apply] at h1
  have s1 := shapeB_symm (R * A * R.transpose) (R * A' * R.transpose)
  have s2 := shapeB_symm A A'
  linarith

end symmetry

/-- X.10-B の見出し（組立て定理、すべての n ≥ 3）。R は座標の計量の成分の偏微分から作ったスカラー曲率。
    (1) 丸い球面で R = n(n−1)、√det g = 1。(2) 共形な計量 w^{4/(n−2)}g₀ の R の式と ∫R√g = `yamNum n w`。
    (3) 丸い球面は、任意の対称な C² の変分について ∫(R − 2Λ)√g、2Λ = (n−1)(n−2) の停留点。
    (4) 法線の方向の変形の誘導計量は (1+εf)²g₀ + ε²df⊗df で、一次では共形な変化 2f g₀。座標の成分は埋め込みの偏微分の内積、
        R と √det g は座標の選び方によらない。
    (5) 第二変分は、誘導計量でも共形な曲線 (1+εf)²g₀ でも 2(n−1)(n−2)(k−1)(k+n)∫f²（k ≥ 0）、
        (k−1)(k+n) = λ_k − n。体積で規格化した全スカラー曲率でも k ≥ 1 で係数は同じ。
    (6) 係数は k = 0 で −n、k = 1 で 0、k = 2 で n + 2。(7) 楕円体 f = ⟨ω,Aω⟩ では c·tr(A²)。
    (8) どの k にも ∫f² > 0 の例がある。 -/
theorem x10b_curvature_headline (n : ℕ) (hn : 3 ≤ n) :
    -- (1) 丸い球面
    (∀ (ω : V (n + 1)) (b : Fin n → V (n + 1)), IsFr ω b →
      scalFr (fun _ u v => ip u v) ω b = (n : ℝ) * ((n : ℝ) - 1) ∧ volFr (fun _ u v => ip u v) ω b = 1)
    -- (2) 共形な計量のスカラー曲率と ∫R√g
    ∧ (∀ w : V (n + 1) → ℝ, ContDiff ℝ 2 w → (∀ x : V (n + 1), ‖x‖ = 1 → 0 < w x) →
      (∀ (ω : V (n + 1)) (b : Fin n → V (n + 1)), IsFr ω b →
        scalFr (confW n w) ω b
          = w ω ^ (-(((n : ℝ) + 2) / ((n : ℝ) - 2))) * (-(ya n) * sphLap w ω + (n : ℝ) * ((n : ℝ) - 1) * w ω)
        ∧ volFr (confW n w) ω b = w ω ^ yp n)
      ∧ totScal n (confW n w) = yamNum n w ∧ totVol n (confW n w) = yamVol n w ∧ totAct n (confW n w) = ehLam n w)
    -- (3) 停留性
    ∧ (∀ K : V (n + 1) → BF (n + 1), SymB K → ContDiff ℝ 2 K →
      HasDerivAt (fun t : ℝ => totAct n fun x u v => ip u v + t * K x u v) 0 0)
    -- (4) 誘導計量
    ∧ (∀ (k : ℕ) (f : V (n + 1) → ℝ), Harm k f →
      (∀ ω u v : V (n + 1), ‖ω‖ = 1 → ip ω u = 0 → ip ω v = 0 →
        (∀ ε, indMetric f ε ω u v = (1 + ε * f ω) ^ 2 * ip u v + ε ^ 2 * (fderiv ℝ f ω u * fderiv ℝ f ω v))
        ∧ HasDerivAt (fun ε => indMetric f ε ω u v) (2 * f ω * ip u v) 0)
      ∧ (∀ (ε : ℝ) (ω : V (n + 1)) (b : Fin n → V (n + 1)) (y : V n) (i j : Fin n),
        pull (indMetric f ε) ω b y i j
          = ip (pd i (fun z => radMap f ε (Phi ω b z)) y) (pd j (fun z => radMap f ε (Phi ω b z)) y))
      ∧ ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (ω : V (n + 1)) (b b' : Fin n → V (n + 1)), IsFr ω b → IsFr ω b' →
        scalFr (indMetric f ε) ω b' = scalFr (indMetric f ε) ω b
          ∧ volFr (indMetric f ε) ω b' = volFr (indMetric f ε) ω b)
    -- (5) 第二変分
    ∧ (∀ (k : ℕ) (f : V (n + 1) → ℝ), Harm k f →
      SecondVar (fun ε => totAct n (indMetric f ε))
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2))
      ∧ SecondVar (fun ε => totAct n (confU fun x => 1 + ε * f x))
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2))
      ∧ (1 ≤ k → SecondVar
        (fun ε => totScal n (indMetric f ε) * totVol n (indMetric f ε) ^ (-(((n : ℝ) - 2) / n)))
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * vol (n + 1) ^ (-(((n : ℝ) - 2) / n))
          * ((((k : ℝ) - 1) * ((k : ℝ) + n)) * sint fun x => f x ^ 2))))
    ∧ (∀ k : ℕ, ((k : ℝ) - 1) * ((k : ℝ) + n) = (k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n)
    -- (6) k = 0, 1, 2
    ∧ ((((0 : ℕ) : ℝ) - 1) * (((0 : ℕ) : ℝ) + n) = -n ∧ (((1 : ℕ) : ℝ) - 1) * (((1 : ℕ) : ℝ) + n) = 0
      ∧ (((2 : ℕ) : ℝ) - 1) * (((2 : ℕ) : ℝ) + n) = n + 2)
    -- (7) 楕円体
    ∧ (∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ST A →
      SecondVar (fun ε => totAct n (indMetric (quad A) ε))
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n : ℝ) + 2)
          * (2 * vol (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (A * A).trace))))
    -- (8) 空虚でない
    ∧ (∀ k : ℕ, ∃ f : V (n + 1) → ℝ, Harm k f ∧ 0 < sint fun x => f x ^ 2) := by
  have c3 : ∀ {k : ℕ} {f : V (n + 1) → ℝ}, Harm k f → ContDiff ℝ 3 f := fun hk => hk.contDiff3 (by omega)
  refine ⟨fun ω b hb => round_scal hb, ?_, fun K hs hK => round_critical hs hK, ?_, ?_, fun k => by ring,
    ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring⟩, ?_, ?_⟩
  · intro w hw hpos
    refine ⟨fun ω b hb => ?_, total_scal_confW hn hw hpos⟩
    have h := scal_confW hn hb.unit hw.contDiffAt hpos hb
    exact ⟨h.1, h.2.1⟩
  · intro k f hk
    have hd := hk.smooth.differentiable (by norm_num)
    exact ⟨fun ω u v hω hu hv => ⟨fun ε => indMetric_eq hd ε hω hu hv, hasDerivAt_indMetric hd hω hu hv⟩,
      fun ε ω b y i j => pull_indMetric hd ε ω b y i j, shape_frame (c3 hk)⟩
  · intro k f hk
    have h := shape_second_variation hn hk (c3 hk)
    exact ⟨h.1, h.2, fun hk1 => shape_second_variation_normalized hn hk1 hk (c3 hk)⟩
  · intro A hA
    have hk := harm_quad hA.2
    have h := (shape_second_variation hn hk (c3 hk)).1
    refine ⟨h.1, h.2.congr_deriv ?_⟩
    rw [sint_quad_sq' hA.1 hA.2]
    push_cast
    ring
  · exact (x10b_headline n hn).2.2.2.2.2.2.2.2.2

/-- X.10-B の S⁹ の部分（組立て定理、曲率の形）。2 次の斉次調和関数の空間は 54 次元で、どの元 f でも、誘導計量の作用
    ∫(R − 56)√g の第二変分は 112·11·∫f²。その理由は SO(10) の対称性：作用は回転で不変で、第二変分を極化した
    双線形形式 B は SO(10) で不変、ゆえに B(A,A) = c·tr(A²)。 -/
theorem x10b_curvature_S9 :
    Module.finrank ℝ ↥(harm2 10) = 54
    ∧ (∀ f ∈ harm2 10,
      SecondVar (fun ε => totAct 9 (indMetric f ε)) (112 * (11 * sint fun x => f x ^ 2))
      ∧ ∀ R : V 10 ≃ₗᵢ[ℝ] V 10,
        ∀ᶠ ε in 𝓝 (0 : ℝ), totAct 9 (indMetric (fun y => f (R y)) ε) = totAct 9 (indMetric f ε))
    ∧ ∃ B : Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] ℝ,
      (∀ A : Matrix (Fin 10) (Fin 10) ℝ, ST A → SecondVar (fun ε => totAct 9 (indMetric (quad A) ε)) (B A A))
      ∧ (∀ A A' : Matrix (Fin 10) (Fin 10) ℝ, B A A' = B A' A)
      ∧ (∀ R : Matrix (Fin 10) (Fin 10) ℝ, R * R.transpose = 1 → ∀ A A' : Matrix (Fin 10) (Fin 10) ℝ, ST A → ST A' →
        B (R * A * R.transpose) (R * A' * R.transpose) = B A A')
      ∧ ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix (Fin 10) (Fin 10) ℝ, ST A → B A A = c * (A * A).trace := by
  refine ⟨finrank_harm2_ten, ?_, shapeB 9, fun A hA => shapeB_second (n := 9) (by norm_num) hA,
    fun A A' => shapeB_symm (n := 9) A A',
    fun R hR A A' hA hA' => shapeB_invariant (n := 9) (by norm_num) hR hA hA', ?_⟩
  · intro f hf
    have hk : Harm 2 f := (mem_harm2 f).mp hf
    have h3 : ContDiff ℝ 3 f := Harm.contDiff3 (n := 9) (by norm_num) hk
    refine ⟨?_, fun R => totAct_rot (n := 9) R h3⟩
    have h := (shape_second_variation (n := 9) (by norm_num) hk h3).1
    refine ⟨h.1, h.2.congr_deriv ?_⟩
    norm_num
  · -- 対称性だけから c·tr(A²)、定数の符号は積分の値から
    obtain ⟨c, hc⟩ := so_invariant_form (N := 10) (by norm_num) (shapeB 9) (fun R hR _ A A' h1 h2 h3 h4 =>
      shapeB_invariant (n := 9) (by norm_num) hR ⟨h1, h2⟩ ⟨h3, h4⟩)
    refine ⟨c, ?_, fun A hA => hc A hA.1 hA.2⟩
    let d : Fin 10 → ℝ := fun i => (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)
    let D : Matrix (Fin 10) (Fin 10) ℝ := Matrix.diagonal d
    have hD1 : D.transpose = D := Matrix.diagonal_transpose d
    have hD2 : D.trace = 0 := by
      have h : D.trace = ∑ i, d i := Matrix.trace_diagonal d
      rw [h]
      show ∑ i : Fin 10, ((if i = 0 then (1 : ℝ) else 0) - (if i = 1 then 1 else 0)) = 0
      rw [sum_sub_distrib, sum_ite_eq' univ (0 : Fin 10), sum_ite_eq' univ (1 : Fin 10), if_pos (mem_univ _),
        if_pos (mem_univ _), sub_self]
    have hD3 : (D * D).trace = 2 := by
      have h0 : D * D = Matrix.diagonal fun i => d i * d i := Matrix.diagonal_mul_diagonal d d
      have h : (D * D).trace = ∑ i, d i * d i := by rw [h0]; exact Matrix.trace_diagonal _
      have h2 : ∀ i : Fin 10, d i * d i = (if i = 0 then (1 : ℝ) else 0) + (if i = 1 then 1 else 0) := by
        intro i
        show ((if i = 0 then (1 : ℝ) else 0) - (if i = 1 then 1 else 0))
          * ((if i = 0 then (1 : ℝ) else 0) - (if i = 1 then 1 else 0)) = _
        have h01 : (0 : Fin 10) ≠ 1 := by decide
        by_cases a : i = 0
        · subst a
          simp [h01]
        · by_cases b : i = 1
          · subst b
            simp
          · simp [a, b]
      rw [h, sum_congr rfl fun i _ => h2 i, sum_add_distrib, sum_ite_eq' univ (0 : Fin 10),
        sum_ite_eq' univ (1 : Fin 10), if_pos (mem_univ _), if_pos (mem_univ _)]
      norm_num
    have h1 := hc D hD1 hD2
    have h2 : shapeB 9 D D = 2 * ((9 : ℕ) - 1 : ℝ) * ((9 : ℕ) - 2 : ℝ) * ((9 : ℕ) + 2 : ℝ)
        * sint fun x : V 10 => quad D x ^ 2 := by
      show _ * hessB 10 D D = _
      rw [hessB_apply]
      congr 1
      exact sint_congr fun x _ => (pow_two _).symm
    have h3 := sint_quad_sq' (n := 9) hD1 hD2
    rw [hD3] at h1 h3
    have hV : 0 < vol 10 := vol_pos (by norm_num)
    have h4 : 0 < sint fun x : V 10 => quad D x ^ 2 := by
      rw [h3]
      show 0 < 2 * vol 10 / (((9 : ℕ) + 1 : ℝ) * ((9 : ℕ) + 3 : ℝ)) * 2
      positivity
    have h5 : 0 < shapeB 9 D D := by
      rw [h2]
      have : (0 : ℝ) < 2 * ((9 : ℕ) - 1 : ℝ) * ((9 : ℕ) - 2 : ℝ) * ((9 : ℕ) + 2 : ℝ) := by norm_num
      exact mul_pos this h4
    linarith

end CFT.SphereVar
