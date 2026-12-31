/-
  XV.13 の部品（B）：W も動かしたときの拘束の代数（`ShiftRep` の表現 ⊗ W の自由場）。

  T₊[ξ] に μ∫ξ′δ/δφ₊ を足し（μ = α/2）、W のストレステンソル t₊[ξ] を加える。U は :W⁰:, :W²:, :W⁴: に係数
  C₀, C₁, C₂（ρ と X の関数）をかけたもの。E の上では ρ(y) は値 hh(y)/2 をもつので、U の ρ への依存は、その値を入れて決まる。
  E の f による微分（φ₊ の 1 次式 × E）の上の U は、U E の f による微分とする（`UTE`）。
  W の側には、自由場の次の性質だけを使う（`Wick`）：t± とのポアソンでない交換子（縮約の係数 β）、余分な項 z、微分 :W²ᵏ:′ = j₊ + j₋。
  * C が重みの式 ½∂ρC + μ∂_X C + β(縮約) = C をみたせば、g¹ の交換子は閉じる（`gp`・`gm`・`gpm`）。
  * 重力の側の余分な項は −2sμ∫ηξ‴（`ttq`）。z = 2sμ なら W の分と消し合う（`central_cancels`）。
  * − の向きは `gmm`・`central_minus`、g⁰ の [T₊, T₋] = 0 は `tpmq`。`UTE` の定義は、W がないとき本物の積に一致する（`ute_eq`）。
  範囲：`Wick` の性質は仮定であり、Fock 空間からの構成（0 でない実例）はまだない（w = 0 は自明にみたす）。行列要素（λ, v）ごとの式。
  試験関数の種類 𝒯 は選べる（`TS`・`TP`）。
  U どうしの積（g²）は扱わない（W どうしの縮約は対数で、可換であることは手計算）。
-/
import CFT.Quantum.ShiftRep

set_option maxHeartbeats 1000000

namespace CFT.ShiftMatter

open Filter Topology MeasureTheory Set CFT.ShiftRep

attribute [local irreducible] E Sh hh

/-- 区間の上のパラメータつき積分の微分 -/
theorem par2 {P P1 : ℝ → ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hP : ∀ e ∈ Metric.ball (0 : ℝ) r, ContinuousOn (P e) (Icc 0 1))
    (hd : ∀ e ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun e => P e y) (P1 e y) e)
    (hc : ContinuousOn (fun q : ℝ × ℝ => P1 q.1 q.2) (Metric.ball (0 : ℝ) r ×ˢ Icc (0 : ℝ) 1)) :
    HasDerivAt (fun e => ∫ y in (0 : ℝ)..1, P e y) (∫ y in (0 : ℝ)..1, P1 0 y) 0 := by
  have sub : Metric.closedBall (0 : ℝ) (r / 2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (prod_mono sub (Subset.refl (Icc (0 : ℝ) 1))))
  have uI : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := (0 : ℝ))
    (bound := fun _ => C) (F := P) (F' := P1) (ε := r / 2) (by linarith) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with e he
    rw [uI]
    exact ((hP e he).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hP 0 (Metric.mem_ball_self hr))
  · rw [uI]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact hc.comp (f := fun y : ℝ => ((0 : ℝ), y)) (by fun_prop) fun y hy => ⟨Metric.mem_ball_self hr, Ioc_subset_Icc_self hy⟩
  · refine Eventually.of_forall fun y hy e he => ?_
    rw [uI] at hy
    exact hC (e, y) ⟨Metric.ball_subset_closedBall he, Ioc_subset_Icc_self hy⟩
  · refine Eventually.of_forall fun y hy e he => ?_
    rw [uI] at hy
    exact hd e (sub (Metric.ball_subset_closedBall he)) y (Ioc_subset_Icc_self hy)

/-- ρ, X の関数 C を y ごとの値にそって微分する -/
theorem par3 {ι : Type} [Fintype ι] {C : ι → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω)
    {n R X r d : ℝ → ℂ} {w : ι → ℝ → ℂ} (hn : Continuous n) (hR : Continuous R) (hX : Continuous X) (hr : Continuous r) (hd : Continuous d)
    (hw : ∀ i, Continuous (w i)) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (R y, X y) ∈ Ω) :
    HasDerivAt (fun e : ℝ => ∫ y in (0 : ℝ)..1, n y * ∑ i, C i (R y + e * r y, X y + e * d y) * w i y)
      (∫ y in (0 : ℝ)..1, n y * ∑ i, (r y * fderiv ℂ (C i) (R y, X y) (1, 0) + d y * fderiv ℂ (C i) (R y, X y) (0, 1)) * w i y) 0 := by
  have cm : Continuous fun q : ℝ × ℝ => (R q.2 + (q.1 : ℂ) * r q.2, X q.2 + (q.1 : ℂ) * d q.2) := by fun_prop
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hΩ.preimage cm) (by
      rintro ⟨e, y⟩ ⟨he, hy⟩
      have he' : e = 0 := he
      show (R y + (e : ℂ) * r y, X y + (e : ℂ) * d y) ∈ Ω
      rw [he']
      simpa using hm y hy)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  have mem : ∀ e ∈ Metric.ball (0 : ℝ) ε, ∀ y ∈ Icc (0 : ℝ) 1, (R y + (e : ℂ) * r y, X y + (e : ℂ) * d y) ∈ Ω :=
    fun e he y hy => huv (mk_mem_prod (hεu he) (hv hy))
  have cd : ∀ i, ContinuousOn (fun p => fderiv ℂ (C i) p) Ω := fun i => (hC i).continuousOn_fderiv_of_isOpen hΩ le_rfl
  have key := par2 (P := fun e y => n y * ∑ i, C i (R y + e * r y, X y + e * d y) * w i y)
    (P1 := fun e y => n y * ∑ i, (r y * fderiv ℂ (C i) (R y + e * r y, X y + e * d y) (1, 0)
      + d y * fderiv ℂ (C i) (R y + e * r y, X y + e * d y) (0, 1)) * w i y) hε ?_ ?_ ?_
  · have e0 : (∫ y in (0 : ℝ)..1, n y * ∑ i, (r y * fderiv ℂ (C i) (R y + ((0 : ℝ) : ℂ) * r y, X y + ((0 : ℝ) : ℂ) * d y) (1, 0)
        + d y * fderiv ℂ (C i) (R y + ((0 : ℝ) : ℂ) * r y, X y + ((0 : ℝ) : ℂ) * d y) (0, 1)) * w i y)
        = ∫ y in (0 : ℝ)..1, n y * ∑ i, (r y * fderiv ℂ (C i) (R y, X y) (1, 0) + d y * fderiv ℂ (C i) (R y, X y) (0, 1)) * w i y :=
      intervalIntegral.integral_congr fun y _ => by
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [← e0]
    exact key
  · intro e he
    refine hn.continuousOn.mul (continuousOn_finset_sum _ fun i _ => ContinuousOn.mul ?_ (hw i).continuousOn)
    exact (hC i).continuousOn.comp (by fun_prop) fun y hy => mem e he y hy
  · intro e he y hy
    refine HasDerivAt.const_mul (n y) (HasDerivAt.sum fun i _ => HasDerivAt.mul_const ?_ (w i y))
    have hp := mem e he y hy
    have l1 : ∀ a b : ℂ, HasDerivAt (fun e : ℝ => a + (e : ℂ) * b) b e := fun a b => by
      have := ((hasDerivAt_id e).ofReal_comp.mul_const b).const_add a
      simpa using this
    have hF := (((hC i).differentiableOn le_rfl).differentiableAt (hΩ.mem_nhds hp)).hasFDerivAt.restrictScalars ℝ
    have := hF.comp_hasDerivAt e ((l1 (R y) (r y)).prod (l1 (X y) (d y)))
    refine this.congr_deriv ?_
    show fderiv ℂ (C i) (R y + (e : ℂ) * r y, X y + (e : ℂ) * d y) (r y, d y) = _
    rw [show ((r y, d y) : ℂ × ℂ) = r y • ((1 : ℂ), (0 : ℂ)) + d y • ((0 : ℂ), (1 : ℂ)) by simp, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
  · refine ContinuousOn.mul (by fun_prop) (continuousOn_finset_sum _ fun i _ => ContinuousOn.mul ?_ ((hw i).comp continuous_snd).continuousOn)
    have c0 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℂ (C i) (R q.2 + (q.1 : ℂ) * r q.2, X q.2 + (q.1 : ℂ) * d q.2)) (Metric.ball (0 : ℝ) ε ×ˢ Icc (0 : ℝ) 1) :=
      (cd i).comp cm.continuousOn fun q hq => mem q.1 hq.1 q.2 hq.2
    exact (ContinuousOn.mul (by fun_prop) (c0.clm_apply continuousOn_const)).add (ContinuousOn.mul (by fun_prop) (c0.clm_apply continuousOn_const))

/-- U[η]E の行列要素（定義）。w i は :W^{2i}: の行列要素 -/
noncomputable def UE (κ : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (w : Fin 3 → ℝ → ℂ) (η f g : ℝ → ℂ) (φ : Cf) : ℂ :=
  (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2, φ.1 y + φ.2 y) * w i y) * E f g φ

/-- 重力の側の T₊[ξ]（μ の項を含む。定義） -/
noncomputable def Tq (s μ : ℂ) (ξ ξ1 ξ2 : ℝ → ℂ) (G : Cf → ℂ) (φ : Cf) : ℂ :=
  deriv (fun e : ℝ => G (fun x => φ.1 x + e * (ξ x * deriv φ.1 x + μ * ξ1 x), φ.2)) 0 - s * (∫ x in (0 : ℝ)..1, ξ2 x * φ.1 x) * G φ

/-- T₊[ξ]E（部分積分した形。定義） -/
noncomputable def TEq (s μ : ℂ) (f f1 g ξ ξ1 ξ2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  (-(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * φ.1 x) + μ * ∫ x in (0 : ℝ)..1, f x * ξ1 x) * E f g φ

/-- U[η]T₊[ξ]E（定義）。φ₊ の 1 次式 × E は、E の f による微分とみる（`TEq_family`） -/
noncomputable def UTE (κ s μ : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (w : Fin 3 → ℝ → ℂ) (η f f1 g ξ ξ1 ξ2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  -deriv (fun e : ℝ => UE κ C w η (fun x => f x + e * (f1 x * ξ x + f x * ξ1 x + s * ξ2 x)) g φ) 0
    + μ * (∫ x in (0 : ℝ)..1, f x * ξ1 x) * UE κ C w η f g φ

theorem E_fam {f k g a : ℝ → ℂ} (hf : Continuous f) (hk : Continuous k) (ha : Continuous a) (b : ℝ → ℂ) :
    HasDerivAt (fun e : ℝ => E (fun x => f x + e * k x) g (a, b)) ((∫ x in (0 : ℝ)..1, k x * a x) * E f g (a, b)) 0 := by
  have h := E_line (f := a) (g := b) (a := f) (b := g) (d := k) ha hf hk
  have sw : ∀ p q u v : ℝ → ℂ, E p q (u, v) = E u v (p, q) := fun p q u v => by
    unfold E
    congr 2 <;> exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [sw f g a b, show (fun e : ℝ => E (fun x => f x + e * k x) g (a, b)) = fun e : ℝ => E a b (fun x => f x + e * k x, g) from funext fun e => sw _ _ _ _]
  have c : ∫ x in (0 : ℝ)..1, k x * a x = ∫ x in (0 : ℝ)..1, a x * k x := intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [c]
  exact h

section main

variable {f f1 f2 g g1 g2 ξ ξ1 ξ2 ξ3 η η1 η2 η3 a a1 a2 b b1 b2 : ℝ → ℂ}

/-- T₊E は、E の f による微分で書ける -/
theorem TEq_family (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (ha : Continuous a) (b : ℝ → ℂ) (s μ : ℂ) :
    TEq s μ f f1 g ξ ξ1 ξ2 (a, b) = -deriv (fun e : ℝ => E (fun x => f x + e * (f1 x * ξ x + f x * ξ1 x + s * ξ2 x)) g (a, b)) 0
      + μ * (∫ x in (0 : ℝ)..1, f x * ξ1 x) * E f g (a, b) := by
  rw [(E_fam (ctn hf.d0) (k_cont hf hξ s) ha b).deriv]
  unfold TEq
  ring

theorem fd_split (hf : Continuous f) (h0 : Continuous ξ) (h1 : Continuous ξ1) (ha1 : Continuous a1) (μ : ℂ) :
    ∫ x in (0 : ℝ)..1, f x * (ξ x * a1 x + μ * ξ1 x) = (∫ x in (0 : ℝ)..1, f x * ξ x * a1 x) + μ * ∫ x in (0 : ℝ)..1, f x * ξ1 x := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- なめらかな配位の上で T₊[ξ]E は `TEq` に等しい（E の対数微分の形） -/
theorem log_part (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (ha : Sm a a1 a2) (s μ : ℂ) :
    (∫ x in (0 : ℝ)..1, f x * (ξ x * a1 x + μ * ξ1 x)) - s * (∫ x in (0 : ℝ)..1, ξ2 x * a x)
      = -(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * a x) + μ * ∫ x in (0 : ℝ)..1, f x * ξ1 x := by
  have cf := ctn hf.d0
  have cf1 := ctn hf.d1
  have c0 := ctn hξ.d0
  have c1 := ctn hξ.d1
  have c2 := ctn hξ.d2
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have p := parts (a := fun x => f x * ξ x) (a1 := fun x => f1 x * ξ x + f x * ξ1 x) (fun x => (hf.d0 x).mul (hξ.d0 x)) (by fun_prop) ha.d0 ca1
    (by simp [hξ.a0]) (by simp [hξ.b0])
  have r : ∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * a x
      = (∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x) * a x) + s * ∫ x in (0 : ℝ)..1, ξ2 x * a x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [fd_split cf c0 c1 ca1, p, r]
  ring

theorem tEq (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (ha : Sm a a1 a2) (s μ : ℂ) :
    Tq s μ ξ ξ1 ξ2 (E f g) (a, b) = TEq s μ f f1 g ξ ξ1 ξ2 (a, b) := by
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  have cd : Continuous fun x => ξ x * a1 x + μ * ξ1 x := ((ctn hξ.d0).mul (ctn ha.d1)).add (continuous_const.mul (ctn hξ.d1))
  unfold Tq TEq
  simp only [hd]
  rw [(E_line (g := g) (b := b) (ctn hf.d0) (ctn ha.d0) cd).deriv, ← log_part hf hξ ha s μ]
  ring

theorem hhc (hf : Continuous f) (hg : Continuous g) (κ : ℂ) : Continuous (hh κ f g) := ctn (hh_deriv hf hg κ)

/-- [T₊[ξ], U[η]]E の重力の側 -/
theorem gcomm (hf : Sm f f1 f2) (hg : Continuous g) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Continuous η) (ha : Sm a a1 a2) (hb : Continuous b)
    {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {w : Fin 3 → ℝ → ℂ} (hw : ∀ i, Continuous (w i))
    (κ s μ : ℂ) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω) :
    Tq s μ ξ ξ1 ξ2 (UE κ C w η f g) (a, b) - UTE κ s μ C w η f f1 g ξ ξ1 ξ2 (a, b)
      = (∫ y in (0 : ℝ)..1, η y * ∑ i, (-(κ / 2) * (f y * ξ y + s * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0)
          + (ξ y * a1 y + μ * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1)) * w i y) * E f g (a, b) := by
  have cf := ctn hf.d0
  have c0 := ctn hξ.d0
  have c1 := ctn hξ.d1
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have ck := k_cont hf hξ s
  have cR : Continuous fun y => hh κ f g y / 2 := (hhc cf hg κ).div_const 2
  have cX : Continuous fun y => a y + b y := ca.add hb
  have cd : Continuous fun x => ξ x * a1 x + μ * ξ1 x := by fun_prop
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  have cJ : Continuous fun y => -(κ / 2) * (f y * ξ y + s * ξ1 y) := by fun_prop
  have z0 : Continuous fun _ : ℝ => (0 : ℂ) := continuous_const
  -- φ₊ の方向
  have A := (par3 hΩ hC hη cR cX z0 cd hw hm).mul (E_line (g := g) (b := b) cf ca cd)
  have eA : (fun e : ℝ => UE κ C w η f g (fun x => a x + e * (ξ x * a1 x + μ * ξ1 x), b)) = fun e : ℝ =>
      (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2 + e * 0, a y + b y + e * (ξ y * a1 y + μ * ξ1 y)) * w i y)
        * E f g (fun x => a x + e * (ξ x * a1 x + μ * ξ1 x), b) := funext fun e => by
    unfold UE
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    beta_reduce
    rw [mul_zero, add_zero, show a y + b y + (e : ℂ) * (ξ y * a1 y + μ * ξ1 y) = a y + (e : ℂ) * (ξ y * a1 y + μ * ξ1 y) + b y by ring]
  -- f の方向
  have B := (par3 hΩ hC hη cR cX cJ z0 hw hm).mul (E_fam (g := g) cf ck ca b)
  have eB : (fun e : ℝ => UE κ C w η (fun x => f x + e * (f1 x * ξ x + f x * ξ1 x + s * ξ2 x)) g (a, b)) = fun e : ℝ =>
      (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2 + e * (-(κ / 2) * (f y * ξ y + s * ξ1 y)), a y + b y + e * 0) * w i y)
        * E (fun x => f x + e * (f1 x * ξ x + f x * ξ1 x + s * ξ2 x)) g (a, b) := funext fun e => by
    unfold UE
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    beta_reduce
    have h : hh κ (fun x => f x + e * (f1 x * ξ x + f x * ξ1 x + s * ξ2 x)) g y / 2 = hh κ f g y / 2 + e * (-(κ / 2) * (f y * ξ y + s * ξ1 y)) := by
      unfold hh
      rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) ((continuous_const.mul ck).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, k_prim hf hξ s y]
      ring
    rw [h, mul_zero, add_zero]
  have L := log_part hf hξ ha s μ
  have S : (∫ y in (0 : ℝ)..1, η y * ∑ i, (-(κ / 2) * (f y * ξ y + s * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0)
          + (ξ y * a1 y + μ * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1)) * w i y)
      = (∫ y in (0 : ℝ)..1, η y * ∑ i, (0 * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0)
          + (ξ y * a1 y + μ * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1)) * w i y)
        + ∫ y in (0 : ℝ)..1, η y * ∑ i, (-(κ / 2) * (f y * ξ y + s * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0)
          + 0 * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1)) * w i y := by
    have ci : ∀ {u v : ℝ → ℂ}, Continuous u → Continuous v → IntervalIntegrable (fun y => η y * ∑ i, (u y * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0)
          + v y * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1)) * w i y) volume 0 1 := fun hu hv => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine hη.continuousOn.mul (continuousOn_finset_sum _ fun i _ => ContinuousOn.mul ?_ (hw i).continuousOn)
      have q : ContinuousOn (fun y : ℝ => fderiv ℂ (C i) (hh κ f g y / 2, a y + b y)) (Icc 0 1) :=
        ((hC i).continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (cR.prod_mk cX).continuousOn hm
      exact (hu.continuousOn.mul (q.clm_apply continuousOn_const)).add (hv.continuousOn.mul (q.clm_apply continuousOn_const))
    rw [← intervalIntegral.integral_add (ci z0 cd) (ci cJ z0)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    beta_reduce
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have eU : UE κ C w η f g (a, b) = (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * w i y) * E f g (a, b) := rfl
  unfold Tq UTE
  simp only [hd]
  rw [eA, A.deriv, eB, B.deriv, eU, S]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
  linear_combination ((∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * w i y) * E f g (a, b)) * L

/-- 重力の側の [T₊[ξ], T₊[η]]：μ によって余分な項 −2sμ∫ηξ‴ が出る -/
theorem ttq (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (s μ : ℂ) :
    Tq s μ ξ ξ1 ξ2 (TEq s μ f f1 g η η1 η2) (a, b) - Tq s μ η η1 η2 (TEq s μ f f1 g ξ ξ1 ξ2) (a, b)
      = TEq s μ f f1 g (fun x => η x * ξ1 x - ξ x * η1 x) (fun x => η x * ξ2 x - ξ x * η2 x)
          (fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)) (a, b)
        - 2 * s * μ * (∫ x in (0 : ℝ)..1, η x * ξ3 x) * E f g (a, b) := by
  have cf := ctn hf.d0
  have cf1 := ctn hf.d1
  have cf2 := hf.c2
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  have key : ∀ {p p1 p2 p3 q q1 q2 q3 : ℝ → ℂ}, Tst p p1 p2 p3 → Tst q q1 q2 q3 →
      Tq s μ p p1 p2 (TEq s μ f f1 g q q1 q2) (a, b) = ((∫ x in (0 : ℝ)..1, ((f2 x * q x + 2 * f1 x * q1 x + f x * q2 x + s * q3 x) * p x
          + (f1 x * q x + f x * q1 x + s * q2 x) * p1 x) * a x) - μ * ∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * p1 x) * E f g (a, b)
        + (-(∫ x in (0 : ℝ)..1, (f1 x * p x + f x * p1 x + s * p2 x) * a x) + μ * ∫ x in (0 : ℝ)..1, f x * p1 x)
          * (-(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x) + μ * ∫ x in (0 : ℝ)..1, f x * q1 x) * E f g (a, b) := by
    intro p p1 p2 p3 q q1 q2 q3 hp hq
    have c0 := ctn hp.d0
    have c1 := ctn hp.d1
    have n0 := ctn hq.d0
    have n1 := ctn hq.d1
    have n2 := ctn hq.d2
    have n3 := hq.c3
    have cd : Continuous fun x => p x * a1 x + μ * p1 x := by fun_prop
    have ck := k_cont hf hq s
    have L := log_part hf hp ha s μ
    have e1 : (fun e : ℝ => TEq s μ f f1 g q q1 q2 (fun x => a x + e * (p x * a1 x + μ * p1 x), b)) = fun e : ℝ =>
        ((-(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x) + μ * ∫ x in (0 : ℝ)..1, f x * q1 x)
          + e * -(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * (p x * a1 x + μ * p1 x)))
          * E f g (fun x => a x + e * (p x * a1 x + μ * p1 x), b) := funext fun e => by
      unfold TEq
      beta_reduce
      rw [lin_line ck ca cd e]
      ring
    have D := (aff_deriv (-(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x) + μ * ∫ x in (0 : ℝ)..1, f x * q1 x)
      (-(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * (p x * a1 x + μ * p1 x)))).mul (E_line (g := g) (b := b) cf ca cd)
    have P := parts (a := fun x => (f1 x * q x + f x * q1 x + s * q2 x) * p x)
      (a1 := fun x => (f2 x * q x + 2 * f1 x * q1 x + f x * q2 x + s * q3 x) * p x + (f1 x * q x + f x * q1 x + s * q2 x) * p1 x)
      (fun x => by
        have := ((((hf.d1 x).mul (hq.d0 x)).add ((hf.d0 x).mul (hq.d1 x))).add ((hq.d2 x).const_mul s)).mul (hp.d0 x)
        refine this.congr_deriv ?_
        ring) (by fun_prop) ha.d0 ca1 (by simp [hp.a0]) (by simp [hp.b0])
    have Q := fd_split (f := fun x => f1 x * q x + f x * q1 x + s * q2 x) (a1 := a1) ck c0 c1 ca1 μ
    unfold Tq
    simp only [hd]
    rw [e1, D.deriv, Q, P]
    unfold TEq
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    linear_combination ((-(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x) + μ * ∫ x in (0 : ℝ)..1, f x * q1 x) * E f g (a, b)) * L
  have x0 := ctn hξ.d0
  have x1 := ctn hξ.d1
  have x2 := ctn hξ.d2
  have x3 := hξ.c3
  have n0 := ctn hη.d0
  have n1 := ctn hη.d1
  have n2 := ctn hη.d2
  have n3 := hη.c3
  have ii : ∀ {q : ℝ → ℂ}, Continuous q → IntervalIntegrable q volume 0 1 := fun h => h.intervalIntegrable _ _
  rw [key hξ hη, key hη hξ]
  unfold TEq
  have S : -(∫ x in (0 : ℝ)..1, (f1 x * (η x * ξ1 x - ξ x * η1 x) + f x * (η x * ξ2 x - ξ x * η2 x)
        + s * (η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x))) * a x)
      = (∫ x in (0 : ℝ)..1, ((f2 x * η x + 2 * f1 x * η1 x + f x * η2 x + s * η3 x) * ξ x + (f1 x * η x + f x * η1 x + s * η2 x) * ξ1 x) * a x)
        - ∫ x in (0 : ℝ)..1, ((f2 x * ξ x + 2 * f1 x * ξ1 x + f x * ξ2 x + s * ξ3 x) * η x + (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * η1 x) * a x := by
    rw [← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- μ の項：全微分を除くと −2s∫ηξ‴
  have R : (∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * η1 x) - (∫ x in (0 : ℝ)..1, (f1 x * η x + f x * η1 x + s * η2 x) * ξ1 x)
      = (∫ x in (0 : ℝ)..1, f x * (η x * ξ2 x - ξ x * η2 x)) - 2 * s * ∫ x in (0 : ℝ)..1, η x * ξ3 x := by
    have F : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => f x * (ξ x * η1 x - η x * ξ1 x) + s * (2 * (η x * ξ2 x) - ξ1 x * η1 x))
        ((f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * η1 x - (f1 x * η x + f x * η1 x + s * η2 x) * ξ1 x
          - (f x * (η x * ξ2 x - ξ x * η2 x) - 2 * s * (η x * ξ3 x))) x := fun x _ => by
      have u := ((hf.d0 x).mul (((hξ.d0 x).mul (hη.d1 x)).sub ((hη.d0 x).mul (hξ.d1 x)))).add
        (((((hη.d0 x).mul (hξ.d2 x)).const_mul 2).sub ((hξ.d1 x).mul (hη.d1 x))).const_mul s)
      refine u.congr_deriv ?_
      ring
    have I := intervalIntegral.integral_eq_sub_of_hasDerivAt F (ii (by fun_prop))
    rw [hξ.a0, hξ.b0, hη.a0, hη.b0, hξ.a1, hξ.b1] at I
    rw [intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul] at I
    linear_combination I
  beta_reduce
  rw [S]
  linear_combination μ * E f g (a, b) * R

/-- 試験関数の種類の例：C^∞ で、台が (0, 1) の中にあるもの -/
structure TS (ξ ξ1 ξ2 ξ3 : ℝ → ℂ) extends Tst ξ ξ1 ξ2 ξ3 : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n ξ
  supp : tsupport ξ ⊆ Ioo 0 1

/-- 試験関数の種類の例：三角多項式 Σ cₙe^{2πinx} で、x = 0 で 1 階微分まで 0 のもの。W のモードの有限和だけで済む -/
structure TP (ξ ξ1 ξ2 ξ3 : ℝ → ℂ) extends Tst ξ ξ1 ξ2 ξ3 : Prop where
  trig : ∃ c : ℤ →₀ ℂ, ∀ x : ℝ, ξ x = c.sum fun n t => t * Complex.exp (2 * Real.pi * Complex.I * n * x)

/-- W の自由場について使う性質。Λ と V は、左と右の状態の空間。𝒯 は試験関数の種類。w i は :W^{2i}: の行列要素、β は縮約の係数、z は余分な項の係数 -/
structure Wick (𝒯 : (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → Prop) (V Λ : Type) (β z : ℂ) where
  tst : ∀ {ξ ξ1 ξ2 ξ3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → Tst ξ ξ1 ξ2 ξ3
  w : Fin 3 → ℝ → Λ → V → ℂ
  jp : Fin 3 → ℝ → Λ → V → ℂ
  jm : Fin 3 → ℝ → Λ → V → ℂ
  tp : (ℝ → ℂ) → V → V
  tm : (ℝ → ℂ) → V → V
  tp' : (ℝ → ℂ) → Λ → Λ
  tm' : (ℝ → ℂ) → Λ → Λ
  w0 : ∀ y y' l v, w 0 y l v = w 0 y' l v
  deriv_w : ∀ i y l v, HasDerivAt (fun y => w i y l v) (jp i y l v + jm i y l v) y
  adj_p : ∀ ξ l v, w 0 0 (tp' ξ l) v = w 0 0 l (tp ξ v)
  adj_m : ∀ ξ l v, w 0 0 (tm' ξ l) v = w 0 0 l (tm ξ v)
  j0 : ∀ y l v, jp 0 y l v = 0 ∧ jm 0 y l v = 0
  cp1 : ∀ {ξ ξ1 ξ2 ξ3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → ∀ y ∈ Icc (0 : ℝ) 1, ∀ l v, w 1 y (tp' ξ l) v - w 1 y l (tp ξ v) = ξ y * jp 1 y l v + ξ1 y * (2 * β * w 0 y l v)
  cp2 : ∀ {ξ ξ1 ξ2 ξ3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → ∀ y ∈ Icc (0 : ℝ) 1, ∀ l v, w 2 y (tp' ξ l) v - w 2 y l (tp ξ v) = ξ y * jp 2 y l v + ξ1 y * (12 * β * w 1 y l v)
  cm1 : ∀ {ξ ξ1 ξ2 ξ3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → ∀ y ∈ Icc (0 : ℝ) 1, ∀ l v, w 1 y (tm' ξ l) v - w 1 y l (tm ξ v) = ξ y * jm 1 y l v + ξ1 y * (2 * β * w 0 y l v)
  cm2 : ∀ {ξ ξ1 ξ2 ξ3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → ∀ y ∈ Icc (0 : ℝ) 1, ∀ l v, w 2 y (tm' ξ l) v - w 2 y l (tm ξ v) = ξ y * jm 2 y l v + ξ1 y * (12 * β * w 1 y l v)
  tt : ∀ {ξ ξ1 ξ2 ξ3 η η1 η2 η3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → 𝒯 η η1 η2 η3 → ∀ l v,
    w 0 0 l (tp ξ (tp η v)) - w 0 0 l (tp η (tp ξ v))
      = w 0 0 l (tp (fun x => η x * ξ1 x - ξ x * η1 x) v) + z * (∫ x in (0 : ℝ)..1, η x * ξ3 x) * w 0 0 l v
  ttm : ∀ {ξ ξ1 ξ2 ξ3 η η1 η2 η3 : ℝ → ℂ}, 𝒯 ξ ξ1 ξ2 ξ3 → 𝒯 η η1 η2 η3 → ∀ l v,
    w 0 0 l (tm ξ (tm η v)) - w 0 0 l (tm η (tm ξ v))
      = w 0 0 l (tm (fun x => η x * ξ1 x - ξ x * η1 x) v) - z * (∫ x in (0 : ℝ)..1, η x * ξ3 x) * w 0 0 l v
  tc : ∀ ξ η l v, w 0 0 l (tp ξ (tm η v)) = w 0 0 l (tm η (tp ξ v))

/-- 重みの式（定義）：½∂ρC + μ∂_X C + β × 縮約 = C -/
def Weight (μ β : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (Ω : Set (ℂ × ℂ)) : Prop :=
  ∀ p ∈ Ω, 1 / 2 * fderiv ℂ (C 0) p (1, 0) + μ * fderiv ℂ (C 0) p (0, 1) + 2 * β * C 1 p = C 0 p ∧
    1 / 2 * fderiv ℂ (C 1) p (1, 0) + μ * fderiv ℂ (C 1) p (0, 1) + 12 * β * C 2 p = C 1 p ∧
    1 / 2 * fderiv ℂ (C 2) p (1, 0) + μ * fderiv ℂ (C 2) p (0, 1) = C 2 p

variable {𝒯 : (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → Prop} {V Λ : Type} {β z : ℂ}

theorem Wick.cw (M : Wick 𝒯 V Λ β z) (l : Λ) (v : V) (i : Fin 3) : Continuous fun y => M.w i y l v := ctn fun y => M.deriv_w i y l v

/-- [T₊[ξ] + t₊[ξ], U[η]] の行列要素（定義） -/
noncomputable def Cp (M : Wick 𝒯 V Λ β z) (κ s μ : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (f f1 g ξ ξ1 ξ2 η : ℝ → ℂ) (l : Λ) (v : V) (φ : Cf) : ℂ :=
  Tq s μ ξ ξ1 ξ2 (UE κ C (fun i y => M.w i y l v) η f g) φ - UTE κ s μ C (fun i y => M.w i y l v) η f f1 g ξ ξ1 ξ2 φ
    + (UE κ C (fun i y => M.w i y (M.tp' ξ l) v) η f g φ - UE κ C (fun i y => M.w i y l (M.tp ξ v)) η f g φ)

/-- [T₋[ξ] + t₋[ξ], U[η]] の行列要素。φ₊ と φ₋、f と g を入れかえ、κ と s の符号を変えたもの（定義） -/
noncomputable def Cm (M : Wick 𝒯 V Λ β z) (κ s μ : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (f g g1 ξ ξ1 ξ2 η : ℝ → ℂ) (l : Λ) (v : V) (φ : Cf) : ℂ :=
  Tq (-s) μ ξ ξ1 ξ2 (UE (-κ) C (fun i y => M.w i y l v) η g f) φ.swap - UTE (-κ) (-s) μ C (fun i y => M.w i y l v) η g g1 f ξ ξ1 ξ2 φ.swap
    + (UE κ C (fun i y => M.w i y (M.tm' ξ l) v) η f g φ - UE κ C (fun i y => M.w i y l (M.tm ξ v)) η f g φ)

/-- 入れかえで U は変わらない -/
theorem UE_swap (κ : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (w : Fin 3 → ℝ → ℂ) (η f g : ℝ → ℂ) (φ : Cf) : UE (-κ) C w η g f φ.swap = UE κ C w η f g φ := by
  unfold UE
  rw [show E g f φ.swap = E f g φ from congrFun (E_swap g f) φ]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  beta_reduce
  rw [hh_swap]
  show η y * ∑ i, C i (hh κ f g y / 2, φ.2 y + φ.1 y) * w i y = _
  rw [add_comm (φ.2 y)]

theorem UE_sub {C : Fin 3 → ℂ × ℂ → ℂ} {κ : ℂ} {w w' u : Fin 3 → ℝ → ℂ} {η f g a b : ℝ → ℂ}
    (h1 : ∀ i, ContinuousOn (fun y => C i (hh κ f g y / 2, a y + b y)) (Icc 0 1)) (hη : Continuous η)
    (hw : ∀ i, Continuous (w i)) (hw' : ∀ i, Continuous (w' i)) (h : ∀ i y, w i y - w' i y = u i y) :
    UE κ C w η f g (a, b) - UE κ C w' η f g (a, b) = (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * u i y) * E f g (a, b) := by
  have ii : ∀ {w : Fin 3 → ℝ → ℂ}, (∀ i, Continuous (w i)) → IntervalIntegrable (fun y => η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * w i y) volume 0 1 := fun hw => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hη.continuousOn.mul (continuousOn_finset_sum _ fun i _ => (h1 i).mul (hw i).continuousOn)
  show (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * w i y) * E f g (a, b)
    - (∫ y in (0 : ℝ)..1, η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * w' i y) * E f g (a, b) = _
  rw [← sub_mul, ← intervalIntegral.integral_sub (ii hw) (ii hw')]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  beta_reduce
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← h i y]; ring

/-- 交換子の密度（定義）：ξ′ の係数は U そのもの、残りは ξ に比例 -/
noncomputable def dens (κ : ℂ) (C : Fin 3 → ℂ × ℂ → ℂ) (p : ℂ × ℂ) (q x1 : ℂ) (w j : Fin 3 → ℂ) : ℂ :=
  ∑ i, ((κ * q / 2 * fderiv ℂ (C i) p (1, 0) + x1 * fderiv ℂ (C i) p (0, 1)) * w i + C i p * j i)

/-- [T₊[ξ] + t₊[ξ], U[η]] = ∫η(ξ′U + ξ × 密度) -/
theorem gp (M : Wick 𝒯 V Λ β z) (hf : Sm f f1 f2) (hg : Continuous g) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : Continuous η) (ha : Sm a a1 a2) (hb : Continuous b)
    {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {κ s μ : ℂ} (hs : s * κ = -1)
    (hW : Weight μ β C Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω) (l : Λ) (v : V) :
    Cp M κ s μ C f f1 g ξ ξ1 ξ2 η l v (a, b) = (∫ y in (0 : ℝ)..1, η y * (ξ1 y * (∑ i, C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
      + ξ y * dens κ C (hh κ f g y / 2, a y + b y) (-f y) (a1 y) (fun i => M.w i y l v) (fun i => M.jp i y l v))) * E f g (a, b) := by
  have cX : Continuous fun y => a y + b y := (ctn ha.d0).add hb
  have cR : Continuous fun y => hh κ f g y / 2 := (hhc (ctn hf.d0) hg κ).div_const 2
  have c1 : ∀ i, ContinuousOn (fun y => C i (hh κ f g y / 2, a y + b y)) (Icc 0 1) := fun i => (hC i).continuousOn.comp (cR.prod_mk cX).continuousOn hm
  let u : Fin 3 → ℝ → ℂ := fun i y => M.w i y (M.tp' ξ l) v - M.w i y l (M.tp ξ v)
  have u0 : ∀ y, u 0 y = 0 := fun y => by
    show M.w 0 y (M.tp' ξ l) v - M.w 0 y l (M.tp ξ v) = 0
    rw [M.w0 y 0, M.w0 y 0 l, M.adj_p, sub_self]
  have cu : ∀ i, Continuous (u i) := fun i => (M.cw _ _ i).sub (M.cw _ _ i)
  have g1 := gcomm hf hg (M.tst hξ) hη ha hb hΩ hC (fun i => M.cw l v i) κ s μ hm
  have g2 := UE_sub (κ := κ) (f := f) (g := g) (a := a) (b := b) (u := u) c1 hη (fun i => M.cw (M.tp' ξ l) v i) (fun i => M.cw l (M.tp ξ v) i) (fun i y => rfl)
  unfold Cp
  rw [g1, g2, ← add_mul]
  congr 1
  have q : ∀ i, ContinuousOn (fun y : ℝ => fderiv ℂ (C i) (hh κ f g y / 2, a y + b y)) (Icc 0 1) := fun i =>
    ((hC i).continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (cR.prod_mk cX).continuousOn hm
  have cf := ctn hf.d0
  have x0 := ctn (M.tst hξ).d0
  have x1 := ctn (M.tst hξ).d1
  have ca1 := ctn ha.d1
  rw [← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    beta_reduce
    obtain ⟨W0, W1, W2⟩ := hW _ (hm y hy)
    have e1 : u 1 y = ξ y * M.jp 1 y l v + ξ1 y * (2 * β * M.w 0 y l v) := M.cp1 hξ y hy l v
    have e2 : u 2 y = ξ y * M.jp 2 y l v + ξ1 y * (12 * β * M.w 1 y l v) := M.cp2 hξ y hy l v
    unfold dens
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, u0, e1, e2]
    have e0 := (M.j0 y l v).1
    linear_combination (η y * ξ1 y) * (M.w 0 y l v * W0 + M.w 1 y l v * W1 + M.w 2 y l v * W2)
      - η y * ξ1 y / 2 * (fderiv ℂ (C 0) (hh κ f g y / 2, a y + b y) (1, 0) * M.w 0 y l v + fderiv ℂ (C 1) (hh κ f g y / 2, a y + b y) (1, 0) * M.w 1 y l v
        + fderiv ℂ (C 2) (hh κ f g y / 2, a y + b y) (1, 0) * M.w 2 y l v) * hs
      - η y * ξ y * C 0 (hh κ f g y / 2, a y + b y) * e0
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine hη.continuousOn.mul (continuousOn_finset_sum _ fun i _ => ContinuousOn.mul ?_ (M.cw l v i).continuousOn)
    exact (ContinuousOn.mul (by fun_prop) ((q i).clm_apply continuousOn_const)).add (ContinuousOn.mul (by fun_prop) ((q i).clm_apply continuousOn_const))
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hη.continuousOn.mul (continuousOn_finset_sum _ fun i _ => (c1 i).mul (cu i).continuousOn)

/-- W の左右を入れかえたもの（余分な項の符号が変わる） -/
def Wick.flip (M : Wick 𝒯 V Λ β z) : Wick 𝒯 V Λ β (-z) where
  tst := M.tst
  w := M.w
  jp := M.jm
  jm := M.jp
  tp := M.tm
  tm := M.tp
  tp' := M.tm'
  tm' := M.tp'
  w0 := M.w0
  deriv_w := fun i y l v => by
    rw [add_comm]
    exact M.deriv_w i y l v
  adj_p := M.adj_m
  adj_m := M.adj_p
  j0 := fun y l v => (M.j0 y l v).symm
  cp1 := M.cm1
  cp2 := M.cm2
  cm1 := M.cp1
  cm2 := M.cp2
  tt := fun hξ hη l v => by
    rw [M.ttm hξ hη l v]
    ring
  ttm := fun hξ hη l v => by
    rw [M.tt hξ hη l v]
    ring
  tc := fun ξ η l v => (M.tc η ξ l v).symm

/-- [T₋[ξ] + t₋[ξ], U[η]] = ∫η(ξ′U + ξ × 密度) -/
theorem gm (M : Wick 𝒯 V Λ β z) (hf : Continuous f) (hg : Sm g g1 g2) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : Continuous η) (ha : Continuous a) (hb : Sm b b1 b2)
    {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {κ s μ : ℂ} (hs : s * κ = -1)
    (hW : Weight μ β C Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω) (l : Λ) (v : V) :
    Cm M κ s μ C f g g1 ξ ξ1 ξ2 η l v (a, b) = (∫ y in (0 : ℝ)..1, η y * (ξ1 y * (∑ i, C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
      + ξ y * dens κ C (hh κ f g y / 2, a y + b y) (g y) (b1 y) (fun i => M.w i y l v) (fun i => M.jm i y l v))) * E f g (a, b) := by
  have h := gp M.flip hg hf hξ hη hb ha hΩ hC (κ := -κ) (s := -s) (μ := μ) (by rw [neg_mul_neg, hs]) hW
    (fun y hy => by rw [hh_swap, add_comm (b y)]; exact hm y hy) l v
  have e : Cm M κ s μ C f g g1 ξ ξ1 ξ2 η l v (a, b) = Cp M.flip (-κ) (-s) μ C g g1 f ξ ξ1 ξ2 η l v (b, a) := by
    unfold Cm Cp
    rw [← UE_swap κ C (fun i y => M.w i y (M.tm' ξ l) v), ← UE_swap κ C (fun i y => M.w i y l (M.tm ξ v))]
    rfl
  rw [e, h, show E g f (b, a) = E f g (a, b) from congrFun (E_swap g f) (a, b)]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  beta_reduce
  rw [hh_swap, add_comm (b y)]
  have d : dens (-κ) C (hh κ f g y / 2, a y + b y) (-g y) (b1 y) (fun i => M.flip.w i y l v) (fun i => M.flip.jp i y l v)
      = dens κ C (hh κ f g y / 2, a y + b y) (g y) (b1 y) (fun i => M.w i y l v) (fun i => M.jm i y l v) := by
    unfold dens
    rw [neg_mul_neg]
    rfl
  rw [d]
  rfl

theorem dens_int (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {κ : ℂ} (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω)
    {q x1 n p p1 : ℝ → ℂ} (hq : Continuous q) (hx : Continuous x1) (hn : Continuous n) (hp : Continuous p) (hp1 : Continuous p1)
    {w j : Fin 3 → ℝ → ℂ} (hw : ∀ i, Continuous (w i)) (hj : ∀ i, Continuous (j i)) :
    IntervalIntegrable (fun y => n y * (p1 y * (∑ i, C i (hh κ f g y / 2, a y + b y) * w i y)
      + p y * dens κ C (hh κ f g y / 2, a y + b y) (q y) (x1 y) (fun i => w i y) (fun i => j i y))) volume 0 1 := by
  have cX : Continuous fun y => a y + b y := ha.add hb
  have cR : Continuous fun y => hh κ f g y / 2 := (hhc hf hg κ).div_const 2
  have c1 : ∀ i, ContinuousOn (fun y => C i (hh κ f g y / 2, a y + b y)) (Icc 0 1) := fun i => (hC i).continuousOn.comp (cR.prod_mk cX).continuousOn hm
  have c2 : ∀ i, ContinuousOn (fun y : ℝ => fderiv ℂ (C i) (hh κ f g y / 2, a y + b y)) (Icc 0 1) := fun i =>
    ((hC i).continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (cR.prod_mk cX).continuousOn hm
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  unfold dens
  refine hn.continuousOn.mul ((hp1.continuousOn.mul (continuousOn_finset_sum _ fun i _ => (c1 i).mul (hw i).continuousOn)).add
    (hp.continuousOn.mul (continuousOn_finset_sum _ fun i _ => ((ContinuousOn.add ?_ ?_).mul (hw i).continuousOn).add ((c1 i).mul (hj i).continuousOn))))
  · exact ContinuousOn.mul (by fun_prop) ((c2 i).clm_apply continuousOn_const)
  · exact ContinuousOn.mul (by fun_prop) ((c2 i).clm_apply continuousOn_const)

/-- g¹、同じ向き：[H₊[ξ], U[η]] + [U[ξ], H₊[η]] = U[ηξ′ − ξη′] -/
theorem gpp (M : Wick 𝒯 V Λ β z) (hj : ∀ i l v, Continuous fun y => M.jp i y l v) (hf : Sm f f1 f2) (hg : Continuous g) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : 𝒯 η η1 η2 η3)
    (ha : Sm a a1 a2) (hb : Continuous b) {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {κ s μ : ℂ}
    (hs : s * κ = -1) (hW : Weight μ β C Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω) (l : Λ) (v : V) :
    Cp M κ s μ C f f1 g ξ ξ1 ξ2 η l v (a, b) - Cp M κ s μ C f f1 g η η1 η2 ξ l v (a, b)
      = UE κ C (fun i y => M.w i y l v) (fun x => η x * ξ1 x - ξ x * η1 x) f g (a, b) := by
  have c0 := ctn (M.tst hξ).d0
  have c1 := ctn (M.tst hξ).d1
  have n0 := ctn (M.tst hη).d0
  have n1 := ctn (M.tst hη).d1
  have cf := ctn hf.d0
  rw [gp M hf hg hξ n0 ha hb hΩ hC hs hW hm l v, gp M hf hg hη c0 ha hb hΩ hC hs hW hm l v, ← sub_mul]
  rw [← intervalIntegral.integral_sub (dens_int cf hg (ctn ha.d0) hb hΩ hC hm cf.neg (ctn ha.d1) n0 c0 c1 (fun i => M.cw l v i) (fun i => hj i l v))
    (dens_int cf hg (ctn ha.d0) hb hΩ hC hm cf.neg (ctn ha.d1) c0 n0 n1 (fun i => M.cw l v i) (fun i => hj i l v))]
  unfold UE
  congr 1
  exact intervalIntegral.integral_congr fun y _ => by ring

/-- U の密度の微分は、二つの向きの密度の和 -/
theorem S_deriv (M : Wick 𝒯 V Λ β z) (hf : Continuous f) (hg : Continuous g) (ha : Sm a a1 a2) (hb : Sm b b1 b2) {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) (κ : ℂ) (l : Λ) (v : V) {y : ℝ} (hm : (hh κ f g y / 2, a y + b y) ∈ Ω) :
    HasDerivAt (fun y => ∑ i, C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
      (dens κ C (hh κ f g y / 2, a y + b y) (-f y) (a1 y) (fun i => M.w i y l v) (fun i => M.jp i y l v)
        + dens κ C (hh κ f g y / 2, a y + b y) (g y) (b1 y) (fun i => M.w i y l v) (fun i => M.jm i y l v)) y := by
  have h : ∀ i, HasDerivAt (fun y => C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
      ((κ * (g y - f y) / 2 * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0) + (a1 y + b1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1))
        * M.w i y l v + C i (hh κ f g y / 2, a y + b y) * (M.jp i y l v + M.jm i y l v)) y := fun i => by
    have hF := (((hC i).differentiableOn le_rfl).differentiableAt (hΩ.mem_nhds hm)).hasFDerivAt.restrictScalars ℝ
    have P := hF.comp_hasDerivAt y (((hh_deriv hf hg κ y).div_const 2).prod ((ha.d0 y).add (hb.d0 y)))
    refine HasDerivAt.mul (P.congr_deriv ?_) (M.deriv_w i y l v)
    show fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (κ * (g y - f y) / 2, a1 y + b1 y) = _
    rw [show ((κ * (g y - f y) / 2, a1 y + b1 y) : ℂ × ℂ) = (κ * (g y - f y) / 2) • ((1 : ℂ), (0 : ℂ)) + (a1 y + b1 y) • ((0 : ℂ), (1 : ℂ)) by simp,
      map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
  refine (HasDerivAt.sum fun i _ => h i).congr_deriv ?_
  unfold dens
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- g¹、反対の向き：[H₊[ξ], U[η]] + [H₋[η], U[ξ]] = 0。全微分になる -/
theorem gpm (M : Wick 𝒯 V Λ β z) (hjp : ∀ i l v, Continuous fun y => M.jp i y l v) (hjm : ∀ i l v, Continuous fun y => M.jm i y l v)
    (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : 𝒯 η η1 η2 η3)
    (ha : Sm a a1 a2) (hb : Sm b b1 b2) {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {κ s μ : ℂ}
    (hs : s * κ = -1) (hW : Weight μ β C Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω) (l : Λ) (v : V) :
    Cp M κ s μ C f f1 g ξ ξ1 ξ2 η l v (a, b) + Cm M κ s μ C f g g1 η η1 η2 ξ l v (a, b) = 0 := by
  have c0 := ctn (M.tst hξ).d0
  have c1 := ctn (M.tst hξ).d1
  have n0 := ctn (M.tst hη).d0
  have n1 := ctn (M.tst hη).d1
  have cf := ctn hf.d0
  have cg := ctn hg.d0
  have ca := ctn ha.d0
  have cb := ctn hb.d0
  rw [gp M hf cg hξ n0 ha cb hΩ hC hs hW hm l v, gm M cf hg hη c0 ca hb hΩ hC hs hW hm l v, ← add_mul]
  have I1 := dens_int cf cg ca cb hΩ hC hm cf.neg (ctn ha.d1) n0 c0 c1 (fun i => M.cw l v i) (fun i => hjp i l v)
  have I2 := dens_int cf cg ca cb hΩ hC hm cg (ctn hb.d1) c0 n0 n1 (fun i => M.cw l v i) (fun i => hjm i l v)
  rw [← intervalIntegral.integral_add I1 I2]
  have F : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => ξ y * η y * ∑ i, C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
      (η y * (ξ1 y * (∑ i, C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
          + ξ y * dens κ C (hh κ f g y / 2, a y + b y) (-f y) (a1 y) (fun i => M.w i y l v) (fun i => M.jp i y l v))
        + ξ y * (η1 y * (∑ i, C i (hh κ f g y / 2, a y + b y) * M.w i y l v)
          + η y * dens κ C (hh κ f g y / 2, a y + b y) (g y) (b1 y) (fun i => M.w i y l v) (fun i => M.jm i y l v))) y := fun y hy => by
    rw [uIcc_of_le zero_le_one] at hy
    refine ((((M.tst hξ).d0 y).mul ((M.tst hη).d0 y)).mul (S_deriv M cf cg ha hb hΩ hC κ l v (hm y hy))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt F (I1.add I2), (M.tst hξ).a0, (M.tst hξ).b0]
  ring

/-- (T₊[ξ] + t₊[ξ])(T₊[η] + t₊[η]) の行列要素（定義） -/
noncomputable def G0 (M : Wick 𝒯 V Λ β z) (s μ : ℂ) (f f1 g ξ ξ1 ξ2 η η1 η2 : ℝ → ℂ) (l : Λ) (v : V) (φ : Cf) : ℂ :=
  Tq s μ ξ ξ1 ξ2 (TEq s μ f f1 g η η1 η2) φ * M.w 0 0 l v + TEq s μ f f1 g ξ ξ1 ξ2 φ * M.w 0 0 l (M.tp η v)
    + TEq s μ f f1 g η η1 η2 φ * M.w 0 0 l (M.tp ξ v) + E f g φ * M.w 0 0 l (M.tp ξ (M.tp η v))

/-- g⁰：重力の余分な項と W の余分な項は、z = 2sμ のとき消し合う -/
theorem central_cancels (M : Wick 𝒯 V Λ β z) (hf : Sm f f1 f2) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : 𝒯 η η1 η2 η3) (ha : Sm a a1 a2) {s μ : ℂ} (hz : z = 2 * s * μ)
    (l : Λ) (v : V) :
    G0 M s μ f f1 g ξ ξ1 ξ2 η η1 η2 l v (a, b) - G0 M s μ f f1 g η η1 η2 ξ ξ1 ξ2 l v (a, b)
      = TEq s μ f f1 g (fun x => η x * ξ1 x - ξ x * η1 x) (fun x => η x * ξ2 x - ξ x * η2 x)
          (fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)) (a, b) * M.w 0 0 l v
        + E f g (a, b) * M.w 0 0 l (M.tp (fun x => η x * ξ1 x - ξ x * η1 x) v) := by
  unfold G0
  linear_combination M.w 0 0 l v * ttq (g := g) (b := b) hf (M.tst hξ) (M.tst hη) ha s μ + E f g (a, b) * M.tt hξ hη l v
    + (∫ x in (0 : ℝ)..1, η x * ξ3 x) * E f g (a, b) * M.w 0 0 l v * hz

/-- g¹、− の向き：[H₋[ξ], U[η]] + [U[ξ], H₋[η]] = U[ηξ′ − ξη′] -/
theorem gmm (M : Wick 𝒯 V Λ β z) (hj : ∀ i l v, Continuous fun y => M.jm i y l v) (hf : Continuous f) (hg : Sm g g1 g2) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : 𝒯 η η1 η2 η3)
    (ha : Continuous a) (hb : Sm b b1 b2) {C : Fin 3 → ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) (hC : ∀ i, ContDiffOn ℂ 1 (C i) Ω) {κ s μ : ℂ}
    (hs : s * κ = -1) (hW : Weight μ β C Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (hh κ f g y / 2, a y + b y) ∈ Ω) (l : Λ) (v : V) :
    Cm M κ s μ C f g g1 ξ ξ1 ξ2 η l v (a, b) - Cm M κ s μ C f g g1 η η1 η2 ξ l v (a, b)
      = UE κ C (fun i y => M.w i y l v) (fun x => η x * ξ1 x - ξ x * η1 x) f g (a, b) := by
  have c0 := ctn (M.tst hξ).d0
  have c1 := ctn (M.tst hξ).d1
  have n0 := ctn (M.tst hη).d0
  have n1 := ctn (M.tst hη).d1
  have cg := ctn hg.d0
  rw [gm M hf hg hξ n0 ha hb hΩ hC hs hW hm l v, gm M hf hg hη c0 ha hb hΩ hC hs hW hm l v, ← sub_mul]
  rw [← intervalIntegral.integral_sub (dens_int hf cg ha (ctn hb.d0) hΩ hC hm cg (ctn hb.d1) n0 c0 c1 (fun i => M.cw l v i) (fun i => hj i l v))
    (dens_int hf cg ha (ctn hb.d0) hΩ hC hm cg (ctn hb.d1) c0 n0 n1 (fun i => M.cw l v i) (fun i => hj i l v))]
  unfold UE
  congr 1
  exact intervalIntegral.integral_congr fun y _ => by ring

/-- g⁰、− の向き。余分な項は同じ条件 z = 2sμ で消える -/
theorem central_minus (M : Wick 𝒯 V Λ β z) (hg : Sm g g1 g2) (hξ : 𝒯 ξ ξ1 ξ2 ξ3) (hη : 𝒯 η η1 η2 η3) (hb : Sm b b1 b2) {s μ : ℂ} (hz : z = 2 * s * μ)
    (l : Λ) (v : V) :
    G0 M.flip (-s) μ g g1 f ξ ξ1 ξ2 η η1 η2 l v (b, a) - G0 M.flip (-s) μ g g1 f η η1 η2 ξ ξ1 ξ2 l v (b, a)
      = TEq (-s) μ g g1 f (fun x => η x * ξ1 x - ξ x * η1 x) (fun x => η x * ξ2 x - ξ x * η2 x)
          (fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)) (b, a) * M.w 0 0 l v
        + E g f (b, a) * M.w 0 0 l (M.tm (fun x => η x * ξ1 x - ξ x * η1 x) v) :=
  central_cancels M.flip hg hξ hη hb (by rw [hz]; ring) l v

/-- g⁰、反対の向き：重力の側の [T₊[ξ], T₋[η]] = 0（W の側は `Wick.tc`） -/
theorem tpmq (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (hb : Sm b b1 b2) (s t μ : ℂ) :
    Tq s μ ξ ξ1 ξ2 (fun φ => TEq t μ g g1 f η η1 η2 φ.swap) (a, b) = Tq t μ η η1 η2 (fun φ => TEq s μ f f1 g ξ ξ1 ξ2 φ.swap) (b, a) := by
  have key : ∀ {f f1 f2 p p1 p2 p3 a a1 a2 : ℝ → ℂ} (g b k : ℝ → ℂ) (m s : ℂ), Sm f f1 f2 → Tst p p1 p2 p3 → Sm a a1 a2 →
      Tq s μ p p1 p2 (fun φ => (-(∫ x in (0 : ℝ)..1, k x * φ.2 x) + m) * E f g φ) (a, b)
        = (-(∫ x in (0 : ℝ)..1, k x * b x) + m) * TEq s μ f f1 g p p1 p2 (a, b) := by
    intro f f1 f2 p p1 p2 p3 a a1 a2 g b k m s hf hp ha
    have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
    have cd : Continuous fun x => p x * a1 x + μ * p1 x := ((ctn hp.d0).mul (ctn ha.d1)).add (continuous_const.mul (ctn hp.d1))
    have t := tEq (g := g) (b := b) hf hp ha s μ
    have L := E_line (g := g) (b := b) (ctn hf.d0) (ctn ha.d0) cd
    unfold Tq at t ⊢
    simp only [hd] at t ⊢
    rw [L.deriv] at t
    rw [(L.const_mul (-(∫ x in (0 : ℝ)..1, k x * b x) + m)).deriv]
    linear_combination (-(∫ x in (0 : ℝ)..1, k x * b x) + m) * t
  have sw : ∀ (f g : ℝ → ℂ) (ψ : Cf), E g f ψ.swap = E f g ψ := fun f g ψ => congrFun (E_swap g f) ψ
  have l : (fun φ : Cf => TEq t μ g g1 f η η1 η2 φ.swap) = fun φ : Cf => (-(∫ x in (0 : ℝ)..1, (g1 x * η x + g x * η1 x + t * η2 x) * φ.2 x)
      + μ * ∫ x in (0 : ℝ)..1, g x * η1 x) * E f g φ := funext fun φ => by
    unfold TEq
    rw [sw f g]
    rfl
  have r : (fun φ : Cf => TEq s μ f f1 g ξ ξ1 ξ2 φ.swap) = fun φ : Cf => (-(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * φ.2 x)
      + μ * ∫ x in (0 : ℝ)..1, f x * ξ1 x) * E g f φ := funext fun φ => by
    unfold TEq
    rw [sw g f]
    rfl
  rw [l, r, key g b _ _ s hf hξ ha, key f a _ _ t hg hη hb]
  unfold TEq
  rw [show E g f (b, a) = E f g (a, b) from sw f g (a, b)]
  ring

/-- 整合：C = e^{2ρ}V(X)、W なし、μ = 0 のとき、U[η]T₊[ξ]E の定義 `UTE` は `ShiftRep` の本物の積に等しい -/
theorem ute_eq (hf : Sm f f1 f2) (hg : Continuous g) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Continuous η) (ha : Sm a a1 a2) (hb : Continuous b)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V : ℂ → ℂ} (hV : ContDiffOn ℂ 1 V Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) (κ s : ℂ) :
    UTE κ s 0 ![fun p => Complex.exp (2 * p.1) * V p.2, fun _ => 0, fun _ => 0] (fun _ _ => 1) η f f1 g ξ ξ1 ξ2 (a, b)
      = U κ V η (TE s f f1 g ξ ξ1 ξ2) (a, b) := by
  let C : Fin 3 → ℂ × ℂ → ℂ := ![fun p => Complex.exp (2 * p.1) * V p.2, fun _ => 0, fun _ => 0]
  have hC : ∀ i, ContDiffOn ℂ 1 (C i) (univ ×ˢ Ω) := fun i => by
    fin_cases i
    · exact (contDiff_const.mul contDiff_fst).cexp.contDiffOn.mul (hV.comp contDiff_snd.contDiffOn fun p hp => hp.2)
    · exact contDiffOn_const
    · exact contDiffOn_const
  have dV : ∀ z ∈ Ω, HasDerivAt V (deriv V z) z := fun z hz => ((hV.differentiableOn le_rfl).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have A := gcomm hf hg hξ hη ha hb (isOpen_univ.prod hΩ) hC (w := fun _ _ => 1) (fun _ => continuous_const) κ s 0 (fun y hy => ⟨mem_univ _, hm y hy⟩)
  have B := comm_plus (g := g) hf hg hξ hη ha hb hΩ dV (hV.continuousOn_deriv_of_isOpen hΩ le_rfl) hm κ s
  have eU : ∀ φ : Cf, Continuous φ.1 → Continuous φ.2 → UE κ C (fun _ _ => 1) η f g φ = U κ V η (E f g) φ := fun φ h1 h2 => by
    obtain ⟨p, q⟩ := φ
    rw [uE (ctn hf.d0) hg h1 h2]
    unfold UE
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    beta_reduce
    rw [Fin.sum_univ_three]
    show η y * (Complex.exp (2 * (hh κ f g y / 2)) * V (p y + q y) * 1 + 0 * 1 + 0 * 1) = _
    rw [show 2 * (hh κ f g y / 2) = hh κ f g y by ring]
    ring
  have ca := ctn ha.d0
  have cd : Continuous fun x => ξ x * a1 x := (ctn hξ.d0).mul (ctn ha.d1)
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  have T : Tq s 0 ξ ξ1 ξ2 (UE κ C (fun _ _ => 1) η f g) (a, b) = Tp s ξ ξ2 (U κ V η (E f g)) (a, b) := by
    unfold Tq Tp
    simp only [hd, zero_mul, add_zero]
    rw [eU (a, b) ca hb]
    congr 2
    funext e
    exact eU _ (show Continuous fun x => a x + (e : ℂ) * (ξ x * a1 x) from ca.add (continuous_const.mul cd)) hb
  have F : ∀ p : ℂ × ℂ, p.2 ∈ Ω → fderiv ℂ (C 0) p (1, 0) = 2 * (Complex.exp (2 * p.1) * V p.2) ∧ fderiv ℂ (C 0) p (0, 1) = Complex.exp (2 * p.1) * deriv V p.2 := fun p hp => by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => Complex.exp (2 * p.1)) (Complex.exp (2 * p.1) • ((2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)) p :=
      (hasFDerivAt_fst.const_mul (2 : ℂ)).cexp
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => V p.2) (deriv V p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := (dV p.2 hp).comp_hasFDerivAt p hasFDerivAt_snd
    have h := (h1.mul h2).fderiv
    have h' : fderiv ℂ (C 0) p = _ := h
    rw [h']
    constructor <;> simp <;> ring
  have R : (∫ y in (0 : ℝ)..1, η y * ∑ i, (-(κ / 2) * (f y * ξ y + s * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (1, 0)
          + (ξ y * a1 y + 0 * ξ1 y) * fderiv ℂ (C i) (hh κ f g y / 2, a y + b y) (0, 1)) * 1)
      = ∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (deriv V (a y + b y) * (ξ y * a1 y) - κ * (f y * ξ y + s * ξ1 y) * V (a y + b y)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    beta_reduce
    obtain ⟨F1, F2⟩ := F (hh κ f g y / 2, a y + b y) (hm y hy)
    have z1 : fderiv ℂ (C 1) (hh κ f g y / 2, a y + b y) = 0 := (hasFDerivAt_const (0 : ℂ) _).fderiv
    have z2 : fderiv ℂ (C 2) (hh κ f g y / 2, a y + b y) = 0 := (hasFDerivAt_const (0 : ℂ) _).fderiv
    rw [Fin.sum_univ_three, F1, F2, z1, z2]
    simp only [ContinuousLinearMap.zero_apply, mul_zero, add_zero, zero_mul]
    rw [show 2 * (hh κ f g y / 2) = hh κ f g y by ring]
    ring
  rw [T, R] at A
  show UTE κ s 0 C (fun _ _ => 1) η f f1 g ξ ξ1 ξ2 (a, b) = _
  linear_combination B - A

end main

end CFT.ShiftMatter
