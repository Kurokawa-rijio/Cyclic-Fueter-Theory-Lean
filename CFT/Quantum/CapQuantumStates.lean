/-
  XV.8 (a)(b) の組立て：帽子のまわりの 6 次元の位相空間（`CapPhaseSpace`・`CapPhaseGauge`）の、Dirac の手続きによる量子化。

  * 正準座標：x_i = 三つの拘束 C_{ξ₀}, C_{ξ₁}, C_{ξ₂}、y_i = その共役。ω = Σ (y_i ∧ x_i)。
  * 6 次元の一次の観測量 ω(·, B) を、𝒟 = C_c^∞(ℝ³) の上の演算子 `opQ` にする。交換関係は iħ × Poisson 括弧。
  * 拘束 C_ξ は掛け算の演算子になり、物理の状態は δ³ の定数倍だけ。
  範囲：帽子のまわりの線形の理論で、共形平坦・球対称・磁気的な摂動に先に制限してから量子化したもの。
  一次の正準交換関係の表現は Schrödinger 表現（位置 = 拘束）を採る。
-/
import CFT.Quantum.CapPhaseGauge
import CFT.Quantum.PhysicalStateUnique

set_option maxHeartbeats 3000000

open Real Set
open CFT.PhysState CFT.CapLinear CFT.Canon CFT.DAlembert

namespace CFT.CapPhase

/-- 三つの拘束 C_{ξ₀}, C_{ξ₁}, C_{ξ₂}（定義） -/
noncomputable def xC (l η : ℝ) (A : V6) : Fin 3 → ℝ := ![Cxi l η 1 0 0 A, Cxi l η 0 1 0 A, Cxi l η 0 0 1 A]

/-- 拘束に共役な座標（定義） -/
noncomputable def yC (η : ℝ) (A : V6) : Fin 3 → ℝ :=
  ![sin η * A 0 + cos η * A 3, cos η * A 2 - sin η * A 5,
    2 * sin η * cos η * A 1 + (cos η ^ 2 - sin η ^ 2) * A 4 / 2]

/-- 計算（中）：三つの拘束の値 -/
theorem xC_eq {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (A : V6) :
    xC l η A 0 = -(3 / 2) * π * l ^ 2 * K0 η A ∧
    xC l η A 1 = -(3 / 8) * π * l ^ 2 * (sin η * K1 η A + cos η * K2 η A) ∧
    xC l η A 2 = -(3 / 8) * π * l ^ 2 * (cos η * K1 η A - sin η * K2 η A) := by
  have v : ∀ a b g, Cxi l η a b g A = π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
        - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
          - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
        + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2)) := fun a b g => by
    rw [Cxi_eq_om6 hl hc, om6_eq]
    rfl
  refine ⟨(v 1 0 0).trans ?_, (v 0 1 0).trans ?_, (v 0 0 1).trans ?_⟩ <;>
  · simp only [K0, K1, K2]
    ring

/-- 正準座標（定理・重）：ω(A, B) = Σ_i (y_i(A) x_i(B) − y_i(B) x_i(A))。三つの拘束を位置とする正準座標がある。
    ゲージの方向の座標は x = 0、y = −(a, b, g) -/
theorem canonical_coords {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) :
    (∀ A B : V6, om6 l A B = ∑ i, (yC η A i * xC l η B i - yC η B i * xC l η A i)) ∧
    (∀ a b g, xC l η (gv η a b g) = 0 ∧ yC η (gv η a b g) = ![-a, -b, -g]) := by
  have hη := cos_sq_add_sin_sq η
  constructor
  · intro A B
    obtain ⟨a0, a1, a2⟩ := xC_eq hl hc A
    obtain ⟨b0, b1, b2⟩ := xC_eq hl hc B
    rw [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, om6_eq]
    have y0 : ∀ A : V6, yC η A 0 = sin η * A 0 + cos η * A 3 := fun _ => rfl
    have y1 : ∀ A : V6, yC η A 1 = cos η * A 2 - sin η * A 5 := fun _ => rfl
    have y2 : ∀ A : V6, yC η A 2 = 2 * sin η * cos η * A 1 + (cos η ^ 2 - sin η ^ 2) * A 4 / 2 := fun _ => rfl
    rw [y0, y0, y1, y1, y2, y2]
    unfold K0 K1 K2
    linear_combination (Real.pi * l ^ 2 * (-3*cos η^2*A 1*B 4/8 + 3*cos η^2*A 4*B 1/8 - 3*sin η^2*A 1*B 4/8 + 3*sin η^2*A 4*B 1/8 - 3*A 0*B 3/2 - 3*A 1*B 4/8 + 3*A 2*B 5/4 + 3*A 3*B 0/2 + 3*A 4*B 1/8 - 3*A 5*B 2/4)) * hη
  · intro a b g
    refine ⟨?_, ?_⟩
    · have h := fun a' b' g' => (Cxi_eq_om6 hl hc a' b' g' (gv η a b g)).trans ((gauge_lagrangian hl hc).2.1 a b g a' b' g')
      funext i
      fin_cases i
      · exact h 1 0 0
      · exact h 0 1 0
      · exact h 0 0 1
    · funext i
      fin_cases i
      · show sin η * (-a * sin η) + cos η * (-a * cos η) = -a
        linear_combination (-a) * hη
      · show cos η * (-b * cos η + g * sin η) - sin η * (b * sin η + g * cos η) = -b
        linear_combination (-b) * hη
      · show 2 * sin η * cos η * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
          + (cos η ^ 2 - sin η ^ 2) * (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) / 2 = -g
        linear_combination (-g * (cos η ^ 2 + sin η ^ 2 + 1)) * hη

/-! ### 量子化 -/

/-- 共役な演算子どうしは可換（定理・中）：2 階の偏微分の対称性 -/
theorem momD_comm (h : ℝ) (i j : Fin 3) (f : D3) : momD h i (momD h j f) = momD h j (momD h i f) := by
  have key : ∀ i j : Fin 3, ∀ x : E3, (momD h i (momD h j f)).1 x
      = -(Complex.I * h) * (-(Complex.I * h) * fderiv ℝ (fderiv ℝ f.1) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro i j x
    have d2 : HasFDerivAt (fderiv ℝ f.1) (fderiv ℝ (fderiv ℝ f.1) x) x :=
      ((f.2.1.fderiv 1).differentiable (by norm_num) x).hasFDerivAt
    have d3 := (d2.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ) : E3) x)).const_mul (-(Complex.I * (h : ℂ)))
    show -(Complex.I * h) * fderiv ℝ (fun x => -(Complex.I * h) * fderiv ℝ f.1 x (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) = _
    rw [d3.fderiv]
    simp
  refine Subtype.ext (funext fun x => ?_)
  rw [key, key]
  have hs := second_derivative_symmetric (f := f.1) (f' := fderiv ℝ f.1) (x := x)
    (fun y => ((f.2.1 1).differentiable (by norm_num) y).hasFDerivAt)
    ((f.2.1.fderiv 1).differentiable (by norm_num) x).hasFDerivAt
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hs]

/-- 一次の観測量 A ↦ ω(A, B) = Σ (x_i(B) y_i − y_i(B) x_i) の量子化（定義） -/
noncomputable def opQ (l η h : ℝ) (B : V6) (f : D3) : D3 :=
  ∑ i, (((xC l η B i : ℝ) : ℂ) • momD h i f - ((yC η B i : ℝ) : ℂ) • mulX i f)

/-- 交換関係（定理・重）：[Op(B), Op(B′)] = −iħω(B, B′)。右辺は iħ × Poisson 括弧 {ω(·,B), ω(·,B′)} -/
theorem opQ_comm {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (h : ℝ) (B B' : V6) (f : D3) :
    opQ l η h B (opQ l η h B' f) - opQ l η h B' (opQ l η h B f) = (-(Complex.I * h) * ((om6 l B B' : ℝ) : ℂ)) • f := by
  have hc1 : ∀ i j : Fin 3, ∀ f : D3, momD h j (mulX i f) = mulX i (momD h j f) - (Complex.I * h * if i = j then 1 else 0) • f :=
    fun i j f => by rw [← (ccr h i j f).1, sub_sub_cancel]
  have p10 := fun f => momD_comm h 1 0 f
  have p20 := fun f => momD_comm h 2 0 f
  have p21 := fun f => momD_comm h 2 1 f
  have x10 := fun f => (ccr h 1 0 f).2
  have x20 := fun f => (ccr h 2 0 f).2
  have x21 := fun f => (ccr h 2 1 f).2
  rw [(canonical_coords hl hc).1]
  unfold opQ
  generalize xC l η B = u
  generalize yC η B = v
  generalize xC l η B' = u'
  generalize yC η B' = v'
  simp only [Fin.sum_univ_three, _root_.map_add, _root_.map_sub, _root_.map_smul, hc1, p10, p20, p21, x10, x20, x21]
  have n01 : (((0 : Fin 3)) = 1) = False := eq_false (by decide)
  have n02 : (((0 : Fin 3)) = 2) = False := eq_false (by decide)
  have n10 : (((1 : Fin 3)) = 0) = False := eq_false (by decide)
  have n12 : (((1 : Fin 3)) = 2) = False := eq_false (by decide)
  have n20 : (((2 : Fin 3)) = 0) = False := eq_false (by decide)
  have n21 : (((2 : Fin 3)) = 1) = False := eq_false (by decide)
  simp only [eq_self_iff_true, if_true, n01, n02, n10, n12, n20, n21, if_false]
  push_cast
  module

/-- 拘束の演算子（定理・中）：C_ξ の量子化は掛け算の演算子 a x₀ + b x₁ + g x₂ -/
theorem opQ_constraint {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (h a b g : ℝ) (f : D3) :
    opQ l η h (gv η a b g) f = (a : ℂ) • mulX 0 f + (b : ℂ) • mulX 1 f + (g : ℂ) • mulX 2 f := by
  obtain ⟨hx, hy⟩ := (canonical_coords hl hc).2 a b g
  unfold opQ
  rw [hx, hy, Fin.sum_univ_three]
  show (((0 : ℝ) : ℂ) • momD h 0 f - ((-a : ℝ) : ℂ) • mulX 0 f) + (((0 : ℝ) : ℂ) • momD h 1 f - ((-b : ℝ) : ℂ) • mulX 1 f)
    + (((0 : ℝ) : ℂ) • momD h 2 f - ((-g : ℝ) : ℂ) • mulX 2 f) = _
  push_cast
  module

/-- ω の、時刻 η の切り口での値を摂動 (f, w)、(f′, w′) で書いたもの（定義） -/
noncomputable def omSol (l η : ℝ) (f w f' w' : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..π, (-(3 * l ^ 2) * sin x ^ 2 * (pE f (η, x) * f' (η, x) - pE f' (η, x) * f (η, x))
    + 2 * l ^ 2 * (pE w (η, x) * w' (η, x) - pE w' (η, x) * w (η, x)))

/-- XV.8 (a)（定理・重）：帽子のまわりの、共形平坦・球対称・磁気的な、線形化した Einstein–Yang–Mills の方程式の C² 級の解は、
    帽子を動かす三つの方向だけ（X.11 の剛性）で、どの二つの解の間でも、どの切り口でもシンプレクティック形式は 0。
    だからゲージで割った空間は 1 点。仮定：ℓ ≠ 0、|η| < π/2 -/
theorem solutions_isotropic {l : ℝ} (hl : l ≠ 0) {f w f' w' : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f capDom)
    (hw : ContDiffOn ℝ 2 w capDom) (hf' : ContDiffOn ℝ 2 f' capDom) (hw' : ContDiffOn ℝ 2 w' capDom)
    (h : IsLinearSolution l f w) (h' : IsLinearSolution l f' w') {η : ℝ} (h1 : -(π / 2) < η) (h2 : η < π / 2) :
    omSol l η f w f' w' = 0 := by
  have hc : cos η ≠ 0 := (cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
  obtain ⟨a, b, g, k⟩ := (cap_linear_rigidity l hl hf hw).1 h
  obtain ⟨a', b', g', k'⟩ := (cap_linear_rigidity l hl hf' hw').1 h'
  have loc : ∀ {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, p ∈ capDom → (∀ q ∈ capDom, u q = v q) → pE u p = pE v p := by
    intro u v p hp huv
    exact CFT.ReducedAction.pE_congr (Filter.eventually_of_mem (isOpen_capDom.mem_nhds hp) huv)
  rw [← (gauge_lagrangian hl hc).2.1 a b g a' b' g']
  unfold omSol om6
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ π := MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton π)
  filter_upwards [hne] with x hx hI
  rw [uIoc_of_le pi_pos.le] at hI
  have hp : ((η, x) : ℝ × ℝ) ∈ capDom := ⟨⟨h1, h2⟩, hI.1, lt_of_le_of_ne hI.2 hx⟩
  rw [(k _ hp).1, (k _ hp).2, (k' _ hp).1, (k' _ hp).2, loc hp fun q hq => (k q hq).1, loc hp fun q hq => (k q hq).2,
    loc hp fun q hq => (k' q hq).1, loc hp fun q hq => (k' q hq).2]
  obtain ⟨m1, m2, m3, m4⟩ := gv_is_mode η a b g x
  obtain ⟨n1, n2, n3, n4⟩ := gv_is_mode η a' b' g' x
  rw [m1, m2, m3, m4, n1, n2, n3, n4]
  generalize gv η a b g = A
  generalize gv η a' b' g' = B
  show _ = ((-(l * (A 3 + A 4 * cos x) * sin x ^ 2)) * (l * (B 0 + B 1 * cos x))
      - (-(l * (B 3 + B 4 * cos x) * sin x ^ 2)) * (l * (A 0 + A 1 * cos x)))
    + ((-(2 * (l * (A 3 + A 4 * cos x)) * sin x)) * (l * (B 0 + B 1 * cos x) * sin x)
      - (-(2 * (l * (B 3 + B 4 * cos x)) * sin x)) * (l * (A 0 + A 1 * cos x) * sin x))
    + ((2 * l ^ 2 * (A 5 * sin x ^ 2)) * (B 2 * sin x ^ 2) - (2 * l ^ 2 * (B 5 * sin x ^ 2)) * (A 2 * sin x ^ 2))
  ring

/-- XV.8 (b)（組立て・重）：帽子のまわりの 6 次元の位相空間で、
    (1) 線形化した拘束がすべての χ で 0 ⇔ A はゲージの方向
    (2) 積分した拘束は C_ξ = ω(·, δ_ξ)（量子化すると掛け算の演算子になることは `opQ_constraint`）
    (3) 一次の観測量の交換関係は iħ × Poisson 括弧
    (4) 拘束をみたす状態は δ³ の定数倍だけで、群平均の内積は (2π)³ conj φ(0) ψ(0)（階数 1、正値） -/
theorem xv8_local {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (h : ℝ) :
    (∀ A : V6, (∀ x ∈ Ioo 0 π, HasDerivAt (fun e => Hd l (capS l η A e) x) 0 0 ∧
        HasDerivAt (fun e => Kd (capS l η A e) x) 0 0) ↔ ∃ a b g, A = gv η a b g) ∧
    (∀ a b g A, Cxi l η a b g A = om6 l A (gv η a b g)) ∧
    (∀ (B B' : V6) (f : D3), opQ l η h B (opQ l η h B' f) - opQ l η h B' (opQ l η h B f)
      = (-(Complex.I * h) * ((om6 l B B' : ℝ) : ℂ)) • f) ∧
    (∀ T : D3 →ₗ[ℂ] ℂ, (∀ a b g f, T (opQ l η h (gv η a b g) f) = 0) ↔ ∃ c : ℂ, ∀ f, T f = c * f.1 0) ∧
    (∃ e : D3, e.1 0 = 1) ∧
    (∀ f g : D3, ∫ k : E3, matEl f g k = (((2 * π) ^ 3 : ℝ) : ℂ) * ((starRingEnd ℂ) (f.1 0) * g.1 0)) ∧
    ∀ f : D3, (∫ k : E3, matEl f f k = (((2 * π) ^ 3 * Complex.normSq (f.1 0) : ℝ) : ℂ)) ∧
      (∫ k : E3, matEl f f k = 0 ↔ f.1 0 = 0) := by
  refine ⟨fun A => (constraint_iff_gauge hl hc A).1, fun a b g A => Cxi_eq_om6 hl hc a b g A,
    fun B B' f => opQ_comm hl hc h B B' f, fun T => ?_, physical_state_unique.2, fun f g => (group_average f g).2,
    group_average_pos⟩
  rw [← physical_state_unique.1 T]
  constructor
  · intro k i f
    fin_cases i
    · have e := k 1 0 0 f
      rw [opQ_constraint hl hc] at e
      simpa using e
    · have e := k 0 1 0 f
      rw [opQ_constraint hl hc] at e
      simpa using e
    · have e := k 0 0 1 f
      rw [opQ_constraint hl hc] at e
      simpa using e
  · intro k a b g f
    rw [opQ_constraint hl hc, _root_.map_add, _root_.map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, k, k, k]
    simp

/-- 三つの振動子（計算・中）：C_{ξ₀} = −(3π/2)ℓ² Re[e^{iη}(q₀ + ip₀)]、
    C_{ξ₂} + iC_{ξ₁} = −(3π/8)ℓ²[e^{2iη}(2q₁ + ip₁) + 2e^{iη}(q₂ + ip₂)]。
    振動数 1（Ω の一様なモード）、2（Ω の k = 2）、1（W の n = 0）が指数に現れる。仮定：ℓ ≠ 0、cos η ≠ 0 -/
theorem constraint_phases {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (A : V6) :
    Cxi l η 1 0 0 A = -(3 / 2) * π * l ^ 2 * (Complex.exp (η * Complex.I) * (A 0 + A 3 * Complex.I)).re ∧
    ((Cxi l η 0 0 1 A : ℝ) : ℂ) + Cxi l η 0 1 0 A * Complex.I = -(3 / 8) * π * l ^ 2
      * (Complex.exp (η * Complex.I) ^ 2 * (2 * A 1 + A 4 * Complex.I) + 2 * Complex.exp (η * Complex.I) * (A 2 + A 5 * Complex.I)) := by
  obtain ⟨x0, x1, x2⟩ := xC_eq hl hc A
  have h0 : Cxi l η 1 0 0 A = -(3 / 2) * π * l ^ 2 * K0 η A := x0
  have h1 : Cxi l η 0 1 0 A = -(3 / 8) * π * l ^ 2 * (sin η * K1 η A + cos η * K2 η A) := x1
  have h2 : Cxi l η 0 0 1 A = -(3 / 8) * π * l ^ 2 * (cos η * K1 η A - sin η * K2 η A) := x2
  have he : Complex.exp (η * Complex.I) = (cos η : ℂ) + sin η * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hη : ((cos η : ℝ) : ℂ) ^ 2 + ((sin η : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq η
  constructor
  · rw [h0, he]
    unfold K0
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [h1, h2, he]
    unfold K1 K2
    push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
    generalize ((cos η : ℝ) : ℂ) = C at hη ⊢
    generalize ((sin η : ℝ) : ℂ) = S at hη ⊢
    linear_combination ((-2*C*(-(3 / 8) * (π : ℂ) * (l : ℂ) ^ 2)*S*(A 4 : ℂ) - Complex.I*(-(3 / 8) * (π : ℂ) * (l : ℂ) ^ 2)*S^2*(A 4 : ℂ) - 2*(-(3 / 8) * (π : ℂ) * (l : ℂ) ^ 2)*S^2*(A 1 : ℂ) - 2*(-(3 / 8) * (π : ℂ) * (l : ℂ) ^ 2)*S*(A 5 : ℂ)) : ℂ) * Complex.I_sq

end CFT.CapPhase
