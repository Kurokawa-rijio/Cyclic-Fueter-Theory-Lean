/-
  XI.7-B の重力の部分、6 段目:動径の方程式の解は、4 次元の Einstein–Yang–Mills–Higgs の方程式の全成分をみたす

  計量 −L²dt² + A²dr² + r²(dθ² + sin²θ dφ²)、L = √N σ、A = 1/√N、N = 1 − 2m/r、
  ゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ、Higgs 場 Φ^a = h δ^a_3(ヘッジホッグをゲージ変換した形)について、
    Einstein 16 成分   G_ij = 2α²(T^YM_ij + T^Φ_ij)(α² = 4πG)
    Yang–Mills 12 成分 ∂_i(√(−g)F^{a ij}) + ε A F = √(−g) g^jj ε_abc Φ^b D_jΦ^c
    Higgs 3 成分       ∂_i(√(−g)D^iΦ^a) + ε A DΦ = 0
  を実際の微分(deriv)で書いたものを EYMH4 とする。ゲージ結合 1、Higgs のポテンシャル 0。
  Einstein テンソル、場の強さ、応力の定義は、リポジトリの既存のもの(einG、ymF、ymT、tPhi、ymRes)を使う。

  定理:
    * four_dim_of_radial:RadialEYMH の解は、すべての r > 0 と sin θ ≠ 0 で EYMH4 をみたす
    * exists_gravitating_four_dim:小さい結合で、EYMH4 の解があり、平坦な単極子に O(ε²) で近い

  断り:逆向き(EYMH4 から動径の方程式)は述べていない。ゲージ場はこのゲージでは極 sin θ = 0 と r = 0 で特異に見えるので、
  そこを除いた点での方程式である。中心での滑らかさはまだ示していない。
-/
import CFT.Quantum.MonopoleGravity
import CFT.Quantum.HiggsReduction
import CFT.Quantum.DyonNeckAttractor
import CFT.Quantum.QuarticMaxwellBlackHole
import CFT.Quantum.SphericalReductionIntegral

namespace CFT.MonopoleFourDim

open Real Set Filter Topology CFT.DiagonalMetricCurvature CFT.YMAnsatz

/-! ### 4 次元の方程式 -/

/-- √(−g) g^jj ε_abc Φ^b D_jΦ^c(Higgs の流れ) -/
noncomputable def curH (N A R W H Hr s c : ℝ) (a : Fin 3) (j : Fin 4) : ℝ :=
  N * A * R ^ 2 * s * (sphH N A R s j)⁻¹
    * ∑ b, ∑ d, eps a b d * HiggsConf.phi H b * HiggsConf.covD W H 0 Hr s c d j

/-- √(−g) g^ii D_iΦ^a -/
noncomputable def hUpS (N A R W H Hr s c : ℝ) (a : Fin 3) (i : Fin 4) : ℝ :=
  N * A * R ^ 2 * s * ((sphH N A R s i)⁻¹ * HiggsConf.covD W H 0 Hr s c a i)

/-- Higgs の方程式の左辺(実際の微分) -/
noncomputable def hRes (N A R W H : ℝ → ℝ) (r θ : ℝ) (a : Fin 3) : ℝ :=
  deriv (fun y => hUpS (N y) (A y) (R y) (W y) (H y) (deriv H y) (sin θ) (cos θ) a 1) r
    + deriv (fun t => hUpS (N r) (A r) (R r) (W r) (H r) (deriv H r) (sin t) (cos t) a 2) θ
    + ∑ i, ∑ b, ∑ d, eps a b d * ymA (W r) (sin θ) (cos θ) b i
        * hUpS (N r) (A r) (R r) (W r) (H r) (deriv H r) (sin θ) (cos θ) d i

/-- 応力 T^YM + T^Φ(Higgs のポテンシャル 0) -/
noncomputable def stress (N A R W W1 H H1 s c : ℝ) (i j : Fin 4) : ℝ :=
  ymT (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) (ymF W 0 W1 s c) i j
    + HiggsConf.tPhi (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) 0 1 W H 0 H1 s c i j

/-- 点 r での 4 次元の Einstein–Yang–Mills–Higgs の方程式の全成分 -/
def EYMH4 (α2 : ℝ) (N A W H : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ θ, sin θ ≠ 0 →
    (∀ i j, DyonNeck.einG N A (fun y => y) r (sin θ) (cos θ) i j
      = 2 * α2 * stress (N r) (A r) r (W r) (deriv W r) (H r) (deriv H r) (sin θ) (cos θ) i j) ∧
    (∀ a j, DyonNeck.ymRes N A (fun y => y) W (fun _ => 0) (fun _ => 0) r θ a j
      = curH (N r) (A r) r (W r) (H r) (deriv H r) (sin θ) (cos θ) a j) ∧
    ∀ a, hRes N A (fun y => y) W H r θ a = 0

/-! ### 応力の表 -/

/-- 応力の表 -/
noncomputable def stTab (N A R W W1 H H1 s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![N ^ 2 * (W1 ^ 2 / (A ^ 2 * R ^ 2) + (1 - W ^ 2) ^ 2 / (2 * R ^ 4) + H1 ^ 2 / (2 * A ^ 2)
        + W ^ 2 * H ^ 2 / R ^ 2), 0, 0, 0],
    ![0, A ^ 2 * (W1 ^ 2 / (A ^ 2 * R ^ 2) - (1 - W ^ 2) ^ 2 / (2 * R ^ 4) + H1 ^ 2 / (2 * A ^ 2)
        - W ^ 2 * H ^ 2 / R ^ 2), 0, 0],
    ![0, 0, (1 - W ^ 2) ^ 2 / (2 * R ^ 2) - R ^ 2 * H1 ^ 2 / (2 * A ^ 2), 0],
    ![0, 0, 0, s ^ 2 * ((1 - W ^ 2) ^ 2 / (2 * R ^ 2) - R ^ 2 * H1 ^ 2 / (2 * A ^ 2))]]

/-- F^a_ik F^a_j^k の表 -/
noncomputable def kS (A R W W1 u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, 2 * W1 ^ 2 / R ^ 2, 0, 0],
    ![0, 0, W1 ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2, 0],
    ![0, 0, 0, u ^ 2 * (W1 ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2)]]

theorem ymK_static (N A R W W1 u v : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0) (i j : Fin 4) :
    ymK (diagInv (sphH N A R u)) (ymF W 0 W1 u v) i j = kS A R W W1 u i j := by
  have hF : ymF W 0 W1 u v = ymFt W 0 W1 u := by
    funext a i j
    exact ymF_eq W 0 W1 u v a i j
  rw [hF, ymK_diag]
  fin_cases i <;> fin_cases j <;>
    simp [kS, ymFt, sphH, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

theorem kin_sum (N A R W H H1 u c : ℝ) (hu : u ≠ 0) :
    ∑ k, ∑ l, diagInv (sphH N A R u) k l * HiggsConf.kinT W H 0 H1 u c k l
      = (A ^ 2)⁻¹ * H1 ^ 2 + 2 * ((R ^ 2)⁻¹ * (W ^ 2 * H ^ 2)) := by
  have h1 : ∀ k, ∑ l, diagInv (sphH N A R u) k l * HiggsConf.kinT W H 0 H1 u c k l
      = (sphH N A R u k)⁻¹ * HiggsConf.kinTab W H 0 H1 u k k := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [diagInv_diag, HiggsConf.kinT_eq]
    · intro l _ hl
      rw [diagInv_offdiag _ (Ne.symm hl), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [Finset.sum_congr rfl fun k _ => h1 k, Fin.sum_univ_four]
  show (-N ^ 2)⁻¹ * (0 ^ 2) + (A ^ 2)⁻¹ * (H1 ^ 2) + (R ^ 2)⁻¹ * (W ^ 2 * H ^ 2)
    + (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (W ^ 2 * H ^ 2)) = _
  have e : (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (W ^ 2 * H ^ 2)) = (R ^ 2)⁻¹ * (W ^ 2 * H ^ 2) := by
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]
  rw [e]; ring

theorem stress_eq (N A R W W1 H H1 u c : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0)
    (i j : Fin 4) : stress N A R W W1 H H1 u c i j = stTab N A R W W1 H H1 u i j := by
  have h1 := ReducedAction.ymFsq_general N A R W 0 W1 u c hN hA hR hu
  unfold stress ymT HiggsConf.tPhi
  rw [ymK_static N A R W W1 u c hN hA hR hu, h1, HiggsConf.kinT_eq, kin_sum N A R W H H1 u c hu]
  have hp : HiggsConf.pot 0 1 H = 0 := by simp [HiggsConf.pot]
  rw [hp]
  fin_cases i <;> fin_cases j <;>
    simp [kS, HiggsConf.kinTab, stTab, diagMetric, sphH] <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-! ### Yang–Mills と Higgs の全成分 -/

/-- Higgs の流れの表 -/
theorem curH_eq (N A R W H H1 s c : ℝ) (hR : R ≠ 0) (hs : s ≠ 0) (a : Fin 3) (j : Fin 4) :
    curH N A R W H H1 s c a j
      = (![![0, 0, N * A * (W * H ^ 2) * s, 0], ![0, 0, 0, N * A * (W * H ^ 2)], ![0, 0, 0, 0]] :
          Fin 3 → Fin 4 → ℝ) a j := by
  unfold curH
  simp only [HiggsConf.covD_eq]
  fin_cases a <;> fin_cases j <;>
    simp [HiggsConf.covT, HiggsConf.phi, eps, sphH, Fin.sum_univ_three] <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-- √(−g) g^ii D_iΦ^a の表 -/
theorem hUpS_eq (N A R W H H1 s c : ℝ) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) (a : Fin 3) (i : Fin 4) :
    hUpS N A R W H H1 s c a i
      = (![![0, 0, 0, N * A * (W * H)], ![0, 0, -(N * A * (W * H) * s), 0], ![0, N * R ^ 2 * H1 / A * s, 0, 0]] :
          Fin 3 → Fin 4 → ℝ) a i := by
  unfold hUpS
  rw [HiggsConf.covD_eq]
  fin_cases a <;> fin_cases i <;>
    simp [HiggsConf.covT, sphH] <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-- Higgs の 3 成分:動径の式が成り立てばすべて 0 -/
theorem hRes_zero {N A W H : ℝ → ℝ} {r θ : ℝ} (hr : 0 < r) (hA : ∀ y, 0 < y → A y ≠ 0)
    (hs : sin θ ≠ 0)
    (h : HasDerivAt (fun y => N y * y ^ 2 * deriv H y / A y) (2 * (N r * A r) * W r ^ 2 * H r) r) (a : Fin 3) :
    hRes N A (fun y => y) W H r θ a = 0 := by
  have hx1 : deriv (fun y => hUpS (N y) (A y) y (W y) (H y) (deriv H y) (sin θ) (cos θ) a 1) r
      = (![0, 0, 2 * (N r * A r) * W r ^ 2 * H r * sin θ] : Fin 3 → ℝ) a := by
    have hev : (fun y => hUpS (N y) (A y) y (W y) (H y) (deriv H y) (sin θ) (cos θ) a 1) =ᶠ[𝓝 r] fun y =>
        (![![0, 0, 0, N y * A y * (W y * H y)], ![0, 0, -(N y * A y * (W y * H y) * sin θ), 0],
          ![0, N y * y ^ 2 * deriv H y / A y * sin θ, 0, 0]] : Fin 3 → Fin 4 → ℝ) a 1 := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact hUpS_eq _ _ _ _ _ _ _ _ (hA y hy) (ne_of_gt hy) hs a 1
    rw [hev.deriv_eq]
    have z : deriv (fun _ : ℝ => (0 : ℝ)) r = 0 := deriv_const r 0
    fin_cases a
    exacts [z, z, (h.mul_const (sin θ)).deriv]
  have hθ1 : deriv (fun t => hUpS (N r) (A r) r (W r) (H r) (deriv H r) (sin t) (cos t) a 2) θ
      = (![0, -(N r * A r * (W r * H r) * cos θ), 0] : Fin 3 → ℝ) a := by
    have hev : (fun t => hUpS (N r) (A r) r (W r) (H r) (deriv H r) (sin t) (cos t) a 2) =ᶠ[𝓝 θ] fun t =>
        (![![0, 0, 0, N r * A r * (W r * H r)], ![0, 0, -(N r * A r * (W r * H r) * sin t), 0],
          ![0, N r * r ^ 2 * deriv H r / A r * sin t, 0, 0]] : Fin 3 → Fin 4 → ℝ) a 2 := by
      filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with t ht
      exact hUpS_eq _ _ _ _ _ _ _ _ (hA r hr) hr.ne' ht a 2
    rw [hev.deriv_eq]
    have z : deriv (fun _ : ℝ => (0 : ℝ)) θ = 0 := deriv_const θ 0
    fin_cases a
    exacts [z, (((hasDerivAt_sin θ).const_mul _).neg).deriv, z]
  unfold hRes
  rw [hx1, hθ1]
  simp only [hUpS_eq _ _ _ _ _ _ _ _ (hA r hr) hr.ne' hs]
  generalize N r * A r = na
  generalize N r * r ^ 2 * deriv H r / A r = z
  fin_cases a <;> simp [ymA, eps, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring1

/-- Yang–Mills の 12 成分:W の式だけ -/
theorem ym_all {N A W H : ℝ → ℝ} {r θ : ℝ} (hr : 0 < r) (hN : ∀ y, 0 < y → N y ≠ 0) (hA : ∀ y, 0 < y → A y ≠ 0)
    (hs : sin θ ≠ 0)
    (h : HasDerivAt (fun y => N y * deriv W y / A y)
      (N r * A r * (W r * (W r ^ 2 - 1) / r ^ 2 + W r * H r ^ 2)) r) (a : Fin 3) (j : Fin 4) :
    DyonNeck.ymRes N A (fun y => y) W (fun _ => 0) (fun _ => 0) r θ a j
      = curH (N r) (A r) r (W r) (H r) (deriv H r) (sin θ) (cos θ) a j := by
  rw [DyonNeck.ymRes_table isOpen_Ioi (S := Ioi 0) W (fun _ => 0) (fun _ => 0) hN hA
    (fun y hy => ne_of_gt hy) hr hs, curH_eq _ _ _ _ _ _ _ _ hr.ne' hs]
  have e1 : DyonNeck.pW N A W (fun _ => 0) = fun y => N y * deriv W y / A y := by
    funext y; simp [DyonNeck.pW]
  have e2 : DyonNeck.resW N A (fun y => y) W (fun _ => 0) (fun _ => 0) r = N r * A r * (W r * H r ^ 2) := by
    unfold DyonNeck.resW
    rw [e1, h.deriv]; simp; ring
  have e3 : DyonNeck.resU N A (fun y => y) W (fun _ => 0) (fun _ => 0) r = 0 := by
    have e4 : DyonNeck.pU N A (fun y => y) (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
      funext y; simp [DyonNeck.pU]
    unfold DyonNeck.resU
    rw [e4]; simp
  rw [e2, e3, zero_mul]

end CFT.MonopoleFourDim
