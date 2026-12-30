/-
  XI.7-B の重力の部分、6 段目:動径の方程式の解は、4 次元の Einstein–Yang–Mills–Higgs の方程式の全成分をみたす

  計量 −L²dt² + A²dr² + r²(dθ² + sin²θ dφ²)、L = √N σ、A = 1/√N、N = 1 − 2m/r、
  ゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ、Higgs 場 Φ^a = h δ^a_3(ヘッジホッグをゲージ変換した形)について、
    Einstein 16 成分   G_ij = 2α²(T^YM_ij + T^Φ_ij)(α² = 4πG)
    Yang–Mills 12 成分 ∂_i(√(−g)F^{a ij}) + ε_abc A^b_i √(−g)F^{c ij} = √(−g) g^jj ε_abc Φ^b D_jΦ^c
    Higgs 3 成分       ∂_i(√(−g)D^iΦ^a) + ε_abc A^b_i √(−g)D^iΦ^c = 0
  を実際の微分(deriv)で書いたものを EYMH4 とする。ゲージ結合 1、Higgs のポテンシャル 0。
  Einstein テンソル(einsteinOf、sphJet)、場の強さ(ymF)、応力(ymT)、Yang–Mills の左辺(DyonNeck.ymRes)は、リポジトリの
  既存の定義を使う。einG は DyonNeckAttractor の einG、Higgs の側の phi、covD、kinT、tPhi は HiggsReduction の定義と同じ形で
  (依存を軽くするために)ここに書いた。

  定理(このファイルは物質の側。Einstein の成分と解の存在は MonopoleEinstein):
    * stress_eq:応力 T^YM + T^Φ の 16 成分の表
    * ym_all:Yang–Mills の 12 成分は、W の動径の式が成り立てばすべて成り立つ
    * hRes_zero:Higgs の 3 成分は、h の動径の式が成り立てばすべて 0

  断り:ゲージ場はこのゲージでは極 sin θ = 0 と r = 0 で特異に見えるので、そこを除いた点での方程式である(中心での滑らかさは MonopoleSmooth)。
-/
import CFT.Quantum.DyonYangMills

namespace CFT.MonopoleFourDim

open Real Set Filter Topology CFT.DiagonalMetricCurvature CFT.YMAnsatz

/-! ### 幾何と Higgs 場の定義 -/

/-- 静的な計量 −N²dt² + A²dx² + R²dΩ² の Einstein テンソル(微分は deriv) -/
noncomputable def einG (N A R : ℝ → ℝ) (x s c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  einsteinOf (diagMetric (sphH (N x) (A x) (R x) s)) (diagInv (sphH (N x) (A x) (R x) s))
    (sphJet (N x) (A x) (R x) s c 0 (deriv N x) 0 (deriv A x) 0 (deriv R x)
      0 0 (deriv (deriv N) x) 0 0 (deriv (deriv A) x) 0 0 (deriv (deriv R) x)).chr2
    (sphJet (N x) (A x) (R x) s c 0 (deriv N x) 0 (deriv A x) 0 (deriv R x)
      0 0 (deriv (deriv N) x) 0 0 (deriv (deriv A) x) 0 0 (deriv (deriv R) x)).dchr2

/-- Higgs 場 Φ^a = H δ^a_3 -/
def phi (H : ℝ) : Fin 3 → ℝ := ![0, 0, H]

/-- ∂_iΦ^a(静的) -/
def dphi (H1 : ℝ) : Fin 3 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, H1, 0, 0]]

/-- D_iΦ^a = ∂_iΦ^a + ε_abc A^b_i Φ^c -/
def covD (W H H1 s c : ℝ) (a : Fin 3) (i : Fin 4) : ℝ :=
  dphi H1 a i + ∑ b, ∑ d, eps a b d * ymA W s c b i * phi H d

/-- D_iΦ^a の表 -/
def covT (W H H1 s : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, 0, W * s * H], ![0, 0, -(W * H), 0], ![0, H1, 0, 0]]

theorem covD_eq (W H H1 s c : ℝ) (a : Fin 3) (i : Fin 4) : covD W H H1 s c a i = covT W H H1 s a i := by
  fin_cases a <;> fin_cases i <;> simp [covD, covT, dphi, phi, ymA, eps, Fin.sum_univ_three]

/-- D_iΦ·D_jΦ -/
def kinT (W H H1 s c : ℝ) (i j : Fin 4) : ℝ := ∑ a, covD W H H1 s c a i * covD W H H1 s c a j

/-- その表 -/
def kinTab (W H H1 s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, H1 ^ 2, 0, 0], ![0, 0, W ^ 2 * H ^ 2, 0], ![0, 0, 0, s ^ 2 * (W ^ 2 * H ^ 2)]]

theorem kinT_eq (W H H1 s c : ℝ) (i j : Fin 4) : kinT W H H1 s c i j = kinTab W H H1 s i j := by
  unfold kinT
  simp only [covD_eq, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [covT, kinTab] <;> ring1

/-- Higgs の応力 T_ij = D_iΦ·D_jΦ − g_ij · ½ g^kl D_kΦ·D_lΦ(ポテンシャル 0) -/
noncomputable def tPhi (gm gi : Fin 4 → Fin 4 → ℝ) (W H H1 s c : ℝ) (i j : Fin 4) : ℝ :=
  kinT W H H1 s c i j - gm i j * (1 / 2 * ∑ k, ∑ l, gi k l * kinT W H H1 s c k l)

/-! ### 4 次元の方程式 -/

/-- √(−g) g^jj ε_abc Φ^b D_jΦ^c(Higgs の流れ) -/
noncomputable def curH (N A R W H Hr s c : ℝ) (a : Fin 3) (j : Fin 4) : ℝ :=
  N * A * R ^ 2 * s * (sphH N A R s j)⁻¹
    * ∑ b, ∑ d, eps a b d * phi H b * covD W H Hr s c d j

/-- √(−g) g^ii D_iΦ^a -/
noncomputable def hUpS (N A R W H Hr s c : ℝ) (a : Fin 3) (i : Fin 4) : ℝ :=
  N * A * R ^ 2 * s * ((sphH N A R s i)⁻¹ * covD W H Hr s c a i)

/-- Higgs の方程式の左辺(実際の微分)。場と計量は t と φ によらないので、微分は r と θ の向きだけ -/
noncomputable def hRes (N A R W H : ℝ → ℝ) (r θ : ℝ) (a : Fin 3) : ℝ :=
  deriv (fun y => hUpS (N y) (A y) (R y) (W y) (H y) (deriv H y) (sin θ) (cos θ) a 1) r
    + deriv (fun t => hUpS (N r) (A r) (R r) (W r) (H r) (deriv H r) (sin t) (cos t) a 2) θ
    + ∑ i, ∑ b, ∑ d, eps a b d * ymA (W r) (sin θ) (cos θ) b i
        * hUpS (N r) (A r) (R r) (W r) (H r) (deriv H r) (sin θ) (cos θ) d i

/-- 応力 T^YM + T^Φ(Higgs のポテンシャル 0) -/
noncomputable def stress (N A R W W1 H H1 s c : ℝ) (i j : Fin 4) : ℝ :=
  ymT (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) (ymF W 0 W1 s c) i j
    + tPhi (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) W H H1 s c i j

/-- 点 r での 4 次元の Einstein–Yang–Mills–Higgs の方程式の全成分。N, A ≠ 0 で場が微分可能なときに意味をもつ -/
def EYMH4 (α2 : ℝ) (N A W H : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ θ, sin θ ≠ 0 →
    (∀ i j, einG N A (fun y => y) r (sin θ) (cos θ) i j
      = 2 * α2 * stress (N r) (A r) r (W r) (deriv W r) (H r) (deriv H r) (sin θ) (cos θ) i j) ∧
    (∀ a j, DyonNeck.ymRes N A (fun y => y) W (fun _ => 0) (fun _ => 0) r θ a j
      = curH (N r) (A r) r (W r) (H r) (deriv H r) (sin θ) (cos θ) a j) ∧
    ∀ a, hRes N A (fun y => y) W H r θ a = 0

set_option maxHeartbeats 1000000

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
    ∑ k, ∑ l, diagInv (sphH N A R u) k l * kinT W H H1 u c k l
      = (A ^ 2)⁻¹ * H1 ^ 2 + 2 * ((R ^ 2)⁻¹ * (W ^ 2 * H ^ 2)) := by
  have h1 : ∀ k, ∑ l, diagInv (sphH N A R u) k l * kinT W H H1 u c k l
      = (sphH N A R u k)⁻¹ * kinTab W H H1 u k k := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [diagInv_diag, kinT_eq]
    · intro l _ hl
      rw [diagInv_offdiag _ (Ne.symm hl), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [Finset.sum_congr rfl fun k _ => h1 k, Fin.sum_univ_four]
  show (-N ^ 2)⁻¹ * 0 + (A ^ 2)⁻¹ * (H1 ^ 2) + (R ^ 2)⁻¹ * (W ^ 2 * H ^ 2)
    + (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (W ^ 2 * H ^ 2)) = _
  have e : (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (W ^ 2 * H ^ 2)) = (R ^ 2)⁻¹ * (W ^ 2 * H ^ 2) := by
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]
  rw [e]; ring

/-- F² -/
theorem ymFsq_static (N A R W W1 u v : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0) :
    ymFsq (diagInv (sphH N A R u)) (ymF W 0 W1 u v)
      = 4 * W1 ^ 2 / (A ^ 2 * R ^ 2) + 2 * (1 - W ^ 2) ^ 2 / R ^ 4 := by
  unfold ymFsq
  have h1 : ∀ i, ∑ j, diagInv (sphH N A R u) i j * ymK (diagInv (sphH N A R u)) (ymF W 0 W1 u v) i j
      = (sphH N A R u i)⁻¹ * kS A R W W1 u i i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [ymK_static N A R W W1 u v hN hA hR hu, diagInv_diag]
    · intro j _ hj
      rw [diagInv_offdiag _ (Ne.symm hj), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_four]
  show (-N ^ 2)⁻¹ * 0 + (A ^ 2)⁻¹ * (2 * W1 ^ 2 / R ^ 2)
    + (R ^ 2)⁻¹ * (W1 ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2)
    + (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (W1 ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2)) = _
  field_simp; ring

/-- 応力の 16 成分 -/
theorem stress_eq (N A R W W1 H H1 u c : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0)
    (i j : Fin 4) : stress N A R W W1 H H1 u c i j = stTab N A R W W1 H H1 u i j := by
  unfold stress ymT tPhi
  rw [ymK_static N A R W W1 u c hN hA hR hu, ymFsq_static N A R W W1 u c hN hA hR hu, kinT_eq,
    kin_sum N A R W H H1 u c hu]
  have z : ∀ x y : ℝ, (0 : ℝ) - 1 / 4 * 0 * x + (0 - 0 * y) = 0 := fun x y => by ring
  fin_cases i <;> fin_cases j
  · show 0 - 1 / 4 * (-N ^ 2) * _ + (0 - (-N ^ 2) * _) = N ^ 2 * _
    field_simp; ring
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · show 2 * W1 ^ 2 / R ^ 2 - 1 / 4 * A ^ 2 * _ + (H1 ^ 2 - A ^ 2 * _) = A ^ 2 * _
    field_simp; ring
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · show W1 ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2 - 1 / 4 * R ^ 2 * _ + (W ^ 2 * H ^ 2 - R ^ 2 * _)
      = (1 - W ^ 2) ^ 2 / (2 * R ^ 2) - R ^ 2 * H1 ^ 2 / (2 * A ^ 2)
    field_simp; ring
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · show u ^ 2 * (W1 ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2) - 1 / 4 * (R ^ 2 * u ^ 2) * _
      + (u ^ 2 * (W ^ 2 * H ^ 2) - R ^ 2 * u ^ 2 * _)
      = u ^ 2 * ((1 - W ^ 2) ^ 2 / (2 * R ^ 2) - R ^ 2 * H1 ^ 2 / (2 * A ^ 2))
    field_simp; ring

/-! ### Yang–Mills と Higgs の全成分 -/

/-- Higgs の流れの表 -/
theorem curH_eq (N A R W H H1 s c : ℝ) (hR : R ≠ 0) (hs : s ≠ 0) (a : Fin 3) (j : Fin 4) :
    curH N A R W H H1 s c a j
      = (![![0, 0, N * A * (W * H ^ 2) * s, 0], ![0, 0, 0, N * A * (W * H ^ 2)], ![0, 0, 0, 0]] :
          Fin 3 → Fin 4 → ℝ) a j := by
  unfold curH
  simp only [covD_eq]
  fin_cases a <;> fin_cases j <;>
    simp [covT, phi, eps, sphH, Fin.sum_univ_three] <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-- √(−g) g^ii D_iΦ^a の表 -/
theorem hUpS_eq (N A R W H H1 s c : ℝ) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) (a : Fin 3) (i : Fin 4) :
    hUpS N A R W H H1 s c a i
      = (![![0, 0, 0, N * A * (W * H)], ![0, 0, -(N * A * (W * H) * s), 0], ![0, N * R ^ 2 * H1 / A * s, 0, 0]] :
          Fin 3 → Fin 4 → ℝ) a i := by
  unfold hUpS
  rw [covD_eq]
  fin_cases a <;> fin_cases i <;>
    simp [covT, sphH] <;>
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
