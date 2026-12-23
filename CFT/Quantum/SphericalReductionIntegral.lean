/-
  鍵 K1（IX.10）：球対称の縮約を、実際の関数の 4 重積分として証明する。

  実関数 N, A, R, W（(t, x) の C² 級の関数、N, A, R > 0）から
    計量 g = −N²dt² + A²dx² + R²(dθ² + sin²θ dφ²)
    ゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ
  を作り、4 次元の作用の密度 √(−det g)(R₄/(16πG) − F²/(4g²)) を次の順に計算する。
  1. 行列式・スカラー曲率 R₄・F² を成分から計算する（`det_sph`、`scalarOf_sphJet`、`ymFsq_general`）。
  2. 2 次元の計量 −N²dt² + A²dx² のスカラー曲率 R₂ も、成分とその偏微分から計算する（`scal2_eq`）。
  3. 各点で、密度 = sin θ/(4π) · { 𝓛₂/(4G) − (∂_t f + ∂_x h)/(2G) }（`dens4_eq`）。ここで Φ = R²、
       𝓛₂ = NA (Φ R₂ + (∇Φ)²/(2Φ) + 2 − 2ℓ²(1 − W²)²/Φ − 4ℓ²(∇W)²)、f = −(A/N)∂_tΦ、h = (N/A)∂_xΦ。
  4. 角度で積分して 4π、(t, x) の長方形で積分し、全微分は発散定理で境界の積分にする（`reduced_action`）。
  W = 0 では 𝓛₂ = NA (Φ R₂ + (∇Φ)²/(2Φ) + U(Φ))、U(Φ) = 2 − 2ℓ²/Φ となる（`lag2_zero`）。
  境界の項は境界での N, A, R と R の 1 階微分だけで決まるので、境界で一致する二つの配位では、
  4 次元の作用の差と S₂ の差が等しい（`reduced_action_difference`）。これが「全微分を落としてよい」の意味である。

  仮定：N, A, R, W は長方形を含む開集合の上で C² 級、N, A, R > 0、G, g ≠ 0、ℓ² = 4πG/g²。
  入力：球対称な計量とゲージ場の形（ansatz）、Einstein–Hilbert と Yang–Mills の作用の形。
-/
import CFT.Quantum.SphericalJetRealization
import CFT.Quantum.SphericalReductionDerivation
import CFT.Quantum.YangMillsAnsatzStress
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace CFT.ReducedAction -- 球対称の縮約（実関数）

open Real Set Filter Topology MeasureTheory CFT.DiagonalMetricCurvature CFT.DAlembert CFT.NeckIsometry
  CFT.YMAnsatz

variable {U : Set (ℝ × ℝ)}

/-! ### F²（N ≠ A を許す） -/

/-- Σ_a F^a_ik F^a_i^k の対角成分の表（定義） -/
noncomputable def kDiag (N A R W Wt Wx u : ℝ) : Fin 4 → ℝ :=
  ![2 * Wt ^ 2 / R ^ 2, 2 * Wx ^ 2 / R ^ 2, -(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2,
    u ^ 2 * (-(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2)]

/-- 計算（中）：対角成分。仮定：N, A, R, sin θ ≠ 0 -/
theorem ymK_diag_general (N A R W Wt Wx u v : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0)
    (i : Fin 4) :
    ymK (diagInv (sphH N A R u)) (ymF W Wt Wx u v) i i = kDiag N A R W Wt Wx u i := by
  have hF : ymF W Wt Wx u v = ymFt W Wt Wx u := by
    funext a i j
    exact ymF_eq W Wt Wx u v a i j
  rw [hF, ymK_diag]
  have hh : ∀ z : ℝ, kDiag N A R W Wt Wx u i = z →
      ∑ a, ∑ k, (sphH N A R u k)⁻¹ * ymFt W Wt Wx u a i k * ymFt W Wt Wx u a i k = z := by
    intro z hz
    rw [← hz]
    fin_cases i <;>
      simp [kDiag, ymFt, sphH, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      first | (field_simp; ring1) | (field_simp; done) | ring1
  exact hh _ rfl

/-- 計算（中）：F² = 4(W_x²/A² − W_t²/N²)/R² + 2(1 − W²)²/R⁴。仮定：N, A, R, sin θ ≠ 0 -/
theorem ymFsq_general (N A R W Wt Wx u v : ℝ) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0) :
    ymFsq (diagInv (sphH N A R u)) (ymF W Wt Wx u v)
      = 4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / N ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4 := by
  have e : ymFsq (diagInv (sphH N A R u)) (ymF W Wt Wx u v)
      = (-N ^ 2)⁻¹ * (2 * Wt ^ 2 / R ^ 2) + (A ^ 2)⁻¹ * (2 * Wx ^ 2 / R ^ 2)
        + (R ^ 2)⁻¹ * (-(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2)
        + (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (-(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2)) := by
    unfold ymFsq
    have h1 : ∀ i, ∑ j, diagInv (sphH N A R u) i j * ymK (diagInv (sphH N A R u)) (ymF W Wt Wx u v) i j
        = (sphH N A R u i)⁻¹ * kDiag N A R W Wt Wx u i := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [ymK_diag_general N A R W Wt Wx u v hN hA hR hu, diagInv_diag]
      · intro j _ hj
        rw [diagInv_offdiag _ (Ne.symm hj), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_four]
    rfl
  have hu2 : (R ^ 2 * u ^ 2)⁻¹ * (u ^ 2 * (-(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2))
      = (R ^ 2)⁻¹ * (-(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2 + (1 - W ^ 2) ^ 2 / R ^ 2) := by
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]
  rw [e, hu2, inv_neg]
  first | ring1 | (field_simp; ring1)

/-! ### 体積要素 -/

/-- 計算（中）：√(−det g) = NAR² sin θ。仮定：N, A, R > 0、sin θ ≥ 0 -/
theorem det_sph (n a r s : ℝ) (hn : 0 < n) (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s) :
    √(-(Matrix.of (diagMetric (sphH n a r s))).det) = n * a * r ^ 2 * s := by
  have e : Matrix.of (diagMetric (sphH n a r s)) = Matrix.diagonal (sphH n a r s) := rfl
  have hd : (Matrix.of (diagMetric (sphH n a r s))).det = -n ^ 2 * a ^ 2 * r ^ 2 * (r ^ 2 * s ^ 2) := by
    rw [e, Matrix.det_diagonal, Fin.prod_univ_four]
    rfl
  have h : -(Matrix.of (diagMetric (sphH n a r s))).det = (n * a * r ^ 2 * s) ^ 2 := by
    rw [hd]
    ring1
  rw [h]
  exact Real.sqrt_sq (mul_nonneg (mul_pos (mul_pos hn ha) (pow_pos hr 2)).le hs)

/-! ### 作用の密度 -/

/-- 4 次元のスカラー曲率（定義）。N, A, R の実際の偏微分から計算する。
    表が計量の成分の偏微分であることは `sphDh_realized`・`sphDdh_realized` -/
noncomputable def scal4 (N A R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  let J := sphJet (N p) (A p) (R p) (sin θ) (cos θ) (pE N p) (pC N p) (pE A p) (pC A p) (pE R p) (pC R p)
    (pE (pE N) p) (pE (pC N) p) (pC (pC N) p) (pE (pE A) p) (pE (pC A) p) (pC (pC A) p)
    (pE (pE R) p) (pE (pC R) p) (pC (pC R) p)
  scalarOf (diagInv (sphH (N p) (A p) (R p) (sin θ))) (ricciOf J.chr2 J.dchr2)

/-- 4 次元の作用の密度 √(−det g)(R₄/(16πG) − F²/(4g²))（定義） -/
noncomputable def dens4 (G g : ℝ) (N A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  √(-(Matrix.of (diagMetric (sphH (N p) (A p) (R p) (sin θ)))).det)
    * (scal4 N A R p θ / (16 * π * G)
      - ymFsq (diagInv (sphH (N p) (A p) (R p) (sin θ))) (ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ))
        / (4 * g ^ 2))

/-- 2 次元の計量 E dt² + H dx² のスカラー曲率（定義）。成分 E, H の実際の偏微分から計算する -/
noncomputable def scalDiag2 (E H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let J := jet2 (E p) (H p) (pE E p) (pC E p) (pE H p) (pC H p) (pE (pE E) p) (pE (pC E) p) (pC (pC E) p)
    (pE (pE H) p) (pE (pC H) p) (pC (pC H) p)
  scalarOf (diagInv ![E p, H p]) (ricciOf J.chr2 J.dchr2)

/-- 2 次元の計量 −N²dt² + A²dx² のスカラー曲率 R₂（定義） -/
noncomputable def scal2 (N A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  scalDiag2 (fun q => -(N q ^ 2)) (fun q => A q ^ 2) p

/-- (∇f)² = −f_t²/N² + f_x²/A²（定義） -/
noncomputable def grad2 (N A f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(pE f p ^ 2 / N p ^ 2) + pC f p ^ 2 / A p ^ 2

/-- Φ = R²（定義） -/
def Phi (R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := R p ^ 2

/-- 縮約した密度 𝓛₂ = NA(ΦR₂ + (∇Φ)²/(2Φ) + 2 − 2ℓ²(1 − W²)²/Φ − 4ℓ²(∇W)²)（定義） -/
noncomputable def lag2 (l : ℝ) (N A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  N p * A p * (Phi R p * scal2 N A p + grad2 N A (Phi R) p / (2 * Phi R p)
    + (2 - 2 * l ^ 2 * (1 - W p ^ 2) ^ 2 / Phi R p) - 4 * l ^ 2 * grad2 N A W p)

/-- 全微分の t 成分 f = −(A/N)∂_tΦ（定義） -/
noncomputable def fluxT (N A R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -(A p / N p) * pE (Phi R) p

/-- 全微分の x 成分 h = (N/A)∂_xΦ（定義） -/
noncomputable def fluxX (N A R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := N p / A p * pC (Phi R) p

/-! ### 偏微分の計算 -/

/-- 補題（軽）：近くで等しい関数の偏微分は等しい -/
theorem pE_congr {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] h) : pE f p = pE h p := by
  show fderiv ℝ f p (1, 0) = fderiv ℝ h p (1, 0)
  rw [e.fderiv_eq]

/-- 補題（軽）：近くで等しい関数の偏微分は等しい -/
theorem pC_congr {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] h) : pC f p = pC h p := by
  show fderiv ℝ f p (0, 1) = fderiv ℝ h p (0, 1)
  rw [e.fderiv_eq]

/-- 補題（中）：f² の 1 階偏微分 -/
theorem partial_sq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    pE (fun q => f q ^ 2) p = 2 * f p * pE f p ∧ pC (fun q => f q ^ 2) p = 2 * f p * pC f p := by
  obtain ⟨t, x⟩ := p
  have e : (fun q => f q ^ 2) = fun q => f q * f q := funext fun q => sq (f q)
  have hd : DifferentiableAt ℝ (fun q => f q * f q) (t, x) := hf.mul hf
  rw [e]
  constructor
  · refine (line_pE hd).unique (((line_pE hf).mul (line_pE hf)).congr_deriv ?_)
    ring1
  · refine (line_pC hd).unique (((line_pC hf).mul (line_pC hf)).congr_deriv ?_)
    ring1

/-- 補題（中）：f² の 2 階偏微分 ∂_t² と ∂_x²。仮定：f は開集合 U の上で C² 級 -/
theorem partial_sq2 (hU : IsOpen U) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    pE (pE fun q => f q ^ 2) p = 2 * (pE f p ^ 2 + f p * pE (pE f) p) ∧
    pC (pC fun q => f q ^ 2) p = 2 * (pC f p ^ 2 + f p * pC (pC f) p) := by
  have h0 := diff_of_C2 hU hf hp
  have hE := diff_of_C1 hU (pE_C1 hU hf) hp
  have hC := diff_of_C1 hU (pC_C1 hU hf) hp
  have eE : (pE fun q => f q ^ 2) =ᶠ[𝓝 p] fun q => 2 * f q * pE f q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (partial_sq (diff_of_C2 hU hf hq)).1
  have eC : (pC fun q => f q ^ 2) =ᶠ[𝓝 p] fun q => 2 * f q * pC f q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (partial_sq (diff_of_C2 hU hf hq)).2
  rw [pE_congr eE, pC_congr eC]
  obtain ⟨t, x⟩ := p
  constructor
  · have hd : DifferentiableAt ℝ (fun q => 2 * f q * pE f q) (t, x) := (h0.const_mul 2).mul hE
    refine (line_pE hd).unique ((((line_pE h0).const_mul 2).mul (line_pE hE)).congr_deriv ?_)
    ring1
  · have hd : DifferentiableAt ℝ (fun q => 2 * f q * pC f q) (t, x) := (h0.const_mul 2).mul hC
    refine (line_pC hd).unique ((((line_pC h0).const_mul 2).mul (line_pC hC)).congr_deriv ?_)
    ring1

/-- 補題（中）：Φ = R² は C² 級 -/
theorem Phi_C2 {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R U) : ContDiffOn ℝ 2 (Phi R) U := hR.pow 2

/-- 補題（中）：流れ f, h の発散の値。仮定：C² 級、N, A ≠ 0 -/
theorem flux_partials (hU : IsOpen U) {N A R : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : N p ≠ 0) (hA0 : A p ≠ 0) :
    pE (fluxT N A R) p = -((pE A p * N p - A p * pE N p) / N p ^ 2 * (2 * R p * pE R p)
        + A p / N p * (2 * (pE R p ^ 2 + R p * pE (pE R) p))) ∧
    pC (fluxX N A R) p = (pC N p * A p - N p * pC A p) / A p ^ 2 * (2 * R p * pC R p)
        + N p / A p * (2 * (pC R p ^ 2 + R p * pC (pC R) p)) := by
  have dN := diff_of_C2 hU hN hp
  have dA := diff_of_C2 hU hA hp
  have dR := diff_of_C2 hU hR hp
  have dE := diff_of_C1 hU (pE_C1 hU (Phi_C2 hR)) hp
  have dC := diff_of_C1 hU (pC_C1 hU (Phi_C2 hR)) hp
  have s1 : pE (Phi R) p = 2 * R p * pE R p := (partial_sq dR).1
  have s2 : pC (Phi R) p = 2 * R p * pC R p := (partial_sq dR).2
  have s3 : pE (pE (Phi R)) p = 2 * (pE R p ^ 2 + R p * pE (pE R) p) := (partial_sq2 hU hR hp).1
  have s4 : pC (pC (Phi R)) p = 2 * (pC R p ^ 2 + R p * pC (pC R) p) := (partial_sq2 hU hR hp).2
  rw [← s1, ← s2, ← s3, ← s4]
  have qT : DifferentiableAt ℝ (fun q => A q / N q) p :=
    ((hA.contDiffAt (hU.mem_nhds hp)).div (hN.contDiffAt (hU.mem_nhds hp)) hN0).differentiableAt (by norm_num)
  have qX : DifferentiableAt ℝ (fun q => N q / A q) p :=
    ((hN.contDiffAt (hU.mem_nhds hp)).div (hA.contDiffAt (hU.mem_nhds hp)) hA0).differentiableAt (by norm_num)
  obtain ⟨t, x⟩ := p
  constructor
  · have hd : DifferentiableAt ℝ (fluxT N A R) (t, x) := (qT.neg).mul dE
    have h : HasDerivAt (fun s : ℝ => -(A (s, x) / N (s, x)) * pE (Phi R) (s, x))
        (-((pE A (t, x) * N (t, x) - A (t, x) * pE N (t, x)) / N (t, x) ^ 2) * pE (Phi R) (t, x)
          + -(A (t, x) / N (t, x)) * pE (pE (Phi R)) (t, x)) t :=
      (((line_pE dA).div (line_pE dN) hN0).neg).mul (line_pE dE)
    rw [(line_pE hd).unique h]
    ring1
  · have hd : DifferentiableAt ℝ (fluxX N A R) (t, x) := qX.mul dC
    have h : HasDerivAt (fun s : ℝ => N (t, s) / A (t, s) * pC (Phi R) (t, s))
        ((pC N (t, x) * A (t, x) - N (t, x) * pC A (t, x)) / A (t, x) ^ 2 * pC (Phi R) (t, x)
          + N (t, x) / A (t, x) * pC (pC (Phi R)) (t, x)) x :=
      ((line_pC dN).div (line_pC dA) hA0).mul (line_pC dC)
    exact (line_pC hd).unique h

/-! ### 各点の恒等式 -/

/-- 計算（中）：2 次元のスカラー曲率の表の値 -/
theorem alg_scal2 (N A Nt Nx At Ax Nxx Att Ntt Ntx Atx Axx : ℝ) (hN0 : N ≠ 0) (hA0 : A ≠ 0) :
    ric2Num (-(N ^ 2)) (A ^ 2) (-(2 * N * Nt)) (-(2 * N * Nx)) (2 * A * At) (2 * A * Ax) Ntt Ntx
        (-(2 * (Nx ^ 2 + N * Nxx))) (2 * (At ^ 2 + A * Att)) Atx Axx / (2 * (-(N ^ 2)) ^ 2 * (A ^ 2) ^ 2)
      = 2 * N⁻¹ * A⁻¹ * (Att * N⁻¹ - At * Nt * N⁻¹ ^ 2 - Nxx * A⁻¹ + Nx * Ax * A⁻¹ ^ 2) := by
  have hN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  unfold ric2Num
  linear_combination (-2*A*A⁻¹^4*N⁻¹*(A^2*At*Nt*N⁻¹^2 - A^2*Att*N*N⁻¹^2 - A^2*Att*N⁻¹ + A*N^2*Nxx*N⁻¹^2 + A*N*Nxx*N⁻¹ + A*Nxx -
    Ax*N^2*Nx*N⁻¹^2 - Ax*N*Nx*N⁻¹ - Ax*Nx)) * hN + (-2*A⁻¹*N⁻¹*(A^2*At*Nt*A⁻¹^2*N⁻¹^2 - A^2*Att*A⁻¹^2*N⁻¹ +
    A*At*Nt*A⁻¹*N⁻¹^2 - A*Att*A⁻¹*N⁻¹ + A*Nxx*A⁻¹^2 + At*Nt*N⁻¹^2 - Att*N⁻¹ - Ax*Nx*A⁻¹^2 + Nxx*A⁻¹)) * hA

/-- 補題（中）：R₂ = (2/NA)(∂_t(A_t/N) − ∂_x(N_x/A)) の展開形。仮定：C² 級、N, A ≠ 0 -/
theorem scal2_eq (hU : IsOpen U) {N A : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : N p ≠ 0) (hA0 : A p ≠ 0) :
    scal2 N A p = 2 * (N p)⁻¹ * (A p)⁻¹ * (pE (pE A) p * (N p)⁻¹ - pE A p * pE N p * (N p)⁻¹ ^ 2
      - pC (pC N) p * (A p)⁻¹ + pC N p * pC A p * (A p)⁻¹ ^ 2) := by
  have hE0 : -(N p ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hN0)
  have hH0 : A p ^ 2 ≠ 0 := pow_ne_zero 2 hA0
  have h : scal2 N A p = _ := scalarOf_jet2 _ _ _ _ _ _ _ _ _ _ _ _ hE0 hH0
  rw [h]
  have dN := diff_of_C2 hU hN hp
  have dA := diff_of_C2 hU hA hp
  have fC : (pC fun q => -(N q ^ 2)) = fun q => -(pC (fun r => N r ^ 2) q) := funext fun q => pC_neg _ q
  rw [pE_neg (fun q => N q ^ 2) p, pC_neg (fun q => N q ^ 2) p, fC, pC_neg (pC fun r => N r ^ 2) p,
    (partial_sq dN).1, (partial_sq dN).2, (partial_sq2 hU hN hp).2, (partial_sq dA).1, (partial_sq dA).2,
    (partial_sq2 hU hA hp).1]
  exact alg_scal2 _ _ _ _ _ _ _ _ _ _ _ _ hN0 hA0

/-- 計算（重）：4 次元と 2 次元の曲率の関係の分子
    NAR² R₄ = NA(R²R₂ + 2 + 2(−R_t²/N² + R_x²/A²)) − 2(∂_t f + ∂_x h) -/
theorem alg_grav (N A R Nt Nx At Ax Rt Rx Nxx Att Rtt Rxx : ℝ) (hN0 : N ≠ 0) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    N * A * R ^ 2 * (2 * (A ^ 3 * N ^ 3 + 2 * A ^ 3 * N * R * Rtt + A ^ 3 * N * Rt ^ 2
            - 2 * A ^ 3 * Nt * R * Rt + 2 * A ^ 2 * At * N * R * Rt
            - A ^ 2 * At * Nt * R ^ 2 + A ^ 2 * Att * N * R ^ 2
            - 2 * A * N ^ 3 * R * Rxx - A * N ^ 3 * Rx ^ 2
            - 2 * A * N ^ 2 * Nx * R * Rx - A * N ^ 2 * Nxx * R ^ 2
            + 2 * Ax * N ^ 3 * R * Rx + Ax * N ^ 2 * Nx * R ^ 2)
          / (A ^ 3 * N ^ 3 * R ^ 2))
      = N * A * (R ^ 2 * (2 * N⁻¹ * A⁻¹ * (Att * N⁻¹ - At * Nt * N⁻¹ ^ 2 - Nxx * A⁻¹ + Nx * Ax * A⁻¹ ^ 2))
          + 2 + 2 * (-(Rt ^ 2 * N⁻¹ ^ 2) + Rx ^ 2 * A⁻¹ ^ 2))
        - 2 * (-((At * N - A * Nt) / N ^ 2 * (2 * R * Rt) + A / N * (2 * (Rt ^ 2 + R * Rtt)))
          + ((Nx * A - N * Ax) / A ^ 2 * (2 * R * Rx) + N / A * (2 * (Rx ^ 2 + R * Rxx)))) := by
  have hN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (2*(A^4*N^3*R^2*A⁻¹^3*N⁻¹^2*R⁻¹^2 + A^4*N^2*R^2*A⁻¹^3*N⁻¹*R⁻¹^2 + 2*A^4*N*R^3*Rtt*A⁻¹^3*N⁻¹^2*R⁻¹^2 +
    A^4*N*R^2*Rt^2*A⁻¹^3*N⁻¹^2*R⁻¹^2 + A^4*N*R^2*A⁻¹^3*R⁻¹^2 - 2*A^4*Nt*R^3*Rt*A⁻¹^3*N⁻¹^2*R⁻¹^2 +
    2*A^4*R^3*Rtt*A⁻¹^3*N⁻¹*R⁻¹^2 + A^4*R^2*Rt^2*A⁻¹^3*N⁻¹*R⁻¹^2 + 2*A^3*At*N*R^3*Rt*A⁻¹^3*N⁻¹^2*R⁻¹^2 -
    A^3*At*Nt*R^4*A⁻¹^3*N⁻¹^2*R⁻¹^2 + 2*A^3*At*R^3*Rt*A⁻¹^3*N⁻¹*R⁻¹^2 + A^3*Att*N*R^4*A⁻¹^3*N⁻¹^2*R⁻¹^2 +
    A^3*Att*R^4*A⁻¹^3*N⁻¹*R⁻¹^2 - 2*A^2*N^3*R^3*Rxx*A⁻¹^3*N⁻¹^2*R⁻¹^2 - A^2*N^3*R^2*Rx^2*A⁻¹^3*N⁻¹^2*R⁻¹^2 -
    2*A^2*N^2*Nx*R^3*Rx*A⁻¹^3*N⁻¹^2*R⁻¹^2 - A^2*N^2*Nxx*R^4*A⁻¹^3*N⁻¹^2*R⁻¹^2 - 2*A^2*N^2*R^3*Rxx*A⁻¹^3*N⁻¹*R⁻¹^2
    - A^2*N^2*R^2*Rx^2*A⁻¹^3*N⁻¹*R⁻¹^2 - 2*A^2*N*Nx*R^3*Rx*A⁻¹^3*N⁻¹*R⁻¹^2 - A^2*N*Nxx*R^4*A⁻¹^3*N⁻¹*R⁻¹^2 -
    2*A^2*N*R^3*Rxx*A⁻¹^3*R⁻¹^2 - A^2*N*R^2*Rx^2*A⁻¹^3*R⁻¹^2 - 2*A^2*Nx*R^3*Rx*A⁻¹^3*R⁻¹^2 -
    A^2*Nxx*R^4*A⁻¹^3*R⁻¹^2 + A*At*Nt*R^2*A⁻¹*N⁻¹^2 - A*Att*R^2*A⁻¹*N⁻¹ + 2*A*Ax*N^3*R^3*Rx*A⁻¹^3*N⁻¹^2*R⁻¹^2 +
    A*Ax*N^2*Nx*R^4*A⁻¹^3*N⁻¹^2*R⁻¹^2 + 2*A*Ax*N^2*R^3*Rx*A⁻¹^3*N⁻¹*R⁻¹^2 + A*Ax*N*Nx*R^4*A⁻¹^3*N⁻¹*R⁻¹^2 +
    2*A*Ax*N*R^3*Rx*A⁻¹^3*R⁻¹^2 + A*Ax*Nx*R^4*A⁻¹^3*R⁻¹^2 - A*Ax*Nx*R^2*A⁻¹^3 + A*Nxx*R^2*A⁻¹^2 + A*Rt^2*N⁻¹ -
    2*At*R*Rt*N⁻¹)) * hN + (2*(A^3*N*R^2*A⁻¹^2*R⁻¹^2 - 2*A^3*Nt*R^3*Rt*A⁻¹^2*N⁻¹^2*R⁻¹^2 +
    2*A^3*R^3*Rtt*A⁻¹^2*N⁻¹*R⁻¹^2 + A^3*R^2*Rt^2*A⁻¹^2*N⁻¹*R⁻¹^2 - A^2*At*Nt*R^4*A⁻¹^2*N⁻¹^2*R⁻¹^2 +
    2*A^2*At*R^3*Rt*A⁻¹^2*N⁻¹*R⁻¹^2 + A^2*Att*R^4*A⁻¹^2*N⁻¹*R⁻¹^2 + A^2*N*R^2*A⁻¹*R⁻¹^2 -
    2*A^2*Nt*R^3*Rt*A⁻¹*N⁻¹^2*R⁻¹^2 + 2*A^2*R^3*Rtt*A⁻¹*N⁻¹*R⁻¹^2 + A^2*R^2*Rt^2*A⁻¹*N⁻¹*R⁻¹^2 -
    A*At*Nt*R^4*A⁻¹*N⁻¹^2*R⁻¹^2 + 2*A*At*R^3*Rt*A⁻¹*N⁻¹*R⁻¹^2 + A*Att*R^4*A⁻¹*N⁻¹*R⁻¹^2 -
    2*A*N*R^3*Rxx*A⁻¹^2*R⁻¹^2 - A*N*R^2*Rx^2*A⁻¹^2*R⁻¹^2 + A*N*R^2*R⁻¹^2 - 2*A*Nt*R^3*Rt*N⁻¹^2*R⁻¹^2 -
    2*A*Nx*R^3*Rx*A⁻¹^2*R⁻¹^2 - A*Nxx*R^4*A⁻¹^2*R⁻¹^2 + 2*A*R^3*Rtt*N⁻¹*R⁻¹^2 + A*R^2*Rt^2*N⁻¹*R⁻¹^2 -
    At*Nt*R^4*N⁻¹^2*R⁻¹^2 + At*Nt*R^2*N⁻¹^2 + 2*At*R^3*Rt*N⁻¹*R⁻¹^2 + Att*R^4*N⁻¹*R⁻¹^2 - Att*R^2*N⁻¹ +
    2*Ax*N*R^3*Rx*A⁻¹^2*R⁻¹^2 + Ax*Nx*R^4*A⁻¹^2*R⁻¹^2 - Ax*Nx*R^2*A⁻¹^2 - 2*N*R^3*Rxx*A⁻¹*R⁻¹^2 -
    N*R^2*Rx^2*A⁻¹*R⁻¹^2 - N*Rx^2*A⁻¹ - 2*Nx*R^3*Rx*A⁻¹*R⁻¹^2 + 2*Nx*R*Rx*A⁻¹ - Nxx*R^4*A⁻¹*R⁻¹^2 + Nxx*R^2*A⁻¹))
    * hA + (2*(R*R⁻¹ + 1)*(A*N - 2*A*Nt*R*Rt*N⁻¹^2 + 2*A*R*Rtt*N⁻¹ + A*Rt^2*N⁻¹ - At*Nt*R^2*N⁻¹^2 + 2*At*R*Rt*N⁻¹
    + Att*R^2*N⁻¹ + 2*Ax*N*R*Rx*A⁻¹^2 + Ax*Nx*R^2*A⁻¹^2 - 2*N*R*Rxx*A⁻¹ - N*Rx^2*A⁻¹ - 2*Nx*R*Rx*A⁻¹ -
    Nxx*R^2*A⁻¹)) * hR

/-- 計算（中）：NAR² F² = NA(4(∇W)² + 2(1 − W²)²/R²) -/
theorem alg_ym (N A R W Wt Wx : ℝ) (hR0 : R ≠ 0) :
    N * A * R ^ 2 * (4 * (Wx ^ 2 / A ^ 2 - Wt ^ 2 / N ^ 2) / R ^ 2 + 2 * (1 - W ^ 2) ^ 2 / R ^ 4)
      = N * A * (4 * (-(Wt ^ 2 / N ^ 2) + Wx ^ 2 / A ^ 2) + 2 * (1 - W ^ 2) ^ 2 / R ^ 2) := by
  have hR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (2*A*N*(R*R⁻¹ + 1)*(W^4*R⁻¹^2 - 2*W^2*R⁻¹^2 - 2*Wt^2*N⁻¹^2 + 2*Wx^2*A⁻¹^2 + R⁻¹^2)) * hR

/-- 計算（中）：(∇Φ)²/(2Φ) = 2(−R_t²/N² + R_x²/A²)、Φ = R² -/
theorem alg_kin (N A R Rt Rx : ℝ) (hR0 : R ≠ 0) :
    (-((2 * R * Rt) ^ 2 / N ^ 2) + (2 * R * Rx) ^ 2 / A ^ 2) / (2 * R ^ 2)
      = 2 * (-(Rt ^ 2 * N⁻¹ ^ 2) + Rx ^ 2 * A⁻¹ ^ 2) := by
  have hR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  linear_combination (-2*(R*R⁻¹ + 1)*(Rt*N⁻¹ - Rx*A⁻¹)*(Rt*N⁻¹ + Rx*A⁻¹)) * hR

/-- 計算（中）：係数 1/(16πG)、1/(4g²)、ℓ² = 4πG/g² の組み合わせ -/
theorem alg_coeff (G g l V X Y L0 Z D s : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    (hX : V * X = L0 - 2 * D) (hY : V * Y = Z) :
    V * s * (X / (16 * π * G) - Y / (4 * g ^ 2))
      = s * (1 / (4 * π) * (1 / (4 * G) * (L0 - l ^ 2 * Z) - 1 / (2 * G) * D)) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have key : l ^ 2 / (16 * π * G) = 1 / (4 * g ^ 2) := by
    rw [hl, div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hg) (mul_ne_zero (mul_ne_zero (by norm_num) hp) hG))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hg))]
    ring1
  linear_combination (s / (16 * π * G)) * hX - (s / (4 * g ^ 2)) * hY + (s * Z) * key

/-- 定理（重）：4 次元の作用の密度は sin θ と、角度によらない量の積になる。
    密度 = sin θ · (1/4π){𝓛₂/(4G) − (∂_t f + ∂_x h)/(2G)}。
    仮定：N, A, R, W は開集合 U で C² 級、N, A, R > 0、0 ≤ θ ≤ π、ℓ² = 4πG/g² -/
theorem dens4_eq (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    {N A R : ℝ × ℝ → ℝ} (W : ℝ × ℝ → ℝ) (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : 0 < N p) (hA0 : 0 < A p) (hR0 : 0 < R p)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    dens4 G g N A R W p θ = sin θ * (1 / (4 * π) * (1 / (4 * G) * lag2 l N A R W p
      - 1 / (2 * G) * (pE (fluxT N A R) p + pC (fluxX N A R) p))) := by
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h1
  unfold dens4
  rw [det_sph _ _ _ _ hN0 hA0 hR0 hs0]
  by_cases hs : sin θ = 0
  · rw [hs]
    ring1
  have h4 : scal4 N A R p θ = _ := scalarOf_sphJet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN0.ne' hA0.ne'
    hR0.ne' hs
  have hF := ymFsq_general (N p) (A p) (R p) (W p) (pE W p) (pC W p) (sin θ) (cos θ) hN0.ne' hA0.ne' hR0.ne' hs
  have dR := diff_of_C2 hU hR hp
  obtain ⟨f1, f2⟩ := flux_partials hU hN hA hR hp hN0.ne' hA0.ne'
  have s1 : pE (Phi R) p = 2 * R p * pE R p := (partial_sq dR).1
  have s2 : pC (Phi R) p = 2 * R p * pC R p := (partial_sq dR).2
  have hk : grad2 N A (Phi R) p / (2 * Phi R p)
      = 2 * (-(pE R p ^ 2 * (N p)⁻¹ ^ 2) + pC R p ^ 2 * (A p)⁻¹ ^ 2) := by
    unfold grad2
    rw [s1, s2]
    exact alg_kin (N p) (A p) (R p) (pE R p) (pC R p) hR0.ne'
  have hX : N p * A p * R p ^ 2 * scal4 N A R p θ
      = N p * A p * (Phi R p * scal2 N A p + grad2 N A (Phi R) p / (2 * Phi R p) + 2)
        - 2 * (pE (fluxT N A R) p + pC (fluxX N A R) p) := by
    rw [h4, hk, f1, f2, scal2_eq hU hN hA hp hN0.ne' hA0.ne', show Phi R p = R p ^ 2 from rfl]
    have k := alg_grav (N p) (A p) (R p) (pE N p) (pC N p) (pE A p) (pC A p) (pE R p) (pC R p) (pC (pC N) p)
      (pE (pE A) p) (pE (pE R) p) (pC (pC R) p) hN0.ne' hA0.ne' hR0.ne'
    linear_combination k
  have hY := alg_ym (N p) (A p) (R p) (W p) (pE W p) (pC W p) hR0.ne'
  rw [← hF] at hY
  rw [alg_coeff G g l _ _ _ _ _ _ (sin θ) hG hg hl hX hY]
  unfold lag2 grad2 Phi
  ring1

/-! ### 積分 -/

/-- 補題（中）：長方形の上の連続関数の累次積分は、直積の上の積分に等しい -/
theorem box_integral {F : ℝ × ℝ → ℝ} {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hF : ContinuousOn F (Icc t0 t1 ×ˢ Icc x0 x1)) :
    IntegrableOn F (Ioc t0 t1 ×ˢ Ioc x0 x1) ∧
    ∫ t in t0..t1, ∫ x in x0..x1, F (t, x) = ∫ z in Ioc t0 t1 ×ˢ Ioc x0 x1, F z := by
  have hi : IntegrableOn F (Ioc t0 t1 ×ˢ Ioc x0 x1) :=
    (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hi, ?_⟩
  have h : ∫ z in Ioc t0 t1 ×ˢ Ioc x0 x1, F z = ∫ t in Ioc t0 t1, ∫ x in Ioc x0 x1, F (t, x) :=
    setIntegral_prod F hi
  rw [h]
  simp only [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hx]

/-- 補題（中）：連続関数の累次積分の差 -/
theorem box_integral_sub {F H : ℝ × ℝ → ℝ} {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hF : ContinuousOn F (Icc t0 t1 ×ˢ Icc x0 x1)) (hH : ContinuousOn H (Icc t0 t1 ×ˢ Icc x0 x1)) :
    ∫ t in t0..t1, ∫ x in x0..x1, (F (t, x) - H (t, x))
      = (∫ t in t0..t1, ∫ x in x0..x1, F (t, x)) - ∫ t in t0..t1, ∫ x in x0..x1, H (t, x) := by
  obtain ⟨i1, e1⟩ := box_integral ht hx hF
  obtain ⟨i2, e2⟩ := box_integral ht hx hH
  have e3 := (box_integral ht hx (hF.sub hH)).2
  rw [e1, e2, ← integral_sub i1 i2]
  exact e3

/-- 補題（軽）：密度の連続性の代数の部分 -/
theorem cont_expr {K : Set (ℝ × ℝ)} (l : ℝ) {N A R W iN iA iR Nt Nx At Ax Rt Rx Wt Wx Nxx Att : ℝ × ℝ → ℝ}
    (h1 : ContinuousOn N K) (h2 : ContinuousOn A K) (h3 : ContinuousOn R K) (h4 : ContinuousOn W K)
    (h5 : ContinuousOn iN K) (h6 : ContinuousOn iA K) (h7 : ContinuousOn iR K) (h8 : ContinuousOn Nt K)
    (h9 : ContinuousOn Nx K) (h10 : ContinuousOn At K) (h11 : ContinuousOn Ax K) (h12 : ContinuousOn Rt K)
    (h13 : ContinuousOn Rx K) (h14 : ContinuousOn Wt K) (h15 : ContinuousOn Wx K) (h16 : ContinuousOn Nxx K)
    (h17 : ContinuousOn Att K) :
    ContinuousOn (fun p => N p * A p * (R p ^ 2 * (2 * iN p * iA p * (Att p * iN p - At p * Nt p * iN p ^ 2
        - Nxx p * iA p + Nx p * Ax p * iA p ^ 2)) + 2 * (-(Rt p ^ 2 * iN p ^ 2) + Rx p ^ 2 * iA p ^ 2)
      + (2 - 2 * l ^ 2 * (1 - W p ^ 2) ^ 2 * iR p ^ 2)
      - 4 * l ^ 2 * (-(Wt p ^ 2 * iN p ^ 2) + Wx p ^ 2 * iA p ^ 2))) K := by
  fun_prop

/-- 補題（中）：𝓛₂ は U の上で連続。仮定：C² 級、N, A, R > 0 -/
theorem lag2_cont (hU : IsOpen U) (l : ℝ) {N A R W : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U)
    (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U)
    (hN0 : ∀ p ∈ U, 0 < N p) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p) :
    ContinuousOn (lag2 l N A R W) U := by
  have iN : ContinuousOn (fun p => (N p)⁻¹) U := hN.continuousOn.inv₀ fun p hp => (hN0 p hp).ne'
  have iA : ContinuousOn (fun p => (A p)⁻¹) U := hA.continuousOn.inv₀ fun p hp => (hA0 p hp).ne'
  have iR : ContinuousOn (fun p => (R p)⁻¹) U := hR.continuousOn.inv₀ fun p hp => (hR0 p hp).ne'
  have c1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContinuousOn (pE f) U := fun hf => (pE_C1 hU hf).continuousOn
  have c2 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → ContinuousOn (pC f) U := fun hf => (pC_C1 hU hf).continuousOn
  refine (cont_expr l hN.continuousOn hA.continuousOn hR.continuousOn hW.continuousOn iN iA iR (c1 hN) (c2 hN)
    (c1 hA) (c2 hA) (c1 hR) (c2 hR) (c1 hW) (c2 hW) (pC_cont hU (pC_C1 hU hN))
    (pE_cont hU (pE_C1 hU hA))).congr ?_
  intro p hp
  have dR := diff_of_C2 hU hR hp
  have s1 : pE (Phi R) p = 2 * R p * pE R p := (partial_sq dR).1
  have s2 : pC (Phi R) p = 2 * R p * pC R p := (partial_sq dR).2
  have hk : grad2 N A (Phi R) p / (2 * Phi R p)
      = 2 * (-(pE R p ^ 2 * (N p)⁻¹ ^ 2) + pC R p ^ 2 * (A p)⁻¹ ^ 2) := by
    unfold grad2
    rw [s1, s2]
    exact alg_kin (N p) (A p) (R p) (pE R p) (pC R p) (hR0 p hp).ne'
  show lag2 l N A R W p = _
  unfold lag2
  rw [hk, scal2_eq hU hN hA hp (hN0 p hp).ne' (hA0 p hp).ne']
  unfold grad2 Phi
  ring1

/-- 補題（中）：流れ f, h は C¹ 級。仮定：C² 級、N, A > 0 -/
theorem flux_C1 (hU : IsOpen U) {N A R : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hR : ContDiffOn ℝ 2 R U) (hN0 : ∀ p ∈ U, 0 < N p) (hA0 : ∀ p ∈ U, 0 < A p) :
    ContDiffOn ℝ 1 (fluxT N A R) U ∧ ContDiffOn ℝ 1 (fluxX N A R) U := by
  have n1 : ContDiffOn ℝ 1 N U := hN.of_le (by norm_num)
  have a1 : ContDiffOn ℝ 1 A U := hA.of_le (by norm_num)
  exact ⟨((a1.div n1 fun p hp => (hN0 p hp).ne').neg).mul (pE_C1 hU (Phi_C2 hR)),
    (n1.div a1 fun p hp => (hA0 p hp).ne').mul (pC_C1 hU (Phi_C2 hR))⟩

/-- 縮約した作用 S₂ = (1/4G)∫∫ 𝓛₂ dx dt（定義） -/
noncomputable def S2 (G l : ℝ) (N A R W : ℝ × ℝ → ℝ) (t0 t1 x0 x1 : ℝ) : ℝ :=
  1 / (4 * G) * ∫ t in t0..t1, ∫ x in x0..x1, lag2 l N A R W (t, x)

/-- 4 次元の作用 S₄ = ∫ √(−det g)(R₄/(16πG) − F²/(4g²)) dθ dφ dx dt（定義） -/
noncomputable def S4 (G g : ℝ) (N A R W : ℝ × ℝ → ℝ) (t0 t1 x0 x1 : ℝ) : ℝ :=
  ∫ t in t0..t1, ∫ x in x0..x1, ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, dens4 G g N A R W (t, x) θ

/-- 境界の積分（定義）：∮ = ∫(h|_{x₁} − h|_{x₀})dt + ∫(f|_{t₁} − f|_{t₀})dx。
    f = −(A/N)∂_tΦ、h = (N/A)∂_xΦ -/
noncomputable def bdry (N A R : ℝ × ℝ → ℝ) (t0 t1 x0 x1 : ℝ) : ℝ :=
  (((∫ t in t0..t1, fluxX N A R (t, x1)) - ∫ t in t0..t1, fluxX N A R (t, x0))
    + ∫ x in x0..x1, fluxT N A R (t1, x)) - ∫ x in x0..x1, fluxT N A R (t0, x)

/-- IX.10（定理・重）：S₄ = S₂ − (1/2G)∮。4 次元の Einstein–Yang–Mills の作用の 4 重積分は、
    2 次元のディラトン重力の作用と境界の積分に分かれる。
    仮定：N, A, R, W は長方形を含む開集合 U で C² 級、N, A, R > 0、G, g ≠ 0、ℓ² = 4πG/g² -/
theorem reduced_action (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    {N A R W : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U)
    (hW : ContDiffOn ℝ 2 W U) (hN0 : ∀ p ∈ U, 0 < N p) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p)
    {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1) (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U) :
    S4 G g N A R W t0 t1 x0 x1 = S2 G l N A R W t0 t1 x0 x1 - 1 / (2 * G) * bdry N A R t0 t1 x0 x1 := by
  have hpi := Real.pi_pos
  -- 角度の積分
  have ang : ∀ p ∈ U, (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, dens4 G g N A R W p θ)
      = 1 / (4 * G) * lag2 l N A R W p - 1 / (2 * G) * (pE (fluxT N A R) p + pC (fluxX N A R) p) := by
    intro p hp
    have h1 : (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, dens4 G g N A R W p θ)
        = ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, sin θ * (1 / (4 * π) * (1 / (4 * G) * lag2 l N A R W p
          - 1 / (2 * G) * (pE (fluxT N A R) p + pC (fluxX N A R) p))) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le hpi.le] at hθ
      exact dens4_eq hU G g l hG hg hl W hN hA hR hp (hN0 p hp) (hA0 p hp) (hR0 p hp) θ hθ.1 hθ.2
    rw [h1, CFT.SphericalReductionDerivation.angle_integral_sin_mul_const, ← mul_assoc,
      mul_one_div_cancel (mul_ne_zero four_ne_zero hpi.ne'), one_mul]
  -- (t, x) の積分に直す
  have h2 : S4 G g N A R W t0 t1 x0 x1 = ∫ t in t0..t1, ∫ x in x0..x1,
      (1 / (4 * G) * lag2 l N A R W (t, x)
        - 1 / (2 * G) * (pE (fluxT N A R) (t, x) + pC (fluxX N A R) (t, x))) := by
    refine intervalIntegral.integral_congr fun t htt => ?_
    refine intervalIntegral.integral_congr fun x hxx => ?_
    rw [uIcc_of_le ht] at htt
    rw [uIcc_of_le hx] at hxx
    exact ang (t, x) (hK ⟨htt, hxx⟩)
  obtain ⟨cT, cX⟩ := flux_C1 hU hN hA hR hN0 hA0
  have kL : ContinuousOn (fun p => 1 / (4 * G) * lag2 l N A R W p) (Icc t0 t1 ×ˢ Icc x0 x1) :=
    continuousOn_const.mul ((lag2_cont hU l hN hA hR hW hN0 hA0 hR0).mono hK)
  have kD0 : ContinuousOn (fun p => pE (fluxT N A R) p + pC (fluxX N A R) p) (Icc t0 t1 ×ˢ Icc x0 x1) :=
    ((pE_cont hU cT).add (pC_cont hU cX)).mono hK
  have kD : ContinuousOn (fun p => 1 / (2 * G) * (pE (fluxT N A R) p + pC (fluxX N A R) p))
      (Icc t0 t1 ×ˢ Icc x0 x1) := continuousOn_const.mul kD0
  have h3 := box_integral_sub ht hx kL kD
  -- 発散定理
  have hdiv : (∫ t in t0..t1, ∫ x in x0..x1, (pE (fluxT N A R) (t, x) + pC (fluxX N A R) (t, x)))
      = bdry N A R t0 t1 x0 x1 := by
    have hint : IntegrableOn (fun p => pE (fluxT N A R) p + pC (fluxX N A R) p) (uIcc t0 t1 ×ˢ uIcc x0 x1) := by
      rw [uIcc_of_le ht, uIcc_of_le hx]
      exact kD0.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hin : ∀ p ∈ Ioo (min t0 t1) (max t0 t1) ×ˢ Ioo (min x0 x1) (max x0 x1) \ (∅ : Set (ℝ × ℝ)), p ∈ U := by
      intro p hp
      have h := hp.1
      rw [min_eq_left ht, max_eq_right ht, min_eq_left hx, max_eq_right hx] at h
      exact hK ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    exact integral2_divergence_prod_of_hasFDerivWithinAt_off_countable (fluxT N A R) (fluxX N A R)
      (fderiv ℝ (fluxT N A R)) (fderiv ℝ (fluxX N A R)) t0 x0 t1 x1 ∅ countable_empty
      (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact cT.continuousOn.mono hK)
      (by rw [uIcc_of_le ht, uIcc_of_le hx]; exact cX.continuousOn.mono hK)
      (fun p hp => (diff_of_C1 hU cT (hin p hp)).hasFDerivAt)
      (fun p hp => (diff_of_C1 hU cX (hin p hp)).hasFDerivAt) hint
  rw [h2, h3]
  simp only [intervalIntegral.integral_const_mul]
  rw [hdiv]
  rfl

/-- 定理（軽）：W = 0 では 𝓛₂ = NA(ΦR₂ + (∇Φ)²/(2Φ) + U(Φ))、U(Φ) = 2 − 2ℓ²/Φ -/
theorem lag2_zero (l : ℝ) (N A R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lag2 l N A R (fun _ => 0) p = N p * A p * (Phi R p * scal2 N A p + grad2 N A (Phi R) p / (2 * Phi R p)
      + CFT.JT.U l (Phi R p)) := by
  have h : grad2 N A (fun _ => 0) p = 0 := by
    unfold grad2
    rw [pE_const, pC_const]
    ring1
  unfold lag2
  rw [h]
  unfold CFT.JT.U
  ring1

/-- 補題（中）：境界の積分は、境界での N, A, R と R の 1 階微分だけで決まる -/
theorem bdry_congr (hU : IsOpen U) {N A R N' A' R' : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R U)
    (hR' : ContDiffOn ℝ 2 R' U) {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U)
    (hb : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, (p.1 = t0 ∨ p.1 = t1 ∨ p.2 = x0 ∨ p.2 = x1) →
      N p = N' p ∧ A p = A' p ∧ R p = R' p ∧ pE R p = pE R' p ∧ pC R p = pC R' p) :
    bdry N A R t0 t1 x0 x1 = bdry N' A' R' t0 t1 x0 x1 := by
  have key : ∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, (p.1 = t0 ∨ p.1 = t1 ∨ p.2 = x0 ∨ p.2 = x1) →
      fluxT N A R p = fluxT N' A' R' p ∧ fluxX N A R p = fluxX N' A' R' p := by
    intro p hp hq
    obtain ⟨e1, e2, e3, e4, e5⟩ := hb p hp hq
    have s := partial_sq (diff_of_C2 hU hR (hK hp))
    have s' := partial_sq (diff_of_C2 hU hR' (hK hp))
    have a1 : pE (Phi R) p = pE (Phi R') p := by
      show pE (fun q => R q ^ 2) p = pE (fun q => R' q ^ 2) p
      rw [s.1, s'.1, e3, e4]
    have a2 : pC (Phi R) p = pC (Phi R') p := by
      show pC (fun q => R q ^ 2) p = pC (fun q => R' q ^ 2) p
      rw [s.2, s'.2, e3, e5]
    unfold fluxT fluxX
    rw [a1, a2, e1, e2]
    exact ⟨rfl, rfl⟩
  have mt0 : t0 ∈ Icc t0 t1 := ⟨le_rfl, ht⟩
  have mt1 : t1 ∈ Icc t0 t1 := ⟨ht, le_rfl⟩
  have mx0 : x0 ∈ Icc x0 x1 := ⟨le_rfl, hx⟩
  have mx1 : x1 ∈ Icc x0 x1 := ⟨hx, le_rfl⟩
  have i1 : (∫ t in t0..t1, fluxX N A R (t, x1)) = ∫ t in t0..t1, fluxX N' A' R' (t, x1) := by
    refine intervalIntegral.integral_congr fun t h => ?_
    rw [uIcc_of_le ht] at h
    exact (key (t, x1) ⟨h, mx1⟩ (Or.inr (Or.inr (Or.inr rfl)))).2
  have i2 : (∫ t in t0..t1, fluxX N A R (t, x0)) = ∫ t in t0..t1, fluxX N' A' R' (t, x0) := by
    refine intervalIntegral.integral_congr fun t h => ?_
    rw [uIcc_of_le ht] at h
    exact (key (t, x0) ⟨h, mx0⟩ (Or.inr (Or.inr (Or.inl rfl)))).2
  have i3 : (∫ x in x0..x1, fluxT N A R (t1, x)) = ∫ x in x0..x1, fluxT N' A' R' (t1, x) := by
    refine intervalIntegral.integral_congr fun x h => ?_
    rw [uIcc_of_le hx] at h
    exact (key (t1, x) ⟨mt1, h⟩ (Or.inr (Or.inl rfl))).1
  have i4 : (∫ x in x0..x1, fluxT N A R (t0, x)) = ∫ x in x0..x1, fluxT N' A' R' (t0, x) := by
    refine intervalIntegral.integral_congr fun x h => ?_
    rw [uIcc_of_le hx] at h
    exact (key (t0, x) ⟨mt0, h⟩ (Or.inl rfl)).1
  unfold bdry
  rw [i1, i2, i3, i4]

/-- IX.10 の見出し（組立て・重）。
    (1) W = 0（首の磁気の配位）では、4 次元の作用は
        S₂ = (1/4G)∫∫ NA(ΦR₂ + (∇Φ)²/(2Φ) + U(Φ)) dx dt と境界の積分 −(1/2G)∮ の和である。
        U(Φ) = 2 − 2ℓ²/Φ、Φ = R²。
    (2) 境界で N, A, R と R の 1 階微分が一致する二つの配位では、4 次元の作用の差は S₂ の差に等しい
        （全微分の項は運動方程式にきかない）。W は一般でよい。
    (3) U(ℓ²) = 0（首 Φ = ℓ²）。
    仮定：場は長方形を含む開集合 U で C² 級、N, A, R > 0、G, g ≠ 0、ℓ² = 4πG/g²、ℓ ≠ 0 -/
theorem ix10_headline (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl0 : l ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hK : Icc t0 t1 ×ˢ Icc x0 x1 ⊆ U) {N A R W : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U)
    (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U) (hW : ContDiffOn ℝ 2 W U)
    (hN0 : ∀ p ∈ U, 0 < N p) (hA0 : ∀ p ∈ U, 0 < A p) (hR0 : ∀ p ∈ U, 0 < R p) :
    (S4 G g N A R (fun _ => 0) t0 t1 x0 x1
      = 1 / (4 * G) * (∫ t in t0..t1, ∫ x in x0..x1, N (t, x) * A (t, x)
          * (Phi R (t, x) * scal2 N A (t, x) + grad2 N A (Phi R) (t, x) / (2 * Phi R (t, x))
            + CFT.JT.U l (Phi R (t, x))))
        - 1 / (2 * G) * bdry N A R t0 t1 x0 x1) ∧
    (∀ N' A' R' W' : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 N' U → ContDiffOn ℝ 2 A' U → ContDiffOn ℝ 2 R' U →
      ContDiffOn ℝ 2 W' U → (∀ p ∈ U, 0 < N' p) → (∀ p ∈ U, 0 < A' p) → (∀ p ∈ U, 0 < R' p) →
      (∀ p ∈ Icc t0 t1 ×ˢ Icc x0 x1, (p.1 = t0 ∨ p.1 = t1 ∨ p.2 = x0 ∨ p.2 = x1) →
        N p = N' p ∧ A p = A' p ∧ R p = R' p ∧ pE R p = pE R' p ∧ pC R p = pC R' p) →
      S4 G g N A R W t0 t1 x0 x1 - S4 G g N' A' R' W' t0 t1 x0 x1
        = S2 G l N A R W t0 t1 x0 x1 - S2 G l N' A' R' W' t0 t1 x0 x1) ∧
    (∀ Φ : ℝ, CFT.JT.U l Φ = 2 - 2 * l ^ 2 / Φ) ∧ CFT.JT.U l (l ^ 2) = 0 := by
  refine ⟨?_, ?_, fun Φ => rfl, ?_⟩
  · rw [reduced_action hU G g l hG hg hl hN hA hR contDiffOn_const hN0 hA0 hR0 ht hx hK]
    unfold S2
    simp only [lag2_zero]
  · intro N' A' R' W' kN kA kR kW kN0 kA0 kR0 hb
    rw [reduced_action hU G g l hG hg hl hN hA hR hW hN0 hA0 hR0 ht hx hK,
      reduced_action hU G g l hG hg hl kN kA kR kW kN0 kA0 kR0 ht hx hK, bdry_congr hU hR kR ht hx hK hb]
    ring1
  · show 2 - 2 * l ^ 2 / l ^ 2 = 0
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hl0)]
    ring1

end CFT.ReducedAction
