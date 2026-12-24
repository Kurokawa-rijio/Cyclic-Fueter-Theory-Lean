/-
  鍵 K4（XV.12）：4 次元の Einstein–Yang–Mills の作用から、球対称な正準形式を出す（G = 1）。

  計量 −N²dt² + A²(dx + b dt)² + R²dΩ² とゲージ場 W。IX.0 の `dens4s_eq` により、作用の密度は縮約した
  ラグランジアン 𝓛/4（1 階微分だけ）と全微分の和である。ここでは次を示す。
  * 運動量 P_A = −R(Ṙ − bR′)/N、P_R = −(A(Ṙ − bR′) + R(Ȧ − (bA)′))/N、P_W = 2ℓ²A(Ẇ − bW′)/N は、
    𝓛/4 を速度 Ȧ, Ṙ, Ẇ で微分したもの（`momenta`）。N, b の速度は 𝓛 に現れない。
  * 速度と運動量は 1 対 1（`legendre_invertible`）。
  * 𝓛/4 = P_AȦ + P_RṘ + P_WẆ − N·H − b·H_x − ∂_x(bAP_A − NRR′/A)（`canonical_form`）。
    H と H_x は台帳の式（`gravHamiltonianJet` + `matterHamiltonianJet`、`momentumConstraintJet`）。
  * 4 次元の作用の密度 = (sin θ/4π)·(P·q̇ − N·H − b·H_x + 全微分)（`four_dim_canonical`）。
  N, A, b, R は開集合の上の C² 級の実関数、微分は実際の偏微分。W には仮定を置かないが、微分できない点では
  偏微分の既定値 0 が入るので、作用としての意味はない。種類：定理。
-/
import CFT.Quantum.ReducedFirstVariation
import CFT.Unification.XV12CanonicalMassAssembly

set_option maxHeartbeats 3000000

namespace CFT.Canon

open Real Set Filter Topology CFT.DAlembert CFT.NeckIsometry CFT.ReducedAction CFT.XV12CanonicalMass

/-- Λ の運動量 P_Λ = −R(Ṙ − bR′)/N（定義） -/
noncomputable def pA (N b R Rt Rx : ℝ) : ℝ := -(R * (Rt - b * Rx)) / N

/-- r の運動量 P_r = −(A(Ṙ − bR′) + R(Ȧ − A′b − Ab′))/N（定義） -/
noncomputable def pR (N A b R At Ax bx Rt Rx : ℝ) : ℝ :=
  -(A * (Rt - b * Rx) + R * (At - Ax * b - A * bx)) / N

/-- W の運動量 P_W = 2ℓ²A(Ẇ − bW′)/N（定義） -/
noncomputable def pW (l N A b Wt Wx : ℝ) : ℝ := 2 * l ^ 2 * A * (Wt - b * Wx) / N

theorem quad_deriv (α β γ v : ℝ) : HasDerivAt (fun s : ℝ => α * (s * s) + β * s + γ) (2 * α * v + β) v := by
  refine ((((hasDerivAt_id' v).mul (hasDerivAt_id' v)).const_mul α).add
    ((hasDerivAt_id' v).const_mul β)).add_const γ |>.congr_deriv ?_
  ring

/-- 種類：定理。運動量は、縮約したラグランジアン 𝓛/4 を速度で微分したもの。N の仮定はいらない -/
theorem momenta (l N A b R W Nx At Ax bx Rt Rx Wt Wx : ℝ) :
    HasDerivAt (fun v => LagR l N A b R W Nx v Ax bx Rt Rx Wt Wx / 4) (pA N b R Rt Rx) At ∧
    HasDerivAt (fun v => LagR l N A b R W Nx At Ax bx v Rx Wt Wx / 4) (pR N A b R At Ax bx Rt Rx) Rt ∧
    HasDerivAt (fun v => LagR l N A b R W Nx At Ax bx Rt Rx v Wx / 4) (pW l N A b Wt Wx) Wt := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun v => LagR l N A b R W Nx v Ax bx Rt Rx Wt Wx / 4) = fun v : ℝ =>
        0 * (v * v) + pA N b R Rt Rx * v + LagR l N A b R W Nx 0 Ax bx Rt Rx Wt Wx / 4 := by
      funext v; unfold LagR pA; ring
    rw [e]
    exact (quad_deriv _ _ _ _).congr_deriv (by ring)
  · have e : (fun v => LagR l N A b R W Nx At Ax bx v Rx Wt Wx / 4) = fun v : ℝ =>
        (-(A * N⁻¹) / 2) * (v * v) + ((A * b * Rx - R * (At - Ax * b - A * bx)) * N⁻¹) * v
          + LagR l N A b R W Nx At Ax bx 0 Rx Wt Wx / 4 := by
      funext v; unfold LagR; ring
    rw [e]
    refine (quad_deriv _ _ _ _).congr_deriv ?_
    unfold pR; ring
  · have e : (fun v => LagR l N A b R W Nx At Ax bx Rt Rx v Wx / 4) = fun v : ℝ =>
        (l ^ 2 * A * N⁻¹) * (v * v) + (-(2 * l ^ 2 * A * b * Wx * N⁻¹)) * v
          + LagR l N A b R W Nx At Ax bx Rt Rx 0 Wx / 4 := by
      funext v; unfold LagR; ring
    rw [e]
    refine (quad_deriv _ _ _ _).congr_deriv ?_
    unfold pW; ring

/-- 種類：定理。速度と運動量は 1 対 1（Legendre 変換ができる）。仮定：N, A, R, ℓ ≠ 0 -/
theorem legendre_invertible {l N A R : ℝ} (b Ax bx Rx Wx : ℝ) (hl : l ≠ 0) (hN : N ≠ 0) (hA : A ≠ 0)
    (hR : R ≠ 0) (P Q S : ℝ) :
    ∃! v : ℝ × ℝ × ℝ, pA N b R v.2.1 Rx = P ∧ pR N A b R v.1 Ax bx v.2.1 Rx = Q ∧
      pW l N A b v.2.2 Wx = S := by
  refine ⟨(Ax * b + A * bx - (N * Q + A * (-(N * P) / R)) / R, b * Rx - N * P / R,
    b * Wx + N * S / (2 * l ^ 2 * A)), ⟨?_, ?_, ?_⟩, ?_⟩
  · show pA N b R (b * Rx - N * P / R) Rx = P
    unfold pA; field_simp; ring
  · show pR N A b R (Ax * b + A * bx - (N * Q + A * (-(N * P) / R)) / R) Ax bx (b * Rx - N * P / R) Rx = Q
    unfold pR; field_simp; ring
  · show pW l N A b (b * Wx + N * S / (2 * l ^ 2 * A)) Wx = S
    unfold pW; field_simp; ring
  · rintro ⟨v1, v2, v3⟩ ⟨h1, h2, h3⟩
    have g1 : pA N b R v2 Rx = P := h1
    have g2 : pR N A b R v1 Ax bx v2 Rx = Q := h2
    have g3 : pW l N A b v3 Wx = S := h3
    unfold pA at g1
    unfold pR at g2
    unfold pW at g3
    rw [div_eq_iff hN] at g1 g2 g3
    have e2 : v2 = b * Rx - N * P / R := by
      field_simp; linear_combination (-1 : ℝ) * g1
    have e3 : v3 = b * Wx + N * S / (2 * l ^ 2 * A) := by
      field_simp; linear_combination g3
    have e1 : v1 = Ax * b + A * bx - (N * Q + A * (-(N * P) / R)) / R := by
      rw [e2] at g2
      field_simp at g2 ⊢
      linear_combination (-1 : ℝ) * g2
    rw [e1, e2, e3]

/-- 計算（重）：Legendre 変換の恒等式（点ごと） -/
theorem canonical_alg (l N A b R W Nx At Ax bx Rt Rx Rxx Wt Wx P1 : ℝ) (hl : l ≠ 0) (hN : N ≠ 0) (hA : A ≠ 0)
    (hR : R ≠ 0) :
    LagR l N A b R W Nx At Ax bx Rt Rx Wt Wx / 4
      = pA N b R Rt Rx * At + pR N A b R At Ax bx Rt Rx * Rt + pW l N A b Wt Wx * Wt
        - N * (gravHamiltonianJet R Rx Rxx A Ax (pA N b R Rt Rx) (pR N A b R At Ax bx Rt Rx)
            + matterHamiltonianJet R A (pW l N A b Wt Wx) W Wx l)
        - b * momentumConstraintJet Rx A P1 (pR N A b R At Ax bx Rt Rx) (pW l N A b Wt Wx) Wx
        - (((bx * A + b * Ax) * pA N b R Rt Rx + b * A * P1)
            - (((Nx * R + N * Rx) * Rx + N * R * Rxx) * A - N * R * Rx * Ax) / A ^ 2) := by
  unfold LagR gravHamiltonianJet matterHamiltonianJet momentumConstraintJet pA pR pW
  field_simp
  ring

variable {U : Set (ℝ × ℝ)}

/-- 運動量の関数（定義） -/
noncomputable def fA (N b R : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := pA (N q) (b q) (R q) (pE R q) (pC R q)
noncomputable def fR (N A b R : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  pR (N q) (A q) (b q) (R q) (pE A q) (pC A q) (pC b q) (pE R q) (pC R q)
noncomputable def fW (l : ℝ) (N A b W : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := pW l (N q) (A q) (b q) (pE W q) (pC W q)

/-- 拘束 H の、(t, x) の関数としての値（定義） -/
noncomputable def cH (l : ℝ) (N A b R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  gravHamiltonianJet (R p) (pC R p) (pC (pC R) p) (A p) (pC A p) (fA N b R p) (fR N A b R p)
    + matterHamiltonianJet (R p) (A p) (fW l N A b W p) (W p) (pC W p) l

/-- 拘束 H_x の、(t, x) の関数としての値（定義） -/
noncomputable def cX (l : ℝ) (N A b R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  momentumConstraintJet (pC R p) (A p) (pC (fA N b R) p) (fR N A b R p) (fW l N A b W p) (pC W p)

/-- 種類：定理。縮約したラグランジアンの正準形式。
    仮定：場は開集合 U の上で C² 級、点 p で N, A, R > 0、ℓ ≠ 0 -/
theorem canonical_form (hU : IsOpen U) {l : ℝ} (hl : l ≠ 0) {N A b R : ℝ × ℝ → ℝ} (W : ℝ × ℝ → ℝ)
    (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U) (hb : ContDiffOn ℝ 2 b U) (hR : ContDiffOn ℝ 2 R U)
    {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : 0 < N p) (hA0 : 0 < A p) (hR0 : 0 < R p) :
    lagS l N A b R W p / 4
      = fA N b R p * pE A p + fR N A b R p * pE R p + fW l N A b W p * pE W p
        - N p * cH l N A b R W p - b p * cX l N A b R W p
        - pC (fun q => b q * A q * fA N b R q - N q * R q * pC R q / A q) p := by
  have m := hU.mem_nhds hp
  have dN := diff_of_C2 hU hN hp
  have dA := diff_of_C2 hU hA hp
  have db := diff_of_C2 hU hb hp
  have dR := diff_of_C2 hU hR hp
  have dRt := diff_of_C1 hU (pE_C1 hU hR) hp
  have dRx := diff_of_C1 hU (pC_C1 hU hR) hp
  have dP : DifferentiableAt ℝ (fA N b R) p := by
    have h : DifferentiableAt ℝ (fun q => -(R q * (pE R q - b q * pC R q)) * (N q)⁻¹) p :=
      ((dR.mul (dRt.sub (db.mul dRx))).neg).mul (dN.inv hN0.ne')
    exact h
  have dF : DifferentiableAt ℝ (fun q => b q * A q * fA N b R q - N q * R q * pC R q / A q) p := by
    have h : DifferentiableAt ℝ (fun q => b q * A q * fA N b R q - N q * R q * pC R q * (A q)⁻¹) p :=
      ((db.mul dA).mul dP).sub (((dN.mul dR).mul dRx).mul (dA.inv hA0.ne'))
    exact h
  have hF : pC (fun q => b q * A q * fA N b R q - N q * R q * pC R q / A q) p
      = ((pC b p * A p + b p * pC A p) * fA N b R p + b p * A p * pC (fA N b R) p)
        - (((pC N p * R p + N p * pC R p) * pC R p + N p * R p * pC (pC R) p) * A p
            - N p * R p * pC R p * pC A p) / A p ^ 2 := by
    obtain ⟨t, x⟩ := p
    exact (line_pC dF).unique ((((line_pC db).mul (line_pC dA)).mul (line_pC dP)).sub
      ((((line_pC dN).mul (line_pC dR)).mul (line_pC dRx)).div (line_pC dA) hA0.ne'))
  rw [hF]
  exact canonical_alg l (N p) (A p) (b p) (R p) (W p) (pC N p) (pE A p) (pC A p) (pC b p) (pE R p) (pC R p)
    (pC (pC R) p) (pE W p) (pC W p) (pC (fA N b R) p) hl hN0.ne' hA0.ne' hR0.ne'

/-- 種類：定理。4 次元の Einstein–Yang–Mills の作用の密度（G = 1）の正準形式：
    √(−det g)(R₄/(16π) − F²/(4g²)) = (sin θ/4π)(P·q̇ − N·H − b·H_x + 全微分) -/
theorem four_dim_canonical (hU : IsOpen U) {g l : ℝ} (hg : g ≠ 0) (hl0 : l ≠ 0) (hl : l ^ 2 = 4 * π / g ^ 2)
    {N A b R : ℝ × ℝ → ℝ} (W : ℝ × ℝ → ℝ) (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) (hR : ContDiffOn ℝ 2 R U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : 0 < N p) (hA0 : 0 < A p)
    (hR0 : 0 < R p) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    dens4s 1 g N A b R W p θ = sin θ / (4 * π) *
      ((fA N b R p * pE A p + fR N A b R p * pE R p + fW l N A b W p * pE W p
        - N p * cH l N A b R W p - b p * cX l N A b R W p)
      + (pE (flT N A b R) p / 4 + (pC (flX N A b R) p / 4
        - pC (fun q => b q * A q * fA N b R q - N q * R q * pC R q / A q) p))) := by
  have h := dens4s_eq hU 1 g l one_ne_zero hg (by rw [hl, mul_one]) W hN hA hb hR hp hN0 hA0 hR0 θ h0 h1
  have h2 := canonical_form hU hl0 W hN hA hb hR hp hN0 hA0 hR0
  rw [h]
  linear_combination (sin θ / (4 * π)) * h2

end CFT.Canon
