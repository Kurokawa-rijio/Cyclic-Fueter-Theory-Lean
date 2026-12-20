/-
  Birkhoff・Schwarzschild・Reissner–Nordström の照合の組立て（G = 1）。

  点ごとのジェットの等式（`fam_birkhoff_u`、`fam_birkhoff_slice`、
  `fam_rn_mass`、`can_F`）から、関数としての質量が定数であることまでを
  つなぐ。微分がジェットの式に等しいことは入力として明示する。
  r′²/Λ² − P_Λ²/r² を |∇r|² と読む同定、F を計量の関数と読む同定、
  正準形式の導出は主張の外に置く。W² = 1 だけでは物質の密度は消えず、
  P_W = 0 と W′ = 0 が別に要ることも型に残す。
-/
import CFT.Unification.CanonicalQuantumFamousAssembly
import Mathlib.Analysis.Calculus.MeanValue

namespace CFT.XV15Assembly

/-- 種類：小命題（物質の密度が消える条件）。
    強さ：密度の式
    H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²) についての
    点ごとの代数。W² = 1 だけでは第一項が残るため、P_W = 0 と
    W′ = 0 を仮定に分けて置く。
    仮定：W² = 1、W′ = 0、P_W = 0。
    結論：H_m = 0 -/
theorem xv15_matter_density_eq_zero
    (r L PW W W1 l : ℝ) (hW : W ^ 2 = 1) (hW1 : W1 = 0) (hPW : PW = 0) :
    PW ^ 2 / (4 * l ^ 2 * L) + l ^ 2 * W1 ^ 2 / L
        + l ^ 2 * L * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) = 0 := by
  have h1 : (1 : ℝ) - W ^ 2 = 0 := by linarith
  rw [hPW, hW1, h1]
  ring

/-- 種類：組立て定理（W² = 1 で場が消えると m_u = 0、質量は定数）。
    強さ：m の微分が m_u のジェットの式
    −2ℓ²W_u²r_v/Ω + r_uℓ²(1 − W²)²/(2r²) に等しいことを入力とし、
    W² = 1 と W_u = 0 が全点で成り立つときに、微分が全点で消えて
    m が定数であることまでを述べる。ジェットの式が m_u であることの
    同定自体は主張の外。
    仮定：m は微分可能、微分は上のジェットに等しい、全点で W² = 1、
    全点で W_u = 0。
    結論：全点で m′ = 0、かつ任意の二点で m の値は等しい -/
theorem xv15_birkhoff_u_mass_const
    (m r ru rv Om W Wu : ℝ → ℝ) (l : ℝ)
    (hmdiff : Differentiable ℝ m)
    (hderiv : ∀ u, deriv m u
      = -2 * l ^ 2 * (Wu u) ^ 2 * rv u / Om u
        + ru u * l ^ 2 * (1 - (W u) ^ 2) ^ 2 / (2 * (r u) ^ 2))
    (hW : ∀ u, (W u) ^ 2 = 1) (hWu : ∀ u, Wu u = 0) :
    (∀ u, deriv m u = 0) ∧ ∀ u u₀, m u = m u₀ := by
  have h0 : ∀ u, deriv m u = 0 := by
    intro u
    rw [hderiv u]
    exact CFT.FAM.fam_birkhoff_u (r u) (ru u) (rv u) (Om u) (W u) (Wu u) l
      (hW u) (hWu u)
  exact ⟨h0, fun u u₀ => is_const_of_deriv_eq_zero hmdiff h0 u u₀⟩

/-- 種類：組立て定理（切り口の上でも M′ = 0、質量は定数、
    r′²/Λ² − P_Λ²/r² = 1 − 2M/r）。
    強さ：M の微分が質量の微分のジェットに等しいこと、M が
    P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) に等しいことを入力とし、拘束
    H = 0、H_x = 0 と物質が消える条件（W² = 1、W′ = 0、P_W = 0）が
    全点で成り立つときに、M′ = 0 が全点で成り立って M が定数であり、
    かつ r′²/Λ² − P_Λ²/r² = 1 − 2M/r が全点で成り立つことまでを述べる。
    左辺を |∇r|² と読む同定と正準形式の導出は主張の外。
    仮定：全点で r ≠ 0、Λ ≠ 0、W² = 1、W′ = 0、P_W = 0、H = 0、
    H_x = 0。M は微分可能で、微分と値の式は上のとおり。
    結論：全点で M′ = 0、任意の二点で M の値は等しい、全点で
    r′²/Λ² − P_Λ²/r² = 1 − 2M/r -/
theorem xv15_slice_mass_const_F
    (M r r1 r2 L L1 PL PL1 Pr PW W W1 : ℝ → ℝ) (l : ℝ)
    (hr : ∀ x, r x ≠ 0) (hL : ∀ x, L x ≠ 0)
    (hW : ∀ x, (W x) ^ 2 = 1) (hW1 : ∀ x, W1 x = 0)
    (hPW : ∀ x, PW x = 0)
    (hH : ∀ x, (-Pr x * PL x / r x + L x * (PL x) ^ 2 / (2 * (r x) ^ 2)
          + r x * r2 x / L x - r x * r1 x * L1 x / (L x) ^ 2
          + (r1 x) ^ 2 / (2 * L x) - L x / 2)
        + ((PW x) ^ 2 / (4 * l ^ 2 * L x) + l ^ 2 * (W1 x) ^ 2 / L x
          + l ^ 2 * L x * (1 - (W x) ^ 2) ^ 2 / (2 * (r x) ^ 2)) = 0)
    (hHx : ∀ x, (Pr x * r1 x - L x * PL1 x) + PW x * W1 x = 0)
    (hMdiff : Differentiable ℝ M)
    (hM : ∀ x, M x = (PL x) ^ 2 / (2 * r x)
        + r x / 2 * (1 - (r1 x) ^ 2 / (L x) ^ 2))
    (hderiv : ∀ x, deriv M x
      = PL x * PL1 x / r x - (PL x) ^ 2 * r1 x / (2 * (r x) ^ 2)
        + r1 x / 2 * (1 - (r1 x) ^ 2 / (L x) ^ 2)
        - r x * r1 x * r2 x / (L x) ^ 2
        + r x * (r1 x) ^ 2 * L1 x / (L x) ^ 3) :
    (∀ x, deriv M x = 0) ∧ (∀ x x₀, M x = M x₀)
      ∧ ∀ x, (r1 x) ^ 2 / (L x) ^ 2 - (PL x) ^ 2 / (r x) ^ 2
          = 1 - 2 * M x / r x := by
  have h0 : ∀ x, deriv M x = 0 := by
    intro x
    rw [hderiv x]
    have hHm : (PW x) ^ 2 / (4 * l ^ 2 * L x) + l ^ 2 * (W1 x) ^ 2 / L x
        + l ^ 2 * L x * (1 - (W x) ^ 2) ^ 2 / (2 * (r x) ^ 2) = 0 :=
      xv15_matter_density_eq_zero (r x) (L x) (PW x) (W x) (W1 x) l
        (hW x) (hW1 x) (hPW x)
    have hH' : (-Pr x * PL x / r x + L x * (PL x) ^ 2 / (2 * (r x) ^ 2)
          + r x * r2 x / L x - r x * r1 x * L1 x / (L x) ^ 2
          + (r1 x) ^ 2 / (2 * L x) - L x / 2) + 0 = 0 := by
      have hx := hH x
      rw [hHm] at hx
      simpa using hx
    have hHx' : (Pr x * r1 x - L x * PL1 x) + PW x * 0 = 0 := by
      simpa [hW1 x] using hHx x
    exact CFT.FAM.fam_birkhoff_slice (r x) (r1 x) (r2 x) (L x) (L1 x)
      (PL x) (PL1 x) (Pr x) (PW x) (hr x) (hL x) hH' hHx'
  refine ⟨h0, fun x x₀ => is_const_of_deriv_eq_zero hMdiff h0 x x₀, fun x => ?_⟩
  rw [hM x]
  exact CFT.CAN.can_F (r x) (r1 x) (L x) (PL x) (hr x) (hL x)

/-- 種類：組立て定理（W = 0 では M = m + ℓ²/(2r) が定数で
    F = 1 − 2M/r + ℓ²/r²）。
    強さ：M の値が m + ℓ²/(2r) に等しいこと、M の微分が W = 0 での
    m_u のジェットと ℓ²/(2r) の微分のジェットの和に等しいことを
    入力とし、微分が全点で消えて M が定数であり、かつ
    1 − 2M/r + ℓ²/r² = 1 − 2m/r が全点で成り立つことまでを述べる。
    この式を計量の関数 F と読む同定は主張の外。
    仮定：全点で r ≠ 0。M は微分可能で、値と微分の式は上のとおり。
    結論：全点で M′ = 0、任意の二点で M の値は等しい、全点で
    1 − 2M/r + ℓ²/r² = 1 − 2m/r -/
theorem xv15_rn_mass_const_F
    (M m r ru rv Om : ℝ → ℝ) (l : ℝ)
    (hr : ∀ u, r u ≠ 0)
    (hMdiff : Differentiable ℝ M)
    (hM : ∀ u, M u = m u + l ^ 2 / (2 * r u))
    (hderiv : ∀ u, deriv M u
      = (-2 * l ^ 2 * (0 : ℝ) ^ 2 * rv u / Om u
          + ru u * l ^ 2 * (1 - (0 : ℝ) ^ 2) ^ 2 / (2 * (r u) ^ 2))
        + -(l ^ 2 * ru u) / (2 * (r u) ^ 2)) :
    (∀ u, deriv M u = 0) ∧ (∀ u u₀, M u = M u₀)
      ∧ ∀ u, 1 - 2 * M u / r u + l ^ 2 / (r u) ^ 2 = 1 - 2 * m u / r u := by
  have h0 : ∀ u, deriv M u = 0 := by
    intro u
    rw [hderiv u]
    exact CFT.FAM.fam_rn_mass (r u) (ru u) (rv u) (Om u) l
  refine ⟨h0, fun u u₀ => is_const_of_deriv_eq_zero hMdiff h0 u u₀, fun u => ?_⟩
  rw [hM u]
  have hru := hr u
  field_simp
  ring

end CFT.XV15Assembly
