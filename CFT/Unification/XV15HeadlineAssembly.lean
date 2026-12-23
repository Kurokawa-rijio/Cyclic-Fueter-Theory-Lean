/-
  Birkhoff・Schwarzschild・Reissner–Nordström の照合の見出しの連言
  （G = 1）。

  W² = 1 で場が消える場合の m_u = 0 と質量の定数性、切り口の上
  での M′ = 0 と質量の定数性および
  r′²/Λ² − P_Λ²/r² = 1 − 2M/r、W = 0 での
  M = m + ℓ²/(2r) の定数性と 1 − 2M/r + ℓ²/r² = 1 − 2m/r を
  一つの連言として述べる。微分がジェットの式に等しいこと、質量の
  値の式、拘束 H = 0、H_x = 0、物質が消える条件は入力として
  明示する。左辺を |∇r|² と読む同定、右辺を計量の関数 F と読む
  同定、正準形式の導出、場の方程式から W の値が出る段、一般解の
  分類としての一意性は主張の外に置く。
-/
import CFT.Unification.XV15BirkhoffRNAssembly

namespace CFT.XV15Headline

/-- 種類：組立て定理（Birkhoff・Schwarzschild・
    Reissner–Nordström の照合の見出しの連言）。
    強さ：三つの関数レベルの組立てを一つの連言にまとめる。
    ジェットの同定、質量の値の式、拘束、物質が消える条件は
    仮定として明示する。計量関数への同定、正準形式の導出、
    場の方程式から W の値が出る段、一般解の分類としての
    一意性は含めない。
    仮定：各部分の微分可能性、微分のジェットの式、質量の値の
    式、W の条件、拘束、r ≠ 0、Λ ≠ 0。
    結論：W² = 1 の場合に m′ = 0 で m は定数、切り口の上で
    M′ = 0 で M は定数かつ r′²/Λ² − P_Λ²/r² = 1 − 2M/r、
    W = 0 の場合に M′ = 0 で M は定数かつ
    1 − 2M/r + ℓ²/r² = 1 − 2m/r -/
theorem xv15_headline_assembly
    (m r ru rv Om W Wu : ℝ → ℝ) (l : ℝ)
    (hmdiff : Differentiable ℝ m)
    (hmderiv : ∀ u, deriv m u
      = -2 * l ^ 2 * (Wu u) ^ 2 * rv u / Om u
        + ru u * l ^ 2 * (1 - (W u) ^ 2) ^ 2 / (2 * (r u) ^ 2))
    (hW : ∀ u, (W u) ^ 2 = 1) (hWu : ∀ u, Wu u = 0)
    (Ms rs r1 r2 L L1 PL PL1 Pr PW Ws W1 : ℝ → ℝ)
    (hrs : ∀ x, rs x ≠ 0) (hL : ∀ x, L x ≠ 0)
    (hWs : ∀ x, (Ws x) ^ 2 = 1) (hW1 : ∀ x, W1 x = 0)
    (hPW : ∀ x, PW x = 0)
    (hH : ∀ x, (-Pr x * PL x / rs x + L x * (PL x) ^ 2 / (2 * (rs x) ^ 2)
          + rs x * r2 x / L x - rs x * r1 x * L1 x / (L x) ^ 2
          + (r1 x) ^ 2 / (2 * L x) - L x / 2)
        + ((PW x) ^ 2 / (4 * l ^ 2 * L x) + l ^ 2 * (W1 x) ^ 2 / L x
          + l ^ 2 * L x * (1 - (Ws x) ^ 2) ^ 2 / (2 * (rs x) ^ 2)) = 0)
    (hHx : ∀ x, (Pr x * r1 x - L x * PL1 x) + PW x * W1 x = 0)
    (hMsdiff : Differentiable ℝ Ms)
    (hMs : ∀ x, Ms x = (PL x) ^ 2 / (2 * rs x)
        + rs x / 2 * (1 - (r1 x) ^ 2 / (L x) ^ 2))
    (hMsderiv : ∀ x, deriv Ms x
      = PL x * PL1 x / rs x - (PL x) ^ 2 * r1 x / (2 * (rs x) ^ 2)
        + r1 x / 2 * (1 - (r1 x) ^ 2 / (L x) ^ 2)
        - rs x * r1 x * r2 x / (L x) ^ 2
        + rs x * (r1 x) ^ 2 * L1 x / (L x) ^ 3)
    (M mr rr rur rvr Omr : ℝ → ℝ)
    (hrr : ∀ u, rr u ≠ 0)
    (hMdiff : Differentiable ℝ M)
    (hM : ∀ u, M u = mr u + l ^ 2 / (2 * rr u))
    (hMderiv : ∀ u, deriv M u
      = (-2 * l ^ 2 * (0 : ℝ) ^ 2 * rvr u / Omr u
          + rur u * l ^ 2 * (1 - (0 : ℝ) ^ 2) ^ 2 / (2 * (rr u) ^ 2))
        + -(l ^ 2 * rur u) / (2 * (rr u) ^ 2)) :
    ((∀ u, deriv m u = 0) ∧ ∀ u u₀, m u = m u₀)
      ∧ ((∀ x, deriv Ms x = 0) ∧ (∀ x x₀, Ms x = Ms x₀)
          ∧ ∀ x, (r1 x) ^ 2 / (L x) ^ 2 - (PL x) ^ 2 / (rs x) ^ 2
              = 1 - 2 * Ms x / rs x)
      ∧ ((∀ u, deriv M u = 0) ∧ (∀ u u₀, M u = M u₀)
          ∧ ∀ u, 1 - 2 * M u / rr u + l ^ 2 / (rr u) ^ 2
              = 1 - 2 * mr u / rr u) :=
  ⟨CFT.XV15Assembly.xv15_birkhoff_u_mass_const
      m r ru rv Om W Wu l hmdiff hmderiv hW hWu,
    CFT.XV15Assembly.xv15_slice_mass_const_F
      Ms rs r1 r2 L L1 PL PL1 Pr PW Ws W1 l hrs hL hWs hW1 hPW
      hH hHx hMsdiff hMs hMsderiv,
    CFT.XV15Assembly.xv15_rn_mass_const_F
      M mr rr rur rvr Omr l hrr hMdiff hM hMderiv⟩

end CFT.XV15Headline
