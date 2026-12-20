/-
  Weyl 曲率 = 質量 − 磁気の自己エネルギー：組立て。

  球対称な Einstein–Yang–Mills 系で、Weyl の不変量は
  3(2m/r − ℓ²(1 − W²)²/r²) = 3N/r²（N = 2mr − ℓ²(1 − W²)²）であり、
  共形平坦（不変量が 0）は 2mr = ℓ²(1 − W²)² と同値である。
  さらに拘束 C_u = 0 と r_uv の式から m_u の式が従い、それを代入すると
  N の輸送の式 N_u − (r_u/r)N = Σ_u が得られる。m_u の式は仮定として
  置かず、拘束から導いたものを輸送の式に接続する。
-/
import CFT.Spherical.WeylMassMagneticSelfEnergy

namespace CFT.WeylMassAssembly

/-- 組立て定理：Weyl の不変量は 3N/r² であり、共形平坦は
    2mr = ℓ²(1 − W²)² と同値であり、拘束から導かれる m_u の式と
    N の輸送の式が成り立つ。
    種類：組立て定理／強さ：`CFT.WeylMass.weyl_eq_three_N_div_r_sq_and_flat_iff` と
    `CFT.DS.ds_mass_u`（拘束からの m_u の導出）・`CFT.WeylMass.N_transport` の合成／
    仮定：r ≠ 0、Ω ≠ 0、2m/r = 1 + 2r_u r_v/Ω（Misner–Sharp 質量の定義）、
    拘束 C_u = 0 の形 r_uu = (Ω_u/Ω)r_u − 2ℓ²W_u²/r と r_uv の式。
    Weyl の不変量の表示式そのものは定義として置く -/
theorem weyl_mass_magnetic_self_energy_full
    (r ru rv ruu ruv Om Omu W Wu l m : ℝ) (hr : r ≠ 0) (hO : Om ≠ 0)
    (hm : 2 * m / r = 1 + 2 * ru * rv / Om)
    (hC : ruu = Omu / Om * ru - 2 * l ^ 2 * Wu ^ 2 / r)
    (h1 : ruv = 2⁻¹ * Om * (l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r) :
    CFT.WeylMass.weylInvariant r ru rv Om W l
        = 3 * (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2) / r ^ 2
      ∧ (CFT.WeylMass.weylInvariant r ru rv Om W l = 0
        ↔ 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2)
      ∧ (ru / 2 * (1 + 2 * ru * rv / Om)
          + r * (ruu * rv + ru * ruv) / Om - r * ru * rv * Omu / Om ^ 2
        = -2 * l ^ 2 * Wu ^ 2 * rv / Om
          + ru * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
      ∧ ((2 * (ru / 2 * (1 + 2 * ru * rv / Om)
              + r * (ruu * rv + ru * ruv) / Om - r * ru * rv * Omu / Om ^ 2) * r
            + 2 * m * ru + 4 * l ^ 2 * W * Wu * (1 - W ^ 2))
          - ru / r * (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2)
        = 2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r
          + 4 * l ^ 2 * W * Wu * (1 - W ^ 2)
          - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om) := by
  obtain ⟨hform, hiff⟩ :=
    CFT.WeylMass.weyl_eq_three_N_div_r_sq_and_flat_iff r ru rv Om W l m hr hO hm
  have hmu := CFT.DS.ds_mass_u r ru rv ruu ruv Om Omu W Wu l hr hO hC h1
  exact ⟨hform, hiff, hmu,
    CFT.WeylMass.N_transport r ru rv Om W Wu l m _ hr hO hmu⟩

end CFT.WeylMassAssembly
