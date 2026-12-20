/-
  Gauss 写像と質量：sin²χ = 2Gm/r の組立て。

  回転面の埋め込み (r n̂, z)（r′² + z′² = 1）の単位法線
  N = (−z′n̂, r′) は接ベクトルに直交し、向きを除いて一意である。
  北極 e₄ との内積 cos χ = ⟨N, e₄⟩ は r′ に等しく（仮定ではなく
  法線の定義から従う）、Misner–Sharp 質量 m = r(1 − r′²)/(2G) のもとで
  sin²χ = 2Gm/r である。赤道 sin²χ = 1 は r′ = 0、すなわち
  2Gm = r（周縁的捕捉面）と同値である。
-/
import CFT.Geometry.GaussMapEmbedding
import CFT.Geometry.GaussMapSinSqMass

open Real

namespace CFT.GaussMapAssembly

/-- 組立て定理：Gauss 写像 N = (−z′n̂, r′) は単位で接ベクトルに直交し
    向きを除いて一意であり、cos χ = ⟨N, e₄⟩ = r′、
    sin²χ = 2Gm/r、赤道 ⇔ r′ = 0 ⇔ 2Gm = r。
    種類：組立て定理／強さ：`CFT.GaussMap.normal_unit`・
    `CFT.GaussMap.normal_orth`・`CFT.GaussMap.normal_unique`・
    `CFT.GaussMap.gauss_cos` と `CFT.GaussMass.sin_sq_chi_eq_two_Gm_div_r`・
    `CFT.GaussMass.sin_sq_chi_eq_one_iff` の合成／
    仮定：r ≠ 0、G ≠ 0、n̂ は単位、t ⊥ n̂、r′² + z′² = 1（弧長）、
    cos χ = ⟨N, e₄⟩（χ が北極からの角であることの同定）、
    m = msMass G r r′（Misner–Sharp 質量の定義） -/
theorem gauss_map_sin_sq_mass (G m r r1 z1 χ : ℝ) (n t : Fin 3 → ℝ)
    (hr : r ≠ 0) (hG : G ≠ 0)
    (hn : CFT.GaussMap.ip n n = 1) (hnt : CFT.GaussMap.ip n t = 0)
    (hu : r1 ^ 2 + z1 ^ 2 = 1)
    (hχ : cos χ = CFT.GaussMap.ip4 (CFT.GaussMap.Nrm r1 z1 n) ((fun _ => 0), 1))
    (hm : m = CFT.RR.msMass G r r1) :
    CFT.GaussMap.ip4 (CFT.GaussMap.Nrm r1 z1 n) (CFT.GaussMap.Nrm r1 z1 n) = 1
      ∧ CFT.GaussMap.ip4 (CFT.GaussMap.Nrm r1 z1 n) (CFT.GaussMap.Ts r1 z1 n) = 0
      ∧ CFT.GaussMap.ip4 (CFT.GaussMap.Nrm r1 z1 n) (CFT.GaussMap.Ta r t) = 0
      ∧ cos χ = r1
      ∧ sin χ ^ 2 = 2 * G * m / r
      ∧ ((sin χ ^ 2 = 1 ↔ r1 = 0) ∧ (2 * G * m = r ↔ r1 = 0))
      ∧ (∀ Y : (Fin 3 → ℝ) × ℝ, CFT.GaussMap.ip4 Y Y = 1
          → CFT.GaussMap.ip4 Y (CFT.GaussMap.Ts r1 z1 n) = 0
          → (∀ t' : Fin 3 → ℝ, CFT.GaussMap.ip n t' = 0
              → CFT.GaussMap.ip4 Y (CFT.GaussMap.Ta r t') = 0)
          → Y = CFT.GaussMap.Nrm r1 z1 n
            ∨ Y = (fun i => -(CFT.GaussMap.Nrm r1 z1 n).1 i,
              -(CFT.GaussMap.Nrm r1 z1 n).2)) := by
  have hcos : cos χ = r1 := by
    rw [hχ]
    exact CFT.GaussMap.gauss_cos r1 z1 n
  exact ⟨CFT.GaussMap.normal_unit r1 z1 n hn hu,
    (CFT.GaussMap.normal_orth r r1 z1 n t hn hnt).1,
    (CFT.GaussMap.normal_orth r r1 z1 n t hn hnt).2,
    hcos,
    CFT.GaussMass.sin_sq_chi_eq_two_Gm_div_r G m r r1 z1 χ hr hG hu hcos hm,
    CFT.GaussMass.sin_sq_chi_eq_one_iff G m r r1 χ hr hG hcos hm,
    fun Y hY hs ha => CFT.GaussMap.normal_unique r r1 z1 hr n hn hu Y hY hs ha⟩

end CFT.GaussMapAssembly
