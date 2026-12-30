/-
  IX.34 の見出し:はりねずみの次数 = 1、π₂(S²) = ℤ、次数と磁荷

  S² = {y ∈ ℍ : y² = −1}、基点 i。`ix34_headline` は次をまとめて述べる。
    (1) 次数は群の同型 π₂(S², i) ≅ ℤ を与え、genLoop の類の次数は 1(生成元)
    (2) 二つの縁つき写像 [0,1]² → S² がホモトピックなのは、次数が等しいとき、かつそのときに限る
    (3) C² 級の式 g で書ける縁つき写像 p では、∫∫ g·(∂_x g × ∂_y g) = 4π·deg p。
        g を共変的に一定に保つ接続 A = −(1/2) g dg の曲率 F の磁束は ∫∫ ⟨g, F_xy⟩ = −2π·deg p
    (4) gen は開いた正方形と S²∖{i} の 1 対 1 の対応(縁を 1 点につぶすと S²)。
        はりねずみ n̂ = x̂(S² の恒等写像)の次数は 1 で、(1/4π)∫∫ n̂·(∂_x n̂ × ∂_y n̂) = 1、磁束は −2π
    (5) h(q) = q i q⁻¹ は S³ = SU(2) から S² の上への写像で、ファイバーは U(1) の剰余類(SU(2)/U(1) = S²)

  断り:
    * 次数は持ち上げの偏角の巻き数(`Deg`)で定義した。積分・磁束との一致は、ℝ² 全体で C² 級で S² に値をとる式の場合
    * 磁荷の符号は A の符号の約束による。生成元 g/2 で測った磁束は −4π·deg p なので、4π を単位にすると −deg p
    * A は g から作った接続で、Yang–Mills 方程式は使わない。帽子の解 W = cos χ の接続ではなく(球対称の形では
      W = 0 にあたる)、帽子の場の磁束がこの式になるとは述べていない
    * (3) のような C² 級の代表がどの類にもあることは述べていない。
      g を一定に保つ接続には A + a g(a は実数値)の自由度があり、ここでは a = 0 を選んだ
      (a ≠ 0 では、一般に磁束の値が変わりうる)
    * hedgehog の次数 1 は、縁をつぶす同一視に gen を使ったもの(向きの約束)
    * 基点は i だけ。基点を保たない写像の自由なホモトピーは扱わない
    * (4) の縁で i になることは gen_isSq、(5) の h(q) ∈ S² は conj_sphere。(4)(5) は集合としての対応(商空間の位相は
      述べていない)。SU(2) は単位四元数、U(1) は {e^{−iθ}} の意味
-/
import CFT.Quantum.HopfHedgehog

namespace CFT.HopfDeg

open Quaternion Set MeasureTheory
open scoped RealInnerProductSpace Topology unitInterval Topology.Homotopy

/-- **IX.34 の見出し** -/
theorem ix34_headline :
    (∃ e : π_ 2 S2 bp ≃* Multiplicative ℤ,
        (∀ p, e (cls p) = Multiplicative.ofAdd (degLoop p))
          ∧ e (cls genLoop) = Multiplicative.ofAdd 1)
      ∧ (∀ p q : Ω^ (Fin 2) S2 bp, GenLoop.Homotopic p q ↔ degLoop p = degLoop q)
      ∧ (∀ (g : ℝ × ℝ → ℍ[ℝ]) (_ : ContDiff ℝ 2 g) (_ : ∀ z, IsS2 (g z)) (p : Ω^ (Fin 2) S2 bp)
          (_ : ∀ t : Fin 2 → I, (p t).1 = g ((t 0 : ℝ), (t 1 : ℝ))),
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, dens g (x, y)) = 4 * Real.pi * degLoop p
            ∧ (∀ z v, fderiv ℝ g z v + (conA g v z * g z - g z * conA g v z) = 0)
            ∧ (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ⟪g (x, y), curvA g (x, y)⟫)
                = -(2 * Real.pi * degLoop p))
      ∧ (BijOn (fun z : ℝ × ℝ => gen z.1 z.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
            {v | IsS2 v ∧ v ≠ qi}
          ∧ mapDeg (ContinuousMap.id S2) rfl = 1
          ∧ 1 / (4 * Real.pi) * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, dens genS (x, y)) = 1
          ∧ (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ⟪genS (x, y), curvA genS (x, y)⟫)
              = -(2 * Real.pi))
      ∧ (∀ v, IsS2 v → ∃ q, ‖q‖ = 1 ∧ hopf q = v)
      ∧ ∀ q q' : ℍ[ℝ], ‖q‖ = 1 → ‖q'‖ = 1 → (hopf q = hopf q' ↔ ∃ θ : ℝ, q' = q * em θ) :=
  ⟨⟨piTwo, piTwo_apply, piTwo_gen⟩, homotopic_iff,
    fun _ hg hS p hp => ⟨degLoop_integral hg hS p hp, cov_const hg hS, degLoop_flux hg hS p hp⟩,
    ⟨gen_bij, hedgehog_deg, gen_integral, gen_flux⟩, fun _ hv => hopf_surj hv,
    fun _ _ hq hq' => hopf_fiber hq hq'⟩

end CFT.HopfDeg -- IX.34
