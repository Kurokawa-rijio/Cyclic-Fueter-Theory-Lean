/-
  S⁹ 楕円体変形の 2 次の係数と局所最小の組立て

  規格化した最低固有値の第一変分が消えるなら、2 次の係数は
  1 次の方向だけで決まり、2 次の方向の取り方によらない。
  楕円体族と共形族が同じ 1 次の方向をもち、共形族の 2 次の
  係数が `99 / 250` なら、楕円体族に沿った展開の 2 次の係数も
  `99 / 250` で、丸い球は局所最小である。

  ここで示さない段：第一変分の公式そのもの、楕円体族と共形族の
  1 次の方向が一致すること、摂動展開の存在、微分同相による
  スペクトルの不変性。これらは仮定として明示する。1 次では
  楕円体が微分同相と共形変形の和であること、Killing スピノルの
  エネルギー運動量が計量に比例すること、規格化した固有値の
  第一変分の相殺は、それぞれの部品の内容であり、ここでは
  第一変分が消えるという形で受け取る。
-/
import CFT.Geometry.EllipsoidConformalEigenvalue
import CFT.Quantum.S9DiracPerturbation

open Filter Topology

namespace CFT.EllipsoidAssembly

/-- 種類：組立て定理（2 次の係数の移行から局所最小へ）。
    強さ：第一変分 `Nd` がすべての方向で消えること、楕円体族と
    共形族が同じ 1 次の方向 `h1` をもつこと、展開の剰余が
    `o(t ^ 2)` であることを仮定として置く範囲まで。第一変分の
    公式、方向の一致、摂動展開の存在は含まない。
    仮定：`Nd h = 0`（すべての `h`）、共形族の 2 次の係数
    `Q h1 + Nd h2' = 9 * (9 - 1) / 4 * (1 - 9 / 20) * (1 / 25)`、
    楕円体族に沿った値 `Λ` の展開
    `Λ t - Λ 0 - (Q h1 + Nd h2) * t ^ 2 = o(t ^ 2)`。
    結論：楕円体族の 2 次の係数は `99 / 250` で、
    `Λ 0 ≤ Λ t` が `t = 0` の近傍で成り立つ。 -/
theorem ellipsoid_coeff_local_min {H : Type*} (Nd Q : H → ℝ) (h1 h2 h2' : H)
    (Λ : ℝ → ℝ)
    (hNd : ∀ h, Nd h = 0)
    (hconf : Q h1 + Nd h2' = 9 * (9 - 1) / 4 * (1 - 9 / 20) * (1 / 25))
    (hΛ : (fun t => Λ t - Λ 0 - (Q h1 + Nd h2) * t ^ 2)
      =o[𝓝 0] (fun t => t ^ 2)) :
    Q h1 + Nd h2 = 99 / 250 ∧ ∀ᶠ t in 𝓝 0, Λ 0 ≤ Λ t := by
  have hcoeff : Q h1 + Nd h2 = 99 / 250 := by
    rw [CFT.FixZ28.second_order_equal Nd Q hNd h1 h2 h2', hconf]
    exact CFT.Z28d.z28d_values.2.2
  refine ⟨hcoeff, ?_⟩
  apply CFT.FixZ28.ellipsoid_local_min
  rwa [hcoeff] at hΛ

end CFT.EllipsoidAssembly
