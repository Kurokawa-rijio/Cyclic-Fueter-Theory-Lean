/-
  首の回転とブーストへの分解の組立て

  首の同期座標 −dt² + cos²(t/ℓ)dz² + ℓ²dΩ² では、球面の半径が
  時間によらないため r′ = 0 であり、球対称な切り口のスピン接続は
  単極子の成分 cos θ dφ とその反対称な相手だけをもつ。外曲率は
  z の向きだけに現れ、K^z_z = −tan(t/ℓ)/ℓ で、球面の二つの向きの
  成分は 0 である。したがって跡の二乗と成分の二乗和は打ち消し合い、
  スカラー拘束は ³R = 16πGρ に帰着する。首では ³R = 2/ℓ²、
  ρ = 1/(2g²ℓ⁴) なので、拘束が成り立つのは ℓ² = 4πG/g² のときに
  限る。z の向きの計量の因子 a = cos(t/ℓ) は ä = −a/ℓ² をみたし、
  二次元のスカラー曲率 2ä/a は −2/ℓ² である。
-/
import CFT.Unification.ClaimAssemblyXIXII
import CFT.Junction.RootJunctionJump
import CFT.Quantum.JTFromReduction

open Real

namespace CFT.XII4NeckAssembly

/-- 種類：小命題（r′ = 0 でのスピン接続の全成分）。
    強さ：球対称な切り口のスピン接続の係数の定義に対する主張。
    スピン接続と Yang–Mills 場の同定は型に含めない。
    仮定：なし（S = sin θ、C = cos θ と置く）。
    結論：非零になりうる成分は単極子の ω^φ_θ の係数 cos θ と
    その反対称な相手 −cos θ だけで、他の成分はすべて 0 である。 -/
theorem xii4_spin_only_monopole (θ : ℝ) :
    ∀ a b i : Fin 3,
      CFT.Action.om 0 (sin θ) (cos θ) a b i
        = if a = 2 ∧ b = 1 ∧ i = 2 then cos θ
          else if a = 1 ∧ b = 2 ∧ i = 2 then -cos θ
          else 0 := by
  intro a b i
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [CFT.Action.om]

/-- 種類：組立て定理（首は回転とブーストへの分解であり、拘束は
    ℓ² = 4πG/g² と同値）。
    強さ：首の同期座標の計量の形、空間のスカラー曲率の式
    ³R = 2(1 − r′² − 2rr″)/r²、エネルギー密度の式、二次元の
    スカラー曲率が 2ä/a であることを入力とする主張。スピン接続と
    Yang–Mills 場の同定、比 K/Γ の位相 t/ℓ としての解釈、極分解が
    首の幾何として現れるという読みは型に含めない。
    仮定：ℓ ≠ 0、cos(t/ℓ) ≠ 0、g ≠ 0、G ≠ 0。
    結論：スピン接続は単極子の成分だけをもつ。外曲率は z の向きの
    K^z_z = −tan(t/ℓ)/ℓ だけで、球面の向きの計量成分は時間に
    よらない。a = cos(t/ℓ) について 2ä/a = −2/ℓ² である。
    ³R = 2/ℓ²、ρ = 1/(2g²ℓ⁴) であり、外曲率が一つの向きだけに
    あることによる相殺のもとで、拘束
    ³R + (K^z_z)² − (K^z_z)² = 16πGρ は ℓ² = 4πG/g² と同値である。
    位相の恒等式 (1 − i tan(t/ℓ))cos(t/ℓ) = e^{−it/ℓ} が成り立つ。 -/
theorem xii4_neck_rotation_boost_complete (l t θ G g : ℝ)
    (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hg : g ≠ 0) (hG : G ≠ 0) :
    (∀ a b i : Fin 3,
        CFT.Action.om 0 (sin θ) (cos θ) a b i
          = if a = 2 ∧ b = 1 ∧ i = 2 then cos θ
            else if a = 1 ∧ b = 2 ∧ i = 2 then -cos θ
            else 0)
      ∧ HasDerivAt (fun s => cos (s / l) ^ 2)
          (2 * cos (t / l) * (-sin (t / l) * (1 / l))) t
      ∧ 1 / 2 * (2 * cos (t / l) * (-sin (t / l) * (1 / l))) / cos (t / l) ^ 2
          = -(sin (t / l) / cos (t / l)) / l
      ∧ HasDerivAt (fun _ : ℝ => l ^ 2) 0 t
      ∧ HasDerivAt (fun _ : ℝ => l ^ 2 * sin θ ^ 2) 0 t
      ∧ HasDerivAt (fun τ => -(sin (τ / l)) * (1 / l))
          (-(cos (t / l)) * (1 / l) * (1 / l)) t
      ∧ 2 * (-(cos (t / l)) * (1 / l) * (1 / l)) / cos (t / l) = -2 / l ^ 2
      ∧ CFT.RootJunction.R3 l 0 0 = 2 / l ^ 2
      ∧ CFT.EYM.rho g 0 0 l = 1 / (2 * g ^ 2 * l ^ 4)
      ∧ (CFT.RootJunction.R3 l 0 0
            + (-(sin (t / l) / cos (t / l)) / l + 0 + 0) ^ 2
            - ((-(sin (t / l) / cos (t / l)) / l) ^ 2 + 0 ^ 2 + 0 ^ 2)
          = 16 * π * G * CFT.EYM.rho g 0 0 l
        ↔ l ^ 2 = 4 * π * G / g ^ 2)
      ∧ (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
            * (cos (t / l) : ℂ)
          = Complex.exp (-((t / l : ℝ) : ℂ) * Complex.I) := by
  have hext := CFT.SelfDual.neck_extrinsic l t hl hc
  have hcurv := CFT.JT.neck_metric_curvature l t hl hc
  have hR3 : CFT.RootJunction.R3 l 0 0 = 2 / l ^ 2 :=
    (CFT.RootJunction.curvature_jump l hl).2
  have hrho : CFT.EYM.rho g 0 0 l = 1 / (2 * g ^ 2 * l ^ 4) :=
    (CFT.EYM.neck_stress g l hg hl).1
  have hconstraint :
      CFT.RootJunction.R3 l 0 0
          + (-(sin (t / l) / cos (t / l)) / l + 0 + 0) ^ 2
          - ((-(sin (t / l) / cos (t / l)) / l) ^ 2 + 0 ^ 2 + 0 ^ 2)
        = 16 * π * G * CFT.EYM.rho g 0 0 l
      ↔ l ^ 2 = 4 * π * G / g ^ 2 := by
    have hcancel :
        CFT.RootJunction.R3 l 0 0
            + (-(sin (t / l) / cos (t / l)) / l + 0 + 0) ^ 2
            - ((-(sin (t / l) / cos (t / l)) / l) ^ 2 + 0 ^ 2 + 0 ^ 2)
          = 2 / l ^ 2 := by
      rw [hR3]
      ring
    rw [hcancel, hrho]
    exact eq_comm.trans (CFT.EYM.ell_neck G g l hg hl hG)
  exact ⟨xii4_spin_only_monopole θ, hext.1, hext.2,
    hasDerivAt_const t (l ^ 2), hasDerivAt_const t (l ^ 2 * sin θ ^ 2),
    hcurv.2.1, hcurv.2.2, hR3, hrho, hconstraint,
    CFT.SelfDual.phase_lemma (t / l) hc⟩

end CFT.XII4NeckAssembly
