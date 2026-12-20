/-
  帽子の領域だけの仮定での Killing スピノルの不存在：組立て。

  帽子（閉じた放射 FRW、共形時間 η）の場の方程式の tt 成分
  a′² + a² = ℓ² と θθ 成分 2aa″ − a′² + a² + ℓ² = 0 から
  a″ = −a が従い（`CFT.S5.cap_accel`）、時間対称な初期値
  a(0) = ℓ、a′(0) = 0 のもとで帽子の領域 0 ≤ η < π/2 では
  a = ℓ cos η である（`CFT.FixGeo.cap_unique_local`）。
  曲率の不変量 K = 24ℓ⁴/a⁸ は χ によらず η について狭義に増えるので、
  Killing スピノルの双線形が定める Killing ベクトルが K を保つことと
  両立しない（`CFT.FixGeo.no_killing_spinor_local`）。
  仮定はすべて帽子の領域 0 ≤ η < π/2、0 < χ < π/2 − η の中だけに置く。
-/
import CFT.Spherical.SliceGlobalPhases
import CFT.Spherical.GoursatEvolutionConstraints

open Real Set

namespace CFT.NoKillingSpinorAssembly

/-- 組立て定理：帽子の場の方程式（tt・θθ 成分、帽子の領域だけ）と
    時間対称な初期値から a = ℓ cos η（0 ≤ η < π/2）であり、
    曲率の不変量 K = 24ℓ⁴/a⁸ のもとでは Killing スピノルは存在しない
    （スピノルの存在を表す仮定は両立しない）。
    種類：組立て定理／強さ：`CFT.S5.cap_accel`（場の方程式から a″ = −a）、
    `CFT.FixGeo.cap_unique_local`（a = ℓ cos η）、
    `CFT.FixGeo.no_killing_spinor_local`（不存在）の合成／
    仮定：ℓ > 0、a ≠ 0 と場の方程式の二成分
    a′² + a² = ℓ²、2aa″ − a′² + a² + ℓ² = 0（いずれも 0 ≤ η < π/2）、
    初期値 a(0) = ℓ、a′(0) = 0、
    曲率の不変量の式 K(η, χ) = 24ℓ⁴/a(η)⁸
    （0 < η < π/2、0 < χ < π/2 − η）、
    双線形の時間成分 K^η = ε†ε/a（ε ≠ 0）、
    Killing ベクトルが K を保つ式 K^η ∂_η K + K^χ ∂_χ K = 0
    （同じ領域）、K の η・χ 微分の存在 -/
theorem no_killing_spinor_cap_assembly (l : ℝ) (hl : 0 < l) (a ad add : ℝ → ℝ)
    (ha : ∀ η ∈ Ico 0 (π / 2), HasDerivAt a (ad η) η)
    (hadd : ∀ η ∈ Ico 0 (π / 2), HasDerivAt ad (add η) η)
    (hane : ∀ η ∈ Ico 0 (π / 2), a η ≠ 0)
    (h00 : ∀ η ∈ Ico 0 (π / 2), ad η ^ 2 + a η ^ 2 = l ^ 2)
    (h22 : ∀ η ∈ Ico 0 (π / 2), 2 * a η * add η - ad η ^ 2 + a η ^ 2 + l ^ 2 = 0)
    (h0 : a 0 = l) (hd0 : ad 0 = 0)
    (Kr : ℝ → ℝ → ℝ)
    (hKr : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η), Kr η χ = 24 * l ^ 4 * ((a η) ^ 8)⁻¹)
    (Kη Kχ : ℝ → ℝ → ℝ) (ε : ℝ → ℝ → Fin 4 → ℝ × ℝ) (hε : ∀ η χ, ε η χ ≠ 0)
    (hKη : ∀ η χ, Kη η χ = (∑ i, ((ε η χ i).1 ^ 2 + (ε η χ i).2 ^ 2)) / a η)
    (dKη dKχ : ℝ → ℝ → ℝ)
    (hdη : ∀ η χ, HasDerivAt (fun s => Kr s χ) (dKη η χ) η)
    (hdχ : ∀ η χ, HasDerivAt (fun s => Kr η s) (dKχ η χ) χ)
    (hKill : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η),
      Kη η χ * dKη η χ + Kχ η χ * dKχ η χ = 0) :
    (∀ η ∈ Ico 0 (π / 2), a η = l * cos η) ∧ False := by
  have had : ∀ η ∈ Ico 0 (π / 2), HasDerivAt ad (-a η) η := by
    intro η hη
    have hacc : add η = -a η :=
      CFT.S5.cap_accel (a η) (ad η) (add η) l (hane η hη) (h00 η hη) (h22 η hη)
    have h := hadd η hη
    rw [hacc] at h
    exact h
  exact ⟨CFT.FixGeo.cap_unique_local l a ad ha had h0 hd0,
    CFT.FixGeo.no_killing_spinor_local l hl a ad ha had h0 hd0 Kr hKr Kη Kχ ε hε hKη
      dKη dKχ hdη hdχ hKill⟩

end CFT.NoKillingSpinorAssembly
