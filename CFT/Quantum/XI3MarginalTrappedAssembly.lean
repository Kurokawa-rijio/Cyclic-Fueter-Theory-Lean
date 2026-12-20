/-
  帽子の捕捉面：波面の上の周辺的な捕捉と首の球の組立て。

  スケール因子 a = ℓ cos η の帽子では、外向きの膨張に比例する量は
  (a′ sin χ + a cos χ)/(a sin χ) = cot χ − tan η
  = cos(χ + η)/(sin χ cos η) と書ける。0 < η < π/2 の各時刻で、
  波面 χ + η = π/2 の内側ではこの量は正で内向きの量は負であり
  （捕捉はない）、波面の上でのみ外向きの量が消えて周辺的に
  捕捉され、それは崩壊 η = π/2 の前にある。半径が ℓ で一定の
  首の球では、半径の微分は消える。
-/
import CFT.Quantum.XINeckWGCAssembly

open Real

namespace CFT.XI3Assembly

/-- 種類:組立て(膨張の式、帽子の内側で捕捉がないこと、波面での
    周辺的な捕捉とその一意性、首の球の半径の微分が消えることの
    部品を、崩壊前の各時刻での一つの連言に接続)。
    強さ:0 < η < π/2、ℓ ≠ 0 のもとで、膨張の式
    (a′ sin χ + a cos χ)/(a sin χ) = cot χ − tan η
    = cos(χ + η)/(sin χ cos η)（a = ℓ cos η）、波面の内側での
    θ₊ > 0 かつ θ₋ < 0、波面の上での θ₊ = 0 かつ θ₋ < 0、
    θ₊ = 0 になるのが波面の上だけであること、首の球の半径の
    微分が 0 であることがすべて従うことまで示す。θ± そのものを
    計量のヌル膨張として導く段、首の球で θ± = 0 であることの
    同定、厳密に捕捉された球（θ₊ < 0）の有無は型には入って
    いない。
    仮定:0 < η < π/2、ℓ ≠ 0（θ₊、θ₋ は cot χ ∓ tan η の形で
    与える）。 -/
theorem xi3_marginal_at_front_and_neck (η l t : ℝ)
    (hη : 0 < η) (hη2 : η < π / 2) (hl : l ≠ 0) :
    (∀ χ : ℝ, sin χ ≠ 0 →
      (-(l * sin η) * sin χ + l * cos η * cos χ) / (l * cos η * sin χ)
        = cos χ / sin χ - sin η / cos η ∧
      cos χ / sin χ - sin η / cos η = cos (χ + η) / (sin χ * cos η)) ∧
    (∀ χ : ℝ, 0 < χ → χ + η < π / 2 →
      0 < cos χ / sin χ - sin η / cos η ∧
      -(cos χ / sin χ) - sin η / cos η < 0) ∧
    (cos (π / 2 - η) / sin (π / 2 - η) - sin η / cos η = 0 ∧
      -(cos (π / 2 - η) / sin (π / 2 - η)) - sin η / cos η < 0) ∧
    (∀ χ : ℝ, 0 < χ → χ < π / 2 →
      cos χ / sin χ - sin η / cos η = 0 → χ + η = π / 2) ∧
    HasDerivAt (fun _ : ℝ => l) 0 t := by
  have hcos : cos η ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη2⟩).ne'
  obtain ⟨hcap, hfront, huniq⟩ :=
    CFT.XIAssembly.xi3_marginal_exactly_at_front_before_collapse η hη hη2
  exact ⟨fun χ hχ => CFT.Second.expansion_cap l χ η hl hχ hcos,
    hcap, hfront, huniq, CFT.FixNeck.neck_marginal l t⟩

end CFT.XI3Assembly
