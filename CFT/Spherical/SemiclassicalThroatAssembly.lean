/-
  帽子の一様な Ω の半古典量子化、喉の YM モード、二つの n の Casimir の分離、
  帽子と首の倍率の足し算の否定、両極の正則性からの周期性と対蹠性。

  * α-XIII.7:基底状態の固有値 ½ と、拘束 3π²/g² = n + ½（準位の形は入力）
    から ℓ²/G = 4(n + ½)/(3π)、α = g²/(4π) = 3π/(4n + 2)。
  * α-XIV.5:喉のモード e^{−s/2}cos(√3 s/2) は W″ + W′ + W = 0 をみたし、
    有効質量 −1 は BF 下限 −1/4 を下回る。モードは間隔 2π/√3 で符号を変え
    ながら e^{−π/√3} 倍になるので、節が無限に続く。
  * α-XIV.7:実のウェイト h の Casimir h(h − 1) は −1/4 以上で、首の W の
    Casimir −1 = −1/4 − (√3/2)² にはならない。節の間隔は 2π/√3。
  * α-XIV.8:kl 成分から決まる (1 − W²)² の式、その微分の式、N₊ − N₋ から
    出る関係を合わせると、cos η の相異なる 4 点では両立しない。
  * α-XV.3:r = F(η + χ) − F(η − χ) が極 χ = π でも 0 なら F は周期 2π で、
    対蹠の写像 (η, χ) ↦ (η + π, π − χ) で r ↦ −r、r² は不変。
-/
import CFT.Spherical.ConformalFrameOmega
import CFT.Spherical.StaticSmoothnessMap
import CFT.Spherical.OmegaCloseItems
import CFT.Quantum.OmegaQuantumGeometry

open Real

namespace CFT.SemiclassicalThroat

/-- 種類：組立て定理（α-XIII.7、半古典）。
    強さ：基底状態 ψ = e^{−MΩ²/2} の固有値の式は点ごとに述べる。準位が
    n + ½ の形であること、YM のエネルギーを古典の帽子の値 3π²/g² に固定
    すること、演算子の順序によるずれがないことは主張に含めず、拘束
    3π²/g² = n + ½ を仮定として置く。
    仮定：G ≠ 0、g ≠ 0、M ≠ 0、拘束 3π²/g² = n + ½、ℓ² = 4πG/g²。
    結論：−(1/2M)ψ″ + (M/2)Ω²ψ = ½ψ（点ごと）、ℓ²/G = 4(n + ½)/(3π)、
    g²/(4π) = 3π/(4n + 2) -/
theorem semiclassical_quantization (G g l M x : ℝ) (n : ℕ)
    (hG : G ≠ 0) (hg : g ≠ 0) (hM : M ≠ 0)
    (hcon : 3 * π ^ 2 / g ^ 2 = (n : ℝ) + 1 / 2)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    -(1 / (2 * M)) * ((M ^ 2 * x ^ 2 - M) * rexp (-(M * x ^ 2) / 2))
        + M / 2 * x ^ 2 * rexp (-(M * x ^ 2) / 2)
      = 1 / 2 * rexp (-(M * x ^ 2) / 2)
    ∧ l ^ 2 / G = 4 * ((n : ℝ) + 1 / 2) / (3 * π)
    ∧ g ^ 2 / (4 * π) = 3 * π / (4 * (n : ℝ) + 2) := by
  have hq := CFT.Conformal.quantized G g (n : ℝ) hg (Nat.cast_nonneg n) hcon
  refine ⟨(CFT.Conformal.ground_state M x hM).2.2, ?_, hq.2⟩
  rw [hl, hq.1]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- 種類：補題（α-XIV.5 のモードの反周期性）。
    強さ：明示した関数の恒等式。場の方程式からの導出は含めない。
    仮定：なし。
    結論：W(s + 2π/√3) = −e^{−π/√3} W(s)、ただし W(s) = e^{−s/2}cos(√3 s/2) -/
theorem throat_mode_antiperiodic (s : ℝ) :
    exp (-((s + 2 * π / √3) / 2)) * cos (√3 / 2 * (s + 2 * π / √3))
      = -exp (-(π / √3)) * (exp (-(s / 2)) * cos (√3 / 2 * s)) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have harg : √3 / 2 * (s + 2 * π / √3) = √3 / 2 * s + π := by
    field_simp
    ring
  have hexp : -((s + 2 * π / √3) / 2) = -(s / 2) + -(π / √3) := by ring
  rw [harg, hexp, exp_add, cos_add_pi]
  ring

/-- 種類：補題（α-XIV.5 の節の列）。
    強さ：明示した関数の零点の列。節がこれで全部であることは述べない。
    仮定：なし。
    結論：すべての自然数 k について W(π/√3 + 2kπ/√3) = 0 -/
theorem throat_mode_zeros (k : ℕ) :
    exp (-((π / √3 + (k : ℝ) * (2 * π / √3)) / 2))
        * cos (√3 / 2 * (π / √3 + (k : ℝ) * (2 * π / √3))) = 0 := by
  induction k with
  | zero =>
      have h3 : (√3 : ℝ) ≠ 0 := by positivity
      have harg : √3 / 2 * (π / √3 + ((0 : ℕ) : ℝ) * (2 * π / √3)) = π / 2 := by
        field_simp
        ring
      rw [harg, cos_pi_div_two, mul_zero]
  | succ k ih =>
      have hstep := throat_mode_antiperiodic (π / √3 + (k : ℝ) * (2 * π / √3))
      rw [show π / √3 + (((k + 1 : ℕ) : ℝ)) * (2 * π / √3)
            = (π / √3 + (k : ℝ) * (2 * π / √3)) + 2 * π / √3 by
          push_cast
          ring, hstep, ih, mul_zero]

/-- 種類：組立て定理（α-XIV.5、喉の YM と BF 下限）。
    強さ：有効質量が −1 であること（喉の線形化の結果）は入力として数値の
    不等式 −1 < −1/4 の形で述べる。モードの微分方程式は明示した関数に
    ついての恒等式であり、節の列はその関数の零点である。
    仮定：なし（線形化と有効質量の同定は主張の外）。
    結論：−1 < −1/4、W″ + W′ + W = 0（点ごと）、節 π/√3 + 2kπ/√3 が
    すべての自然数 k について存在する -/
theorem throat_bf_oscillation :
    (-1 : ℝ) < -1 / 4
    ∧ (∀ s : ℝ, exp (-(s / 2)) * (-(1 / 2) * cos (√3 / 2 * s) + √3 / 2 * sin (√3 / 2 * s))
        + exp (-(s / 2)) * (-(1 / 2) * cos (√3 / 2 * s) - √3 / 2 * sin (√3 / 2 * s))
        + exp (-(s / 2)) * cos (√3 / 2 * s) = 0)
    ∧ ∀ k : ℕ, exp (-((π / √3 + (k : ℝ) * (2 * π / √3)) / 2))
        * cos (√3 / 2 * (π / √3 + (k : ℝ) * (2 * π / √3))) = 0 :=
  ⟨CFT.Smooth.bf_violation.1,
    fun s => (CFT.Smooth.throat_mode s).2.2,
    throat_mode_zeros⟩

/-- 種類：組立て定理（α-XIV.7、二つの n の Casimir の分離）。
    強さ：Casimir の値の分離と節の間隔だけを述べる。量子の n が離散系列の
    準位であること、古典の n が主系列に属することという表現の同定は
    主張に含めない。
    仮定：h は実数（実のウェイト）。
    結論：h(h − 1) ≥ −1/4、h(h − 1) ≠ −1/4 − (√3/2)²、
    (√3/2)·(2π/√3) = π -/
theorem two_n_casimir_separated (h : ℝ) :
    -1 / 4 ≤ h * (h - 1)
    ∧ h * (h - 1) ≠ -(1 / 4 : ℝ) - (√3 / 2) ^ 2
    ∧ √3 / 2 * (2 * π / √3) = π := by
  refine ⟨(CFT.OC.oc_discrete_casimir h).1, ?_, CFT.OC.oc_node_spacing⟩
  rw [CFT.OC.oc_principal]
  exact (CFT.OC.oc_discrete_casimir h).2

/-- 種類：組立て定理（α-XIV.8、倍率の足し算の否定、点ごとの形）。
    強さ：S = sin u を止め、cos η の 4 点での点ごとの関係式を仮定する。
    開集合の上での場の方程式からこれらの関係式が出ること、相異なる
    r の値をもつ 4 点の存在、ヌルエネルギー条件の破れは主張に含めない。
    仮定：S ≠ 0、σ ≠ 0、σ² = 1、A ≠ 0、B ≠ 0、C ≠ 0、各点で s ≠ 0、
    r の 4 値が相異なること、各点で kl 成分の式
    (1 − W²)² = S⁴(2A² + 4ABc/S³ + 2B²/S⁴)/2、W² = 1 − σr、
    D = (1 − W²)² の η 微分と u 微分の式、W_ηW_uS = ABsC。
    結論：False（4 点すべてで同時には成り立たない） -/
theorem no_superposition_pointwise (A B S C σ : ℝ)
    (c s r W We Wu : Fin 4 → ℝ)
    (hS : S ≠ 0) (hσ : σ ≠ 0) (hσ2 : σ ^ 2 = 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hs : ∀ i, s i ≠ 0)
    (hr : ∀ i j, i ≠ j → r i ≠ r j)
    (hkl : ∀ i, (1 - W i ^ 2) ^ 2
      = S ^ 4 * (2 * A ^ 2 + 4 * A * B * c i * (1 / S) ^ 3 + 2 * B ^ 2 * (1 / S) ^ 4) / 2)
    (hW : ∀ i, W i ^ 2 = 1 - σ * r i)
    (h1 : ∀ i, -4 * (W i * (1 - W i ^ 2)) * We i = -2 * A * B * s i * S)
    (h2 : ∀ i, -4 * (W i * (1 - W i ^ 2)) * Wu i
      = 4 * A ^ 2 * S ^ 3 * C + 2 * A * B * c i * C)
    (h3 : ∀ i, We i * Wu i * S = A * B * s i * C) : False := by
  have hlin : ∀ i, 1 - W i ^ 2 = σ * r i := by
    intro i
    linarith [hW i]
  have hD : ∀ i, r i ^ 2 = A ^ 2 * S ^ 4 + 2 * A * B * c i * S + B ^ 2 := by
    intro i
    have hDi : (1 - W i ^ 2) ^ 2 = A ^ 2 * S ^ 4 + 2 * A * B * c i * S + B ^ 2 := by
      rw [hkl i]
      exact CFT.OQ.oq_D A B (c i) S hS
    rw [hlin i, mul_pow, hσ2, one_mul] at hDi
    exact hDi
  have hrel : ∀ i, -(S ^ 2 * (2 * A ^ 2 * S ^ 3 + A * B * c i))
      = 4 * (1 - σ * r i) * r i ^ 2 := by
    intro i
    have hDprod : (1 - W i ^ 2) ^ 2 = r i ^ 2 := by
      rw [hlin i, mul_pow, hσ2, one_mul]
    have hp := CFT.OQ.oq_product A B (c i) (s i) S C (W i) (We i) (Wu i) (r i ^ 2)
      (h1 i) (h2 i) (h3 i) hDprod
    have hfac : A * B * s i * C ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) (hs i)) hC
    have hbrack : 4 * W i ^ 2 * r i ^ 2
        + S ^ 2 * (2 * A ^ 2 * S ^ 3 + A * B * c i) = 0 :=
      (mul_eq_zero.mp hp).resolve_left hfac
    rw [hW i] at hbrack
    linear_combination -hbrack
  exact CFT.OQ.oq_no_superposition A B S σ c r hσ hr hD hrel

/-- 種類：組立て定理（α-XV.3、両極の正則性と対蹠性）。
    強さ：r = F(η + χ) − F(η − χ) の形（ダランベールの形）と、極 χ = π で
    r = 0 であることを仮定する。Ω の符号の反転と計量 Ω²ĝ の不変性への
    読み替えは、sin(π − χ) = sin χ によるもので、主張は r と r² の形で述べる。
    仮定：すべての η について F(η + π) − F(η − π) = 0。
    結論：F は周期 2π、対蹠の写像で r ↦ −r、r² は不変 -/
theorem periodic_antipodal (F : ℝ → ℝ)
    (hpole : ∀ η, F (η + π) - F (η - π) = 0) :
    (∀ x, F (x + 2 * π) = F x)
    ∧ ∀ η χ : ℝ, F ((η + π) + (π - χ)) - F ((η + π) - (π - χ))
        = -(F (η + χ) - F (η - χ))
      ∧ (F ((η + π) + (π - χ)) - F ((η + π) - (π - χ))) ^ 2
        = (F (η + χ) - F (η - χ)) ^ 2 := by
  have hper := CFT.OQ.oq_periodic F hpole
  refine ⟨hper, fun η χ => ⟨CFT.OQ.oq_antipodal F hper η χ, ?_⟩⟩
  rw [CFT.OQ.oq_antipodal F hper η χ]
  ring

end CFT.SemiclassicalThroat
