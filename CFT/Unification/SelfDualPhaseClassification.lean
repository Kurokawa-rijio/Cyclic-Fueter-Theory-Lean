/-
  Hawking–Page 型の比較の温度による完全な分類と、帽子・首の
  自己双対接続の係数の極形式

  * 自由エネルギーの差 F = (r/4G)(1 − r²/L²) と温度
    T(r) = (1 + 3r²/L²)/(4πr) について、転移の温度 1/(πL) との差は
    (r − L)(3r − L)/(4πrL²) と因数分解される。したがって
    T(r) = 1/(πL) となるのは r = L/3 と r = L のときに限る。
    小さい半径 r < L/3 では F > 0 であるのに温度は転移の温度より
    高く、L/3 < r < L では F > 0 かつ温度は転移の温度より低く、
    r > L では F < 0 かつ温度は転移の温度より高い。温度が等しい
    二つの半径については r₁ = r₂ または r₁r₂ = L²/3 であり、
    小半径の枝では温度は狭義単調に下がる。質量
    M = (r/2G)(1 + r²/L²) とエントロピー S = πr²/G のもとでは
    F = M − TS が成り立つ。
  * 帽子の自己双対接続の係数 c = 1 + iȧ については、Friedmann の式
    ȧ² + 1 = (8πG/3)ρa² は |c|² がその右辺に等しいこととも、
    曲率の係数 c² − 2c がその右辺の負数に等しいこととも同値である。
    帽子 c = 1 − i tan η（η ∈ (−π/2, π/2)）は極形式
    c = (1/cos η)e^{−iη} をもち、η は c から一意に決まる。
  * 首では、ブーストの係数 K^z_z = −tan(t/ℓ)/ℓ に対して
    1 + iℓK^z_z = 1 − i tan(t/ℓ) であり、t/ℓ ∈ (−π/2, π/2) では
    その偏角は −t/ℓ、絶対値は 1/cos(t/ℓ) である。K^z_z の時間微分は
    −(1/ℓ² + (K^z_z)²) であり、符号は t の符号と逆である。
-/
import CFT.Quantum.XI6HawkingPageLambda
import CFT.Unification.SelfDualCapAssembly
import CFT.Unification.XII4NeckRotationBoostAssembly

open Real

namespace CFT.SelfDualPhaseClassification

/-! ### XI.6 Hawking–Page 型の比較：温度による完全な分類 -/

/-- 種類：推論段（転移の温度との差の因数分解と相の完全な分類）。
    強さ：自由エネルギーと温度の式を入力とする主張。小半径の枝
    r < L/3 を含むすべての r > 0 について、温度と転移の温度の
    大小・等号と、自由エネルギーの符号の対応まで示す。F と温度の
    式そのものの導出と、実効的な負の宇宙定数の同定は型に
    入っていない。
    仮定：r > 0、L > 0、G > 0。
    結論：T(r) − 1/(πL) = (r − L)(3r − L)/(4πrL²) であり、
    T(r) = 1/(πL) は r = L/3 または r = L と同値である。
    r < L/3 なら F > 0 かつ T(r) > 1/(πL)、L/3 < r < L なら
    F > 0 かつ T(r) < 1/(πL)、r > L なら F < 0 かつ
    T(r) > 1/(πL) である。 -/
theorem xi6_temperature_transition_complete (r L G : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G) :
    (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) - 1 / (π * L)
        = (r - L) * (3 * r - L) / (4 * π * r * L ^ 2) ∧
    ((1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) = 1 / (π * L)
      ↔ r = L / 3 ∨ r = L) ∧
    (r < L / 3 → 0 < r / (4 * G) * (1 - r ^ 2 / L ^ 2) ∧
      1 / (π * L) < (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)) ∧
    (L / 3 < r → r < L → 0 < r / (4 * G) * (1 - r ^ 2 / L ^ 2) ∧
      (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) < 1 / (π * L)) ∧
    (L < r → r / (4 * G) * (1 - r ^ 2 / L ^ 2) < 0 ∧
      1 / (π * L) < (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)) := by
  have hπ : 0 < π := pi_pos
  have hr' : r ≠ 0 := hr.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hπ' : π ≠ 0 := pi_ne_zero
  have hden : (0 : ℝ) < 4 * π * r * L ^ 2 := by positivity
  have hid : (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) - 1 / (π * L)
      = (r - L) * (3 * r - L) / (4 * π * r * L ^ 2) := by
    field_simp
    ring
  have hdiagram :=
    CFT.XIAssembly.xi6_hawking_page_phase_diagram r L G hr hL hG
  refine ⟨hid, ?_, fun h => ⟨hdiagram.2.2.1.mpr (by linarith), ?_⟩,
    fun h1 h2 => ⟨hdiagram.2.2.1.mpr h2, ?_⟩,
    fun h => ⟨hdiagram.1.mpr h, ?_⟩⟩
  · constructor
    · intro h
      have h0 : (r - L) * (3 * r - L) / (4 * π * r * L ^ 2) = 0 := by
        rw [← hid, h, sub_self]
      have h1 : (r - L) * (3 * r - L) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden.ne'
      rcases mul_eq_zero.mp h1 with h2 | h2
      · right; linarith [sub_eq_zero.mp h2]
      · left; linarith [sub_eq_zero.mp h2]
    · intro h
      have h1 : (r - L) * (3 * r - L) = 0 := by
        rcases h with h | h <;> rw [h] <;> ring
      have h0 : (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) - 1 / (π * L) = 0 := by
        rw [hid, h1]; simp
      linarith
  · have hpos : 0 < (r - L) * (3 * r - L) / (4 * π * r * L ^ 2) :=
      div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hden
    linarith [hid ▸ hpos]
  · have hneg : (r - L) * (3 * r - L) / (4 * π * r * L ^ 2) < 0 :=
      div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hden
    linarith [hid ▸ hneg]
  · have hpos : 0 < (r - L) * (3 * r - L) / (4 * π * r * L ^ 2) :=
      div_pos (mul_pos (by linarith) (by linarith)) hden
    linarith [hid ▸ hpos]

/-- 種類：推論段（等しい温度をもつ二つの半径と小半径の枝の単調性）。
    強さ：温度の式を入力とする主張。温度の差の因数分解から、
    等温の半径の組の完全な記述と、両枝での単調性まで示す。
    仮定：r₁ > 0、r₂ > 0、L > 0。
    結論：T(r₂) − T(r₁) = (r₂ − r₁)(3r₁r₂ − L²)/(4πr₁r₂L²) であり、
    T(r₁) = T(r₂) は r₁ = r₂ または r₁r₂ = L²/3 と同値である。
    r₁ < r₂ かつ 3r₁r₂ < L² なら T(r₂) < T(r₁) であり、
    r₁ < r₂ かつ L² < 3r₁r₂ なら T(r₁) < T(r₂) である。 -/
theorem xi6_temperature_two_radii (r₁ r₂ L : ℝ)
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hL : 0 < L) :
    (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)
        - (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)
      = (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2)
          / (4 * π * r₁ * r₂ * L ^ 2) ∧
    ((1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)
        = (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)
      ↔ r₁ = r₂ ∨ r₁ * r₂ = L ^ 2 / 3) ∧
    (r₁ < r₂ → 3 * r₁ * r₂ < L ^ 2 →
      (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)
        < (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)) ∧
    (r₁ < r₂ → L ^ 2 < 3 * r₁ * r₂ →
      (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)
        < (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)) := by
  have hπ : 0 < π := pi_pos
  have h₁' : r₁ ≠ 0 := h₁.ne'
  have h₂' : r₂ ≠ 0 := h₂.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hπ' : π ≠ 0 := pi_ne_zero
  have hden : (0 : ℝ) < 4 * π * r₁ * r₂ * L ^ 2 := by positivity
  have hdiff : (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)
        - (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)
      = (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2)
          / (4 * π * r₁ * r₂ * L ^ 2) := by
    field_simp
    ring
  refine ⟨hdiff, ?_, fun hlt hsmall => ?_,
    fun hlt hlarge =>
      CFT.XI6Lambda.xi6_temperature_monotone_large r₁ r₂ L h₁ h₂ hL hlt hlarge⟩
  · constructor
    · intro h
      have h0 : (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2)
          / (4 * π * r₁ * r₂ * L ^ 2) = 0 := by
        rw [← hdiff, ← h, sub_self]
      have h1 : (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden.ne'
      rcases mul_eq_zero.mp h1 with h2 | h2
      · left; linarith [sub_eq_zero.mp h2]
      · right; linarith [sub_eq_zero.mp h2]
    · intro h
      have h1 : (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2) = 0 := by
        rcases h with h | h
        · rw [← h]; ring
        · have h2 : 3 * r₁ * r₂ - L ^ 2 = 0 := by linarith
          rw [h2]; ring
      have h0 : (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)
          - (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁) = 0 := by
        rw [hdiff, h1]; simp
      linarith
  · have hneg : (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2)
        / (4 * π * r₁ * r₂ * L ^ 2) < 0 :=
      div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hden
    linarith [hdiff ▸ hneg]

/-- 種類：組立て（自由エネルギーは質量から温度とエントロピーの積を
    引いたもの）。
    強さ：質量 M = (r/2G)(1 + r²/L²)、エントロピー S = πr²/G、
    温度と自由エネルギーの式を入力とする主張。これらの量の
    幾何学的な同定そのものは型に入っていない。
    仮定：r > 0、L > 0、G > 0。
    結論：M > 0、S > 0 であり、TS = (r/4G)(1 + 3r²/L²)、
    M − TS = F である。 -/
theorem xi6_mass_entropy_free_energy (r L G : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G) :
    0 < r / (2 * G) * (1 + r ^ 2 / L ^ 2) ∧
    0 < π * r ^ 2 / G ∧
    (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) * (π * r ^ 2 / G)
      = r / (4 * G) * (1 + 3 * r ^ 2 / L ^ 2) ∧
    r / (2 * G) * (1 + r ^ 2 / L ^ 2)
        - (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) * (π * r ^ 2 / G)
      = r / (4 * G) * (1 - r ^ 2 / L ^ 2) := by
  have hπ : 0 < π := pi_pos
  have hr' : r ≠ 0 := hr.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hG' : G ≠ 0 := hG.ne'
  have hπ' : π ≠ 0 := pi_ne_zero
  refine ⟨by positivity, by positivity, ?_, ?_⟩ <;> field_simp <;> ring

/-! ### XII.3 帽子の自己双対接続：Friedmann の式との同値と極形式 -/

/-- 種類：推論段（Friedmann の式と自己双対接続の係数の同値）。
    強さ：係数 c = 1 + iȧ についての主張。接続が A = Γ + iK の形で
    あることの同定、Γ が回転、K がブーストであることの同定、
    自己双対の変数での拘束が通常の拘束と同値であることは型に
    入っていない。
    仮定：なし（密度の結論では G > 0、a ≠ 0）。
    結論：|c|² = (8πG/3)ρa² は Friedmann の式 ȧ² + 1 = (8πG/3)ρa² と
    同値であり、−(c² − 2c) がその右辺に等しいことも同値である。
    G > 0、a ≠ 0 のもとで Friedmann の式が成り立てば密度は
    ρ = (ȧ² + 1)/((8πG/3)a²) と決まり、正である。 -/
theorem xii3_friedmann_iff_selfdual (G ρ a ad : ℝ) :
    (Complex.normSq (1 + Complex.I * (ad : ℂ))
        = 8 * π * G / 3 * ρ * a ^ 2
      ↔ ad ^ 2 + 1 = 8 * π * G / 3 * ρ * a ^ 2) ∧
    (-((1 + Complex.I * (ad : ℂ)) ^ 2
          - 2 * (1 + Complex.I * (ad : ℂ)))
        = ((8 * π * G / 3 * ρ * a ^ 2 : ℝ) : ℂ)
      ↔ ad ^ 2 + 1 = 8 * π * G / 3 * ρ * a ^ 2) ∧
    (0 < G → a ≠ 0 → ad ^ 2 + 1 = 8 * π * G / 3 * ρ * a ^ 2 →
      ρ = (ad ^ 2 + 1) / ((8 * π * G / 3) * a ^ 2) ∧ 0 < ρ) := by
  refine ⟨?_, ?_, fun hG ha h => ?_⟩
  · rw [CFT.SelfDual.norm_c]
    constructor <;> intro h <;> linarith
  · rw [CFT.SelfDual.curvature_real, neg_neg]
    constructor
    · intro h
      have h2 : (1 + ad ^ 2 : ℝ) = 8 * π * G / 3 * ρ * a ^ 2 :=
        Complex.ofReal_inj.mp h
      linarith
    · intro h
      have h2 : (1 + ad ^ 2 : ℝ) = 8 * π * G / 3 * ρ * a ^ 2 := by linarith
      exact_mod_cast h2
  · have hcoef : (8 * π * G / 3) * a ^ 2 ≠ 0 := by
      apply mul_ne_zero _ (pow_ne_zero 2 ha)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero)
        hG.ne') (by norm_num)
    have hρ : ρ = (ad ^ 2 + 1) / ((8 * π * G / 3) * a ^ 2) := by
      rw [eq_div_iff hcoef]
      linear_combination -h
    refine ⟨hρ, ?_⟩
    rw [hρ]
    apply div_pos
    · nlinarith [sq_nonneg ad]
    · apply mul_pos _ (sq_pos_of_ne_zero ha)
      exact div_pos (mul_pos (mul_pos (by norm_num) pi_pos) hG) (by norm_num)

/-- 種類：推論段（帽子の係数の極形式と共形時間の一意性）。
    強さ：係数 c = 1 − i tan η についての主張。η が共形時間で
    あることの同定と、接続への同定は型に入っていない。
    仮定：η、η₁、η₂ ∈ (−π/2, π/2)。
    結論：c = (1/cos η)e^{−iη} であり c ≠ 0 である。
    η₁ と η₂ に対して係数が等しければ η₁ = η₂ である。 -/
theorem xii3_cap_polar_and_injective (η η₁ η₂ : ℝ)
    (hη : η ∈ Set.Ioo (-(π / 2)) (π / 2))
    (hη₁ : η₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (hη₂ : η₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    (1 + Complex.I * ((-(sin η / cos η) : ℝ) : ℂ))
        = ((1 / cos η : ℝ) : ℂ) * Complex.exp (-(η : ℂ) * Complex.I) ∧
    (1 + Complex.I * ((-(sin η / cos η) : ℝ) : ℂ)) ≠ 0 ∧
    ((1 + Complex.I * ((-(sin η₁ / cos η₁) : ℝ) : ℂ))
        = (1 + Complex.I * ((-(sin η₂ / cos η₂) : ℝ) : ℂ))
      → η₁ = η₂) := by
  have hcos : 0 < cos η := Real.cos_pos_of_mem_Ioo hη
  have hcosC : (cos η : ℂ) ≠ 0 := by exact_mod_cast hcos.ne'
  have hphase := CFT.SelfDual.phase_lemma η hcos.ne'
  have hc_eq : ∀ θ : ℝ,
      (1 + Complex.I * ((-(sin θ / cos θ) : ℝ) : ℂ)) = CFT.QG8.qg8c θ := by
    intro θ
    unfold CFT.QG8.qg8c
    rw [Real.tan_eq_sin_div_cos]
    push_cast
    ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · apply mul_right_cancel₀ hcosC
    rw [hphase]
    push_cast
    field_simp
    exact (mul_div_cancel_right₀ _
      (by rw [← Complex.ofReal_cos]; exact hcosC)).symm
  · rw [hc_eq η]
    exact CFT.QG8.qg8c_ne_zero η
  · have harg := congrArg Complex.arg h
    rw [hc_eq η₁, hc_eq η₂, CFT.QG8.qg8c_arg η₁ hη₁,
      CFT.QG8.qg8c_arg η₂ hη₂] at harg
    linarith

/-! ### XII.4 首の回転とブースト：位相の偏角と外曲率の発展 -/

/-- 種類：推論段（首のブーストの係数の位相）。
    強さ：首の外曲率 K^z_z = −tan(t/ℓ)/ℓ と複素数 1 + iℓK^z_z に
    ついての主張。首の計量の形、スピン接続と Yang–Mills 場の同定、
    比 K/Γ の位相 t/ℓ としての解釈は型に入っていない。
    仮定：ℓ ≠ 0、t/ℓ ∈ (−π/2, π/2)。
    結論：ℓK^z_z = −tan(t/ℓ) であり、1 + iℓK^z_z の偏角は −t/ℓ、
    絶対値は 1/cos(t/ℓ)、大きさの二乗は 1/cos²(t/ℓ) で、極形式
    (1/cos(t/ℓ))e^{−it/ℓ} をもつ。 -/
theorem xii4_neck_phase_arg_abs (l t : ℝ) (hl : l ≠ 0)
    (hφ : t / l ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    l * (-(sin (t / l) / cos (t / l)) / l) = -(sin (t / l) / cos (t / l)) ∧
    Complex.arg (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
      = -(t / l) ∧
    Complex.abs (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
      = 1 / cos (t / l) ∧
    Complex.normSq (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
      = 1 / cos (t / l) ^ 2 ∧
    (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
      = ((1 / cos (t / l) : ℝ) : ℂ)
          * Complex.exp (-((t / l : ℝ) : ℂ) * Complex.I) := by
  have hcos : 0 < cos (t / l) := Real.cos_pos_of_mem_Ioo hφ
  have hcosC : (cos (t / l) : ℂ) ≠ 0 := by exact_mod_cast hcos.ne'
  have hphase := CFT.SelfDual.phase_lemma (t / l) hcos.ne'
  have hc_eq :
      (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
        = CFT.QG8.qg8c (t / l) := by
    unfold CFT.QG8.qg8c
    rw [Real.tan_eq_sin_div_cos]
    push_cast
    ring
  refine ⟨by field_simp; ring, ?_, ?_, ?_, ?_⟩
  · rw [hc_eq]; exact CFT.QG8.qg8c_arg (t / l) hφ
  · rw [hc_eq]; exact CFT.QG8.qg8c_abs (t / l) hcos
  · rw [hc_eq]; exact CFT.QG8.qg8c_normSq (t / l) hcos.ne'
  · apply mul_right_cancel₀ hcosC
    rw [hphase]
    push_cast
    field_simp
    exact (mul_div_cancel_right₀ _
      (by rw [← Complex.ofReal_div, ← Complex.ofReal_cos]; exact hcosC)).symm

/-- 種類：推論段（首の外曲率の発展方程式と符号）。
    強さ：関数 K(t) = −tan(t/ℓ)/ℓ についての主張。首の計量の形と、
    この関数が外曲率であることの同定は型に入っていない。
    仮定：ℓ > 0、cos(t/ℓ) ≠ 0（符号の結論では t/ℓ ∈ (−π/2, π/2)）。
    結論：K は微分可能で K′(t) = −(1/ℓ² + K(t)²) であり、とくに
    K′(t) < 0 である。t/ℓ ∈ (−π/2, π/2) の範囲では、t > 0 なら
    K(t) < 0、t = 0 なら K(t) = 0、t < 0 なら K(t) > 0 である。 -/
theorem xii4_extrinsic_evolution_sign (l t : ℝ) (hl : 0 < l)
    (hc : cos (t / l) ≠ 0) :
    HasDerivAt (fun s => -(sin (s / l) / cos (s / l)) / l)
        (-(1 / l ^ 2 + (-(sin (t / l) / cos (t / l)) / l) ^ 2)) t ∧
    -(1 / l ^ 2 + (-(sin (t / l) / cos (t / l)) / l) ^ 2) < 0 ∧
    (t / l ∈ Set.Ioo (-(π / 2)) (π / 2) → 0 < t →
      -(sin (t / l) / cos (t / l)) / l < 0) ∧
    (t = 0 → -(sin (t / l) / cos (t / l)) / l = 0) ∧
    (t / l ∈ Set.Ioo (-(π / 2)) (π / 2) → t < 0 →
      0 < -(sin (t / l) / cos (t / l)) / l) := by
  have hfun : (fun s => -(sin (s / l) / cos (s / l)) / l)
      = fun s => -(1 / l) * tan (s / l) := by
    funext s
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hderiv : HasDerivAt (fun s => -(sin (s / l) / cos (s / l)) / l)
      (-(1 / l) * ((1 / cos (t / l) ^ 2) * (1 / l))) t := by
    rw [hfun]
    exact ((Real.hasDerivAt_tan hc).comp t
      ((hasDerivAt_id t).div_const l)).const_mul (-(1 / l))
  have hval : -(1 / l) * ((1 / cos (t / l) ^ 2) * (1 / l))
      = -(1 / l ^ 2 + (-(sin (t / l) / cos (t / l)) / l) ^ 2) := by
    have hl' : l ≠ 0 := hl.ne'
    have hsum : 1 / l ^ 2 + (-(sin (t / l) / cos (t / l)) / l) ^ 2
        = (sin (t / l) ^ 2 + cos (t / l) ^ 2) / (l ^ 2 * cos (t / l) ^ 2) := by
      field_simp
      linear_combination l ^ 4 * cos (t / l) ^ 2
        * Real.sin_sq_add_cos_sq (t / l)
    rw [hsum, Real.sin_sq_add_cos_sq]
    field_simp
    ring
  refine ⟨hval ▸ hderiv, ?_, fun hφ ht => ?_, fun ht => ?_,
    fun hφ ht => ?_⟩
  · have hpos : (0 : ℝ) < 1 / l ^ 2
        + (-(sin (t / l) / cos (t / l)) / l) ^ 2 := by
      have h1 : (0 : ℝ) < 1 / l ^ 2 := by positivity
      nlinarith [sq_nonneg (-(sin (t / l) / cos (t / l)) / l)]
    linarith
  · have hcos : 0 < cos (t / l) := Real.cos_pos_of_mem_Ioo hφ
    have hsin : 0 < sin (t / l) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos ht hl)
        (by linarith [hφ.2, pi_pos])
    have h1 : (0 : ℝ) < sin (t / l) / cos (t / l) / l :=
      div_pos (div_pos hsin hcos) hl
    have h2 : -(sin (t / l) / cos (t / l)) / l
        = -(sin (t / l) / cos (t / l) / l) := by ring
    rw [h2]; linarith
  · rw [ht]; simp
  · have hcos : 0 < cos (t / l) := Real.cos_pos_of_mem_Ioo hφ
    have hφneg : 0 < -(t / l) := by
      have : t / l < 0 := div_neg_of_neg_of_pos ht hl
      linarith
    have hsin : sin (t / l) < 0 := by
      have h1 : 0 < sin (-(t / l)) :=
        Real.sin_pos_of_pos_of_lt_pi hφneg (by linarith [hφ.1, pi_pos])
      rw [Real.sin_neg] at h1
      linarith
    have h1 : sin (t / l) / cos (t / l) / l < 0 :=
      div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hsin hcos) hl
    have h2 : -(sin (t / l) / cos (t / l)) / l
        = -(sin (t / l) / cos (t / l) / l) := by ring
    rw [h2]; linarith

end CFT.SelfDualPhaseClassification
