/-
  体積一定の条件の組立て（帽子・首・乗数）。

  帽子の断面積の積分と、断面積が一定の首の積分を合わせると
  全体の体積の式になる。非負の首の長さが存在するのは体積が
  二つの帽子の体積以上であるときに限られ、その長さは一意で
  ある。帽子の体積が cos³η に比例する形で与えられれば、
  その体積は時間によらない量ではない。

  首の式 1/r² = Λ + ℓ²/r⁴ に実の解があるのは
  Λ ≤ 1/(4ℓ²) のときに限られる。静的な帽子の二つの式から
  決まる乗数は Λ = 3/(4ℓ²) で、この閾値を超えるため、
  その乗数のもとでは首は存在しない。

  ここでは、時間対称な切り口の形が帽子と首の断面積の形を
  与えること、接合の断面積が固定されること、体積を固定する
  乗数が宇宙定数と同じ形の項になること、帽子の体積の
  cos³η への比例は扱わない。それらは仮定として型に残る。
-/
import CFT.Spherical.ClaimAssemblyXV19To28
import CFT.Spherical.DumbbellShapeBasics

open Real

namespace CFT.XV19Assembly

/-- 種類：組立て定理（体積の積分分解）。
    強さ：帽子の断面積 `4π(ℓ sin(s/ℓ))²` と首の断面積 `4πℓ²`
    が与えられた上での主張である。切り口の形からこれらの
    断面積が出ることは含まない。
    仮定：`0 < ℓ`。
    結論：二つの帽子の体積と長さ `L` の首の体積の和は
    `2π²ℓ³ + 4πℓ²L` である -/
theorem xv19_volume_integral_decomposition (l L : ℝ) (hl : 0 < l) :
    2 * (∫ s in (0 : ℝ)..(π * l / 2), 4 * π * (l * sin (s / l)) ^ 2)
        + ∫ _s in (0 : ℝ)..L, 4 * π * l ^ 2
      = 2 * π ^ 2 * l ^ 3 + 4 * π * l ^ 2 * L := by
  have hneck : ∫ _s in (0 : ℝ)..L, 4 * π * l ^ 2 = 4 * π * l ^ 2 * L := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [CFT.Shape.cap_volume l hl, hneck]
  ring

/-- 種類：組立て定理（非負の首の長さの存在と一意性）。
    強さ：体積の式 `V = 2π²ℓ³ + 4πℓ²L` に対する主張である。
    この式が切り口の幾何から出ることは含まない。
    仮定：`0 < ℓ`。
    結論：非負の首の長さがただ一つ存在するのは、体積が
    二つの帽子の体積 `2π²ℓ³` 以上であるときに限られる -/
theorem xv19_nonneg_neck_length_iff (V l : ℝ) (hl : 0 < l) :
    (∃! L, 0 ≤ L ∧ 2 * π ^ 2 * l ^ 3 + 4 * π * l ^ 2 * L = V)
      ↔ 2 * π ^ 2 * l ^ 3 ≤ V := by
  have hc : 0 < 4 * π * l ^ 2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hl 2)
  constructor
  · rintro ⟨L, ⟨hL, heq⟩, _⟩
    have hterm : 0 ≤ 4 * π * l ^ 2 * L := mul_nonneg hc.le hL
    linarith
  · intro hV
    refine ⟨(V - 2 * π ^ 2 * l ^ 3) / (4 * π * l ^ 2), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hV) hc.le
    · have hmul : 4 * π * l ^ 2 * ((V - 2 * π ^ 2 * l ^ 3) / (4 * π * l ^ 2))
          = V - 2 * π ^ 2 * l ^ 3 := mul_div_cancel₀ _ hc.ne'
      linarith
    · intro L' ⟨_, heq'⟩
      have hterm : 4 * π * l ^ 2 * L' = V - 2 * π ^ 2 * l ^ 3 := by
        linarith
      rw [eq_div_iff hc.ne']
      linear_combination hterm

/-- 種類：組立て定理（帽子の体積は時間によらない量ではない）。
    強さ：帽子の体積が `2π²ℓ³ cos³η` の形で与えられた上での
    主張である。この比例の導出は含まない。
    仮定：`0 < ℓ`、すべての `η` で `Vcap η = 2π²ℓ³ cos³η`。
    結論：`η = 0` では体積は `2π²ℓ³`、`η = π/2` では `0`
    であり、体積はすべての時刻で `η = 0` の値に等しくはない -/
theorem xv19_cap_volume_not_constant (l : ℝ) (hl : 0 < l)
    (Vcap : ℝ → ℝ) (h : ∀ η, Vcap η = 2 * π ^ 2 * l ^ 3 * cos η ^ 3) :
    Vcap 0 = 2 * π ^ 2 * l ^ 3 ∧ Vcap (π / 2) = 0
      ∧ ¬ ∀ η, Vcap η = Vcap 0 := by
  have h0 : Vcap 0 = 2 * π ^ 2 * l ^ 3 := by
    rw [h]
    simp
  have hpi : Vcap (π / 2) = 0 := by
    rw [h]
    simp [Real.cos_pi_div_two]
  refine ⟨h0, hpi, ?_⟩
  intro hall
  have heq := hall (π / 2)
  rw [hpi, h0] at heq
  have hpos : 0 < 2 * π ^ 2 * l ^ 3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 2)) (pow_pos hl 3)
  linarith

/-- 種類：組立て定理（首の式が解をもつ乗数の範囲）。
    強さ：首の式 `1/r² = Λ + ℓ²/r⁴` に対する主張である。
    この式が場の方程式から出ることは含まない。
    仮定：`0 < ℓ`。
    結論：`r ≠ 0` なる実の解が存在するのは
    `Λ ≤ 1/(4ℓ²)` のときに限られる -/
theorem xv19_neck_equation_solvable_iff (l Lam : ℝ) (hl : 0 < l) :
    (∃ r, r ≠ 0 ∧ 1 / r ^ 2 = Lam + l ^ 2 / r ^ 4)
      ↔ Lam ≤ 1 / (4 * l ^ 2) := by
  have hl' : l ≠ 0 := hl.ne'
  constructor
  · rintro ⟨r, hr, hneck⟩
    have hLam : Lam = 1 / r ^ 2 - l ^ 2 / r ^ 4 := by linarith
    have hsq : 0 ≤ l ^ 2 * (1 / r ^ 2 - 1 / (2 * l ^ 2)) ^ 2 :=
      mul_nonneg (sq_nonneg l) (sq_nonneg _)
    have hid : 1 / (4 * l ^ 2) - Lam
        = l ^ 2 * (1 / r ^ 2 - 1 / (2 * l ^ 2)) ^ 2 := by
      rw [hLam]
      field_simp
      ring
    linarith
  · intro hLam
    have h4 : 4 * (Lam * l ^ 2) ≤ 1 := by
      have hc : (0 : ℝ) < 4 * l ^ 2 := mul_pos (by norm_num) (pow_pos hl 2)
      have h := (le_div_iff₀ hc).mp hLam
      nlinarith [h]
    set d := Real.sqrt (1 - 4 * (Lam * l ^ 2)) with hddef
    have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d ^ 2 = 1 - 4 * (Lam * l ^ 2) :=
      Real.sq_sqrt (by linarith)
    set x := 2 / (1 + d) with hxdef
    have hden : (1 : ℝ) + d ≠ 0 := by
      have : (0 : ℝ) < 1 + d := by linarith
      exact ne_of_gt this
    have hxpos : 0 < x := div_pos (by norm_num) (by linarith)
    have hxne : x ≠ 0 := hxpos.ne'
    have he1 : x * (1 + d) = 2 := by
      rw [hxdef]
      exact div_mul_cancel₀ 2 hden
    have he2 : (1 - d) * (1 + d) = 4 * (Lam * l ^ 2) := by
      have h : (1 - d) * (1 + d) = 1 - d ^ 2 := by ring
      rw [h, hd2]
      ring
    have hxeq : Lam * l ^ 2 * x ^ 2 - x + 1 = 0 := by
      have ha : Lam * l ^ 2 = (1 - d) * (1 + d) / 4 := by linarith [he2]
      have hax : Lam * l ^ 2 * x = (1 - d) / 2 := by
        rw [ha]
        linear_combination ((1 - d) / 4) * he1
      have h1eq : (1 : ℝ) = x * (1 + d) / 2 := by linarith [he1]
      clear_value x
      linear_combination x * hax - (1 / 2) * he1
    refine ⟨l * Real.sqrt x,
      mul_ne_zero hl' (Real.sqrt_pos.mpr hxpos).ne', ?_⟩
    have hr2 : (l * Real.sqrt x) ^ 2 = l ^ 2 * x := by
      rw [mul_pow, Real.sq_sqrt hxpos.le]
    have hr4 : (l * Real.sqrt x) ^ 4 = (l ^ 2 * x) ^ 2 := by
      rw [← hr2]
      ring
    rw [hr2, hr4]
    have hterm : l ^ 2 / (l ^ 2 * x) ^ 2 = 1 / (l ^ 2 * x ^ 2) := by
      field_simp
      ring
    rw [hterm]
    have hLam_eq : Lam = (x - 1) / (l ^ 2 * x ^ 2) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hl') (pow_ne_zero 2 hxne))]
      linear_combination hxeq
    rw [hLam_eq, ← add_div]
    have hnum : x - 1 + 1 = x := by ring
    rw [hnum, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hl') hxne)
      (mul_ne_zero (pow_ne_zero 2 hl') (pow_ne_zero 2 hxne))]
    ring

/-- 種類：組立て定理（静的な帽子の乗数は首の閾値を超える）。
    強さ：静的な帽子の二つの代数式を仮定し、そこから乗数の
    値を決めて首の不存在まで述べる主張である。体積を固定する
    乗数が宇宙定数と同じ形の項になることは含まない。
    仮定：`0 < ℓ`、`Ω² = ℓ² + (Λ/3)(Ω²)²`、`2 = (4Λ/3)Ω²`。
    ここで `Om2` は `Ω²` の値を表す実数である。
    結論：`Λ = 3/(4ℓ²)` であり、首の式が解をもつ上限
    `1/(4ℓ²)` より大きく、首の式はどの `r ≠ 0` でも
    成り立たない -/
theorem xv19_static_multiplier_exceeds_neck_threshold
    (l Om2 Lam : ℝ) (hl : 0 < l)
    (h1 : Om2 = l ^ 2 + Lam / 3 * Om2 ^ 2)
    (h2 : 2 = 4 * Lam / 3 * Om2) :
    Lam = 3 / (4 * l ^ 2) ∧ 1 / (4 * l ^ 2) < Lam
      ∧ ∀ r, r ≠ 0 → 1 / r ^ 2 ≠ Lam + l ^ 2 / r ^ 4 := by
  have hLam : Lam = 3 / (4 * l ^ 2) :=
    (CFT.ClaimAssemblyXV19.xv19_static_multiplier_no_neck
      l 1 Om2 Lam hl.ne' one_ne_zero h1 h2).1
  have hc : (0 : ℝ) < 4 * l ^ 2 := mul_pos (by norm_num) (pow_pos hl 2)
  have hlt : 1 / (4 * l ^ 2) < Lam := by
    rw [hLam, div_lt_div_iff_of_pos_right hc]
    norm_num
  refine ⟨hLam, hlt, ?_⟩
  intro r hr hneck
  have hle : Lam ≤ 1 / (4 * l ^ 2) :=
    (xv19_neck_equation_solvable_iff l Lam hl).mp ⟨r, hr, hneck⟩
  linarith

/-- 種類：組立て定理（体積一定の条件の全体）。
    強さ：帽子と首の断面積、帽子の体積の cos³η への比例、
    静的な帽子の二つの代数式が与えられた上での連言である。
    切り口の形、接合の断面積の固定、乗数が宇宙定数と同じ形の
    項になること、比例の導出は含まない。
    仮定：`0 < ℓ`、すべての `η` で
    `Vcap η = 2π²ℓ³ cos³η`、`Ω² = ℓ² + (Λ/3)(Ω²)²`、
    `2 = (4Λ/3)Ω²`。ここで `Om2` は `Ω²` の値を表す実数で
    ある。
    結論：体積は帽子と首の積分の和であり、非負の首の長さが
    ただ一つ存在するのは体積が二つの帽子の体積以上のときに
    限られ、帽子の体積は時間によらない量ではなく、静的な
    帽子の乗数は首の式が解をもつ上限を超えて首は存在しない -/
theorem xv19_volume_headline_assembly
    (V l L Om2 Lam : ℝ) (hl : 0 < l)
    (Vcap : ℝ → ℝ) (hcap : ∀ η, Vcap η = 2 * π ^ 2 * l ^ 3 * cos η ^ 3)
    (h1 : Om2 = l ^ 2 + Lam / 3 * Om2 ^ 2)
    (h2 : 2 = 4 * Lam / 3 * Om2) :
    (2 * (∫ s in (0 : ℝ)..(π * l / 2), 4 * π * (l * sin (s / l)) ^ 2)
        + ∫ _s in (0 : ℝ)..L, 4 * π * l ^ 2
      = 2 * π ^ 2 * l ^ 3 + 4 * π * l ^ 2 * L)
    ∧ ((∃! L', 0 ≤ L' ∧ 2 * π ^ 2 * l ^ 3 + 4 * π * l ^ 2 * L' = V)
        ↔ 2 * π ^ 2 * l ^ 3 ≤ V)
    ∧ (¬ ∀ η, Vcap η = Vcap 0)
    ∧ Lam = 3 / (4 * l ^ 2) ∧ 1 / (4 * l ^ 2) < Lam
    ∧ ∀ r, r ≠ 0 → 1 / r ^ 2 ≠ Lam + l ^ 2 / r ^ 4 := by
  obtain ⟨hLam, hlt, hno⟩ :=
    xv19_static_multiplier_exceeds_neck_threshold l Om2 Lam hl h1 h2
  exact ⟨xv19_volume_integral_decomposition l L hl,
    xv19_nonneg_neck_length_iff V l hl,
    (xv19_cap_volume_not_constant l hl Vcap hcap).2.2,
    hLam, hlt, hno⟩

end CFT.XV19Assembly
