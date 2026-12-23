/-
  Yang–Mills の第一変分、Misner–Sharp 質量、反作用を含む球対称摂動、
  単極子と分配関数、スピン接続型が等号の場合であることの組立て。

  第一変分は Euler–Lagrange 係数と境界項に分解され、その係数の消滅は
  共変発散が源の負に等しいことと同値であり、U(1) への射影では
  Maxwell の Euler–Lagrange 係数に一致する。帽子の質量は
  `(4π/3)ρR³`、その時間微分は `-p dV/dt`（`p = ρ/3`、`V = (4π/3)R³`）
  であり、首では `ℓ/2`、弱い不連続では質量は跳ばない。
  面積 `R = r²` と `Q = ln(Ω/r²)` の方程式、Yang–Mills 方程式が
  `Q` と `W` だけで閉じる形、Q の源の W 微分が零でないことを述べる。
  `Z = sinh x / x` は向きの分配関数であり、`W = 1/Z`、
  `h = (ln Z)'` は向きの平均（Langevin 関数）に等しく、
  Bogomolny 方程式の二本が従う。時間対称な切り口では質量の形の拘束と
  共形平坦性から `r'² ≤ W²` が従い、等号では一階の方程式が成り立ち、
  時間方向と空間方向の拘束は同じ円の形を持つ。

  場の方程式・拘束そのものの導出、量の幾何学的な同定は、仮定として
  型に明示する。閉じた空間に空間的無限遠がないこと（ADM 質量が
  定義されないこと）は含まない。
-/
import CFT.Unification.YangMillsVariation
import CFT.Unification.NoetherWkbNeck
import CFT.Spherical.OpenItemsSplit
import CFT.Unification.IdeaChecks
import CFT.Spherical.DumbbellBogomolnyBound

open Real

namespace CFT.HeadlineAssemblyYangMillsMassBackreaction

/-- 種類：組立て定理（SU(2) Yang–Mills の第一変分と U(1) 射影）。
    強さ：`LagYM`、`ELYM`、`Fa` の定義のもとで、第一変分の分解、
    Euler–Lagrange 係数の消滅と共変発散の方程式 `D_μF^{μν} = -J^ν`
    の同値、係数が消えれば変分は境界項だけになること、U(1) 射影で
    Maxwell の係数に一致することを述べる。作用の形と場の同定は定義
    として型に明示され、その由来は含まない。
    仮定：偏微分の可換性、変分と偏微分の可換性、源の変分が零、
    U(1) 射影では第 1・第 2 成分が零。
    結論：第一変分の公式、U(1) 射影の一致、Euler–Lagrange 方程式の
    共変発散としての読み、境界項だけが残る形。 -/
theorem ix4_ym_first_variation_assembly {S : Type*} [Field S] [CharZero S]
    (D : Fin 4 → Derivation ℤ S S) (δ : Derivation ℤ S S)
    (A J : Fin 3 → Fin 4 → S)
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hδ : ∀ μ x, δ (D μ x) = D μ (δ x))
    (hJ : ∀ a ν, δ (J a ν) = 0)
    (h1 : ∀ μ, A 1 μ = 0) (h2 : ∀ μ, A 2 μ = 0) :
    δ (CFT.IXYM.LagYM D A J)
        = ∑ a, ∑ ν, δ (A a ν) * CFT.IXYM.ELYM D A J a ν
          - ∑ μ, D μ (∑ a, ∑ ν, CFT.IXYM.Fau D A a μ ν * δ (A a ν))
      ∧ (∀ ν : Fin 4,
          CFT.IXYM.ELYM D A J 0 ν = CFT.Classical.EL D (A 0) (J 0) ν)
      ∧ ((∀ a ν, CFT.IXYM.ELYM D A J a ν = 0)
          ↔ ∀ a ν, (∑ μ, (D μ (CFT.IXYM.Fau D A a μ ν)
              + ∑ b, ∑ c, CFT.S1.f3 a b c * A b μ
                * CFT.IXYM.Fau D A c μ ν)) = -J a ν)
      ∧ ((∀ a ν, CFT.IXYM.ELYM D A J a ν = 0)
          → δ (CFT.IXYM.LagYM D A J)
            = -∑ μ, D μ (∑ a, ∑ ν,
                CFT.IXYM.Fau D A a μ ν * δ (A a ν))) := by
  have hvar := CFT.IXYM.ym_first_variation D δ A J hc hδ hJ
  refine ⟨hvar, fun ν => CFT.IXYM.u1_projection D A J h1 h2 ν, ?_, ?_⟩
  · constructor
    · intro h a ν
      have ha := h a ν
      unfold CFT.IXYM.ELYM at ha
      linear_combination ha
    · intro h a ν
      have ha := h a ν
      unfold CFT.IXYM.ELYM
      linear_combination ha
  · intro h
    rw [hvar]
    simp [h]

/-- 種類：組立て定理（Misner–Sharp 質量、第一法則、首の質量、
    弱い不連続での質量の連続性）。
    強さ：帽子の質量の表示 `(R/2)(1 - (∇R)²)` と Friedmann 方程式を
    入力として `m = (4π/3)ρR³` を述べ、輻射 `ρ = C/a⁴`、`p = ρ/3`、
    `V = (4π/3)R³` の定義のもとで `dm/dt = -p dV/dt` を述べる。
    首では面積半径が `ℓ` で一方向の微分が消えれば `m = ℓ/2` であり、
    `r, r_u, r_v, Ω` が両側で等しい弱い不連続では質量は跳ばない。
    質量・圧力・体積の同定と Friedmann 方程式は仮定として型に明示し、
    ADM 質量が定義されないことは含まない。
    仮定：`a` の微分、`a t ≠ 0`、Friedmann 方程式、弱い不連続の
    両側での値の一致。
    結論：帽子の質量の式、第一法則の二つの微分、首の質量 `ℓ/2`、
    弱い不連続での質量の跳びが零であること。 -/
theorem x4_mass_assembly (a : ℝ → ℝ) (ad C χ t ρ l : ℝ)
    (r ru rv Om r' ru' rv' Om' : ℝ)
    (ha : HasDerivAt a ad t) (h0 : a t ≠ 0)
    (hF : ad ^ 2 + 1 = 8 * π / 3 * ρ * a t ^ 2)
    (h1 : r = r') (h2 : ru = ru') (h3 : rv = rv') (h4 : Om = Om') :
    a t * sin χ / 2 * (1 - (-(ad ^ 2 * sin χ ^ 2) + cos χ ^ 2))
        = 4 * π / 3 * ρ * (a t * sin χ) ^ 3
      ∧ HasDerivAt (fun s => 4 * π / 3 * (C / a s ^ 4) * (a s * sin χ) ^ 3)
          (-((C / a t ^ 4) / 3)
            * (4 * π * (a t * sin χ) ^ 2 * (ad * sin χ))) t
      ∧ HasDerivAt (fun s => 4 * π / 3 * (a s * sin χ) ^ 3)
          (4 * π * (a t * sin χ) ^ 2 * (ad * sin χ)) t
      ∧ CFT.Unify.msMass l 0 rv Om = l / 2
      ∧ CFT.Unify.msMass l ru 0 Om = l / 2
      ∧ CFT.Unify.msMass r ru rv Om - CFT.Unify.msMass r' ru' rv' Om' = 0 := by
  have hV : HasDerivAt (fun s => 4 * π / 3 * (a s * sin χ) ^ 3)
      (4 * π * (a t * sin χ) ^ 2 * (ad * sin χ)) t := by
    have h := ((ha.mul_const (sin χ)).pow 3).const_mul (4 * π / 3)
    convert h using 1
    ring
  refine ⟨CFT.FixUnify.cap_ms_mass (a t) ad ρ χ hF,
    CFT.FixUnify.cap_first_law a ad C χ t ha h0, hV, ?_, ?_,
    CFT.Unify.weak_discontinuity_no_mass r ru rv Om r' ru' rv' Om'
      h1 h2 h3 h4⟩
  · simp [CFT.Unify.msMass]
  · simp [CFT.Unify.msMass]

/-- 種類：組立て定理（反作用を含む球対称摂動の方程式の構造）。
    強さ：面積 `R = r²` の方程式 `R_uv = (Ω/r²)(ℓ²(1 - W²)² - R)`、
    `Q = ln(Ω/r²)` の方程式
    `Q_uv = 6r_u r_v/r² - 3Ωℓ²(1 - W²)²/r⁴ + 2Ω/r²`（左辺は
    `(ln Ω)_uv - 2(ln r)_uv` の形で書く）、Yang–Mills 方程式が
    `W_uv = e^Q W(1 - W²)/2` と `Q` と `W` だけで閉じる形、
    Q の源の W 微分が `12Ωℓ²W(1 - W²)/r⁴` で零でないことを述べる。
    二つの場の方程式と `e^Q = Ω/r²` の同定は仮定として型に明示し、
    方程式そのものの導出と「重力に独立な自由度がない」という読みは
    含まない。
    仮定：`r, Ω, ℓ, W, 1 - W²` が零でないこと、場の方程式二本、
    Yang–Mills 方程式の形、`e^Q = Ω/r²`。
    結論：面積の方程式、Q の方程式、Q と W で閉じた Yang–Mills
    方程式、源の W 微分とその非零性。 -/
theorem x11c_backreaction_assembly
    (r ru rv ruv Om Omu Omv Omuv W Wuv l Q : ℝ)
    (hr : r ≠ 0) (hO : Om ≠ 0) (hl : l ≠ 0) (hW : W ≠ 0)
    (h1W : 1 - W ^ 2 ≠ 0)
    (h1 : ruv = 2⁻¹ * Om * (l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (h2 : Omuv = Omu * Omv / Om - 2 * Om * ruv / r
      - Om ^ 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
    (hWuv : Wuv = Om * W * (1 - W ^ 2) / (2 * r ^ 2))
    (hQ : Real.exp Q = Om / r ^ 2) :
    2 * r * ruv + 2 * ru * rv
        = Om / r ^ 2 * (l ^ 2 * (1 - W ^ 2) ^ 2 - r ^ 2)
      ∧ (Omuv / Om - Omu * Omv / Om ^ 2) - 2 * (ruv / r - ru * rv / r ^ 2)
          = 6 * ru * rv / r ^ 2 - 3 * Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
            + 2 * Om / r ^ 2
      ∧ Wuv = Real.exp Q * W * (1 - W ^ 2) / 2
      ∧ HasDerivAt (fun W : ℝ => -3 * Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4)
          (12 * Om * l ^ 2 * W * (1 - W ^ 2) / r ^ 4) W
      ∧ 12 * Om * l ^ 2 * W * (1 - W ^ 2) / r ^ 4 ≠ 0 := by
  refine ⟨CFT.OS.os_area_linear r ru rv ruv Om W l hr h1,
    CFT.OS.os_Q_eq r ru rv ruv Om Omu Omv Omuv W l hr hO h1 h2, ?_,
    CFT.OS.os_backreaction Om l r W,
    CFT.OS.os_backreaction_ne Om l r W hO hl hr hW h1W⟩
  rw [hWuv, hQ]
  field_simp
  ring

/-- 種類：組立て定理（単極子と向きの分配関数）。
    強さ：`Z = sinh x / x` が分配関数 `½∫_{-1}^{1} e^{xu} du` に等しく、
    `W = x / sinh x = 1/Z`、`h = coth x - 1/x` が `Z'/Z` に等しく、
    向きの平均 `(∫ u e^{xu} du)/(∫ e^{xu} du)` に等しいことを述べる。
    Bogomolny 方程式の一本 `W' = -Wh` は恒等式として成り立ち、
    もう一本は `Z Z'' - Z'² = (Z² - 1)/x²` と同値であり、
    `Z = sinh x / x` はこの式をみたす。Prasad–Sommerfield 解が
    場の方程式の解であることの同定は含まない。
    仮定：`0 < x`。
    結論：分配関数の表示、`W = 1/Z`、`h = Z'/Z` と向きの平均との
    一致、Bogomolny 方程式の二本と二本目の同値の形。 -/
theorem xi7c_monopole_partition_assembly (x : ℝ) (hx : 0 < x) :
    (1 / 2) * ∫ u in (-1 : ℝ)..1, Real.exp (x * u) = Real.sinh x / x
      ∧ x / Real.sinh x = (Real.sinh x / x)⁻¹
      ∧ HasDerivAt (fun y => Real.sinh y / y)
          ((x * Real.cosh x - Real.sinh x) / x ^ 2) x
      ∧ Real.cosh x / Real.sinh x - 1 / x
          = ((x * Real.cosh x - Real.sinh x) / x ^ 2) / (Real.sinh x / x)
      ∧ (∫ u in (-1 : ℝ)..1, u * Real.exp (x * u))
          / (∫ u in (-1 : ℝ)..1, Real.exp (x * u))
          = Real.cosh x / Real.sinh x - 1 / x
      ∧ HasDerivAt (fun y => (Real.sinh y / y)⁻¹)
          (-((x / Real.sinh x)
            * (Real.cosh x / Real.sinh x - 1 / x))) x
      ∧ (Real.sinh x / x)
            * (Real.sinh x / x - 2 * Real.cosh x / x ^ 2
              + 2 * Real.sinh x / x ^ 3)
          - ((x * Real.cosh x - Real.sinh x) / x ^ 2) ^ 2
          = ((Real.sinh x / x) ^ 2 - 1) / x ^ 2
      ∧ ∀ Z Z' Z'' : ℝ, Z ≠ 0 →
          (Z'' / Z - (Z' / Z) ^ 2 = (1 - (Z⁻¹) ^ 2) / x ^ 2
            ↔ Z * Z'' - Z' ^ 2 = (Z ^ 2 - 1) / x ^ 2) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsinh : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hZne : Real.sinh x / x ≠ 0 := div_ne_zero hsinh hx0
  have hZ : HasDerivAt (fun y => Real.sinh y / y)
      ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := by
    have h := (Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx0
    convert h using 1
    field_simp
    ring
  have hpart := CFT.ID.id_Z_integral x hx0
  have hnum : (∫ u in (-1 : ℝ)..1, u * Real.exp (x * u))
      = 2 * (Real.cosh x / x - Real.sinh x / x ^ 2) := by
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun u => Real.exp (x * u) * (x * u - 1) / x ^ 2)
          (u * Real.exp (x * u)) u := by
      intro u _
      have he : HasDerivAt (fun u => Real.exp (x * u))
          (x * Real.exp (x * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id' u).const_mul x).exp
      have hl : HasDerivAt (fun u => x * u - 1) x u := by
        simpa using ((hasDerivAt_id' u).const_mul x).sub_const 1
      have h := (he.mul hl).div_const (x ^ 2)
      convert h using 1
      field_simp
      ring
    have hc : IntervalIntegrable (fun u => u * Real.exp (x * u))
        MeasureTheory.volume (-1) 1 :=
      (continuous_id.mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
    simp only [Real.sinh_eq, Real.cosh_eq]
    field_simp
    ring
  have hmean : (∫ u in (-1 : ℝ)..1, u * Real.exp (x * u))
        / (∫ u in (-1 : ℝ)..1, Real.exp (x * u))
        = Real.cosh x / Real.sinh x - 1 / x := by
    have hden : (∫ u in (-1 : ℝ)..1, Real.exp (x * u))
        = 2 * (Real.sinh x / x) := by
      linear_combination 2 * hpart
    rw [hnum, hden]
    field_simp
    ring
  refine ⟨hpart, by rw [inv_div], hZ, by field_simp; ring, hmean, ?_, ?_, ?_⟩
  · have h := CFT.ID.id_bog1 hZ hZne
    convert h using 1
    field_simp
    ring
  · have h := CFT.ID.id_Z_sinh (Real.sinh x) (Real.cosh x) (1 / x)
      (Real.cosh_sq_sub_sinh_sq x)
    have e : ∀ s c : ℝ, s / x = s * (1 / x) ∧ c / x = c * (1 / x) := by
      intro s c
      constructor <;> ring
    rw [(e (Real.sinh x) (Real.cosh x)).1]
    convert h using 1 <;> field_simp <;> ring
  · intro Z Z' Z'' hZ0
    have e1 : Z'' / Z - (Z' / Z) ^ 2 = (Z * Z'' - Z' ^ 2) / Z ^ 2 := by
      field_simp
      ring
    have e2 : (1 - (Z⁻¹) ^ 2) / x ^ 2 = ((Z ^ 2 - 1) / x ^ 2) / Z ^ 2 := by
      field_simp [hZ0, hx0]
      exact Or.inl (by ring)
    rw [e1, e2, div_eq_div_iff (pow_ne_zero 2 hZ0) (pow_ne_zero 2 hZ0)]
    constructor
    · intro h
      exact mul_right_cancel₀ (pow_ne_zero 2 hZ0) h
    · intro h
      rw [h]

/-- 種類：組立て定理（スピン接続型は不等式の等号の場合）。
    強さ：時間対称な切り口で、質量 `m = (r/2)(1 - r'²)` の微分の形と
    ハミルトン拘束を入力として質量の形の拘束
    `m' = r'ℓ²(W'² + (1 - W²)²/(2r²))` を述べ、共形平坦性
    `2mr = ℓ²(1 - W²)²` とその微分と合わせて平方の完成の式を導き、
    `W² ≠ 1` なら `r'² ≤ W²`、等号 `W² = r'²` なら一階の方程式
    `r r' W' = -W(1 - W²)` が成り立つことを述べる。時間方向の拘束
    `Ω² + Ω_η² = ℓ²`（`Ω = ℓ cos η`）と空間方向の
    `r² + ℓ²r'² = ℓ²`（`r = ℓ cos χ`、`r' = -sin χ`）は同じ形である。
    質量・共形平坦性の同定と拘束そのものの導出は仮定として型に
    明示する。
    仮定：`r, ℓ, 1 - W²` が零でないこと、ハミルトン拘束、質量と
    その微分の形、共形平坦性とその微分、帽子の表示。
    結論：質量の形の拘束、平方の完成、不等式 `r'² ≤ W²`、等号での
    一階の方程式、時間・空間両方向の円の形。 -/
theorem xiii4d_spin_connection_saturation_assembly
    (r r' r'' W W' l m mp η χ : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (hW : 1 - W ^ 2 ≠ 0)
    (hH : -4 * r * r'' + 2 * (1 - r' ^ 2)
      = 4 * l ^ 2 * (W' ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r ^ 2)))
    (hm : m = r / 2 * (1 - r' ^ 2))
    (hmp : mp = r' * (1 - r' ^ 2) / 2 - r * r' * r'')
    (hconf : 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2)
    (hconfp : 2 * mp * r + 2 * m * r'
      = -4 * l ^ 2 * W * W' * (1 - W ^ 2))
    (hrχ : r = l * Real.cos χ) (hr'χ : r' = -Real.sin χ) :
    mp = r' * l ^ 2 * (W' ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
      ∧ r * r' * W' ^ 2 + 2 * W * W' * (1 - W ^ 2)
          + (1 - W ^ 2) ^ 2 * r' / r = 0
      ∧ r' * (r * r' * W' ^ 2 + 2 * W * W' * (1 - W ^ 2)
            + (1 - W ^ 2) ^ 2 * r' / r)
          = ((r * r' * W' + W * (1 - W ^ 2)) ^ 2
            + (1 - W ^ 2) ^ 2 * (r' ^ 2 - W ^ 2)) / r
      ∧ (r * r' * W' + W * (1 - W ^ 2)) ^ 2
          + (1 - W ^ 2) ^ 2 * (r' ^ 2 - W ^ 2) = 0
      ∧ r' ^ 2 ≤ W ^ 2
      ∧ (W ^ 2 = r' ^ 2 → r * r' * W' = -W * (1 - W ^ 2))
      ∧ (l * Real.cos η) ^ 2 + (-(l * Real.sin η)) ^ 2 = l ^ 2
      ∧ r ^ 2 + l ^ 2 * r' ^ 2 = l ^ 2 := by
  have hmp_eq : mp = r' * l ^ 2 * (W' ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) := by
    rw [hmp]
    exact CFT.DS.ds2_mass_prime r r' r'' W W' l hH
  have hconf2 : r ^ 2 * (1 - r' ^ 2) = l ^ 2 * (1 - W ^ 2) ^ 2 := by
    rw [hm] at hconf
    linear_combination hconf
  have hQ : r * r' * W' ^ 2 + 2 * W * W' * (1 - W ^ 2)
      + (1 - W ^ 2) ^ 2 * r' / r = 0 := by
    have key : (2 * l ^ 2 * r)
          * (r * r' * W' ^ 2 + 2 * W * W' * (1 - W ^ 2)
            + (1 - W ^ 2) ^ 2 * r' / r)
        = r * (2 * mp * r + 2 * m * r'
            + 4 * l ^ 2 * W * W' * (1 - W ^ 2))
          - r' * (r ^ 2 * (1 - r' ^ 2) - l ^ 2 * (1 - W ^ 2) ^ 2) := by
      rw [hmp_eq, hm]
      field_simp
      ring
    have hb1 : 2 * mp * r + 2 * m * r'
        + 4 * l ^ 2 * W * W' * (1 - W ^ 2) = 0 := by
      linear_combination hconfp
    have hb2 : r ^ 2 * (1 - r' ^ 2) - l ^ 2 * (1 - W ^ 2) ^ 2 = 0 := by
      linear_combination hconf2
    rw [hb1, hb2] at key
    simp only [mul_zero, sub_zero] at key
    exact (mul_eq_zero.mp key).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)) hr)
  refine ⟨hmp_eq, hQ, CFT.DS.ds2_bogomolny r r' W W' hr,
    CFT.DS.ds2_num r r' W W' hr hQ, CFT.DS.ds2_W_ge r r' W W' hr hW hQ,
    fun hE => by
      have h := CFT.DS.ds2_saturated r r' W W' hr hE hQ
      linear_combination h,
    CFT.DS.ds2_friedmann l η, ?_⟩
  rw [hrχ, hr'χ]
  have h := CFT.DS.ds2_friedmann l χ
  linear_combination h

end CFT.HeadlineAssemblyYangMillsMassBackreaction
