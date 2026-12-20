/-
  高階補正と極限の質量、帽子の捕捉面、Higgs で支えた首、
  Hawking–Page 型の相の比較の組立て

  * F⁴ 補正を受けた磁荷の計量関数 f = 1 − 2M/r + p²/r² − k/r⁶
    (k > 0)では、極限の条件 f = f′ = 0 は臨界点の条件
    p² = r² + 5k/r⁴ と同値で、そのとき極限の質量は
    M = r + 2k/r⁵ となり、4k < r⁶ の範囲では M < p かつ
    地平線の半径は細くなる(r < p)。
  * 帽子の波面の内側では外向きの膨張は正で捕捉はなく、波面
    χ + η = π/2 の上でのみ周辺的に捕捉され、それは崩壊
    η = π/2 の前にある。周辺的な捕捉が起こるのは波面の上だけ
    である。
  * 随伴 Higgs を足しても首(W = 0、H = v)は厳密な解のままで、
    W の無次元質量は m²ℓ² = −1 + (gv)²ℓ²。安定の条件
    (gv)²ℓ² ≥ 3/4 のもとでは、どの長さの区間でも W の二次形式は
    非負である。
  * 自由エネルギーの差 F = (r/4G)(1 − r²/L²) の符号は地平線の
    半径 r と L の大小で完全に決まり、転移点 r = L での温度は
    1/(πL) である。
-/
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.SecondLawPhaseTransitions
import CFT.Spherical.NeckDilatonEquation
import CFT.Spherical.HiggsSupportedNeck
import CFT.Spherical.OmegaLastItems

namespace CFT.XIAssembly

open Real intervalIntegral

/-! ### XI.2 高階補正 F⁴ と穏やかな WGC -/

/-- 種類:組立て(極限 ⇔ 臨界点、臨界半径、極限の質量、軽さ、
    首の細さの部品を、極限の二つの方程式から結論まで接続)。
    強さ:f = 0 と f′ = 0 を仮定すれば、p² = r² + 5k/r⁴、
    M = r + 2k/r⁵、M < p、r < p がすべて従うことまで示す。
    補正の係数 α の符号から k > 0 を読む同定、質量関数の
    微分の形との対応、Wald のエントロピーの補正は型には
    入っていない。
    仮定:r > 0、p > 0、k > 0、4k < r⁶、極限の条件 f = f′ = 0。 -/
theorem xi2_extremal_lighter_and_neck_shrinks (M p k r : ℝ)
    (hr : 0 < r) (hp : 0 < p) (hk : 0 < k) (hsmall : 4 * k < r ^ 6)
    (hf : 1 - 2 * M / r + p ^ 2 / r ^ 2 - k / r ^ 6 = 0)
    (hf' : 2 * M / r ^ 2 - 2 * p ^ 2 / r ^ 3 + 6 * k / r ^ 7 = 0) :
    p ^ 2 = r ^ 2 + 5 * k / r ^ 4 ∧ M = r + 2 * k / r ^ 5 ∧ M < p ∧ r < p := by
  have hr0 : r ≠ 0 := hr.ne'
  have h := (FixDyn.extremal_iff_critical M p k r hr0).mp ⟨hf, hf'⟩
  have hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4 :=
    (FixDyn.critical_radius p k r hr0).mp h.2
  have hM : M = r + 2 * k / r ^ 5 := by
    rw [h.1]
    exact FixDyn.extremal_mass p k r hr0 hcrit
  refine ⟨hcrit, hM, ?_, FixDyn.neck_shrinks p k r hr hp hk hcrit⟩
  rw [hM]
  exact FixDyn.extremal_lighter p k r hr hp hk hsmall hcrit

/-! ### XI.3 宇宙検閲:崩壊の前の周辺的な捕捉面 -/

/-- 種類:組立て(帽子の内側で捕捉がないこと、波面での周辺的な
    捕捉の部品に、周辺的な捕捉が波面の上だけであることの
    一意性を接続)。
    強さ:0 < η < π/2 の各時刻で、波面の内側(χ + η < π/2)では
    θ₊ > 0 かつ θ₋ < 0、波面 χ = π/2 − η の上では θ₊ = 0 かつ
    θ₋ < 0 であり、θ₊ = 0 になるのは χ + η = π/2 のときだけ
    であることまで示す。膨張 θ± を計量から導く段と、首の球の
    θ± = 0、厳密に捕捉された球の有無は型には入っていない。
    仮定:0 < η < π/2(θ₊、θ₋ は cot χ ∓ tan η の形で与える)。 -/
theorem xi3_marginal_exactly_at_front_before_collapse (η : ℝ)
    (hη : 0 < η) (hη2 : η < π / 2) :
    (∀ χ : ℝ, 0 < χ → χ + η < π / 2 →
      0 < cos χ / sin χ - sin η / cos η ∧
      -(cos χ / sin χ) - sin η / cos η < 0) ∧
    (cos (π / 2 - η) / sin (π / 2 - η) - sin η / cos η = 0 ∧
      -(cos (π / 2 - η) / sin (π / 2 - η)) - sin η / cos η < 0) ∧
    (∀ χ : ℝ, 0 < χ → χ < π / 2 →
      cos χ / sin χ - sin η / cos η = 0 → χ + η = π / 2) := by
  refine ⟨fun χ hχ hfront => Second.no_trapped_in_cap χ η hχ hη.le hfront,
    FixNeck.front_marginally_trapped η hη hη2, ?_⟩
  intro χ hχ hχ2 h0
  have hsin : sin χ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hχ (by linarith [Real.pi_pos])).ne'
  have hcos : cos η ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη2⟩).ne'
  have hdiv : cos χ / sin χ = sin η / cos η := sub_eq_zero.mp h0
  rw [div_eq_div_iff hsin hcos] at hdiv
  have hcos0 : cos (χ + η) = 0 := by
    rw [Real.cos_add]
    linarith [hdiv]
  exact Real.strictAntiOn_cos.injOn
    ⟨by linarith, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [hcos0, Real.cos_pi_div_two])

/-! ### XI.4 首を Higgs 場で支える -/

/-- 種類:組立て(首が厳密な解のままであること、W の質量、
    BF 限界の条件、Hardy 型の二次形式の非負性の部品を、
    安定の条件から任意の長さの区間での非負性まで接続)。
    強さ:(gv)²ℓ² ≥ 3/4 のもとで、首のエネルギー密度が純粋な
    EYM の首と同じで W と H の力の項が消えること、無次元質量が
    −1 + (gv)²ℓ² であること、0 < a ≤ b < π のどの区間でも
    W の二次形式が非負であることまで示す。ansatz の縮約の
    無矛盾性と、二次形式の非負性から成長モードの不存在への
    min–max の段は型には入っていない。
    仮定:ℓ ≠ 0、安定の条件 (gv)²ℓ² ≥ 3/4、試験関数は区間の
    両端で消える滑らかな関数。 -/
theorem xi4_higgs_neck_exact_and_stable (g lam v l a b : ℝ) (hl : l ≠ 0)
    (hstab : 3 / 4 ≤ (g * v) ^ 2 * l ^ 2)
    (h hd : ℝ → ℝ) (hab : a ≤ b) (ha : 0 < a) (hb : b < π)
    (hh : ∀ u, HasDerivAt h (hd u) u) (hcd : Continuous hd) (hc : Continuous h)
    (ha0 : h a = 0) (hb0 : h b = 0) :
    HiggsNeck.rhoH g lam v 0 0 v 0 l = EYM.rho g 0 0 l ∧
    HasDerivAt (fun W => HiggsNeck.U g lam v W v l) 0 0 ∧
    HasDerivAt (fun H => HiggsNeck.U g lam v 0 H l) 0 v ∧
    (g ^ 2 * v ^ 2 - 1 / l ^ 2) * l ^ 2 = -1 + (g * v) ^ 2 * l ^ 2 ∧
    0 ≤ ∫ u in a..b, ((1 / 2 * cos u * h u / Real.sqrt (sin u)
        + Real.sqrt (sin u) * hd u) ^ 2
      + (-1 + (g * v) ^ 2 * l ^ 2) * (Real.sqrt (sin u) * h u) ^ 2
        / sin u ^ 2) := by
  refine ⟨HiggsNeck.neck_rho g lam v l, HiggsNeck.force_W_zero g lam v l,
    HiggsNeck.force_H_zero g lam v l, (HiggsNeck.w_mass_neck g v l hl).1, ?_⟩
  exact HiggsNeck.no_growing_mode a b (-1 + (g * v) ^ 2 * l ^ 2) h hd hab ha hb
    ((HiggsNeck.bf_condition ((g * v) ^ 2 * l ^ 2)).mpr hstab)
    hh hcd hc ha0 hb0

/-! ### XI.6 Hawking–Page 型の相の比較 -/

/-- 種類:組立て(自由エネルギーの差の符号と転移の温度の部品に、
    符号の完全な三分類を接続)。
    強さ:F = (r/4G)(1 − r²/L²) について、F < 0 ⇔ r > L、
    F = 0 ⇔ r = L、F > 0 ⇔ r < L の三つがそろい、転移点での
    温度の式が 1/(πL) になることまで示す。F と温度の式その
    ものの導出(有効作用の評価)と、実効的な負の宇宙定数の
    出どころは型には入っていない。
    仮定:r > 0、L > 0、G > 0(F と温度の式は入力)。 -/
theorem xi6_hawking_page_phase_diagram (r L G : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G) :
    (r / (4 * G) * (1 - r ^ 2 / L ^ 2) < 0 ↔ L < r) ∧
    (r / (4 * G) * (1 - r ^ 2 / L ^ 2) = 0 ↔ r = L) ∧
    (0 < r / (4 * G) * (1 - r ^ 2 / L ^ 2) ↔ r < L) ∧
    (1 + 3 * L ^ 2 / L ^ 2) / (4 * π * L) = 1 / (π * L) := by
  have hF : r / (4 * G) * (1 - r ^ 2 / L ^ 2)
      = (r * (L + r) / (4 * G * L ^ 2)) * (L - r) := by
    field_simp [hL.ne', hG.ne'] <;> ring
  have hc : 0 < r * (L + r) / (4 * G * L ^ 2) :=
    div_pos (mul_pos hr (by linarith))
      (mul_pos (mul_pos (by norm_num) hG) (pow_pos hL 2))
  refine ⟨OL.ol_hp_sign r L G hr hL hG, ?_, ?_,
    OL.ol_hp_temperature L hL.ne'⟩
  · rw [hF]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hc.ne'
      · have h2 : L = r := sub_eq_zero.mp h1
        linarith
    · intro h
      rw [h]
      simp
  · rw [hF]
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have hle : (r * (L + r) / (4 * G * L ^ 2)) * (L - r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
      linarith
    · intro h
      exact mul_pos hc (by linarith)

end CFT.XIAssembly
