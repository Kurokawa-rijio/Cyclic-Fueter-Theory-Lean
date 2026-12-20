/-
  Higgs 場のある帽子と首、単極子の芯、弱重力の窓、
  自己双対接続による帽子と首の表示の組立て

  帽子の解 W = cos χ は、随伴 Higgs の質量項があると残差をもち、
  残差が消えるのは Higgs 場が対称な相 h = 0 のときに限る。
  真空の値 h = v ≠ 0 の一様な Higgs 場は W = 0 を要求するので、
  cos χ ≠ 0 の帽子とは両立しない。平坦な極限の単極子の芯では
  Bogomolny の一階の方程式から W の二階の方程式が従い、中心では
  W → 1 である。弱重力の条件は W ボソンと BPS 単極子で同じ量
  4πGv² になり、首の安定の条件と合わせると v² の窓が決まり、
  宇宙定数の上限と Festina Lente の下限も同じ量で書ける。
  帽子では自己双対接続の係数 c = 1 + iȧ の位相が共形時間で、
  大きさの二乗が Friedmann の式の右辺に一致する。首では球面の
  向きは回転だけ、AdS₂ の向きはブーストだけで、その比の位相は
  t/ℓ であり、拘束は ℓ² = 4πG/g² のもとでみたされる。
-/
import CFT.Junction.RealFunctionClosings
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.OmegaLastItems
import CFT.Unification.WeakGravityWindow
import CFT.Unification.SelfDualConnection
import CFT.Unification.ActionSpinConnection

open Real Filter Topology

namespace CFT.ClaimAssemblyXIXII

/-- 種類：組立て定理（Higgs 質量項のある帽子の残差と一様な Higgs 場の排他）。
    強さ：共形の枠の Yang–Mills 方程式の残差の式と、Higgs の方程式の
    一様な場合の式を入力とする代数的な主張。場の方程式そのものの導出や、
    首が厳密な解であること、ポテンシャルが宇宙定数として働くことの
    同定は型に含めない。
    仮定：sin χ ≠ 0、Ω ≠ 0、m ≠ 0、cos χ ≠ 0。
    結論：W = cos χ の残差が 0 になるのは h = 0 のときに限る。
    h = 0 ではポテンシャルは λv⁴/4 である。真空の値 v ≠ 0 の一様な
    Higgs 場の方程式は W = cos χ ではみたされない。 -/
theorem xi7_higgs_cap_dichotomy (Ω m h χ lam v r : ℝ)
    (hS : sin χ ≠ 0) (hΩ : Ω ≠ 0) (hm : m ≠ 0) (hc : cos χ ≠ 0) :
    (-0 + -cos χ + cos χ * (1 - cos χ ^ 2) / sin χ ^ 2
        - Ω ^ 2 * m ^ 2 * h ^ 2 * cos χ = 0 ↔ h = 0)
      ∧ (h = 0 → lam / 4 * (h ^ 2 - v ^ 2) ^ 2 = lam * v ^ 4 / 4)
      ∧ (v ≠ 0 → r ≠ 0 →
        -2 * cos χ ^ 2 * v / r ^ 2 - lam * (v ^ 2 - v ^ 2) * v ≠ 0) := by
  have hres := CFT.RR.rr_higgs_cap_residual Ω m h χ hS
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0
      by_contra hh
      exact CFT.RR.rr_higgs_cap_nonzero Ω m h χ hΩ hm hh hc (by rw [← hres]; exact h0)
    · intro hh
      rw [hres, hh]
      simp
  · intro hh
    rw [hh]
    exact CFT.OC.oc_higgs_sym lam v
  · intro hv hr heq
    exact hc (CFT.OC.oc_higgs_vev (cos χ) v r lam hv hr heq)

/-- 種類：組立て定理（Bogomolny の一階の方程式から W の二階の方程式）。
    強さ：平坦な極限の Prasad–Sommerfield 解 W = x/sinh x、
    h = coth x − 1/x に対する実関数の微分の主張。重力を入れた解の
    存在や、中心と遠方での h の極限は型に含めない。
    仮定：x ≠ 0、sinh x ≠ 0。
    結論：W′ = −Wh と h′ = (1 − W²)/x² が成り立ち、W′ の微分は
    W h² − W(1 − W²)/x² である。 -/
theorem xi7b_ps_bogomolny_second_order (x : ℝ) (hx : x ≠ 0) (hs : sinh x ≠ 0) :
    HasDerivAt (fun y => y / sinh y)
        (-(x / sinh x) * (cosh x / sinh x - 1 / x)) x
      ∧ HasDerivAt (fun y => cosh y / sinh y - 1 / y)
          ((1 - (x / sinh x) ^ 2) / x ^ 2) x
      ∧ HasDerivAt (fun y => -((y / sinh y) * (cosh y / sinh y - 1 / y)))
          (-((-(x / sinh x) * (cosh x / sinh x - 1 / x))
              * (cosh x / sinh x - 1 / x)
            + (x / sinh x) * ((1 - (x / sinh x) ^ 2) / x ^ 2))) x
      ∧ -((-(x / sinh x) * (cosh x / sinh x - 1 / x))
            * (cosh x / sinh x - 1 / x)
          + (x / sinh x) * ((1 - (x / sinh x) ^ 2) / x ^ 2))
        = (x / sinh x) * (cosh x / sinh x - 1 / x) ^ 2
          - (x / sinh x) * ((1 - (x / sinh x) ^ 2) / x ^ 2) := by
  have hW := CFT.OL.ol_ps_W x hx hs
  have hh : HasDerivAt (fun y => cosh y / sinh y - 1 / y)
      ((1 - (x / sinh x) ^ 2) / x ^ 2) x := by
    simpa only [one_div] using CFT.OL.ol_ps_h x hx hs
  exact ⟨hW, hh, (hW.mul hh).neg, by ring⟩

/-- 種類：組立て定理（単極子の芯の中心での W の値）。
    強さ：x → 0 での極限の主張。h → 0 の極限、遠方での極限、
    解の滑らかさは型に含めない。
    仮定：なし。
    結論：W = x/sinh x は x → 0 で 1 に近づく。 -/
theorem xi7b_ps_centre_W_limit :
    Tendsto (fun x : ℝ => x / sinh x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh (0 : ℝ)).tendsto_slope_zero
  simp only [Real.sinh_zero, Real.cosh_zero, zero_add, sub_zero] at h
  have h2 : Tendsto (fun a : ℝ => sinh a / a) (𝓝[≠] 0) (𝓝 1) := by
    refine h.congr (fun a => ?_)
    rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hinv := h2.inv₀ one_ne_zero
  simp only [inv_one] at hinv
  exact hinv.congr (fun a => by rw [inv_div])

/-- 種類：組立て定理（電気的な弱重力の条件と磁気的な条件の一致、
    首の安定との窓、宇宙定数の上限、Festina Lente の下限）。
    強さ：ℓ² = 4πG/g² のもとでの代数的な主張。弱重力の予想と
    Festina Lente の予想そのもの、首の安定の条件 (m_W ℓ)² ≥ 3/4 の
    導出、宇宙定数が 1/R² − ℓ²/R⁴ の形であることの同定は入力とする。
    仮定：g ≠ 0、G > 0、ℓ ≠ 0、ℓ² = 4πG/g²、安定の条件
    3/4 ≤ (gv)²ℓ²、弱重力の条件 (gv)²ℓ² ≤ 1、R ≠ 0、
    Λ = 1/R² − ℓ²/R⁴。
    結論：BPS 単極子の質量と極限の質量の比の二乗は (gv)²ℓ² に等しく
    1 以下である。v² は 3/(16πG) 以上 1/(4πG) 以下である。
    Λ ≤ g²/(16πG) であり、√(Λℓ²) ≤ (gv)²ℓ² である。 -/
theorem xi8_wgc_window_and_bounds (G g v l R Λ : ℝ)
    (hg : g ≠ 0) (hG : 0 < G) (hl : l ≠ 0) (hl2 : l ^ 2 = 4 * π * G / g ^ 2)
    (hstab : 3 / 4 ≤ (g * v) ^ 2 * l ^ 2) (hwgc : (g * v) ^ 2 * l ^ 2 ≤ 1)
    (hR : R ≠ 0) (hΛ : Λ = 1 / R ^ 2 - l ^ 2 / R ^ 4) :
    (4 * π * v / g) ^ 2 / ((4 * π / g) ^ 2 / (4 * π * G)) = (g * v) ^ 2 * l ^ 2
      ∧ (4 * π * v / g) ^ 2 / ((4 * π / g) ^ 2 / (4 * π * G)) ≤ 1
      ∧ 3 / (16 * π * G) ≤ v ^ 2 ∧ v ^ 2 ≤ 1 / (4 * π * G)
      ∧ Λ ≤ g ^ 2 / (16 * π * G)
      ∧ Real.sqrt (Λ * l ^ 2) ≤ (g * v) ^ 2 * l ^ 2 := by
  have hW := CFT.WGC.wgc_W G g v l hg hl2
  have hmono := CFT.WGC.wgc_monopole G g v hg hG.ne'
  have hk : 0 < 4 * π * G := by positivity
  have hwin := (CFT.WGC.wgc_window (4 * π * G) v hk).mpr
    ⟨by rw [← hW]; exact hstab, by rw [← hW]; exact hwgc⟩
  have hΛle : Λ ≤ 1 / (4 * l ^ 2) := by
    rw [hΛ]
    exact CFT.WGC.wgc_lambda R l hR hl
  have hΛg : Λ ≤ g ^ 2 / (16 * π * G) := by
    rw [← CFT.WGC.wgc_lambda_g G g l hg hG.ne' hl2]
    exact hΛle
  have hl2pos : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  have hΛl : Λ * l ^ 2 ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hΛle hl2pos.le
    have e : 1 / (4 * l ^ 2) * l ^ 2 = 1 / 4 := by field_simp <;> ring
    rwa [e] at h
  refine ⟨by rw [hmono, hW], by rw [hmono, ← hW]; exact hwgc, ?_, ?_, hΛg,
    CFT.WGC.wgc_fl ((g * v) ^ 2 * l ^ 2) (Λ * l ^ 2) hΛl hstab⟩
  · have e : 3 / (4 * (4 * π * G)) = 3 / (16 * π * G) := by ring
    rw [e] at hwin
    exact hwin.1
  · exact hwin.2

/-- 種類：組立て定理（帽子の自己双対接続の位相と大きさと
    Friedmann の式の右辺の一致）。
    強さ：帽子 a = ℓ cos η、ȧ = −tan η、ρ = 3/(2g²a⁴) に対する
    複素数と実数の等式。自己双対の変数での拘束が通常の拘束と
    同値であること、曲率が (c² − 2c) を係数にもつことの導出は
    型に含めない。
    仮定：g ≠ 0、ℓ ≠ 0、cos η ≠ 0、ℓ² = 4πG/g²。
    結論：c = 1 − i tan η は c cos η = e^{−iη} をみたし、
    |c|² = ℓ²/a² で、曲率の係数 c² − 2c は −ℓ²/a² であり、
    Friedmann の式の右辺 (8πG/3)ρa² も ℓ²/a² に等しく、
    ȧ² + 1 がその右辺に等しい。 -/
theorem xii3_cap_selfdual_phase_modulus (G g l η : ℝ)
    (hg : g ≠ 0) (hl : l ≠ 0) (hc : cos η ≠ 0)
    (hl2 : l ^ 2 = 4 * π * G / g ^ 2) :
    HasDerivAt (fun e => l * cos e) (l * -sin η) η
      ∧ (l * -sin η) / (l * cos η) = -(sin η / cos η)
      ∧ (1 + Complex.I * ((-(sin η / cos η) : ℝ) : ℂ)) * (cos η : ℂ)
          = Complex.exp (-(η : ℂ) * Complex.I)
      ∧ Complex.normSq (1 + Complex.I * (-(sin η / cos η) : ℝ))
          = l ^ 2 / (l * cos η) ^ 2
      ∧ -((1 + Complex.I * (-(sin η / cos η) : ℝ)) ^ 2
            - 2 * (1 + Complex.I * (-(sin η / cos η) : ℝ)))
          = ((l ^ 2 / (l * cos η) ^ 2 : ℝ) : ℂ)
      ∧ 8 * π * G / 3 * (3 / (2 * g ^ 2 * (l * cos η) ^ 4)) * (l * cos η) ^ 2
          = l ^ 2 / (l * cos η) ^ 2
      ∧ (-(sin η / cos η)) ^ 2 + 1
          = 8 * π * G / 3 * (3 / (2 * g ^ 2 * (l * cos η) ^ 4))
            * (l * cos η) ^ 2 := by
  have hhub := CFT.SelfDual.cap_hubble l η hl hc
  have hmod := CFT.SelfDual.cap_modulus l η hl hc
  have hrhs := CFT.SelfDual.cap_rhs G g l (l * cos η) hg
    (mul_ne_zero hl hc) hl2
  have hnorm : Complex.normSq (1 + Complex.I * (-(sin η / cos η) : ℝ))
      = l ^ 2 / (l * cos η) ^ 2 := by
    rw [CFT.SelfDual.norm_c]
    exact hmod
  refine ⟨hhub.1, hhub.2, CFT.SelfDual.phase_lemma η hc, hnorm, ?_, hrhs, ?_⟩
  · rw [CFT.SelfDual.curvature_real, neg_neg]
    rw [show (1 + (-(sin η / cos η)) ^ 2 : ℝ) = l ^ 2 / (l * cos η) ^ 2 from hmod]
  · have h1 : (-(sin η / cos η)) ^ 2 + 1 = l ^ 2 / (l * cos η) ^ 2 := by
      linarith [hmod]
    rw [h1, ← hrhs]

/-- 種類：組立て定理（首の回転とブーストへの分解と拘束）。
    強さ：球対称な切り口のスピン接続の係数、首の同期座標の外曲率、
    スカラー拘束の式に対する主張。スピン接続と Yang–Mills 場の同定、
    比 K/Γ の位相としての解釈は型に含めない。
    仮定：ℓ ≠ 0、cos(t/ℓ) ≠ 0、g ≠ 0、ℓ² = 4πG/g²。
    結論：r′ = 0 ではスピン接続の係数は (0, 0, cos θ) で球面の向きは
    回転だけである。AdS₂ の外曲率は K = −tan(t/ℓ)/ℓ で、
    (1 − i tan(t/ℓ)) cos(t/ℓ) = e^{−it/ℓ} である。
    ³R = 2/ℓ²、ρ = 1/(2g²ℓ⁴) の拘束 ³R + K² − K² = 16πGρ が成り立つ。 -/
theorem xii4_neck_rotation_boost (l t S C G g : ℝ)
    (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hg : g ≠ 0)
    (hl2 : l ^ 2 = 4 * π * G / g ^ 2) :
    (CFT.Action.om 0 S C 1 0 1, CFT.Action.om 0 S C 2 0 2,
        CFT.Action.om 0 S C 2 1 2) = (0, 0, C)
      ∧ HasDerivAt (fun s => cos (s / l) ^ 2)
          (2 * cos (t / l) * (-sin (t / l) * (1 / l))) t
      ∧ 1 / 2 * (2 * cos (t / l) * (-sin (t / l) * (1 / l))) / cos (t / l) ^ 2
          = -(sin (t / l) / cos (t / l)) / l
      ∧ (1 + Complex.I * ((-(sin (t / l) / cos (t / l)) : ℝ) : ℂ))
            * (cos (t / l) : ℂ)
          = Complex.exp (-((t / l : ℝ) : ℂ) * Complex.I)
      ∧ 2 / l ^ 2 + (-(sin (t / l) / cos (t / l)) / l) ^ 2
            - (-(sin (t / l) / cos (t / l)) / l) ^ 2
          = 16 * π * G * (1 / (2 * g ^ 2 * l ^ 4)) := by
  have hspin : (CFT.Action.om 0 S C 1 0 1, CFT.Action.om 0 S C 2 0 2,
      CFT.Action.om 0 S C 2 1 2) = (0, 0, C) := by
    simpa using CFT.Action.spin_is_witten 0 S C
  have hext := CFT.SelfDual.neck_extrinsic l t hl hc
  have h4 : l ^ 2 * g ^ 2 = 4 * π * G := by
    rw [hl2]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hg)
  have hpi : π * G = l ^ 2 * g ^ 2 / 4 := by linarith [h4]
  have hkey : 2 / l ^ 2 = 16 * π * G * (1 / (2 * g ^ 2 * l ^ 4)) := by
    rw [show (16 : ℝ) * π * G = 16 * (π * G) by ring, hpi]
    field_simp <;> ring
  exact ⟨hspin, hext.1, hext.2, CFT.SelfDual.phase_lemma (t / l) hc,
    (CFT.SelfDual.neck_constraint (-(sin (t / l) / cos (t / l)) / l)
      (2 / l ^ 2) G (1 / (2 * g ^ 2 * l ^ 4))).mpr hkey⟩

end CFT.ClaimAssemblyXIXII
