/-
  鍵 K1（X.11）：帽子のまわりで Einstein–Yang–Mills の方程式を線形化し、摂動がすべてゲージであることを示す。

  摂動した配位 Ω_ε = ℓ(cos η + ε f)、W_ε = cos χ + ε w について、方程式の残差
    E_ij(ε) = G_ij[Ω_ε] − 2ℓ² T_ij[Ω_ε, W_ε]（16 成分、実際の偏微分から）
  の ε = 0 での微分を計算する。E_ij = P_ij/Ω_ε² で、帽子では P_ij = 0 なので、微分は P_ij′(0)/Ω²。
  線形化した方程式 dE_ij/dε|₀ = 0 から (T)、(M)、(E) が出て、`CapLinear.classification` により解は 3 個の定数だけ。
  逆に、ξ₀, ξ₁, ξ₂ が帽子を動かす方向 (δΩ, δW) = (aξ₀ + bξ₁ + cξ₂)·(帽子) はすべて線形化した方程式をみたす。
  したがって「線形化した解 ⇔ ゲージの方向」（`cap_linear_rigidity`）。
  範囲は |η| < π/2、0 < χ < π。摂動 f, w は C² 級で、極や端での条件は仮定しない。
-/
import CFT.Quantum.CapLinearClassification
import CFT.Quantum.ReducedActionFourDim

namespace CFT.CapLinear -- 帽子の線形化した方程式

open Real Set Filter Topology CFT.DAlembert CFT.ReducedAction CFT.NeckInvariant CFT.NeckIsometry
  CFT.TraceKey CFT.ConformalEinstein CFT.YMAnsatz CFT.DiagonalMetricCurvature

variable {U : Set (ℝ × ℝ)}

/-! ### 開集合の上での Einstein テンソル -/

/-- 補題（中）：2 階の偏微分は、1 階の偏微分の偏微分 -/
theorem second_eq (hU : IsOpen U) {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h U) {p : ℝ × ℝ} (hp : p ∈ U) :
    pEE h p = pE (pE h) p ∧ pEC h p = pE (pC h) p ∧ pCC h p = pC (pC h) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) p := (hh.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) p) p := (h1.differentiableAt le_rfl).hasFDerivAt
  have key : ∀ v u : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ h q v) p u = fderiv ℝ (fderiv ℝ h) p u v := by
    intro v u
    have k := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd
    have e : fderiv ℝ (fun q => fderiv ℝ h q v) p
        = (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ h) p) := k.fderiv
    rw [e]
    rfl
  exact ⟨(key (1, 0) (1, 0)).symm, (key (0, 1) (1, 0)).symm, (key (0, 1) (0, 1)).symm⟩

/-- 補題（中）：r = Ω sin χ の偏微分（開集合の上） -/
theorem areaR_partials (hU : IsOpen U) {Ω : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω U) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ U) :
    pE (areaR Ω) (η, χ) = pE Ω (η, χ) * sin χ ∧ pC (areaR Ω) (η, χ) = pC Ω (η, χ) * sin χ + Ω (η, χ) * cos χ ∧
    pEE (areaR Ω) (η, χ) = pEE Ω (η, χ) * sin χ ∧ pEC (areaR Ω) (η, χ) = pEC Ω (η, χ) * sin χ + pE Ω (η, χ) * cos χ ∧
    pCC (areaR Ω) (η, χ) = pCC Ω (η, χ) * sin χ + 2 * pC Ω (η, χ) * cos χ - Ω (η, χ) * sin χ := by
  have hsn : ContDiff ℝ 2 (fun q : ℝ × ℝ => sin q.2) := Real.contDiff_sin.comp contDiff_snd
  have hR : ContDiffOn ℝ 2 (areaR Ω) U := hΩ.mul hsn.contDiffOn
  have aE : ∀ a b : ℝ, ((a, b) : ℝ × ℝ) ∈ U → pE (areaR Ω) (a, b) = pE Ω (a, b) * sin b := fun a b h =>
    (line_pE (diff_of_C2 hU hR h)).unique ((line_pE (diff_of_C2 hU hΩ h)).mul_const (sin b))
  have aC : ∀ a b : ℝ, ((a, b) : ℝ × ℝ) ∈ U → pC (areaR Ω) (a, b) = pC Ω (a, b) * sin b + Ω (a, b) * cos b :=
    fun a b h => (line_pC (diff_of_C2 hU hR h)).unique ((line_pC (diff_of_C2 hU hΩ h)).mul (Real.hasDerivAt_sin b))
  have nE : ∀ᶠ t in 𝓝 η, ((t, χ) : ℝ × ℝ) ∈ U := (line_E χ η).continuousAt.eventually (hU.mem_nhds hp)
  have nC : ∀ᶠ t in 𝓝 χ, ((η, t) : ℝ × ℝ) ∈ U := (line_C η χ).continuousAt.eventually (hU.mem_nhds hp)
  obtain ⟨r1, r2, r3⟩ := second_eq hU hR hp
  obtain ⟨o1, o2, o3⟩ := second_eq hU hΩ hp
  have dE := line_pE (diff_of_C1 hU (pE_C1 hU hΩ) hp)
  have dC := line_pE (diff_of_C1 hU (pC_C1 hU hΩ) hp)
  have dCC := line_pC (diff_of_C1 hU (pC_C1 hU hΩ) hp)
  refine ⟨aE η χ hp, aC η χ hp, ?_, ?_, ?_⟩
  · rw [r1, o1]
    refine (line_pE (diff_of_C1 hU (pE_C1 hU hR) hp)).unique ((dE.mul_const (sin χ)).congr_of_eventuallyEq ?_)
    filter_upwards [nE] with t ht
    exact aE t χ ht
  · rw [r2, o2]
    refine (line_pE (diff_of_C1 hU (pC_C1 hU hR) hp)).unique
      (((dC.mul_const (sin χ)).add ((line_pE (diff_of_C2 hU hΩ hp)).mul_const (cos χ))).congr_of_eventuallyEq ?_)
    filter_upwards [nE] with t ht
    exact aC t χ ht
  · rw [r3, o3]
    have k := (dCC.mul (Real.hasDerivAt_sin χ)).add ((line_pC (diff_of_C2 hU hΩ hp)).mul (Real.hasDerivAt_cos χ))
    refine ((line_pC (diff_of_C1 hU (pC_C1 hU hR) hp)).unique (k.congr_of_eventuallyEq ?_)).trans ?_
    · filter_upwards [nC] with t ht
      exact aC η t ht
    · ring1

/-- 定理（中）：`einStrip` は、開集合の上の C² 級の Ω でも成分の表 `einConf` に等しい。
    仮定：Ω, sin χ, sin θ ≠ 0 -/
theorem einStrip_open (hU : IsOpen U) {Ω : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω U) {η χ θ : ℝ}
    (hp : ((η, χ) : ℝ × ℝ) ∈ U) (hs : sin χ ≠ 0) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) :
    einStrip Ω (η, χ) θ = einConf (Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ) (pE Ω (η, χ)) (pC Ω (η, χ))
      (pEE Ω (η, χ)) (pEC Ω (η, χ)) (pCC Ω (η, χ)) := by
  obtain ⟨hE, hC, hEE, hEC, hCC⟩ := areaR_partials hU hΩ hp
  have hr : areaR Ω (η, χ) = Ω (η, χ) * sin χ := rfl
  unfold einStrip
  rw [hE, hC, hEC, hEE, hCC, hr]
  exact einConf_eq_einsteinOf (Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ)
    (pE Ω (η, χ)) (pC Ω (η, χ)) (pEE Ω (η, χ)) (pEC Ω (η, χ)) (pCC Ω (η, χ)) hne hs hθ

/-! ### 方程式の残差 -/

/-- Einstein 方程式の残差 G_ij − 2ℓ²T_ij（定義、16 成分）。`EymFull` は、これがすべて 0 であること -/
noncomputable def eymRes (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) (i j : Fin 4) : ℝ :=
  einStrip Ω p θ i j - 2 * l ^ 2 * ymT (diagMetric (sphH (Ω p) (Ω p) (areaR Ω p) (sin θ)))
    (diagInv (sphH (Ω p) (Ω p) (areaR Ω p) (sin θ))) (ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ)) i j

/-- W の Yang–Mills の方程式の残差 W_ηη − W_χχ − W(1 − W²)/sin²χ（定義） -/
noncomputable def wRes (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pE (pE W) p - pC (pC W) p - W p * (1 - W p * W p) * (sin p.2)⁻¹ ^ 2

/-- 残差が 0 ⇔ 方程式（定義の言い換え） -/
theorem eymRes_zero_iff (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) :
    (∀ i j, eymRes l Ω W p θ i j = 0) ↔ EymFull l Ω W p θ :=
  forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero

/-- 残差の分子 P_00（定義）。S = sin χ、C = cos χ -/
noncomputable def num00 (l S C O Oe Oc Oee Oec Occ W We Wc : ℝ) : ℝ :=
  3 * (O * O) - 4 * (C * S⁻¹) * (O * Oc) - 2 * (O * Occ) + Oc * Oc + 3 * (Oe * Oe) - 2 * (l * l) * ((We * We + Wc * Wc) * (S⁻¹ * S⁻¹) + (1 - W * W) * (1 - W * W) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * (1 / 2))

/-- 残差の分子 P_01（定義）。S = sin χ、C = cos χ -/
noncomputable def num01 (l S C O Oe Oc Oee Oec Occ W We Wc : ℝ) : ℝ :=
  -2 * (O * Oec) + 4 * (Oe * Oc) - 4 * (l * l) * (We * Wc) * (S⁻¹ * S⁻¹)

/-- 残差の分子 P_11（定義）。S = sin χ、C = cos χ -/
noncomputable def num11 (l S C O Oe Oc Oee Oec Occ W We Wc : ℝ) : ℝ :=
  -(O * O) + 4 * (C * S⁻¹) * (O * Oc) - 2 * (O * Oee) + 3 * (Oc * Oc) + Oe * Oe - 2 * (l * l) * ((We * We + Wc * Wc) * (S⁻¹ * S⁻¹) - (1 - W * W) * (1 - W * W) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * (1 / 2))

/-- 残差の分子 P_22（定義）。S = sin χ、C = cos χ -/
noncomputable def num22 (l S C O Oe Oc Oee Oec Occ W We Wc : ℝ) : ℝ :=
  S * S * (-(O * O) + 2 * (O * Occ) - 2 * (O * Oee) + 2 * (C * S⁻¹) * (O * Oc) - Oc * Oc + Oe * Oe) - l * l * ((1 - W * W) * (1 - W * W)) * (S⁻¹ * S⁻¹)

/-- 残差の表（定義） -/
noncomputable def resT (l S C O Oe Oc Oee Oec Occ W We Wc : ℝ) (u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![num00 l S C O Oe Oc Oee Oec Occ W We Wc * O⁻¹ ^ 2, num01 l S C O Oe Oc Oee Oec Occ W We Wc * O⁻¹ ^ 2, 0, 0],
    ![num01 l S C O Oe Oc Oee Oec Occ W We Wc * O⁻¹ ^ 2, num11 l S C O Oe Oc Oee Oec Occ W We Wc * O⁻¹ ^ 2, 0, 0],
    ![0, 0, num22 l S C O Oe Oc Oee Oec Occ W We Wc * O⁻¹ ^ 2, 0],
    ![0, 0, 0, u ^ 2 * (num22 l S C O Oe Oc Oee Oec Occ W We Wc * O⁻¹ ^ 2)]]

/-- 定理（重）：残差 E_ij = P_ij/Ω²（16 成分）。仮定：開集合の上で C² 級、Ω, sin χ, sin θ ≠ 0 -/
theorem eymRes_eq (hU : IsOpen U) (l : ℝ) {Ω W : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω U) {η χ θ : ℝ}
    (hp : ((η, χ) : ℝ × ℝ) ∈ U) (hs : sin χ ≠ 0) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) (i j : Fin 4) :
    eymRes l Ω W (η, χ) θ i j = resT l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ))
      (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) (sin θ) i j := by
  obtain ⟨s1, s2, s3⟩ := second_eq hU hΩ hp
  have hr : areaR Ω (η, χ) = Ω (η, χ) * sin χ := rfl
  unfold eymRes
  rw [einStrip_open hU hΩ hp hs hθ hne, hr, ymT_ansatz _ _ _ _ _ _ _ hne (mul_ne_zero hne hs) hθ, s1, s2, s3]
  generalize pE (pE Ω) (η, χ) = Oee
  generalize pE (pC Ω) (η, χ) = Oec
  generalize pC (pC Ω) (η, χ) = Occ
  generalize pE Ω (η, χ) = Oe
  generalize pC Ω (η, χ) = Oc
  generalize pE W (η, χ) = We
  generalize pC W (η, χ) = Wc
  generalize W (η, χ) = W0
  revert hne
  generalize Ω (η, χ) = O
  intro hne
  have hx := sin_sq_add_cos_sq χ
  have hO : O * O⁻¹ = 1 := mul_inv_cancel₀ hne
  have t00 := einConf_tt O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ hne hs hx
  have t01 := einConf_tx O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ hne hs
  have t11 := einConf_xx O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ hne hs hx
  have t22 := einConf_thth O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ hne hs
  obtain ⟨a02, a03, a12, a13, a20, a21, a23, a30, a31, a32, a10, a33⟩ :=
    einConf_offdiag O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ
  have z : ∀ x : ℝ, x = 0 → x - 2 * l ^ 2 * 0 = 0 := fun x h => by rw [h]; ring1
  have e01 : einConf O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ 0 1
      - 2 * l ^ 2 * (2 * (We * Wc) / (O * sin χ) ^ 2)
      = num01 l (sin χ) (cos χ) O Oe Oc Oee Oec Occ W0 We Wc * O⁻¹ ^ 2 := by
    rw [t01]
    unfold num01
    ring1
  have e22 : einConf O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ 2 2
      - 2 * l ^ 2 * ((1 - W0 ^ 2) ^ 2 / (2 * (O * sin χ) ^ 2))
      = num22 l (sin χ) (cos χ) O Oe Oc Oee Oec Occ W0 We Wc * O⁻¹ ^ 2 := by
    rw [t22]
    unfold num22
    ring1
  fin_cases i <;> fin_cases j
  · show einConf O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ 0 0
        - 2 * l ^ 2 * ((We ^ 2 + Wc ^ 2) / (O * sin χ) ^ 2 + O ^ 2 * (1 - W0 ^ 2) ^ 2 / (2 * (O * sin χ) ^ 4))
      = num00 l (sin χ) (cos χ) O Oe Oc Oee Oec Occ W0 We Wc * O⁻¹ ^ 2
    rw [t00]
    unfold num00
    linear_combination (-(l ^ 2 * (1 - W0 ^ 2) ^ 2 * (sin χ)⁻¹ ^ 4 * O⁻¹ ^ 2 * (O * O⁻¹ + 1))) * hO
  · exact e01
  · exact z _ a02
  · exact z _ a03
  · exact (congrArg (fun x => x - 2 * l ^ 2 * (2 * (We * Wc) / (O * sin χ) ^ 2)) a10).trans e01
  · show einConf O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ 1 1
        - 2 * l ^ 2 * ((We ^ 2 + Wc ^ 2) / (O * sin χ) ^ 2 - O ^ 2 * (1 - W0 ^ 2) ^ 2 / (2 * (O * sin χ) ^ 4))
      = num11 l (sin χ) (cos χ) O Oe Oc Oee Oec Occ W0 We Wc * O⁻¹ ^ 2
    rw [t11]
    unfold num11
    linear_combination (l ^ 2 * (1 - W0 ^ 2) ^ 2 * (sin χ)⁻¹ ^ 4 * O⁻¹ ^ 2 * (O * O⁻¹ + 1)) * hO
  · exact z _ a12
  · exact z _ a13
  · exact z _ a20
  · exact z _ a21
  · exact e22
  · exact z _ a23
  · exact z _ a30
  · exact z _ a31
  · exact z _ a32
  · show einConf O (sin χ) (cos χ) (sin θ) (cos θ) Oe Oc Oee Oec Occ 3 3
        - 2 * l ^ 2 * (sin θ ^ 2 * ((1 - W0 ^ 2) ^ 2 / (2 * (O * sin χ) ^ 2)))
      = sin θ ^ 2 * (num22 l (sin χ) (cos χ) O Oe Oc Oee Oec Occ W0 We Wc * O⁻¹ ^ 2)
    rw [← e22]
    linear_combination a33

/-! ### 帽子での微分（代数） -/

/-- 線形化した成分 00（定義） -/
noncomputable def lin00 (s c S C f fe fc fee fec fcc w we wc : ℝ) : ℝ :=
  -4 * C * c * fc * S⁻¹ + 4 * C * S⁻¹ ^ 2 * w + 6 * c * f - 2 * c * fcc - 6 * fe * s + 4 * S⁻¹ * wc

/-- 線形化した成分 01（定義） -/
noncomputable def lin01 (s c S C f fe fc fee fec fcc w we wc : ℝ) : ℝ :=
  -2 * c * fec - 4 * fc * s + 4 * S⁻¹ * we

/-- 線形化した成分 11（定義） -/
noncomputable def lin11 (s c S C f fe fc fee fec fcc w we wc : ℝ) : ℝ :=
  4 * C * c * fc * S⁻¹ - 4 * C * S⁻¹ ^ 2 * w - 2 * c * fee - 2 * fe * s + 4 * S⁻¹ * wc

/-- 線形化した成分 22（定義） -/
noncomputable def lin22 (s c S C f fe fc fee fec fcc w we wc : ℝ) : ℝ :=
  4 * C * w + S ^ 2 * (2 * C * c * fc * S⁻¹ + 2 * c * fcc - 2 * c * fee - 2 * fe * s)

/-- 計算（重）：成分 00 の分子 P(ε) は ε = 0 で 0、微分は ℓ²·L00。s = sin η、c = cos η、S = sin χ、C = cos χ -/
theorem numer00 (l s c S C f fe fc fee fec fcc w we wc : ℝ) (hS : S ≠ 0) (hx : S ^ 2 + C ^ 2 = 1) (he : s ^ 2 + c ^ 2 = 1) :
    3 * ((l * c) * (l * c)) - 4 * (C * S⁻¹) * ((l * c) * (0)) - 2 * ((l * c) * (0)) + (0) * (0) + 3 * ((-(l * s)) * (-(l * s))) - 2 * (l * l) * (((0) * (0) + (-S) * (-S)) * (S⁻¹ * S⁻¹) + (1 - (C) * (C)) * (1 - (C) * (C)) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * (1 / 2)) = 0 ∧
    HasDerivAt (fun ε : ℝ => 3 * ((l * c + ε * (l * f)) * (l * c + ε * (l * f))) - 4 * (C * S⁻¹) * ((l * c + ε * (l * f)) * (0 + ε * (l * fc))) - 2 * ((l * c + ε * (l * f)) * (0 + ε * (l * fcc))) + (0 + ε * (l * fc)) * (0 + ε * (l * fc)) + 3 * ((-(l * s) + ε * (l * fe)) * (-(l * s) + ε * (l * fe))) - 2 * (l * l) * (((0 + ε * (we)) * (0 + ε * (we)) + (-S + ε * (wc)) * (-S + ε * (wc))) * (S⁻¹ * S⁻¹) + (1 - (C + ε * (w)) * (C + ε * (w))) * (1 - (C + ε * (w)) * (C + ε * (w))) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * (1 / 2)))
      (l ^ 2 * (lin00 s c S C f fe fc fee fec fcc w we wc)) 0 := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have k := fun a : ℝ => hasDerivAt_const (0 : ℝ) a
  have at0 : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have dO := at0 (l * c) (l * f)
  have dOe := at0 (-(l * s)) (l * fe)
  have dOc := at0 (0) (l * fc)
  have dOcc := at0 (0) (l * fcc)
  have dW := at0 (C) (w)
  have dWe := at0 (0) (we)
  have dWc := at0 (-S) (wc)
  constructor
  · linear_combination (l ^ 2*(S*S⁻¹ + 1)*(C ^ 2*S⁻¹ ^ 2 - S⁻¹ ^ 2 - 3)) * hi + (-S⁻¹ ^ 2*l ^ 2*(C ^ 2*S⁻¹ ^ 2 - S⁻¹ ^ 2 - 1)) * hx + (3*l ^ 2) * he
  · refine (((((((k (3)).mul (dO.mul dO)).sub ((k (4 * (C * S⁻¹))).mul (dO.mul dOc))).sub ((k (2)).mul (dO.mul dOcc))).add (dOc.mul dOc)).add ((k (3)).mul (dOe.mul dOe))).sub ((k (2 * (l * l))).mul ((((dWe.mul dWe).add (dWc.mul dWc)).mul (k (S⁻¹ * S⁻¹))).add (((((k (1)).sub (dW.mul dW)).mul ((k (1)).sub (dW.mul dW))).mul (k (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹))).mul (k (1 / 2)))))).congr_deriv ?_
    unfold lin00
    try beta_reduce
    linear_combination (4*S⁻¹*l ^ 2*(C*S*S⁻¹ ^ 2*w + C*S⁻¹*w + wc)) * hi + (-4*C*S⁻¹ ^ 4*l ^ 2*w) * hx

/-- 計算（重）：成分 01 の分子 P(ε) は ε = 0 で 0、微分は ℓ²·L01。s = sin η、c = cos η、S = sin χ、C = cos χ -/
theorem numer01 (l s c S C f fe fc fee fec fcc w we wc : ℝ) (hS : S ≠ 0) (hx : S ^ 2 + C ^ 2 = 1) (he : s ^ 2 + c ^ 2 = 1) :
    -2 * ((l * c) * (0)) + 4 * ((-(l * s)) * (0)) - 4 * (l * l) * ((0) * (-S)) * (S⁻¹ * S⁻¹) = 0 ∧
    HasDerivAt (fun ε : ℝ => -2 * ((l * c + ε * (l * f)) * (0 + ε * (l * fec))) + 4 * ((-(l * s) + ε * (l * fe)) * (0 + ε * (l * fc))) - 4 * (l * l) * ((0 + ε * (we)) * (-S + ε * (wc))) * (S⁻¹ * S⁻¹))
      (l ^ 2 * (lin01 s c S C f fe fc fee fec fcc w we wc)) 0 := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have k := fun a : ℝ => hasDerivAt_const (0 : ℝ) a
  have at0 : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have dO := at0 (l * c) (l * f)
  have dOe := at0 (-(l * s)) (l * fe)
  have dOc := at0 (0) (l * fc)
  have dOec := at0 (0) (l * fec)
  have dWe := at0 (0) (we)
  have dWc := at0 (-S) (wc)
  constructor
  · ring1
  · refine ((((k (-2)).mul (dO.mul dOec)).add ((k (4)).mul (dOe.mul dOc))).sub (((k (4 * (l * l))).mul (dWe.mul dWc)).mul (k (S⁻¹ * S⁻¹)))).congr_deriv ?_
    unfold lin01
    try beta_reduce
    linear_combination (4*S⁻¹*l ^ 2*we) * hi

/-- 計算（重）：成分 11 の分子 P(ε) は ε = 0 で 0、微分は ℓ²·L11。s = sin η、c = cos η、S = sin χ、C = cos χ -/
theorem numer11 (l s c S C f fe fc fee fec fcc w we wc : ℝ) (hS : S ≠ 0) (hx : S ^ 2 + C ^ 2 = 1) (he : s ^ 2 + c ^ 2 = 1) :
    -((l * c) * (l * c)) + 4 * (C * S⁻¹) * ((l * c) * (0)) - 2 * ((l * c) * (-(l * c))) + 3 * ((0) * (0)) + (-(l * s)) * (-(l * s)) - 2 * (l * l) * (((0) * (0) + (-S) * (-S)) * (S⁻¹ * S⁻¹) - (1 - (C) * (C)) * (1 - (C) * (C)) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * (1 / 2)) = 0 ∧
    HasDerivAt (fun ε : ℝ => -((l * c + ε * (l * f)) * (l * c + ε * (l * f))) + 4 * (C * S⁻¹) * ((l * c + ε * (l * f)) * (0 + ε * (l * fc))) - 2 * ((l * c + ε * (l * f)) * (-(l * c) + ε * (l * fee))) + 3 * ((0 + ε * (l * fc)) * (0 + ε * (l * fc))) + (-(l * s) + ε * (l * fe)) * (-(l * s) + ε * (l * fe)) - 2 * (l * l) * (((0 + ε * (we)) * (0 + ε * (we)) + (-S + ε * (wc)) * (-S + ε * (wc))) * (S⁻¹ * S⁻¹) - (1 - (C + ε * (w)) * (C + ε * (w))) * (1 - (C + ε * (w)) * (C + ε * (w))) * (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹) * (1 / 2)))
      (l ^ 2 * (lin11 s c S C f fe fc fee fec fcc w we wc)) 0 := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have k := fun a : ℝ => hasDerivAt_const (0 : ℝ) a
  have at0 : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have dO := at0 (l * c) (l * f)
  have dOe := at0 (-(l * s)) (l * fe)
  have dOc := at0 (0) (l * fc)
  have dOee := at0 (-(l * c)) (l * fee)
  have dW := at0 (C) (w)
  have dWe := at0 (0) (we)
  have dWc := at0 (-S) (wc)
  constructor
  · linear_combination (-l ^ 2*(S*S⁻¹ + 1)*(C ^ 2*S⁻¹ ^ 2 - S⁻¹ ^ 2 + 1)) * hi + (S⁻¹ ^ 2*l ^ 2*(C ^ 2*S⁻¹ ^ 2 - S⁻¹ ^ 2 - 1)) * hx + (l ^ 2) * he
  · refine ((((((dO.mul dO).neg.add ((k (4 * (C * S⁻¹))).mul (dO.mul dOc))).sub ((k (2)).mul (dO.mul dOee))).add ((k (3)).mul (dOc.mul dOc))).add (dOe.mul dOe)).sub ((k (2 * (l * l))).mul ((((dWe.mul dWe).add (dWc.mul dWc)).mul (k (S⁻¹ * S⁻¹))).sub (((((k (1)).sub (dW.mul dW)).mul ((k (1)).sub (dW.mul dW))).mul (k (S⁻¹ * S⁻¹ * S⁻¹ * S⁻¹))).mul (k (1 / 2)))))).congr_deriv ?_
    unfold lin11
    try beta_reduce
    linear_combination (-4*S⁻¹*l ^ 2*(C*S*S⁻¹ ^ 2*w + C*S⁻¹*w - wc)) * hi + (4*C*S⁻¹ ^ 4*l ^ 2*w) * hx

/-- 計算（重）：成分 22 の分子 P(ε) は ε = 0 で 0、微分は ℓ²·L22。s = sin η、c = cos η、S = sin χ、C = cos χ -/
theorem numer22 (l s c S C f fe fc fee fec fcc w we wc : ℝ) (hS : S ≠ 0) (hx : S ^ 2 + C ^ 2 = 1) (he : s ^ 2 + c ^ 2 = 1) :
    S * S * (-((l * c) * (l * c)) + 2 * ((l * c) * (0)) - 2 * ((l * c) * (-(l * c))) + 2 * (C * S⁻¹) * ((l * c) * (0)) - (0) * (0) + (-(l * s)) * (-(l * s))) - l * l * ((1 - (C) * (C)) * (1 - (C) * (C))) * (S⁻¹ * S⁻¹) = 0 ∧
    HasDerivAt (fun ε : ℝ => S * S * (-((l * c + ε * (l * f)) * (l * c + ε * (l * f))) + 2 * ((l * c + ε * (l * f)) * (0 + ε * (l * fcc))) - 2 * ((l * c + ε * (l * f)) * (-(l * c) + ε * (l * fee))) + 2 * (C * S⁻¹) * ((l * c + ε * (l * f)) * (0 + ε * (l * fc))) - (0 + ε * (l * fc)) * (0 + ε * (l * fc)) + (-(l * s) + ε * (l * fe)) * (-(l * s) + ε * (l * fe))) - l * l * ((1 - (C + ε * (w)) * (C + ε * (w))) * (1 - (C + ε * (w)) * (C + ε * (w)))) * (S⁻¹ * S⁻¹))
      (l ^ 2 * (lin22 s c S C f fe fc fee fec fcc w we wc)) 0 := by
  have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have k := fun a : ℝ => hasDerivAt_const (0 : ℝ) a
  have at0 : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have dO := at0 (l * c) (l * f)
  have dOe := at0 (-(l * s)) (l * fe)
  have dOc := at0 (0) (l * fc)
  have dOee := at0 (-(l * c)) (l * fee)
  have dOcc := at0 (0) (l * fcc)
  have dW := at0 (C) (w)
  constructor
  · linear_combination (l ^ 2*(C - 1)*(C + 1)*(S*S⁻¹ + 1)) * hi + (-l ^ 2*(C ^ 2*S⁻¹ ^ 2 - S⁻¹ ^ 2 - 1)) * hx + (S ^ 2*l ^ 2) * he
  · refine (((k (S * S)).mul ((((((dO.mul dO).neg.add ((k (2)).mul (dO.mul dOcc))).sub ((k (2)).mul (dO.mul dOee))).add ((k (2 * (C * S⁻¹))).mul (dO.mul dOc))).sub (dOc.mul dOc)).add (dOe.mul dOe))).sub (((k (l * l)).mul (((k (1)).sub (dW.mul dW)).mul ((k (1)).sub (dW.mul dW)))).mul (k (S⁻¹ * S⁻¹)))).congr_deriv ?_
    unfold lin22
    try beta_reduce
    linear_combination (4*C*l ^ 2*w*(S*S⁻¹ + 1)) * hi + (-4*C*S⁻¹ ^ 2*l ^ 2*w) * hx

/-- 補題（軽）：P(0) = 0 のとき、P(ε)/O(ε)² の微分は P′(0)/O(0)² -/
theorem deriv_over_sq {P O : ℝ → ℝ} {P1 O1 : ℝ} (h0 : P 0 = 0) (hP : HasDerivAt P P1 0) (hO : HasDerivAt O O1 0)
    (hne : O 0 ≠ 0) : HasDerivAt (fun ε => P ε * (O ε)⁻¹ ^ 2) (P1 * (O 0)⁻¹ ^ 2) 0 := by
  have k := hP.mul ((hO.inv hne).mul (hO.inv hne))
  have e : (fun ε => P ε * (O ε)⁻¹ ^ 2) = fun ε => P ε * ((O ε)⁻¹ * (O ε)⁻¹) := funext fun ε => by rw [sq]
  rw [e]
  refine k.congr_deriv ?_
  rw [h0]
  ring1

/-! ### 摂動した配位 -/

/-- 摂動した倍率 Ω_ε = ℓ cos η + ε ℓ f（定義） -/
noncomputable def famO (l : ℝ) (f : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ := l * cos p.1 + ε * (l * f p)

/-- 摂動したプロファイル W_ε = cos χ + ε w（定義） -/
noncomputable def famW (w : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ := cos p.2 + ε * w p

/-- 補題（中）：G + κh の 1 階の偏微分 -/
theorem lin_first {G h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hG : DifferentiableAt ℝ G p) (hh : DifferentiableAt ℝ h p) (κ : ℝ) :
    pE (fun q => G q + κ * h q) p = pE G p + κ * pE h p ∧ pC (fun q => G q + κ * h q) p = pC G p + κ * pC h p := by
  obtain ⟨t, x⟩ := p
  have hd : DifferentiableAt ℝ (fun q => G q + κ * h q) (t, x) := hG.add (hh.const_mul κ)
  exact ⟨(line_pE hd).unique ((line_pE hG).add ((line_pE hh).const_mul κ)),
    (line_pC hd).unique ((line_pC hG).add ((line_pC hh).const_mul κ))⟩

/-- 補題（中）：G + κh の 2 階の偏微分。仮定：開集合の上で C² 級 -/
theorem lin_second (hU : IsOpen U) {G h : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ 2 G U) (hh : ContDiffOn ℝ 2 h U)
    {p : ℝ × ℝ} (hp : p ∈ U) (κ : ℝ) :
    pE (pE fun q => G q + κ * h q) p = pE (pE G) p + κ * pE (pE h) p ∧
    pE (pC fun q => G q + κ * h q) p = pE (pC G) p + κ * pE (pC h) p ∧
    pC (pC fun q => G q + κ * h q) p = pC (pC G) p + κ * pC (pC h) p := by
  have e1 : (pE fun q => G q + κ * h q) =ᶠ[𝓝 p] fun q => pE G q + κ * pE h q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (lin_first (diff_of_C2 hU hG hq) (diff_of_C2 hU hh hq) κ).1
  have e2 : (pC fun q => G q + κ * h q) =ᶠ[𝓝 p] fun q => pC G q + κ * pC h q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (lin_first (diff_of_C2 hU hG hq) (diff_of_C2 hU hh hq) κ).2
  have a := lin_first (diff_of_C1 hU (pE_C1 hU hG) hp) (diff_of_C1 hU (pE_C1 hU hh) hp) κ
  have b := lin_first (diff_of_C1 hU (pC_C1 hU hG) hp) (diff_of_C1 hU (pC_C1 hU hh) hp) κ
  exact ⟨(pE_congr e1).trans a.1, (pE_congr e2).trans b.1, (pC_congr e2).trans b.2⟩

/-- 補題（軽）：κh の 1 階の偏微分 -/
theorem const_first {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p) (κ : ℝ) :
    pE (fun q => κ * h q) p = κ * pE h p ∧ pC (fun q => κ * h q) p = κ * pC h p := by
  obtain ⟨t, x⟩ := p
  have hd : DifferentiableAt ℝ (fun q => κ * h q) (t, x) := hh.const_mul κ
  exact ⟨(line_pE hd).unique ((line_pE hh).const_mul κ), (line_pC hd).unique ((line_pC hh).const_mul κ)⟩

/-- 補題（中）：κh の 2 階の偏微分。仮定：開集合の上で C² 級 -/
theorem const_second (hU : IsOpen U) {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h U) {p : ℝ × ℝ} (hp : p ∈ U) (κ : ℝ) :
    pE (pE fun q => κ * h q) p = κ * pE (pE h) p ∧ pE (pC fun q => κ * h q) p = κ * pE (pC h) p ∧
    pC (pC fun q => κ * h q) p = κ * pC (pC h) p := by
  have e1 : (pE fun q => κ * h q) =ᶠ[𝓝 p] fun q => κ * pE h q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (const_first (diff_of_C2 hU hh hq) κ).1
  have e2 : (pC fun q => κ * h q) =ᶠ[𝓝 p] fun q => κ * pC h q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (const_first (diff_of_C2 hU hh hq) κ).2
  have a := const_first (diff_of_C1 hU (pE_C1 hU hh) hp) κ
  have b := const_first (diff_of_C1 hU (pC_C1 hU hh) hp) κ
  exact ⟨(pE_congr e1).trans a.1, (pE_congr e2).trans b.1, (pC_congr e2).trans b.2⟩

/-- 補題（中）：帽子 ℓ cos η と cos χ の偏微分 -/
theorem cap_partials (l η χ : ℝ) :
    (pE (fun q : ℝ × ℝ => l * cos q.1) (η, χ) = -(l * sin η) ∧ pC (fun q : ℝ × ℝ => l * cos q.1) (η, χ) = 0 ∧
      pE (pE fun q : ℝ × ℝ => l * cos q.1) (η, χ) = -(l * cos η) ∧
      pE (pC fun q : ℝ × ℝ => l * cos q.1) (η, χ) = 0 ∧ pC (pC fun q : ℝ × ℝ => l * cos q.1) (η, χ) = 0) ∧
    (pE (fun q : ℝ × ℝ => cos q.2) (η, χ) = 0 ∧ pC (fun q : ℝ × ℝ => cos q.2) (η, χ) = -sin χ ∧
      pE (pE fun q : ℝ × ℝ => cos q.2) (η, χ) = 0 ∧ pC (pC fun q : ℝ × ℝ => cos q.2) (η, χ) = -cos χ) := by
  have h1 : ∀ q : ℝ × ℝ, pE (fun q : ℝ × ℝ => l * cos q.1) q = -(l * sin q.1) ∧
      pC (fun q : ℝ × ℝ => l * cos q.1) q = 0 := fun q => by
    have k := partials_of_fst (fun t => l * cos t) (l * -sin q.1) q.1 q.2 ((Real.hasDerivAt_cos q.1).const_mul l)
    exact ⟨k.1.trans (by ring1), k.2⟩
  have h2 : ∀ q : ℝ × ℝ, pE (fun q : ℝ × ℝ => cos q.2) q = 0 ∧ pC (fun q : ℝ × ℝ => cos q.2) q = -sin q.2 := fun q =>
    partials_of_snd cos (-sin q.2) q.1 q.2 (Real.hasDerivAt_cos q.2)
  have a1 : (pE fun q : ℝ × ℝ => l * cos q.1) = fun q => -(l * sin q.1) := funext fun q => (h1 q).1
  have a2 : (pC fun q : ℝ × ℝ => l * cos q.1) = fun _ => 0 := funext fun q => (h1 q).2
  have b1 : (pE fun q : ℝ × ℝ => cos q.2) = fun _ => 0 := funext fun q => (h2 q).1
  have b2 : (pC fun q : ℝ × ℝ => cos q.2) = fun q => -sin q.2 := funext fun q => (h2 q).2
  refine ⟨⟨(h1 _).1, (h1 _).2, ?_, ?_, ?_⟩, (h2 _).1, (h2 _).2, ?_, ?_⟩
  · rw [a1]
    exact (partials_of_fst (fun t => -(l * sin t)) (-(l * cos η)) η χ ((Real.hasDerivAt_sin η).const_mul l).neg).1
  · rw [a2]
    exact pE_const 0 _
  · rw [a2]
    exact pC_const 0 _
  · rw [b1]
    exact pE_const 0 _
  · rw [b2]
    exact (partials_of_snd (fun t => -sin t) (-cos χ) η χ (Real.hasDerivAt_sin χ).neg).2

/-- 線形化した残差の微分の表（定義）：ℓ²·lin_ij/(ℓ cos η)² -/
noncomputable def dresT (l s c S C f fe fc fee fec fcc w we wc u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let D := fun x : ℝ => l ^ 2 * x * (l * c)⁻¹ ^ 2
  ![![D (lin00 s c S C f fe fc fee fec fcc w we wc), D (lin01 s c S C f fe fc fee fec fcc w we wc), 0, 0],
    ![D (lin01 s c S C f fe fc fee fec fcc w we wc), D (lin11 s c S C f fe fc fee fec fcc w we wc), 0, 0],
    ![0, 0, D (lin22 s c S C f fe fc fee fec fcc w we wc), 0],
    ![0, 0, 0, u ^ 2 * D (lin22 s c S C f fe fc fee fec fcc w we wc)]]

/-- 定理（重）：帽子のまわりの Einstein 方程式の線形化。残差の 16 成分の ε = 0 での微分。
    仮定：f, w は範囲で C² 級、ℓ ≠ 0、sin θ ≠ 0 -/
theorem eymRes_deriv (l : ℝ) (hl : l ≠ 0) {f w : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f capDom)
    (hw : ContDiffOn ℝ 2 w capDom) {η χ θ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ capDom) (hθ : sin θ ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun ε => eymRes l (famO l f ε) (famW w ε) (η, χ) θ i j)
      (dresT l (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) (sin θ) i j) 0 := by
  have hO := isOpen_capDom
  have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have hc : cos η ≠ 0 := (cos_pos_of_mem_Ioo ⟨hp.1.1, hp.1.2⟩).ne'
  have hx := sin_sq_add_cos_sq χ
  have he := sin_sq_add_cos_sq η
  have g1 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => l * cos q.1) capDom :=
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).contDiffOn
  have g2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => cos q.2) capDom := (Real.contDiff_cos.comp contDiff_snd).contDiffOn
  have lf : ContDiffOn ℝ 2 (fun q => l * f q) capDom := contDiffOn_const.mul hf
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, c6, c7, -, -⟩ := cap_partials l η χ
  -- ℓ f の偏微分
  obtain ⟨m1, m2⟩ := const_first (diff_of_C2 hO hf hp) l
  obtain ⟨m3, m4, m5⟩ := const_second hO hf hp l
  -- 摂動した配位の偏微分
  have V : ∀ ε : ℝ, l * cos η + ε * (l * f (η, χ)) ≠ 0 → eymRes l (famO l f ε) (famW w ε) (η, χ) θ i j
      = resT l (sin χ) (cos χ) (l * cos η + ε * (l * f (η, χ))) (-(l * sin η) + ε * (l * pE f (η, χ))) (0 + ε * (l * pC f (η, χ))) (-(l * cos η) + ε * (l * pE (pE f) (η, χ))) (0 + ε * (l * pE (pC f) (η, χ))) (0 + ε * (l * pC (pC f) (η, χ))) (cos χ + ε * (w (η, χ))) (0 + ε * (pE w (η, χ))) (-sin χ + ε * (pC w (η, χ))) (sin θ) i j := by
    intro ε hne
    have hC2 : ContDiffOn ℝ 2 (famO l f ε) capDom := g1.add (contDiffOn_const.mul lf)
    have k := eymRes_eq hO l (W := famW w ε) hC2 hp hS hθ hne i j
    obtain ⟨n1, n2⟩ := lin_first (diff_of_C2 hO g1 hp) (diff_of_C2 hO lf hp) ε
    obtain ⟨n3, n4, n5⟩ := lin_second hO g1 lf hp ε
    obtain ⟨n6, n7⟩ := lin_first (diff_of_C2 hO g2 hp) (diff_of_C2 hO hw hp) ε
    rw [c1, m1] at n1
    rw [c2, m2] at n2
    rw [c3, m3] at n3
    rw [c4, m4] at n4
    rw [c5, m5] at n5
    rw [c6] at n6
    rw [c7] at n7
    have n1' : pE (famO l f ε) (η, χ) = _ := n1
    have n2' : pC (famO l f ε) (η, χ) = _ := n2
    have n3' : pE (pE (famO l f ε)) (η, χ) = _ := n3
    have n4' : pE (pC (famO l f ε)) (η, χ) = _ := n4
    have n5' : pC (pC (famO l f ε)) (η, χ) = _ := n5
    have n6' : pE (famW w ε) (η, χ) = _ := n6
    have n7' : pC (famW w ε) (η, χ) = _ := n7
    rw [k, n1', n2', n3', n4', n5', n6', n7']
    rfl
  have hlc : l * cos η + 0 * (l * f (η, χ)) ≠ 0 := by
    rw [zero_mul, add_zero]
    exact mul_ne_zero hl hc
  have dO : HasDerivAt (fun ε : ℝ => l * cos η + ε * (l * f (η, χ))) (l * f (η, χ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (l * f (η, χ))).const_add (l * cos η)
  have hev : (fun ε => eymRes l (famO l f ε) (famW w ε) (η, χ) θ i j) =ᶠ[𝓝 0] fun ε => resT l (sin χ) (cos χ)
      (l * cos η + ε * (l * f (η, χ))) (-(l * sin η) + ε * (l * pE f (η, χ))) (0 + ε * (l * pC f (η, χ))) (-(l * cos η) + ε * (l * pE (pE f) (η, χ))) (0 + ε * (l * pE (pC f) (η, χ))) (0 + ε * (l * pC (pC f) (η, χ))) (cos χ + ε * (w (η, χ))) (0 + ε * (pE w (η, χ))) (-sin χ + ε * (pC w (η, χ))) (sin θ) i j := by
    filter_upwards [dO.continuousAt.eventually_ne hlc] with ε hε
    exact V ε hε
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have at0 : ∀ a b : ℝ, a + 0 * b = a := fun a b => by ring1
  have mk : ∀ {P : ℝ → ℝ} {L : ℝ}, P 0 = 0 → HasDerivAt P (l ^ 2 * L) 0 →
      HasDerivAt (fun ε => P ε * (l * cos η + ε * (l * f (η, χ)))⁻¹ ^ 2) (l ^ 2 * L * (l * cos η)⁻¹ ^ 2) 0 := by
    intro P L h0 hP
    have k := deriv_over_sq h0 hP dO hlc
    refine k.congr_deriv ?_
    try beta_reduce
    rw [at0]
  have n00 := numer00 l (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) hS hx he
  have n01 := numer01 l (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) hS hx he
  have n11 := numer11 l (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) hS hx he
  have n22 := numer22 l (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) hS hx he
  have p00 : num00 l (sin χ) (cos χ) (l * cos η + (0 : ℝ) * (l * f (η, χ))) (-(l * sin η) + (0 : ℝ) * (l * pE f (η, χ))) (0 + (0 : ℝ) * (l * pC f (η, χ))) (-(l * cos η) + (0 : ℝ) * (l * pE (pE f) (η, χ))) (0 + (0 : ℝ) * (l * pE (pC f) (η, χ))) (0 + (0 : ℝ) * (l * pC (pC f) (η, χ))) (cos χ + (0 : ℝ) * (w (η, χ))) (0 + (0 : ℝ) * (pE w (η, χ))) (-sin χ + (0 : ℝ) * (pC w (η, χ))) = 0 := by
    simp only [at0]
    exact n00.1
  have p01 : num01 l (sin χ) (cos χ) (l * cos η + (0 : ℝ) * (l * f (η, χ))) (-(l * sin η) + (0 : ℝ) * (l * pE f (η, χ))) (0 + (0 : ℝ) * (l * pC f (η, χ))) (-(l * cos η) + (0 : ℝ) * (l * pE (pE f) (η, χ))) (0 + (0 : ℝ) * (l * pE (pC f) (η, χ))) (0 + (0 : ℝ) * (l * pC (pC f) (η, χ))) (cos χ + (0 : ℝ) * (w (η, χ))) (0 + (0 : ℝ) * (pE w (η, χ))) (-sin χ + (0 : ℝ) * (pC w (η, χ))) = 0 := by
    simp only [at0]
    exact n01.1
  have p11 : num11 l (sin χ) (cos χ) (l * cos η + (0 : ℝ) * (l * f (η, χ))) (-(l * sin η) + (0 : ℝ) * (l * pE f (η, χ))) (0 + (0 : ℝ) * (l * pC f (η, χ))) (-(l * cos η) + (0 : ℝ) * (l * pE (pE f) (η, χ))) (0 + (0 : ℝ) * (l * pE (pC f) (η, χ))) (0 + (0 : ℝ) * (l * pC (pC f) (η, χ))) (cos χ + (0 : ℝ) * (w (η, χ))) (0 + (0 : ℝ) * (pE w (η, χ))) (-sin χ + (0 : ℝ) * (pC w (η, χ))) = 0 := by
    simp only [at0]
    exact n11.1
  have p22 : num22 l (sin χ) (cos χ) (l * cos η + (0 : ℝ) * (l * f (η, χ))) (-(l * sin η) + (0 : ℝ) * (l * pE f (η, χ))) (0 + (0 : ℝ) * (l * pC f (η, χ))) (-(l * cos η) + (0 : ℝ) * (l * pE (pE f) (η, χ))) (0 + (0 : ℝ) * (l * pE (pC f) (η, χ))) (0 + (0 : ℝ) * (l * pC (pC f) (η, χ))) (cos χ + (0 : ℝ) * (w (η, χ))) (0 + (0 : ℝ) * (pE w (η, χ))) (-sin χ + (0 : ℝ) * (pC w (η, χ))) = 0 := by
    simp only [at0]
    exact n22.1
  have q00 := mk (P := fun ε => num00 l (sin χ) (cos χ) (l * cos η + ε * (l * f (η, χ))) (-(l * sin η) + ε * (l * pE f (η, χ))) (0 + ε * (l * pC f (η, χ))) (-(l * cos η) + ε * (l * pE (pE f) (η, χ))) (0 + ε * (l * pE (pC f) (η, χ))) (0 + ε * (l * pC (pC f) (η, χ))) (cos χ + ε * (w (η, χ))) (0 + ε * (pE w (η, χ))) (-sin χ + ε * (pC w (η, χ)))) p00 n00.2
  have q01 := mk (P := fun ε => num01 l (sin χ) (cos χ) (l * cos η + ε * (l * f (η, χ))) (-(l * sin η) + ε * (l * pE f (η, χ))) (0 + ε * (l * pC f (η, χ))) (-(l * cos η) + ε * (l * pE (pE f) (η, χ))) (0 + ε * (l * pE (pC f) (η, χ))) (0 + ε * (l * pC (pC f) (η, χ))) (cos χ + ε * (w (η, χ))) (0 + ε * (pE w (η, χ))) (-sin χ + ε * (pC w (η, χ)))) p01 n01.2
  have q11 := mk (P := fun ε => num11 l (sin χ) (cos χ) (l * cos η + ε * (l * f (η, χ))) (-(l * sin η) + ε * (l * pE f (η, χ))) (0 + ε * (l * pC f (η, χ))) (-(l * cos η) + ε * (l * pE (pE f) (η, χ))) (0 + ε * (l * pE (pC f) (η, χ))) (0 + ε * (l * pC (pC f) (η, χ))) (cos χ + ε * (w (η, χ))) (0 + ε * (pE w (η, χ))) (-sin χ + ε * (pC w (η, χ)))) p11 n11.2
  have q22 := mk (P := fun ε => num22 l (sin χ) (cos χ) (l * cos η + ε * (l * f (η, χ))) (-(l * sin η) + ε * (l * pE f (η, χ))) (0 + ε * (l * pC f (η, χ))) (-(l * cos η) + ε * (l * pE (pE f) (η, χ))) (0 + ε * (l * pE (pC f) (η, χ))) (0 + ε * (l * pC (pC f) (η, χ))) (cos χ + ε * (w (η, χ))) (0 + ε * (pE w (η, χ))) (-sin χ + ε * (pC w (η, χ)))) p22 n22.2
  have zz := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  fin_cases i <;> fin_cases j
  · exact q00
  · exact q01
  · exact zz
  · exact zz
  · exact q01
  · exact q11
  · exact zz
  · exact zz
  · exact zz
  · exact zz
  · exact q22
  · exact zz
  · exact zz
  · exact zz
  · exact zz
  · exact q22.const_mul (sin θ ^ 2)

/-- 定理（中）：W の方程式の線形化 w_ηη − w_χχ − (1 − 3cos²χ) w/sin²χ。仮定：w は範囲で C² 級 -/
theorem wRes_deriv {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w capDom) {η χ : ℝ} (hp : ((η, χ) : ℝ × ℝ) ∈ capDom) :
    HasDerivAt (fun ε => wRes (famW w ε) (η, χ))
      (pE (pE w) (η, χ) - pC (pC w) (η, χ) - (1 - 3 * cos χ ^ 2) * (sin χ)⁻¹ ^ 2 * w (η, χ)) 0 := by
  have hO := isOpen_capDom
  have g2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => cos q.2) capDom := (Real.contDiff_cos.comp contDiff_snd).contDiffOn
  obtain ⟨-, -, -, c8, c9⟩ := cap_partials 1 η χ
  have V : (fun ε => wRes (famW w ε) (η, χ)) = fun ε => (0 + ε * pE (pE w) (η, χ)) - (-cos χ + ε * pC (pC w) (η, χ))
      - (cos χ + ε * w (η, χ)) * (1 - (cos χ + ε * w (η, χ)) * (cos χ + ε * w (η, χ))) * (sin χ)⁻¹ ^ 2 := by
    funext ε
    obtain ⟨n3, -, n5⟩ := lin_second hO g2 hw hp ε
    rw [c8] at n3
    rw [c9] at n5
    have n3' : pE (pE (famW w ε)) (η, χ) = _ := n3
    have n5' : pC (pC (famW w ε)) (η, χ) = _ := n5
    unfold wRes
    rw [n3', n5']
    rfl
  rw [V]
  have at1 : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have dW := at1 (cos χ) (w (η, χ))
  refine (((at1 0 _).sub (at1 (-cos χ) _)).sub ((dW.mul ((dW.mul dW).const_sub 1)).mul_const ((sin χ)⁻¹ ^ 2))).congr_deriv ?_
  try beta_reduce
  ring1

/-! ### 摂動はすべてゲージ -/

/-- 線形化した Einstein–Yang–Mills の方程式の解（定義）：範囲の各点と sin θ ≠ 0 で、
    Einstein の残差の 16 成分と W の方程式の残差の、ε = 0 での微分が 0 -/
def IsLinearSolution (l : ℝ) (f w : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ capDom, (∀ θ : ℝ, sin θ ≠ 0 → ∀ i j,
      HasDerivAt (fun ε => eymRes l (famO l f ε) (famW w ε) p θ i j) 0 0) ∧
    HasDerivAt (fun ε => wRes (famW w ε) p) 0 0

/-- 定理（重）：線形化した方程式から (T)、(M)、(E)。仮定：ℓ ≠ 0、f, w は範囲で C² 級 -/
theorem equations_of_linear (l : ℝ) (hl : l ≠ 0) {f w : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f capDom)
    (hw : ContDiffOn ℝ 2 w capDom) (h : IsLinearSolution l f w) :
    ∀ p ∈ capDom, EqT f p ∧ EqM f w p ∧ EqE f w p := by
  rintro ⟨η, χ⟩ hp
  have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have hc : cos η ≠ 0 := (cos_pos_of_mem_Ioo ⟨hp.1.1, hp.1.2⟩).ne'
  have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hS
  have hθ : sin (π / 2) ≠ 0 := by
    rw [sin_pi_div_two]
    exact one_ne_zero
  have hD : l ^ 2 * (l * cos η)⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hl hc)))
  have can : ∀ x : ℝ, l ^ 2 * x * (l * cos η)⁻¹ ^ 2 = 0 → x = 0 := by
    intro x hx
    have e : l ^ 2 * (l * cos η)⁻¹ ^ 2 * x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp e).resolve_left hD
  have u := fun i j => (eymRes_deriv l hl hf hw hp hθ i j).unique ((h (η, χ) hp).1 (π / 2) hθ i j)
  have l00 : lin00 (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) = 0 := can _ (u 0 0)
  have l01 : lin01 (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) = 0 := can _ (u 0 1)
  have l11 : lin11 (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) = 0 := can _ (u 1 1)
  have l22 : lin22 (sin η) (cos η) (sin χ) (cos χ) (f (η, χ)) (pE f (η, χ)) (pC f (η, χ)) (pE (pE f) (η, χ)) (pE (pC f) (η, χ)) (pC (pC f) (η, χ)) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) = 0 := can _ (u 2 2)
  unfold lin00 at l00
  unfold lin01 at l01
  unfold lin11 at l11
  unfold lin22 at l22
  have eT : sin χ * (pE (pE f) (η, χ) - pC (pC f) (η, χ) + f (η, χ)) - 2 * cos χ * pC f (η, χ) = 0 := by
    have e : (6 * cos η) * (sin χ * (pE (pE f) (η, χ) - pC (pC f) (η, χ) + f (η, χ)) - 2 * cos χ * pC f (η, χ)) = 0 := by
      linear_combination (sin χ) * l00 - (sin χ) * l11 - (2 * (sin χ)⁻¹) * l22 + (-4*(-cos χ*sin χ*cos η*(pC f (η, χ))*(sin χ)⁻¹ - 3*cos χ*cos η*(pC f (η, χ)) + 2*cos χ*(sin χ)⁻¹*(w (η, χ)) - sin χ*cos η*(pC (pC f) (η, χ)) + sin χ*cos η*(pE (pE f) (η, χ)) + sin χ*(pE f (η, χ))*sin η)) * hi
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) hc)
  refine ⟨eT, ?_, ?_⟩
  · show 2 * cos χ * w (η, χ) + sin χ ^ 2 * (cos η * f (η, χ) - sin η * pE f (η, χ))
      - sin χ * cos χ * (cos η * pC f (η, χ)) = 0
    linear_combination (sin χ ^ 2 / 4) * l00 - (sin χ ^ 2 / 4) * l11 - (sin χ * cos η / 2) * eT + (-2*cos χ*(-sin χ*cos η*(pC f (η, χ)) + sin χ*(sin χ)⁻¹*(w (η, χ)) + (w (η, χ)))) * hi
  · show pE w (η, χ) = sin χ / 2 * (cos η * pE (pC f) (η, χ) + 2 * sin η * pC f (η, χ))
    linear_combination (sin χ / 4) * l01 + (-(pE w (η, χ))) * hi

/-- ゲージの方向の摂動の f（定義）：aξ₀ + bξ₁ + gξ₂ が帽子 ℓ cos η を動かす方向を ℓ で割ったもの -/
noncomputable def modeF (a b g : ℝ) : ℝ × ℝ → ℝ :=
  fun p => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1))

/-- ゲージの方向の摂動の w（定義） -/
noncomputable def modeW (b g : ℝ) : ℝ × ℝ → ℝ := fun p => -b * (cos p.1 * (sin p.2 * sin p.2)) + g * (sin p.1 * (sin p.2 * sin p.2))

/-- 計算（中）：`modeF`・`modeW` は、生成子 aξ₀ + bξ₁ + gξ₂ の帽子への作用 δΩ/ℓ、δW -/
theorem mode_is_gauge (l a b g η χ : ℝ) :
    l * modeF a b g (η, χ) = deltaOmega (spanA a b g η χ) (spanB b g η χ)
        (b * (cos η * cos χ) + g * -(sin η * cos χ)) (-(l * sin η)) 0 (l * cos η) ∧
    modeW b g (η, χ) = deltaW (spanA a b g η χ) (spanB b g η χ) 0 (-sin χ) := by
  constructor
  · show l * (-a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η)))
      = (a + b * (sin η * cos χ) + g * (cos η * cos χ)) * -(l * sin η)
        + (b * (cos η * sin χ) + g * -(sin η * sin χ)) * 0
        + (b * (cos η * cos χ) + g * -(sin η * cos χ)) * (l * cos η)
    ring1
  · show -b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ))
      = (a + b * (sin η * cos χ) + g * (cos η * cos χ)) * 0
        + (b * (cos η * sin χ) + g * -(sin η * sin χ)) * -sin χ
    ring1

/-- 計算（重）：`modeF`・`modeW` は滑らかで、その偏微分 -/
theorem mode_partials (a b g : ℝ) :
    ContDiff ℝ 2 (modeF a b g) ∧ ContDiff ℝ 2 (modeW b g) ∧
    ∀ η χ : ℝ, (pE (modeF a b g) (η, χ) = -a * cos η - b * (cos χ * (4 * (sin η * cos η))) - g * (cos χ * (2 * (cos η * cos η - sin η * sin η))) ∧ pC (modeF a b g) (η, χ) = -(b * (sin χ * (cos η * cos η - sin η * sin η))) + g * (sin χ * (2 * sin η * cos η)) ∧
      pE (pE (modeF a b g)) (η, χ) = a * sin η - b * (cos χ * (4 * (cos η * cos η - sin η * sin η))) + g * (cos χ * (8 * (sin η * cos η))) ∧ pE (pC (modeF a b g)) (η, χ) = b * (sin χ * (4 * (sin η * cos η))) + g * (sin χ * (2 * (cos η * cos η - sin η * sin η))) ∧
      pC (pC (modeF a b g)) (η, χ) = -(b * (cos χ * (cos η * cos η - sin η * sin η))) + g * (cos χ * (2 * sin η * cos η))) ∧
      (pE (modeW b g) (η, χ) = b * (sin η * (sin χ * sin χ)) + g * (cos η * (sin χ * sin χ)) ∧ pC (modeW b g) (η, χ) = -b * (cos η * (2 * (sin χ * cos χ))) + g * (sin η * (2 * (sin χ * cos χ))) ∧
      pE (pE (modeW b g)) (η, χ) = b * (cos η * (sin χ * sin χ)) - g * (sin η * (sin χ * sin χ)) ∧ pC (pC (modeW b g)) (η, χ) = -b * (cos η * (2 * (cos χ * cos χ - sin χ * sin χ))) + g * (sin η * (2 * (cos χ * cos χ - sin χ * sin χ)))) := by
  have s1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have c1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have s2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => sin p.2) := Real.contDiff_sin.comp contDiff_snd
  have c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => cos p.2) := Real.contDiff_cos.comp contDiff_snd
  have k := fun c : ℝ => (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ × ℝ => c))
  have cF : ContDiff ℝ 2 (fun p : ℝ × ℝ => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1))) := ((((k (-a)).mul s1).add ((k (b)).mul (c2.mul ((c1.mul c1).sub (s1.mul s1))))).sub ((k (g)).mul (c2.mul (((k (2)).mul s1).mul c1))))
  have cFE : ContDiff ℝ 2 (fun p : ℝ × ℝ => -a * cos p.1 - b * (cos p.2 * (4 * (sin p.1 * cos p.1))) - g * (cos p.2 * (2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)))) := ((((k (-a)).mul c1).sub ((k (b)).mul (c2.mul ((k (4)).mul (s1.mul c1))))).sub ((k (g)).mul (c2.mul ((k (2)).mul ((c1.mul c1).sub (s1.mul s1))))))
  have cFC : ContDiff ℝ 2 (fun p : ℝ × ℝ => -(b * (sin p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) + g * (sin p.2 * (2 * sin p.1 * cos p.1))) := ((((k (b)).mul (s2.mul ((c1.mul c1).sub (s1.mul s1))))).neg.add ((k (g)).mul (s2.mul (((k (2)).mul s1).mul c1))))
  have cW : ContDiff ℝ 2 (fun p : ℝ × ℝ => -b * (cos p.1 * (sin p.2 * sin p.2)) + g * (sin p.1 * (sin p.2 * sin p.2))) := (((k (-b)).mul (c1.mul (s2.mul s2))).add ((k (g)).mul (s1.mul (s2.mul s2))))
  have cWE : ContDiff ℝ 2 (fun p : ℝ × ℝ => b * (sin p.1 * (sin p.2 * sin p.2)) + g * (cos p.1 * (sin p.2 * sin p.2))) := (((k (b)).mul (s1.mul (s2.mul s2))).add ((k (g)).mul (c1.mul (s2.mul s2))))
  have cWC : ContDiff ℝ 2 (fun p : ℝ × ℝ => -b * (cos p.1 * (2 * (sin p.2 * cos p.2))) + g * (sin p.1 * (2 * (sin p.2 * cos p.2)))) := (((k (-b)).mul (c1.mul ((k (2)).mul (s2.mul c2)))).add ((k (g)).mul (s1.mul ((k (2)).mul (s2.mul c2)))))
  have hFE : (pE (fun p : ℝ × ℝ => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1)))) = fun p : ℝ × ℝ => -a * cos p.1 - b * (cos p.2 * (4 * (sin p.1 * cos p.1))) - g * (cos p.2 * (2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have m := fun c : ℝ => hasDerivAt_const t c
    refine (line_pE (cF.differentiable (by norm_num) (t, x))).unique (((((m (-a)).mul hs).add ((m (b)).mul ((m (cos x)).mul ((hc.mul hc).sub (hs.mul hs))))).sub ((m (g)).mul ((m (cos x)).mul (((m (2)).mul hs).mul hc)))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hFC : (pC (fun p : ℝ × ℝ => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1)))) = fun p : ℝ × ℝ => -(b * (sin p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) + g * (sin p.2 * (2 * sin p.1 * cos p.1)) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin x
    have hc := Real.hasDerivAt_cos x
    have m := fun c : ℝ => hasDerivAt_const x c
    refine (line_pC (cF.differentiable (by norm_num) (t, x))).unique ((((m (-a * sin t)).add ((m (b)).mul (hc.mul (m (cos t * cos t - sin t * sin t))))).sub ((m (g)).mul (hc.mul (m (2 * sin t * cos t))))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hFEE : (pE (fun p : ℝ × ℝ => -a * cos p.1 - b * (cos p.2 * (4 * (sin p.1 * cos p.1))) - g * (cos p.2 * (2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))))) = fun p : ℝ × ℝ => a * sin p.1 - b * (cos p.2 * (4 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) + g * (cos p.2 * (8 * (sin p.1 * cos p.1))) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have m := fun c : ℝ => hasDerivAt_const t c
    refine (line_pE (cFE.differentiable (by norm_num) (t, x))).unique (((((m (-a)).mul hc).sub ((m (b)).mul ((m (cos x)).mul ((m (4)).mul (hs.mul hc))))).sub ((m (g)).mul ((m (cos x)).mul ((m (2)).mul ((hc.mul hc).sub (hs.mul hs)))))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hFEC : (pE (fun p : ℝ × ℝ => -(b * (sin p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) + g * (sin p.2 * (2 * sin p.1 * cos p.1)))) = fun p : ℝ × ℝ => b * (sin p.2 * (4 * (sin p.1 * cos p.1))) + g * (sin p.2 * (2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have m := fun c : ℝ => hasDerivAt_const t c
    refine (line_pE (cFC.differentiable (by norm_num) (t, x))).unique (((((m (b)).mul ((m (sin x)).mul ((hc.mul hc).sub (hs.mul hs))))).neg.add ((m (g)).mul ((m (sin x)).mul (((m (2)).mul hs).mul hc)))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hFCC : (pC (fun p : ℝ × ℝ => -(b * (sin p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) + g * (sin p.2 * (2 * sin p.1 * cos p.1)))) = fun p : ℝ × ℝ => -(b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1))) + g * (cos p.2 * (2 * sin p.1 * cos p.1)) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin x
    have hc := Real.hasDerivAt_cos x
    have m := fun c : ℝ => hasDerivAt_const x c
    refine (line_pC (cFC.differentiable (by norm_num) (t, x))).unique (((((m (b)).mul (hs.mul (m (cos t * cos t - sin t * sin t))))).neg.add ((m (g)).mul (hs.mul (m (2 * sin t * cos t))))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hWE : (pE (fun p : ℝ × ℝ => -b * (cos p.1 * (sin p.2 * sin p.2)) + g * (sin p.1 * (sin p.2 * sin p.2)))) = fun p : ℝ × ℝ => b * (sin p.1 * (sin p.2 * sin p.2)) + g * (cos p.1 * (sin p.2 * sin p.2)) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have m := fun c : ℝ => hasDerivAt_const t c
    refine (line_pE (cW.differentiable (by norm_num) (t, x))).unique ((((m (-b)).mul (hc.mul (m (sin x * sin x)))).add ((m (g)).mul (hs.mul (m (sin x * sin x))))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hWC : (pC (fun p : ℝ × ℝ => -b * (cos p.1 * (sin p.2 * sin p.2)) + g * (sin p.1 * (sin p.2 * sin p.2)))) = fun p : ℝ × ℝ => -b * (cos p.1 * (2 * (sin p.2 * cos p.2))) + g * (sin p.1 * (2 * (sin p.2 * cos p.2))) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin x
    have hc := Real.hasDerivAt_cos x
    have m := fun c : ℝ => hasDerivAt_const x c
    refine (line_pC (cW.differentiable (by norm_num) (t, x))).unique ((((m (-b)).mul ((m (cos t)).mul (hs.mul hs))).add ((m (g)).mul ((m (sin t)).mul (hs.mul hs)))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hWEE : (pE (fun p : ℝ × ℝ => b * (sin p.1 * (sin p.2 * sin p.2)) + g * (cos p.1 * (sin p.2 * sin p.2)))) = fun p : ℝ × ℝ => b * (cos p.1 * (sin p.2 * sin p.2)) - g * (sin p.1 * (sin p.2 * sin p.2)) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have m := fun c : ℝ => hasDerivAt_const t c
    refine (line_pE (cWE.differentiable (by norm_num) (t, x))).unique ((((m (b)).mul (hs.mul (m (sin x * sin x)))).add ((m (g)).mul (hc.mul (m (sin x * sin x))))).congr_deriv ?_)
    try beta_reduce
    ring1
  have hWCC : (pC (fun p : ℝ × ℝ => -b * (cos p.1 * (2 * (sin p.2 * cos p.2))) + g * (sin p.1 * (2 * (sin p.2 * cos p.2))))) = fun p : ℝ × ℝ => -b * (cos p.1 * (2 * (cos p.2 * cos p.2 - sin p.2 * sin p.2))) + g * (sin p.1 * (2 * (cos p.2 * cos p.2 - sin p.2 * sin p.2))) := by
    funext q
    obtain ⟨t, x⟩ := q
    have hs := Real.hasDerivAt_sin x
    have hc := Real.hasDerivAt_cos x
    have m := fun c : ℝ => hasDerivAt_const x c
    refine (line_pC (cWC.differentiable (by norm_num) (t, x))).unique ((((m (-b)).mul ((m (cos t)).mul ((m (2)).mul (hs.mul hc)))).add ((m (g)).mul ((m (sin t)).mul ((m (2)).mul (hs.mul hc))))).congr_deriv ?_)
    try beta_reduce
    ring1
  refine ⟨cF, cW, fun η χ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact congrFun hFE (η, χ)
  · exact congrFun hFC (η, χ)
  · show pE (pE (fun p : ℝ × ℝ => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1)))) (η, χ) = _
    rw [hFE]
    exact congrFun hFEE (η, χ)
  · show pE (pC (fun p : ℝ × ℝ => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1)))) (η, χ) = _
    rw [hFC]
    exact congrFun hFEC (η, χ)
  · show pC (pC (fun p : ℝ × ℝ => -a * sin p.1 + b * (cos p.2 * (cos p.1 * cos p.1 - sin p.1 * sin p.1)) - g * (cos p.2 * (2 * sin p.1 * cos p.1)))) (η, χ) = _
    rw [hFC]
    exact congrFun hFCC (η, χ)
  · exact congrFun hWE (η, χ)
  · exact congrFun hWC (η, χ)
  · show pE (pE (fun p : ℝ × ℝ => -b * (cos p.1 * (sin p.2 * sin p.2)) + g * (sin p.1 * (sin p.2 * sin p.2)))) (η, χ) = _
    rw [hWE]
    exact congrFun hWEE (η, χ)
  · show pC (pC (fun p : ℝ × ℝ => -b * (cos p.1 * (sin p.2 * sin p.2)) + g * (sin p.1 * (sin p.2 * sin p.2)))) (η, χ) = _
    rw [hWC]
    exact congrFun hWCC (η, χ)

/-- 補題（軽）：近くで等しい関数の 2 階の偏微分 -/
theorem second_of_eventually {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] h) :
    pE (pE f) p = pE (pE h) p ∧ pE (pC f) p = pE (pC h) p ∧ pC (pC f) p = pC (pC h) p := by
  have e1 : pE f =ᶠ[𝓝 p] pE h := e.eventuallyEq_nhds.mono fun _ hq => pE_congr hq
  have e2 : pC f =ᶠ[𝓝 p] pC h := e.eventuallyEq_nhds.mono fun _ hq => pC_congr hq
  exact ⟨pE_congr e1, pE_congr e2, pC_congr e2⟩

/-- X.11 の剛性（定理・重）：線形化した方程式の C² 級の解 ⇔ ゲージの方向 aξ₀ + bξ₁ + gξ₂。
    極や |η| → π/2 での条件は仮定しない。仮定：ℓ ≠ 0、f, w は範囲で C² 級 -/
theorem cap_linear_rigidity (l : ℝ) (hl : l ≠ 0) {f w : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f capDom)
    (hw : ContDiffOn ℝ 2 w capDom) : IsLinearSolution l f w ↔
      ∃ a b g : ℝ, ∀ p ∈ capDom, f p = modeF a b g p ∧ w p = modeW b g p := by
  constructor
  · intro h
    have k := equations_of_linear l hl hf hw h
    obtain ⟨a, b, g, hs⟩ := classification hf hw (fun p hp => (k p hp).1) (fun p hp => (k p hp).2.1)
      (fun p hp => (k p hp).2.2)
    refine ⟨a, b, g, ?_⟩
    rintro ⟨η, χ⟩ hp
    obtain ⟨h1, h2⟩ := hs η χ hp.1.1 hp.1.2 hp.2.1 hp.2.2
    constructor
    · rw [h1]
      show _ = -a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η))
      ring1
    · rw [h2]
      show _ = -b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ))
      ring1
  · rintro ⟨a, b, g, h⟩
    rintro ⟨η, χ⟩ hp
    have hO := isOpen_capDom
    have ef : f =ᶠ[𝓝 (η, χ)] modeF a b g := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact (h q hq).1
    have ew : w =ᶠ[𝓝 (η, χ)] modeW b g := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact (h q hq).2
    obtain ⟨⟨m1, m2, m3, m4, m5⟩, m6, m7, m8, m9⟩ := (mode_partials a b g).2.2 η χ
    obtain ⟨f3, f4, f5⟩ := second_of_eventually ef
    obtain ⟨w3, -, w5⟩ := second_of_eventually ew
    have v0 : f (η, χ) = -a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η)) := (h (η, χ) hp).1
    have v1 := (pE_congr ef).trans m1
    have v2 := (pC_congr ef).trans m2
    have v3 := f3.trans m3
    have v4 := f4.trans m4
    have v5 := f5.trans m5
    have v6 : w (η, χ) = -b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ)) := (h (η, χ) hp).2
    have v7 := (pE_congr ew).trans m6
    have v8 := (pC_congr ew).trans m7
    have v9 := w3.trans m8
    have v10 := w5.trans m9
    have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
    have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hS
    have hx := sin_sq_add_cos_sq χ
    have he := sin_sq_add_cos_sq η
    constructor
    · intro θ hθ i j
      refine (eymRes_deriv l hl hf hw hp hθ i j).congr_deriv ?_
      rw [v0, v1, v2, v3, v4, v5, v6, v7, v8]
      have l00 : lin00 (sin η) (cos η) (sin χ) (cos χ) (-a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η))) (-a * cos η - b * (cos χ * (4 * (sin η * cos η))) - g * (cos χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (sin χ * (cos η * cos η - sin η * sin η))) + g * (sin χ * (2 * sin η * cos η))) (a * sin η - b * (cos χ * (4 * (cos η * cos η - sin η * sin η))) + g * (cos χ * (8 * (sin η * cos η)))) (b * (sin χ * (4 * (sin η * cos η))) + g * (sin χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (cos χ * (cos η * cos η - sin η * sin η))) + g * (cos χ * (2 * sin η * cos η))) (-b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ))) (b * (sin η * (sin χ * sin χ)) + g * (cos η * (sin χ * sin χ))) (-b * (cos η * (2 * (sin χ * cos χ))) + g * (sin η * (2 * (sin χ * cos χ)))) = 0 := by
        unfold lin00
        linear_combination (-4*cos χ*(sin χ*b*cos η*(sin χ)⁻¹ - sin χ*g*(sin χ)⁻¹*sin η - b*cos η ^ 3 + b*cos η*sin η ^ 2 + 3*b*cos η + 2*cos η ^ 2*g*sin η - 3*g*sin η)) * hi + (-12*cos χ*(-b*cos η + g*sin η)) * he
      have l01 : lin01 (sin η) (cos η) (sin χ) (cos χ) (-a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η))) (-a * cos η - b * (cos χ * (4 * (sin η * cos η))) - g * (cos χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (sin χ * (cos η * cos η - sin η * sin η))) + g * (sin χ * (2 * sin η * cos η))) (a * sin η - b * (cos χ * (4 * (cos η * cos η - sin η * sin η))) + g * (cos χ * (8 * (sin η * cos η)))) (b * (sin χ * (4 * (sin η * cos η))) + g * (sin χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (cos χ * (cos η * cos η - sin η * sin η))) + g * (cos χ * (2 * sin η * cos η))) (-b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ))) (b * (sin η * (sin χ * sin χ)) + g * (cos η * (sin χ * sin χ))) (-b * (cos η * (2 * (sin χ * cos χ))) + g * (sin η * (2 * (sin χ * cos χ)))) = 0 := by
        unfold lin01
        linear_combination (4*sin χ*(b*sin η + cos η*g)) * hi + (-4*sin χ*(b*sin η + cos η*g)) * he
      have l11 : lin11 (sin η) (cos η) (sin χ) (cos χ) (-a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η))) (-a * cos η - b * (cos χ * (4 * (sin η * cos η))) - g * (cos χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (sin χ * (cos η * cos η - sin η * sin η))) + g * (sin χ * (2 * sin η * cos η))) (a * sin η - b * (cos χ * (4 * (cos η * cos η - sin η * sin η))) + g * (cos χ * (8 * (sin η * cos η)))) (b * (sin χ * (4 * (sin η * cos η))) + g * (sin χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (cos χ * (cos η * cos η - sin η * sin η))) + g * (cos χ * (2 * sin η * cos η))) (-b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ))) (b * (sin η * (sin χ * sin χ)) + g * (cos η * (sin χ * sin χ))) (-b * (cos η * (2 * (sin χ * cos χ))) + g * (sin η * (2 * (sin χ * cos χ)))) = 0 := by
        unfold lin11
        linear_combination (4*cos χ*(sin χ*b*cos η*(sin χ)⁻¹ - sin χ*g*(sin χ)⁻¹*sin η - b*cos η ^ 3 + b*cos η*sin η ^ 2 - b*cos η + 2*cos η ^ 2*g*sin η + g*sin η)) * hi + (-4*cos χ*(-b*cos η + g*sin η)) * he
      have l22 : lin22 (sin η) (cos η) (sin χ) (cos χ) (-a * sin η + b * (cos χ * (cos η * cos η - sin η * sin η)) - g * (cos χ * (2 * sin η * cos η))) (-a * cos η - b * (cos χ * (4 * (sin η * cos η))) - g * (cos χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (sin χ * (cos η * cos η - sin η * sin η))) + g * (sin χ * (2 * sin η * cos η))) (a * sin η - b * (cos χ * (4 * (cos η * cos η - sin η * sin η))) + g * (cos χ * (8 * (sin η * cos η)))) (b * (sin χ * (4 * (sin η * cos η))) + g * (sin χ * (2 * (cos η * cos η - sin η * sin η)))) (-(b * (cos χ * (cos η * cos η - sin η * sin η))) + g * (cos χ * (2 * sin η * cos η))) (-b * (cos η * (sin χ * sin χ)) + g * (sin η * (sin χ * sin χ))) (b * (sin η * (sin χ * sin χ)) + g * (cos η * (sin χ * sin χ))) (-b * (cos η * (2 * (sin χ * cos χ))) + g * (sin η * (2 * (sin χ * cos χ)))) = 0 := by
        unfold lin22
        linear_combination (2*cos χ*sin χ ^ 2*cos η*(-b*cos η ^ 2 + b*sin η ^ 2 + 2*cos η*g*sin η)) * hi + (-4*cos χ*sin χ ^ 2*(-b*cos η + g*sin η)) * he
      have z : ∀ x y : ℝ, x = 0 → l ^ 2 * x * y = 0 := fun x y hx' => by rw [hx', mul_zero, zero_mul]
      fin_cases i <;> fin_cases j
      · exact z _ _ l00
      · exact z _ _ l01
      · rfl
      · rfl
      · exact z _ _ l01
      · exact z _ _ l11
      · rfl
      · rfl
      · rfl
      · rfl
      · exact z _ _ l22
      · rfl
      · rfl
      · rfl
      · rfl
      · exact mul_eq_zero_of_right _ (z _ _ l22)
    · refine (wRes_deriv hw hp).congr_deriv ?_
      rw [v6, v9, v10]
      linear_combination ((3*cos χ ^ 2 - 1)*(sin χ*(sin χ)⁻¹ + 1)*(-b*cos η + g*sin η)) * hi + (-b*cos η + g*sin η) * hx

/-- 定理（中）：振幅の変化 f = cos η は、どんな C² 級の w をとっても線形化した方程式の解にならない -/
theorem amplitude_excluded (l : ℝ) (hl : l ≠ 0) (w : ℝ × ℝ → ℝ) (hw : ContDiffOn ℝ 2 w capDom) :
    ¬ IsLinearSolution l (fun p => cos p.1) w := by
  intro h
  have hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => cos p.1) capDom := (Real.contDiff_cos.comp contDiff_fst).contDiffOn
  obtain ⟨a, b, g, hs⟩ := (cap_linear_rigidity l hl hf hw).mp h
  have hpi := pi_pos
  have k : cos (0 : ℝ) = -a * sin (0 : ℝ) + b * (cos (π / 2) * (cos (0 : ℝ) * cos (0 : ℝ) - sin (0 : ℝ) * sin (0 : ℝ))) - g * (cos (π / 2) * (2 * sin (0 : ℝ) * cos (0 : ℝ))) :=
    (hs (0, π / 2) (mem_cap (by linarith) (by linarith) (by linarith) (by linarith))).1
  rw [cos_pi_div_two, sin_zero, cos_zero] at k
  linarith

/-- X.11 の見出し（組立て・重）。帽子 Ω = ℓ cos η、W = cos χ（|η| < π/2、0 < χ < π）の摂動 δΩ = ℓf、δW = w について、
    (1) 三つの生成子が帽子を動かす方向 aξ₀ + bξ₁ + gξ₂ は、すべて線形化した Einstein–Yang–Mills の方程式の解。
    (2) 解では L[f] = 0（η 方向の可積分性）、f_χ = f_χ(η, π/2) sin χ（f_χ/sin χ は χ によらない）、
        f = q(η) − p(η) cos χ。
    (3) 振幅の変化 f = cos η は除かれる。
    (4) C² 級の解はゲージの方向だけ：線形化した解 ⇔ ある a, b, g で δΩ = (aξ₀ + bξ₁ + gξ₂)Ω、δW = (同)W。
    仮定：ℓ ≠ 0、f, w は範囲で C² 級（極での条件は置かない） -/
theorem x11_headline (l : ℝ) (hl : l ≠ 0) :
    (∀ a b g : ℝ, IsLinearSolution l (modeF a b g) (modeW b g)) ∧
    (∀ f w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f capDom → ContDiffOn ℝ 2 w capDom → IsLinearSolution l f w →
      (∀ p ∈ capDom, sin p.2 * (pE (pE f) p + f p) - 3 * cos p.2 * pC f p = 0) ∧
      ∀ η χ : ℝ, -(π / 2) < η → η < π / 2 → 0 < χ → χ < π →
        pC f (η, χ) = pC f (η, π / 2) * sin χ ∧ f (η, χ) = f (η, π / 2) - pC f (η, π / 2) * cos χ) ∧
    (∀ w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 w capDom → ¬ IsLinearSolution l (fun p => cos p.1) w) ∧
    (∀ f w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f capDom → ContDiffOn ℝ 2 w capDom → (IsLinearSolution l f w ↔
      ∃ a b g : ℝ, ∀ η χ : ℝ, ((η, χ) : ℝ × ℝ) ∈ capDom →
        l * f (η, χ) = deltaOmega (spanA a b g η χ) (spanB b g η χ)
          (b * (cos η * cos χ) + g * -(sin η * cos χ)) (-(l * sin η)) 0 (l * cos η) ∧
        w (η, χ) = deltaW (spanA a b g η χ) (spanB b g η χ) 0 (-sin χ))) := by
  refine ⟨fun a b g => ?_, fun f w hf hw h => ?_, fun w hw => amplitude_excluded l hl w hw, fun f w hf hw => ?_⟩
  · obtain ⟨h1, h2, -⟩ := mode_partials a b g
    exact (cap_linear_rigidity l hl h1.contDiffOn h2.contDiffOn).mpr ⟨a, b, g, fun _ _ => ⟨rfl, rfl⟩⟩
  · have k := equations_of_linear l hl hf hw h
    have hL := integrability hf hw (fun p hp => (k p hp).2.1) (fun p hp => (k p hp).2.2)
    exact ⟨hL, fun η χ e0 e1 h0 h1 => chi_form hf (fun p hp => (k p hp).1) hL e0 e1 h0 h1⟩
  · rw [cap_linear_rigidity l hl hf hw]
    refine exists_congr fun a => exists_congr fun b => exists_congr fun g => ?_
    constructor
    · intro h η χ hp
      obtain ⟨h1, h2⟩ := h (η, χ) hp
      obtain ⟨g1, g2⟩ := mode_is_gauge l a b g η χ
      exact ⟨by rw [h1]; exact g1, by rw [h2]; exact g2⟩
    · rintro h ⟨η, χ⟩ hp
      obtain ⟨h1, h2⟩ := h η χ hp
      obtain ⟨g1, g2⟩ := mode_is_gauge l a b g η χ
      exact ⟨mul_left_cancel₀ hl (h1.trans g1.symm), h2.trans g2.symm⟩


end CFT.CapLinear
