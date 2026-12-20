/-
  形の揺らぎの二次係数の符号、帽子の線形摂動の積分可能性から
  χ 方向の方程式への連鎖、ねじれのもとでのゼロモードの残差と
  局在、首における加速度と局所温度の分類の組立て。

  各定理は部品定理の結論が別の部品定理の仮定をみたす段、または
  中間変数の消去を一つの定理として書く。第二変分の公式、線形化
  方程式の導出、Dirac 作用素の縮約、温度と表面重力の関係などの
  外部の同定は仮定として明示し、結論には含めない。
-/
import CFT.Spherical.OpenItemsSplit
import CFT.Junction.RealFunctionClosings
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Unification.BridgeTwistDirac
import CFT.Unification.BridgeNeckTemperature

open Real

namespace CFT.ClaimAssemblyX10B13

/-- 種類：組立て定理（二次係数の因数分解から符号の分類への合成）。
    強さ：係数を表す多項式 k(k + n − 1) − n についての実数の主張。
    k が球面調和関数の次数であること、λ_k = k(k + n − 1) が固有値
    であること、この多項式が第二変分の係数であること、54 個の成分
    が同じ係数をもつことは型に含めない。
    仮定：0 < n と 0 ≤ k。
    結論：係数が負であるのは k < 1 のとき、そのときに限る。係数が
    0 であるのは k = 1 のとき、そのときに限る。係数が正であるのは
    1 < k のとき、そのときに限る。 -/
theorem yamabe_coefficient_sign_classification {n k : ℝ} (hn : 0 < n)
    (hk : 0 ≤ k) :
    (k * (k + n - 1) - n < 0 ↔ k < 1)
      ∧ (k * (k + n - 1) - n = 0 ↔ k = 1)
      ∧ (0 < k * (k + n - 1) - n ↔ 1 < k) := by
  rw [CFT.OS.os_yamabe_factor]
  have hkn : 0 < k + n := by linarith
  have hneg : (k - 1) * (k + n) < 0 ↔ k < 1 := by
    constructor
    · intro h
      by_contra hge
      push_neg at hge
      have hnonneg : 0 ≤ (k - 1) * (k + n) :=
        mul_nonneg (by linarith) hkn.le
      linarith
    · intro h
      nlinarith [mul_pos (show (0 : ℝ) < 1 - k by linarith) hkn]
  have hzero : (k - 1) * (k + n) = 0 ↔ k = 1 := by
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · linarith
    · intro h
      rw [h]
      ring
  have hpos : 0 < (k - 1) * (k + n) ↔ 1 < k := by
    constructor
    · intro h
      by_contra hle
      push_neg at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hneg.mpr hlt
        linarith
      · have : (k - 1) * (k + n) = 0 := hzero.mpr heq
        linarith
    · intro h
      exact mul_pos (by linarith) hkn
  exact ⟨hneg, hzero, hpos⟩

/-- 種類：組立て定理（線形化方程式の二成分の差、η 方向の積分
    可能性、χ 方向の方程式、f_χ/sin χ の微分の合成）。
    強さ：固定した χ における η の関数 F、Fc、Fe、Fec、Fee と、
    固定した η における χ の関数 G、G1 についての点ごとの主張。
    二変数関数 f(η, χ) からこれらの切り口を構成すること、線形化
    方程式そのものの導出、摂動がゲージ変換であることの同定は型に
    含めない。
    仮定：C ≠ 0、S ≠ 0、sin η ≠ 0、S = sin χ、C = cos χ、切り口の
    微分可能性、点 (η, χ) での線形化方程式 LinSol、代数的に決まる
    δW の式の η 微分が LinSol の We に等しいこと、G と G1 の値が
    それぞれ Fc η と fcc に等しいこと。
    結論：δW の値 W は代数式で決まり、L[f] = S(fee + f) − 3C fc
    は 0 であり、fcc S − C fc = 0 であり、G χ'/sin χ' の χ での
    微分は 0 である。 -/
theorem cap_linear_integrability_chi_ode
    {F Fc Fe Fec Fee G G1 : ℝ → ℝ} {C S η χ fcc W We Wc : ℝ}
    (hC : C ≠ 0) (hS : S ≠ 0) (hs : sin η ≠ 0)
    (hSsin : S = sin χ) (hCcos : C = cos χ)
    (hF : HasDerivAt F (Fe η) η) (hFc : HasDerivAt Fc (Fec η) η)
    (hFe : HasDerivAt Fe (Fee η) η)
    (hLin : CFT.RR.LinSol (cos η) (sin η) C S (F η) (Fe η) (Fc η)
      (Fee η) fcc (Fec η) W We Wc)
    (hInt : HasDerivAt
      (fun η' => -(S ^ 2 / (2 * C))
        * ((F η' - C / S * Fc η') * cos η' - Fe η' * sin η')) We η)
    (hG : HasDerivAt G (G1 χ) χ) (hGval : G χ = Fc η)
    (hG1val : G1 χ = fcc) :
    2 * C * S * W = -S ^ 2 * ((S * F η - C * Fc η) * cos η
        - S * Fe η * sin η)
      ∧ S * (Fee η + F η) - 3 * C * Fc η = 0
      ∧ fcc * S - C * Fc η = 0
      ∧ HasDerivAt (fun χ' => G χ' / sin χ') 0 χ := by
  unfold CFT.RR.LinSol at hLin
  obtain ⟨hA, hB, hCeqn, hT⟩ := hLin
  have hW : 2 * C * S * W = -S ^ 2 * ((S * F η - C * Fc η) * cos η
      - S * Fe η * sin η) := by
    linear_combination (S / 4) * hCeqn - (S ^ 2 * cos η / 2) * hT
  have hWe : We = S / 2 * (cos η * Fec η + 2 * sin η * Fc η) := by
    linear_combination (1 / 16 : ℝ) * (hA - hB)
  have hderiv := CFT.RR.rr_dW_eta_deriv (F := F) (Fc := Fc) (Fe := Fe)
    (Fec := Fec) (Fee := Fee) C S η hF hFc hFe
  have hWeD : We = -(S ^ 2 / (2 * C))
      * ((Fe η - C / S * Fec η) * cos η
        - (F η - C / S * Fc η) * sin η - Fee η * sin η
        - Fe η * cos η) := by
    rw [← hInt.deriv, hderiv.deriv]
  have hIntEq := CFT.RR.rr_eta_integrability (cos η) (sin η) C S
    (F η) (Fe η) (Fc η) (Fee η) (Fec η) hC hS
  rw [← hWeD, hWe, sub_self] at hIntEq
  have hfactor : S * sin η / (2 * C) ≠ 0 :=
    div_ne_zero (mul_ne_zero hS hs) (mul_ne_zero two_ne_zero hC)
  have hL : S * (Fee η + F η) - 3 * C * Fc η = 0 :=
    (mul_eq_zero.mp hIntEq.symm).resolve_left hfactor
  have hchi : fcc * S - C * Fc η = 0 :=
    CFT.RR.rr_chi_ode C S (F η) (Fc η) (Fee η) fcc hL hT
  have hsinχ : sin χ ≠ 0 := by
    rw [← hSsin]
    exact hS
  have hGode : G1 χ * sin χ - cos χ * G χ = 0 := by
    rw [hG1val, hGval, ← hSsin, ← hCcos]
    exact hchi
  exact ⟨hW, hL, hchi, CFT.OQ.oq_fc_over_sin χ hG hsinχ hGode⟩

/-- 種類：組立て定理（共形写像による残差の変換、ねじれ条件
    W = r′ による係数の消去、指数型ゼロモード、その局在の合成）。
    強さ：残差の式の形を与えた上での実関数の主張。Dirac 作用素
    から残差の式への縮約、湯川項の行列の同定、指数の計算、二つの
    帽子への局在の同定は型に含めない。
    仮定：W = r′、r ≠ 0、R ≠ 0、M の微分が m であること、
    a ≤ b、区間 [a, b] 上で m0 ≤ m であること。
    結論：f = exp(−M) に対する平坦な残差は 0 であり、f の微分は
    −m f であり、比の二乗 (f b/f a)² は exp(−2m0(b − a)) 以下
    である。 -/
theorem twist_zero_mode_residual_localization
    {M m : ℝ → ℝ} {r r' R W ρ a b m0 : ℝ}
    (hW : W = r') (hr : r ≠ 0) (hR : R ≠ 0)
    (hM : HasDerivAt M (m ρ) ρ) (hab : a ≤ b)
    (hMall : ∀ x, HasDerivAt M (m x) x)
    (hm : ∀ x ∈ Set.Icc a b, m0 ≤ m x) :
    ((r' - 1) / R * Real.exp (-M ρ)
        + r / R * (-m ρ * Real.exp (-M ρ))) * (r / R)
      + (1 - W) / R * (r / R * Real.exp (-M ρ))
      + r / R * m ρ * (r / R * Real.exp (-M ρ)) = 0
      ∧ HasDerivAt (fun x => Real.exp (-M x))
          (-m ρ * Real.exp (-M ρ)) ρ
      ∧ (Real.exp (-M b) / Real.exp (-M a)) ^ 2
          ≤ Real.exp (-2 * (m0 * (b - a))) := by
  have hres := CFT.BridgeTwist.conformal_transfer r r' R
    (Real.exp (-M ρ)) (-m ρ * Real.exp (-M ρ)) W (m ρ) hr hR
  rw [CFT.BridgeTwist.twist_cancel r r' W hW] at hres
  have hflat : ((r' - 1) / R * Real.exp (-M ρ)
        + r / R * (-m ρ * Real.exp (-M ρ))) * (r / R)
      + (1 - W) / R * (r / R * Real.exp (-M ρ))
      + r / R * m ρ * (r / R * Real.exp (-M ρ)) = 0 := by
    rw [hres]
    ring
  have hderiv : HasDerivAt (fun x => Real.exp (-M x))
      (-m ρ * Real.exp (-M ρ)) ρ := by
    simpa using CFT.BridgeTwist.zero_mode M m (-1) ρ hM
  have hratio : (Real.exp (-M b) / Real.exp (-M a)) ^ 2
      = Real.exp (-2 * (M b - M a)) := by
    rw [← Real.exp_sub, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hloc : (Real.exp (-M b) / Real.exp (-M a)) ^ 2
      ≤ Real.exp (-2 * (m0 * (b - a))) := by
    rw [hratio]
    exact CFT.BridgeTwist.localization M m a b m0 hab hMall hm
  exact ⟨hflat, hderiv, hloc⟩

/-- 種類：組立て定理（dilaton の不変量、Killing ベクトルのノルム、
    固有加速度の式、Deser–Levin の形、不変量の符号による分類の
    合成）。
    強さ：dilaton の値 φ、その勾配の成分 φt、φz、不変量 I、lapse
    N、局所温度 Tloc を実数とする点ごとの主張。dilaton の一般解の
    構成、Killing ベクトルの構成、表面重力と温度の関係は型に
    含めない。最後の関係は (2π Tloc)² の式として仮定する。
    仮定：l ≠ 0、c ≠ 0、N ≠ 0、不変量の式
    φ² − (−P² + Q²) = A² + B² − C²、P = l φt、Q = l φz/c、
    I = (A² + B² − C²)/l²、ξ のノルム
    −(φz/c)² + c²(−φt/c)² が負であること、
    N² = φ²/l² − I、(2π Tloc)² = (I/l²)/(φ²/l² − I)。
    結論：φ² − I l² は −l² 倍した ξ のノルムに等しく、
    (2π Tloc)² は固有加速度の二乗から 1/l² を引いたものに等しく、
    A² + B² − C² の符号が正・零・負に応じて固有加速度の二乗は
    1/l² より大きい・等しい・小さい。 -/
theorem neck_temperature_acceleration_classification
    {φ P Q A B C l φt φz c I N Tloc : ℝ}
    (hl : l ≠ 0) (hc : c ≠ 0) (hN : N ≠ 0)
    (hinv : φ ^ 2 - (-P ^ 2 + Q ^ 2) = A ^ 2 + B ^ 2 - C ^ 2)
    (hP : P = l * φt) (hQ : Q = l * φz / c)
    (hI : I = (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2)
    (hξ : -(φz / c) ^ 2 + c ^ 2 * (-φt / c) ^ 2 < 0)
    (hN2 : N ^ 2 = φ ^ 2 / l ^ 2 - I)
    (hT : (2 * π * Tloc) ^ 2 = (I / l ^ 2) / (φ ^ 2 / l ^ 2 - I)) :
    φ ^ 2 - I * l ^ 2
        = -l ^ 2 * (-(φz / c) ^ 2 + c ^ 2 * (-φt / c) ^ 2)
      ∧ (2 * π * Tloc) ^ 2
          = (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 - 1 / l ^ 2
      ∧ (0 < A ^ 2 + B ^ 2 - C ^ 2
          → 1 / l ^ 2 < (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2)
      ∧ (A ^ 2 + B ^ 2 - C ^ 2 = 0
          → (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 = 1 / l ^ 2)
      ∧ (A ^ 2 + B ^ 2 - C ^ 2 < 0
          → (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 < 1 / l ^ 2) := by
  have hl2pos : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  have hIl2 : I * l ^ 2 = A ^ 2 + B ^ 2 - C ^ 2 := by
    rw [hI]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hl)
  have hD : φ ^ 2 - I * l ^ 2
      = -l ^ 2 * (-(φz / c) ^ 2 + c ^ 2 * (-φt / c) ^ 2) := by
    rw [CFT.BridgeThermal.xi_norm φt φz c hc, hIl2]
    have hφ : φ ^ 2 - (A ^ 2 + B ^ 2 - C ^ 2) = -P ^ 2 + Q ^ 2 := by
      linarith [hinv]
    rw [hφ, hP, hQ]
    field_simp <;> ring
  have hDpos : 0 < φ ^ 2 - I * l ^ 2 := by
    rw [hD]
    nlinarith [mul_pos hl2pos (neg_pos.mpr hξ)]
  have hDne : φ ^ 2 - I * l ^ 2 ≠ 0 := ne_of_gt hDpos
  have ha2 : (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2
      = φ ^ 2 / (l ^ 2 * (φ ^ 2 - I * l ^ 2)) :=
    CFT.BridgeThermal.accel_formula φ l I N hl hN hN2 hDne
  have hdiff : φ ^ 2 / (l ^ 2 * (φ ^ 2 - I * l ^ 2)) - 1 / l ^ 2
      = I / (φ ^ 2 - I * l ^ 2) :=
    CFT.BridgeThermal.accel_identity φ l I hl hDne
  have hh : φ ^ 2 / l ^ 2 - I ≠ 0 := by
    rw [← hN2]
    exact pow_ne_zero 2 hN
  have htemp : (2 * π * Tloc) ^ 2
      = (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 - 1 / l ^ 2 := by
    rw [hT, ha2]
    exact (CFT.BridgeThermal.deser_levin φ l I hl hDne hh).1
  refine ⟨hD, htemp, ?_, ?_, ?_⟩
  · intro hsign
    have hIpos : 0 < I := by
      rw [hI]
      exact div_pos hsign hl2pos
    have hquot : 0 < I / (φ ^ 2 - I * l ^ 2) := div_pos hIpos hDpos
    rw [ha2]
    linarith [hdiff, hquot]
  · intro hsign
    have hIzero : I = 0 := by
      rw [hI, hsign]
      simp
    have hquot : I / (φ ^ 2 - I * l ^ 2) = 0 := by
      rw [hIzero]
      simp
    rw [ha2]
    linarith [hdiff, hquot]
  · intro hsign
    have hIneg : I < 0 := by
      rw [hI]
      exact div_neg_of_neg_of_pos hsign hl2pos
    have hquot : I / (φ ^ 2 - I * l ^ 2) < 0 :=
      div_neg_of_neg_of_pos hIneg hDpos
    rw [ha2]
    linarith [hdiff, hquot]

end CFT.ClaimAssemblyX10B13
