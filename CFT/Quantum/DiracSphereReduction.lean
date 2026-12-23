/-
  単極子背景での球面上の Dirac 作用素の還元模型。

  方位角方向は分離して `exp(i m φ)` の形のモードとし、極角方向は
  還元された一階方程式の係数 `V = (m + q cos θ) / sin θ` をもつ
  次数付き作用素 `[[0, -∂ + V], [∂ + V, 0]]` とする。方位角
  方向の一価性からは磁気量子数 `m` の整数への量子化が、符号の
  反転を許す一価性からは半整数への量子化が出る。単極子の移行
  関数の位相 `exp(2 i q φ)` の一価性は `2q` が整数であることと
  同値である。最低の準位は `j = |q| - 1/2`、縮退度は
  `2|q| = 2j + 1` であり、許されるラベルの個数は半整数電荷
  `q = n + 1/2` で `2n + 1`、整数電荷 `q = n` で `2n` である。
  二つの分岐の `L²` ラベルの個数の差として定義した還元模型の
  指数は、電荷の符号に応じてこの個数またはその負数に等しい。
  有限次元の次数付き作用素については、指数
  `dim ker D - dim coker D` の計算と、核・余核の次元がラベルの
  個数に一致するという同定のもとでの指数の値を与える。

  半径方向の分離では、角方向の固有値は半径 `r` の球面上で
  `1/r` 倍にスケールする。質量項を係数 `c` を用いて `c W / r`
  と置くと、帽子で `W = cos χ`、`r = sin χ` のときに相方の
  ポテンシャルが自由な値 `-1` になるという条件から `c = 1` が
  決まり、有効質量は `m = W / r` になる。

  球面上の Dirac 作用素そのものがこの還元模型に一致すること、
  核と余核の次元がラベルの個数に一致すること、幾何の量 `W`、
  `r` の同定は、仮定として型に明示する。量子化、ラベルの
  数え上げ、指数の計算、係数 `c = 1` の決定は証明で導く。
-/
import CFT.Quantum.OddDiracIndexMonopoleZeroMode
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real Set

namespace CFT.DiracSphereReduction

/-! ### 方位角方向の分離と磁気量子数の量子化 -/

/-- 方位角方向に分離したモード `exp(i m φ) u(θ)`。`m` は磁気
    量子数、`u` は極角方向の成分である。 -/
noncomputable def azimuthalMode (m : ℝ) (u : ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * ((m : ℂ) * Complex.I)) * u θ

/-- 方位角を一周したときの位相因子 `exp(2π i m)`。 -/
noncomputable def phaseFactor (m : ℝ) : ℂ :=
  Complex.exp (((2 * π : ℝ) : ℂ) * ((m : ℂ) * Complex.I))

/-- 方位角を一周すると、モードは位相因子倍になる。 -/
theorem azimuthalMode_shift (m : ℝ) (u : ℝ → ℂ) (θ φ : ℝ) :
    azimuthalMode m u θ (φ + 2 * π)
      = phaseFactor m * azimuthalMode m u θ φ := by
  unfold azimuthalMode phaseFactor
  rw [show ((φ + 2 * π : ℝ) : ℂ) * ((m : ℂ) * Complex.I)
        = ((2 * π : ℝ) : ℂ) * ((m : ℂ) * Complex.I)
          + (φ : ℂ) * ((m : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add]
  ring

/-- 位相因子の加法性。 -/
theorem phaseFactor_add (a b : ℝ) :
    phaseFactor (a + b) = phaseFactor a * phaseFactor b := by
  unfold phaseFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- 位相因子が `1` であるのは、磁気量子数が整数のときに限る。 -/
theorem phaseFactor_eq_one_iff (m : ℝ) :
    phaseFactor m = 1 ↔ ∃ k : ℤ, m = k := by
  constructor
  · intro h
    rw [phaseFactor, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have hk' : (((2 * π * m : ℝ)) : ℂ) * Complex.I
        = ((((k : ℝ) * (2 * π)) : ℝ) : ℂ) * Complex.I := by
      have hL : (((2 * π * m : ℝ)) : ℂ) * Complex.I
          = ((2 * π : ℝ) : ℂ) * ((m : ℂ) * Complex.I) := by
        push_cast
        ring
      have hR : ((((k : ℝ) * (2 * π)) : ℝ) : ℂ) * Complex.I
          = (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hL, hR]
      exact hk
    have hreal : 2 * π * m = (k : ℝ) * (2 * π) :=
      Complex.ofReal_inj.mp
        (mul_right_cancel₀ Complex.I_ne_zero hk')
    have hπ : (2 * π : ℝ) ≠ 0 := by
      have : (0 : ℝ) < 2 * π := by positivity
      exact ne_of_gt this
    apply mul_left_cancel₀ hπ
    linear_combination hreal
  · rintro ⟨k, rfl⟩
    unfold phaseFactor
    rw [show ((2 * π : ℝ) : ℂ) * (((k : ℝ) : ℂ) * Complex.I)
          = (k : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k

/-- 磁気量子数 `1/2` の位相因子は `-1` である。 -/
theorem phaseFactor_half : phaseFactor (1 / 2) = -1 := by
  unfold phaseFactor
  rw [show ((2 * π : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * Complex.I)
        = (π : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- 種類：定理（周期性と整数への量子化）。
    強さ：分離したモード `exp(i m φ) u(θ)` についての主張。
    スピノル束の切断であることの同定は型に含めない。
    仮定：極角成分が `u θ ≠ 0` であること。
    結論：モードが方位角方向に周期的であるのは、磁気量子数
    `m` が整数のときに限る。 -/
theorem azimuthalMode_periodic_iff {m θ : ℝ} {u : ℝ → ℂ}
    (hu : u θ ≠ 0) :
    (∀ φ : ℝ, azimuthalMode m u θ (φ + 2 * π)
        = azimuthalMode m u θ φ)
      ↔ ∃ k : ℤ, m = k := by
  constructor
  · intro h
    have h0 := h 0
    rw [azimuthalMode_shift] at h0
    have hmode0 : azimuthalMode m u θ 0 = u θ := by
      simp [azimuthalMode]
    rw [hmode0] at h0
    exact (phaseFactor_eq_one_iff m).mp
      (mul_right_cancel₀ hu (by simpa using h0))
  · intro hm φ
    rw [azimuthalMode_shift,
      (phaseFactor_eq_one_iff m).mpr hm, one_mul]

/-- 種類：定理（反周期性と半整数への量子化）。
    強さ：分離したモードについての主張。符号の反転がスピノルの
    二価性であることの同定は型に含めない。
    仮定：極角成分が `u θ ≠ 0` であること。
    結論：モードが方位角一周で符号を反転するのは、磁気量子数
    `m` が半整数 `k + 1/2` のときに限る。 -/
theorem azimuthalMode_antiperiodic_iff {m θ : ℝ} {u : ℝ → ℂ}
    (hu : u θ ≠ 0) :
    (∀ φ : ℝ, azimuthalMode m u θ (φ + 2 * π)
        = -azimuthalMode m u θ φ)
      ↔ ∃ k : ℤ, m = k + 1 / 2 := by
  constructor
  · intro h
    have h0 := h 0
    rw [azimuthalMode_shift] at h0
    have hmode0 : azimuthalMode m u θ 0 = u θ := by
      simp [azimuthalMode]
    rw [hmode0] at h0
    have hphase : phaseFactor m = -1 :=
      mul_right_cancel₀ hu (by simpa using h0)
    have hsq : phaseFactor (2 * m) = 1 := by
      have hmul : phaseFactor m * phaseFactor m
          = phaseFactor (2 * m) := by
        rw [← phaseFactor_add]
        congr 1
        ring
      rw [← hmul, hphase]
      norm_num
    obtain ⟨k, hk⟩ := (phaseFactor_eq_one_iff (2 * m)).mp hsq
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      have hm : m = (j : ℝ) := by
        rw [hj] at hk
        push_cast at hk
        linarith
      have hone : phaseFactor m = 1 :=
        (phaseFactor_eq_one_iff m).mpr ⟨j, hm⟩
      rw [hone] at hphase
      norm_num at hphase
    · refine ⟨j, ?_⟩
      rw [hj] at hk
      push_cast at hk
      linarith
  · rintro ⟨k, rfl⟩ φ
    have hphase : phaseFactor ((k : ℝ) + 1 / 2) = -1 := by
      rw [phaseFactor_add, phaseFactor_half,
        (phaseFactor_eq_one_iff (k : ℝ)).mpr ⟨k, rfl⟩]
      norm_num
    rw [azimuthalMode_shift, hphase]
    simp

/-- 種類：定理（単極子電荷の量子化）。
    強さ：移行関数の位相 `exp(2 i q φ)` を分離したモードとして
    見た主張。移行関数であることの同定は型に含めない。
    仮定：成分が消えないこと。
    結論：位相が一価であるのは `2q` が整数のときに限る。
    したがって電荷は半整数 `q = k / 2` である。 -/
theorem dirac_charge_quantization {q θ : ℝ} {u : ℝ → ℂ}
    (hu : u θ ≠ 0) :
    (∀ φ : ℝ, azimuthalMode (2 * q) u θ (φ + 2 * π)
        = azimuthalMode (2 * q) u θ φ)
      ↔ (∃ k : ℤ, 2 * q = k) ∧ ∃ k : ℤ, q = k / 2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (azimuthalMode_periodic_iff hu).mp h
    exact ⟨⟨k, hk⟩, k, by linarith⟩
  · rintro ⟨hk, -⟩
    exact (azimuthalMode_periodic_iff hu).mpr hk

/-- 方位角方向の微分は、モードを `i m` 倍する。すなわち分離した
    モードは方位角方向の生成子の固有値 `m` の固有モードである。 -/
theorem hasDerivAt_azimuthalMode_phi (m θ φ : ℝ) (u : ℝ → ℂ) :
    HasDerivAt (fun φ => azimuthalMode m u θ φ)
      (((m : ℂ) * Complex.I) * azimuthalMode m u θ φ) φ := by
  have hinner : HasDerivAt
      (fun φ : ℝ => (φ : ℂ) * ((m : ℂ) * Complex.I))
      ((m : ℂ) * Complex.I) φ := by
    have hid := (hasDerivAt_id φ).ofReal_comp
    have h := hid.mul_const ((m : ℂ) * Complex.I)
    simpa using h
  have hexp := (Complex.hasDerivAt_exp
    ((φ : ℂ) * ((m : ℂ) * Complex.I))).comp φ hinner
  have h := hexp.mul_const (u θ)
  simp only [Function.comp_def] at h
  simp only [azimuthalMode]
  refine h.congr_deriv ?_
  ring

/-- 極角方向では、単極子の厳密解を成分とするモードの微分は
    係数 `V = (m + q cos θ) / sin θ` 倍になる。方位角方向の
    位相と極角方向の方程式への分離である。 -/
theorem hasDerivAt_azimuthalMode_theta {m q θ φ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt
      (fun t => azimuthalMode m
        (fun s => (CFT.DiracEigenId.monopoleU m q s : ℂ)) t φ)
      ((CFT.DiracEigenId.monopoleV m q θ : ℂ)
        * azimuthalMode m
          (fun s => (CFT.DiracEigenId.monopoleU m q s : ℂ)) θ φ)
      θ := by
  have hu : HasDerivAt
      (fun s => (CFT.DiracEigenId.monopoleU m q s : ℂ))
      ((CFT.DiracEigenId.monopoleV m q θ
        * CFT.DiracEigenId.monopoleU m q θ : ℝ) : ℂ) θ :=
    (CFT.AlphaCompleteD.zero_mode m q θ hθ.1 hθ.2).ofReal_comp
  have h := hu.const_mul
    (Complex.exp ((φ : ℂ) * ((m : ℂ) * Complex.I)))
  simp only [azimuthalMode]
  refine h.congr_deriv ?_
  push_cast
  ring

/-! ### 角方向 Dirac 作用素の還元模型とゼロモード -/

/-- 単極子背景での角方向 Dirac 作用素の還元模型。係数
    `V = (m + q cos θ) / sin θ` をもつ次数付き作用素
    `[[0, -∂ + V], [∂ + V, 0]]` である。 -/
noncomputable def angularDirac (m q : ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ) :=
  CFT.DiracOneDim.gradedDirac (CFT.DiracEigenId.monopoleV m q)

theorem angularDirac_apply (m q : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    angularDirac m q p
      = (CFT.DiracOneDim.diracMinus
            (CFT.DiracEigenId.monopoleV m q) p.2,
         CFT.DiracOneDim.diracPlus
            (CFT.DiracEigenId.monopoleV m q) p.1) :=
  rfl

/-- 種類：定理（角方向作用素の核の分類）。
    強さ：区間 `(0, π)` 上の還元模型についての主張。球面上の
    Dirac 作用素との同定は型に含めない。
    仮定：成分の微分が関数で与えられ、還元模型の両成分が区間上
    で消えること。
    結論：偶成分は厳密解 `tan(θ/2)^{-m} sin θ^{-q}` の定数倍に
    限り、奇成分は厳密解 `tan(θ/2)^m sin θ^q` の定数倍に限る。
    定数はそれぞれ一意である。 -/
theorem angularDirac_kernel_classification (m q : ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) (p₁ p₂ : ℝ → ℝ)
    (hp₁ : ∀ θ, HasDerivAt p.1 (p₁ θ) θ)
    (hp₂ : ∀ θ, HasDerivAt p.2 (p₂ θ) θ)
    (hzero : ∀ θ ∈ Ioo 0 π,
      (angularDirac m q p).1 θ = 0 ∧ (angularDirac m q p).2 θ = 0) :
    (∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
        p.1 θ = c * CFT.DiracEigenId.monopoleU (-m) (-q) θ)
      ∧ ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
          p.2 θ = c * CFT.DiracEigenId.monopoleU m q θ := by
  obtain ⟨hclass, hclass', hminus, hplus⟩ :=
    CFT.ReducedDiracZeroMode.monopole_branch_classification m q
  refine ⟨hclass' p.1 ?_, hclass p.2 ?_⟩
  · exact (hplus p.1 p₁ hp₁).mp (fun θ hθ => (hzero θ hθ).2)
  · exact (hminus p.2 p₂ hp₂).mp (fun θ hθ => (hzero θ hθ).1)

/-- 種類：定理（ゼロモードの存在と一意性）。
    強さ：還元された一階方程式についての主張。
    仮定：両端で `L²` になる条件 `|m| < q + 1/2`。
    結論：厳密解は方程式を満たして両端で `L²` であり、消えず、
    区間上の解はすべてその定数倍に限る。 -/
theorem zero_mode_exists_unique (m q : ℝ) (h : |m| < q + 1 / 2) :
    ∃ u : ℝ → ℝ,
      (∀ θ ∈ Ioo 0 π,
        HasDerivAt u (CFT.DiracEigenId.monopoleV m q θ * u θ) θ)
      ∧ u (π / 2) ≠ 0
      ∧ CFT.ReducedDiracZeroMode.monopoleL2 m q
      ∧ ∀ v : ℝ → ℝ,
          (∀ θ ∈ Ioo 0 π,
            HasDerivAt v (CFT.DiracEigenId.monopoleV m q θ * v θ)
              θ) →
          ∃! c : ℝ, ∀ θ ∈ Ioo 0 π, v θ = c * u θ := by
  refine ⟨CFT.DiracEigenId.monopoleU m q,
    fun θ hθ => CFT.AlphaCompleteD.zero_mode m q θ hθ.1 hθ.2,
    (CFT.ReducedDiracZeroMode.monopoleU_pos
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne',
    (CFT.ReducedDiracZeroMode.monopoleL2_iff m q).mpr h,
    fun v hv =>
      (CFT.ReducedDiracZeroMode.monopole_branch_classification
        m q).1 v hv⟩

/-- 電荷が `q ≥ 1/2` のとき、他方の分岐には両端で `L²` な
    ゼロモードはない。カイラリティは電荷の符号で決まる一方の
    分岐だけに現れる。 -/
theorem opposite_branch_no_zero_mode {q : ℝ} (hq : 1 / 2 ≤ q)
    (m : ℝ) :
    ¬ CFT.ReducedDiracZeroMode.monopoleL2 (-m) (-q) :=
  ((CFT.ReducedDiracZeroMode.monopole_chirality_sign q).1 hq).2 m

/-! ### 最低の準位と縮退度 -/

/-- 電荷 `q` の単極子背景での最低の準位 `j = |q| - 1/2`。 -/
noncomputable def lowestJ (q : ℝ) : ℝ := |q| - 1 / 2

/-- 縮退度 `2|q|` は最低の準位の磁気副準位の個数 `2j + 1` に
    等しい。 -/
theorem degeneracy_eq_two_j_add_one (q : ℝ) :
    2 * |q| = 2 * lowestJ q + 1 := by
  unfold lowestJ
  ring

/-- 半整数電荷 `q = ±(n + 1/2)` では最低の準位は `j = n`、
    縮退度は `2n + 1` である。 -/
theorem lowestJ_half_charge (n : ℕ) :
    lowestJ ((n : ℝ) + 1 / 2) = n
      ∧ lowestJ (-((n : ℝ) + 1 / 2)) = n
      ∧ 2 * |(n : ℝ) + 1 / 2| = 2 * n + 1
      ∧ 2 * |-((n : ℝ) + 1 / 2)| = 2 * n + 1 := by
  have habs : |(n : ℝ) + 1 / 2| = (n : ℝ) + 1 / 2 :=
    abs_of_nonneg (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lowestJ; rw [habs]; ring
  · unfold lowestJ; rw [abs_neg, habs]; ring
  · rw [habs]; ring
  · rw [abs_neg, habs]; ring

/-- 整数電荷 `q = ±n`（`n ≥ 1`）では最低の準位は
    `j = n - 1/2`、縮退度は `2n` である。 -/
theorem lowestJ_integer_charge (n : ℕ) (hn : 1 ≤ n) :
    lowestJ (n : ℝ) = n - 1 / 2
      ∧ lowestJ (-(n : ℝ)) = n - 1 / 2
      ∧ 2 * |(n : ℝ)| = 2 * n
      ∧ 2 * |-(n : ℝ)| = 2 * n := by
  have habs : |(n : ℝ)| = (n : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lowestJ; rw [habs]
  · unfold lowestJ; rw [abs_neg, habs]
  · rw [habs]
  · rw [abs_neg, habs]

/-- 半整数電荷で許される整数ラベルは、最低の準位の範囲
    `|m| ≤ j` にあり、両端で `L²` になる。 -/
theorem half_charge_labels_bound (n : ℕ) (k : ℤ)
    (hk : k ∈ Finset.Icc (-(n : ℤ)) n) :
    |(k : ℝ)| ≤ lowestJ ((n : ℝ) + 1 / 2)
      ∧ CFT.ReducedDiracZeroMode.monopoleL2 (k : ℝ)
          ((n : ℝ) + 1 / 2) := by
  rw [Finset.mem_Icc] at hk
  have h1 : (-(n : ℝ)) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk.2
  constructor
  · rw [(lowestJ_half_charge n).1]
    exact abs_le.mpr ⟨by linarith, h2⟩
  · have hset := (CFT.ReducedDiracZeroMode.monopole_zero_mode_count
      n).2.2.1.1
    have hmem : k ∈ {k : ℤ |
        CFT.ReducedDiracZeroMode.monopoleL2 (k : ℝ)
          ((n : ℝ) + 1 / 2)} := by
      rw [hset]
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr hk)
    exact hmem

/-- 整数電荷で許される半整数ラベルは、最低の準位の範囲
    `|m| ≤ j` にあり、両端で `L²` になる。 -/
theorem integer_charge_labels_bound (n : ℕ) (k : ℤ)
    (hk : k ∈ Finset.Ico (-(n : ℤ)) n) :
    |(k : ℝ) + 1 / 2| ≤ lowestJ (n : ℝ)
      ∧ CFT.ReducedDiracZeroMode.monopoleL2 ((k : ℝ) + 1 / 2)
          (n : ℝ) := by
  rw [Finset.mem_Ico] at hk
  have h1 : (-(n : ℝ)) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) ≤ n - 1 := by
    have h : k ≤ (n : ℤ) - 1 := by omega
    have h' : (k : ℝ) ≤ ((n : ℤ) - 1 : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  constructor
  · unfold lowestJ
    have habs : |(n : ℝ)| = (n : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg n)
    rw [habs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hset := (CFT.ReducedDiracZeroMode.monopole_zero_mode_count
      n).1.1
    have hmem : k ∈ {k : ℤ |
        CFT.ReducedDiracZeroMode.monopoleL2 ((k : ℝ) + 1 / 2)
          (n : ℝ)} := by
      rw [hset]
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hk)
    exact hmem

/-- 許されるラベルと最低の準位の差は整数である。半整数電荷では
    整数ラベル、整数電荷では半整数ラベルがこの条件を満たす。 -/
theorem label_congruence (n : ℕ) (k : ℤ) :
    (∃ j : ℤ, (k : ℝ) - lowestJ ((n : ℝ) + 1 / 2) = j)
      ∧ ∃ j : ℤ, ((k : ℝ) + 1 / 2) - lowestJ (n : ℝ) = j := by
  constructor
  · refine ⟨k - n, ?_⟩
    rw [(lowestJ_half_charge n).1]
    push_cast
    ring
  · refine ⟨k - n + 1, ?_⟩
    unfold lowestJ
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    push_cast
    ring

/-! ### 還元模型の指数と Fredholm 指数 -/

/-- ラベルのずれ `s`（整数ラベルでは `s = 0`、半整数ラベルでは
    `s = 1/2`）に対する還元模型の指数。一方の分岐で両端 `L²`
    になるラベルの個数から、他方の分岐の個数を引いたもので
    ある。 -/
noncomputable def reducedIndex (s q : ℝ) : ℤ :=
  (Set.ncard {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 ((k : ℝ) + s) q} : ℤ)
    - (Set.ncard {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2
          (-((k : ℝ) + s)) (-q)} : ℤ)

/-- 整数ラベルの場合、還元模型の指数は既存の定義と一致する。 -/
theorem reducedIndex_zero_eq (q : ℝ) :
    reducedIndex 0 q
      = CFT.OddIndexMonopole.reducedMonopoleIndex q := by
  unfold reducedIndex CFT.OddIndexMonopole.reducedMonopoleIndex
  simp

/-- 電荷が `q ≥ 1/2` のとき、他方の分岐の `L²` ラベルはない。 -/
theorem opposite_labels_empty {s q : ℝ} (hq : 1 / 2 ≤ q) :
    {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2
        (-((k : ℝ) + s)) (-q)} = ∅ := by
  ext k
  simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
  rw [CFT.ReducedDiracZeroMode.monopoleL2_iff, abs_neg]
  intro h
  have hnn := abs_nonneg ((k : ℝ) + s)
  linarith

/-- 電荷が `q ≤ -1/2` のとき、一方の分岐の `L²` ラベルはない。 -/
theorem labels_empty_of_nonpos {s q : ℝ} (hq : q ≤ -1 / 2) :
    {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 ((k : ℝ) + s) q}
      = ∅ := by
  ext k
  simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
  rw [CFT.ReducedDiracZeroMode.monopoleL2_iff]
  intro h
  have hnn := abs_nonneg ((k : ℝ) + s)
  linarith

/-- 半整数のラベルは絶対値が `1/2` 以上である。 -/
theorem half_integer_abs_ge (k : ℤ) :
    1 / 2 ≤ |(k : ℝ) + 1 / 2| := by
  rcases le_or_lt 0 k with hk | hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)]
    linarith
  · have hk' : (k : ℝ) ≤ -1 := by
      have h : k ≤ -1 := by omega
      exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (k : ℝ) + 1 / 2 ≤ 0)]
    linarith

/-- 種類：定理（半整数電荷の指数）。
    強さ：還元模型の `L²` ラベルの個数の差としての主張。
    Fredholm 指数との同定は、核・余核の次元の同定として別に
    型に明示する。
    仮定：`n : ℕ`。
    結論：`q = n + 1/2` で指数は `2n + 1 = 2|q|`、`q` の符号を
    変えると指数はその負数になる。 -/
theorem reducedIndex_half_charge (n : ℕ) :
    reducedIndex 0 ((n : ℝ) + 1 / 2) = 2 * (n : ℤ) + 1
      ∧ reducedIndex 0 (-((n : ℝ) + 1 / 2))
          = -(2 * (n : ℤ) + 1) := by
  obtain ⟨-, -, hhalf, hneghalf⟩ :=
    CFT.ReducedDiracZeroMode.monopole_zero_mode_count n
  constructor
  · unfold reducedIndex
    have hfirst : {k : ℤ |
        CFT.ReducedDiracZeroMode.monopoleL2 ((k : ℝ) + 0)
          ((n : ℝ) + 1 / 2)}
        = ↑(Finset.Icc (-(n : ℤ)) n) := by
      simp only [add_zero]
      exact hhalf.1
    rw [hfirst, opposite_labels_empty (s := (0 : ℝ))
      (by have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith :
        (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    simp only [Set.ncard_empty, Nat.cast_zero, sub_zero, zero_sub,
      Set.ncard_coe_Finset, hhalf.2.1]
    push_cast
    ring
  · unfold reducedIndex
    have hempty := labels_empty_of_nonpos (s := (0 : ℝ))
      (q := -((n : ℝ) + 1 / 2))
      (by have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    have hsecond : {k : ℤ |
        CFT.ReducedDiracZeroMode.monopoleL2 (-((k : ℝ) + 0))
          (-(-((n : ℝ) + 1 / 2)))}
        = ↑(Finset.Icc (-(n : ℤ)) n) := by
      simp only [add_zero, neg_neg]
      exact hneghalf.1
    rw [hempty, hsecond]
    simp only [Set.ncard_empty, Nat.cast_zero, sub_zero, zero_sub,
      Set.ncard_coe_Finset, hhalf.2.1]
    push_cast
    ring

/-- 種類：定理（整数電荷の指数）。
    強さ：還元模型の `L²` ラベルの個数の差としての主張。
    仮定：`n : ℕ`、ラベルは半整数である。
    結論：`q = n` で指数は `2n = 2|q|`、`q = -n` で指数は
    `-2n` である。 -/
theorem reducedIndex_integer_charge (n : ℕ) :
    reducedIndex (1 / 2) (n : ℝ) = 2 * (n : ℤ)
      ∧ reducedIndex (1 / 2) (-(n : ℝ)) = -(2 * (n : ℤ)) := by
  obtain ⟨hint, hnegint, -, -⟩ :=
    CFT.ReducedDiracZeroMode.monopole_zero_mode_count n
  have hempty : {k : ℤ |
      CFT.ReducedDiracZeroMode.monopoleL2 (-((k : ℝ) + 1 / 2))
        (-(n : ℝ))} = ∅ := by
    ext k
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rw [CFT.ReducedDiracZeroMode.monopoleL2_iff, abs_neg]
    intro h
    have hge := half_integer_abs_ge k
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hempty' : {k : ℤ |
      CFT.ReducedDiracZeroMode.monopoleL2 ((k : ℝ) + 1 / 2)
        (-(n : ℝ))} = ∅ := by
    ext k
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rw [CFT.ReducedDiracZeroMode.monopoleL2_iff]
    intro h
    have hge := half_integer_abs_ge k
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  constructor
  · unfold reducedIndex
    simp only [hint.1, hempty, Set.ncard_empty, Nat.cast_zero, sub_zero,
      Set.ncard_coe_Finset]
    exact_mod_cast hint.2.1
  · have hsecond : {k : ℤ |
        CFT.ReducedDiracZeroMode.monopoleL2 (-((k : ℝ) + 1 / 2))
          (-(-(n : ℝ)))}
        = ↑(Finset.Ico (-(n : ℤ)) n) := by
      simp only [neg_neg]
      exact hnegint.1
    unfold reducedIndex
    simp only [hempty', hsecond, Set.ncard_empty, Nat.cast_zero, zero_sub,
      Set.ncard_coe_Finset]
    rw [hint.2.1]
    push_cast
    ring

/-- 有限次元空間上の線形作用素の指数
    `dim ker D - dim coker D`。余核の次元は
    `dim F - dim range D` と書く。 -/
noncomputable def fredholmIndex {𝕜 E F : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (D : E →ₗ[𝕜] F) : ℤ :=
  (Module.finrank 𝕜 (LinearMap.ker D) : ℤ)
    - ((Module.finrank 𝕜 F : ℤ)
      - Module.finrank 𝕜 (LinearMap.range D))

/-- 有限次元では指数は空間の次元の差に等しい。階数・退化次数の
    定理の帰結である。 -/
theorem fredholmIndex_eq_finrank_sub {𝕜 E F : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (D : E →ₗ[𝕜] F) :
    fredholmIndex D
      = (Module.finrank 𝕜 E : ℤ) - Module.finrank 𝕜 F := by
  unfold fredholmIndex
  have h := D.finrank_range_add_finrank_ker
  have h' : (Module.finrank 𝕜 (LinearMap.range D) : ℤ)
      + Module.finrank 𝕜 (LinearMap.ker D)
      = Module.finrank 𝕜 E := by exact_mod_cast h
  omega

/-- 余核の次元が随伴作用素の核の次元に一致するという同定のもと
    では、指数は二つの核の次元の差である。同定そのものは仮定と
    して型に明示する。 -/
theorem fredholmIndex_eq_ker_sub_ker {𝕜 E F : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F]
    (D : E →ₗ[𝕜] F) (D' : F →ₗ[𝕜] E)
    (hadj : (Module.finrank 𝕜 (LinearMap.ker D') : ℤ)
      = (Module.finrank 𝕜 F : ℤ)
        - Module.finrank 𝕜 (LinearMap.range D)) :
    fredholmIndex D
      = (Module.finrank 𝕜 (LinearMap.ker D) : ℤ)
        - Module.finrank 𝕜 (LinearMap.ker D') := by
  unfold fredholmIndex
  rw [← hadj]

/-- 核と余核の次元が与えられれば、指数はその差である。 -/
theorem fredholmIndex_of_dims {𝕜 E F : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (D : E →ₗ[𝕜] F) {a : ℕ} {b : ℤ}
    (hker : Module.finrank 𝕜 (LinearMap.ker D) = a)
    (hcoker : (Module.finrank 𝕜 F : ℤ)
      - Module.finrank 𝕜 (LinearMap.range D) = b) :
    fredholmIndex D = (a : ℤ) - b := by
  unfold fredholmIndex
  rw [hker, hcoker]

/-- 種類：定理（指数の同定）。
    強さ：核の次元が `L²` ラベルの個数に一致し、余核が消える
    という同定を仮定として型に明示する範囲での主張。
    仮定：半整数電荷では核の次元が `2n + 1`、整数電荷では
    `2n` であり、余核の次元が `0` であること。
    結論：Fredholm 指数は還元模型の指数に等しい。 -/
theorem index_identification {𝕜 E F : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (D : E →ₗ[𝕜] F) (n : ℕ)
    (hcoker : (Module.finrank 𝕜 F : ℤ)
      - Module.finrank 𝕜 (LinearMap.range D) = 0) :
    (Module.finrank 𝕜 (LinearMap.ker D) = 2 * n + 1
        → fredholmIndex D = reducedIndex 0 ((n : ℝ) + 1 / 2))
      ∧ (Module.finrank 𝕜 (LinearMap.ker D) = 2 * n
        → fredholmIndex D = reducedIndex (1 / 2) (n : ℝ)) := by
  constructor
  · intro hker
    rw [fredholmIndex_of_dims D hker hcoker,
      (reducedIndex_half_charge n).1]
    push_cast
    ring
  · intro hker
    rw [fredholmIndex_of_dims D hker hcoker,
      (reducedIndex_integer_charge n).1]
    push_cast
    ring

/-! ### 半径スケーリングと有効質量 `m = W / r` の係数 -/

/-- 半径 `r` の球面上の角方向作用素。単位球面上の作用素を
    `1 / r` 倍にスケールしたものである。 -/
noncomputable def scaledAngularOperator (r : ℝ)
    (D : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun θ => (1 / r) * D u θ

/-- 半径が消えなければ、スケールしても核は変わらない。ゼロ
    モードの存在は半径によらない。 -/
theorem scaledAngularOperator_kernel {r : ℝ} (hr : r ≠ 0)
    (D : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ) :
    scaledAngularOperator r D u = 0 ↔ D u = 0 := by
  constructor
  · intro h
    funext θ
    have hθ := congrFun h θ
    simp only [scaledAngularOperator, Pi.zero_apply] at hθ
    exact (mul_eq_zero.mp hθ).resolve_left (one_div_ne_zero hr)
  · intro h
    funext θ
    simp only [scaledAngularOperator, Pi.zero_apply]
    rw [show D u θ = 0 from congrFun h θ, mul_zero]

/-- 角方向の固有値は半径 `r` の球面上で `1 / r` 倍になる。
    固有値が `W` のモードは、2 次元側では質量項 `W / r` を
    与える。 -/
theorem scaledAngularOperator_eigenvalue {r lam : ℝ}
    (D : (ℝ → ℝ) → (ℝ → ℝ)) (u : ℝ → ℝ)
    (h : ∀ θ, D u θ = lam * u θ) :
    ∀ θ, scaledAngularOperator r D u θ = (lam / r) * u θ := by
  intro θ
  unfold scaledAngularOperator
  rw [h θ]
  ring

/-- 係数 `c` をもつ有効質量 `c W / r`。係数が `1` のとき通常の
    形 `m = W / r` になる。 -/
noncomputable def effectiveMass (c : ℝ) (W r : ℝ → ℝ) : ℝ → ℝ :=
  fun χ => c * W χ / r χ

theorem effectiveMass_one (W r : ℝ → ℝ) :
    effectiveMass 1 W r
      = CFT.ReducedDiracZeroMode.sphericalMass W r := by
  funext χ
  simp [effectiveMass, CFT.ReducedDiracZeroMode.sphericalMass]

theorem effectiveMass_apply (c : ℝ) (W r : ℝ → ℝ) (χ : ℝ) :
    effectiveMass c W r χ = c * W χ / r χ :=
  rfl

/-- 半径を `λ` 倍すると有効質量は `1 / λ` 倍になる。質量が
    半径の逆数に比例することの表れである。 -/
theorem effectiveMass_scaling (c : ℝ) (W r : ℝ → ℝ) (lam χ : ℝ) :
    effectiveMass c W (fun t => lam * r t) χ
      = effectiveMass c W r χ / lam := by
  unfold effectiveMass
  rw [div_div, mul_comm (r χ) lam]

/-- `W = 0` の場所では、係数によらず有効質量は消える。 -/
theorem effectiveMass_zero_W (c : ℝ) (r : ℝ → ℝ) :
    effectiveMass c 0 r = 0 := by
  funext χ
  simp [effectiveMass]

/-- 有効質量の形がすべての `W`、`r` で `W / r` に一致すれば、
    係数は `1` である。 -/
theorem coefficient_eq_one_of_mass_form {c : ℝ}
    (h : ∀ W r : ℝ, r ≠ 0 → c * W / r = W / r) :
    c = 1 := by
  have h1 := h 1 1 one_ne_zero
  simpa using h1

/-- 種類：定理（帽子の条件による係数の決定）。
    強さ：質量を `c cot χ` と置いた上での主張。帽子で
    `W = cos χ`、`r = sin χ` であることの同定は、質量の形と
    して型に明示する。
    仮定：相方のポテンシャル `m² + m'` が、帽子のすべての点で
    自由な値 `-1` に等しいこと。
    結論：係数は `c = 1` である。すなわち有効質量は
    `m = W / r` であり、帽子では `m = cot χ` になる。赤道
    `χ = π / 2` では質量が消えてポテンシャルは `-c` になる
    ことから決まる。 -/
theorem coefficient_eq_one_of_cap_partner {c : ℝ}
    (h : ∀ χ : ℝ, sin χ ≠ 0 →
      (c * cos χ / sin χ) ^ 2
        + deriv (fun t => c * cos t / sin t) χ = -1) :
    c = 1 := by
  have hs : sin (π / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    norm_num
  have hderiv : deriv (fun t => c * cos t / sin t) (π / 2) = -c := by
    have hfun : (fun t => c * cos t / sin t)
        = (fun t => c * (cos t / sin t)) :=
      funext fun t => by ring
    rw [hfun]
    have hder := ((CFT.CapDiracPartner.cot_deriv hs).const_mul c).deriv
    rw [hder, Real.sin_pi_div_two]
    norm_num
  have hcap := h (π / 2) hs
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hderiv] at hcap
  simp at hcap
  linarith

/-! ### 見出しの組立て -/

/-- 種類：組立て定理（球面 Dirac 還元の見出し）。
    強さ：還元模型の範囲での主張。球面上の Dirac 作用素が還元
    模型に一致すること、核・余核の次元がラベルの個数に一致
    すること、幾何の量の同定は、仮定として型に明示する。
    仮定：帽子で相方のポテンシャルが自由な値 `-1` になること、
    帽子で `W = cos χ`、`r = sin χ`、首で `W = 0` であること。
    結論：有効質量の係数は `1` で質量は `m = W / r` になり、
    帽子では `cot χ`、首では消える。磁気量子数は周期性から
    整数へ、反周期性から半整数へ量子化され、単極子電荷は
    `2q` が整数になる。最低の準位は `j = |q| - 1/2`、縮退度は
    `2|q| = 2j + 1` であり、還元模型の指数は半整数電荷で
    `2n + 1`、整数電荷で `2n`、首の電荷 `q = 1/2` で `1` で
    ある。ゼロモードは存在して定数倍を除いて一意であり、他方の
    分岐にはない。 -/
theorem sphere_reduction_headline (n : ℕ) (c : ℝ)
    (W r W' r' : ℝ → ℝ)
    (hc : ∀ χ : ℝ, sin χ ≠ 0 →
      (c * cos χ / sin χ) ^ 2
        + deriv (fun t => c * cos t / sin t) χ = -1)
    (hW : W = cos) (hr : r = sin) (hW' : W' = 0) :
    c = 1
      ∧ effectiveMass c W r
          = CFT.ReducedDiracZeroMode.capMass
      ∧ effectiveMass c W' r' = 0
      ∧ (∀ (m θ : ℝ) (u : ℝ → ℂ), u θ ≠ 0 →
          ((∀ φ : ℝ, azimuthalMode m u θ (φ + 2 * π)
              = azimuthalMode m u θ φ)
            ↔ ∃ k : ℤ, m = k))
      ∧ (∀ (m θ : ℝ) (u : ℝ → ℂ), u θ ≠ 0 →
          ((∀ φ : ℝ, azimuthalMode m u θ (φ + 2 * π)
              = -azimuthalMode m u θ φ)
            ↔ ∃ k : ℤ, m = k + 1 / 2))
      ∧ (∀ (q θ : ℝ) (u : ℝ → ℂ), u θ ≠ 0 →
          ((∀ φ : ℝ, azimuthalMode (2 * q) u θ (φ + 2 * π)
              = azimuthalMode (2 * q) u θ φ)
            ↔ (∃ k : ℤ, 2 * q = k) ∧ ∃ k : ℤ, q = k / 2))
      ∧ lowestJ ((n : ℝ) + 1 / 2) = n
      ∧ 2 * |(n : ℝ) + 1 / 2| = 2 * n + 1
      ∧ reducedIndex 0 ((n : ℝ) + 1 / 2) = 2 * (n : ℤ) + 1
      ∧ reducedIndex (1 / 2) (n : ℝ) = 2 * (n : ℤ)
      ∧ reducedIndex 0 (1 / 2 : ℝ) = 1
      ∧ lowestJ (1 / 2 : ℝ) = 0
      ∧ 2 * |(1 / 2 : ℝ)| = 1
      ∧ (∃ u : ℝ → ℝ,
          (∀ θ ∈ Ioo 0 π,
            HasDerivAt u
              (CFT.DiracEigenId.monopoleV 0 (1 / 2) θ * u θ) θ)
          ∧ u (π / 2) ≠ 0
          ∧ CFT.ReducedDiracZeroMode.monopoleL2 0 (1 / 2)
          ∧ ∀ v : ℝ → ℝ,
              (∀ θ ∈ Ioo 0 π,
                HasDerivAt v
                  (CFT.DiracEigenId.monopoleV 0 (1 / 2) θ * v θ)
                  θ) →
              ∃! c : ℝ, ∀ θ ∈ Ioo 0 π, v θ = c * u θ)
      ∧ ∀ m : ℝ,
          ¬ CFT.ReducedDiracZeroMode.monopoleL2 (-m) (-(1 / 2)) := by
  have hc1 : c = 1 := coefficient_eq_one_of_cap_partner hc
  subst hc1
  subst hW
  subst hr
  subst hW'
  refine ⟨rfl, ?_, effectiveMass_zero_W 1 r',
    fun m θ u hu => azimuthalMode_periodic_iff hu,
    fun m θ u hu => azimuthalMode_antiperiodic_iff hu,
    fun q θ u hu => dirac_charge_quantization hu,
    (lowestJ_half_charge n).1, (lowestJ_half_charge n).2.2.1,
    (reducedIndex_half_charge n).1,
    (reducedIndex_integer_charge n).1, ?_, ?_, ?_,
    zero_mode_exists_unique 0 (1 / 2) (by norm_num),
    fun m => opposite_branch_no_zero_mode (by norm_num) m⟩
  · rw [effectiveMass_one]
    rfl
  · have h := (reducedIndex_half_charge 0).1
    simpa using h
  · unfold lowestJ
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num
  · rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num

end CFT.DiracSphereReduction
