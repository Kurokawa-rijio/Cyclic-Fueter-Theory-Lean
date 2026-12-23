/-
  単極子のゼロモードと帽子の Dirac 固有値の同定の推論段

  単極子については、還元された一階方程式 `u' = V u`
  （`V = (m + q cos θ) / sin θ`）の厳密解について二階の形を
  取り出す。`V' = -(q + m cos θ) / sin² θ` であり、厳密解は
  `-d²/dθ² + V² + V'` の固有値 `0` の固有関数である点ごとの
  微分方程式を満たす。他方の分岐は `V² - V'` に対して同じ形を
  満たす。さらに負の電荷 `q = -n`、`q = -(n + 1/2)` の場合に、
  他方の分岐の `L²` な厳密解がそれぞれ `2n` 個、`2n + 1` 個
  （いずれも `2|q|` 個）あることと、`q ≤ -1/2` では正の分岐に
  両端で `L²` な解がないことを示す。これによりカイラリティの
  符号が電荷の符号で決まることが、還元された方程式の範囲では
  両符号についてそろう。

  帽子については、固有値の公式が与えられた上での帰結を取り出す。
  ヘッジホッグの固有値は `λ` の狭義単調減少関数で、零点は
  `λ = 1/2` のみ、両端 `λ = 0, 1` の値は `±3/2` である。
  三重項の固有値は `λ + 3/2` で、`0 ≤ λ ≤ 1` では消えない。
  自由な場合の公式からは `±(n + 3/2)`（`n : ℕ`）の列挙と
  下限 `3/2` が出る。`j = 1/2` の行列については特性式だけでなく
  固有ベクトル `(1, 1)`、`(1, -1)` と固有値 `±√3` を与える。

  ここでは、球面上の Dirac 作用素の二乗が還元された二階作用素に
  一致すること、磁気量子数 `m` の量子化がスピノル束の一価性から
  出ること、ゼロモードの完全性（数え上げたもの以外の不存在）、
  分岐と `γ⁵` の固有値としてのカイラリティの同定は扱わない。
  帽子については、共形不変性、`D_λ = 2σ·(K + λT) + 3/2` の構成、
  表現への分解の完全性と重複度、`j = 1/2` の行列が作用素の
  制限であることの導出は扱わない。これらの同定は、必要な箇所では
  定理の仮定として明示する。
-/
import CFT.Quantum.MonopoleZeroModes
import CFT.Quantum.ZeroModeL2Condition
import CFT.Quantum.FermionDiracSpectrum
import Mathlib.Data.Matrix.Notation

open Real Set MeasureTheory

namespace CFT.DiracEigenId

/-- 還元された一階方程式の係数 `V = (m + q cos θ) / sin θ` -/
noncomputable def monopoleV (m q θ : ℝ) : ℝ := (m + q * cos θ) / sin θ

/-- 厳密解 `u(θ) = tan(θ/2)^m sin(θ)^q` -/
noncomputable def monopoleU (m q θ : ℝ) : ℝ := tan (θ / 2) ^ m * sin θ ^ q

/-- 二階作用素 `-d²/dθ² + V² + V'` のポテンシャル `V² + V'` -/
noncomputable def monopolePotentialPlus (m q θ : ℝ) : ℝ :=
  (monopoleV m q θ) ^ 2 - (q + m * cos θ) / sin θ ^ 2

/-- 二階作用素 `-d²/dθ² + V² - V'` のポテンシャル `V² - V'` -/
noncomputable def monopolePotentialMinus (m q θ : ℝ) : ℝ :=
  (monopoleV m q θ) ^ 2 + (q + m * cos θ) / sin θ ^ 2

/-- 種類：補題（係数 `V` の微分）。
    強さ：`0 < θ < π` での点ごとの微分の値である。
    仮定：`0 < θ < π`。
    結論：`V' = -(q + m cos θ) / sin² θ` -/
theorem monopoleV_hasDerivAt (m q θ : ℝ) (h0 : 0 < θ) (hπ : θ < π) :
    HasDerivAt (monopoleV m q) (-(q + m * cos θ) / sin θ ^ 2) θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hnum : HasDerivAt (fun t => m + q * cos t) (0 + q * (-sin θ)) θ :=
    (hasDerivAt_const θ m).add ((hasDerivAt_cos θ).const_mul q)
  have h := hnum.div (hasDerivAt_sin θ) hs
  refine h.congr_deriv ?_
  congr 1
  have hsc := sin_sq_add_cos_sq θ
  linear_combination -q * hsc

/-- 種類：組立て定理（厳密解は二階作用素の固有値 `0` の固有関数）。
    強さ：一階方程式 `u' = V u` と `V` の微分から
    `u'' = (V² + V') u` を取り出す点ごとの主張である。
    球面上の Dirac 作用素の二乗との同定は含めない。
    仮定：`0 < θ < π`。
    結論：`u'` の微分はポテンシャル `V² + V'` と `u` の積に等しい -/
theorem monopole_zero_mode_second_order (m q θ : ℝ) (h0 : 0 < θ) (hπ : θ < π) :
    HasDerivAt (fun t => monopoleV m q t * monopoleU m q t)
      (monopolePotentialPlus m q θ * monopoleU m q θ) θ := by
  have hV := monopoleV_hasDerivAt m q θ h0 hπ
  have hU : HasDerivAt (monopoleU m q) (monopoleV m q θ * monopoleU m q θ) θ :=
    CFT.AlphaCompleteD.zero_mode m q θ h0 hπ
  have h := hV.mul hU
  refine h.congr_deriv ?_
  unfold monopolePotentialPlus
  ring

/-- 種類：組立て定理（他方の分岐は符号を変えたポテンシャルの固有関数）。
    強さ：他方の分岐 `tan(θ/2)^{-m} sin(θ)^{-q}` について
    二階の形 `v'' = (V² - V') v` を取り出す点ごとの主張である。
    カイラリティとの同定は含めない。
    仮定：`0 < θ < π`。
    結論：`v'` の微分はポテンシャル `V² - V'` と `v` の積に等しい -/
theorem monopole_other_second_order (m q θ : ℝ) (h0 : 0 < θ) (hπ : θ < π) :
    HasDerivAt (fun t => monopoleV (-m) (-q) t * monopoleU (-m) (-q) t)
      (monopolePotentialMinus m q θ * monopoleU (-m) (-q) θ) θ := by
  have h := monopole_zero_mode_second_order (-m) (-q) θ h0 hπ
  refine h.congr_deriv ?_
  unfold monopolePotentialPlus monopolePotentialMinus monopoleV
  ring

/-- 種類：組立て定理（負の電荷では正の分岐に `L²` 解がない）。
    強さ：両端の半区間での可積分性で表した `L²` 条件に対する主張。
    仮定：`q ≤ -1/2`。
    結論：任意の `m` について、正の分岐の厳密解の二乗は
    両端で同時に可積分にはならない -/
theorem monopole_plus_branch_not_L2_of_nonpos (q : ℝ) (hq : q ≤ -1 / 2) (m : ℝ) :
    ¬ (IntegrableOn (fun θ => (tan (θ / 2) ^ m * sin θ ^ q) ^ 2)
          (Ioo 0 (π / 2))
        ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ m
            * sin (π - φ) ^ q) ^ 2)
          (Ioo 0 (π / 2))) := by
  intro h
  have hcond := (CFT.ZeroModeL2.zero_mode_L2 m q).mp h
  have hnn := abs_nonneg m
  linarith

/-- 種類：組立て定理（負の整数電荷のゼロモード）。
    強さ：`q = -n`（`n : ℕ`）で、他方の分岐の許される `m` が
    半整数 `k + 1/2`（`-n ≤ k < n`）に限ることは型の側の列挙として
    与える。`m` の量子化そのもの、縮退度との同定は含めない。
    仮定：なし。
    結論：許される `k` は `2n` 個で、その個数は `2|q|` に等しく、
    各 `k` について `tan(θ/2)^{-(k+1/2)} sin(θ)^n` は還元された
    一階方程式を満たし、その二乗は両端で可積分である -/
theorem zero_modes_negative_integer_charge (n : ℕ) :
    (Finset.Ico (-(n : ℤ)) n).card = 2 * n
      ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |-(n : ℝ)|
      ∧ ∀ k ∈ Finset.Ico (-(n : ℤ)) n,
          (∀ θ : ℝ, 0 < θ → θ < π →
            HasDerivAt (fun θ => tan (θ / 2) ^ (-((k : ℝ) + 1 / 2)) * sin θ ^ (n : ℝ))
              ((-((k : ℝ) + 1 / 2) + (n : ℝ) * cos θ) / sin θ
                * (tan (θ / 2) ^ (-((k : ℝ) + 1 / 2)) * sin θ ^ (n : ℝ))) θ)
          ∧ IntegrableOn
              (fun θ => (tan (θ / 2) ^ (-((k : ℝ) + 1 / 2)) * sin θ ^ (n : ℝ)) ^ 2)
              (Ioo 0 (π / 2))
          ∧ IntegrableOn
              (fun φ => (tan ((π - φ) / 2) ^ (-((k : ℝ) + 1 / 2))
                * sin (π - φ) ^ (n : ℝ)) ^ 2)
              (Ioo 0 (π / 2)) := by
  refine ⟨CFT.AlphaCompleteD.count_integer_charge n, ?_, ?_⟩
  · rw [CFT.AlphaCompleteD.count_integer_charge n]
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hadm : |-((k : ℝ) + 1 / 2)| < (n : ℝ) + 1 / 2 := by
      rw [abs_neg]
      exact (CFT.AlphaCompleteD.admissible_half n k).mpr hk
    have hL2 := (CFT.ZeroModeL2.zero_mode_L2 (-((k : ℝ) + 1 / 2)) (n : ℝ)).mpr hadm
    exact ⟨fun θ h0 hπ =>
      CFT.AlphaCompleteD.zero_mode (-((k : ℝ) + 1 / 2)) (n : ℝ) θ h0 hπ,
      hL2.1, hL2.2⟩

/-- 種類：組立て定理（負の半整数電荷のゼロモード）。
    強さ：`q = -(n + 1/2)`（`n : ℕ`）で、他方の分岐の許される `m` が
    整数 `k`（`-n ≤ k ≤ n`）に限ることは型の側の列挙として与える。
    `m` の量子化そのもの、縮退度との同定は含めない。
    仮定：なし。
    結論：許される `k` は `2n + 1` 個で、その個数は `2|q|` に等しく、
    各 `k` について `tan(θ/2)^{-k} sin(θ)^{n+1/2}` は還元された
    一階方程式を満たし、その二乗は両端で可積分である -/
theorem zero_modes_negative_half_charge (n : ℕ) :
    (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1
      ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ) = 2 * |-((n : ℝ) + 1 / 2)|
      ∧ ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
          (∀ θ : ℝ, 0 < θ → θ < π →
            HasDerivAt (fun θ => tan (θ / 2) ^ (-(k : ℝ)) * sin θ ^ ((n : ℝ) + 1 / 2))
              ((-(k : ℝ) + ((n : ℝ) + 1 / 2) * cos θ) / sin θ
                * (tan (θ / 2) ^ (-(k : ℝ)) * sin θ ^ ((n : ℝ) + 1 / 2))) θ)
          ∧ IntegrableOn
              (fun θ => (tan (θ / 2) ^ (-(k : ℝ)) * sin θ ^ ((n : ℝ) + 1 / 2)) ^ 2)
              (Ioo 0 (π / 2))
          ∧ IntegrableOn
              (fun φ => (tan ((π - φ) / 2) ^ (-(k : ℝ))
                * sin (π - φ) ^ ((n : ℝ) + 1 / 2)) ^ 2)
              (Ioo 0 (π / 2)) := by
  refine ⟨CFT.AlphaCompleteD.count_half_charge n, ?_, ?_⟩
  · rw [CFT.AlphaCompleteD.count_half_charge n]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (-(n : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hadm : |-(k : ℝ)| < ((n : ℝ) + 1 / 2) + 1 / 2 := by
      rw [abs_neg, abs_lt]
      constructor <;> linarith
    have hL2 := (CFT.ZeroModeL2.zero_mode_L2 (-(k : ℝ)) ((n : ℝ) + 1 / 2)).mpr hadm
    exact ⟨fun θ h0 hπ =>
      CFT.AlphaCompleteD.zero_mode (-(k : ℝ)) ((n : ℝ) + 1 / 2) θ h0 hπ,
      hL2.1, hL2.2⟩

/-- 種類：組立て定理（同定を仮定した整数電荷の数え上げ）。
    強さ：述語 `IsZeroMode` が還元された一階方程式と両端の
    `L²` 条件に一致するという同定を仮定として与える。
    その同定そのものと、半整数でない `m` の排除は含めない。
    仮定：上記の同定（`q = n`）。
    結論：半整数のラベル `k + 1/2` のうちゼロモードであるものは
    ちょうど `-n ≤ k < n` で、その個数は `2n = 2|q|` である -/
theorem vii7_integer_charge_of_identification (n : ℕ) (IsZeroMode : ℝ → Prop)
    (hId : ∀ m : ℝ, IsZeroMode m ↔
      ((∀ θ : ℝ, 0 < θ → θ < π →
          HasDerivAt (fun θ => tan (θ / 2) ^ m * sin θ ^ (n : ℝ))
            ((m + (n : ℝ) * cos θ) / sin θ
              * (tan (θ / 2) ^ m * sin θ ^ (n : ℝ))) θ)
        ∧ IntegrableOn (fun θ => (tan (θ / 2) ^ m * sin θ ^ (n : ℝ)) ^ 2)
            (Ioo 0 (π / 2))
        ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ m
            * sin (π - φ) ^ (n : ℝ)) ^ 2) (Ioo 0 (π / 2)))) :
    {k : ℤ | IsZeroMode ((k : ℝ) + 1 / 2)} = ↑(Finset.Ico (-(n : ℤ)) n)
      ∧ (Finset.Ico (-(n : ℤ)) n).card = 2 * n
      ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |(n : ℝ)| := by
  refine ⟨?_, CFT.AlphaCompleteD.count_integer_charge n, ?_⟩
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico]
    rw [hId ((k : ℝ) + 1 / 2)]
    constructor
    · intro h
      have hadm := (CFT.ZeroModeL2.zero_mode_L2 ((k : ℝ) + 1 / 2) (n : ℝ)).mp
        ⟨h.2.1, h.2.2⟩
      exact (CFT.AlphaCompleteD.admissible_half n k).mp hadm
    · intro hk
      have hadm : |((k : ℝ) + 1 / 2)| < (n : ℝ) + 1 / 2 :=
        (CFT.AlphaCompleteD.admissible_half n k).mpr hk
      have hL2 := (CFT.ZeroModeL2.zero_mode_L2 ((k : ℝ) + 1 / 2) (n : ℝ)).mpr hadm
      exact ⟨fun θ h0 hπ =>
        CFT.AlphaCompleteD.zero_mode ((k : ℝ) + 1 / 2) (n : ℝ) θ h0 hπ,
        hL2.1, hL2.2⟩
  · rw [CFT.AlphaCompleteD.count_integer_charge n]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]

/-- 種類：組立て定理（同定を仮定した負の整数電荷の数え上げ）。
    強さ：述語 `IsZeroMode` が他方の分岐の還元された一階方程式と
    両端の `L²` 条件に一致するという同定を仮定として与える。
    その同定そのものと、半整数でない `m` の排除は含めない。
    仮定：上記の同定（`q = -n`、他方の分岐）。
    結論：半整数のラベル `k + 1/2` のうちゼロモードであるものは
    ちょうど `-n ≤ k < n` で、その個数は `2n = 2|q|` である -/
theorem vii7_negative_integer_charge_of_identification (n : ℕ)
    (IsZeroMode : ℝ → Prop)
    (hId : ∀ m : ℝ, IsZeroMode m ↔
      ((∀ θ : ℝ, 0 < θ → θ < π →
          HasDerivAt (fun θ => tan (θ / 2) ^ (-m) * sin θ ^ (n : ℝ))
            ((-m + (n : ℝ) * cos θ) / sin θ
              * (tan (θ / 2) ^ (-m) * sin θ ^ (n : ℝ))) θ)
        ∧ IntegrableOn (fun θ => (tan (θ / 2) ^ (-m) * sin θ ^ (n : ℝ)) ^ 2)
            (Ioo 0 (π / 2))
        ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ (-m)
            * sin (π - φ) ^ (n : ℝ)) ^ 2) (Ioo 0 (π / 2)))) :
    {k : ℤ | IsZeroMode ((k : ℝ) + 1 / 2)} = ↑(Finset.Ico (-(n : ℤ)) n)
      ∧ (Finset.Ico (-(n : ℤ)) n).card = 2 * n
      ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |-(n : ℝ)| := by
  refine ⟨?_, CFT.AlphaCompleteD.count_integer_charge n, ?_⟩
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico]
    rw [hId ((k : ℝ) + 1 / 2)]
    constructor
    · intro h
      have hadm := (CFT.ZeroModeL2.zero_mode_L2 (-((k : ℝ) + 1 / 2)) (n : ℝ)).mp
        ⟨h.2.1, h.2.2⟩
      rw [abs_neg] at hadm
      exact (CFT.AlphaCompleteD.admissible_half n k).mp hadm
    · intro hk
      have hadm : |-((k : ℝ) + 1 / 2)| < (n : ℝ) + 1 / 2 := by
        rw [abs_neg]
        exact (CFT.AlphaCompleteD.admissible_half n k).mpr hk
      have hL2 := (CFT.ZeroModeL2.zero_mode_L2 (-((k : ℝ) + 1 / 2)) (n : ℝ)).mpr hadm
      exact ⟨fun θ h0 hπ =>
        CFT.AlphaCompleteD.zero_mode (-((k : ℝ) + 1 / 2)) (n : ℝ) θ h0 hπ,
        hL2.1, hL2.2⟩
  · rw [CFT.AlphaCompleteD.count_integer_charge n]
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]

/-- 種類：組立て定理（同定を仮定したヘッジホッグ固有値）。
    強さ：固有値 `E λ` が公式 `2λ(0 - 3/4 - 3/4) + 3/2` に
    一致するという同定を仮定として与える。作用素の構成と
    一重項への制限の導出、重複度は含めない。
    仮定：上記の同定。
    結論：`E λ = -(3/2)(2λ - 1)` で、零点は `λ = 1/2` のみ、
    `E` は狭義単調減少、`E 0 = 3/2`、`E 1 = -3/2`、
    `|E λ| = (3/2)|2λ - 1|` である -/
theorem xv20_hedgehog_of_identification (E : ℝ → ℝ)
    (hE : ∀ lam : ℝ, E lam = 2 * lam * (0 - 3 / 4 - 3 / 4) + 3 / 2) (lam : ℝ) :
    (E lam = 0 ↔ lam = 1 / 2) ∧ StrictAnti E ∧ E 0 = 3 / 2 ∧ E 1 = -3 / 2
      ∧ E lam = -(3 / 2) * (2 * lam - 1)
      ∧ |E lam| = (3 / 2) * |2 * lam - 1| := by
  have hform : ∀ x : ℝ, E x = -(3 / 2) * (2 * x - 1) := fun x => by
    rw [hE x]
    exact CFT.FER.fer_hedgehog x
  refine ⟨?_, ?_, by rw [hform]; norm_num, by rw [hform]; norm_num,
    hform lam, ?_⟩
  · rw [hform lam]
    constructor
    · intro h
      linarith
    · intro h
      rw [h]
      norm_num
  · intro a b hab
    rw [hform a, hform b]
    linarith
  · rw [hform lam, abs_mul]
    norm_num

/-- 種類：組立て定理（同定を仮定した三重項固有値）。
    強さ：固有値 `T λ` が公式 `2λ(2 - 3/4 - 3/4) + 3/2` に
    一致するという同定を仮定として与える。作用素の構成と
    三重項への制限の導出、重複度は含めない。
    仮定：上記の同定。
    結論：`T λ = λ + 3/2` で、`T (1/2) = 2`、
    `0 ≤ λ ≤ 1` では `3/2 ≤ T λ ≤ 5/2` となり消えない -/
theorem xv20_triplet_of_identification (T : ℝ → ℝ)
    (hT : ∀ lam : ℝ, T lam = 2 * lam * (2 - 3 / 4 - 3 / 4) + 3 / 2) :
    (∀ lam : ℝ, T lam = lam + 3 / 2) ∧ T (1 / 2) = 2
      ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
          3 / 2 ≤ T lam ∧ T lam ≤ 5 / 2 ∧ T lam ≠ 0 := by
  have hform : ∀ x : ℝ, T x = x + 3 / 2 := fun x => by
    rw [hT x]
    exact CFT.FER.fer_triplet x
  refine ⟨hform, by rw [hform]; norm_num, ?_⟩
  intro lam h0 h1
  rw [hform lam]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- 種類：組立て定理（自由な場合のスペクトルの列挙と下限）。
    強さ：二つの固有値公式の代入である。モードの数え方、
    重複度、スペクトルの完全性は含めない。
    仮定：なし。`n : ℕ`。
    結論：正の公式は `j = n/2` で `n + 3/2`、負の公式は
    `j = (n+1)/2` で `-(n + 3/2)` を与え、絶対値はどちらも
    `3/2` 以上である -/
theorem xv20_free_spectrum_enumeration (n : ℕ) :
    2 * (((n : ℝ) / 2 + 1 / 2) * ((n : ℝ) / 2 + 3 / 2)
        - ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - 3 / 4) + 3 / 2 = (n : ℝ) + 3 / 2
      ∧ 2 * ((((n : ℝ) + 1) / 2 - 1 / 2) * (((n : ℝ) + 1) / 2 + 1 / 2)
          - ((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2 + 1) - 3 / 4) + 3 / 2
        = -((n : ℝ) + 3 / 2)
      ∧ 3 / 2 ≤ |2 * (((n : ℝ) / 2 + 1 / 2) * ((n : ℝ) / 2 + 3 / 2)
          - ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - 3 / 4) + 3 / 2|
      ∧ 3 / 2 ≤ |2 * ((((n : ℝ) + 1) / 2 - 1 / 2) * (((n : ℝ) + 1) / 2 + 1 / 2)
          - ((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2 + 1) - 3 / 4) + 3 / 2| := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CFT.FER.fer_free_plus]
    ring
  · rw [CFT.FER.fer_free_minus]
    ring
  · have hnn : (0 : ℝ) ≤ 2 * ((n : ℝ) / 2) + 3 / 2 := by linarith
    rw [CFT.FER.fer_free_plus, abs_of_nonneg hnn]
    linarith
  · have hnp : -(2 * (((n : ℝ) + 1) / 2) + 1 / 2) ≤ 0 := by linarith
    rw [CFT.FER.fer_free_minus, abs_of_nonpos hnp]
    linarith

/-- 種類：組立て定理（`j = 1/2` の行列の固有ベクトル）。
    強さ：行列 `[[0, √3], [√3, 0]]` そのものに対する主張。
    その行列が Dirac 作用素の制限であることの導出は含めない。
    仮定：なし。
    結論：`(1, 1)` は固有値 `√3`、`(1, -1)` は固有値 `-√3` の
    固有ベクトルで、どちらも零ベクトルではない -/
theorem xv20_j_half_eigenvectors :
    Matrix.mulVec !![0, Real.sqrt 3; Real.sqrt 3, 0] ![1, 1]
        = Real.sqrt 3 • ![1, 1]
      ∧ Matrix.mulVec !![0, Real.sqrt 3; Real.sqrt 3, 0] ![1, -1]
        = (-Real.sqrt 3) • ![1, -1]
      ∧ (![1, 1] : Fin 2 → ℝ) ≠ 0 ∧ (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0

/-- 種類：組立て定理（同定を仮定した `j = 1/2` の固有ベクトル）。
    強さ：行列 `M` が `[[0, √3], [√3, 0]]` に一致するという同定を
    仮定として与える。その同定の導出は含めない。
    仮定：`M = [[0, √3], [√3, 0]]`。
    結論：`(1, 1)`、` (1, -1)` はそれぞれ固有値 `√3`、`-√3` の
    固有ベクトルである -/
theorem xv20_j_half_of_identification (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = !![0, Real.sqrt 3; Real.sqrt 3, 0]) :
    Matrix.mulVec M ![1, 1] = Real.sqrt 3 • ![1, 1]
      ∧ Matrix.mulVec M ![1, -1] = (-Real.sqrt 3) • ![1, -1] := by
  rw [hM]
  exact ⟨xv20_j_half_eigenvectors.1, xv20_j_half_eigenvectors.2.1⟩

/-- 種類：組立て定理（帽子で列挙された部門の値の分離）。
    強さ：ヘッジホッグ、三重項、`j = 1/2` の公式の値を
    `λ = 1/2` で並べた主張である。部門の完全性は含めない。
    仮定：なし。
    結論：ヘッジホッグの値は `0`、三重項の値は `2` で、
    `-√3 < 0 < √3 < 2` である -/
theorem xv20_cap_sector_separation :
    2 * (1 / 2 : ℝ) * (0 - 3 / 4 - 3 / 4) + 3 / 2 = 0
      ∧ 2 * (1 / 2 : ℝ) * (2 - 3 / 4 - 3 / 4) + 3 / 2 = 2
      ∧ -Real.sqrt 3 < 0 ∧ 0 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, by linarith, hpos, ?_⟩
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)

end CFT.DiracEigenId
