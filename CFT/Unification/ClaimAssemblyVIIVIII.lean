/-
  単極子ゼロモード、楕円体の対称性の破れと内部 Dirac 核、
  ディラトン・アトラクター、WZW 準位の組立て。

  各定理は部品定理の結論が別の部品定理の仮定をみたす段、
  または中間変数の消去を一つの定理として書く。外部の同定
  （固有値公式、Lichnerowicz 公式、エントロピー関数の臨界点と
  運動方程式の同値、弦理論の関係式）は仮定として明示し、
  結論には含めない。
-/
import CFT.Quantum.MonopoleZeroModes
import CFT.Quantum.ZeroModeL2Condition
import CFT.Unification.S9ToPatiSalam
import CFT.Unification.GaugeStandardEmbedding
import CFT.Unification.StringAttractorDilaton
import CFT.Unification.WZWLevelObstruction

open Real Set MeasureTheory

namespace CFT.AssemblyVIIVIII

/-- VII.7 の部分（整数電荷の場合）。
    種類：組立て定理（厳密解・両端での L² 条件・数え上げの合成）。
    強さ：q = n（n : ℕ）で、許される m が半整数 k + 1/2
    （−n ≤ k < n）に限ることは型の側の列挙として与える。
    m の量子化そのもの、H² の固有値公式、縮退度との同定は
    含めない。L² 条件は両端の半区間 (0, π/2) と反射した
    変数での (0, π/2) に対する可積分性で表す。
    仮定：なし（n は任意の自然数）。
    結論：許される k は 2n 個で、その個数は 2|q|（q = n）に等しく、
    各 k について u(θ) = tan(θ/2)^(k+1/2) sin(θ)^n は
    u′ = ((k + 1/2 + n cos θ)/sin θ) u を (0, π) で満たし、
    u² は両端で可積分である。 -/
theorem zero_modes_integer_charge (n : ℕ) :
    (Finset.Ico (-(n : ℤ)) n).card = 2 * n
      ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |(n : ℝ)|
      ∧ ∀ k ∈ Finset.Ico (-(n : ℤ)) n,
          (∀ θ : ℝ, 0 < θ → θ < π →
            HasDerivAt (fun θ => tan (θ / 2) ^ ((k : ℝ) + 1 / 2) * sin θ ^ (n : ℝ))
              (((k : ℝ) + 1 / 2 + (n : ℝ) * cos θ) / sin θ
                * (tan (θ / 2) ^ ((k : ℝ) + 1 / 2) * sin θ ^ (n : ℝ))) θ)
          ∧ IntegrableOn
              (fun θ => (tan (θ / 2) ^ ((k : ℝ) + 1 / 2) * sin θ ^ (n : ℝ)) ^ 2)
              (Ioo 0 (π / 2))
          ∧ IntegrableOn
              (fun φ => (tan ((π - φ) / 2) ^ ((k : ℝ) + 1 / 2)
                * sin (π - φ) ^ (n : ℝ)) ^ 2)
              (Ioo 0 (π / 2)) := by
  refine ⟨CFT.AlphaCompleteD.count_integer_charge n, ?_, ?_⟩
  · rw [CFT.AlphaCompleteD.count_integer_charge n]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hadm : |((k : ℝ) + 1 / 2)| < (n : ℝ) + 1 / 2 :=
      (CFT.AlphaCompleteD.admissible_half n k).mpr hk
    have hL2 := (CFT.ZeroModeL2.zero_mode_L2 ((k : ℝ) + 1 / 2) (n : ℝ)).mpr hadm
    exact ⟨fun θ h0 hπ =>
      CFT.AlphaCompleteD.zero_mode ((k : ℝ) + 1 / 2) (n : ℝ) θ h0 hπ,
      hL2.1, hL2.2⟩

/-- VII.7 の部分（半整数電荷の場合）。
    種類：組立て定理（厳密解・両端での L² 条件・数え上げの合成）。
    強さ：q = n + 1/2（n : ℕ）で、許される m が整数 k
    （−n ≤ k ≤ n）に限ることは型の側の列挙として与える。
    m の量子化そのもの、H² の固有値公式、縮退度との同定は
    含めない。L² 条件の表し方は整数電荷の場合と同じ。
    仮定：なし（n は任意の自然数）。
    結論：許される k は 2n + 1 個で、その個数は 2|q|
    （q = n + 1/2）に等しく、各 k について
    u(θ) = tan(θ/2)^k sin(θ)^(n+1/2) は
    u′ = ((k + (n + 1/2) cos θ)/sin θ) u を (0, π) で満たし、
    u² は両端で可積分である。 -/
theorem zero_modes_half_charge (n : ℕ) :
    (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1
      ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ) = 2 * |(n : ℝ) + 1 / 2|
      ∧ ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
          (∀ θ : ℝ, 0 < θ → θ < π →
            HasDerivAt (fun θ => tan (θ / 2) ^ (k : ℝ) * sin θ ^ ((n : ℝ) + 1 / 2))
              (((k : ℝ) + ((n : ℝ) + 1 / 2) * cos θ) / sin θ
                * (tan (θ / 2) ^ (k : ℝ) * sin θ ^ ((n : ℝ) + 1 / 2))) θ)
          ∧ IntegrableOn
              (fun θ => (tan (θ / 2) ^ (k : ℝ) * sin θ ^ ((n : ℝ) + 1 / 2)) ^ 2)
              (Ioo 0 (π / 2))
          ∧ IntegrableOn
              (fun φ => (tan ((π - φ) / 2) ^ (k : ℝ)
                * sin (π - φ) ^ ((n : ℝ) + 1 / 2)) ^ 2)
              (Ioo 0 (π / 2)) := by
  refine ⟨CFT.AlphaCompleteD.count_half_charge n, ?_, ?_⟩
  · rw [CFT.AlphaCompleteD.count_half_charge n]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (-(n : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hadm : |(k : ℝ)| < ((n : ℝ) + 1 / 2) + 1 / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    have hL2 := (CFT.ZeroModeL2.zero_mode_L2 (k : ℝ) ((n : ℝ) + 1 / 2)).mpr hadm
    exact ⟨fun θ h0 hπ =>
      CFT.AlphaCompleteD.zero_mode (k : ℝ) ((n : ℝ) + 1 / 2) θ h0 hπ,
      hL2.1, hL2.2⟩

/-- VII.7 の部分（カイラリティ）。
    種類：組立て定理（他方の分岐の L² 条件と空であることの合成）。
    強さ：q ≥ 1/2 の側だけを述べる。他方の分岐の解
    tan(θ/2)^(−m) sin(θ)^(−q) の二乗が両端で可積分になる
    m は存在しない。γ⁵ の固有値としてのカイラリティとの
    同定は含めない。
    仮定：1/2 ≤ q。
    結論：任意の実数 m について、他方の分岐は両端で
    同時に可積分にはならない。 -/
theorem zero_mode_other_not_L2 (q : ℝ) (hq : 1 / 2 ≤ q) (m : ℝ) :
    ¬ (IntegrableOn (fun θ => (tan (θ / 2) ^ (-m) * sin θ ^ (-q)) ^ 2)
          (Ioo 0 (π / 2))
        ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ (-m)
            * sin (π - φ) ^ (-q)) ^ 2)
          (Ioo 0 (π / 2))) := by
  intro h
  have hcond := (CFT.ZeroModeL2.zero_mode_L2 (-m) (-q)).mp h
  rw [abs_neg, abs_lt] at hcond
  have hempty : q - 1 / 2 < m ∧ m < 1 / 2 - q := by
    constructor <;> linarith
  exact CFT.AlphaCompleteD.other_chirality_empty q m hq hempty

/-- VII.8 の部分（楕円体変形による破れの行列の形）。
    種類：組立て定理（対角行列と可換な行列の成分の消去を
    4 + 6 分割に特殊化したもの）。
    強さ：diag(ρ, ρ, ρ, ρ, 1, …, 1)（ρ ≠ 1）と可換な
    10 × 10 行列は R⁴ 側と R⁶ 側をまたぐ成分がすべて 0
    であることだけを述べる。可換な直交行列の群が
    SO(4) × SO(6) であること、SO(6) ≅ SU(4)、
    SO(4) ≅ SU(2) × SU(2) の同定、スピノル表現の電荷表
    との接続は含めない。
    仮定：ρ ≠ 1 と、X が上記の対角行列と可換であること。
    結論：添字が 4 未満と 4 以上に分かれる成分 X i j は 0。 -/
theorem ellipsoid_cross_block_zero (ρ : ℝ) (hρ : ρ ≠ 1)
    (X : Matrix (Fin 10) (Fin 10) ℝ)
    (h : Matrix.diagonal (fun i : Fin 10 => if i.val < 4 then ρ else 1) * X
      = X * Matrix.diagonal (fun i : Fin 10 => if i.val < 4 then ρ else 1)) :
    ∀ i j : Fin 10,
      (i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) → X i j = 0 := by
  intro i j hij
  apply CFT.SO10.ellipsoid_breaks _ X h i j
  rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · show (if i.val < 4 then ρ else 1) ≠ (if j.val < 4 then ρ else 1)
    rw [if_pos hi, if_neg (not_lt.mpr hj)]
    exact hρ
  · show (if i.val < 4 then ρ else 1) ≠ (if j.val < 4 then ρ else 1)
    rw [if_neg (not_lt.mpr hi), if_pos hj]
    exact Ne.symm hρ

/-- VII.8-C の部分（凸性から内部 Dirac 核の消去へ）。
    種類：組立て定理（主曲率の正値性からスカラー曲率の量の
    正値性を得て、Lichnerowicz 型の等式の仮定を解消するもの）。
    強さ：スカラー曲率の量を Σ_{i≠j} κ_i κ_j と置き、
    Dpsi2 = Npsi2 + (その量)/4 · psi2 という等式を仮定として
    与える。楕円体の第二基本形式の正値性から主曲率 κ_i > 0
    を得る段、Gauss 方程式による同定、Dpsi2・Npsi2・psi2 が
    それぞれ ‖Dψ‖²・‖∇ψ‖²・‖ψ‖² であることの同定は含めない。
    仮定：すべての i で 0 < κ i、2 ≤ n、0 ≤ Npsi2、0 ≤ psi2、
    上記の等式と Dpsi2 = 0。
    結論：psi2 = 0。 -/
theorem convex_no_massless_internal {n : ℕ} (κ : Fin n → ℝ)
    (hκ : ∀ i, 0 < κ i) (hn : 2 ≤ n)
    (Dpsi2 Npsi2 psi2 : ℝ) (hN : 0 ≤ Npsi2) (hp : 0 ≤ psi2)
    (hL : Dpsi2 = Npsi2
      + (∑ i, ∑ j, if i = j then (0 : ℝ) else κ i * κ j) / 4 * psi2)
    (hD : Dpsi2 = 0) :
    psi2 = 0 :=
  CFT.FixGauge.no_massless_internal Dpsi2 Npsi2 psi2 _
    hN hp (CFT.FixGauge.scal_pos_of_convex κ hκ hn) hL hD

/-- VIII.3 の部分（電荷と磁荷の両方がある場合のアトラクターと
    エントロピー）。
    種類：組立て定理（臨界点の決定、臨界値、エントロピーの
    面積表示、有効ポテンシャルの最小値の合成）。
    強さ：エントロピー関数の臨界条件 de・dv1・dv2・dw を
    仮定として与える。臨界条件がエントロピー関数の微分の
    消去であること、近地平線の運動方程式や Wald エントロピー
    との同値、作用の切り詰め、磁荷だけの場合のディラトンの
    逃走は含めない。
    仮定：0 < p、0 < q、0 < v1、0 < v2、0 < w と
    四つの臨界条件 de・dv1・dv2・dw。
    結論：v1 = v2 = 2pq、e = p、w = q/p で、エントロピー関数の
    値は 2πpq = 4πv2/4 であり、有効ポテンシャル
    V(w) = wp² + q²/w は w で最小値 v2 を取る。 -/
theorem attractor_entropy_veff (p q v1 v2 e w : ℝ)
    (hp : 0 < p) (hq : 0 < q) (h1 : 0 < v1) (h2 : 0 < v2) (hw : 0 < w)
    (de : q - w * e * v2 / v1 = 0)
    (dv1 : (1 / 4) * (2 - w * (2 * e ^ 2 * v2 / v1 ^ 2 + 2 * p ^ 2 / v2)) = 0)
    (dv2 : (1 / 4) * (-2 + w * (2 * e ^ 2 / v1 + 2 * p ^ 2 * v1 / v2 ^ 2)) = 0)
    (dw : (1 / 4) * (2 * e ^ 2 * v2 / v1 - 2 * p ^ 2 * v1 / v2) = 0) :
    v1 = 2 * p * q ∧ v2 = 2 * p * q ∧ e = p ∧ w = q / p
      ∧ CFT.StringAttractor.entropyD p q v1 v2 e w = 2 * π * p * q
      ∧ CFT.StringAttractor.entropyD p q v1 v2 e w = 4 * π * v2 / 4
      ∧ CFT.StringAttractor.veff p q w = v2
      ∧ ∀ w' : ℝ, 0 < w' → v2 ≤ CFT.StringAttractor.veff p q w' := by
  obtain ⟨hv1, hv2, he, hweq⟩ :=
    CFT.StringAttractor.string_attractor p q v1 v2 e w hp hq h1 h2 hw de dv1 dv2 dw
  have hent := (CFT.StringAttractor.string_entropy p q hp hq).1
  have hveff : CFT.StringAttractor.veff p q w = v2 := by
    have hmin := (CFT.StringAttractor.veff_attained p q w hp hq hw).mpr hweq
    rw [hv2]
    exact hmin
  refine ⟨hv1, hv2, he, hweq, ?_, ?_, hveff, ?_⟩
  · rw [hv1, hv2, he, hweq]
    exact hent
  · rw [hv1, hv2, he, hweq, hent]
    ring
  · intro w' hw'
    rw [hv2]
    exact CFT.StringAttractor.veff_min p q w' hp hq hw'

/-- VIII.5（ℓ*² = α′/4 と WZW 準位 k = 1/4）。
    種類：組立て定理（半径の二乗の中間変数の消去と、
    正の整数でないことの合成）。
    強さ：G = (1/4)(g²/4π)α′ という関係、R² = kα′、
    R² = 4πG/g²（ℓ*² との同定）を仮定として与える。
    係数 1/4 の規約の選択、弦理論の次元縮約、WZW 模型の
    半径と準位の関係そのものの導出は含めない。
    仮定：g ≠ 0、α′ ≠ 0 と上記の三つの等式。
    結論：4πG/g² = α′/4、k = 1/4 で、k は正の整数ではない。 -/
theorem witten_wzw_level_quarter (G g k R α' : ℝ)
    (hg : g ≠ 0) (hα : α' ≠ 0)
    (hG : G = (1 / 4) * (g ^ 2 / (4 * π)) * α')
    (hRk : R ^ 2 = k * α')
    (hRell : R ^ 2 = 4 * π * G / g ^ 2) :
    4 * π * G / g ^ 2 = α' / 4 ∧ k = 1 / 4
      ∧ ¬ ∃ m : ℕ, 0 < m ∧ (m : ℝ) = k := by
  have hell := CFT.Z38.ell_witten G g α' hg hG
  have hk : k = 1 / 4 := by
    apply CFT.Z38.wzw_level k (1 / 4) α' hα
    rw [← hRk, hRell, hell]
    ring
  refine ⟨hell, hk, ?_⟩
  rw [hk]
  exact CFT.Z38.wzw_obstruction (1 / 4) (by norm_num) (by norm_num)

end CFT.AssemblyVIIVIII
