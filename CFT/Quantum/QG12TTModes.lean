/-
  QG12 負モードの有無・第3段 (a) (2026-11-22 夜間):
  GPY 1982 の原典確認と、輪郭回転後の TT (非共形) 負モードの辞書

  命題帳 QG12-3: 輪郭回転後の TT モードの負モードの有無。
  この段では原典を確認し、振幅の意味を決める位相の論理を形式化する。
  U_β の橋の上の TT スペクトル自体の計算は重く、別段に回す (OPEN)。

  文献 (原典・二次文献で確認):
  * Gross, Perry & Yaffe 1982, "Instability of flat space at finite
    temperature", Phys. Rev. D 25, 330-355, DOI 10.1103/PhysRevD.25.330。
    要旨で確認: "The small fluctuations about this instanton are analyzed
    and a negative mode is discovered. This produces, in the semiclassical
    approximation, an imaginary part of the free energy. This is interpreted
    as being due to the metastability of hot flat space to nucleate black
    holes." すなわちユークリッド Schwarzschild インスタントンは負モードを
    ちょうど 1 個もち、自由エネルギーの虚部を生む。
  * Asnin, Gorbonos, Hadar, Kol, Levi & Swedan 2007, arXiv:0706.1555 §1:
    "Gross-Perry-Yaffe argue that the consistency of this picture requires
    an odd number of negative modes, and in particular at least one mode
    should exist." 1 ループの寄与は (det)^(-1/2) に比例し、負モードの
    個数が奇数なら虚部をもつ。4 次元の負の固有値は数値的に
    λ(4d) ≃ 0.76 で、Gregory-Laflamme の臨界波数は k_GL² = λ。
  * Kol 2008, Phys. Rev. D 77, 044039 (arXiv:hep-th/0608001):
    負モードの解析的な導出。モードは off-shell で、ブラックホール自体の
    時間発展の物理的不安定性ではない。
  * Hirayama 2010, arXiv:1012.0441: GPY の負モードは非共形
    (non-conformal) な負モードで、traceless 条件を確認して構成される。
    Reall の議論: 熱力学的不安定性 ⟹ 非共形負モードの存在。
    すなわち共形因子の輪郭回転で共形方向の負モードを除いた後も、
    TT 部門に負モードが 1 個残るのが Schwarzschild の前例である。

  この段の形式化:
  * 位相因子 qg12TTPhase n = I^n: n 個の負の TT モードからの 1 ループの
    位相 ((det)^(-1/2) の各負固有値が √(-1) = I を寄与)。
    n が偶数なら位相は実数 (Im = 0, 遷移確率の形)、奇数なら純虚数
    (Im ≠ 0, 崩壊・核生成率の形)。GPY の場合 n = 1 で位相は I。
  * 輪郭回転: 共形方向の二次形式 Q = -c·B (c > 0, B ≥ 0) は
    φ ↦ iφ で +c·B ≥ 0 になる (qg12_rotated_nonneg)。
    すなわち回転後の負モードは TT 部門にしか残らない。
  * 共形方向の負モードは無限個 (QG12-2b) なので、有限の個数の偶奇は
    定義できない (qg12_conformal_neg_dim_not_bddAbove)。
    振幅の意味は輪郭回転後の TT 部門の負モード数で決まる。
  * U_β の橋の TT スペクトル (Lichnerowicz 作用素の負固有値の有無・
    個数) はこの段では未計算。Schwarzschild の前例はちょうど 1 個
    (奇数) だが、U_β はスカラー平坦 (R = 0) で Ricci 平坦ではなく、
    橋の Weyl/Ricci が TT 作用素に入るため、そのままの転用はできない。
    残り: QG12-3b (橋の TT 二次変分の作用素の書き下しとスペクトルの
    判定) と QG7c-3 への反映。
  数値の照合 (sympy): I^n の表 (n = 0..7) は偶数で実数・奇数で純虚数、
  √0.76 ≈ 0.8718 (k_GL)。フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.QG12BilinForm
import Mathlib.Tactic

namespace CFT.QG12

/-- n 個の負の TT モードからの 1 ループの位相因子。
    (det)^(-1/2) の各負固有値が √(-1) = I を寄与する。 -/
noncomputable def qg12TTPhase (n : ℕ) : ℂ := Complex.I ^ n

/-- 位相因子の定義の展開。 -/
theorem qg12_tt_phase_eq (n : ℕ) : qg12TTPhase n = Complex.I ^ n := rfl

/-- GPY の負の固有値の文献値 λ(4d) ≃ 0.76
    (GPY 1982 で数値的に計算、Asnin et al. 2007 §1 で引用)。
    Lean で証明した値ではなく文献の数値記録である。 -/
noncomputable def qg12GPYLambda : ℝ := 0.76

/-- GPY の固有値は正。 -/
theorem qg12_gpy_lambda_pos : 0 < qg12GPYLambda := by
  norm_num [qg12GPYLambda]

/-- 偶数個の負モードの位相は実数 (符号 (-1)^k)。 -/
theorem qg12_phase_even (k : ℕ) :
    Complex.I ^ (2 * k) = ((-1 : ℝ) ^ k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : Complex.I ^ (2 * (k + 1)) = Complex.I ^ (2 * k) * Complex.I ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    rw [e1, ih, Complex.I_sq]
    have e2 : ((-1 : ℝ) ^ (k + 1) : ℂ) = ((-1 : ℝ) ^ k : ℂ) * (-1 : ℂ) := by
      push_cast
      rw [pow_succ]
    rw [e2]

/-- 奇数個の負モードの位相は純虚数 (符号 (-1)^k × I)。 -/
theorem qg12_phase_odd (k : ℕ) :
    Complex.I ^ (2 * k + 1) = ((-1 : ℝ) ^ k : ℂ) * Complex.I := by
  rw [pow_succ, qg12_phase_even]

/-- 偶数個なら位相の虚部は 0 (実数)。 -/
theorem qg12_phase_even_im (k : ℕ) : (Complex.I ^ (2 * k)).im = 0 := by
  rw [qg12_phase_even, ← Complex.ofReal_pow]
  exact Complex.ofReal_im _

/-- 奇数個なら位相の虚部は (-1)^k (≠ 0)。 -/
theorem qg12_phase_odd_im (k : ℕ) : (Complex.I ^ (2 * k + 1)).im = (-1 : ℝ) ^ k := by
  rw [qg12_phase_odd, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  simp

/-- 位相の虚部が非零 ⟺ 負モードの個数が奇数。
    すなわち 1 ループの寄与が虚部をもつ (崩壊・核生成率の形) のは
    負の TT モードが奇数個のときに限る。 -/
theorem qg12_tt_phase_im_ne_zero_iff_odd (n : ℕ) :
    (qg12TTPhase n).im ≠ 0 ↔ Odd n := by
  show (Complex.I ^ n).im ≠ 0 ↔ Odd n
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨k, hk⟩ := hodd
    apply h
    rw [hk, ← two_mul k]
    exact qg12_phase_even_im k
  · rintro ⟨k, hk⟩
    rw [hk, qg12_phase_odd_im]
    exact pow_ne_zero k (by norm_num)

/-- GPY の場合: 負モードは 1 個で位相は I、虚部は 1 (≠ 0)。
    すなわち Schwarzschild インスタントンの寄与は虚部をもち、
    熱い平坦空間のブラックホール核生成による崩壊率の形になる。 -/
theorem qg12_phase_gpy_one :
    qg12TTPhase 1 = Complex.I ∧ (qg12TTPhase 1).im = 1 := by
  constructor
  · exact pow_one _
  · rw [qg12_tt_phase_eq, pow_one]
    exact Complex.I_im

/-- 偶数個なら位相は実数 (遷移確率の形)。 -/
theorem qg12_phase_even_real (n : ℕ) (h : Even n) : (qg12TTPhase n).im = 0 := by
  obtain ⟨k, hk⟩ := h
  show (Complex.I ^ n).im = 0
  rw [hk, ← two_mul k]
  exact qg12_phase_even_im k

/-- 奇数個なら位相は虚部をもつ (崩壊・核生成率の形)。 -/
theorem qg12_phase_odd_imag (n : ℕ) (h : Odd n) : (qg12TTPhase n).im ≠ 0 :=
  (qg12_tt_phase_im_ne_zero_iff_odd n).mpr h

/-- 共形方向の二次形式 Q(φ) = -c·B(φ, φ) (c > 0, B(φ, φ) ≥ 0)。 -/
noncomputable def qg12ConformalQuad (c b : ℝ) : ℝ := -c * b

/-- 輪郭回転後の二次形式: φ ↦ iφ で Q(iφ) = +c·B(φ, φ)。 -/
noncomputable def qg12RotatedQuad (c b : ℝ) : ℝ := c * b

/-- 輪郭回転は共形方向の二次形式の符号を反転させる。 -/
theorem qg12_rotated_eq_neg_conformal (c b : ℝ) :
    qg12RotatedQuad c b = -qg12ConformalQuad c b := by
  simp only [qg12RotatedQuad, qg12ConformalQuad]
  ring

/-- 輪郭回転後の共形方向は非負: 回転後の負モードは TT 部門にしか残らない。 -/
theorem qg12_rotated_nonneg {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    0 ≤ qg12RotatedQuad c b :=
  mul_nonneg hc.le hb

/-- 共形方向の負モードの次元は有界でない (QG12-2b の組立ての言い換え):
    任意の N に対して N 次元の負の部分空間が取れる。 -/
theorem qg12_conformal_neg_dim_unbounded {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ W : Submodule ℝ ↥qg12C2Compact, Module.finrank ℝ W = N ∧
      ∀ g : Fin N → ℝ, (∃ i, g i ≠ 0) →
        qg12NegQuad c qg12GradBilin (∑ i, g i • qg12BumpFamily (i : ℕ)) < 0 := by
  obtain ⟨W, hW, hneg⟩ := qg12_inf_many_neg_modes_bumps hc N
  exact ⟨W, hW, fun g hg => (hneg g hg).1⟩

/-- 共形方向の負モードの個数は有限の数に収まらない:
    負の部分空間の次元の集合は上に有界でない。すなわち共形方向の
    負モードの個数の偶奇は定義できず、振幅の意味は輪郭回転後の
    TT 部門の負モード数で決まる (U_β については未計算)。 -/
theorem qg12_conformal_neg_dim_not_bddAbove {c : ℝ} (hc : 0 < c) :
    ¬ BddAbove {N : ℕ | ∃ W : Submodule ℝ ↥qg12C2Compact, Module.finrank ℝ W = N ∧
      ∀ g : Fin N → ℝ, (∃ i, g i ≠ 0) →
        qg12NegQuad c qg12GradBilin (∑ i, g i • qg12BumpFamily (i : ℕ)) < 0} := by
  rw [not_bddAbove_iff]
  intro N
  exact ⟨N + 1, qg12_conformal_neg_dim_unbounded hc (N + 1), Nat.lt_succ_self N⟩

end CFT.QG12
