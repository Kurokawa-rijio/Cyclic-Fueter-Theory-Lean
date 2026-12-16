/-
  θ_YM 角の大域ゲージ変換・θ セクターと、半分の位相的電荷をもつ
  配位の振幅への反映。

  一様モードでは Chern–Simons 数 CS(f) が実数上で一価であり、位相
  exp(iθ_YM·CS(f)) によるユニタリ変換で θ_YM 項を消せる。大域
  ゲージ変換のもとでは CS が整数だけずれるため、同じ位相は
  exp(iθ_YM·n)（n は巻き数）だけ変わる。本ファイルではこの整数の
  ずれを入力として、次を証明する。

  * セクター指標 χ_θ(n) = exp(iθn) は ℤ の指標であり、θ の
    2π 周期性、θ = π での符号 (−1)^n、指標が自明になる条件
    θ ∈ 2πℤ、二つの θ が同じ指標を与える条件を確定する。
  * 巻き数方向の Bloch 型の境界条件 a(n+1) = χ_θ(1)·a(n) の解は
    初期値で決まり、絶対値は一定である。異なるセクターの有限和は
    等比級数で評価できる。
  * 半分の電荷をもつ配位の振幅 A·exp(iθ/2) は、整数セクターが
    自明に戻る θ = 2π でも符号が反転する。二つ合わせると整数
    セクターの位相 exp(iθ) に戻り、反対電荷との積では位相が消える。
  * 対向する二つの半電荷経路の和は 2A·cos(θ/2) であり、θ = π で
    消える（節）。θ = π/2 では和は実数 √2·A になるため、和の
    実数性だけでは θ は 0 や π に固定されない。
  * 対称な重みのセクター和は実数で、θ の偶関数であり 2π 周期を
    もつ。実数性・偶性は θ の値を固定しない。
  * 質量ゼロの場合のカイラル回転 θ ↦ θ − 2α は、α = θ/2 で全ての
    整数セクターと半電荷振幅の位相を同時に消す。これは θ_YM の
    値を固定することではなく、質量ゼロにより物理量から外れる
    ことの反映である。
  * 二枝模型 E±(θ) = ∓cos(θ/2) では、低い方の枝は −|cos(θ/2)| で、
    二枝が縮退するのは cos(θ/2) = 0 の場合に限る。

  留保：CS の整数のずれそのもの（π₃(SU(2)) = ℤ）と半電荷配位の
  存在は入力であり、ここでは導出しない。θ_YM の値は固定しない。
  実条件が θ_YM を固定するかについては、実数性だけでは固定
  されないことを反例で示すに留め、実条件の完全な型載せは残る。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.GeomSum

open Complex Finset

namespace CFT.QG21Global

/-- セクター指標 χ_θ(n) = exp(iθn)。大域ゲージ変換で CS が整数 n
    だけずれるとき、位相 exp(iθ·CS) はこの因子だけ変わる。 -/
noncomputable def sectorChar (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (θ * n * Complex.I)

/-- 半分の位相的電荷をもつ配位の振幅 A·exp(iθ/2)。 -/
noncomputable def meronAmp (θ : ℝ) (A : ℂ) : ℂ :=
  A * Complex.exp (θ / 2 * Complex.I)

/-- 対向する二つの半電荷経路の和。 -/
noncomputable def pairAmp (θ : ℝ) (A : ℂ) : ℂ :=
  A * (Complex.exp (θ / 2 * Complex.I) + Complex.exp (-(θ / 2) * Complex.I))

theorem sectorChar_zero (θ : ℝ) : sectorChar θ 0 = 1 := by
  simp [sectorChar]

theorem sectorChar_add (θ : ℝ) (m n : ℤ) :
    sectorChar θ (m + n) = sectorChar θ m * sectorChar θ n := by
  unfold sectorChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sectorChar_neg (θ : ℝ) (n : ℤ) :
    sectorChar θ (-n) = (sectorChar θ n)⁻¹ := by
  unfold sectorChar
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem sectorChar_norm (θ : ℝ) (n : ℤ) : ‖sectorChar θ n‖ = 1 := by
  unfold sectorChar
  rw [Complex.norm_eq_abs]
  convert Complex.abs_exp_ofReal_mul_I (θ * n) using 2
  push_cast
  ring

theorem sectorChar_periodic (θ : ℝ) (n : ℤ) :
    sectorChar (θ + 2 * Real.pi) n = sectorChar θ n := by
  have hsplit : sectorChar (θ + 2 * Real.pi) n
      = sectorChar θ n * sectorChar (2 * Real.pi) n := by
    unfold sectorChar
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hone : sectorChar (2 * Real.pi) n = 1 := by
    unfold sectorChar
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  rw [hsplit, hone, mul_one]

theorem sectorChar_pi (n : ℤ) :
    sectorChar Real.pi n = (-1 : ℂ) ^ n := by
  unfold sectorChar
  have h : Complex.exp (Real.pi * n * Complex.I)
      = Complex.exp (n * (Real.pi * Complex.I)) := by
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- 指標が全ての巻き数で自明になるのは θ ∈ 2πℤ の場合に限る。
    すなわち位相 exp(iθ·CS) がゲージ軌道空間上で一価になるのは
    その場合に限る。 -/
theorem sectorChar_eq_one_all_iff (θ : ℝ) :
    (∀ n : ℤ, sectorChar θ n = 1) ↔ ∃ k : ℤ, θ = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 := h 1
    unfold sectorChar at h1
    simp only [Int.cast_one, mul_one] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith [this]
  · rintro ⟨k, rfl⟩ n
    unfold sectorChar
    convert Complex.exp_int_mul_two_pi_mul_I (k * n) using 2
    push_cast
    ring

/-- 二つの θ が同じセクター指標を与えるのは 2π の整数倍だけ
    異なる場合に限る。θ セクターは ℝ/2πℤ で分類される。 -/
theorem sectorChar_eq_sectorChar_iff (θ φ : ℝ) :
    (∀ n : ℤ, sectorChar θ n = sectorChar φ n)
      ↔ ∃ k : ℤ, θ = φ + k * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 := h 1
    unfold sectorChar at h1
    simp only [Int.cast_one, mul_one] at h1
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith [this]
  · rintro ⟨k, rfl⟩ n
    have h : sectorChar (φ + k * (2 * Real.pi)) n
        = sectorChar φ n * sectorChar (k * (2 * Real.pi)) n := by
      unfold sectorChar
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h, (sectorChar_eq_one_all_iff _).mpr ⟨k, rfl⟩ n, mul_one]

/-- CS が整数 n だけずれると位相はセクター指標だけ変わる。 -/
theorem phase_shift (θ cs : ℝ) (n : ℤ) :
    Complex.exp (θ * (cs + n) * Complex.I)
      = Complex.exp (θ * cs * Complex.I) * sectorChar θ n := by
  unfold sectorChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Bloch 型の境界条件をみたす列は初期値で決まる。 -/
theorem bloch_determined (θ : ℝ) (a : ℤ → ℂ)
    (h : ∀ n : ℤ, a (n + 1) = sectorChar θ 1 * a n) (n : ℕ) :
    a n = sectorChar θ n * a 0 := by
  induction n with
  | zero => simp [sectorChar_zero]
  | succ k ih =>
    have hk := h k
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring] at *
    rw [hk, ih]
    have hcc : sectorChar θ (1 + (k : ℤ))
        = sectorChar θ 1 * sectorChar θ (k : ℤ) := sectorChar_add θ 1 k
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, hcc]
    ring

theorem bloch_norm_const (θ : ℝ) (a : ℤ → ℂ)
    (h : ∀ n : ℤ, a (n + 1) = sectorChar θ 1 * a n) (n : ℕ) :
    ‖a n‖ = ‖a 0‖ := by
  rw [bloch_determined θ a h n, norm_mul, sectorChar_norm, one_mul]

/-- 異なるセクターとの重なりは等比級数で書ける。 -/
theorem sector_overlap_geom (θ : ℝ) (N : ℕ) (h : sectorChar θ 1 ≠ 1) :
    ∑ n ∈ range N, sectorChar θ n
      = (sectorChar θ N - 1) / (sectorChar θ 1 - 1) := by
  have hpow : ∀ n : ℕ, sectorChar θ n = (sectorChar θ 1) ^ n := by
    intro n
    induction n with
    | zero => simp [sectorChar_zero]
    | succ k ih =>
      rw [pow_succ, ← ih]
      have hcc : sectorChar θ ((k : ℤ) + 1)
          = sectorChar θ (k : ℤ) * sectorChar θ 1 := sectorChar_add θ k 1
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hcc]
  rw [Finset.sum_congr rfl (fun n _ => hpow n), geom_sum_eq h]
  congr 1
  rw [← hpow N]

theorem meronAmp_norm (θ : ℝ) (A : ℂ) : ‖meronAmp θ A‖ = ‖A‖ := by
  unfold meronAmp
  rw [norm_mul]
  have h : ‖Complex.exp (θ / 2 * Complex.I)‖ = 1 := by
    convert Complex.norm_exp_ofReal_mul_I (θ / 2) using 2
    push_cast
    ring
  rw [h, mul_one]

theorem meronAmp_zero_angle (A : ℂ) : meronAmp 0 A = A := by
  simp [meronAmp]

theorem meronAmp_pi (A : ℂ) : meronAmp Real.pi A = A * Complex.I := by
  unfold meronAmp
  have h : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
    have e := Complex.exp_mul_I ((Real.pi / 2 : ℝ) : ℂ)
    convert e using 2
    · push_cast; ring
    · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [h]

/-- 整数セクターが自明に戻る θ = 2π でも、半電荷振幅は符号を
    反転する。半電荷は θ の 2π 周期性を見分ける。 -/
theorem meronAmp_two_pi (A : ℂ) : meronAmp (2 * Real.pi) A = -A := by
  unfold meronAmp
  have h : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 :=
    Complex.exp_pi_mul_I
  have h2 : Complex.exp ((2 * Real.pi : ℝ) / 2 * Complex.I) = -1 := by
    convert h using 2
    push_cast
    ring
  rw [h2, mul_neg, mul_one]

/-- 半電荷を二つ合わせると整数セクターの位相に戻る。 -/
theorem meronAmp_mul_meronAmp (θ : ℝ) (A B : ℂ) :
    meronAmp θ A * meronAmp θ B = A * B * sectorChar θ 1 := by
  unfold meronAmp sectorChar
  have h : Complex.exp (θ / 2 * Complex.I) * Complex.exp (θ / 2 * Complex.I)
      = Complex.exp (θ * (1 : ℤ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc A * Complex.exp (θ / 2 * Complex.I) * (B * Complex.exp (θ / 2 * Complex.I))
      = A * B * (Complex.exp (θ / 2 * Complex.I)
          * Complex.exp (θ / 2 * Complex.I)) := by ring
    _ = A * B * Complex.exp (θ * (1 : ℤ) * Complex.I) := by rw [h]

/-- 半電荷と反対電荷の積では θ の位相が消える。 -/
theorem meronAmp_mul_anti (θ : ℝ) (A B : ℂ) :
    meronAmp θ A * meronAmp (-θ) B = A * B := by
  unfold meronAmp
  have h : Complex.exp (θ / 2 * Complex.I)
        * Complex.exp (((-θ : ℝ) : ℂ) / 2 * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (θ / 2 : ℝ) * Complex.I + ((-θ) / 2 : ℝ) * Complex.I = 0 := by
      push_cast
      ring
    convert Complex.exp_zero using 2
    push_cast
    ring
  calc A * Complex.exp (θ / 2 * Complex.I)
        * (B * Complex.exp (((-θ : ℝ) : ℂ) / 2 * Complex.I))
      = A * B * (Complex.exp (θ / 2 * Complex.I)
          * Complex.exp (((-θ : ℝ) : ℂ) / 2 * Complex.I)) := by ring
    _ = A * B := by rw [h, mul_one]

theorem pairAmp_formula (θ : ℝ) (A : ℂ) :
    pairAmp θ A = 2 * A * Real.cos (θ / 2) := by
  unfold pairAmp
  have h1 : Complex.exp (θ / 2 * Complex.I)
      = Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I := by
    have := Complex.exp_mul_I ((θ / 2 : ℝ) : ℂ)
    convert this using 2 <;> push_cast <;> ring
  have h2 : Complex.exp (-(θ / 2) * Complex.I)
      = Real.cos (θ / 2) - Real.sin (θ / 2) * Complex.I := by
    have hinv : Complex.exp (-(θ / 2) * Complex.I)
        = (Complex.exp (θ / 2 * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [hinv, h1]
    have hnorm : ‖(Real.cos (θ / 2) : ℂ)
        + Real.sin (θ / 2) * Complex.I‖ = 1 := by
      rw [← h1, Complex.norm_eq_abs]
      convert Complex.abs_exp_ofReal_mul_I (θ / 2) using 2
      push_cast
      ring
    rw [Complex.inv_eq_conj hnorm]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1, h2]
  push_cast
  ring

/-- θ = π で対向する半電荷経路の和は消える（節）。 -/
theorem pairAmp_pi (A : ℂ) : pairAmp Real.pi A = 0 := by
  rw [pairAmp_formula, Real.cos_pi_div_two]
  simp

theorem pairAmp_eq_zero_iff (θ : ℝ) {A : ℂ} (hA : A ≠ 0) :
    pairAmp θ A = 0 ↔ ∃ k : ℤ, θ = (2 * k + 1) * Real.pi := by
  rw [pairAmp_formula]
  constructor
  · intro h
    have hcos : Real.cos (θ / 2) = 0 := by
      have := mul_eq_zero.mp h
      rcases this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · exact absurd h'' hA
      · exact_mod_cast h'
    rw [Real.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    refine ⟨k, ?_⟩
    have hk' : θ / 2 = (2 * k + 1) * Real.pi / 2 := by
      rw [hk]
    linarith [hk']
  · rintro ⟨k, rfl⟩
    have hcos : Real.cos ((2 * k + 1) * Real.pi / 2) = 0 := by
      rw [Real.cos_eq_zero_iff]
      exact ⟨k, by push_cast; ring⟩
    rw [hcos]
    simp

theorem pairAmp_even (θ : ℝ) (A : ℂ) : pairAmp (-θ) A = pairAmp θ A := by
  rw [pairAmp_formula, pairAmp_formula]
  have h : Real.cos (-θ / 2) = Real.cos (θ / 2) := by
    rw [show -θ / 2 = -(θ / 2) by ring, Real.cos_neg]
  rw [h]

/-- 実数性の反例：θ = π/2 では対向経路の和は実数 √2 になるが、
    θ は 0 でも π でもない。和の実数性だけでは θ は固定されない。 -/
theorem pairAmp_pi_div_two_real :
    pairAmp (Real.pi / 2) 1 = Real.sqrt 2 ∧ Real.pi / 2 ≠ 0
      ∧ Real.pi / 2 ≠ Real.pi := by
  refine ⟨?_, by positivity, ?_⟩
  · rw [pairAmp_formula,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    push_cast
    ring
  · have hpi := Real.pi_pos
    intro h
    linarith

/-- 対称な重みのセクター和。 -/
noncomputable def symSectorSum (θ : ℝ) (w : ℕ → ℝ) (N : ℕ) : ℂ :=
  w 0 + ∑ k ∈ Finset.Icc 1 N,
    w k * (sectorChar θ k + sectorChar θ (-(k : ℤ)))

theorem symSectorSum_real_form (θ : ℝ) (w : ℕ → ℝ) (N : ℕ) :
    symSectorSum θ w N
      = (w 0 + ∑ k ∈ Finset.Icc 1 N, 2 * w k * Real.cos (k * θ) : ℝ) := by
  unfold symSectorSum
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have h : sectorChar θ k + sectorChar θ (-(k : ℤ))
      = 2 * Real.cos (k * θ) := by
    have e1 := Complex.exp_mul_I ((k * θ : ℝ) : ℂ)
    have e2 := Complex.exp_mul_I ((-(k * θ) : ℝ) : ℂ)
    rw [Complex.ofReal_neg] at e2
    have h1 : sectorChar θ (k : ℤ)
        = Real.cos (k * θ) + Real.sin (k * θ) * Complex.I := by
      unfold sectorChar
      convert e1 using 2 <;> push_cast <;> ring
    have h2 : sectorChar θ (-(k : ℤ))
        = Real.cos (k * θ) - Real.sin (k * θ) * Complex.I := by
      have hinv : sectorChar θ (-(k : ℤ)) = (sectorChar θ (k : ℤ))⁻¹ :=
        sectorChar_neg θ (k : ℤ)
      rw [hinv, h1]
      have hnorm : ‖(Real.cos (k * θ) : ℂ)
          + Real.sin (k * θ) * Complex.I‖ = 1 := by
        rw [← h1]
        exact sectorChar_norm θ (k : ℤ)
      rw [Complex.inv_eq_conj hnorm]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [h1, h2]
    push_cast
    ring
  rw [h]
  push_cast
  ring

/-- 対称セクター和は実数であり、θ の偶関数で 2π 周期をもつ。
    これらの性質は θ の値を固定しない。 -/
theorem symSectorSum_properties (θ : ℝ) (w : ℕ → ℝ) (N : ℕ) :
    (symSectorSum θ w N).im = 0
      ∧ symSectorSum (-θ) w N = symSectorSum θ w N
      ∧ symSectorSum (θ + 2 * Real.pi) w N = symSectorSum θ w N := by
  refine ⟨?_, ?_, ?_⟩
  · rw [symSectorSum_real_form]
    exact Complex.ofReal_im _
  · rw [symSectorSum_real_form, symSectorSum_real_form]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    have h : Real.cos (k * -θ) = Real.cos (k * θ) := by
      rw [show (k : ℝ) * -θ = -((k : ℝ) * θ) by ring, Real.cos_neg]
    rw [h]
  · unfold symSectorSum
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [sectorChar_periodic, sectorChar_periodic]

/-- カイラル回転 θ ↦ θ − 2α のセクター指標への作用。 -/
theorem sectorChar_chiral_shift (θ α : ℝ) (n : ℤ) :
    sectorChar (θ - 2 * α) n
      = sectorChar θ n * Complex.exp (-(2 * α) * n * Complex.I) := by
  unfold sectorChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- 質量ゼロの場合、α = θ/2 のカイラル回転は全ての整数セクターと
    半電荷振幅の位相を同時に消す。θ_YM の固定ではなく、質量ゼロに
    よる消去可能性の反映である。 -/
theorem chiral_removes_all (θ : ℝ) (A : ℂ) :
    (∀ n : ℤ, sectorChar (θ - 2 * (θ / 2)) n = 1)
      ∧ meronAmp (θ - 2 * (θ / 2)) A = A := by
  have hθ : θ - 2 * (θ / 2) = 0 := by ring
  rw [hθ]
  exact ⟨fun n => by simp [sectorChar], meronAmp_zero_angle A⟩

/-- 二枝模型の低い方の枝と縮退条件。 -/
theorem dashen_two_branch (θ : ℝ) :
    min (-Real.cos (θ / 2)) (Real.cos (θ / 2)) = -|Real.cos (θ / 2)|
      ∧ (-Real.cos (θ / 2) = Real.cos (θ / 2)
        ↔ ∃ k : ℤ, θ = (2 * k + 1) * Real.pi) := by
  constructor
  · rcases le_or_lt 0 (Real.cos (θ / 2)) with h | h
    · rw [_root_.abs_of_nonneg h]
      exact min_eq_left (by linarith : -Real.cos (θ / 2) ≤ Real.cos (θ / 2))
    · rw [_root_.abs_of_neg h]
      simpa using min_eq_right (by linarith [h.le] :
        Real.cos (θ / 2) ≤ -Real.cos (θ / 2))
  · constructor
    · intro h
      have hcos : Real.cos (θ / 2) = 0 := by linarith
      rw [Real.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      refine ⟨k, ?_⟩
      have hk' : θ / 2 = (2 * k + 1) * Real.pi / 2 := by
        rw [hk]
      linarith [hk']
    · rintro ⟨k, rfl⟩
      have hcos : Real.cos ((2 * k + 1) * Real.pi / 2) = 0 := by
        rw [Real.cos_eq_zero_iff]
        exact ⟨k, by push_cast; ring⟩
      rw [hcos]
      simp

/-- 組立て：セクター分類、半電荷の符号反転、θ = π の節、
    質量ゼロでの同時消去。θ_YM の値そのものは固定されない。 -/
theorem global_sector_assembly (θ : ℝ) (A : ℂ) :
    (∀ n : ℤ, sectorChar (θ + 2 * Real.pi) n = sectorChar θ n)
      ∧ meronAmp (2 * Real.pi) A = -A
      ∧ pairAmp Real.pi A = 0
      ∧ (∀ n : ℤ, sectorChar (θ - 2 * (θ / 2)) n = 1) :=
  ⟨fun n => sectorChar_periodic θ n, meronAmp_two_pi A, pairAmp_pi A,
    (chiral_removes_all θ A).1⟩

end CFT.QG21Global
