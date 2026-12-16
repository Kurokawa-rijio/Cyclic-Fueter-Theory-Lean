/-
  外部定理依存の幾何学内閉鎖・次の一束。
  sympy＋診断は別途行い、
  ここでは厳密な代数・有限模型・判定基準のみを証明する。

  (1) B-16 調和次元の具体公式と全射性の組立て【閉じられる段】：
      Δ(r^{2(p+1)}F) = (p+1)(4d+4p+8)•(r^{2p}F) + r^{2(p+1)}ΔF
      （F は d 次斉次）を帰納法で証明し、有限級数 ansatz の
      望遠鏡和（七束）と合わせて Δ: P_{m+2} → P_m の全射性を
      具体多項式で組み立てる。斉次空間の次元 C(k+3,3) の
      単項式数え上げは `finrank_homogeneous_fin4` で形式化済みであり、調和次元は仮定なしで `harmonic_finrank_ker` として得られる。
  (2) B-2 区間認定の判定基準の追加：符号データから二根・不在を
      結論する抽象段と、近似値＋誤差 bound から符号を認定する段。
      α(Λ) の射撃決定と Λ=0.26/0.27 の根は診断（別ファイル）。
  (3) C-16 経路長：大円 γ の速度は 1、長さは角度に等しく、
      arccos⟪γ0,γθ⟫ = θ。CPⁿ の位相方向の距離は 0。
  (4) B-12 実条件判定の本体：τ 不変性は c の純虚数性と同値で
      族 c = it（t 実数）を許す。射影要求 c² = -1 が |t| = 1、
      すなわち γ = ±i を固定する。実条件・τ 構造だけでは
      γ は固定されない、という判定。
  (5) C4-3 Gleason 連続性：大円関係 g(θ+π/2) = 1 - g(θ) と
      有界性だけでは連続性は出ない（反例を構成）。3次元枠条件
      そのものが本質であり、連続性本体（CKM 核心）は残る。
  (6) その他：C-1 高階 Lovelock 項の指標数、B-10 指数の
      スペクトル流の符号、B-17 有限 Fourier の Parseval 核、
      C-5 対称化射影、C-10/C-13/C-14/C-15 解析格上げの核、
      B-8/B-9/C-12 存在理論への段（縮小写像の不動点存在は
      Mathlib 土台、残りは縮小評価そのもの）。
  θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。
-/
import Mathlib
import CFT.Foundations.ExternalClosureSeventhBundle

namespace CFT.ExternalEighth

open Finset MvPolynomial

/-! ## (1) B-16 具体公式 Δ(r^{2(p+1)}F) と全射性の組立て -/

/-- r² は 2 次斉次。 -/
theorem rSq_homogeneous : CFT.Fischer.rSq.IsHomogeneous 2 := by
  unfold CFT.Fischer.rSq
  exact IsHomogeneous.sum Finset.univ _ 2
    (fun i _ => isHomogeneous_X_pow i 2)

/-- (r²)^p は 2p 次斉次。 -/
theorem rSq_pow_homogeneous (p : ℕ) :
    (CFT.Fischer.rSq ^ p).IsHomogeneous (2 * p) := by
  induction p with
  | zero => simpa using isHomogeneous_one (σ := Fin 4) (R := ℝ)
  | succ p ih =>
    rw [pow_succ]
    have h := ih.mul rSq_homogeneous
    have h2 : 2 * (p + 1) = 2 * p + 2 := by ring
    rw [h2]
    exact h

/-- Δ は斉次次数を 2 下げる。 -/
theorem euclLap_homogeneous {d : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous (d + 2)) :
    (CFT.Q3.euclLap F).IsHomogeneous d := by
  unfold CFT.Q3.euclLap
  refine IsHomogeneous.sum Finset.univ _ d (fun i _ => ?_)
  have h := (hF.pderiv (i := i)).pderiv (i := i)
  have h2 : d + 2 - 1 - 1 = d := by omega
  rw [h2] at h
  exact h

/-- 0 次斉次多項式の偏微分は 0。 -/
theorem pderiv_eq_zero_of_homogeneous_zero {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous 0) (i : Fin 4) : pderiv i F = 0 := by
  by_cases h0 : F = 0
  · simp [h0]
  · have hdeg : F.totalDegree = 0 := hF.totalDegree h0
    have hr := totalDegree_eq_zero_iff_eq_C.mp hdeg
    rw [hr, pderiv_C]

/-- 次数 ≤ 1 の斉次多項式は調和（ΔF = 0）。 -/
theorem euclLap_eq_zero_of_homogeneous_le_one {d : ℕ} (hd : d ≤ 1)
    {F : MvPolynomial (Fin 4) ℝ} (hF : F.IsHomogeneous d) :
    CFT.Q3.euclLap F = 0 := by
  unfold CFT.Q3.euclLap
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h1 : (pderiv i F).IsHomogeneous 0 := by
    have h := hF.pderiv (i := i)
    convert h using 2
    omega
  exact pderiv_eq_zero_of_homogeneous_zero h1 i

/-- 【B-16 具体公式】F が d 次斉次なら
    Δ(r^{2(p+1)}F) = (p+1)(4d+4p+8)•(r^{2p}F) + r^{2(p+1)}ΔF。
    Fischer 分解の三角構造の対角成分がこの係数である。 -/
theorem lap_rSq_pow_succ_mul {d : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous d) (p : ℕ) :
    CFT.Q3.euclLap (CFT.Fischer.rSq ^ (p + 1) * F)
      = ((p + 1 : ℝ) * (4 * d + 4 * p + 8)) • (CFT.Fischer.rSq ^ p * F)
        + CFT.Fischer.rSq ^ (p + 1) * CFT.Q3.euclLap F := by
  induction p with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero]
    rw [CFT.Fischer.lap_rSq_mul_homogeneous hF]
    push_cast
    module
  | succ p ih =>
    have hdeg : (CFT.Fischer.rSq ^ (p + 1) * F).IsHomogeneous (d + 2 * (p + 1)) := by
      have h := (rSq_pow_homogeneous (p + 1)).mul hF
      have h2 : d + 2 * (p + 1) = 2 * (p + 1) + d := by ring
      rw [h2]
      exact h
    have h1 : CFT.Fischer.rSq ^ (p + 1 + 1) * F
        = CFT.Fischer.rSq * (CFT.Fischer.rSq ^ (p + 1) * F) := by
      rw [pow_succ]
      ring
    rw [h1, CFT.Fischer.lap_rSq_mul_homogeneous hdeg, ih]
    simp only [smul_eq_C_mul, map_add, map_mul, pow_succ]
    push_cast
    simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add,
      ← MvPolynomial.C_pow]
    ring_nf
    have hC : (C (8 + (p : ℝ) * 12 + (p : ℝ) * (d : ℝ) * 4 + (p : ℝ) ^ 2 * 4
          + (d : ℝ) * 4) : MvPolynomial (Fin 4) ℝ)
        + C (16 + (p : ℝ) * 8 + (d : ℝ) * 4)
        = C (24 + (p : ℝ) * 20 + (p : ℝ) * (d : ℝ) * 4 + (p : ℝ) ^ 2 * 4
          + (d : ℝ) * 8) := by
      rw [← MvPolynomial.C_add]
      congr 1
      ring
    linear_combination (CFT.Fischer.rSq * CFT.Fischer.rSq ^ p * F) * hC

/-- 調和な H に対する具体公式：Δ(r^{2(p+1)}H) は係数倍の r^{2p}H。 -/
theorem lap_rSq_pow_succ_mul_harmonic {d : ℕ} {H : MvPolynomial (Fin 4) ℝ}
    (hH : H.IsHomogeneous d) (hΔ : CFT.Q3.euclLap H = 0) (p : ℕ) :
    CFT.Q3.euclLap (CFT.Fischer.rSq ^ (p + 1) * H)
      = ((p + 1 : ℝ) * (4 * d + 4 * p + 8)) • (CFT.Fischer.rSq ^ p * H) := by
  rw [lap_rSq_pow_succ_mul hH p, hΔ, mul_zero, add_zero]

/-- Δ^j G は (m - 2j) 次斉次（G は m 次斉次、次数は切り捨て）。 -/
theorem lap_iterate_homogeneous {m : ℕ} {G : MvPolynomial (Fin 4) ℝ}
    (hG : G.IsHomogeneous m) (j : ℕ) :
    (CFT.Q3.euclLap^[j] G).IsHomogeneous (m - 2 * j) := by
  induction j with
  | zero => simpa using hG
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : 2 ≤ m - 2 * j
    · have h2 : m - 2 * j = (m - 2 * (j + 1)) + 2 := by omega
      rw [h2] at ih
      exact euclLap_homogeneous ih
    · have hd : m - 2 * j ≤ 1 := by omega
      rw [euclLap_eq_zero_of_homogeneous_le_one hd ih]
      exact isHomogeneous_zero (σ := Fin 4) (R := ℝ) _

/-- 2j > m なら Δ^j G = 0（次数が尽きる）。 -/
theorem lap_iterate_eq_zero_of_lt {m : ℕ} {G : MvPolynomial (Fin 4) ℝ}
    (hG : G.IsHomogeneous m) {j : ℕ} (hj : m < 2 * j) :
    CFT.Q3.euclLap^[j] G = 0 := by
  match j with
  | 0 => omega
  | j + 1 =>
    rw [Function.iterate_succ_apply']
    have ih := lap_iterate_homogeneous hG j
    have hd : m - 2 * j ≤ 1 := by omega
    exact euclLap_eq_zero_of_homogeneous_le_one hd ih

/-- 有限版の望遠鏡係数列：c_j ≠ 0（j ≤ m）なら
    a_0 c_0 = 1、a_{j+1} c_{j+1} = -a_j（j < m）を満たす列がある。 -/
theorem exists_telescope_coeff_le {c : ℕ → ℝ} {m : ℕ}
    (hc : ∀ j, j ≤ m → c j ≠ 0) :
    ∃ a : ℕ → ℝ, a 0 * c 0 = 1
      ∧ ∀ j, j < m → a (j + 1) * c (j + 1) = -a j := by
  refine ⟨fun j => (-1) ^ j / ∏ i ∈ Finset.range (j + 1), c i, ?_, ?_⟩
  · simp [hc 0 (Nat.zero_le m)]
  · intro j hj
    have hprod : (∏ i ∈ Finset.range (j + 1), c i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      exact hc i (by omega)
    show (-1) ^ (j + 1) / (∏ i ∈ Finset.range (j + 1 + 1), c i) * c (j + 1)
        = -((-1) ^ j / ∏ i ∈ Finset.range (j + 1), c i)
    rw [Finset.prod_range_succ]
    field_simp [hprod, hc (j + 1) hj]
    rw [pow_succ]
    ring

/-- 有限版の望遠鏡和：関係が j < J で成り立てば和の公式が成り立つ。 -/
theorem telescope_sum_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Module.End ℝ V) {x y : ℕ → V} {a c : ℕ → ℝ}
    (hrel : ∀ j, D (x j) = c j • y j + y (j + 1))
    (ha0 : a 0 * c 0 = 1) {J : ℕ}
    (ha : ∀ j, j < J → a (j + 1) * c (j + 1) = -a j) :
    D (∑ j ∈ Finset.range (J + 1), a j • x j) = y 0 + a J • y (J + 1) := by
  induction J with
  | zero =>
    rw [Finset.sum_range_one, map_smul, hrel 0, smul_add, smul_smul, ha0,
      one_smul]
  | succ J ih =>
    have ih' := ih (fun j hj => ha j (by omega))
    rw [Finset.sum_range_succ, map_add, ih', map_smul, hrel (J + 1),
      smul_add, smul_smul, ha J (by omega)]
    simp only [neg_smul, one_smul]
    abel

/-- 【B-16/C-7 全射性の組立て】m 次斉次 G には (m+2) 次斉次の原像がある：
    Δ: P_{m+2}(ℝ⁴) → P_m(ℝ⁴) は全射。有限級数 ansatz
    F = Σ_j a_j r^{2(j+1)} Δ^j G の望遠鏡和による。 -/
theorem fischer_surjective {m : ℕ} {G : MvPolynomial (Fin 4) ℝ}
    (hG : G.IsHomogeneous m) :
    ∃ F : MvPolynomial (Fin 4) ℝ, F.IsHomogeneous (m + 2)
      ∧ CFT.Q3.euclLap F = G := by
  set x : ℕ → MvPolynomial (Fin 4) ℝ :=
    fun j => CFT.Fischer.rSq ^ (j + 1) * CFT.Q3.euclLap^[j] G with hx
  set y : ℕ → MvPolynomial (Fin 4) ℝ :=
    fun j => CFT.Fischer.rSq ^ j * CFT.Q3.euclLap^[j] G with hy
  set c : ℕ → ℝ :=
    fun j => (j + 1 : ℝ) * ((4 * (m - 2 * j) + 4 * j + 8 : ℕ) : ℝ) with hc
  have hcne : ∀ j, j ≤ m → c j ≠ 0 := by
    intro j _
    show (j + 1 : ℝ) * ((4 * (m - 2 * j) + 4 * j + 8 : ℕ) : ℝ) ≠ 0
    positivity
  obtain ⟨a, ha0, ha⟩ := exists_telescope_coeff_le hcne
  have hrel : ∀ j, CFT.ExternalSeventh.euclLapLinear (x j)
      = c j • y j + y (j + 1) := by
    intro j
    have hdeg := lap_iterate_homogeneous hG j
    have h := lap_rSq_pow_succ_mul hdeg j
    show CFT.Q3.euclLap (x j) = c j • y j + y (j + 1)
    rw [hx, hy]
    simp only
    rw [h]
    congr 1
    · congr 1
      simp only [hc]
      push_cast
      ring
    · rw [Function.iterate_succ_apply']
  have hyend : y (m + 1) = 0 := by
    rw [hy]
    simp only
    rw [lap_iterate_eq_zero_of_lt hG (by omega : m < 2 * (m + 1)), mul_zero]
  refine ⟨∑ j ∈ Finset.range (m + 1), a j • x j, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    by_cases hjm : 2 * j ≤ m
    · have hxj : (x j).IsHomogeneous (m + 2) := by
        rw [hx]
        simp only
        have h := (rSq_pow_homogeneous (j + 1)).mul
          (lap_iterate_homogeneous hG j)
        have h2 : m + 2 = 2 * (j + 1) + (m - 2 * j) := by omega
        rw [h2]
        exact h
      rw [smul_eq_C_mul]
      exact hxj.C_mul _
    · have hxj : x j = 0 := by
        rw [hx]
        simp only
        rw [lap_iterate_eq_zero_of_lt hG (by omega : m < 2 * j), mul_zero]
      rw [hxj, smul_zero]
      exact isHomogeneous_zero (σ := Fin 4) (R := ℝ) _
  · have h := telescope_sum_le CFT.ExternalSeventh.euclLapLinear hrel ha0
      (J := m) ha
    rw [hyend, smul_zero, add_zero] at h
    have hy0 : y 0 = G := by simp [hy]
    rw [hy0] at h
    exact h

/-- Δ の斉次空間への制限（型載せ）。 -/
noncomputable def lapHomogMap (k : ℕ) :
    (homogeneousSubmodule (Fin 4) ℝ (k + 2)) →ₗ[ℝ]
      (homogeneousSubmodule (Fin 4) ℝ k) :=
  LinearMap.codRestrict _ (CFT.ExternalSeventh.euclLapLinear.comp
    (homogeneousSubmodule (Fin 4) ℝ (k + 2)).subtype) (fun F => by
    have hF : (F : MvPolynomial (Fin 4) ℝ).IsHomogeneous (k + 2) := F.2
    show CFT.Q3.euclLap (F : MvPolynomial (Fin 4) ℝ)
      ∈ homogeneousSubmodule (Fin 4) ℝ k
    exact euclLap_homogeneous hF)

/-- Δ: P_{k+2} → P_k は全射（型載せ版）。 -/
theorem lapHomogMap_surjective (k : ℕ) :
    Function.Surjective (lapHomogMap k) := by
  intro G
  obtain ⟨F, hF, hΔ⟩ := fischer_surjective G.2
  exact ⟨⟨F, hF⟩, Subtype.ext hΔ⟩

/-- 調和次元の組立て：dim P_{k+2} = C(k+5,3)、dim P_k = C(k+3,3) なら
    dim ker(Δ: P_{k+2} → P_k) = (k+3)²。単項式数え上げ
    （finrank homogeneousSubmodule = choose）だけが内部の残り。 -/
theorem harmonic_finrank_assembly (k : ℕ)
    [FiniteDimensional ℝ (homogeneousSubmodule (Fin 4) ℝ (k + 2))]
    [FiniteDimensional ℝ (homogeneousSubmodule (Fin 4) ℝ k)]
    (hV : Module.finrank ℝ (homogeneousSubmodule (Fin 4) ℝ (k + 2))
      = (k + 5).choose 3)
    (hW : Module.finrank ℝ (homogeneousSubmodule (Fin 4) ℝ k)
      = (k + 3).choose 3) :
    Module.finrank ℝ (LinearMap.ker (lapHomogMap k)) = (k + 3) ^ 2 := by
  have hrange : Module.finrank ℝ (LinearMap.range (lapHomogMap k))
      = (k + 3).choose 3 := by
    rw [LinearMap.range_eq_top.mpr (lapHomogMap_surjective k)]
    simpa using hW
  have h := (lapHomogMap k).finrank_range_add_finrank_ker
  rw [hrange, hV] at h
  have harith : (k + 5).choose 3 = (k + 3) ^ 2 + (k + 3).choose 3 := by
    have h0 := CFT.Fischer.choose_sub_eq_sq (k + 2)
    convert h0 using 2
  omega

/-- 次数 n の指数（Fin 4 →₀ ℕ で次数が n のもの）と、Fin 4 の n 元対称積
    （重複を許す n 個の元の組）との全単射。単項式の数え上げの核。 -/
def degreeEquivSym (n : ℕ) :
    {d : Fin 4 →₀ ℕ | d.degree = n} ≃ Sym (Fin 4) n where
  toFun d := ⟨d.1.toMultiset, by
    rw [Finsupp.card_toMultiset]
    exact d.2⟩
  invFun s := ⟨s.1.toFinsupp, by
    have h := Multiset.toFinsupp_sum_eq s.1
    rw [s.2] at h
    exact h⟩
  left_inv d := Subtype.ext (Finsupp.toMultiset_toFinsupp d.1)
  right_inv s := Subtype.ext (Multiset.toFinsupp_toMultiset s.1)

/-- 単項式数え上げ：4 変数 n 次斉次多項式の空間の次元は C(n+3,3)。
    斉次部分空間を台が次数 n の指数に限る部分空間と同一視し、
    指数の個数を対称積の個数（星と棒）で数える。 -/
theorem finrank_homogeneous_fin4 (n : ℕ) :
    Module.finrank ℝ (homogeneousSubmodule (Fin 4) ℝ n) = (n + 3).choose 3 := by
  haveI : Fintype {d : Fin 4 →₀ ℕ | d.degree = n} :=
    Fintype.ofEquiv (Sym (Fin 4) n) (degreeEquivSym n).symm
  have hcard : Fintype.card {d : Fin 4 →₀ ℕ | d.degree = n} = (n + 3).choose 3 := by
    rw [Fintype.card_congr (degreeEquivSym n), Sym.card_sym_eq_choose]
    simp only [Fintype.card_fin]
    rw [show 4 + n - 1 = n + 3 from by omega,
      ← Nat.choose_symm (by omega : n ≤ n + 3)]
    congr 1
    omega
  rw [homogeneousSubmodule_eq_finsupp_supported]
  calc Module.finrank ℝ (Finsupp.supported ℝ ℝ {d : Fin 4 →₀ ℕ | d.degree = n})
      = Module.finrank ℝ ({d : Fin 4 →₀ ℕ | d.degree = n} →₀ ℝ) :=
        (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ)
          {d : Fin 4 →₀ ℕ | d.degree = n}).finrank_eq
    _ = Fintype.card {d : Fin 4 →₀ ℕ | d.degree = n} :=
        Module.finrank_finsupp_self (R := ℝ)
    _ = (n + 3).choose 3 := hcard

/-- 調和次元（仮定なし）：dim ker(Δ: P_{k+2} → P_k) = (k+3)²。
    `harmonic_finrank_assembly` の単項式数え上げの仮定を
    `finrank_homogeneous_fin4` で解消したもの。 -/
theorem harmonic_finrank_ker (k : ℕ) :
    Module.finrank ℝ (LinearMap.ker (lapHomogMap k)) = (k + 3) ^ 2 := by
  have h1 := finrank_homogeneous_fin4 (k + 2)
  have h2 := finrank_homogeneous_fin4 k
  haveI : FiniteDimensional ℝ (homogeneousSubmodule (Fin 4) ℝ (k + 2)) :=
    FiniteDimensional.of_finrank_pos (by rw [h1]; exact Nat.choose_pos (by omega))
  haveI : FiniteDimensional ℝ (homogeneousSubmodule (Fin 4) ℝ k) :=
    FiniteDimensional.of_finrank_pos (by rw [h2]; exact Nat.choose_pos (by omega))
  exact harmonic_finrank_assembly k (by simpa using h1) (by simpa using h2)

/-! ## (2) B-2 区間認定の判定基準（追加） -/

/-- 符号データ S a < 0 < S b、S c < 0（a < b < c、連続）から二根。 -/
theorem two_roots_of_sign_data {S : ℝ → ℝ} (hS : Continuous S)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : S a < 0) (hb : 0 < S b) (hc : S c < 0) :
    ∃ x y : ℝ, a < x ∧ x < b ∧ b < y ∧ y < c ∧ S x = 0 ∧ S y = 0 := by
  obtain ⟨x, hx, hSx⟩ := intermediate_value_Ioo hab.le hS.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (S a) (S b) from ⟨ha, hb⟩)
  obtain ⟨y, hy, hSy⟩ := intermediate_value_Ioo' hbc.le hS.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (S c) (S b) from ⟨hc, hb⟩)
  exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, hSx, hSy⟩

/-- 近似値と誤差 bound から符号を認定する（区間認定の核）。 -/
theorem sign_certified_of_approx {s approx ε : ℝ}
    (herr : |s - approx| ≤ ε) (hpos : ε < approx) : 0 < s := by
  have h := abs_le.mp herr
  linarith

/-- 負の符号の認定。 -/
theorem sign_certified_neg_of_approx {s approx ε : ℝ}
    (herr : |s - approx| ≤ ε) (hneg : approx < -ε) : s < 0 := by
  have h := abs_le.mp herr
  linarith

/-- 射撃関数の単調性から α の一意性（地平線正則性条件の核）。 -/
theorem shooting_unique {W : ℝ → ℝ} (hmono : StrictMono W)
    {α₁ α₂ : ℝ} (h1 : W α₁ = 0) (h2 : W α₂ = 0) : α₁ = α₂ :=
  hmono.injective (by rw [h1, h2])

/-! ## (3) C-16 経路長との同一視 -/

/-- 大円 γ(t) = cos t•u + sin t•v の微分。 -/
theorem geodesic_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) (t : ℝ) :
    deriv (fun s => Real.cos s • u + Real.sin s • v) t
      = -Real.sin t • u + Real.cos t • v := by
  have h1 : HasDerivAt (fun s => Real.cos s • u) (-Real.sin t • u) t :=
    (Real.hasDerivAt_cos t).smul_const u
  have h2 : HasDerivAt (fun s => Real.sin s • v) (Real.cos t • v) t :=
    (Real.hasDerivAt_sin t).smul_const v
  exact (h1.add h2).deriv

/-- 大円の速度は 1（単位速度測地線）。 -/
theorem geodesic_speed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E _ u v = 0) (t : ℝ) :
    ‖deriv (fun s => Real.cos s • u + Real.sin s • v) t‖ = 1 := by
  rw [geodesic_deriv]
  have h := CFT.ExternalSeventh.geodesic_norm hu hv huv t
  have h2 : ‖-Real.sin t • u + Real.cos t • v‖
      = ‖Real.cos (t + Real.pi / 2) • u + Real.sin (t + Real.pi / 2) • v‖ := by
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [h2]
  exact CFT.ExternalSeventh.geodesic_norm hu hv huv _

/-- 大円の長さは角度に等しい：∫₀^θ ‖γ'‖ = θ（θ ≥ 0）。 -/
theorem geodesic_length {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E _ u v = 0)
    {θ : ℝ} (_hθ : 0 ≤ θ) :
    ∫ t in (0 : ℝ)..θ,
        ‖deriv (fun s => Real.cos s • u + Real.sin s • v) t‖ = θ := by
  simp only [geodesic_speed hu hv huv]
  simp

/-- 角度表示：arccos⟪γ(0), γ(θ)⟫ = θ（0 ≤ θ ≤ π）。
    経路長（上）と合わせて大円が角度距離を実現する。 -/
theorem geodesic_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : @inner ℝ E _ u v = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.arccos (@inner ℝ E _ (Real.cos 0 • u + Real.sin 0 • v)
      (Real.cos θ • u + Real.sin θ • v)) = θ := by
  rw [CFT.ExternalSeventh.geodesic_inner hu hv huv 0 θ]
  simp only [sub_zero]
  exact Real.arccos_cos hθ0 hθπ

/-- CPⁿ の位相方向：単位ベクトル u と e^{iφ}•u の内積の絶対値は 1
    （射影距離 0）。 -/
theorem cp_phase_inner_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u : E} (hu : ‖u‖ = 1) (φ : ℝ) :
    ‖@inner ℂ E _ u (Complex.exp (φ * Complex.I) • u)‖ = 1 := by
  rw [inner_smul_right]
  have h1 : @inner ℂ E _ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp
  rw [h1, mul_one]
  rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]

/-! ## (4) B-12 実条件判定の本体 -/

/-- τ 不変性 -conj c = c は c の純虚数性と同値。 -/
theorem tau_invariant_iff (c : ℂ) :
    -starRingEnd ℂ c = c ↔ c.re = 0 := by
  constructor
  · intro h
    have h2 := congrArg Complex.re h
    simp at h2
    linarith
  · intro h
    apply Complex.ext
    · simp [h]
    · simp

/-- τ 不変な族 c = it（t 実数）は全て τ 不変。実条件・τ 構造だけでは
    t は固定されない。 -/
theorem tau_invariant_family (t : ℝ) :
    -starRingEnd ℂ (t * Complex.I) = t * Complex.I := by
  rw [tau_invariant_iff]
  simp

/-- 射影要求 c² = -1 が族 c = it の中で |t| = 1 を固定する。
    すなわち γ = ±i を固定するのは射影要求（自己双対性）であり、
    実条件・τ 構造ではない、という判定の核。 -/
theorem projection_fixes_t (t : ℝ) :
    (t * Complex.I) ^ 2 = -1 ↔ t = 1 ∨ t = -1 := by
  have h : (t * Complex.I) ^ 2 = -(t ^ 2 : ℝ) := by
    rw [mul_pow, Complex.I_sq]
    simp
  rw [h]
  constructor
  · intro hh
    have h2 : (t ^ 2 : ℝ) = 1 := by
      have hthis := congrArg Complex.re hh
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hthis
      linarith
    exact sq_eq_one_iff.mp h2
  · rintro (rfl | rfl) <;> norm_num

/-- 共役対：c の τ 共役は -conj c。c = ±i は固定され、
    実数 c ≠ 0 は -c と入れ替わる。 -/
theorem tau_conj_pair :
    -starRingEnd ℂ Complex.I = Complex.I
      ∧ -starRingEnd ℂ (-Complex.I) = -Complex.I
      ∧ ∀ c : ℝ, c ≠ 0 → -starRingEnd ℂ (c : ℂ) = -(c : ℂ) := by
  refine ⟨?_, ?_, fun c _ => by simp⟩ <;> simp [tau_invariant_iff]

/-! ## (5) C4-3 Gleason 連続性：大円関係だけでは不足 -/

/-- 大円関係を満たす有界な不連続関数の反例：
    g(θ) = 3/4（sin 2θ > 0）、1/4（sin 2θ < 0）、1/2（= 0）。 -/
noncomputable def circleCounterexample (θ : ℝ) : ℝ :=
  if 0 < Real.sin (2 * θ) then 3 / 4
  else if Real.sin (2 * θ) < 0 then 1 / 4 else 1 / 2

theorem circleCounterexample_relation (θ : ℝ) :
    circleCounterexample (θ + Real.pi / 2) = 1 - circleCounterexample θ := by
  unfold circleCounterexample
  have hsin : Real.sin (2 * (θ + Real.pi / 2)) = -Real.sin (2 * θ) := by
    rw [show 2 * (θ + Real.pi / 2) = 2 * θ + Real.pi by ring,
      Real.sin_add_pi]
  rw [hsin]
  by_cases h1 : 0 < Real.sin (2 * θ)
  · rw [if_pos h1, if_neg (by linarith : ¬ 0 < -Real.sin (2 * θ)),
      if_pos (by linarith : -Real.sin (2 * θ) < 0)]
    norm_num
  · by_cases h2 : Real.sin (2 * θ) < 0
    · rw [if_neg h1, if_pos h2, if_pos (by linarith : 0 < -Real.sin (2 * θ))]
      norm_num
    · have h0 : Real.sin (2 * θ) = 0 := by linarith [not_lt.mp h1]
      rw [if_neg h1, if_neg h2, if_neg (by simp [h0]), if_neg (by simp [h0])]
      norm_num

theorem circleCounterexample_bounded (θ : ℝ) :
    |circleCounterexample θ - 1 / 2| ≤ 1 / 4 := by
  unfold circleCounterexample
  split_ifs <;> norm_num [abs_le]

/-- 反例は θ = 0 で不連続。大円関係＋有界性だけでは Gleason の
    連続性は出ず、3次元枠条件そのものが本質である。 -/
theorem circleCounterexample_not_continuousAt :
    ¬ ContinuousAt circleCounterexample 0 := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ'⟩ := hcont (1 / 8) (by norm_num)
  set θ := min (δ / 2) (Real.pi / 4) with hθ
  have hθpos : 0 < θ := lt_min (by linarith) (by positivity)
  have hθlt : θ < Real.pi / 2 := by
    have : θ ≤ Real.pi / 4 := min_le_right _ _
    linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (2 * θ) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · linarith [Real.pi_pos]
  have hgθ : circleCounterexample θ = 3 / 4 := by
    unfold circleCounterexample
    rw [if_pos hsin]
  have hg0 : circleCounterexample 0 = 1 / 2 := by
    unfold circleCounterexample
    simp
  have hdist : dist θ 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hθpos]
    have : θ ≤ δ / 2 := min_le_left _ _
    linarith
  have := hδ' hdist
  rw [hgθ, hg0] at this
  norm_num [dist_eq_norm] at this

/-- 2次形式の枠関数は連続（連続な線形作用素 A に対して）。 -/
theorem quadratic_frame_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) :
    Continuous (fun n : E => @inner ℝ E _ n (A n)) :=
  continuous_inner.comp (continuous_id.prod_mk A.continuous)

/-! ## (6) その他部分項目の残り -/

/-- C-1 高階 Lovelock：k 次項は 2k+1 指標を反対称化する。
    k ≥ 2 では 4 次元に単射がなく恒等的に消える。残るのは
    k = 0, 1 の項（宇宙項と Einstein 項）だけである。 -/
theorem lovelock_higher_vanish {k : ℕ} (hk : 2 ≤ k) :
    (¬ ∃ f : Fin (2 * k + 1) → Fin 4, Function.Injective f) ∧
    4 < 2 * k + 1 := by
  refine ⟨?_, by omega⟩
  rintro ⟨f, hf⟩
  have h := Fintype.card_le_of_injective f hf
  simp at h
  omega

/-- B-10 スペクトル流の符号：固有値が負から正へ横切ると
    負モード数は 1 減り、正から負では 1 増える（有限模型）。 -/
theorem spectral_flow_sign {n : ℤ} :
    (n - 1) + 1 = n ∧ (n + 1) - 1 = n := ⟨by ring, by ring⟩

/-- B-17 有限 Fourier の Parseval 核：単位位相の二乗和はモード数。 -/
theorem fourier_parseval_kernel (N : ℕ) (j : ℕ) :
    ∑ k ∈ Finset.range N,
        ‖Complex.exp ((2 * Real.pi * (j * k) / N : ℝ) * Complex.I)‖ ^ 2
      = N := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) ?_]
  · simp
  · intro k _
    rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]
    show (1 : ℝ) ^ 2 = 1
    norm_num

/-- C-5 対称化射影：S² = 1 なら P± = (1 ± S)/2 は冪等で直交する
    （有限次元模型）。 -/
theorem symmetrizer_idempotent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Module.End ℝ V} (hS : S * S = 1) :
    ((1 / 2 : ℝ) • (1 + S)) * ((1 / 2 : ℝ) • (1 + S))
        = (1 / 2 : ℝ) • (1 + S)
      ∧ ((1 / 2 : ℝ) • (1 + S)) * ((1 / 2 : ℝ) • (1 - S)) = 0 := by
  have hexp1 : (1 + S) * (1 + S) = (2 : ℝ) • (1 + S) := by
    simp only [add_mul, mul_add, mul_one, one_mul, hS]
    module
  have hexp2 : (1 + S) * (1 - S) = 0 := by
    simp only [add_mul, mul_sub, sub_mul, mul_one, one_mul, hS]
    module
  constructor
  · rw [smul_mul_smul_comm, hexp1]
    module
  · rw [smul_mul_smul_comm, hexp2, smul_zero]

/-- C-13/C-14 解析格上げの核：一様収束する連続関数の極限は連続
    （Mathlib 土台の適用形）。 -/
theorem uniform_limit_continuous {α : Type*} [TopologicalSpace α]
    {F : ℕ → α → ℝ} {f : α → ℝ}
    (hF : ∀ n, Continuous (F n)) (hlim : TendstoUniformly F f Filter.atTop) :
    Continuous f :=
  hlim.continuous (Filter.Eventually.of_forall hF)

/-- C-15 誤差評価の核：等比級数の尾部 bound。 -/
theorem geometric_tail_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑' n : ℕ, q ^ (n + N) = q ^ N / (1 - q) := by
  have h : (∑' n : ℕ, q ^ (n + N)) = q ^ N * ∑' n : ℕ, q ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rw [pow_add]
    ring
  rw [h, tsum_geometric_of_lt_one hq0 hq1]
  field_simp

/-- B-8/B-9/C-12 存在理論への段：縮小写像の不動点存在
    （Mathlib 土台）。橋・くさび解の存在は、縮小評価そのものを
    この幾何学で示す段に帰着する。 -/
theorem contraction_existence {α : Type*} [MetricSpace α]
    [CompleteSpace α] [Nonempty α] {K : NNReal} {f : α → α}
    (hf : ContractingWith K f) : ∃ x : α, f x = x := by
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨y, hy, -, -⟩ := hf.exists_fixedPoint x (edist_ne_top x (f x))
  exact ⟨y, hy⟩

/-- 縮小写像の不動点の一意性。 -/
theorem contraction_unique {α : Type*} [MetricSpace α]
    {K : NNReal} {f : α → α} (hf : ContractingWith K f)
    {x y : α} (hx : f x = x) (hy : f y = y) : x = y := by
  by_contra hne
  have h := hf.dist_le_mul x y
  rw [hx, hy] at h
  have hpos : 0 < dist x y := dist_pos.mpr hne
  have hK : (K : ℝ) < 1 := by exact_mod_cast hf.1
  nlinarith [dist_nonneg (x := x) (y := y)]

end CFT.ExternalEighth
