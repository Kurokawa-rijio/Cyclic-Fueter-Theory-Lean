/-
  Fock 空間の完備化

  モードの集合 σ について、占有数 s : σ →₀ ℕ（有限個のモードでしか
  0 でない）全体を添字とする ℓ² 空間を Fock 空間として採用する。
  これは代数的 Fock 空間（有限粒子状態の張る空間）の完備化の
  同定先を、定義として選ぶものである：有限粒子状態は占有数基底の
  有限線形結合として埋め込まれ、その閉包が全体になることを示す。

  * 占有数基底 |s⟩ は正規直交系であり、任意の状態は係数
    x s = ⟨s|x⟩ による展開 x = Σ_s (x s) |s⟩ をもつ。
  * ノルム二乗は係数の二乗和 ‖x‖² = Σ'_s ‖x s‖² である。
  * 代数的 Fock の Bargmann 重み w(s) = ∏_i (s i)! に対して、
    係数に √w(s) を掛けた埋め込みのノルム二乗は
    Σ_s w(s) ‖c s‖² になる。すなわち正規化された基底 |s⟩ は
    単項式 X^s / √w(s) に対応する。
  * 生成・消滅は基底上の形
        a_i |s⟩ = √(s i) |s − e_i⟩、  a_i† |s⟩ = √(s i + 1) |s + e_i⟩
    で与える。無限モードの生成・消滅作用素は非有界であり、ここでは
    有限粒子部分空間／基底上の形としてのみ扱う（全空間上の有界
    作用素としては定義しない）。この形で正準交換関係
    [a_i, a_j†] |s⟩ = δ_ij |s⟩ と随伴の行列要素を示す。
-/
import Mathlib

namespace CFT.FockCompletion

open scoped InnerProductSpace

variable {σ : Type*} [DecidableEq σ]

/-- 占有数：有限個のモードでしか 0 でない、モードごとの粒子数。 -/
abbrev Occupation (σ : Type*) : Type _ := σ →₀ ℕ

/-- Fock 空間：占有数全体を添字とする複素 ℓ² 空間。
代数的 Fock 空間の完備化の同定先として、この定義を選ぶ。 -/
abbrev FockSpace (σ : Type*) : Type _ := lp (fun _ : Occupation σ => ℂ) 2

/-- 占有数基底ベクトル |s⟩。 -/
noncomputable def basisVec (s : Occupation σ) : FockSpace σ :=
  lp.single 2 s 1

/-- Bargmann 重み w(s) = ∏_{i ∈ supp s} (s i)!。
代数的 Fock における ⟨X^s, X^s⟩ の値である。 -/
def bargmannWeight (s : Occupation σ) : ℕ :=
  ∏ i ∈ s.support, Nat.factorial (s i)

/-- 有限台係数 c に対する有限粒子状態 Σ_s c s |s⟩。
代数的 Fock 空間からの埋め込みである。 -/
noncomputable def finiteVec (c : Occupation σ →₀ ℂ) : FockSpace σ :=
  ∑ s ∈ c.support, c s • basisVec s

/-- Bargmann 重み付きの埋め込み Σ_s √w(s) c s |s⟩。
単項式基底 X^s に対応する係数 c を正規化基底へ移す。 -/
noncomputable def bargmannVec (c : Occupation σ →₀ ℂ) : FockSpace σ :=
  ∑ s ∈ c.support, ((Real.sqrt (bargmannWeight s : ℝ) : ℂ) * c s) • basisVec s

/-- 基底上の消滅 a_i |s⟩ = √(s i) |s − e_i⟩。
非有界作用素の有限粒子部分空間上の形である。 -/
noncomputable def annBasis (i : σ) (s : Occupation σ) : FockSpace σ :=
  (Real.sqrt (s i : ℝ) : ℂ) • basisVec (s - (Finsupp.single i 1 : Occupation σ))

/-- 基底上の生成 a_i† |s⟩ = √(s i + 1) |s + e_i⟩。
非有界作用素の有限粒子部分空間上の形である。 -/
noncomputable def creBasis (i : σ) (s : Occupation σ) : FockSpace σ :=
  (Real.sqrt ((s i : ℝ) + 1) : ℂ) • basisVec (s + (Finsupp.single i 1 : Occupation σ))

/-- 全粒子数：占有数の総和。台は有限なので有限和である。 -/
def totalNumber (s : Occupation σ) : ℕ :=
  ∑ i ∈ s.support, s i

/-- 基底ベクトルの係数：|s⟩ は添字 s で 1、それ以外で 0。 -/
theorem basisVec_apply (s t : Occupation σ) :
    basisVec s t = if t = s then 1 else 0 := by
  by_cases h : t = s
  · subst h
    simp [basisVec, lp.single_apply_self]
  · simp [basisVec, lp.single_apply, h]

/-- 占有数基底の内積は Kronecker デルタである。 -/
theorem inner_basisVec (s t : Occupation σ) :
    ⟪basisVec s, basisVec t⟫_ℂ = if s = t then 1 else 0 := by
  show ⟪lp.single 2 s (1 : ℂ), basisVec t⟫_ℂ = _
  rw [lp.inner_single_left, basisVec_apply]
  by_cases h : s = t
  · simp [h, RCLike.inner_apply]
  · simp [h, RCLike.inner_apply]

/-- 占有数基底は正規直交系である。 -/
theorem orthonormal_basisVec : Orthonormal ℂ (basisVec (σ := σ)) := by
  rw [orthonormal_iff_ite]
  intro s t
  exact inner_basisVec s t

/-- 係数の抽出：⟨s|x⟩ = x s。 -/
theorem inner_basisVec_left (s : Occupation σ) (x : FockSpace σ) :
    ⟪basisVec s, x⟫_ℂ = x s := by
  show ⟪lp.single 2 s (1 : ℂ), x⟫_ℂ = x s
  rw [lp.inner_single_left, RCLike.inner_apply]
  simp

/-- 係数展開：任意の状態は占有数基底の無限線形結合である。 -/
theorem hasSum_expansion (x : FockSpace σ) :
    HasSum (fun s : Occupation σ => x s • basisVec s) x := by
  have h := lp.hasSum_single (p := 2) ENNReal.two_ne_top x
  simpa [basisVec, ← lp.single_smul] using h

/-- 有限集合による切断は状態に収束する。 -/
theorem tendsto_truncation (x : FockSpace σ) :
    Filter.Tendsto
      (fun T : Finset (Occupation σ) => ∑ s ∈ T, x s • basisVec s)
      Filter.atTop (nhds x) :=
  hasSum_expansion x

/-- 有限粒子部分空間（基底の張る空間）は稠密である。
すなわち ℓ² 空間は代数的 Fock 空間の完備化である。 -/
theorem dense_span_basisVec :
    Dense (Submodule.span ℂ (Set.range (basisVec (σ := σ))) :
      Set (FockSpace σ)) := by
  intro x
  refine mem_closure_of_tendsto (tendsto_truncation x) ?_
  filter_upwards with T
  simp only [SetLike.mem_coe]
  exact sum_mem fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- ノルム二乗は係数の二乗和である。 -/
theorem norm_sq_eq_tsum (x : FockSpace σ) :
    ‖x‖ ^ 2 = ∑' s : Occupation σ, ‖x s‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [ENNReal.toReal_ofNat]; norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- 係数は二乗可和である。 -/
theorem summable_norm_sq (x : FockSpace σ) :
    Summable fun s : Occupation σ => ‖x s‖ ^ 2 := by
  have h := (lp.memℓp x).summable (p := 2) (by rw [ENNReal.toReal_ofNat]; norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- 有限線形結合のノルム二乗は係数の二乗和である（等長性）。 -/
theorem norm_sq_sum_smul (T : Finset (Occupation σ)) (c : Occupation σ → ℂ) :
    ‖∑ s ∈ T, c s • basisVec s‖ ^ 2 = ∑ s ∈ T, ‖c s‖ ^ 2 := by
  have hsum : (∑ s ∈ T, c s • basisVec s)
      = ∑ s ∈ T, lp.single 2 s (c s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [basisVec, ← lp.single_smul]
  have h := lp.norm_sum_single (p := 2) (by rw [ENNReal.toReal_ofNat]; norm_num) c T
  rw [hsum]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- 代数的 Fock からの埋め込みは等長である。 -/
theorem norm_sq_finiteVec (c : Occupation σ →₀ ℂ) :
    ‖finiteVec c‖ ^ 2 = ∑ s ∈ c.support, ‖c s‖ ^ 2 :=
  norm_sq_sum_smul c.support c

/-- Bargmann 重み付き埋め込みのノルム二乗は
Σ_s w(s) ‖c s‖² である。 -/
theorem norm_sq_bargmannVec (c : Occupation σ →₀ ℂ) :
    ‖bargmannVec c‖ ^ 2
      = ∑ s ∈ c.support, (bargmannWeight s : ℝ) * ‖c s‖ ^ 2 := by
  unfold bargmannVec
  rw [norm_sq_sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ bargmannWeight s)]

/-- 真空 |0⟩ のノルムは 1 である。 -/
theorem norm_vacuum : ‖basisVec (0 : Occupation σ)‖ = 1 :=
  orthonormal_basisVec.1 0

/-- 消滅は真空を消す：a_i |0⟩ = 0。 -/
theorem annBasis_vacuum (i : σ) :
    annBasis i (0 : Occupation σ) = 0 := by
  simp [annBasis]

/-- 真空の全粒子数は 0 である。 -/
theorem totalNumber_zero : totalNumber (0 : Occupation σ) = 0 := by
  simp [totalNumber]

/-- 1 粒子状態 e_i の全粒子数は 1 である。 -/
theorem totalNumber_single (i : σ) :
    totalNumber ((Finsupp.single i 1 : Occupation σ)) = 1 := by
  simp [totalNumber, Finsupp.support_single_ne_zero]

/-- 正準交換関係の基底形：
[a_i, a_j†] |s⟩ = δ_ij |s⟩。左辺は
√(s j + 1) a_i |s + e_j⟩ − √(s i) a_j† |s − e_i⟩ と展開した形である。 -/
theorem ccr_basis (i j : σ) (s : Occupation σ) :
    (Real.sqrt ((s j : ℝ) + 1) : ℂ) • annBasis i (s + (Finsupp.single j 1 : Occupation σ))
      - (Real.sqrt (s i : ℝ) : ℂ) • creBasis j (s - (Finsupp.single i 1 : Occupation σ))
    = if i = j then basisVec s else 0 := by
  have hsqrt : ∀ a : ℝ, 0 ≤ a →
      (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    intro a ha
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have hidx : s + (Finsupp.single i 1 : Occupation σ) - (Finsupp.single i 1 : Occupation σ) = s := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp [Finsupp.add_apply, Finsupp.tsub_apply]
      · simp [Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Ne.symm hk)]
    have hcoeff : (Nat.cast ((s + (Finsupp.single i 1 : Occupation σ)) i) : ℝ) = (s i : ℝ) + 1 := by
      simp [Finsupp.add_apply]
    unfold annBasis creBasis
    rw [hidx, hcoeff]
    simp only [smul_smul]
    rw [hsqrt _ (by positivity : (0 : ℝ) ≤ (s i : ℝ) + 1)]
    by_cases hs : s i = 0
    · simp [hs]
    · have hidx2 : s - (Finsupp.single i 1 : Occupation σ) + (Finsupp.single i 1 : Occupation σ) = s := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp only [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne (Ne.symm hk)]
      have hcoeff2 : (Nat.cast ((s - (Finsupp.single i 1 : Occupation σ)) i) : ℝ) + 1 = (s i : ℝ) := by
        have h1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hs
        have h2 : (s - (Finsupp.single i 1 : Occupation σ)) i = s i - 1 := by
          simp [Finsupp.tsub_apply]
        rw [h2, Nat.cast_sub h1]
        push_cast
        ring
      rw [hidx2, hcoeff2, hsqrt _ (by positivity : (0 : ℝ) ≤ (s i : ℝ)),
        ← sub_smul]
      convert one_smul ℂ (basisVec s) using 1
      push_cast
      ring
  · rw [if_neg h]
    have hidx : s + (Finsupp.single j 1 : Occupation σ) - (Finsupp.single i 1 : Occupation σ)
        = s - (Finsupp.single i 1 : Occupation σ) + Finsupp.single j 1 := by
      ext k
      by_cases hi : k = i
      · subst hi
        simp [Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Ne.symm h)]
      · by_cases hj : k = j
        · subst hj
          simp [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne h]
        · simp [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne (Ne.symm hi),
            Finsupp.single_eq_of_ne (Ne.symm hj)]
    have hcoeff1 : (Nat.cast ((s + (Finsupp.single j 1 : Occupation σ)) i) : ℝ) = (s i : ℝ) := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h)]
    have hcoeff2 : (Nat.cast ((s - (Finsupp.single i 1 : Occupation σ)) j) : ℝ) = (s j : ℝ) := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h]
    unfold annBasis creBasis
    rw [hidx, hcoeff1, hcoeff2]
    simp only [smul_smul]
    rw [mul_comm (Real.sqrt ((s j : ℝ) + 1) : ℂ) (Real.sqrt (s i : ℝ) : ℂ),
      sub_self]

/-- 随伴の行列要素：⟨t|a_i†|s⟩ = 共役 ⟨s|a_i|t⟩。 -/
theorem adjoint_matrix_element (i : σ) (s t : Occupation σ) :
    ⟪basisVec t, creBasis i s⟫_ℂ
      = starRingEnd ℂ ⟪basisVec s, annBasis i t⟫_ℂ := by
  have hcre : ⟪basisVec t, creBasis i s⟫_ℂ
      = if t = s + (Finsupp.single i 1 : Occupation σ)
        then (Real.sqrt ((s i : ℝ) + 1) : ℂ) else 0 := by
    unfold creBasis
    rw [inner_smul_right, inner_basisVec]
    by_cases ht : t = s + (Finsupp.single i 1 : Occupation σ) <;> simp [ht]
  have hann : ⟪basisVec s, annBasis i t⟫_ℂ
      = if s = t - (Finsupp.single i 1 : Occupation σ)
        then (Real.sqrt (t i : ℝ) : ℂ) else 0 := by
    unfold annBasis
    rw [inner_smul_right, inner_basisVec]
    by_cases hs : s = t - (Finsupp.single i 1 : Occupation σ) <;> simp [hs]
  rw [hcre, hann]
  by_cases ht : t = s + (Finsupp.single i 1 : Occupation σ)
  · subst ht
    have hidx : s = s + (Finsupp.single i 1 : Occupation σ) - Finsupp.single i 1 := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp [Finsupp.add_apply, Finsupp.tsub_apply]
      · simp [Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Ne.symm hk)]
    have hcoeff : (Nat.cast ((s + (Finsupp.single i 1 : Occupation σ)) i) : ℝ) = (s i : ℝ) + 1 := by
      simp [Finsupp.add_apply]
    rw [if_pos rfl, if_pos hidx, hcoeff]
    simp
  · rw [if_neg ht]
    by_cases hs : s = t - (Finsupp.single i 1 : Occupation σ)
    · have hti : t i = 0 := by
        by_contra hne
        apply ht
        ext k
        have hk : s k = (t - (Finsupp.single i 1 : Occupation σ)) k := by rw [hs]
        by_cases hki : k = i
        · subst hki
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hk
          simp [Finsupp.add_apply]
          omega
        · simp only [Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne (Ne.symm hki), Nat.sub_zero] at hk
          simp [Finsupp.add_apply,
            Finsupp.single_eq_of_ne (Ne.symm hki), hk]
      rw [if_pos hs, hti]
      simp
    · rw [if_neg hs]
      simp

end CFT.FockCompletion
