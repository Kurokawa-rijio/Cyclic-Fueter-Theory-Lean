/-
  奇数次元の Dirac 作用素の指数と、首の上の単極子ゼロモード。

  奇数次元では体積元 `ω = γ₁ ⋯ γ_{2n+1}` は各 `γᵢ` と交換する。
  `γᵢ` を積の反対側へ移すとき、自分自身とは交換し、残りの
  `2n` 個とは反交換するので、符号は `(-1)^{2n} = 1` である。
  したがって体積元はカイラリティ（グレーディング）にはならず、
  Dirac 作用素は次数付けのない自己準同型 `D : E → E` として
  現れる。有限次元では階数・退化次数の定理により
  `dim ker D − dim coker D = 0` であり、対称な場合には
  余核は核そのものと一致する。

  首の上では `W = 0` により 2 次元 Dirac 場の質量 `m = W / r`
  は消える。等スピン `1/2` の成分は単極子の電荷 `q = ±1/2` を
  もち、球面上の還元された一階方程式の二つの分岐のうち、
  `q = 1/2` では一方の分岐にだけ両端で `L²` なゼロモードが
  あり、その整数ラベルは `m = 0` の一つだけである。他方の
  分岐には `L²` なラベルはない。よって還元された模型の指数
  （二つの分岐の `L²` ゼロモードの個数の差）は `1 − 0 = 1`
  であり、最低の準位は `j = q − 1/2 = 0`、縮退度は
  `2q = 1` である。電荷の符号を変えると指数は `-1` になる。

  ここで型に明示する同定は、奇数次元の Dirac 作用素を
  有限次元空間上の次数付けのない自己準同型と見ることと
  Clifford 族の関係、首で `W = 0` であること、等スピン成分
  への電荷 `q = ±1/2` の割り当てである。球面上の Dirac
  作用素から還元された一階方程式への縮約、磁気量子数の
  整数への量子化、分岐とカイラリティの同定、還元された
  模型の指数と Fredholm 指数の同定は、ラベルの列挙と
  分岐の形として型の側に置く。
-/
import CFT.Quantum.ReducedDiracZeroModeAssembly
import CFT.Quantum.FermionDiracSpectrum
import CFT.Foundations.ClaimReinforcement
import Mathlib.Tactic

open Real Set

namespace CFT.OddIndexMonopole

/-! ### 体積元と符号 -/

/-- Clifford 族 `γ : Fin n → B` の体積元 `γ₀ ⋯ γ_{n-1}`。
    積の順序は添字の順序である。 -/
def volumeElement {B : Type*} [Ring B] {n : ℕ} (γ : Fin n → B) : B :=
  ((List.finRange n).map γ).prod

/-- 種類：補題（符号の数え上げ）。
    強さ：任意の添字の列に対する主張。
    仮定：異なる添字の Clifford 元は反交換する。
    結論：`γₖ` を列の積の反対側へ移す符号は、列の中で
    `k` と異なる添字の個数の偶奇で決まる。`γₖ` 自身とは
    交換するので、その分は符号に寄与しない。 -/
theorem gamma_mul_list_prod {ι B : Type*} [DecidableEq ι] [Ring B]
    (γ : ι → B)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = - γ j * γ i) (k : ι) :
    ∀ l : List ι, γ k * (l.map γ).prod
      = (-1 : ℤ) ^ (l.countP (· ≠ k)) • ((l.map γ).prod * γ k) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons]
    by_cases hak : a = k
    · subst hak
      have hif : (if (decide (a ≠ a)) = true then 1 else 0) = 0 := by simp
      rw [hif, add_zero]
      calc γ a * (γ a * (l.map γ).prod)
          = γ a * ((-1 : ℤ) ^ (l.countP (· ≠ a))
              • ((l.map γ).prod * γ a)) := by
            rw [ih]
        _ = (-1 : ℤ) ^ (l.countP (· ≠ a))
              • (γ a * (l.map γ).prod * γ a) := by
            rw [mul_smul_comm, mul_assoc]
    · have hif : (if (decide (a ≠ k)) = true then 1 else 0) = 1 := by
        simp [hak]
      rw [hif]
      have hsign : (-1 : ℤ) ^ (l.countP (· ≠ k) + 1)
          = - (-1 : ℤ) ^ (l.countP (· ≠ k)) := by
        rw [pow_succ]; ring
      rw [hsign, neg_zsmul]
      calc γ k * (γ a * (l.map γ).prod)
          = - (γ a * (γ k * (l.map γ).prod)) := by
            rw [← mul_assoc, hanti k a (Ne.symm hak), ← neg_mul, mul_assoc]
        _ = - ((-1 : ℤ) ^ (l.countP (· ≠ k))
              • (γ a * (l.map γ).prod * γ k)) := by
            rw [ih, mul_smul_comm, mul_assoc]

/-- 重複のない列では、`k` と異なる元の個数に `1` を足すと
    列の長さになる（`k` が列に現れる場合）。 -/
theorem countP_ne_add_one {ι : Type*} [DecidableEq ι] {l : List ι}
    {k : ι} (hd : l.Nodup) (hk : k ∈ l) :
    l.countP (· ≠ k) + 1 = l.length := by
  have h1 := l.length_eq_countP_add_countP (· = k)
  have h2 : l.countP (· = k) = 1 := List.count_eq_one_of_mem hd hk
  have hfun : (fun a => decide ¬decide (a = k) = true)
      = (fun a => decide (a ≠ k)) := by
    funext a
    by_cases ha : a = k <;> simp [ha]
  rw [hfun, h2] at h1
  omega

/-- 種類：定理（奇数次元の体積元は中心に入る）。
    強さ：任意の `n`、任意の環の上の Clifford 族。
    仮定：異なる添字の Clifford 元は反交換する。
    結論：体積元 `ω = γ₀ ⋯ γ_{2n}` は各 `γₖ` と交換する。
    残りの因子が `2n` 個で偶数個であることが理由である。 -/
theorem gamma_mul_volumeElement_odd {B : Type*} [Ring B] {n : ℕ}
    (γ : Fin (2 * n + 1) → B)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = - γ j * γ i)
    (k : Fin (2 * n + 1)) :
    γ k * volumeElement γ = volumeElement γ * γ k := by
  have hcount : (List.finRange (2 * n + 1)).countP (· ≠ k) = 2 * n := by
    have h := countP_ne_add_one (List.nodup_finRange (2 * n + 1))
      (List.mem_finRange k)
    rw [List.length_finRange] at h
    omega
  have hsign : (-1 : ℤ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  unfold volumeElement
  rw [gamma_mul_list_prod γ hanti k (List.finRange (2 * n + 1)),
    hcount, hsign, one_zsmul]

/-- 体積元は各 Clifford 元と交換する（積の順序を替えた形）。 -/
theorem volumeElement_mul_gamma_odd {B : Type*} [Ring B] {n : ℕ}
    (γ : Fin (2 * n + 1) → B)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = - γ j * γ i)
    (k : Fin (2 * n + 1)) :
    volumeElement γ * γ k = γ k * volumeElement γ :=
  (gamma_mul_volumeElement_odd γ hanti k).symm

/-- 各 `γᵢ` が `γᵢ² = 1` を満たせば、各 `γᵢ` は単元であり、
    体積元も単元である。 -/
theorem volumeElement_isUnit {B : Type*} [Ring B] {n : ℕ}
    (γ : Fin n → B) (hsq : ∀ i, γ i * γ i = 1) :
    IsUnit (volumeElement γ) := by
  unfold volumeElement
  apply List.prod_isUnit
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
  exact ⟨⟨γ i, γ i, hsq i, hsq i⟩, rfl⟩

/-- 種類：定理（体積元はグレーディングにならない）。
    強さ：任意の `n`、実代数の上の Clifford 族。
    仮定：異なる添字では反交換し、各 `γᵢ² = 1`。
    結論：体積元はどの `γₖ` とも反交換しない。交換することと
    反交換することが両立すれば `γₖω = 0` となるが、`γₖω` は
    単元なので零にはならない。 -/
theorem volumeElement_not_anticommutes {B : Type*} [Ring B]
    [Nontrivial B] [Algebra ℝ B] {n : ℕ}
    (γ : Fin (2 * n + 1) → B)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = - γ j * γ i)
    (hsq : ∀ i, γ i * γ i = 1) (k : Fin (2 * n + 1)) :
    ¬ volumeElement γ * γ k = -(γ k * volumeElement γ) := by
  intro hantiω
  have hx : γ k * volumeElement γ = -(γ k * volumeElement γ) :=
    (gamma_mul_volumeElement_odd γ hanti k).trans hantiω
  have hzero : γ k * volumeElement γ = 0 := by
    have h2 : (2 : ℝ) • (γ k * volumeElement γ) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hx
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have hγk : IsUnit (γ k) := ⟨⟨γ k, γ k, hsq k, hsq k⟩, rfl⟩
  have hunit : IsUnit (γ k * volumeElement γ) :=
    hγk.mul (volumeElement_isUnit γ hsq)
  exact hunit.ne_zero hzero

/-! ### 次数付けのない自己準同型の指数 -/

/-- 種類：定理（有限次元の自己準同型の指数は零）。
    強さ：対称性を仮定しない。
    仮定：空間が有限次元で、`D` がその自己準同型であること。
    結論：`dim ker D − dim coker D = 0`。ここで
    `dim coker D = dim E − dim range D` である。 -/
theorem endomorphism_index_eq_zero {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (D : E →ₗ[𝕜] E) :
    (Module.finrank 𝕜 (LinearMap.ker D) : ℤ)
      - ((Module.finrank 𝕜 E : ℤ)
        - Module.finrank 𝕜 (LinearMap.range D)) = 0 := by
  have h := D.finrank_range_add_finrank_ker
  have h' : (Module.finrank 𝕜 (LinearMap.range D) : ℤ)
      + Module.finrank 𝕜 (LinearMap.ker D)
      = Module.finrank 𝕜 E := by exact_mod_cast h
  omega

/-- 種類：組立て定理（奇数次元の指数）。
    強さ：任意の `n` の Clifford 族と、有限次元空間上の
    次数付けのない自己準同型 `D` に対する主張。Dirac
    作用素をこの `D` と見る同定は、`D` が同じ空間の
    自己準同型であることとして型に明示する。
    仮定：異なる添字では反交換し、各 `γᵢ² = 1`。
    結論：体積元は各 `γₖ` と交換して単元であり、どの
    `γₖ` とも反交換しないのでグレーディングを与えず、
    `D` の指数 `dim ker D − dim coker D` は零である。 -/
theorem vii6_odd_dirac_index_zero {B : Type*} [Ring B] [Nontrivial B]
    [Algebra ℝ B] {n : ℕ} (γ : Fin (2 * n + 1) → B)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = - γ j * γ i)
    (hsq : ∀ i, γ i * γ i = 1)
    {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (D : E →ₗ[𝕜] E) :
    (∀ k, γ k * volumeElement γ = volumeElement γ * γ k)
      ∧ (∀ k, ¬ volumeElement γ * γ k = -(γ k * volumeElement γ))
      ∧ IsUnit (volumeElement γ)
      ∧ (Module.finrank 𝕜 (LinearMap.ker D) : ℤ)
          - ((Module.finrank 𝕜 E : ℤ)
            - Module.finrank 𝕜 (LinearMap.range D)) = 0 :=
  ⟨fun k => gamma_mul_volumeElement_odd γ hanti k,
   fun k => volumeElement_not_anticommutes γ hanti hsq k,
   volumeElement_isUnit γ hsq,
   endomorphism_index_eq_zero D⟩

/-- 種類：組立て定理（対称な場合の余核）。
    強さ：内積空間の上の対称な自己準同型に対する主張。
    仮定：`D` が対称であること。奇数次元の Dirac 作用素が
    対称になることは、この仮定として型に明示する。
    結論：余核は核と一致し、有限次元では指数は零である。 -/
theorem vii6_symmetric_index_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (D : E →ₗ[𝕜] E)
    (hD : ∀ x y, inner (D x) y = (inner x (D y) : 𝕜)) :
    (LinearMap.range D)ᗮ = LinearMap.ker D
      ∧ (Module.finrank 𝕜 (LinearMap.ker D) : ℤ)
          - ((Module.finrank 𝕜 E : ℤ)
            - Module.finrank 𝕜 (LinearMap.range D)) = 0 :=
  ⟨CFT.Reinforce.range_orthogonal_eq_ker D hD,
   CFT.Reinforce.index_eq_zero_finrank D hD⟩

/-! ### 首の上の単極子：ラベル、ゼロモード、指数 -/

/-- 還元された模型の指数：電荷 `q` の単極子について、一方の
    分岐で両端 `L²` になる整数ラベルの個数から、他方の分岐
    で両端 `L²` になる整数ラベルの個数を引いたもの。 -/
noncomputable def reducedMonopoleIndex (q : ℝ) : ℤ :=
  ({k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (k : ℝ) q}.ncard : ℤ)
    - ({k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (-(k : ℝ)) (-q)}.ncard
        : ℤ)

/-- 整数ラベルについて `|k| < 1` であるのは `k = 0` の
    ときに限る。 -/
theorem int_abs_lt_one_iff (k : ℤ) : |(k : ℝ)| < 1 ↔ k = 0 := by
  constructor
  · intro h
    rw [abs_lt] at h
    have h1 : (-1 : ℤ) < k := by exact_mod_cast h.1
    have h2 : k < 1 := by exact_mod_cast h.2
    omega
  · intro h
    rw [h]
    norm_num

/-- 種類：定理（`q = 1/2` の `L²` ラベルは一つ）。
    強さ：整数ラベルの列挙そのもの。
    仮定：なし。
    結論：一方の分岐で両端 `L²` になる整数ラベルは
    `m = 0` ただ一つであり、その個数は縮退度 `2q = 1` に
    等しい。 -/
theorem monopole_half_charge_labels :
    {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (k : ℝ) (1 / 2)}
      = {0} := by
  have h := ((CFT.ReducedDiracZeroMode.monopole_zero_mode_count 0).2.2.1).1
  simpa using h

/-- 種類：定理（他方の分岐には `L²` ラベルがない）。
    強さ：整数ラベルの列挙そのもの。
    仮定：なし。
    結論：`q = 1/2` の他方の分岐では、どの整数ラベルも
    両端で `L²` にならない。 -/
theorem monopole_half_charge_opposite_labels_empty :
    {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (-(k : ℝ)) (-(1 / 2))}
      = ∅ := by
  ext k
  simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
  rw [CFT.ReducedDiracZeroMode.monopoleL2_iff, abs_neg]
  have h := abs_nonneg (k : ℝ)
  linarith

/-- 電荷の符号を変えると、二つの分岐の役割が入れ替わる：
    `q = -1/2` では一方の分岐に `L²` ラベルはなく、他方の
    分岐のラベルは `m = 0` ただ一つである。 -/
theorem monopole_neg_half_charge_labels :
    {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (k : ℝ) (-(1 / 2))}
        = ∅
      ∧ {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (-(k : ℝ)) (1 / 2)}
        = {0} := by
  constructor
  · ext k
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rw [CFT.ReducedDiracZeroMode.monopoleL2_iff]
    have h := abs_nonneg (k : ℝ)
    linarith
  · ext k
    simp only [mem_setOf_eq, mem_singleton_iff]
    rw [CFT.ReducedDiracZeroMode.monopoleL2_iff, abs_neg]
    have h : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h]
    exact int_abs_lt_one_iff k

/-- 種類：定理（`q = 1/2`、`m = 0` のゼロモード）。
    強さ：還元された一階方程式の解としての主張。
    仮定：なし。
    結論：厳密解 `tan(θ/2)⁰ sin θ^{1/2}` は区間 `(0, π)` 上で
    一方の分岐の方程式を満たして両端で `L²` であり、零では
    なく、その分岐の解はすべてこの解の定数倍に限る。他方の
    分岐の厳密解は両端で `L²` にならない。 -/
theorem monopole_half_charge_zero_mode :
    (∀ θ ∈ Ioo 0 π,
        HasDerivAt (CFT.DiracEigenId.monopoleU 0 (1 / 2))
          (CFT.DiracEigenId.monopoleV 0 (1 / 2) θ
            * CFT.DiracEigenId.monopoleU 0 (1 / 2) θ) θ)
      ∧ CFT.DiracEigenId.monopoleU 0 (1 / 2) (π / 2) ≠ 0
      ∧ CFT.ReducedDiracZeroMode.monopoleL2 0 (1 / 2)
      ∧ (∀ u : ℝ → ℝ,
          (∀ θ ∈ Ioo 0 π,
            HasDerivAt u (CFT.DiracEigenId.monopoleV 0 (1 / 2) θ * u θ)
              θ) →
          ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
            u θ = c * CFT.DiracEigenId.monopoleU 0 (1 / 2) θ)
      ∧ ¬ CFT.ReducedDiracZeroMode.monopoleL2 0 (-(1 / 2)) := by
  refine ⟨fun θ hθ => ?_, ?_, ?_,
    (CFT.ReducedDiracZeroMode.monopole_branch_classification
      0 (1 / 2)).1, ?_⟩
  · exact CFT.AlphaCompleteD.zero_mode 0 (1 / 2) θ hθ.1 hθ.2
  · exact (CFT.ReducedDiracZeroMode.monopoleU_pos
      (by positivity : (0 : ℝ) < π / 2)
      (by linarith [Real.pi_pos] : π / 2 < π)).ne'
  · rw [CFT.ReducedDiracZeroMode.monopoleL2_iff]
    norm_num
  · rw [CFT.ReducedDiracZeroMode.monopoleL2_iff]
    norm_num

/-- 種類：定理（還元された模型の指数は `1`）。
    強さ：二つの分岐の `L²` ラベルの個数の差としての主張。
    仮定：なし。
    結論：`q = 1/2` では指数は `1 − 0 = 1` であり、
    `q = -1/2` では `-1` である。 -/
theorem reducedMonopoleIndex_half_charge :
    reducedMonopoleIndex (1 / 2) = 1
      ∧ reducedMonopoleIndex (-(1 / 2)) = -1 := by
  constructor
  · unfold reducedMonopoleIndex
    rw [monopole_half_charge_labels,
      monopole_half_charge_opposite_labels_empty]
    simp
  · unfold reducedMonopoleIndex
    rw [neg_neg, monopole_neg_half_charge_labels.1,
      monopole_neg_half_charge_labels.2]
    simp

/-- 首では `W = 0` であることから、2 次元 Dirac 場の質量
    `m = W / r` は恒等的に消える。 -/
theorem neck_mass_eq_zero (r : ℝ → ℝ) :
    CFT.ReducedDiracZeroMode.sphericalMass 0 r = 0 := by
  funext χ
  simp [CFT.ReducedDiracZeroMode.sphericalMass]

/-- 種類：組立て定理（首の上のゼロモードと指数）。
    強さ：還元された一階方程式と整数ラベルの列挙の範囲での
    主張。球面上の Dirac 作用素からの縮約、分岐と
    カイラリティの同定、還元された模型の指数と Fredholm
    指数の同定は、ラベルの列挙と分岐の形として型の側に置く。
    仮定：首で `W = 0` であることと、等スピン成分への電荷
    `q = 1/2` の割り当てを、仮定として型に明示する。
    結論：質量 `m = W / r` は消えて質量のない 2 次元
    フェルミオンが残り、最低の準位は `j = q − 1/2 = 0`、
    縮退度は `2q = 1` であり、一方の分岐の `L²` ラベルは
    `m = 0` の一つだけ、他方の分岐にはなく、指数は
    `1 − 0 = 1` である。ゼロモードは厳密解の定数倍に限る。 -/
theorem xv22_neck_monopole_zero_mode_index (W r : ℝ → ℝ)
    (hW : W = 0) (q : ℝ) (hq : q = 1 / 2) :
    CFT.ReducedDiracZeroMode.sphericalMass W r = 0
      ∧ q - 1 / 2 = 0
      ∧ 2 * q = 1
      ∧ {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (k : ℝ) q} = {0}
      ∧ {k : ℤ | CFT.ReducedDiracZeroMode.monopoleL2 (-(k : ℝ)) (-q)}
          = ∅
      ∧ reducedMonopoleIndex q = 1
      ∧ (∀ θ ∈ Ioo 0 π,
          HasDerivAt (CFT.DiracEigenId.monopoleU 0 q)
            (CFT.DiracEigenId.monopoleV 0 q θ
              * CFT.DiracEigenId.monopoleU 0 q θ) θ)
      ∧ CFT.ReducedDiracZeroMode.monopoleL2 0 q
      ∧ (∀ u : ℝ → ℝ,
          (∀ θ ∈ Ioo 0 π,
            HasDerivAt u (CFT.DiracEigenId.monopoleV 0 q θ * u θ) θ) →
          ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
            u θ = c * CFT.DiracEigenId.monopoleU 0 q θ)
      ∧ ¬ CFT.ReducedDiracZeroMode.monopoleL2 0 (-q) := by
  subst hW
  subst hq
  obtain ⟨hderiv, -, hL2, hclass, hopp⟩ := monopole_half_charge_zero_mode
  exact ⟨neck_mass_eq_zero r,
    CFT.FER.fer_monopole_index.1,
    CFT.FER.fer_monopole_index.2,
    monopole_half_charge_labels,
    monopole_half_charge_opposite_labels_empty,
    reducedMonopoleIndex_half_charge.1,
    hderiv, hL2, hclass, hopp⟩

end CFT.OddIndexMonopole
