/-
  解析的極限への格上げに共通する補題

  有限個のモードで閉じる代数的な恒等式と、無限和・稠密部分空間からの
  拡張といった極限の段は、別の主張である。後者では、どの位相で収束を
  測るか（作用素ノルム位相か、強作用素位相か、各点収束か）が主張の一部
  であり、位相の選択そのものは定義であって、有限モードの計算からは
  従わない。本ファイルはその極限の段で繰り返し使う道具を集める：

  * 稠密部分空間上での一致から連続線形写像の一致
  * 一様な作用素ノルム評価と稠密部分空間上の各点収束から、全体での
    各点収束（強収束）への格上げ（ε/3 論法）
  * 連続線形写像と無限和の交換、作用素の無限和の各点評価とノルム評価
  * 可和列の尾部の消滅と定量評価
  * 無限和と微分（変分）の交換
  * 稠密部分空間上の Lipschitz 写像の全体への一意な拡張

  いずれも、有限部分和・有限モードでの恒等式に、明示した一様評価ないし
  可和性仮定を組み合わせて初めて得られる主張として述べる。
-/
import Mathlib

open Filter Topology

namespace CFT.AnalysisUpgrade

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-! ### 稠密部分空間上での一致 -/

/-- 稠密部分空間上で一致する連続線形写像は全体で一致する。
連続写像が稠密集合上で一致すれば一致すること（`Continuous.ext_on`）の
連続線形写像版である。 -/
theorem clm_ext_of_dense {D : Submodule 𝕜 E} (hD : Dense (D : Set E))
    {S T : E →L[𝕜] F} (h : ∀ x ∈ D, S x = T x) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  have hfun : (S : E → F) = (T : E → F) :=
    Continuous.ext_on hD S.continuous T.continuous (fun y hy => h y hy)
  exact congrFun hfun x

/-! ### 強収束への格上げ -/

/-- 一様評価 `‖T n‖ ≤ M` と稠密部分空間上の各点収束から、極限作用素も
同じ評価 `‖Tlim x‖ ≤ M * ‖x‖` をすべての `x` でみたす。
稠密部分空間上ではノルムの連続性から、全体へは閉条件の稠密性による
延長（`Dense.induction`）から従う。 -/
theorem norm_limit_apply_le {D : Submodule 𝕜 E} (hD : Dense (D : Set E))
    {T : ℕ → E →L[𝕜] F} {Tlim : E →L[𝕜] F} {M : ℝ}
    (hM : ∀ n, ‖T n‖ ≤ M)
    (hconv : ∀ x ∈ D, Tendsto (fun n => T n x) atTop (𝓝 (Tlim x)))
    (x : E) : ‖Tlim x‖ ≤ M * ‖x‖ := by
  refine Dense.induction hD ?_ ?_ x
  · intro d hd
    have hlim : Tendsto (fun n => ‖T n d‖) atTop (𝓝 ‖Tlim d‖) :=
      (hconv d hd).norm
    refine le_of_tendsto' hlim (fun n => ?_)
    calc ‖T n d‖ ≤ ‖T n‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖d‖ := mul_le_mul_of_nonneg_right (hM n) (norm_nonneg d)
  · exact isClosed_le (continuous_norm.comp Tlim.continuous)
      (continuous_const.mul continuous_norm)

/-- 近似点 `d` を経由する三項評価。`x` での差は、近似誤差 `‖x - d‖` に
作用素ノルムの和を掛けたものと、`d` での差で抑えられる。
強収束の ε/3 論法の定量的な核である。 -/
theorem norm_sub_apply_le_of_approx {S T : E →L[𝕜] F} (x d : E) :
    ‖T x - S x‖ ≤ (‖T‖ + ‖S‖) * ‖x - d‖ + ‖T d - S d‖ := by
  have heq : T x - S x = T (x - d) + (T d - S d) + S (d - x) := by
    rw [map_sub, map_sub]
    abel
  have h1 : ‖T (x - d)‖ ≤ ‖T‖ * ‖x - d‖ := ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖S (d - x)‖ ≤ ‖S‖ * ‖x - d‖ := by
    have h := ContinuousLinearMap.le_opNorm S (d - x)
    rwa [norm_sub_rev] at h
  calc ‖T x - S x‖ = ‖T (x - d) + (T d - S d) + S (d - x)‖ := congrArg norm heq
    _ ≤ ‖T (x - d)‖ + ‖T d - S d‖ + ‖S (d - x)‖ :=
        le_trans (norm_add_le _ _) (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ‖T‖ * ‖x - d‖ + ‖T d - S d‖ + ‖S‖ * ‖x - d‖ := by linarith [h1, h2]
    _ = (‖T‖ + ‖S‖) * ‖x - d‖ + ‖T d - S d‖ := by ring

/-- 強収束判定：一様評価 `‖T n‖ ≤ M` のもとで、稠密部分空間上の各点
収束は全体での各点収束に格上げされる。証明は ε/3 論法であり、
近似点での収束と三項評価 `norm_sub_apply_le_of_approx` を組み合わせる。
極限作用素のノルム評価は `norm_limit_apply_le` から得る。 -/
theorem tendsto_apply_of_dense {D : Submodule 𝕜 E} (hD : Dense (D : Set E))
    {T : ℕ → E →L[𝕜] F} {Tlim : E →L[𝕜] F} {M : ℝ}
    (hM : ∀ n, ‖T n‖ ≤ M)
    (hconv : ∀ x ∈ D, Tendsto (fun n => T n x) atTop (𝓝 (Tlim x)))
    (x : E) : Tendsto (fun n => T n x) atTop (𝓝 (Tlim x)) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hTlim : ‖Tlim‖ ≤ M :=
    ContinuousLinearMap.opNorm_le_bound Tlim hM0
      (fun y => norm_limit_apply_le hD hM hconv y)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (6 * (M + 1)) :=
    div_pos hε (mul_pos (by norm_num) (by linarith))
  obtain ⟨d, hdD, hdist⟩ := (Metric.mem_closure_iff.mp (hD x)) _ hδ
  have hd : d ∈ D := hdD
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv d hd) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hmid : ‖T n d - Tlim d‖ < ε / 3 := by
    have h := hN n hn
    rwa [dist_eq_norm] at h
  have hxd : ‖x - d‖ < ε / (6 * (M + 1)) := by
    rwa [dist_eq_norm] at hdist
  set C := ‖T n‖ + ‖Tlim‖ with hCdef
  have hC : C ≤ 2 * (M + 1) := by
    rw [hCdef]
    have h1 := hM n
    linarith [h1, hTlim]
  have hM1 : (M + 1 : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hprod : C * ‖x - d‖ < ε / 3 := by
    calc C * ‖x - d‖ ≤ (2 * (M + 1)) * ‖x - d‖ :=
          mul_le_mul_of_nonneg_right hC (norm_nonneg _)
      _ < (2 * (M + 1)) * (ε / (6 * (M + 1))) :=
          mul_lt_mul_of_pos_left hxd (by linarith)
      _ = ε / 3 := by field_simp; ring
  rw [dist_eq_norm]
  calc ‖T n x - Tlim x‖ ≤ C * ‖x - d‖ + ‖T n d - Tlim d‖ :=
        norm_sub_apply_le_of_approx x d
    _ < ε / 3 + ε / 3 := add_lt_add hprod hmid
    _ < ε := by linarith

/-! ### 連続線形写像と無限和の交換 -/

/-- 連続線形写像は可和列の無限和と交換する
（`ContinuousLinearMap.map_tsum`）。 -/
theorem map_tsum_clm {ι : Type*} {f : ι → E} (S : E →L[𝕜] F)
    (hf : Summable f) : S (∑' i, f i) = ∑' i, S (f i) :=
  S.map_tsum hf

/-- 作用素の無限和の各点評価は、各点評価の無限和に等しい。
評価写像 `ContinuousLinearMap.apply` への `map_tsum_clm` の適用である。 -/
theorem tsum_apply {T : ℕ → E →L[𝕜] F} (hT : Summable T) (x : E) :
    (∑' n, T n) x = ∑' n, T n x := by
  simpa [ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply 𝕜 F x).map_tsum hT

/-- 作用素ノルムが可和なら、無限和の作用素ノルムはノルムの無限和で
抑えられる（`norm_tsum_le_tsum_norm`）。 -/
theorem norm_tsum_clm_le {T : ℕ → E →L[𝕜] F}
    (hT : Summable fun n => ‖T n‖) : ‖∑' n, T n‖ ≤ ∑' n, ‖T n‖ :=
  norm_tsum_le_tsum_norm hT

/-! ### 可和列の尾部 -/

/-- 尾部和 `∑' k, f (k + N)` は `N → ∞` で 0 に収束する
（`tendsto_sum_nat_add`）。可和でない場合も尾部和は 0 として定義される
ため、可和性仮定は要らない。 -/
theorem tendsto_tsum_nat_add_tail {f : ℕ → F} :
    Tendsto (fun N => ∑' k, f (k + N)) atTop (𝓝 0) :=
  tendsto_sum_nat_add f

/-- 尾部の定量評価：ノルムが可和なら、尾部和のノルムはノルムの尾部和で
抑えられる。右辺自体が 0 に収束することと合わせると、尾部の小ささが
明示的な量で測れる。 -/
theorem tail_norm_le_tsum_norm {f : ℕ → F}
    (hf : Summable fun n => ‖f n‖) (N : ℕ) :
    ‖∑' k, f (k + N)‖ ≤ ∑' k, ‖f (k + N)‖ :=
  norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hf)

/-- 有限部分和と尾部和への分解（`sum_add_tsum_nat_add`）。
有限モードの部分と極限の段である尾部を分けて扱うための恒等式である。 -/
theorem sum_add_tsum_tail {f : ℕ → F} (hf : Summable f) (N : ℕ) :
    (∑ k ∈ Finset.range N, f k) + ∑' k, f (k + N) = ∑' k, f k :=
  sum_add_tsum_nat_add N hf

/-! ### 無限和と微分（変分）の交換 -/

/-- 実変数の関数列について、微分のノルムが可和な majorant で一様に
抑えられ、一点で可和なら、無限和の微分は微分の無限和に等しい
（`hasDerivAt_tsum`）。一様評価なしにはこの交換は一般に成り立たない。 -/
theorem hasDerivAt_tsum_real [CompleteSpace E] [NormedSpace ℝ E]
    {f : ℕ → ℝ → E} {f' : ℕ → ℝ → E} {u : ℕ → ℝ}
    (hu : Summable u)
    (hf : ∀ n t, HasDerivAt (f n) (f' n t) t)
    (hf' : ∀ n t, ‖f' n t‖ ≤ u n)
    (hf0 : Summable fun n => f n 0) (t : ℝ) :
    HasDerivAt (fun s => ∑' n, f n s) (∑' n, f' n t) t :=
  hasDerivAt_tsum hu hf hf' hf0 t

/-- 作用素ノルム可和な連続線形写像列について、各点和の Fréchet 微分は
作用素の無限和そのものである（`hasFDerivAt_tsum` の特殊化）。
線形写像の微分は自分自身であり、原点での値はすべて 0 であることを使う。 -/
theorem hasFDerivAt_tsum_clm [IsRCLikeNormedField 𝕜] [CompleteSpace F]
    {T : ℕ → E →L[𝕜] F} (hT : Summable fun n => ‖T n‖) (x : E) :
    HasFDerivAt (fun y => ∑' n, T n y) (∑' n, T n) x := by
  refine hasFDerivAt_tsum (u := fun n => ‖T n‖) (f := fun n y => T n y)
    (f' := fun n _ => T n) (x₀ := (0 : E)) hT
    (fun n y => (T n).hasFDerivAt) (fun n _ => le_refl ‖T n‖) ?_ x
  simpa using (summable_zero : Summable fun _ : ℕ => (0 : F))

/-! ### 稠密部分空間からの Lipschitz 拡張 -/

/-- 稠密部分空間上で定義された Lipschitz 写像は、完備な値域への
Lipschitz 拡張を一意にもつ。拡張は一様連続写像の稠密拡張
（`IsDenseInducing.extend`、`uniformContinuous_uniformly_extend`）で与え、
Lipschitz 定数が保たれることは、距離の不等式が閉条件であることと
稠密性（`Dense.induction` を対に適用）から従う。一意性は稠密集合上の
一致と連続性から従う。 -/
theorem existsUnique_lipschitz_extension [CompleteSpace F]
    {D : Submodule 𝕜 E} (hD : Dense (D : Set E))
    {K : NNReal} {f : D → F} (hf : LipschitzWith K f) :
    ∃! g : E → F, LipschitzWith K g ∧ ∀ x : D, g x = f x := by
  have hdense : DenseRange (Subtype.val : D → E) := by
    rw [denseRange_subtype_val]
    exact hD
  have hui : IsUniformInducing (Subtype.val : D → E) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have huc : UniformContinuous f := hf.uniformContinuous
  set g := IsDenseInducing.extend (hui.isDenseInducing hdense) f with hgdef
  have hg_uc : UniformContinuous g :=
    uniformContinuous_uniformly_extend hui hdense huc
  have hg_ext : ∀ x : D, g x = f x :=
    fun x => uniformly_extend_of_ind hui hdense huc x
  have key : ∀ p : E × E, dist (g p.1) (g p.2) ≤ (K : ℝ) * dist p.1 p.2 := by
    intro p
    refine Dense.induction (hD.prod hD) ?_ ?_ p
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      show dist (g a) (g b) ≤ (K : ℝ) * dist a b
      have hga : g a = f ⟨a, ha⟩ := hg_ext ⟨a, ha⟩
      have hgb : g b = f ⟨b, hb⟩ := hg_ext ⟨b, hb⟩
      rw [hga, hgb]
      exact hf.dist_le_mul ⟨a, ha⟩ ⟨b, hb⟩
    · exact isClosed_le
        ((hg_uc.continuous.comp continuous_fst).dist
          (hg_uc.continuous.comp continuous_snd))
        (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hg_lip : LipschitzWith K g :=
    LipschitzWith.of_dist_le_mul (fun x y => key (x, y))
  refine ⟨g, ⟨hg_lip, hg_ext⟩, ?_⟩
  rintro g' ⟨hg'_lip, hg'_ext⟩
  exact (uniformly_extend_unique hui hdense hg'_ext
    hg'_lip.continuous).symm

end CFT.AnalysisUpgrade
