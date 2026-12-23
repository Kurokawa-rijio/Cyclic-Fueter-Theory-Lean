import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import CFT.Foundations.WaveEnergyEstimate
import Mathlib.Tactic

/-!
# 常微分方程式の存在・一意性・連続依存性

Banach 空間 `E` に値をもつ常微分方程式 `x' = v t x` に対する
Picard–Lindelöf 理論の、使いやすい形への組み立てを与える。

* `IsSolutionOn`: 閉区間上の解（区間内微分による定式化）。連続性と
  内部での通常の微分、区間の縮小が従う。
* 局所存在: `v` が初期値のまわりの閉球上で `x` について一様に
  リプシッツ、時間について連続、有界であれば、初期時刻のまわりの
  小さい区間上に解がある (`exists_local_solution`)。時間に依存しない
  `C¹` 級ベクトル場の場合 (`exists_local_solution_autonomous_contDiffAt`)。
* 有限区間上の存在: `v` が大域的にリプシッツかつ有界（切り落としを
  施した系など）であれば、任意の有限区間上に解がある
  (`exists_solution_Icc_of_globally_lipschitz_bounded`)。
* 一意性と連続依存性: リプシッツな領域の中にとどまる 2 解の距離は
  指数関数的にしか増えない (`dist_le_of_isSolutionOn`)。初期値が
  一致すれば解は一致する (`isSolutionOn_unique_right`,
  `isSolutionOn_unique_of_mem`)。
* 継続原理: 隣り合う区間上の解はつなげる (`IsSolutionOn.union`)。
  したがって解は、局所存在が与えるステップの分だけ延長でき
  (`IsSolutionOn.exists_extension`)、一様なステップ幅の局所存在が
  あれば有限個のステップで任意の長さの区間上に解が得られる
  (`exists_isSolutionOn_Icc_add_nat_mul`)。
* 線形系: アフィン写像のリプシッツ性、連続な強制項をもつ線形系
  `x' = A x + b t` の局所存在 (`exists_local_solution_linear`)、
  スカラー線形方程式 `x' = a t x + b t` の積分因子による明示解と
  大域存在・連続依存性 (`linearSolution`,
  `dist_le_of_linear_scalar_solutions`)。
* 2 階方程式 `x'' = F t x x'` は 1 階系への帰着により局所解をもつ
  (`exists_local_solution_secondOrder`)。
* 1 次元波動方程式の古典解については、エネルギー評価から得られる
  一意性と初期データへの連続依存性を一つの主張にまとめる
  (`wave_uniqueness_and_continuous_dependence`)。
-/

open Set Metric Filter

namespace CFT.OdeWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 区間上の解 -/

/-- 閉区間 `[a, b]` 上の解: 各点で区間内微分が `v t (f t)` に等しい。 -/
def IsSolutionOn (v : ℝ → E → E) (f : ℝ → E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt f (v t (f t)) (Icc a b) t

/-- 区間上の解は区間上で連続である。 -/
theorem IsSolutionOn.continuousOn {v : ℝ → E → E} {f : ℝ → E} {a b : ℝ}
    (hf : IsSolutionOn v f a b) : ContinuousOn f (Icc a b) :=
  fun t ht => (hf t ht).continuousWithinAt

/-- 区間上の解は内部の点で通常の意味で微分でき、微分は `v t (f t)` である。 -/
theorem IsSolutionOn.hasDerivAt_of_mem_Ioo {v : ℝ → E → E} {f : ℝ → E} {a b : ℝ}
    (hf : IsSolutionOn v f a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt f (v t (f t)) t :=
  (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- 区間上の解は小さい区間上でも解である。 -/
theorem IsSolutionOn.mono {v : ℝ → E → E} {f : ℝ → E} {a b c d : ℝ}
    (hf : IsSolutionOn v f a b) (hsub : Icc c d ⊆ Icc a b) :
    IsSolutionOn v f c d :=
  fun t ht => (hf t (hsub ht)).mono hsub

/-! ## Picard–Lindelöf による存在 -/

/-- Picard–Lindelöf の仮定 `IsPicardLindelof` のもとで、区間上の解がある。 -/
theorem exists_solution_Icc_of_isPicardLindelof [CompleteSpace E]
    {v : ℝ → E → E} {tMin t₀ tMax : ℝ} {x₀ : E} {L : NNReal} {R C : ℝ}
    (hpl : IsPicardLindelof v tMin t₀ tMax x₀ L R C) :
    ∃ f : ℝ → E, f t₀ = x₀ ∧ IsSolutionOn v f tMin tMax := by
  obtain ⟨f, hf₀, hf⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x₀
  exact ⟨f, hf₀, hf⟩

/-- 局所存在: ベクトル場 `v` が初期値 `x₀` のまわりの閉球上で
    `x` について一様にリプシッツ、時間について連続、有界であれば、
    初期時刻 `t₀` のまわりの小さい区間上に、初期値 `x₀` をもつ解がある。
    区間の半幅は `min 1 (R / (C + 1))`（`C` は `v` の bound）以上に取れる。 -/
theorem exists_local_solution [CompleteSpace E]
    {v : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {L : NNReal} {R : ℝ} (hR : 0 < R)
    (hlip : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      LipschitzOnWith L (v t) (closedBall x₀ R))
    (hcont : ∀ x ∈ closedBall x₀ R,
      ContinuousOn (fun t => v t x) (Icc (t₀ - 1) (t₀ + 1)))
    (hbound : ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      ∀ x ∈ closedBall x₀ R, ‖v t x‖ ≤ C) :
    ∃ ε > 0, ∃ f : ℝ → E, f t₀ = x₀ ∧ IsSolutionOn v f (t₀ - ε) (t₀ + ε) := by
  obtain ⟨C, hC⟩ := hbound
  have hCnn : 0 ≤ C :=
    le_trans (norm_nonneg _)
      (hC t₀ ⟨by linarith, by linarith⟩ x₀ (mem_closedBall_self hR.le))
  set ε := min 1 (R / (C + 1)) with hεdef
  have hεpos : 0 < ε := lt_min one_pos (div_pos hR (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεR : ε ≤ R / (C + 1) := min_le_right _ _
  have hCR : C * (R / (C + 1)) ≤ R := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < C + 1)]
    nlinarith [hR.le, hCnn]
  have hsub : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - 1) (t₀ + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hpl : IsPicardLindelof v (t₀ - ε) t₀ (t₀ + ε) x₀ L R C := {
    ht₀ := ⟨by linarith, by linarith⟩
    hR := hR.le
    lipschitz := fun t ht => hlip t (hsub ht)
    cont := fun x hx => (hcont x hx).mono hsub
    norm_le := fun t ht x hx => hC t (hsub ht) x hx
    C_mul_le_R := by
      have hmax : max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) = ε := by
        have h1 : t₀ + ε - t₀ = ε := by ring
        have h2 : t₀ - (t₀ - ε) = ε := by ring
        rw [h1, h2, max_self]
      rw [hmax]
      exact le_trans (mul_le_mul_of_nonneg_left hεR hCnn) hCR }
  obtain ⟨f, hf₀, hf⟩ := exists_solution_Icc_of_isPicardLindelof hpl
  exact ⟨ε, hεpos, f, hf₀, hf⟩

/-- 時間に依存しない `C¹` 級ベクトル場に対する局所存在:
    初期時刻のまわりの開区間上で通常の意味で微分できる解がある。 -/
theorem exists_local_solution_autonomous_contDiffAt [CompleteSpace E]
    {v : E → E} {t₀ : ℝ} {x₀ : E} (hv : ContDiffAt ℝ 1 v x₀) :
    ∃ f : ℝ → E, f t₀ = x₀ ∧
      ∃ ε > 0, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt f (v (f t)) t :=
  exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt t₀ hv

/-- 大域的にリプシッツかつ有界なベクトル場（切り落としを施した系など）は、
    任意の有限区間上に解をもつ。区間が長い分だけ Picard–Lindelöf の
    閉球の半径を大きく取る。 -/
theorem exists_solution_Icc_of_globally_lipschitz_bounded [CompleteSpace E]
    {v : ℝ → E → E} {K : NNReal} {a b : ℝ} (hab : a ≤ b) (x₀ : E)
    (hlip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x)
    (hbound : ∃ C, ∀ t x, ‖v t x‖ ≤ C) :
    ∃ f : ℝ → E, f a = x₀ ∧ IsSolutionOn v f a b := by
  obtain ⟨C, hC⟩ := hbound
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC a x₀)
  have hpl : IsPicardLindelof v a a b x₀ K (C * (b - a) + 1) C := {
    ht₀ := ⟨le_rfl, hab⟩
    hR := by nlinarith [mul_nonneg hCnn (sub_nonneg.mpr hab)]
    lipschitz := fun t _ => (hlip t).lipschitzOnWith
    cont := fun x _ => (hcont x).continuousOn
    norm_le := fun t _ x _ => hC t x
    C_mul_le_R := by
      have hmax : max (b - a) (a - a) = b - a := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
      rw [hmax]
      linarith }
  exact exists_solution_Icc_of_isPicardLindelof hpl

/-! ## 一意性と連続依存性 -/

/-- 連続依存性: リプシッツ定数 `K` の領域 `s t` の中にとどまる 2 解の
    距離は、初期距離の `exp (K (t - a))` 倍以下である。 -/
theorem dist_le_of_isSolutionOn {v : ℝ → E → E} {K : NNReal} {s : ℝ → Set E}
    {a b : ℝ} {f g : ℝ → E}
    (hv : ∀ t ∈ Ico a b, LipschitzOnWith K (v t) (s t))
    (hf : IsSolutionOn v f a b) (hg : IsSolutionOn v g a b)
    (hfs : ∀ t ∈ Ico a b, f t ∈ s t) (hgs : ∀ t ∈ Ico a b, g t ∈ s t)
    {δ : ℝ} (ha : dist (f a) (g a) ≤ δ) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ δ * Real.exp ((K : ℝ) * (t - a)) :=
  dist_le_of_trajectories_ODE_of_mem hv hf.continuousOn
    (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    hfs hg.continuousOn
    (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    hgs ha

/-- 一意性（左端の初期値）: リプシッツな領域の中にとどまり、
    左端で一致する 2 解は区間全体で一致する。 -/
theorem isSolutionOn_unique_right {v : ℝ → E → E} {K : NNReal} {s : ℝ → Set E}
    {a b : ℝ} {f g : ℝ → E}
    (hv : ∀ t ∈ Ico a b, LipschitzOnWith K (v t) (s t))
    (hf : IsSolutionOn v f a b) (hg : IsSolutionOn v g a b)
    (hfs : ∀ t ∈ Ico a b, f t ∈ s t) (hgs : ∀ t ∈ Ico a b, g t ∈ s t)
    (ha : f a = g a) :
    EqOn f g (Icc a b) := by
  intro t ht
  have h := dist_le_of_isSolutionOn hv hf hg hfs hgs
    (δ := 0) (by rw [ha, dist_self]) t ht
  exact dist_le_zero.mp (by simpa using h)

/-- 一意性（内部の初期値）: リプシッツな領域の中にとどまり、
    内部の時刻で一致する 2 解は区間全体で一致する。 -/
theorem isSolutionOn_unique_of_mem {v : ℝ → E → E} {K : NNReal} {s : ℝ → Set E}
    {a b t₀ : ℝ} {f g : ℝ → E}
    (hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (s t))
    (ht : t₀ ∈ Ioo a b)
    (hf : IsSolutionOn v f a b) (hg : IsSolutionOn v g a b)
    (hfs : ∀ t ∈ Ioo a b, f t ∈ s t) (hgs : ∀ t ∈ Ioo a b, g t ∈ s t)
    (heq : f t₀ = g t₀) :
    EqOn f g (Icc a b) :=
  ODE_solution_unique_of_mem_Icc hv ht hf.continuousOn
    (fun t ht => hf.hasDerivAt_of_mem_Ioo ht) hfs hg.continuousOn
    (fun t ht => hg.hasDerivAt_of_mem_Ioo ht) hgs heq

/-! ## 解の接続と継続原理 -/

/-- 隣り合う区間上の解の接続: `[a, c]` 上の解 `f` と `[c, b]` 上の解 `g` が
    接合点 `c` で一致すれば、つないだ関数は `[a, b]` 上の解である。 -/
theorem IsSolutionOn.union {v : ℝ → E → E} {f g : ℝ → E} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IsSolutionOn v f a c) (hg : IsSolutionOn v g c b)
    (hfg : f c = g c) :
    ∃ h : ℝ → E, EqOn h f (Icc a c) ∧ EqOn h g (Icc c b)
      ∧ IsSolutionOn v h a b := by
  refine ⟨fun t => if t ≤ c then f t else g t, ?_, ?_, ?_⟩
  · intro t ht
    exact if_pos ht.2
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · show (if c ≤ c then f c else g c) = g c
      rw [if_pos le_rfl]
      exact hfg
    · exact if_neg (not_le.mpr hlt)
  · intro t ht
    set h : ℝ → E := fun t => if t ≤ c then f t else g t with hhdef
    have hEqF : EqOn h f (Icc a c) := fun s hs => if_pos hs.2
    have hEqG : EqOn h g (Icc c b) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · show (if c ≤ c then f c else g c) = g c
        rw [if_pos le_rfl]
        exact hfg
      · exact if_neg (not_le.mpr hlt)
    have hleft : HasDerivWithinAt h (v t (h t)) (Icc a c) t := by
      rcases le_or_lt t c with htc | htc
      · rw [hEqF ⟨ht.1, htc⟩]
        exact (hf t ⟨ht.1, htc⟩).congr_of_mem
          (fun s hs => hEqF hs) ⟨ht.1, htc⟩
      · exact hasFDerivWithinAt_of_nmem_closure (by
          rw [isClosed_Icc.closure_eq]
          intro hmem
          linarith [hmem.2])
    have hright : HasDerivWithinAt h (v t (h t)) (Icc c b) t := by
      rcases le_or_lt c t with htc | htc
      · rw [hEqG ⟨htc, ht.2⟩]
        exact (hg t ⟨htc, ht.2⟩).congr_of_mem
          (fun s hs => hEqG hs) ⟨htc, ht.2⟩
      · exact hasFDerivWithinAt_of_nmem_closure (by
          rw [isClosed_Icc.closure_eq]
          intro hmem
          linarith [hmem.1])
    have hunion := hleft.union hright
    rwa [Icc_union_Icc_eq_Icc hac hcb] at hunion

/-- 継続原理: 区間 `[a, c]` 上の解は、終端の値から出発する局所解が
    存在する分だけ先へ延長でき、元の区間上では元の解に一致する。 -/
theorem IsSolutionOn.exists_extension {v : ℝ → E → E} {f : ℝ → E}
    {a c hstep : ℝ} (hac : a ≤ c) (hh : 0 ≤ hstep)
    (hf : IsSolutionOn v f a c)
    (hloc : ∃ g : ℝ → E, g c = f c ∧ IsSolutionOn v g c (c + hstep)) :
    ∃ h : ℝ → E, EqOn h f (Icc a c) ∧ IsSolutionOn v h a (c + hstep) := by
  obtain ⟨g, hg0, hg⟩ := hloc
  obtain ⟨h, hEqF, -, hsol⟩ :=
    hf.union hac (by linarith) hg hg0.symm
  exact ⟨h, hEqF, hsol⟩

/-- 一様なステップ幅の局所存在があれば、有限個のステップで
    任意の長さの区間上に解が得られる。解が先験的に有界な領域の
    中にとどまることが分かっている場合に、その領域の上での
    一様なステップ幅と組み合わせて使う。 -/
theorem exists_isSolutionOn_Icc_add_nat_mul {v : ℝ → E → E}
    {a : ℝ} {x₀ : E} {hstep : ℝ} (hh : 0 ≤ hstep)
    (hloc : ∀ t₀ x₀, ∃ f : ℝ → E, f t₀ = x₀
      ∧ IsSolutionOn v f t₀ (t₀ + hstep))
    (n : ℕ) :
    ∃ f : ℝ → E, f a = x₀ ∧ IsSolutionOn v f a (a + n * hstep) := by
  induction n with
  | zero =>
    obtain ⟨f, hf₀, hf⟩ := hloc a x₀
    refine ⟨f, hf₀, ?_⟩
    have hsub : Icc a (a + (0 : ℕ) * hstep) ⊆ Icc a (a + hstep) := by
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact Icc_subset_Icc le_rfl (by linarith)
    exact hf.mono hsub
  | succ n ih =>
    obtain ⟨f, hf₀, hf⟩ := ih
    obtain ⟨g, hg0, hg⟩ := hloc (a + n * hstep) (f (a + n * hstep))
    have hnn : 0 ≤ (n : ℝ) * hstep :=
      mul_nonneg (Nat.cast_nonneg n) hh
    obtain ⟨h, hEqF, -, hsol⟩ := hf.union (by linarith) (by linarith) hg hg0.symm
    refine ⟨h, ?_, ?_⟩
    · have ha_mem : a ∈ Icc a (a + n * hstep) := ⟨le_rfl, by linarith⟩
      rw [hEqF ha_mem]
      exact hf₀
    · have hend : a + ((n + 1 : ℕ) : ℝ) * hstep
          = (a + n * hstep) + hstep := by
        push_cast
        ring
      rw [hend]
      exact hsol

/-! ## 線形系 -/

/-- アフィン写像 `x ↦ A x + b` は作用素ノルムを定数としてリプシッツである。 -/
theorem lipschitzWith_affine {A : E →L[ℝ] E} {b : E} :
    LipschitzWith ⟨‖A‖, norm_nonneg A⟩ (fun x => A x + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : A x + b - (A y + b) = A (x - y) := by
    rw [map_sub]
    abel
  rw [hsub]
  simpa using A.le_opNorm (x - y)

/-- スカラーのアフィン写像 `y ↦ a y + b` は `|a|` を定数として
    リプシッツである。 -/
theorem lipschitzWith_affine_real {a b : ℝ} :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun y => a * y + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hsub : a * x + b - (a * y + b) = a * (x - y) := by ring
  rw [hsub, abs_mul]
  exact le_rfl

/-- 連続な強制項をもつ線形系 `x' = A x + b t` の局所存在。 -/
theorem exists_local_solution_linear [CompleteSpace E]
    {A : E →L[ℝ] E} {b : ℝ → E} (hb : Continuous b) (t₀ : ℝ) (x₀ : E) :
    ∃ ε > 0, ∃ f : ℝ → E, f t₀ = x₀
      ∧ IsSolutionOn (fun t x => A x + b t) f (t₀ - ε) (t₀ + ε) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuousOn
  refine exists_local_solution (v := fun t x => A x + b t) (t₀ := t₀)
    (x₀ := x₀) (L := ⟨‖A‖, norm_nonneg A⟩) (R := 1) one_pos
    (fun t _ => lipschitzWith_affine.lipschitzOnWith)
    (fun x _ => continuousOn_const.add hb.continuousOn)
    ⟨‖A‖ * (‖x₀‖ + 1) + M, fun t ht x hx => ?_⟩
  have hx' : ‖x - x₀‖ ≤ 1 := by
    have hx1 : dist x x₀ ≤ 1 := hx
    rwa [dist_eq_norm] at hx1
  have hxn : ‖x‖ ≤ ‖x₀‖ + 1 := by
    calc ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
          simpa using norm_add_le x₀ (x - x₀)
      _ ≤ ‖x₀‖ + 1 := add_le_add_left hx' _
  calc ‖A x + b t‖ ≤ ‖A x‖ + ‖b t‖ := norm_add_le _ _
    _ ≤ ‖A‖ * (‖x₀‖ + 1) + M :=
        add_le_add
          (le_trans (A.le_opNorm x)
            (mul_le_mul_of_nonneg_left hxn (norm_nonneg A)))
          (hM t ht)

/-- スカラー線形方程式 `x' = a t x + b t` の積分因子による明示解。 -/
noncomputable def linearSolution (a b : ℝ → ℝ) (t₀ x₀ t : ℝ) : ℝ :=
  Real.exp (∫ s in t₀..t, a s)
    * (x₀ + ∫ s in t₀..t, Real.exp (-∫ u in t₀..s, a u) * b s)

/-- 明示解は初期値をとる。 -/
theorem linearSolution_initial (a b : ℝ → ℝ) (t₀ x₀ : ℝ) :
    linearSolution a b t₀ x₀ t₀ = x₀ := by
  simp [linearSolution]

/-- 明示解は方程式をみたす。 -/
theorem hasDerivAt_linearSolution {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (t₀ x₀ t : ℝ) :
    HasDerivAt (linearSolution a b t₀ x₀)
      (a t * linearSolution a b t₀ x₀ t + b t) t := by
  set A : ℝ → ℝ := fun t => ∫ s in t₀..t, a s with hAdef
  have hA : ∀ t, HasDerivAt A (a t) t :=
    fun t => (ha.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hAcont : Continuous A :=
    continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hI : Continuous fun s => Real.exp (-A s) * b s :=
    (Real.continuous_exp.comp (continuous_neg.comp hAcont)).mul hb
  have hG : HasDerivAt
      (fun t => x₀ + ∫ s in t₀..t, Real.exp (-A s) * b s)
      (Real.exp (-A t) * b t) t :=
    ((hI.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add x₀
  have hE : HasDerivAt (fun t => Real.exp (A t)) (Real.exp (A t) * a t) t := by
    have hcomp := (Real.hasDerivAt_exp (A t)).comp t (hA t)
    simpa [Function.comp_def] using hcomp
  have hexp : Real.exp (A t) * Real.exp (-A t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul := hE.mul hG
  have key := hmul.congr_deriv (show
      (Real.exp (A t) * a t)
          * (x₀ + ∫ s in t₀..t, Real.exp (-A s) * b s)
        + Real.exp (A t) * (Real.exp (-A t) * b t)
      = a t * (Real.exp (A t)
          * (x₀ + ∫ s in t₀..t, Real.exp (-A s) * b s)) + b t from by
    linear_combination b t * hexp)
  exact key

/-- スカラー線形方程式の大域存在: 係数が連続であれば、
    すべての時刻で定義された解がある。 -/
theorem exists_solution_linear_scalar {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (t₀ x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (a t * x t + b t) t :=
  ⟨linearSolution a b t₀ x₀, linearSolution_initial a b t₀ x₀,
    fun t => hasDerivAt_linearSolution ha hb t₀ x₀ t⟩

/-- スカラー線形方程式の連続依存性: 2 解の距離は初期距離の
    指数関数倍以下である。とくに初期値が一致すれば解は一致する。 -/
theorem dist_le_of_linear_scalar_solutions {a b : ℝ → ℝ} {f g : ℝ → ℝ}
    (ha : Continuous a) {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ t, HasDerivAt f (a t * f t + b t) t)
    (hg : ∀ t, HasDerivAt g (a t * g t + b t) t) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc u v,
      dist (f t) (g t) ≤ dist (f u) (g u) * Real.exp (M * (t - u)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  have hMnn : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM u ⟨le_rfl, huv⟩)
  refine ⟨M, hMnn, fun t ht => ?_⟩
  have h := dist_le_of_isSolutionOn
    (v := fun t y => a t * y + b t) (K := ⟨M, hMnn⟩) (s := fun _ => univ)
    (a := u) (b := v) (f := f) (g := g) (δ := dist (f u) (g u))
    (fun t ht => (lipschitzWith_affine_real.weaken (by
      have h1 : |a t| ≤ M := by
        have h2 := hM t ⟨ht.1, ht.2.le⟩
        rwa [Real.norm_eq_abs] at h2
      exact_mod_cast h1)).lipschitzOnWith)
    (fun t _ => (hf t).hasDerivWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t _ => mem_univ _)
    (fun t _ => mem_univ _)
    le_rfl t ht
  simpa using h

/-! ## 2 階方程式の 1 階系への帰着 -/

/-- 2 階方程式 `x'' = F t x x'` の局所存在: 1 階系
    `(x, w)' = (w, F t x w)` が初期値のまわりの閉球上でリプシッツ・
    時間連続・有界であれば、初期位置と初期速度をもつ解の組がある。 -/
theorem exists_local_solution_secondOrder [CompleteSpace E]
    {F : ℝ → E → E → E} {t₀ : ℝ} {x₀ w₀ : E} {L : NNReal} {R : ℝ}
    (hR : 0 < R)
    (hlip : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      LipschitzOnWith L (fun p : E × E => (p.2, F t p.1 p.2))
        (closedBall (x₀, w₀) R))
    (hcont : ∀ p ∈ closedBall (x₀, w₀) R,
      ContinuousOn (fun t => (p.2, F t p.1 p.2)) (Icc (t₀ - 1) (t₀ + 1)))
    (hbound : ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      ∀ p ∈ closedBall (x₀, w₀) R, ‖(p.2, F t p.1 p.2)‖ ≤ C) :
    ∃ ε > 0, ∃ x w : ℝ → E, x t₀ = x₀ ∧ w t₀ = w₀ ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt x (w t) t ∧ HasDerivAt w (F t (x t) (w t)) t := by
  obtain ⟨ε, hε, p, hp₀, hp⟩ :=
    exists_local_solution (v := fun t (p : E × E) => (p.2, F t p.1 p.2))
      (t₀ := t₀) (x₀ := (x₀, w₀)) (L := L) hR hlip hcont hbound
  refine ⟨ε, hε, fun t => (p t).1, fun t => (p t).2,
    by simp [hp₀], by simp [hp₀], fun t ht => ?_⟩
  have hpderiv : HasDerivAt p ((p t).2, F t (p t).1 (p t).2) t :=
    hp.hasDerivAt_of_mem_Ioo ht
  have h1 := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hpderiv
  have h2 := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hpderiv
  constructor
  · simpa [Function.comp_def] using h1
  · simpa [Function.comp_def] using h2

/-! ## 波動方程式のエネルギー評価との組み合わせ -/

open CFT.WaveEnergyEstimate

/-- 1 次元波動方程式の古典解の一意性と初期データへの連続依存性:
    同じ係数・同じ源をもち、差の境界項が非正である 2 解について、
    初期データが一致すれば解は一致し、差のエネルギーは初期時刻の
    差のエネルギーの指数関数倍で抑えられる。 -/
theorem wave_uniqueness_and_continuous_dependence
    {a b : ℝ} {c F u v : ℝ → ℝ → ℝ}
    (hu : ClassicalSolution a b c F u) (hv : ClassicalSolution a b c F v)
    (hab : a < b)
    (hboundary : ∀ t, boundaryTerm (fun t x => u t x - v t x) a b t ≤ 0)
    (hinit_u : ∀ x ∈ Icc a b, u 0 x = v 0 x)
    (hinit_t : ∀ x ∈ Icc a b, partialT u 0 x = partialT v 0 x)
    (hinit_x : ∀ x ∈ Icc a b, partialX u 0 x = partialX v 0 x) :
    (∀ t, 0 ≤ t → ∀ x ∈ Icc a b, u t x = v t x) ∧
      ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
        energy (fun t x => u t x - v t x) a b t
          ≤ Real.exp ((C + 2) * t)
            * energy (fun t x => u t x - v t x) a b 0 :=
  ⟨uniqueness hu hv hab hboundary hinit_u hinit_t hinit_x,
    continuous_dependence_same_source hu hv hboundary⟩

end CFT.OdeWellPosedness
