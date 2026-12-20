/-
  回転不変性の導出と、拘束のグラフ性質の分解。

  座標 `(η, χ, θ, φ)` と計量
  `-dη² + dχ² + sin²χ (dθ² + sin²θ dφ²)` に対して、一般のベクトル場
  `X = A ∂_η + B ∂_χ + C ∂_θ + D ∂_φ` の分類は、`η, χ` 成分 `A, B` が
  `θ, φ` に依存しないという回転不変性を前提として、三つの生成子と
  `φ` 方向の定数の回転で尽きることが示されている。ここでは、その
  回転不変性が、球対称なアンザッツの保存と同値であることを示す。
  すなわち、`X` の作用が球対称な関数（`θ, φ` に依存しない関数）を
  球対称な関数へ移すことと、`A, B` が `θ, φ` に依存しないことは同値で
  ある。順方向は座標関数 `η, χ` への作用を見ることで得られ、逆方向は
  球対称な関数の `θ, φ` 微分が零であることによる。角成分 `C, D` への
  仮定はどちらにも要らない。したがって、アンザッツを保存する共形
  Killing ベクトル場は三つの生成子と定数の回転で尽きる。残るゲージ
  変換がアンザッツを保存しなければならない理由そのものは、ここでは
  入力として残す。

  あわせて、`φ` 方向の回転（`φ` の平行移動）との可換性だけでは
  `θ` 依存性は排除できないことを、反例で示す。`φ` 平行移動不変性は
  `φ` に依存しないことと同値であり、`θ` 方向の不変性は別の入力である。

  局所的な拘束については、拘束の解集合が関数のグラフであるという性質
  （`ConstraintDeterminesW`）を、一意性（同じ `Ω` に対する `W` は高々
  一つ）と存在（各 `Ω` に対して `W` が少なくとも一つ）に分解する。
  一意性だけからは部分的なグラフ（解がある所では `W` が `Ω` の関数で
  決まる）が得られ、一意性と存在を合わせるとグラフ性質そのものになる。
  線形の模型では、一意性は線形作用素の単射性、存在は全射性に対応する。
  実際の拘束 `N±, M` について一意性（線形の剛性）と存在（拘束を解く
  こと）を導くことは、ここでは入力として残す。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import CFT.Quantum.ConformalKillingSecondAngular

open Real

namespace CFT.ConformalKilling

/-! ### アンザッツの保存と回転不変性の同値 -/

/-- ベクトル場 `X = A ∂_η + B ∂_χ + C ∂_θ + D ∂_φ` が球対称な
アンザッツを保存すること：球対称な関数への作用が再び球対称である -/
def PreservesSphericalAnsatz (A B C D : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ η χ θ φ, f η χ θ φ = f η χ 0 0) →
    ∀ η χ θ φ, actionOn4 A B C D f η χ θ φ
      = actionOn4 A B C D f η χ 0 0

/-- アンザッツの保存から回転不変性が出る：座標関数 `η` への作用は
`A` そのものであり、座標関数 `χ` への作用は `B` そのものである。
角成分への仮定は要らない -/
theorem theta_phi_indep_of_preservesSphericalAnsatz
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hpres : PreservesSphericalAnsatz A B C D) :
    (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
      ∧ ∀ η χ θ φ, B η χ θ φ = B η χ 0 0 := by
  constructor
  · intro η χ θ φ
    have h := hpres (fun η _ _ _ => η) (fun _ _ _ _ => rfl) η χ θ φ
    simpa [actionOn4, deriv_id''] using h
  · intro η χ θ φ
    have h := hpres (fun _ χ _ _ => χ) (fun _ _ _ _ => rfl) η χ θ φ
    simpa [actionOn4, deriv_id''] using h

/-- 回転不変性からアンザッツの保存が出る：球対称な関数の `θ, φ`
微分は零であり、作用には `A, B` の値しか現れない -/
theorem preservesSphericalAnsatz_of_theta_phi_indep
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hA : ∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
    (hB : ∀ η χ θ φ, B η χ θ φ = B η χ 0 0) :
    PreservesSphericalAnsatz A B C D := by
  intro f hf η χ θ φ
  have key : ∀ θ φ, actionOn4 A B C D f η χ θ φ
      = A η χ 0 0 * deriv (fun t => f t χ 0 0) η
        + B η χ 0 0 * deriv (fun t => f η t 0 0) χ := by
    intro θ φ
    have e1 : deriv (fun t => f t χ θ φ) η = deriv (fun t => f t χ 0 0) η :=
      congrArg (fun g => deriv g η) (funext fun t => hf t χ θ φ)
    have e2 : deriv (fun t => f η t θ φ) χ = deriv (fun t => f η t 0 0) χ :=
      congrArg (fun g => deriv g χ) (funext fun t => hf η t θ φ)
    have e3 : deriv (fun t => f η χ t φ) θ = 0 :=
      deriv_theta_eq_zero_of_theta_phi_indep hf η χ θ φ
    have e4 : deriv (fun t => f η χ θ t) φ = 0 :=
      deriv_phi_eq_zero_of_theta_phi_indep hf η χ θ φ
    simp only [actionOn4]
    rw [hA η χ θ φ, hB η χ θ φ, e1, e2, e3, e4]
    ring
  rw [key θ φ, key 0 0]

/-- アンザッツの保存と、`η, χ` 成分の回転不変性は同値である -/
theorem preservesSphericalAnsatz_iff_theta_phi_indep
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ} :
    PreservesSphericalAnsatz A B C D
      ↔ (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
        ∧ ∀ η χ θ φ, B η χ θ φ = B η χ 0 0 :=
  ⟨theta_phi_indep_of_preservesSphericalAnsatz,
    fun ⟨hA, hB⟩ => preservesSphericalAnsatz_of_theta_phi_indep hA hB⟩

/-- 分類（アンザッツ保存の形）：アンザッツを保存する共形 Killing
ベクトル場は、三つの生成子の線形結合と `φ` 方向の定数の回転で尽き、
第 1 の角成分は消える -/
theorem exists_ck_and_const_D_of_preservesSphericalAnsatz
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hpres : PreservesSphericalAnsatz A B C D) :
    ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = k := by
  obtain ⟨hA, hB⟩ := theta_phi_indep_of_preservesSphericalAnsatz hpres
  exact exists_ck_and_const_D_of_theta_phi_indep h hA hB

/-- 定数の回転も一点で消えれば、アンザッツを保存する共形 Killing
ベクトル場は三つの生成子ちょうどである -/
theorem exists_ck_of_preservesSphericalAnsatz_of_D_eq_zero
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hpres : PreservesSphericalAnsatz A B C D)
    {η₀ χ₀ θ₀ φ₀ : ℝ} (hD : D η₀ χ₀ θ₀ φ₀ = 0) :
    ∃ a b c, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = 0 := by
  obtain ⟨hA, hB⟩ := theta_phi_indep_of_preservesSphericalAnsatz hpres
  exact exists_ck_of_theta_phi_indep_of_D_eq_zero h hA hB hD

/-! ### `φ` 方向の回転不変性だけでは足りない -/

/-- 成分が `φ` 方向の回転（`φ` の平行移動）で不変であること -/
def PhiShiftInvariant (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ η χ θ φ t, F η χ θ (φ + t) = F η χ θ φ

/-- `φ` 平行移動不変性は、`φ` に依存しないことと同値である -/
theorem phiShiftInvariant_iff_phi_indep {F : ℝ → ℝ → ℝ → ℝ → ℝ} :
    PhiShiftInvariant F ↔ ∀ η χ θ φ, F η χ θ φ = F η χ θ 0 := by
  constructor
  · intro hF η χ θ φ
    have h := hF η χ θ 0 φ
    simpa using h
  · intro hF η χ θ φ t
    rw [hF η χ θ (φ + t), hF η χ θ φ]

/-- `φ` 平行移動不変な成分の `φ` 微分は零である：回転の生成子
`∂_φ` との交換子の `η, χ` 成分が消える -/
theorem deriv_phi_eq_zero_of_phiShiftInvariant {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : PhiShiftInvariant F) (η χ θ φ : ℝ) :
    deriv (fun t => F η χ θ t) φ = 0 := by
  have hfun : (fun t => F η χ θ t) = fun _ => F η χ θ 0 :=
    funext fun t => by
      have h := hF η χ θ 0 t
      simpa using h
  rw [hfun]
  simp

/-- `φ` 平行移動不変性だけでは `θ` 依存性は排除できない：
`cos θ` は `φ` 平行移動で不変だが `θ` に依存する。`θ` 方向の
不変性は別の入力である -/
theorem exists_phiShiftInvariant_not_theta_phi_indep :
    ∃ F : ℝ → ℝ → ℝ → ℝ → ℝ, PhiShiftInvariant F
      ∧ ¬ ∀ η χ θ φ, F η χ θ φ = F η χ 0 0 := by
  refine ⟨fun _ _ θ _ => cos θ, fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  have hπ := h 0 0 π 0
  simp only [cos_pi, cos_zero] at hπ
  norm_num at hπ

/-! ### 拘束のグラフ性質の分解：一意性と存在 -/

/-- 拘束の部分的なグラフ性質：解がある所では `W` が `Ω` の関数で
決まる。存在は要求しない -/
def ConstraintPartialGraph
    (Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop) : Prop :=
  ∃ F : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ),
    ∀ Ω W, Constraint Ω W → W = F Ω

/-- 部分的なグラフ性質は一意性と同値である：同じ `Ω` に対する `W` が
高々一つであることだけから、解の上では `W` が `Ω` の関数になる -/
theorem constraintPartialGraph_iff_unique
    {Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop} :
    ConstraintPartialGraph Constraint
      ↔ ∀ Ω W W', Constraint Ω W → Constraint Ω W' → W = W' := by
  constructor
  · rintro ⟨F, hF⟩ Ω W W' hW hW'
    rw [hF Ω W hW, hF Ω W' hW']
  · intro huniq
    classical
    refine ⟨fun Ω => if h : ∃ W, Constraint Ω W then h.choose else 0,
      fun Ω W hW => ?_⟩
    dsimp only
    rw [dif_pos ⟨W, hW⟩]
    exact huniq Ω W _ hW (Exists.choose_spec ⟨W, hW⟩)

/-- グラフ性質は、各 `Ω` に対して `W` がちょうど一つ存在することと
同値である -/
theorem constraintDeterminesW_iff_existsUnique
    {Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop} :
    ConstraintDeterminesW Constraint
      ↔ ∀ Ω, ∃! W, Constraint Ω W := by
  constructor
  · intro h Ω
    exact existsUnique_W_of_constraintDeterminesW h Ω
  · intro h
    choose F hF1 hF2 using h
    exact ⟨F, fun Ω W => ⟨fun hW => hF2 Ω W hW,
      fun hW => by rw [hW]; exact hF1 Ω⟩⟩

/-- 一意性と存在を合わせるとグラフ性質になる。一意性は剛性の入力、
存在は拘束を解く入力であり、両者は独立である -/
theorem constraintDeterminesW_of_unique_of_exists
    {Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop}
    (huniq : ∀ Ω W W', Constraint Ω W → Constraint Ω W' → W = W')
    (hex : ∀ Ω, ∃ W, Constraint Ω W) :
    ConstraintDeterminesW Constraint := by
  rw [constraintDeterminesW_iff_existsUnique]
  intro Ω
  obtain ⟨W, hW⟩ := hex Ω
  exact ⟨W, hW, fun W' hW' => huniq Ω W' W hW' hW⟩

/-- グラフ性質からは部分的なグラフ性質が出る -/
theorem constraintPartialGraph_of_constraintDeterminesW
    {Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop}
    (h : ConstraintDeterminesW Constraint) :
    ConstraintPartialGraph Constraint := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun Ω W hW => (hF Ω W).mp hW⟩

/-- 部分的なグラフ性質は存在を含まない：解を一つももたない拘束も
部分的なグラフ性質をみたすが、グラフ性質はみたさない -/
theorem exists_partialGraph_not_determinesW :
    ∃ Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop,
      ConstraintPartialGraph Constraint
        ∧ ¬ ConstraintDeterminesW Constraint := by
  refine ⟨fun _ _ => False, ⟨fun _ => 0, fun _ _ h => h.elim⟩, ?_⟩
  intro h
  obtain ⟨W, hW, -⟩ := existsUnique_W_of_constraintDeterminesW h 0
  exact hW

/-! ### 線形の模型：一意性は単射性、存在は全射性 -/

/-- 線形の拘束 `L W = G Ω` では、`L` の単射性から部分的なグラフ
性質が出る -/
theorem constraintPartialGraph_linear_of_injective
    {L G : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)} (hL : Function.Injective L) :
    ConstraintPartialGraph (fun Ω W => L W = G Ω) := by
  rw [constraintPartialGraph_iff_unique]
  intro Ω W W' hW hW'
  exact hL (hW.trans hW'.symm)

/-- 線形の拘束 `L W = G Ω` では、`L` の全単射性からグラフ性質が
出る：単射性が一意性を、全射性が存在を与える -/
theorem constraintDeterminesW_linear_of_bijective
    {L G : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)} (hL : Function.Bijective L) :
    ConstraintDeterminesW (fun Ω W => L W = G Ω) :=
  constraintDeterminesW_of_unique_of_exists
    (fun Ω W W' hW hW' => hL.injective (hW.trans hW'.symm))
    (fun Ω => hL.surjective (G Ω))

/-! ### 組立て -/

/-- 組立て：アンザッツの保存と回転不変性の同値、アンザッツを保存する
共形 Killing ベクトル場の分類、`φ` 平行移動不変性だけでは `θ`
依存性が排除できないこと、拘束のグラフ性質の一意性と存在への分解 -/
theorem conformal_killing_ansatz_and_graph_assembly :
    (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ,
        PreservesSphericalAnsatz A B C D
          ↔ (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
            ∧ ∀ η χ θ φ, B η χ θ φ = B η χ 0 0)
      ∧ (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ,
          IsGeneralConformalKilling4 A B C D
          → PreservesSphericalAnsatz A B C D
          → ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
              ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
              ∧ (∀ η χ θ φ, C η χ θ φ = 0)
              ∧ ∀ η χ θ φ, D η χ θ φ = k)
      ∧ (∃ F : ℝ → ℝ → ℝ → ℝ → ℝ, PhiShiftInvariant F
          ∧ ¬ ∀ η χ θ φ, F η χ θ φ = F η χ 0 0)
      ∧ (∀ Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop,
          ConstraintPartialGraph Constraint
            ↔ ∀ Ω W W', Constraint Ω W → Constraint Ω W' → W = W')
      ∧ (∀ Constraint : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop,
          ConstraintDeterminesW Constraint
            ↔ ∀ Ω, ∃! W, Constraint Ω W) :=
  ⟨fun _ _ _ _ => preservesSphericalAnsatz_iff_theta_phi_indep,
    fun _ _ _ _ h hpres =>
      exists_ck_and_const_D_of_preservesSphericalAnsatz h hpres,
    exists_phiShiftInvariant_not_theta_phi_indep,
    fun _ => constraintPartialGraph_iff_unique,
    fun _ => constraintDeterminesW_iff_existsUnique⟩

end CFT.ConformalKilling
