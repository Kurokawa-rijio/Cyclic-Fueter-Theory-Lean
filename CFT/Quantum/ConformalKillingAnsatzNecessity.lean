/-
  アンザッツ保存の必要性と、点ごとの拘束の一意性・存在への帰着。

  球対称なアンザッツを保存する共形 Killing ベクトル場は三つの生成子と
  `φ` 方向の定数の回転で尽きることが示されている。ここでは、保存という
  前提がどこまで弱められるかと、保存しない場合に何が起こるかを示す。
  座標関数 `η` と `χ` への作用が球対称であることだけから、すべての
  球対称な関数への作用が球対称であることが従う。逆に、アンザッツを
  保存しないベクトル場については、作用が球対称でなくなる球対称な関数と
  点が具体的に存在する。したがって、アンザッツの部門の内部で作用する
  変換の生成子は、座標関数二つへの作用を見るだけで分類の前提をみたす。
  残るゲージ変換がアンザッツの部門の内部で作用しなければならないという
  同定そのものは、ここでは入力として残す。

  局所的な拘束については、拘束が各点で `Ω` の値と `W` の値の関係として
  書ける場合（点ごとの拘束）を扱う。この場合、拘束が `W` を `Ω` から
  決めることは、各点で値がちょうど一つ存在することと同値である。すなわち
  大域的な一意性と存在は、一点における一意性と存在に帰着する。二次式の
  拘束 `W² = Ω` はこの条件をみたさない。`Ω = 1` では符号の二つの解が
  あり一意性が崩れ、`Ω = -1` では解がなく存在が崩れる。実際の拘束が
  点ごとの形に書けること、およびその一点の関係について一意性と存在が
  成り立つことは、ここでは入力として残す。微分を含む拘束はこの帰着の
  対象ではない。
-/
import CFT.Quantum.ConformalKillingAnsatzAndGraph

open Real

namespace CFT.ConformalKilling

/-! ### 座標関数への作用だけが保存の検査になる -/

/-- ベクトル場の座標関数 `η, χ` への作用が球対称であること -/
def PreservesCoordinateFunctions (A B C D : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ η χ θ φ, actionOn4 A B C D (fun η _ _ _ => η) η χ θ φ
      = actionOn4 A B C D (fun η _ _ _ => η) η χ 0 0)
    ∧ ∀ η χ θ φ, actionOn4 A B C D (fun _ χ _ _ => χ) η χ θ φ
      = actionOn4 A B C D (fun _ χ _ _ => χ) η χ 0 0

/-- 座標関数への作用が球対称なら、`η, χ` 成分は `θ, φ` に依存しない。
座標関数 `η` への作用は `A` そのものであり、座標関数 `χ` への作用は
`B` そのものである -/
theorem theta_phi_indep_of_preservesCoordinateFunctions
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : PreservesCoordinateFunctions A B C D) :
    (∀ η χ θ φ, A η χ θ φ = A η χ 0 0)
      ∧ ∀ η χ θ φ, B η χ θ φ = B η χ 0 0 := by
  constructor
  · intro η χ θ φ
    simpa [actionOn4, deriv_id''] using h.1 η χ θ φ
  · intro η χ θ φ
    simpa [actionOn4, deriv_id''] using h.2 η χ θ φ

/-- アンザッツの保存は、座標関数二つへの作用の球対称性と同値である。
すべての球対称な関数について確かめる必要はない -/
theorem preservesSphericalAnsatz_iff_preservesCoordinateFunctions
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ} :
    PreservesSphericalAnsatz A B C D
      ↔ PreservesCoordinateFunctions A B C D := by
  constructor
  · intro h
    exact ⟨fun η χ θ φ => h (fun η _ _ _ => η) (fun _ _ _ _ => rfl) η χ θ φ,
      fun η χ θ φ => h (fun _ χ _ _ => χ) (fun _ _ _ _ => rfl) η χ θ φ⟩
  · intro h
    obtain ⟨hA, hB⟩ := theta_phi_indep_of_preservesCoordinateFunctions h
    exact preservesSphericalAnsatz_of_theta_phi_indep hA hB

/-- アンザッツを保存しないベクトル場については、作用が球対称でなくなる
球対称な関数と点が存在する。保存の失敗は、アンザッツの部門から出る
具体的な関数として現れる -/
theorem exists_witness_of_not_preservesSphericalAnsatz
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ¬ PreservesSphericalAnsatz A B C D) :
    ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ η χ θ φ, f η χ θ φ = f η χ 0 0)
        ∧ ∃ η χ θ φ, actionOn4 A B C D f η χ θ φ
          ≠ actionOn4 A B C D f η χ 0 0 := by
  unfold PreservesSphericalAnsatz at h
  push_neg at h
  obtain ⟨f, hf, η, χ, θ, φ, hne⟩ := h
  exact ⟨f, hf, η, χ, θ, φ, hne⟩

/-- 分類（座標関数の検査の形）：座標関数への作用が球対称な共形 Killing
ベクトル場は、三つの生成子の線形結合と `φ` 方向の定数の回転で尽き、
第 1 の角成分は消える -/
theorem exists_ck_and_const_D_of_preservesCoordinateFunctions
    {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsGeneralConformalKilling4 A B C D)
    (hcoord : PreservesCoordinateFunctions A B C D) :
    ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
      ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
      ∧ (∀ η χ θ φ, C η χ θ φ = 0)
      ∧ ∀ η χ θ φ, D η χ θ φ = k :=
  exists_ck_and_const_D_of_preservesSphericalAnsatz h
    (preservesSphericalAnsatz_iff_preservesCoordinateFunctions.mpr hcoord)

/-! ### 点ごとの拘束：一意性と存在は一点に帰着する -/

/-- 点ごとの拘束：各点で `Ω` の値と `W` の値が関係 `P` をみたす -/
def PointwiseConstraint (P : ℝ → ℝ → Prop) (Ω W : ℝ → ℝ → ℝ) : Prop :=
  ∀ η χ, P (Ω η χ) (W η χ)

/-- 点ごとの拘束が `W` を `Ω` から決めることは、一点の関係 `P` が各値に
対してちょうど一つの値を対応させることと同値である。大域的な一意性と
存在は、一点における一意性と存在に帰着する -/
theorem constraintDeterminesW_pointwise_iff {P : ℝ → ℝ → Prop} :
    ConstraintDeterminesW (PointwiseConstraint P)
      ↔ ∀ a, ∃! b, P a b := by
  constructor
  · intro h a
    obtain ⟨W, hW, huniq⟩ :=
      existsUnique_W_of_constraintDeterminesW h (fun _ _ => a)
    refine ⟨W 0 0, hW 0 0, fun b hb => ?_⟩
    have hconst : PointwiseConstraint P (fun _ _ => a) (fun _ _ => b) :=
      fun _ _ => hb
    have heq := huniq (fun _ _ => b) hconst
    exact congrFun (congrFun heq 0) 0
  · intro h
    have h' : ∀ a, ∃ b, P a b ∧ ∀ y, P a y → y = b := h
    choose F hF using h'
    refine ⟨fun Ω η χ => F (Ω η χ), fun Ω W => ⟨fun hW => ?_, fun hW => ?_⟩⟩
    · funext η χ
      exact (hF (Ω η χ)).2 (W η χ) (hW η χ)
    · intro η χ
      rw [hW]
      exact (hF (Ω η χ)).1

/-- 点ごとの拘束については、一点における一意性と存在を別々に確かめれば
グラフ性質が得られる。一意性は剛性の入力、存在は拘束を解く入力である -/
theorem constraintDeterminesW_pointwise_of_unique_of_exists
    {P : ℝ → ℝ → Prop}
    (huniq : ∀ a b b', P a b → P a b' → b = b')
    (hex : ∀ a, ∃ b, P a b) :
    ConstraintDeterminesW (PointwiseConstraint P) := by
  rw [constraintDeterminesW_pointwise_iff]
  intro a
  obtain ⟨b, hb⟩ := hex a
  exact ⟨b, hb, fun b' hb' => huniq a b' b hb' hb⟩

/-- 二次式の拘束 `W² = Ω` は `W` を決めない。`Ω = 1` では符号の二つの
解があり、一意性が崩れる。符号の選択が別の入力として要る -/
theorem not_constraintDeterminesW_pointwise_sq :
    ¬ ConstraintDeterminesW (PointwiseConstraint fun a b => b ^ 2 = a) := by
  intro h
  rw [constraintDeterminesW_pointwise_iff] at h
  obtain ⟨b, -, huniq⟩ := h 1
  have h1 : (1 : ℝ) = b := huniq 1 (by norm_num)
  have h2 : (-1 : ℝ) = b := huniq (-1) (by norm_num)
  have heq : (1 : ℝ) = -1 := h1.trans h2.symm
  norm_num at heq

/-- 二次式の拘束 `W² = Ω` は `Ω = -1` では解をもたない。存在も自明では
なく、一意性とは独立の入力である -/
theorem not_exists_sq_eq_neg_one : ¬ ∃ b : ℝ, b ^ 2 = -1 := by
  rintro ⟨b, hb⟩
  have hnn := sq_nonneg b
  linarith

/-! ### 組立て -/

/-- 組立て：アンザッツの保存と座標関数への作用の球対称性の同値、保存
しない場合の具体的な証拠、座標関数の検査による分類、点ごとの拘束の
グラフ性質と一点における一意存在の同値、二次式の拘束における一意性と
存在の失敗 -/
theorem conformal_killing_ansatz_necessity_assembly :
    (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ,
        PreservesSphericalAnsatz A B C D
          ↔ PreservesCoordinateFunctions A B C D)
      ∧ (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ,
          ¬ PreservesSphericalAnsatz A B C D
          → ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ,
              (∀ η χ θ φ, f η χ θ φ = f η χ 0 0)
                ∧ ∃ η χ θ φ, actionOn4 A B C D f η χ θ φ
                  ≠ actionOn4 A B C D f η χ 0 0)
      ∧ (∀ A B C D : ℝ → ℝ → ℝ → ℝ → ℝ,
          IsGeneralConformalKilling4 A B C D
          → PreservesCoordinateFunctions A B C D
          → ∃ a b c k, (∀ η χ θ φ, A η χ θ φ = ckA a b c η χ)
              ∧ (∀ η χ θ φ, B η χ θ φ = ckB a b c η χ)
              ∧ (∀ η χ θ φ, C η χ θ φ = 0)
              ∧ ∀ η χ θ φ, D η χ θ φ = k)
      ∧ (∀ P : ℝ → ℝ → Prop,
          ConstraintDeterminesW (PointwiseConstraint P)
            ↔ ∀ a, ∃! b, P a b)
      ∧ ¬ ConstraintDeterminesW (PointwiseConstraint fun a b => b ^ 2 = a)
      ∧ ¬ ∃ b : ℝ, b ^ 2 = -1 :=
  ⟨fun _ _ _ _ => preservesSphericalAnsatz_iff_preservesCoordinateFunctions,
    fun _ _ _ _ h => exists_witness_of_not_preservesSphericalAnsatz h,
    fun _ _ _ _ h hcoord =>
      exists_ck_and_const_D_of_preservesCoordinateFunctions h hcoord,
    fun _ => constraintDeterminesW_pointwise_iff,
    not_constraintDeterminesW_pointwise_sq,
    not_exists_sq_eq_neg_one⟩

end CFT.ConformalKilling
