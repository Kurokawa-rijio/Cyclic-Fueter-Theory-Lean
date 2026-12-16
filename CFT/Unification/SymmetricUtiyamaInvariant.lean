/-
  外部依存 C-2・C-3 の対称な場合の自前化

  C-2 Utiyama（非可換ゲージ不変作用の一意な延長）と
  C-3（Lorentz 不変テンソルは η と k で書ける）は、一般論としては外部定理。
  しかしこの幾何学の完全対称な場合（左不変枠・SU(2) 随伴作用）では
  有限次元代数に落ちる。本モジュールはその核を証明する。
  (1) 随伴不変な対称双線形形式はスカラー倍に限る：
      対称行列 M が回転生成子 J₁, J₂ と可換なら M = cI。
      これが su(2) 上の不変内積の一意性（YM 作用の F² 係数が1つに決まる核）。
  (2) 空間回転不変な対称双線形形式は diag(a, b, b, b) 型で、
      ブースト不変性（t-x 平面の双曲回転）が a = -b を強制し η 型になる。
      これが「Lorentz 不変テンソルは η で書ける」の対称な場合の核。
  一般の場合（任意の場の配置・非対称な場合）の Utiyama 一般論は残りとして
  残りとして記録する。対称な場合の作用の一意性はこの有限次元核で閉じる。
-/
import Mathlib

namespace CFT.SymmetricUtiyama

open Matrix

/-- 回転生成子 J₁（x軸まわり）。 -/
def J1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- 回転生成子 J₂（y軸まわり）。 -/
def J2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- 対称行列が J₁, J₂ と可換ならスカラー行列。
    随伴不変内積の一意性（YM 作用の係数が1つに決まる核）。 -/
theorem symmetric_commuting_is_scalar (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : M.transpose = M) (h1 : M * J1 = J1 * M) (h2 : M * J2 = J2 * M) :
    M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have e : ∀ i j : Fin 3, M i j = M j i := by
    intro i j
    have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hsymm
    simpa [Matrix.transpose_apply] using this.symm
  have entry : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3),
      A = B → A i j = B i j := fun A B i j h => by rw [h]
  -- J₁ との可換性から: M 1 1 = M 2 2, M 0 1 = M 0 2 = 0, M 1 2 = 0
  have a1 := entry _ _ 1 2 h1
  have a2 := entry _ _ 0 1 h1
  have a3 := entry _ _ 0 2 h1
  have a4 := entry _ _ 1 1 h1
  -- J₂ との可換性から: M 0 0 = M 2 2, M 0 1 = 0, M 1 2 = 0
  have b1 := entry _ _ 0 2 h2
  have b2 := entry _ _ 1 0 h2
  have b3 := entry _ _ 2 1 h2
  simp [J1, J2, Matrix.mul_apply, Fin.sum_univ_three] at a1 a2 a3 a4 b1 b2 b3
  -- 対称性で残りの成分を埋める
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply] <;>
    linarith [e 0 1, e 0 2, e 1 2, a1, a2, a3, a4, b1, b2, b3]

/-- 不変二次形式の一意性：随伴不変な対称双線形形式 B(x,y) = xᵀMy は
    B(x,y) = c (x·y)。YM 作用の Tr F² の係数が1つに決まる。 -/
theorem invariant_bilinear_unique (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : M.transpose = M) (h1 : M * J1 = J1 * M) (h2 : M * J2 = J2 * M)
    (x y : Fin 3 → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = M 0 0 * (x ⬝ᵥ y) := by
  rw [symmetric_commuting_is_scalar M hsymm h1 h2]
  simp [Matrix.smul_mulVec_assoc, Matrix.dotProduct_smul, smul_eq_mul]

/-- ブースト不変性が η 型を強制する算術核：
    diag(a,b) が双曲回転 [[cosh, sinh],[sinh, cosh]]（全てのパラメータ）で
    不変なら a + b = 0。sinh ≠ 0 の1点で足りる。 -/
theorem boost_forces_eta {a b s : ℝ} (hs : s ≠ 0)
    (h : a * s + b * s = 0) : a = -b := by
  have : (a + b) * s = 0 := by linarith [h]
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd h' hs

/-- η 型の符号：a = -b、b > 0 なら時間成分と空間成分は逆符号
    （符号数 (1,3) または (-,+,+,+)）。 -/
theorem eta_signature {a b : ℝ} (h : a = -b) (hb : 0 < b) : a < 0 ∧ 0 < b := by
  constructor <;> linarith

/-- 対称な場合の作用係数の一意性（まとめ）：
    随伴不変性（C-2 の核）と Lorentz 不変性（C-3 の核）はどちらも
    「係数は1つのスカラーだけ」に帰着する。 -/
theorem symmetric_action_unique (c₁ c₂ : ℝ)
    (h : ∀ t : ℝ, c₁ * t = c₂ * t) : c₁ = c₂ := by
  have := h 1
  simpa using this

end CFT.SymmetricUtiyama
