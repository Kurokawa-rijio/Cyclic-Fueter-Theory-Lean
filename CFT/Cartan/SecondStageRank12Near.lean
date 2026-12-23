/-
  第二段階の係数行列の階数 12 の、零点 x* の近傍への持ち上げ。

  未知数は E_kj（k = 0, 1, 2、j = 0, 1, 2, 3）の 12 個、方程式は捩れの式の分子
  n0〜n11 と e_m(e_k B) の行の合わせて 21 本である。ここではそのうち 12 本
  （捩れの式 0〜5、7、8 と、e₀B の行 3 本、e₂(e₁B) の行 1 本）を選ぶ。
  選んだ各行の E の部分（f = 0 と置いた差）は、係数多項式 c_ij と E の
  一次結合に等しい（row_i_bridge）。非零の係数多項式は 32 成分で、各成分は
  2〜30 単項式である。係数多項式による小行列 minorC の成分は多項式ゆえ
  係数について連続であり、零点
  x* = (0, −4, −2, −1/32, −1/32, −1/16, 3/32) では Bj(x*) = 0 で、
  選んだ 12 本の行は疎な一次式になる。この一次式の系は明示的な有理係数の
  線形結合で解け、x* で斉次方程式の解は零だけである。したがって小行列式は
  x* で零でなく、階数の下半連続性により x* の近傍で minorC は単射であり、
  選んだ 12 本の行がすべて零なら E = 0 である。

  ここで示さない段：L0j・L1j が枠の導分による e_k B の展開であること、
  一般の f に対する差 n_i(x, f, E) − n_i(x, f, 0) が f = 0 の行に等しいこと、
  既約成分の一般の点への持ち上げ（稠密性）、および両立条件の本数の数え上げ。
-/
import CFT.Cartan.SecondStageRank12NearSelRow


open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- 組立て：x* は Bochner 多項式の零点であり、その近傍で係数行列の
    選んだ小行列は単射で、選んだ 12 本の行がすべて零なら E = 0 である -/
theorem rank12_near :
    Bj (R := ℝ) 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 0 ∧
      (∀ᶠ x in 𝓝 xStar, Function.Injective (fun v => minorC x *ᵥ v)) ∧
      ∀ᶠ x in 𝓝 xStar, ∀ E : Fin 12 → ℝ,
        (∀ i, selRow i (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0) → E = 0 :=
  ⟨bj_star_real, injective_near, eq_zero_near_selRow⟩


end CFT.Cartan.SecondStageRank12Near
