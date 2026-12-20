/-
  C^∞ 関数の環 `Sm n` への有理数の作用と定数関数。

  抽象的な微分の上の定理のうち、「2 で割る」「4 で割る」段を含むものは、
  体ではなく可換環と有理数の作用（`Algebra ℚ S`）で述べ直せば、`Sm n` に下ろせる。
  ここではその作用を定数関数として実現し、偏微分が定数を消すことを示す。
  逆元が必要な量（座標の sin など）はこの環には入らないので、開集合上の
  滑らかな関数の環が別に要る。
-/
import CFT.Foundations.SmoothFunctionDerivations

namespace CFT.SmoothBridge

variable (n : ℕ)

/-- 定数関数を C^∞ 関数の環の元として。 -/
def constSm (c : ℝ) : Sm n :=
  ⟨fun _ => c, (mem_smooth n).2 fun _ => contDiff_const⟩

theorem constSm_apply (c : ℝ) (x : Fin n → ℝ) :
    (constSm n c : (Fin n → ℝ) → ℝ) x = c :=
  rfl

/-- 偏微分は定数関数を消す。
    種類: 補題 ／ 強さ: 定数係数（1/2、1/4 など）の微分が 0 であることの供給 ／ 仮定: なし -/
theorem pd_constSm (i : Fin n) (c : ℝ) : pd n i (constSm n c) = 0 := by
  apply Subtype.ext
  funext x
  rw [pd_apply]
  simp [constSm]

/-- 有理数を定数関数として C^∞ 関数の環へ入れる環準同型。 -/
def ratRingHomSm : ℚ →+* Sm n where
  toFun q := constSm n (q : ℝ)
  map_one' := by
    apply Subtype.ext
    funext x
    simp [constSm]
  map_mul' q r := by
    apply Subtype.ext
    funext x
    simp [constSm, Pi.mul_apply]
  map_zero' := by
    apply Subtype.ext
    funext x
    simp [constSm]
  map_add' q r := by
    apply Subtype.ext
    funext x
    simp [constSm, Pi.add_apply]

/-- C^∞ 関数の環への有理数の作用（定数関数としての埋め込み）。
    種類: 定義 ／ 強さ: `Algebra ℚ S` を仮定する抽象定理を `Sm n` に当てるための入力 ／
    仮定: なし -/
def ratAlgebraSm : Algebra ℚ (Sm n) :=
  (ratRingHomSm n).toAlgebra

theorem ratAlgebraSm_map (q : ℚ) :
    @algebraMap ℚ (Sm n) _ _ (ratAlgebraSm n) q = constSm n (q : ℝ) :=
  rfl

/-- 1/4 の定数関数は 4 倍すると 1 になる。
    種類: 補題 ／ 強さ: 係数 1/4 の代数的な性質の供給 ／ 仮定: なし -/
theorem four_mul_constSm_quarter : (4 : Sm n) * constSm n (1 / 4) = 1 := by
  apply Subtype.ext
  have h4 : ((4 : Sm n) : (Fin n → ℝ) → ℝ) = 4 := map_ofNat (smoothSubring n).subtype _
  funext x
  simp only [Subring.coe_mul, Subring.coe_one, constSm, Pi.mul_apply, Pi.one_apply, h4,
    Pi.ofNat_apply]
  norm_num

/-- 1/2 の定数関数は 2 倍すると 1 になる。
    種類: 補題 ／ 強さ: 係数 1/2 の代数的な性質の供給 ／ 仮定: なし -/
theorem two_mul_constSm_half : (2 : Sm n) * constSm n (1 / 2) = 1 := by
  apply Subtype.ext
  have h2 : ((2 : Sm n) : (Fin n → ℝ) → ℝ) = 2 := map_ofNat (smoothSubring n).subtype _
  funext x
  simp only [Subring.coe_mul, Subring.coe_one, constSm, Pi.mul_apply, Pi.one_apply, h2,
    Pi.ofNat_apply]
  norm_num

end CFT.SmoothBridge
