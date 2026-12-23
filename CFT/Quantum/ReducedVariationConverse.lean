/-
  縮約した作用の第一変分と場の方程式の同値の向きの切り分け

  * ゲージを固定する前(N と β を場として残したまま)では、
    任意の変分 δ について第一変分が境界項だけになることは、
    五つの Euler–Lagrange 係数がすべて消えることと同値である。
    ただし変分が五つの場の値を独立に実現できること
    (変分の豊富さ)を仮定として明示する。抽象的な微分体の上では
    この豊富さは自動的には従わない。
  * 同期ゲージ N = 1、β = 0 に固定した後では、δ1 = δ0 = 0 のため
    第一変分は E_N と E_β の係数を見ない。したがって境界項だけに
    なることから従うのは E_A、E_R、E_W の消滅までであり、
    α の五つの方程式への同値はゲージ固定の前に変分を取る
    読み方でのみ成り立つ。
  * α の五つの方程式からは、Euler–Lagrange 係数の消滅、
    4 次元の Einstein 方程式と Yang–Mills 方程式の全成分、
    同期ゲージでの第一変分の境界項形の三つの顔がすべて従う。
-/
import CFT.Quantum.ReducedNeckAssembly

open CFT.S4 CFT.S5 CFT.S2

namespace CFT.ReducedVariationConverse

/-- 種類：組立て定理（ゲージ固定前の第一変分の境界項形と
    Euler–Lagrange 係数の消滅の同値）。
    強さ：抽象的な微分体の上、N と β を場として残した形。
    変分の豊富さ(五つの場の変分の値を独立に実現する δ の存在)を
    仮定として明示する。実関数の偏微分への読み替え、縮約した
    ラグランジアンが 4 次元の作用の角度積分であることの同定は
    主張しない。
    仮定：N、A、R が 0 でなく、∂_t と ∂_x が可換で ℓ が定数、
    変分の豊富さ。
    結論：∂_t、∂_x と可換で ℓ を変えない任意の変分 δ について
    δL が境界項だけになることと、五つの Euler–Lagrange 係数が
    すべて消えることは同値である。 -/
theorem first_variation_boundary_iff_el {S : Type*} [Field S] [CharZero S]
    (dt dx : Derivation ℤ S S) (N A R b W l : S)
    (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hc : ∀ f, dt (dx f) = dx (dt f)) (hlt : dt l = 0) (hlx : dx l = 0)
    (hrich : ∀ uN uA uR ub uW : S, ∃ δ : Derivation ℤ S S,
      (∀ f, δ (dt f) = dt (δ f)) ∧ (∀ f, δ (dx f) = dx (δ f)) ∧
        δ l = 0 ∧ δ N = uN ∧ δ A = uA ∧ δ R = uR ∧ δ b = ub ∧ δ W = uW) :
    (∀ δ : Derivation ℤ S S, (∀ f, δ (dt f) = dt (δ f)) →
        (∀ f, δ (dx f) = dx (δ f)) → δ l = 0 →
        δ (Lag dt dx N A R b W l) =
          dt (Tht dt dx δ N A R b W l) + dx (Thx dt dx δ N A R b W l)) ↔
      (EN dt dx N A R b W l = 0 ∧ EA dt dx N A R b W l = 0 ∧
        ER dt dx N A R b W l = 0 ∧ Eb dt dx N A R b W l = 0 ∧
        EW dt dx N A R b W l = 0) := by
  constructor
  · intro hbound
    have key : ∀ uN uA uR ub uW : S,
        uN * EN dt dx N A R b W l + uA * EA dt dx N A R b W l +
          uR * ER dt dx N A R b W l + ub * Eb dt dx N A R b W l +
          uW * EW dt dx N A R b W l = 0 := by
      intro uN uA uR ub uW
      obtain ⟨δ, hδt, hδx, hδl, hδN, hδA, hδR, hδb, hδW⟩ :=
        hrich uN uA uR ub uW
      have hvar := first_variation dt dx δ N A R b W l hN hA hR hc
        hδt hδx hlt hlx hδl
      rw [hbound δ hδt hδx hδl, hδN, hδA, hδR, hδb, hδW] at hvar
      linear_combination -hvar
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 := key 1 0 0 0 0
      simpa using h1
    · have h1 := key 0 1 0 0 0
      simpa using h1
    · have h1 := key 0 0 1 0 0
      simpa using h1
    · have h1 := key 0 0 0 1 0
      simpa using h1
    · have h1 := key 0 0 0 0 1
      simpa using h1
  · rintro ⟨hEN, hEA, hER, hEb, hEW⟩ δ hδt hδx hδl
    rw [first_variation dt dx δ N A R b W l hN hA hR hc hδt hδx hlt hlx hδl,
      hEN, hEA, hER, hEb, hEW]
    ring

/-- 種類：組立て定理（同期ゲージでの第一変分が見ない係数）。
    強さ：抽象的な微分体の上、N = 1、β = 0 と置いた後の変分。
    δ1 = 0、δ0 = 0 のため、E_N と E_β の項は第一変分に現れない。
    仮定：A、R が 0 でなく、∂_t と ∂_x が可換で、δ が ∂_t、∂_x と
    可換、ℓ は定数で δ も ℓ を変えない。
    結論：δL は δA·E_A + δR·E_R + δW·E_W と境界項の和に等しい。 -/
theorem sync_first_variation_eq {S : Type*} [Field S] [CharZero S]
    (dt dx δ : Derivation ℤ S S) (A R W l : S)
    (hA : A ≠ 0) (hR : R ≠ 0)
    (hc : ∀ f, dt (dx f) = dx (dt f))
    (hδt : ∀ f, δ (dt f) = dt (δ f)) (hδx : ∀ f, δ (dx f) = dx (δ f))
    (hlt : dt l = 0) (hlx : dx l = 0) (hδl : δ l = 0) :
    δ (Lag dt dx 1 A R 0 W l) =
      δ A * EA dt dx 1 A R 0 W l + δ R * ER dt dx 1 A R 0 W l +
        δ W * EW dt dx 1 A R 0 W l +
        dt (Tht dt dx δ 1 A R 0 W l) + dx (Thx dt dx δ 1 A R 0 W l) := by
  have hvar := first_variation dt dx δ 1 A R 0 W l one_ne_zero hA hR hc
    hδt hδx hlt hlx hδl
  simp only [Derivation.map_one_eq_zero, map_zero, zero_mul, zero_add] at hvar
  linear_combination hvar

/-- 種類：組立て定理（同期ゲージで境界項だけになることから
    従う係数の消滅は三つまで）。
    強さ：抽象的な微分体の上、同期ゲージ。A、R、W の変分の値を
    独立に実現する δ の存在を仮定として明示する。E_N と E_β の
    消滅はこの仮定からは従わない(第一変分に現れないため)。
    仮定：A、R が 0 でなく、∂_t と ∂_x が可換で ℓ が定数、
    A、R、W についての変分の豊富さ、任意の変分について
    第一変分が境界項だけになること。
    結論：E_A、E_R、E_W が消える。 -/
theorem sync_boundary_forall_imp_el_ARW {S : Type*} [Field S] [CharZero S]
    (dt dx : Derivation ℤ S S) (A R W l : S)
    (hA : A ≠ 0) (hR : R ≠ 0)
    (hc : ∀ f, dt (dx f) = dx (dt f)) (hlt : dt l = 0) (hlx : dx l = 0)
    (hrich : ∀ uA uR uW : S, ∃ δ : Derivation ℤ S S,
      (∀ f, δ (dt f) = dt (δ f)) ∧ (∀ f, δ (dx f) = dx (δ f)) ∧
        δ l = 0 ∧ δ A = uA ∧ δ R = uR ∧ δ W = uW)
    (hbound : ∀ δ : Derivation ℤ S S, (∀ f, δ (dt f) = dt (δ f)) →
        (∀ f, δ (dx f) = dx (δ f)) → δ l = 0 →
        δ (Lag dt dx 1 A R 0 W l) =
          dt (Tht dt dx δ 1 A R 0 W l) + dx (Thx dt dx δ 1 A R 0 W l)) :
    EA dt dx 1 A R 0 W l = 0 ∧ ER dt dx 1 A R 0 W l = 0 ∧
      EW dt dx 1 A R 0 W l = 0 := by
  have key : ∀ uA uR uW : S,
      uA * EA dt dx 1 A R 0 W l + uR * ER dt dx 1 A R 0 W l +
        uW * EW dt dx 1 A R 0 W l = 0 := by
    intro uA uR uW
    obtain ⟨δ, hδt, hδx, hδl, hδA, hδR, hδW⟩ := hrich uA uR uW
    have hvar := sync_first_variation_eq dt dx δ A R W l hA hR hc
      hδt hδx hlt hlx hδl
    rw [hbound δ hδt hδx hδl, hδA, hδR, hδW] at hvar
    linear_combination -hvar
  refine ⟨?_, ?_, ?_⟩
  · have h1 := key 1 0 0
    simpa using h1
  · have h1 := key 0 1 0
    simpa using h1
  · have h1 := key 0 0 1
    simpa using h1

/-- 種類：組立て定理（α の五つの方程式の三つの顔）。
    強さ：抽象的な微分体の上、同期ゲージ。第一変分の境界項形は
    α の方程式から従う向きだけであり、逆向きはゲージ固定前の
    変分と豊富さの仮定が要る(上の二定理)。
    仮定：球対称な座標の仮定、W が角度方向に定数、ℓ が定数で
    0 でなく、α の五つの方程式。
    結論：五つの Euler–Lagrange 係数が消え、4 次元の Einstein
    方程式と Yang–Mills 方程式の全成分が成り立ち、∂_t、∂_x と
    可換で ℓ を変えない任意の変分について第一変分は境界項だけに
    なる。 -/
theorem alpha_imp_three_faces {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (W A R s c l : S)
    (H : SphD d 1 A R s c) (W2 : d 2 W = 0) (W3 : d 3 W = 0)
    (hl0 : d 0 l = 0) (hl1 : d 1 l = 0) (hl : l ≠ 0)
    (hα : Hα (d 0) (d 1) A R W l = 0 ∧ Mα (d 0) (d 1) A R W l = 0 ∧
      ePα (d 0) (d 1) A R W l = 0 ∧ eKxα (d 0) (d 1) A R W l = 0 ∧
      eKTα (d 0) (d 1) A R W l = 0) :
    (EN (d 0) (d 1) 1 A R 0 W l = 0 ∧ Eb (d 0) (d 1) 1 A R 0 W l = 0 ∧
        EW (d 0) (d 1) 1 A R 0 W l = 0 ∧ EA (d 0) (d 1) 1 A R 0 W l = 0 ∧
        ER (d 0) (d 1) 1 A R 0 W l = 0) ∧
      ((∀ μ ν, Ein d (gD 1 A R s) (giD 1 A R s) (GD d 1 A R s c) μ ν
            = 2 * l ^ 2 * Tym (gD 1 A R s) (giD 1 A R s)
                (Fym d (Aym W s c)) μ ν) ∧
        (∀ a n, YMeq d (giD 1 A R s) (1 * A * R ^ 2 * s) (Aym W s c)
            (Fym d (Aym W s c)) a n = 0)) ∧
      (∀ δ : Derivation ℤ S S, (∀ f, δ (d 0 f) = d 0 (δ f)) →
          (∀ f, δ (d 1 f) = d 1 (δ f)) → δ l = 0 →
          δ (Lag (d 0) (d 1) 1 A R 0 W l) =
            d 0 (Tht (d 0) (d 1) δ 1 A R 0 W l) +
              d 1 (Thx (d 0) (d 1) δ 1 A R 0 W l)) := by
  refine ⟨(el_iff_alpha (d 0) (d 1) A R W l H.hA H.hR hl
      (fun f => H.comm 0 1 f) hl0 hl1).2 hα,
    (CFT.S2M.full_4d_iff_alpha d W A R s c l H W2 W3 hl0 hl1).2 hα,
    fun δ hδt hδx hδl =>
      (CFT.ReducedNeckAssembly.alpha_first_variation_boundary d W A R s c l
        H W2 W3 hl0 hl1 hl hα δ hδt hδx hδl).1⟩

end CFT.ReducedVariationConverse
