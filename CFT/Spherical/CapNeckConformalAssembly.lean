/-
  帽子と首の共形の枠での組立て

  * テスト B：帽子では自己双対接続の実部、スピン接続の Witten 形の係数、
    Yang–Mills 方程式をみたす `W` がすべて `cos χ` で一致し、半径 `a` によらない。
    首では三つとも `0` で一致する。
  * 帽子 `Ω = ℓ cos η` と首 `Ω = ℓ/sin u` は、静的宇宙の上の同じ作用素
    `□̂Ω = −Ω_ηη + Ω_uu + 2 cot u Ω_u` に対して `□̂Ω = Ω` をみたす。
    首は静的な解 `(A + Bu)/sin u` の `A = ℓ`、`B = 0` の場合で、面積半径は `ℓ`。
  * Einstein の `ηη` 成分の一致は、帽子と首で互いに同値である
    （どちらも `ℓ² = 4πG/g²` と同値であることの合成）。
  * つなぎ方の一意性（定理 A）は、切り口の部分にヌルの前線の上での跳び
    `[W_u] = 1/(√2ℓ) ≠ 0` を合わせた形で述べる。
  * ミニ超空間：一様な `Ω = A cos η + B sin η` は `Ω̈ = −Ω` をみたして周期 `2π` で、
    `Ω̇² + Ω² = A² + B²` が一定である。エネルギー `−(3π/4G)(A² + B²)` は
    `G > 0` で非正であり、Yang–Mills のエネルギー `3π²/g²` との釣り合いは
    `A² + B² = 4πG/g²` と同値である。帽子は `A = ℓ`、`B = 0` の場合。

  共形変換の公式そのもの（`R[Ω²ĝ]` の表示、作用の共形変換と `S³` 上の積分）と、
  一般の時間発展で `YM = Re A` が保たれることは、ここでは扱わない。
-/
import CFT.Junction.JunctionUniqueness
import CFT.Spherical.ConformalFrameOmega
import CFT.Unification.ActionSpinConnection
import CFT.Unification.EYMInitialData
import CFT.Unification.SelfDualConnection

open Real Set

namespace CFT.CapNeckAssembly

/-- 種類：組立て定理（テスト B、帽子）。
    強さ：自己双対接続の係数を `cos χ + iK`、スピン接続の係数を
    `r′ = cos χ`、`S = sin χ`、`C = cos χ` と置いたときの同定であり、
    一般の時間発展で同定が保たれることは含まない。
    仮定：`a₁ ≠ 0`、`a₂ ≠ 0`、`sin χ ≠ 0`。
    結論：半径 `a₁` でも `a₂` でも `r′ = a cos χ / a` は実部 `cos χ` に等しく、
    Witten 形の係数は `(cos χ, cos χ sin χ, cos χ)` で、
    `W = cos χ` は Yang–Mills 方程式の式を `0` にする -/
theorem xii6_cap_testB_all_scales (a₁ a₂ χ K : ℝ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hs : sin χ ≠ 0) :
    a₁ * cos χ / a₁ = ((cos χ : ℂ) + Complex.I * (K : ℂ)).re
      ∧ a₂ * cos χ / a₂ = ((cos χ : ℂ) + Complex.I * (K : ℂ)).re
      ∧ (CFT.Action.om (cos χ) (sin χ) (cos χ) 1 0 1,
          CFT.Action.om (cos χ) (sin χ) (cos χ) 2 0 2,
          CFT.Action.om (cos χ) (sin χ) (cos χ) 2 1 2)
        = (cos χ, cos χ * sin χ, cos χ)
      ∧ a₁ * (-(cos χ)) / a₁
          + a₁ * a₁ * cos χ * (1 - cos χ ^ 2) / (a₁ * sin χ) ^ 2 = 0 := by
  have hre := CFT.SelfDual.real_part (cos χ) K
  refine ⟨?_, ?_, ?_, (CFT.EYM.frw_exact a₁ χ ha₁ hs).2.1⟩
  · rw [(CFT.SelfDual.cap_real_part a₁ χ ha₁).2, hre]
  · rw [(CFT.SelfDual.cap_real_part a₂ χ ha₂).2, hre]
  · simpa using CFT.Action.spin_is_witten (cos χ) (sin χ) (cos χ)

/-- 種類：組立て定理（テスト B、首）。
    強さ：面積半径が定数 `ℓ` の切り口での同定であり、首の Yang–Mills 方程式
    全体ではなく、その源の項 `W(1 − W²)` が `W = 0` で消えることまで。
    仮定：なし（`ℓ`、`s`、`θ`、`K` は任意の実数）。
    結論：`r′ = 0`、自己双対接続の実部は `0`、Witten 形の係数は
    `(0, 0, cos θ)`、源の項は `0` -/
theorem xii6_neck_testB (l s θ K : ℝ) :
    HasDerivAt (fun _ : ℝ => l) 0 s
      ∧ ((0 : ℂ) + Complex.I * (K : ℂ)).re = 0
      ∧ (CFT.Action.om 0 (sin θ) (cos θ) 1 0 1,
          CFT.Action.om 0 (sin θ) (cos θ) 2 0 2,
          CFT.Action.om 0 (sin θ) (cos θ) 2 1 2)
        = (0, 0, cos θ)
      ∧ (0 : ℝ) * (1 - (0 : ℝ) ^ 2) = 0 := by
  refine ⟨hasDerivAt_const s l, ?_, ?_, by norm_num⟩
  · simpa using CFT.SelfDual.real_part 0 K
  · simpa using CFT.Action.spin_is_witten 0 (sin θ) (cos θ)

/-- 静的宇宙の上の作用素 `□̂Ω = −Ω_ηη + Ω_uu + 2 cot u Ω_u` の値。
    引数は順に `Ω_ηη`、`Ω_uu`、`Ω_u`、`cot u` -/
def boxValue (Ωηη Ωuu Ωu cotu : ℝ) : ℝ :=
  -Ωηη + Ωuu + 2 * cotu * Ωu

/-- 種類：組立て定理（帽子と首は同じ作用素の解）。
    強さ：帽子は `η` だけ、首は `u` だけに依存するので、欠けた方向の微分は
    `0` として同じ `boxValue` に入れる。計量が `Ω²` 倍であること自体や
    共形変換の公式は型に含まない。
    仮定：`sin u ≠ 0`。
    結論：帽子と首の 1 階・2 階の微分の値と、どちらも
    `boxValue` の値が `Ω` 自身に等しいこと -/
theorem xiii1_cap_neck_same_box (l η χ u : ℝ) (hs : sin u ≠ 0) :
    HasDerivAt (fun e => l * cos e) (-(l * sin η)) η
      ∧ HasDerivAt (fun e => -(l * sin e)) (-(l * cos η)) η
      ∧ HasDerivAt (fun v => l / sin v) (-(l * cos u) / sin u ^ 2) u
      ∧ HasDerivAt (fun v => -(l * cos v) / sin v ^ 2)
          (l * (1 + cos u ^ 2) / sin u ^ 3) u
      ∧ boxValue (-(l * cos η)) 0 0 (cos χ / sin χ) = l * cos η
      ∧ boxValue 0 (l * (1 + cos u ^ 2) / sin u ^ 3)
          (-(l * cos u) / sin u ^ 2) (cos u / sin u) = l / sin u := by
  have hcap := CFT.Conformal.cap_box l η
  have hneck := CFT.Conformal.neck_derivs l u hs
  refine ⟨hcap.1, hcap.2.1, hneck.1, hneck.2, ?_, ?_⟩
  · unfold boxValue
    rw [hcap.2.2]
    ring
  · unfold boxValue
    simpa using CFT.Conformal.neck_box l u hs

/-- 種類：組立て定理（首は静的な解の特別な場合で、面積半径は `ℓ`）。
    強さ：静的な解 `(A + Bu)/sin u` がこれで全部であることは含まない。
    首の両端が極にあたることは、座標 `x = ℓ log tan(u/2)` の微分が
    `ℓ/sin u` であることまでで、極限の主張は含まない。
    仮定：`sin u ≠ 0`、`0 < u < π`。
    結論：`A = ℓ`、`B = 0` の静的な式、`(ℓ + 0·u)/sin u = ℓ/sin u`、
    面積半径 `(ℓ/sin u) sin u = ℓ`、座標の微分 -/
theorem xiii1_neck_static_and_radius (l u : ℝ) (hs : sin u ≠ 0)
    (h0 : 0 < u) (h1 : u < π) :
    ((l + 0 * u) * sin u ^ 2
        - 2 * cos u * (0 * sin u - (l + 0 * u) * cos u)) / sin u ^ 3
      + 2 * (cos u / sin u)
        * ((0 * sin u - (l + 0 * u) * cos u) / sin u ^ 2)
      = (l + 0 * u) / sin u
      ∧ (l + 0 * u) / sin u = l / sin u
      ∧ (l / sin u) * sin u = l
      ∧ HasDerivAt (fun v => l * Real.log (Real.tan (v / 2))) (l / sin u) u := by
  refine ⟨CFT.Conformal.static_general l 0 u hs, by simp,
    div_mul_cancel₀ l hs, CFT.Conformal.neck_coordinate l u h0 h1⟩

/-- 種類：組立て定理（Einstein の `ηη` 成分、帽子と首の同値）。
    強さ：共形変換の公式から `ηη` 成分がこの形になることは含まず、
    両辺の式の一致同士の同値まで。
    仮定：`g ≠ 0`、`sin u ≠ 0`。
    結論：帽子の一致 `3ℓ² = 8πG·3/(2g²)` と首の一致
    `ℓ²/sin⁴u = 8πG/(2g² sin⁴u)` は同値で、どちらも `ℓ² = 4πG/g²` と同値。
    左辺の幾何の量はそれぞれ `3(Ω² + Ω̇²)`、`Ω² + Ω′²` に等しい -/
theorem xiii3_cap_iff_neck (G g l η u : ℝ) (hg : g ≠ 0) (hs : sin u ≠ 0) :
    (3 * l ^ 2 = 8 * π * G * (3 / (2 * g ^ 2))
      ↔ l ^ 2 / sin u ^ 4 = 8 * π * G * (1 / (2 * g ^ 2 * sin u ^ 4)))
      ∧ (3 * l ^ 2 = 8 * π * G * (3 / (2 * g ^ 2)) ↔ l ^ 2 = 4 * π * G / g ^ 2)
      ∧ 3 * ((l * cos η) ^ 2 + (-(l * sin η)) ^ 2) = 3 * l ^ 2
      ∧ (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2 = l ^ 2 / sin u ^ 4 := by
  have hcap := CFT.Conformal.eta_cap G g l η hg
  have hneck := CFT.Conformal.eta_neck G g l u hg hs
  exact ⟨hcap.2.trans hneck.2.symm, hcap.2, hcap.1, hneck.1⟩

/-- 種類：組立て定理（定理 A、切り口と跳びを合わせた形）。
    強さ：球対称・磁気的で `W = r′` の類の中での一意性であり、
    「なぜつなぐのか」は含まない。跳びの輸送は、両側の `W_u` の微分が
    同じ `Gf` に等しいことを仮定として受ける。
    仮定：`0 < ℓ`、`0 < x < πℓ`、`τ ≠ 0`、`τ² ≤ ℓ²`、区間 `[v₀, v₁]` 上で
    両側の微分可能性と輸送の式、角での値 `1/(√2ℓ)` と `0`。
    結論：面積半径が連続なら場所は赤道で `r′` も一致し（C¹）、
    帽子の `r″` は `−1/ℓ ≠ 0` で拘束の根は `0` と `−1/ℓ` だけ（C² にできない）、
    時間的な管ではつなげず、前線の上で跳びは `1/(√2ℓ) ≠ 0` のまま -/
theorem xiii4A_full (l x τ v0 v1 : ℝ) (hl : 0 < l) (hx0 : 0 < x)
    (hx1 : x < π * l) (hτ : τ ≠ 0) (hτl : τ ^ 2 ≤ l ^ 2)
    {Wup Wum Wuvp Wuvm Gf : ℝ → ℝ}
    (hp : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wup (Wuvp v) (Icc v0 v1) v)
    (hm : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wum (Wuvm v) (Icc v0 v1) v)
    (sP : ∀ v ∈ Icc v0 v1, Wuvp v = Gf v)
    (sM : ∀ v ∈ Icc v0 v1, Wuvm v = Gf v)
    (cP : Wup v0 = 1 / (Real.sqrt 2 * l)) (cM : Wum v0 = 0) :
    (l * sin (x / l) = l → x = π * l / 2 ∧ cos (x / l) = 0)
      ∧ HasDerivAt (fun x => cos (x / l)) (-1 / l) (π * l / 2)
      ∧ (-1 / l ≠ (0 : ℝ))
      ∧ (∀ y : ℝ, 2 * l ^ 2 * y ^ 2 + 2 * l * y
          + l ^ 2 * (1 - 0 ^ 2) ^ 2 / l ^ 2 - (1 - 0 ^ 2) = 0
          ↔ y = 0 ∨ y = -1 / l)
      ∧ Real.sqrt (l ^ 2 - τ ^ 2) ≠ l
      ∧ ∀ v ∈ Icc v0 v1,
          Wup v - Wum v = 1 / (Real.sqrt 2 * l) ∧ Wup v - Wum v ≠ 0 := by
  have hA := CFT.JU.ju_theorem_A l x τ hl hx0 hx1 hτ hτl
  refine ⟨fun h => ⟨hA.1.mp h, hA.2.1 (hA.1.mp h)⟩, hA.2.2.1,
    hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2,
    CFT.JU.ju_jump_fixed hl hp hm sP sM cP cM⟩

/-- 種類：組立て定理（ミニ超空間、一般の振幅）。
    強さ：一様な `Ω` の作用が `(3π/4G)∫(Ω² − Ω̇²)` であること（共形変換と
    `S³` 上の積分）は含まず、解の形 `A cos η + B sin η` に対する
    運動方程式・周期・エネルギーの釣り合いまで。
    仮定：`G ≠ 0`、`g ≠ 0`。
    結論：`Ω̇ = −A sin η + B cos η`、`Ω̈ = −Ω`、周期 `2π`、
    `Ω̇² + Ω² = A² + B²`、釣り合い
    `−(3π/4G)(A² + B²) + 3π²/g² = 0` は `A² + B² = 4πG/g²` と同値 -/
theorem xiii6_minisuperspace_general (G g A B η : ℝ) (hG : G ≠ 0)
    (hg : g ≠ 0) :
    HasDerivAt (fun e => A * cos e + B * sin e) (-A * sin η + B * cos η) η
      ∧ HasDerivAt (fun e => -A * sin e + B * cos e)
          (-(A * cos η + B * sin η)) η
      ∧ A * cos (η + 2 * π) + B * sin (η + 2 * π) = A * cos η + B * sin η
      ∧ (-A * sin η + B * cos η) ^ 2 + (A * cos η + B * sin η) ^ 2
          = A ^ 2 + B ^ 2
      ∧ (-(3 * π / (4 * G)) * (A ^ 2 + B ^ 2) + 3 * π ^ 2 / g ^ 2 = 0
          ↔ A ^ 2 + B ^ 2 = 4 * π * G / g ^ 2) := by
  have hderiv : HasDerivAt (fun e => A * cos e + B * sin e)
      (-A * sin η + B * cos η) η := by
    have h := ((hasDerivAt_cos η).const_mul A).add
      ((hasDerivAt_sin η).const_mul B)
    convert h using 1
    ring
  have hderiv2 : HasDerivAt (fun e => -A * sin e + B * cos e)
      (-(A * cos η + B * sin η)) η := by
    have h := ((hasDerivAt_sin η).const_mul (-A)).add
      ((hasDerivAt_cos η).const_mul B)
    convert h using 1
    ring
  have hconst : (-A * sin η + B * cos η) ^ 2 + (A * cos η + B * sin η) ^ 2
      = A ^ 2 + B ^ 2 := by
    have h := sin_sq_add_cos_sq η
    linear_combination (A ^ 2 + B ^ 2) * h
  have hbalance : -(3 * π / (4 * G)) * (A ^ 2 + B ^ 2) + 3 * π ^ 2 / g ^ 2 = 0
      ↔ A ^ 2 + B ^ 2 = 4 * π * G / g ^ 2 := by
    have hπ := pi_pos.ne'
    have hc : 3 * π / (4 * G) ≠ 0 :=
      div_ne_zero (mul_ne_zero three_ne_zero hπ) (mul_ne_zero four_ne_zero hG)
    have e : -(3 * π / (4 * G)) * (A ^ 2 + B ^ 2) + 3 * π ^ 2 / g ^ 2
        = (3 * π / (4 * G)) * (4 * π * G / g ^ 2 - (A ^ 2 + B ^ 2)) := by
      field_simp
      ring
    rw [e, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hc
      · linarith
    · intro h
      right
      linarith
  exact ⟨hderiv, hderiv2, CFT.Conformal.periodic A B η, hconst, hbalance⟩

/-- 種類：計算（ミニ超空間のエネルギーの符号）。
    強さ：エネルギーの表示 `−(3π/4G)(A² + B²)` を前提とした符号の主張。
    仮定：`0 < G`。
    結論：エネルギーは非正で、`0` になるのは `A = B = 0` のときに限る -/
theorem xiii6_energy_nonpos (G A B : ℝ) (hG : 0 < G) :
    -(3 * π / (4 * G)) * (A ^ 2 + B ^ 2) ≤ 0
      ∧ (-(3 * π / (4 * G)) * (A ^ 2 + B ^ 2) = 0 ↔ A = 0 ∧ B = 0) := by
  have hc : 0 < 3 * π / (4 * G) :=
    div_pos (mul_pos (by norm_num) pi_pos) (mul_pos (by norm_num) hG)
  have hsum : 0 ≤ A ^ 2 + B ^ 2 := add_nonneg (sq_nonneg A) (sq_nonneg B)
  constructor
  · have h := mul_nonneg hc.le hsum
    linarith
  · constructor
    · intro h
      have hprod : (3 * π / (4 * G)) * (A ^ 2 + B ^ 2) = 0 := by linarith
      have hsum0 : A ^ 2 + B ^ 2 = 0 := by
        rcases mul_eq_zero.mp hprod with h1 | h1
        · exact absurd h1 hc.ne'
        · exact h1
      have hA : A ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg B]) (sq_nonneg A)
      have hB : B ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg A]) (sq_nonneg B)
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp hA,
        (pow_eq_zero_iff two_ne_zero).mp hB⟩
    · rintro ⟨rfl, rfl⟩
      simp

end CFT.CapNeckAssembly
