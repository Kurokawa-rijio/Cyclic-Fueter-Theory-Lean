/-
  球対称の縮約の導出：体積要素、密度の角度依存性、角度積分、
  縮約ラグランジアンとの一致、第一変分の対応

  球対称な計量 `−N²dt² + A²dx² + R²(dθ² + sin²θ dφ²)` の成分表示
  `gD` から出発する。

  * 行列式は `det g = −(NAR²s)²`（`s = sin θ`）であり、体積要素は
    `√(−det g) = |NAR²s|`、符号の条件のもとで `NAR²s` である。
    体積要素の形は仮定ではなく成分表示から導かれる。
  * 磁気的な Yang–Mills 場 `A = Wτ₁dθ + (Wsτ₂ + cτ₃)dφ` の不変量は
    `F^a_{μν}F^{aμν} = −4Ẇ²/(N²R²) + 4W′²/(A²R²) + 2(1 − W²)²/R⁴`
    であり、`W = 0` では `2/R⁴` になる。
  * 4 次元の密度は角度によらない量と `s` の積に分解する：
    `NAR²s(R₄ − ℓ²F²) = s(L + B)`。ここで `L` は縮約ラグランジアン
    （シフト `β = 0`）であり、`B` は `∂_t` と `∂_x` の全微分の項である。
    すなわち縮約ラグランジアンは、4 次元の密度を `s` で割ったものから
    全微分の項を引いたものに等しい。`L` と `B` が角度によらないこと
    （`∂_θ`、`∂_φ` で消えること）も成分表示と球対称性の仮定から従う。
  * したがって角度積分は `4π(L + B)` を与え、作用の規格化
    `1/(16πG)` と合わせると係数は `1/(4G)` になる。`W = 0` の場合は
    `Φ = R²` のディラトン重力の形
    `(NA/(4G))(ΦR₂ + (∇Φ)²/(2Φ) + U(Φ))`（`U(Φ) = 2 − 2ℓ²/Φ`）に
    全微分の項を除いて一致する。
  * 第一変分は縮約側と 4 次元側で対応する：`δ(s(L + B)) = s(δL + δB)`
    であり、`δL` は五つの Euler–Lagrange 係数と境界項で書ける。
    ゲージ固定前に任意の変分で境界項だけになることは、変分の豊富さを
    仮定として明示すれば、五つの係数の消滅と同値である。
  * 一様な場合（`x` によらない、`W = 0`）には、Gibbons–Hawking–York
    境界項を加えた密度が全微分の残りなしに `sL` に等しい。

  入力として残るもの：計量と接続の成分表示そのもの（球対称アンザッツ）、
  `N`、`A`、`R`、`W` が角度によらないことと `ℓ` が定数であること
  （`SphD` と追加の仮定として型に明示する）、全微分の項 `B` を落とすか
  境界項で打ち消すかの境界条件、抽象的な導分を実際の偏微分と同定すること、
  `(t, x)` 領域での積分と Fubini の適用、変分の豊富さの実関数での実現。
-/
import CFT.Quantum.SphericalReductionAngleDensity
import CFT.Quantum.MinisuperspaceBoundaryTerms
import Mathlib.Tactic

open CFT.S4 CFT.S2 Real intervalIntegral

namespace CFT.SphericalReductionDerivation

/-! ### 体積要素：計量の行列式とその平方根 -/

/-- 種類：補題（計量の行列式）。
    強さ：成分表示 `gD` が対角であることからの計算。
    仮定：なし。
    結論：`det g = −(NAR²s)²` -/
theorem det_gD {S : Type*} [Field S] [CharZero S] (N A R s : S) :
    Matrix.det (gD N A R s) = -(N * A * R ^ 2 * s) ^ 2 := by
  have hdiag : gD N A R s
      = Matrix.diagonal ![-N ^ 2, A ^ 2, R ^ 2, R ^ 2 * s ^ 2] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [gD, Matrix.diagonal]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  ring

/-- 種類：補題（体積要素）。
    強さ：行列式の計算からの平方根。
    仮定：なし。
    結論：`√(−det g) = |NAR²s|` -/
theorem sqrt_neg_det_gD (N A R s : ℝ) :
    Real.sqrt (-Matrix.det (gD N A R s)) = |N * A * R ^ 2 * s| := by
  rw [det_gD]
  have h : -(-(N * A * R ^ 2 * s) ^ 2) = (N * A * R ^ 2 * s) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- 種類：補題（体積要素、符号の条件つき）。
    強さ：前補題と絶対値の除去。
    仮定：`N`、`A`、`R`、`s` が正。
    結論：`√(−det g) = NAR²s` -/
theorem sqrt_neg_det_gD_of_pos (N A R s : ℝ)
    (hN : 0 < N) (hA : 0 < A) (hR : 0 < R) (hs : 0 < s) :
    Real.sqrt (-Matrix.det (gD N A R s)) = N * A * R ^ 2 * s := by
  rw [sqrt_neg_det_gD, abs_of_pos (by positivity)]

/-- 種類：補題（体積要素、`s = sin θ` の形）。
    強さ：前補題と `0 < θ < π` での `sin θ` の正値性。
    仮定：`N`、`A`、`R` が正、`0 < θ < π`。
    結論：`√(−det g) = NAR² sin θ` -/
theorem sqrt_neg_det_gD_sin (N A R θ : ℝ)
    (hN : 0 < N) (hA : 0 < A) (hR : 0 < R)
    (hθ0 : 0 < θ) (hθπ : θ < π) :
    Real.sqrt (-Matrix.det (gD N A R (sin θ))) = N * A * R ^ 2 * sin θ :=
  sqrt_neg_det_gD_of_pos N A R (sin θ) hN hA hR
    (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)

/-! ### Yang–Mills 不変量の値 -/

set_option maxHeartbeats 0 in
/-- 種類：補題（磁気的な Yang–Mills 不変量、一般の `W`）。
    強さ：場の強さの表 `FT` と逆計量の成分表示からの計算。
    運動項の係数 `−4/(N²R²)`、`4/(A²R²)` と磁気項 `2(1 − W²)²/R⁴`
    がここで決まる。
    仮定：`N`、`A`、`R`、`s` が 0 でない。
    結論：`F^a_{μν}F^{aμν}` の値 -/
theorem fsq_general {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (W N A R s : S)
    (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) :
    CFT.Mini.Fsq (giD N A R s) (FT d W s)
      = -4 * (d 0 W) ^ 2 / (N ^ 2 * R ^ 2)
        + 4 * (d 1 W) ^ 2 / (A ^ 2 * R ^ 2)
        + 2 * (1 - W ^ 2) ^ 2 / R ^ 4 := by
  simp only [CFT.Mini.Fsq, FT, giD, Fin.sum_univ_three, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
    neg_mul, mul_neg, div_eq_mul_inv, inv_pow, mul_inv]
  ring_nf
  have hss : s ^ 2 * s⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  linear_combination (-2 * (d 0 W) ^ 2 * N⁻¹ ^ 2 * R⁻¹ ^ 2
    + 2 * R⁻¹ ^ 2 * (d 1 W) ^ 2 * A⁻¹ ^ 2
    + (R⁻¹ ^ 4 * 2 - R⁻¹ ^ 4 * W ^ 2 * 4 + R⁻¹ ^ 4 * W ^ 4 * 2)) * hss

/-- 種類：系（磁気的な Yang–Mills 不変量、`W = 0`）。
    強さ：前補題の特殊化。磁気密度の値 `2/R⁴` は入力ではなく導出される。
    仮定：`N`、`A`、`R`、`s` が 0 でない。
    結論：`F^a_{μν}F^{aμν} = 2/R⁴` -/
theorem fsq_zero {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R s : S)
    (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) :
    CFT.Mini.Fsq (giD N A R s) (FT d 0 s) = 2 / R ^ 4 := by
  rw [fsq_general d 0 N A R s hN hA hR hs]
  norm_num

/-! ### 密度の分解：縮約ラグランジアンと全微分の項 -/

/-- 密度の分解に現れる全微分の項
    `B = 2(∂_t(R²Ȧ/N + 2ARṘ/N) − ∂_x(R²N′/A + 2NR R′/A))`。
    Einstein–Hilbert 密度を一階の形（縮約ラグランジアン）に直すときに
    出る境界項であり、落とすかどうかは境界条件で決まる。 -/
def reductionBoundaryTerm {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R : S) : S :=
  2 * (d 0 (R ^ 2 * d 0 A / N + 2 * A * R * d 0 R / N)
    - d 1 (R ^ 2 * d 1 N / A + 2 * N * R * d 1 R / A))

set_option maxHeartbeats 0 in
/-- 種類：定理（4 次元の密度は `s` と縮約ラグランジアン＋全微分の積）。
    強さ：抽象的な微分体の上の密度の恒等式。スカラー曲率の縮約恒等式と
    Yang–Mills 不変量の値を合わせ、縮約ラグランジアンの形に整理する。
    密度が角度によらない量と `s` の積であること自体がここで導かれる。
    仮定：球対称な座標の仮定、`W` が角度方向に定数。
    結論：`NAR²s(R₄ − ℓ²F²) = s(L + B)`。ここで `L` はシフト 0 の
    縮約ラグランジアン、`B` は全微分の項である -/
theorem density_eq_sin_mul_lag_add_boundary {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R s c W l : S)
    (H : SphD d N A R s c) (W2 : d 2 W = 0) (W3 : d 3 W = 0) :
    N * A * R ^ 2 * s
        * (Rsc d (giD N A R s) (GD d N A R s c)
          - l ^ 2 * CFT.Mini.Fsq (giD N A R s) (Fym d (Aym W s c)))
      = s * (Lag (d 0) (d 1) N A R 0 W l
          + reductionBoundaryTerm d N A R) := by
  have hN := H.hN
  have hA := H.hA
  have hR := H.hR
  have hs := H.hs
  rw [fym_eq d W s c W2 W3 H.s0 H.s1 H.s2 H.s3 H.c0 H.c1 H.c2 H.c3,
    fsq_general d W N A R s hN hA hR hs]
  have hred := CFT.JT.reduction_identity d N A R s c H
  rw [show N * A * R ^ 2 * s
        * (Rsc d (giD N A R s) (GD d N A R s c)
          - l ^ 2 * (-4 * (d 0 W) ^ 2 / (N ^ 2 * R ^ 2)
            + 4 * (d 1 W) ^ 2 / (A ^ 2 * R ^ 2)
            + 2 * (1 - W ^ 2) ^ 2 / R ^ 4))
      = s * (N * A * R ^ 2 * Rsc d (giD N A R s) (GD d N A R s c)
          - l ^ 2 * (N * A * R ^ 2
            * (-4 * (d 0 W) ^ 2 / (N ^ 2 * R ^ 2)
              + 4 * (d 1 W) ^ 2 / (A ^ 2 * R ^ 2)
              + 2 * (1 - W ^ 2) ^ 2 / R ^ 4))) by ring, hred]
  simp only [Lag, CFT.JT.R2D, CFT.JT.DivD, reductionBoundaryTerm,
    div_eq_mul_inv, map_add, map_sub, map_zero, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul,
    CFT.Propagation.deriv_inv (d 0) N hN,
    CFT.Propagation.deriv_inv (d 1) A hA,
    CFT.Propagation.deriv_ofNat (d 0) 2,
    CFT.Propagation.deriv_ofNat (d 1) 2]
  ring_nf
  have hNi : N * N⁻¹ = 1 := mul_inv_cancel₀ hN
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  have hRi : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
  linear_combination (2*A*R^2*A⁻¹^3*s*((d 1) N)*((d 1) A) - 2*A*R^2*A⁻¹^2*s*((d 1) ((d 1) N)) - 2*A*R^2*A⁻¹*N⁻¹^2*s*((d 0) A)*((d 0) N) + 2*A*R^2*A⁻¹*N⁻¹*s*((d 0) ((d 0) A)) + 4*A*R^2*N⁻¹*R⁻¹^2*l^2*s*((d 0) W)^2 - 2*A*N⁻¹*s*((d 0) R)^2) * hNi + (-4*N*R^2*A⁻¹*R⁻¹^2*l^2*s*((d 1) W)^2 + 2*N*A⁻¹*s*((d 1) R)^2 + 2*R^2*A⁻¹^2*s*((d 1) N)*((d 1) A) - 2*R^2*A⁻¹*s*((d 1) ((d 1) N)) - 2*R^2*N⁻¹^2*s*((d 0) A)*((d 0) N) + 2*R^2*N⁻¹*s*((d 0) ((d 0) A))) * hAi + (-2*A*N*R*W^4*R⁻¹^3*l^2*s + 4*A*N*R*W^2*R⁻¹^3*l^2*s - 2*A*N*R*R⁻¹^3*l^2*s - 2*A*N*W^4*R⁻¹^2*l^2*s + 4*A*N*W^2*R⁻¹^2*l^2*s - 2*A*N*R⁻¹^2*l^2*s + 4*A*R*N⁻¹*R⁻¹*l^2*s*((d 0) W)^2 + 4*A*N⁻¹*l^2*s*((d 0) W)^2 - 4*N*R*A⁻¹*R⁻¹*l^2*s*((d 1) W)^2 - 4*N*A⁻¹*l^2*s*((d 1) W)^2) * hRi

/-- 種類：補題（縮約ラグランジアンと全微分の項の角度独立性）。
    強さ：成分表示と球対称性の仮定からの導出。`L` と `B` は
    `N`、`A`、`R`、`W`、`ℓ` とその `∂_t`、`∂_x` 微分だけで書け、
    それらがすべて角度方向に定数であることを使う。
    仮定：球対称な座標の仮定、`W` と `ℓ` が角度方向に定数。
    結論：`∂_θ L = ∂_φ L = ∂_θ B = ∂_φ B = 0` -/
theorem lag_boundary_angle_independent {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R s c W l : S)
    (H : SphD d N A R s c) (W2 : d 2 W = 0) (W3 : d 3 W = 0)
    (l2 : d 2 l = 0) (l3 : d 3 l = 0) :
    d 2 (Lag (d 0) (d 1) N A R 0 W l) = 0
      ∧ d 3 (Lag (d 0) (d 1) N A R 0 W l) = 0
      ∧ d 2 (reductionBoundaryTerm d N A R) = 0
      ∧ d 3 (reductionBoundaryTerm d N A R) = 0 := by
  have key2 : ∀ f : S, d 2 f = 0 → d 2 (d 0 f) = 0 ∧ d 2 (d 1 f) = 0 := by
    intro f hf
    constructor
    · rw [H.comm 2 0 f, hf, map_zero]
    · rw [H.comm 2 1 f, hf, map_zero]
  have key3 : ∀ f : S, d 3 f = 0 → d 3 (d 0 f) = 0 ∧ d 3 (d 1 f) = 0 := by
    intro f hf
    constructor
    · rw [H.comm 3 0 f, hf, map_zero]
    · rw [H.comm 3 1 f, hf, map_zero]
  have hN2 := key2 N H.N2
  have hA2 := key2 A H.A2
  have hR2 := key2 R H.R2
  have hW2 := key2 W W2
  have hN3 := key3 N H.N3
  have hA3 := key3 A H.A3
  have hR3 := key3 R H.R3
  have hW3 := key3 W W3
  have hinv2 : ∀ f : S, f ≠ 0 → d 2 f = 0 → d 2 f⁻¹ = 0 := by
    intro f hf h2
    rw [CFT.Propagation.deriv_inv (d 2) f hf, h2]
    simp
  have hinv3 : ∀ f : S, f ≠ 0 → d 3 f = 0 → d 3 f⁻¹ = 0 := by
    intro f hf h3
    rw [CFT.Propagation.deriv_inv (d 3) f hf, h3]
    simp
  have hNi2 := key2 N⁻¹ (hinv2 N H.hN H.N2)
  have hAi2 := key2 A⁻¹ (hinv2 A H.hA H.A2)
  have hRi2 := key2 R⁻¹ (hinv2 R H.hR H.R2)
  have hNi3 := key3 N⁻¹ (hinv3 N H.hN H.N3)
  have hAi3 := key3 A⁻¹ (hinv3 A H.hA H.A3)
  have hRi3 := key3 R⁻¹ (hinv3 R H.hR H.R3)
  have hNN2 := key2 (d 0 N) hN2.1
  have hNA2 := key2 (d 0 A) hA2.1
  have hNR2 := key2 (d 0 R) hR2.1
  have hNW2 := key2 (d 0 W) hW2.1
  have hNN2' := key2 (d 1 N) hN2.2
  have hNA2' := key2 (d 1 A) hA2.2
  have hNR2' := key2 (d 1 R) hR2.2
  have hNW2' := key2 (d 1 W) hW2.2
  have hNN3 := key3 (d 0 N) hN3.1
  have hNA3 := key3 (d 0 A) hA3.1
  have hNR3 := key3 (d 0 R) hR3.1
  have hNW3 := key3 (d 0 W) hW3.1
  have hNN3' := key3 (d 1 N) hN3.2
  have hNA3' := key3 (d 1 A) hA3.2
  have hNR3' := key3 (d 1 R) hR3.2
  have hNW3' := key3 (d 1 W) hW3.2
  have hnum : ∀ i : Fin 4, d i (2 : S) = 0 :=
    fun i => CFT.Propagation.deriv_ofNat (d i) 2
  have h42 : d 2 (4 : S) = 0 := CFT.Propagation.deriv_ofNat (d 2) 4
  have h43 : d 3 (4 : S) = 0 := CFT.Propagation.deriv_ofNat (d 3) 4
  have hR22 : d 2 (R ^ 2)⁻¹ = 0 :=
    hinv2 (R ^ 2) (pow_ne_zero 2 H.hR) (by
      simp [Derivation.leibniz_pow, H.R2])
  have hR23 : d 3 (R ^ 2)⁻¹ = 0 :=
    hinv3 (R ^ 2) (pow_ne_zero 2 H.hR) (by
      simp [Derivation.leibniz_pow, H.R3])
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Lag, reductionBoundaryTerm, hnum 0, hnum 1, hnum 2, hnum 3,
      h42, h43, hR22, hR23, div_eq_mul_inv, Derivation.leibniz,
      CFT.Propagation.deriv_ofNat,
      hinv2 N H.hN H.N2, hinv2 A H.hA H.A2, hinv2 R H.hR H.R2,
      hinv3 N H.hN H.N3, hinv3 A H.hA H.A3, hinv3 R H.hR H.R3,
      hNi2.1, hNi2.2, hAi2.1, hAi2.2, hRi2.1, hRi2.2,
      hNi3.1, hNi3.2, hAi3.1, hAi3.2, hRi3.1, hRi3.2,
      hNN2.1, hNN2.2, hNA2.1, hNA2.2, hNR2.1, hNR2.2, hNW2.1, hNW2.2,
      hNN2'.1, hNN2'.2, hNA2'.1, hNA2'.2, hNR2'.1, hNR2'.2, hNW2'.1, hNW2'.2,
      hNN3.1, hNN3.2, hNA3.1, hNA3.2, hNR3.1, hNR3.2, hNW3.1, hNW3.2,
      hNN3'.1, hNN3'.2, hNA3'.1, hNA3'.2, hNR3'.1, hNR3'.2, hNW3'.1, hNW3'.2,
      Derivation.leibniz_pow, smul_eq_mul,
      CFT.Propagation.deriv_inv (d 2) N H.hN,
      CFT.Propagation.deriv_inv (d 2) A H.hA,
      CFT.Propagation.deriv_inv (d 2) R H.hR,
      CFT.Propagation.deriv_inv (d 3) N H.hN,
      CFT.Propagation.deriv_inv (d 3) A H.hA,
      CFT.Propagation.deriv_inv (d 3) R H.hR,
      H.N2, H.A2, H.R2, W2, l2, H.N3, H.A3, H.R3, W3, l3,
      hN2.1, hN2.2, hA2.1, hA2.2, hR2.1, hR2.2, hW2.1, hW2.2,
      hN3.1, hN3.2, hA3.1, hA3.2, hR3.1, hR3.2, hW3.1, hW3.2]

/-! ### 角度積分と係数 -/

/-- 種類：補題（角度積分）。
    強さ：角度によらない量 `c` に対する `∫sin θ dθ dφ = 4π`。
    密度が `sin θ` と角度によらない量の積であることは
    `density_eq_sin_mul_lag_add_boundary` と
    `lag_boundary_angle_independent` が与える。
    仮定：なし。
    結論：`∫₀^{2π}∫₀^π sin θ · c dθ dφ = 4πc` -/
theorem angle_integral_sin_mul_const (c : ℝ) :
    ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, sin θ * c
      = 4 * π * c := by
  have h := CFT.IX10Reduction.angle_integral_const_density c
  rw [← h]
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro θ _
  ring

/-- 種類：補題（縮約作用の係数）。
    強さ：角度積分の `4π` と作用の規格化 `1/(16πG)` の合成。
    仮定：`G ≠ 0`。
    結論：`(1/(16πG)) · 4πc = c/(4G)` -/
theorem reduced_action_coefficient (G c : ℝ) (hG : G ≠ 0) :
    1 / (16 * π * G) * (4 * π * c) = c / (4 * G) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### 第一変分の対応 -/

/-- 種類：定理（第一変分の対応）。
    強さ：抽象的な微分体の上。4 次元の密度 `s(L + B)` の変分は
    `s(δL + δB)` であり、`δL` は Euler–Lagrange 係数と境界項で書ける。
    仮定：`N`、`A`、`R` が 0 でなく、`∂_t` と `∂_x` が可換、`ℓ` が定数、
    変分 `δ` が `∂_t`、`∂_x` と可換で `ℓ` と `s` を変えない。
    結論：`δL` の表示と `δ(s(L + B)) = s(δL + δB)` -/
theorem first_variation_correspondence {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (δ : Derivation ℤ S S)
    (N A R s W l : S) (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hc : ∀ f, d 0 (d 1 f) = d 1 (d 0 f))
    (hl0 : d 0 l = 0) (hl1 : d 1 l = 0)
    (hδt : ∀ f, δ (d 0 f) = d 0 (δ f))
    (hδx : ∀ f, δ (d 1 f) = d 1 (δ f))
    (hδl : δ l = 0) (hδs : δ s = 0) :
    δ (Lag (d 0) (d 1) N A R 0 W l)
        = δ N * EN (d 0) (d 1) N A R 0 W l
          + δ A * EA (d 0) (d 1) N A R 0 W l
          + δ R * ER (d 0) (d 1) N A R 0 W l
          + δ W * EW (d 0) (d 1) N A R 0 W l
          + d 0 (Tht (d 0) (d 1) δ N A R 0 W l)
          + d 1 (Thx (d 0) (d 1) δ N A R 0 W l)
      ∧ δ (s * (Lag (d 0) (d 1) N A R 0 W l
            + reductionBoundaryTerm d N A R))
        = s * (δ (Lag (d 0) (d 1) N A R 0 W l)
            + δ (reductionBoundaryTerm d N A R)) := by
  constructor
  · have hvar := first_variation (d 0) (d 1) δ N A R 0 W l hN hA hR hc
      hδt hδx hl0 hl1 hδl
    rw [hvar]
    simp only [map_zero, zero_mul, add_zero]
  · simp only [map_add, Derivation.leibniz, smul_eq_mul, hδs, mul_zero,
      add_zero]

/-- 種類：組立て定理（第一変分が境界項だけになることと
    Euler–Lagrange 係数の消滅の同値、シフト 0 の形）。
    強さ：抽象的な微分体の上、ゲージ固定前。縮約ラグランジアンが
    4 次元の密度の角度積分であることは
    `density_eq_sin_mul_lag_add_boundary` と角度積分が与えるので、
    この同値は 4 次元の作用の第一変分についての主張として読める。
    仮定：`N`、`A`、`R` が 0 でなく、`∂_t` と `∂_x` が可換、`ℓ` が定数、
    変分の豊富さ（四つの場の変分の値を独立に実現する `δ` の存在。
    シフトの係数は現れないので豊富さは四つの場についてでよい）。
    結論：任意の変分で `δL` が境界項だけになることと、四つの
    Euler–Lagrange 係数 `E_N`、`E_A`、`E_R`、`E_W` の消滅は同値である -/
theorem first_variation_boundary_iff_el_reduced {S : Type*} [Field S]
    [CharZero S] (d : Fin 4 → Derivation ℤ S S) (N A R W l : S)
    (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hc : ∀ f, d 0 (d 1 f) = d 1 (d 0 f))
    (hl0 : d 0 l = 0) (hl1 : d 1 l = 0)
    (hrich : ∀ uN uA uR uW : S, ∃ δ : Derivation ℤ S S,
      (∀ f, δ (d 0 f) = d 0 (δ f)) ∧ (∀ f, δ (d 1 f) = d 1 (δ f)) ∧
        δ l = 0 ∧ δ N = uN ∧ δ A = uA ∧ δ R = uR ∧ δ W = uW) :
    (∀ δ : Derivation ℤ S S, (∀ f, δ (d 0 f) = d 0 (δ f)) →
        (∀ f, δ (d 1 f) = d 1 (δ f)) → δ l = 0 →
        δ (Lag (d 0) (d 1) N A R 0 W l) =
          d 0 (Tht (d 0) (d 1) δ N A R 0 W l) +
            d 1 (Thx (d 0) (d 1) δ N A R 0 W l)) ↔
      (EN (d 0) (d 1) N A R 0 W l = 0 ∧ EA (d 0) (d 1) N A R 0 W l = 0 ∧
        ER (d 0) (d 1) N A R 0 W l = 0 ∧ EW (d 0) (d 1) N A R 0 W l = 0) := by
  constructor
  · intro hbound
    have key : ∀ uN uA uR uW : S,
        uN * EN (d 0) (d 1) N A R 0 W l + uA * EA (d 0) (d 1) N A R 0 W l +
          uR * ER (d 0) (d 1) N A R 0 W l +
          uW * EW (d 0) (d 1) N A R 0 W l = 0 := by
      intro uN uA uR uW
      obtain ⟨δ, hδt, hδx, hδl, hδN, hδA, hδR, hδW⟩ := hrich uN uA uR uW
      have hvar := first_variation (d 0) (d 1) δ N A R 0 W l hN hA hR hc
        hδt hδx hl0 hl1 hδl
      rw [hbound δ hδt hδx hδl, hδN, hδA, hδR, hδW] at hvar
      simp only [map_zero, zero_mul, add_zero] at hvar
      linear_combination -hvar
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := key 1 0 0 0
      simpa using h1
    · have h1 := key 0 1 0 0
      simpa using h1
    · have h1 := key 0 0 1 0
      simpa using h1
    · have h1 := key 0 0 0 1
      simpa using h1
  · rintro ⟨hN', hA', hR', hW'⟩ δ hδt hδx hδl
    rw [first_variation (d 0) (d 1) δ N A R 0 W l hN hA hR hc
      hδt hδx hl0 hl1 hδl, hN', hA', hR', hW']
    simp

/-! ### 一様な場合：境界項で全微分が消える -/

/-- 種類：補題（一様で `W = 0` の縮約ラグランジアン）。
    強さ：成分表示への代入と整理。運動項は
    `−(AṘ² + 2RȦṘ)/N`、ポテンシャルは `NA(1 − ℓ²/R²)` である。
    仮定：`N`、`A`、`R` が `x` によらない。
    結論：`L` の一様な形 -/
theorem lag_homogeneous_zero {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R l : S)
    (hN1 : d 1 N = 0) (hA1 : d 1 A = 0) (hR1 : d 1 R = 0) :
    Lag (d 0) (d 1) N A R 0 0 l
      = 2 * (-(A * d 0 R ^ 2 + 2 * R * d 0 A * d 0 R) * N⁻¹
          + N * A * (1 - l ^ 2 * R⁻¹ ^ 2)) := by
  simp only [Lag, hN1, hA1, hR1, map_zero, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, neg_zero]
  ring

/-- 種類：組立て定理（一様な場合の密度は境界項込みで `sL`）。
    強さ：Gibbons–Hawking–York 境界項 `−2∂_t(√h K)` を加えた
    4 次元の密度は、全微分の残りなしに `s` と縮約ラグランジアンの積に
    等しい。球対称に縮約した重力の作用の密度が縮約ラグランジアンで
    与えられることの、一様な場合の厳密な形である。
    仮定：球対称な座標の仮定、`N`、`A`、`R` が `x` によらない。
    結論：境界項込みの密度 `= sL`（`W = 0`） -/
theorem density_with_ghy_eq_sin_mul_lag {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R s c l : S)
    (H : SphD d N A R s c)
    (hN1 : d 1 N = 0) (hA1 : d 1 A = 0) (hR1 : d 1 R = 0) :
    N * A * R ^ 2 * s
        * (Rsc d (giD N A R s) (GD d N A R s c)
          - l ^ 2 * CFT.Mini.Fsq (giD N A R s) (FT d 0 s))
      - 2 * d 0 (A * R ^ 2 * s * CFT.Reduction.Kext d N A R)
      = s * Lag (d 0) (d 1) N A R 0 0 l := by
  rw [CFT.Reduction.action_with_ghy d N A R s c l H hN1 hA1 hR1,
    lag_homogeneous_zero d N A R l hN1 hA1 hR1]

/-! ### 組立て定理：縮約の導出の全体 -/

/-- 種類：組立て定理（球対称の縮約の導出）。
    強さ：実数の上の密度と角度積分の恒等式の組立て。体積要素は計量の
    成分表示から、密度の `sin θ` との積への分解はスカラー曲率と
    Yang–Mills 不変量の計算から、角度積分の `4π` と係数 `1/(4G)`、
    `W = 0` での `U(Φ) = 2 − 2ℓ²/Φ` の形への接続、第一変分の対応までを
    一つの主張にまとめる。
    仮定：球対称な座標の仮定、`W` が角度方向に定数、`ℓ` が定数、
    `N`、`A`、`R`、`s` が正、`G`、`g` が 0 でなく `ℓ² = 4πG/g²`。
    入力として残るもの：計量と接続の成分表示そのもの、全微分の項を
    落とすか境界項で打ち消すかの境界条件、抽象的な導分の偏微分への同定、
    `(t, x)` 領域での積分、変分の豊富さの実関数での実現。
    結論：体積要素、密度の分解、角度独立性、角度積分、係数、
    `W = 0` でのディラトン重力の形、第一変分の対応 -/
theorem spherical_reduction_derivation
    (d : Fin 4 → Derivation ℤ ℝ ℝ) (N A R s c W G g l : ℝ)
    (H : SphD d N A R s c) (W2 : d 2 W = 0) (W3 : d 3 W = 0)
    (hl0 : d 0 l = 0) (hl1 : d 1 l = 0) (hl2 : d 2 l = 0) (hl3 : d 3 l = 0)
    (hNpos : 0 < N) (hApos : 0 < A) (hRpos : 0 < R) (hspos : 0 < s)
    (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    Real.sqrt (-Matrix.det (gD N A R s)) = N * A * R ^ 2 * s
      ∧ N * A * R ^ 2 * s
          * (Rsc d (giD N A R s) (GD d N A R s c)
            - l ^ 2 * CFT.Mini.Fsq (giD N A R s) (Fym d (Aym W s c)))
        = s * (Lag (d 0) (d 1) N A R 0 W l
            + reductionBoundaryTerm d N A R)
      ∧ d 2 (Lag (d 0) (d 1) N A R 0 W l
            + reductionBoundaryTerm d N A R) = 0
        ∧ d 3 (Lag (d 0) (d 1) N A R 0 W l
            + reductionBoundaryTerm d N A R) = 0
      ∧ (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
            sin θ * (Lag (d 0) (d 1) N A R 0 W l
              + reductionBoundaryTerm d N A R))
        = 4 * π * (Lag (d 0) (d 1) N A R 0 W l
            + reductionBoundaryTerm d N A R)
      ∧ 1 / (16 * π * G)
            * (4 * π * (Lag (d 0) (d 1) N A R 0 W l
              + reductionBoundaryTerm d N A R))
        = (Lag (d 0) (d 1) N A R 0 W l
            + reductionBoundaryTerm d N A R) / (4 * G)
      ∧ (W = 0 →
          1 / (16 * π * G) * (4 * π)
                * (N * A * R ^ 2 * Rsc d (giD N A R s) (GD d N A R s c))
              - N * A * (1 / (4 * g ^ 2) * (4 * π) * (R ^ 2)
                  * (2 / (R ^ 2) ^ 2))
            = N * A / (4 * G)
                * (R ^ 2 * CFT.JT.R2D d N A
                  + (-(N⁻¹ * (2 * R * d 0 R)) ^ 2
                      + (A⁻¹ * (2 * R * d 1 R)) ^ 2) / (2 * R ^ 2)
                  + CFT.JT.U l (R ^ 2))
              - CFT.JT.DivD d N A R / (2 * G)
            ∧ CFT.JT.U l (R ^ 2) = 2 - 2 * l ^ 2 / R ^ 2)
      ∧ ∀ δ : Derivation ℤ ℝ ℝ,
          (∀ f, δ (d 0 f) = d 0 (δ f)) →
          (∀ f, δ (d 1 f) = d 1 (δ f)) → δ l = 0 → δ s = 0 →
          δ (Lag (d 0) (d 1) N A R 0 W l)
              = δ N * EN (d 0) (d 1) N A R 0 W l
                + δ A * EA (d 0) (d 1) N A R 0 W l
                + δ R * ER (d 0) (d 1) N A R 0 W l
                + δ W * EW (d 0) (d 1) N A R 0 W l
                + d 0 (Tht (d 0) (d 1) δ N A R 0 W l)
                + d 1 (Thx (d 0) (d 1) δ N A R 0 W l)
            ∧ δ (s * (Lag (d 0) (d 1) N A R 0 W l
                  + reductionBoundaryTerm d N A R))
              = s * (δ (Lag (d 0) (d 1) N A R 0 W l)
                  + δ (reductionBoundaryTerm d N A R)) := by
  have hang := lag_boundary_angle_independent d N A R s c W l H W2 W3 hl2 hl3
  refine ⟨sqrt_neg_det_gD_of_pos N A R s hNpos hApos hRpos hspos,
    density_eq_sin_mul_lag_add_boundary d N A R s c W l H W2 W3,
    by rw [map_add, hang.1, hang.2.2.1, add_zero],
    by rw [map_add, hang.2.1, hang.2.2.2, add_zero],
    angle_integral_sin_mul_const _,
    reduced_action_coefficient G _ hG,
    fun _ => ⟨(CFT.IX10Reduction.spherical_reduction_density_phi
      N A R s c G g l H hG hg hl).1, rfl⟩,
    fun δ hδt hδx hδl hδs =>
      first_variation_correspondence d δ N A R s W l H.hN H.hA H.hR
        (fun f => H.comm 0 1 f) hl0 hl1 hδt hδx hδl hδs⟩

end CFT.SphericalReductionDerivation
