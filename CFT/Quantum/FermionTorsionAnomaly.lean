/-
  命題 3：フェルミオンを入れたとき ― 捩れ、ホルスト項、SU(2) の大域アノマリー

  (A) 捩れは 0 でなくなる。ガンマ行列は H_ℂ から γ^μ = [[0, σ^μ], [σ̄^μ, 0]]（σ^μ = (1, σ_i)、σ̄^μ = (1, −σ_i)）。
      ディラック場とスピン接続の結合は {γ^c, [γ^a, γ^b]} を通るが、これは (a, b, c) について完全反対称で
          {γ^c, [γ^a, γ^b]} = −4i ε^{abcd} γ_d γ⁵            （数値照合：残差 0）
      なので、フェルミオンは接続のずれ（contorsion）の軸性の部分 A^d にだけ、軸性カレント J₅ を通じて結合する。
      ずれを K_{abc} = η_{ac}V_b − η_{bc}V_a + ε_{abcd}A^d（＋テンソル部分）と分けると、平らな背景での二次の部分は
          スカラー曲率 R → −6V² + 6A²，  ε^{abcd}R_{abcd}（ホルスト型 H）→ 24 V·A，  T∧T → 48 V·A
      （数値で係数を当てはめ、残差 1e-13）。一般の K で H = ½T∧T（ニー＝ヤンの恒等式の二次の部分、数値照合）。
  (B) ホルスト項の問題。重力の作用を R + H/(2γ) とすると（γ = ±i が自己双対）、V で停留させて V = A/γ、残りは
          6(γ² + 1)/γ² · A²                                   （`holst_effective`）
      で、γ = ±i（自己双対）でちょうど 0（`selfdual_degenerate`）。ミニマル結合の J₅·A の源があると捩れの方程式が
      解けない（J₅ = 0 を強制する）。自己双対の二次形式は 6(A − iV)² で、A + iV の方向を含まない
      （`selfdual_square`）。QG2 の「差はホルスト項で、捩れ 0 で消える」は捩れ 0 の範囲では正しいが、フェルミオンが
      あると破れる。
      直し方（この幾何の実条件から）：作用を自己双対の作用とその共役の平均（実部）にとる。二次の部分は
          ½(6(A − iV)² + 6(A + iV)²) = 6A² − 6V²              （`real_part_is_EC`）
      で Einstein–Cartan そのもの（ホルスト項は消える）。または、ホルスト項をニー＝ヤンの全微分 H − ½T∧T に
      置き換える（方程式は変わらない）。どちらでも A = −(源)/12 と解けて、捩れは軸性カレントに比例して 0 でない。
  (C) SU(2) の大域アノマリー（Weyl 二重項の数は偶数）。
      * スペクトル流：S³ の上のディラック作用素を D(λ) = 4S·(L + λT) + 3/2（L は S³ の左の角運動量、S はスピン、
        T は色、A = λθ、λ = c/2）と書くと、λ: 0 → 1（c: 0 → 2、巻き数 1 の大きなゲージ変換）で 0 を横切る準位は
        二重項あたりちょうど 1 本（j ≤ 3 で数値照合）。それはスピンと色の一重項の準位 3/2 − 3λ で、λ = ½（メロン）で
        0 になる（`singlet_level`）。
      * 色の中心 −1 ∈ SU(2) は小さなゲージ変換：単位四元数の道 cos t + u sin t（u² = −1）で 1 と −1 がつながる
        （`center_path`）。二重項には −1 として働くので、フェルミオンの数の偶奇 (−1)^F と一致し、ガウスの法則から
        物理的な状態では (−1)^F = 1。
      * 大きなゲージ変換 U はフェルミオンの数を N（二重項の数）だけずらすので U(−1)^F U⁻¹ = (−1)^N (−1)^F
        （`parity_shift`）。N が奇数なら U と (−1)^F は反交換し、U の固有状態で (−1)^F = 1 のものはない
        （`no_physical_state`）：物理的な状態が一つもない。よって N は偶数でなければならない。
      範囲：ガウスの法則を量子論で課すこと、U が固有値 χ ≠ 0 をもつこと（ユニタリ）を仮定する。
-/
import Mathlib

namespace CFT.FermionTA

open Complex Quaternion

/-! ### (B) ホルスト項と自己双対 -/

/-- 【B】L(v, a) = −6v² + 6a² + (12/γ)va を v = a/γ で停留させると 6(γ² + 1)/γ²·a² -/
theorem holst_effective (γ a : ℂ) (hγ : γ ≠ 0) :
    -12 * (a / γ) + 12 / γ * a = 0 ∧
      -6 * (a / γ) ^ 2 + 6 * a ^ 2 + 12 / γ * (a / γ) * a = 6 * (γ ^ 2 + 1) / γ ^ 2 * a ^ 2 := by
  constructor
  · field_simp <;> ring
  · field_simp <;> ring

/-- 【B】自己双対 γ = i では係数 γ² + 1 が 0 -/
theorem selfdual_degenerate : I ^ 2 + 1 = 0 := by
  rw [Complex.I_sq]
  ring

/-- 【B】自己双対の二次形式：−6v² + 6a² − 12i va = 6(a − iv)² -/
theorem selfdual_square (v a : ℂ) : -6 * v ^ 2 + 6 * a ^ 2 - 12 * I * v * a = 6 * (a - I * v) ^ 2 := by
  linear_combination (-6 * v ^ 2) * Complex.I_sq

/-- 【B】自己双対とその共役の平均は Einstein–Cartan：½(6(a − iv)² + 6(a + iv)²) = 6a² − 6v² -/
theorem real_part_is_EC (v a : ℂ) : (6 * (a - I * v) ^ 2 + 6 * (a + I * v) ^ 2) / 2 = 6 * a ^ 2 - 6 * v ^ 2 := by
  linear_combination (6 * v ^ 2) * Complex.I_sq

/-- 【B】Einstein–Cartan での解：6a²·2 + s = 0 の停留点は a = −s/12 -/
theorem ec_torsion_solution (s : ℝ) : 12 * (-s / 12) + s = 0 := by ring

/-! ### (C) 大域アノマリー -/

/-- 【C】スピンと色の一重項では S·T = −3/4（(S + T)² = 0、S² = T² = 3/4） -/
theorem singlet_ST : (0 - 3 / 4 - 3 / 4 : ℝ) / 2 = -3 / 4 := by norm_num

/-- 【C】一重項の準位 3/2 + 4λ(−3/4) = 3/2 − 3λ は λ = ½ でだけ 0 -/
theorem singlet_level (lam : ℝ) : 3 / 2 + 4 * lam * (-3 / 4) = 0 ↔ lam = 1 / 2 := by
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    norm_num

/-- 【C】中心 −1 は小さなゲージ変換：u² = −1、ū = −u なら q(t) = cos t + (sin t) u は単位で、q(π) = −1 -/
theorem center_path (u : ℍ[ℝ]) (hu : u * u = -1) (hstar : star u = -u) (t : ℝ) :
    (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u) * star (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u) = 1 ∧
      Real.cos Real.pi • (1 : ℍ[ℝ]) + Real.sin Real.pi • u = -1 := by
  constructor
  · have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hstarq : star (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u)
        = Real.cos t • (1 : ℍ[ℝ]) - Real.sin t • u := by
      simp only [star_add, Quaternion.star_smul, star_one, hstar, star_trivial, smul_neg,
        sub_eq_add_neg]
    rw [hstarq]
    have hexp : (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u)
        * (Real.cos t • (1 : ℍ[ℝ]) - Real.sin t • u)
        = (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : ℍ[ℝ]) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
        one_mul, mul_one, hu, smul_neg, neg_neg]
      module
    rw [hexp, hcs, one_smul]
  · simp [Real.cos_pi, Real.sin_pi]

/-- 【C】大きなゲージ変換は (−1)^F を (−1)^N 倍する：(−1)^{F+N} = (−1)^N (−1)^F、N が奇数なら −(−1)^F -/
theorem parity_shift (F N : ℕ) (hN : Odd N) : (-1 : ℤ) ^ (F + N) = -(-1 : ℤ) ^ F := by
  rw [pow_add, hN.neg_one_pow]
  ring

/-- 【C】U と P = (−1)^F が反交換（U P = −P U）なら、Pψ = ψ かつ Uψ = χψ（χ ≠ 0）をみたす ψ は 0 -/
theorem no_physical_state {V : Type*} [AddCommGroup V] [Module ℂ V] (U P : V →ₗ[ℂ] V)
    (hanti : ∀ v, U (P v) = -P (U v)) (ψ : V) (χ : ℂ) (hχ : χ ≠ 0)
    (hP : P ψ = ψ) (hU : U ψ = χ • ψ) : ψ = 0 := by
  have h1 : U (P ψ) = χ • ψ := by rw [hP, hU]
  have h2 : U (P ψ) = -(χ • ψ) := by rw [hanti, hU, map_smul, hP]
  have h3 : (2 * χ) • ψ = 0 := by
    have : χ • ψ = -(χ • ψ) := h1.symm.trans h2
    rw [mul_smul, two_smul]
    nth_rewrite 2 [this]
    rw [add_neg_cancel]
  rcases smul_eq_zero.mp h3 with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hχ)
  · exact h

end CFT.FermionTA
