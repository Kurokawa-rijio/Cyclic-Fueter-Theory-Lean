/-
  凸な内部空間の Dirac 核、WZW 準位の規約依存性、
  Schwarzian 状態密度の一般エネルギーでの熱力学と
  Laplace 変換の鞍点評価の橋。

  * 楕円体の第二基本形式の対角成分は主曲率の候補
    κ_i = a_i / N を与え、すべて正である。点ごとに主曲率が
    正なら、Lichnerowicz 型の等式を重み付き和の形で与えた
    とき、核の元は重みが正の点で消える。楕円体の族は
    その特殊化である。
  * 係数 c の規約のもとでは ℓ*² = c α′ かつ WZW 準位
    k = c であり、0 < c < 1 なら k は正の整数でない。
    Kaplunovsky 型の関係は c = 1/8 の分岐を与え、
    c = 1/4 の分岐とは同じ G, g, α′ に対して両立しない。
  * 厳密な状態密度の微分は鞍点だけでなく任意の E > 0 で
    4π²C coth x / x（x = 2π√(2CE)）であり、主要項との
    相対補正 2 / (e^{2x} − 1) は 1 / x 以下である。
    Laplace 変換の被積分関数は鞍点の指数
    a² / (4β) を中心とする Gauss 型の因子で抑えられる。
-/
import CFT.Unification.ClaimAssemblyVIIVIII
import CFT.Quantum.NeckDensityPhaseDegreeAssembly

open Real

namespace CFT.ConvexWzwDensity

/-! ### 楕円体の主曲率と重み付き Lichnerowicz 型の等式 -/

/-- 種類:組立て定理（第二基本形式の対角成分と主曲率の候補の同定）。
    強さ:II(v, v) = (Σ_j a_j v_j²) / N に対して座標方向の値
    II(e_i, e_i) が a_i / N に等しく正であることだけを述べる。
    e_i が主方向であること、Gauss 方程式、Lichnerowicz 公式
    そのものは含めない。
    仮定:すべての j で 0 < a j、0 < N。
    結論:II(e_i, e_i) = a_i / N で、これは正である。 -/
theorem ellipsoid_principal_curvature_pos {n : ℕ} (a : Fin n → ℝ)
    (N : ℝ) (ha : ∀ j, 0 < a j) (hN : 0 < N) (i : Fin n) :
    (∑ j, a j * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2) / N = a i / N
      ∧ 0 < (∑ j, a j * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2) / N := by
  have hsingle : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  refine ⟨?_, CFT.FixGauge.ellipsoid_II_pos a (Pi.single i (1 : ℝ) : Fin n → ℝ) N ha hN hsingle⟩
  rw [Finset.sum_eq_single i
    (fun j _ hji => by simp [Pi.single_apply, hji])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- 種類:組立て定理（点ごとのスカラー曲率の正値性から核の消去へ）。
    強さ:有限個の点に対する重み付き和の形で Lichnerowicz 型の
    等式を与える。各点のスカラー曲率の量は主曲率の候補
    κ j i の Σ_{i≠i'} κ j i κ j i' と置く。連続な内部空間上の
    積分への移行、Gauss 方程式による同定、Dpsi2・Npsi2・
    psi2 j がそれぞれ ‖Dψ‖²・‖∇ψ‖²・点ごとの |ψ|² である
    ことの同定は含めない。
    仮定:2 ≤ n、すべての j, i で 0 < κ j i、重み w j と
    psi2 j は非負、0 ≤ Npsi2、上記の等式と Dpsi2 = 0。
    結論:すべての j で w j * psi2 j = 0 であり、特に
    w j > 0 なら psi2 j = 0 である。 -/
theorem convex_weighted_no_massless {m n : ℕ}
    (κ : Fin m → Fin n → ℝ) (w psi2 : Fin m → ℝ)
    (hn : 2 ≤ n) (hκ : ∀ j i, 0 < κ j i)
    (hw : ∀ j, 0 ≤ w j) (hp : ∀ j, 0 ≤ psi2 j)
    (Dpsi2 Npsi2 : ℝ) (hN : 0 ≤ Npsi2)
    (hL : Dpsi2 = Npsi2 + ∑ j, w j
      * ((∑ i, ∑ i', if i = i' then (0 : ℝ) else κ j i * κ j i') / 4
        * psi2 j))
    (hD : Dpsi2 = 0) :
    ∀ j, w j * psi2 j = 0 ∧ (0 < w j → psi2 j = 0) := by
  have hscal : ∀ j, 0 < ∑ i, ∑ i',
      if i = i' then (0 : ℝ) else κ j i * κ j i' :=
    fun j => CFT.FixGauge.scal_pos_of_convex (κ j) (hκ j) hn
  have hterm : ∀ j ∈ Finset.univ, 0 ≤ w j
      * ((∑ i, ∑ i', if i = i' then (0 : ℝ) else κ j i * κ j i') / 4
        * psi2 j) := by
    intro j _
    exact mul_nonneg (hw j)
      (mul_nonneg (div_nonneg (hscal j).le (by norm_num)) (hp j))
  have hsum_nonneg : 0 ≤ ∑ j, w j
      * ((∑ i, ∑ i', if i = i' then (0 : ℝ) else κ j i * κ j i') / 4
        * psi2 j) :=
    Finset.sum_nonneg hterm
  have hsum : (∑ j, w j
      * ((∑ i, ∑ i', if i = i' then (0 : ℝ) else κ j i * κ j i') / 4
        * psi2 j)) = 0 := by
    rw [hD] at hL
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum
  intro j
  have hj := hzero j (Finset.mem_univ j)
  have hprod : ((∑ i, ∑ i', if i = i' then (0 : ℝ) else κ j i * κ j i')
      / 4) * (w j * psi2 j) = 0 := by
    linear_combination hj
  have hwpsi : w j * psi2 j = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · have hs := hscal j
      linarith
    · exact h
  refine ⟨hwpsi, fun hwj => ?_⟩
  rcases mul_eq_zero.mp hwpsi with h | h
  · linarith
  · exact h

/-- 種類:組立て定理（楕円体の族への特殊化）。
    強さ:各点 j の主曲率の候補を κ j i = a j i / N j と置く。
    これは第二基本形式の対角成分 II(e_i, e_i) に等しい
    （`ellipsoid_principal_curvature_pos`）。主方向であること、
    Gauss 方程式、Lichnerowicz 公式そのもの、積分への移行は
    含めない。
    仮定:2 ≤ n、すべての j, i で 0 < a j i、すべての j で
    0 < N j、重みと psi2 の非負性、重み付き Lichnerowicz 型の
    等式と Dpsi2 = 0。
    結論:すべての j で w j * psi2 j = 0 であり、w j > 0 なら
    psi2 j = 0 である。 -/
theorem ellipsoid_weighted_no_massless {m n : ℕ}
    (a : Fin m → Fin n → ℝ) (N w psi2 : Fin m → ℝ)
    (hn : 2 ≤ n) (ha : ∀ j i, 0 < a j i) (hN : ∀ j, 0 < N j)
    (hw : ∀ j, 0 ≤ w j) (hp : ∀ j, 0 ≤ psi2 j)
    (Dpsi2 Npsi2 : ℝ) (hNpsi : 0 ≤ Npsi2)
    (hL : Dpsi2 = Npsi2 + ∑ j, w j
      * ((∑ i, ∑ i', if i = i' then (0 : ℝ)
          else (a j i / N j) * (a j i' / N j)) / 4 * psi2 j))
    (hD : Dpsi2 = 0) :
    ∀ j, w j * psi2 j = 0 ∧ (0 < w j → psi2 j = 0) :=
  convex_weighted_no_massless (fun j i => a j i / N j) w psi2 hn
    (fun j i => div_pos (ha j i) (hN j)) hw hp Dpsi2 Npsi2 hNpsi hL hD

/-! ### WZW 準位と係数の規約 -/

/-- 種類:組立て定理（一般の係数 c に対する半径と準位）。
    強さ:G = c (g² / 4π) α′、R² = k α′、R² = 4πG / g² を
    仮定として与える。係数 c の規約の選択、弦理論の次元縮約、
    WZW 模型の半径と準位の関係そのものの導出は含めない。
    仮定:g ≠ 0、α′ ≠ 0、0 < c < 1 と上記の三つの等式。
    結論:4πG / g² = c α′、k = c で、k は正の整数ではない。 -/
theorem wzw_level_general_convention (G g k R c α' : ℝ)
    (hg : g ≠ 0) (hα : α' ≠ 0) (hc0 : 0 < c) (hc1 : c < 1)
    (hG : G = c * (g ^ 2 / (4 * π)) * α')
    (hRk : R ^ 2 = k * α')
    (hRell : R ^ 2 = 4 * π * G / g ^ 2) :
    4 * π * G / g ^ 2 = c * α' ∧ k = c
      ∧ ¬ ∃ m : ℕ, 0 < m ∧ (m : ℝ) = k := by
  have hell := CFT.Z38.ell_sq_eq G g c α' hg hG
  have hk : k = c := by
    apply CFT.Z38.wzw_level k c α' hα
    rw [← hRk, hRell, hell]
  refine ⟨hell, hk, ?_⟩
  rw [hk]
  exact CFT.Z38.wzw_obstruction c hc0 hc1

/-- 種類:組立て定理（Kaplunovsky 型の関係から c = 1/8 の分岐へ）。
    強さ:g² = 4κ² / α′ と κ² = 8πG から係数 1/8 の分岐を
    得ることだけを述べる。どちらの規約を採用するか、弦理論の
    次元縮約、WZW 模型の半径と準位の関係そのものの導出は
    含めない。
    仮定:g ≠ 0、α′ ≠ 0、κ² = 8πG、g² = 4κ² / α′、
    R² = k α′、R² = 4πG / g²。
    結論:4πG / g² = α′ / 8、k = 1 / 8 で、k は正の整数では
    ない。 -/
theorem kaplunovsky_wzw_level_eighth (G g k R κ α' : ℝ)
    (hg : g ≠ 0) (hα : α' ≠ 0)
    (hκ : κ ^ 2 = 8 * π * G)
    (hgk : g ^ 2 = 4 * κ ^ 2 / α')
    (hRk : R ^ 2 = k * α')
    (hRell : R ^ 2 = 4 * π * G / g ^ 2) :
    4 * π * G / g ^ 2 = α' / 8 ∧ k = 1 / 8
      ∧ ¬ ∃ m : ℕ, 0 < m ∧ (m : ℝ) = k := by
  have hG : G = (1 / 8) * (g ^ 2 / (4 * π)) * α' :=
    CFT.Z38.kaplunovsky G g κ α' hα hκ hgk
  obtain ⟨hell, hk, hobs⟩ := wzw_level_general_convention G g k R (1 / 8) α'
    hg hα (by norm_num) (by norm_num) hG hRk hRell
  refine ⟨by rw [hell]; ring, hk, hobs⟩

/-- 種類:組立て定理（二つの規約の両立不可能性）。
    強さ:同じ G, g, α′ に対して係数 1/4 の関係と
    Kaplunovsky 型の関係（係数 1/8 の分岐）は両立しない
    ことだけを述べる。どちらの規約が物理的に正しいかは
    含めない。
    仮定:g ≠ 0、α′ ≠ 0、G = (1/4)(g² / 4π) α′、
    κ² = 8πG、g² = 4κ² / α′。
    結論:矛盾する。 -/
theorem witten_kaplunovsky_conventions_exclusive (G g κ α' : ℝ)
    (hg : g ≠ 0) (hα : α' ≠ 0)
    (hG4 : G = (1 / 4) * (g ^ 2 / (4 * π)) * α')
    (hκ : κ ^ 2 = 8 * π * G)
    (hgk : g ^ 2 = 4 * κ ^ 2 / α') : False := by
  have h4 := CFT.Z38.ell_witten G g α' hg hG4
  have hG8 : G = (1 / 8) * (g ^ 2 / (4 * π)) * α' :=
    CFT.Z38.kaplunovsky G g κ α' hα hκ hgk
  have h8 := CFT.Z38.ell_ledger G g α' hg hG8
  rw [h4] at h8
  have : α' = 0 := by linarith
  exact hα this

/-- 種類:組立て定理（半径の二乗の一致から半径の一致へ）。
    強さ:非負の半径については二乗の一致が半径そのものの
    一致を与えることだけを述べる。首の半径が ℓ* に等しい
    という物理的な同定は含めない。
    仮定:0 ≤ R、0 ≤ ℓ、R² = ℓ²。
    結論:R = ℓ。 -/
theorem neck_radius_eq_of_sq_eq (R ℓ : ℝ)
    (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (h : R ^ 2 = ℓ ^ 2) : R = ℓ := by
  have hfact : (R - ℓ) * (R + ℓ) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfact with h1 | h1
  · linarith
  · have hR0 : R = 0 := by linarith
    have hℓ0 : ℓ = 0 := by linarith
    rw [hR0, hℓ0]

/-! ### Schwarzian 状態密度の一般エネルギーでの熱力学 -/

/-- 種類:組立て定理（任意のエネルギーでの厳密な逆温度と補正の評価）。
    強さ:S(E) = log sinh(2π√(2CE)) の微分が任意の E > 0 で
    4π²C coth x / x（x = 2π√(2CE)）になり、主要項
    4π²C / x 以上で、相対補正 2 / (e^{2x} − 1) が
    0 以上 1 / x 以下であることを示す。状態密度
    ρ ∝ sinh(2π√(2CE)) の形そのものと、その Laplace 変換が
    分配関数になることは入力であり、比例定数は微分で消える
    読み方である。
    仮定:C > 0、E > 0。
    結論:上記の微分の値、主要項との大小と等式、補正の評価。 -/
theorem ix29_general_energy_temperature (C E : ℝ)
    (hC : 0 < C) (hE : 0 < E) :
    HasDerivAt (fun e => Real.log (sinh (2 * π * Real.sqrt (2 * C * e))))
        (4 * π ^ 2 * C
          * (cosh (2 * π * Real.sqrt (2 * C * E))
            / sinh (2 * π * Real.sqrt (2 * C * E)))
          / (2 * π * Real.sqrt (2 * C * E))) E ∧
    4 * π ^ 2 * C / (2 * π * Real.sqrt (2 * C * E))
      ≤ 4 * π ^ 2 * C
          * (cosh (2 * π * Real.sqrt (2 * C * E))
            / sinh (2 * π * Real.sqrt (2 * C * E)))
          / (2 * π * Real.sqrt (2 * C * E)) ∧
    4 * π ^ 2 * C
          * (cosh (2 * π * Real.sqrt (2 * C * E))
            / sinh (2 * π * Real.sqrt (2 * C * E)))
          / (2 * π * Real.sqrt (2 * C * E))
      = 4 * π ^ 2 * C / (2 * π * Real.sqrt (2 * C * E))
          * (1 + 2 / (rexp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1)) ∧
    0 ≤ 2 / (rexp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1) ∧
    2 / (rexp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1)
      ≤ 1 / (2 * π * Real.sqrt (2 * C * E)) := by
  have hπ : (0 : ℝ) < π := pi_pos
  have hs : 0 < Real.sqrt (2 * C * E) := Real.sqrt_pos.2 (by positivity)
  have hx : 0 < 2 * π * Real.sqrt (2 * C * E) := by positivity
  have hderiv := CFT.FixDyn.micro_exact_deriv C E hC hE
  have hval : 2 * π * C * cosh (2 * π * Real.sqrt (2 * C * E))
        / (sinh (2 * π * Real.sqrt (2 * C * E)) * Real.sqrt (2 * C * E))
      = 4 * π ^ 2 * C
          * (cosh (2 * π * Real.sqrt (2 * C * E))
            / sinh (2 * π * Real.sqrt (2 * C * E)))
          / (2 * π * Real.sqrt (2 * C * E)) := by
    have hsh : sinh (2 * π * Real.sqrt (2 * C * E)) ≠ 0 :=
      (Real.sinh_pos_iff.2 hx).ne'
    have hs' : Real.sqrt (2 * C * E) ≠ 0 := hs.ne'
    have hπ' : π ≠ 0 := pi_ne_zero
    have hx' : 2 * π * Real.sqrt (2 * C * E) ≠ 0 := hx.ne'
    field_simp
    ring
  rw [hval] at hderiv
  have hbound := CFT.FixDyn.micro_exact_bound C
    (2 * π * Real.sqrt (2 * C * E)) hC hx
  have he : 0 < rexp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1 := by
    have h1 : 1 < rexp (2 * (2 * π * Real.sqrt (2 * C * E))) :=
      Real.one_lt_exp_iff.2 (by linarith)
    linarith
  have hcorr_nonneg :
      0 ≤ 2 / (rexp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1) := by
    positivity
  have hcorr_le :
      2 / (rexp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1)
        ≤ 1 / (2 * π * Real.sqrt (2 * C * E)) := by
    rw [div_le_div_iff₀ he hx]
    have hexp : 2 * (2 * π * Real.sqrt (2 * C * E)) + 1
        ≤ rexp (2 * (2 * π * Real.sqrt (2 * C * E))) :=
      Real.add_one_le_exp _
    nlinarith [hexp, hx]
  exact ⟨hderiv, hbound.1, hbound.2, hcorr_nonneg, hcorr_le⟩

/-- 種類:組立て定理（Laplace 変換の被積分関数の鞍点評価）。
    強さ:被積分関数 e^{−βE} sinh(a√E) が、鞍点の指数
    a² / (4β) と Gauss 型の因子
    e^{−β(√E − a / (2β))²} の積の半分以下であることを示す。
    Laplace 変換そのものの値、積分の収束、分配関数との同定は
    含めない。
    仮定:β > 0、E ≥ 0（a は任意の実数）。
    結論:上記の評価。 -/
theorem laplace_integrand_saddle_bound (β a E : ℝ)
    (hβ : 0 < β) (hE : 0 ≤ E) :
    rexp (-β * E) * sinh (a * Real.sqrt E)
      ≤ (1 / 2) * rexp (a ^ 2 / (4 * β))
          * rexp (-β * (Real.sqrt E - a / (2 * β)) ^ 2) := by
  have hsinh : sinh (a * Real.sqrt E) ≤ rexp (a * Real.sqrt E) / 2 := by
    rw [Real.sinh_eq]
    have hpos := exp_pos (-(a * Real.sqrt E))
    linarith
  have hsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hexp : a ^ 2 / (4 * β)
        + (-β * (Real.sqrt E - a / (2 * β)) ^ 2)
      = -β * E + a * Real.sqrt E := by
    field_simp
    linear_combination (-16 * β ^ 4) * hsq
  have hR : (1 / 2) * rexp (a ^ 2 / (4 * β))
        * rexp (-β * (Real.sqrt E - a / (2 * β)) ^ 2)
      = rexp (-β * E) * (rexp (a * Real.sqrt E) / 2) := by
    have h1 : (1 / 2) * rexp (a ^ 2 / (4 * β))
          * rexp (-β * (Real.sqrt E - a / (2 * β)) ^ 2)
        = (1 / 2) * (rexp (a ^ 2 / (4 * β))
            * rexp (-β * (Real.sqrt E - a / (2 * β)) ^ 2)) := by ring
    rw [h1, ← Real.exp_add, hexp, Real.exp_add]
    ring
  rw [hR]
  exact mul_le_mul_of_nonneg_left hsinh (exp_pos _).le

/-- 種類:組立て定理（温度で書いた鞍点評価と指数の一致）。
    強さ:a = 2π√(2C)、β = 1 / T の場合に鞍点の指数が
    2π²CT になることと、被積分関数の評価を合わせる。
    Laplace 変換そのものの値、積分の収束、分配関数との同定は
    含めない。
    仮定:C > 0、T > 0、E ≥ 0。
    結論:e^{−E/T} sinh(2π√(2C) √E) は
    (1/2) e^{2π²CT} e^{−(1/T)(√E − π√(2C) T)²} 以下である。 -/
theorem ix29_laplace_saddle_bound_at_temperature (C T E : ℝ)
    (hC : 0 < C) (hT : 0 < T) (hE : 0 ≤ E) :
    rexp (-(1 / T) * E) * sinh (2 * π * Real.sqrt (2 * C) * Real.sqrt E)
      ≤ (1 / 2) * rexp (2 * π ^ 2 * C * T)
          * rexp (-(1 / T)
              * (Real.sqrt E - π * Real.sqrt (2 * C) * T) ^ 2) := by
  have hbound := laplace_integrand_saddle_bound (1 / T)
    (2 * π * Real.sqrt (2 * C)) E (by positivity) hE
  have hexp : (2 * π * Real.sqrt (2 * C)) ^ 2 / (4 * (1 / T))
      = 2 * π ^ 2 * C * T := by
    have hl := CFT.Thermo.laplace_exponent C (1 / T) hC.le (by positivity)
    rw [hl]
    have hT' : T ≠ 0 := hT.ne'
    field_simp
  have hcenter : 2 * π * Real.sqrt (2 * C) / (2 * (1 / T))
      = π * Real.sqrt (2 * C) * T := by
    have hT' : T ≠ 0 := hT.ne'
    field_simp
    ring
  rw [hexp, hcenter] at hbound
  exact hbound

end CFT.ConvexWzwDensity
