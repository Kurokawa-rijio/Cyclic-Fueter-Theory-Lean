/-
  重力波とゲージ場の混合の選択則、左不変な部分空間の上の Dirac 準位、
  端点 Dirac 方程式の limit-point 性の組立て

  * 混合の選択則:TT テンソルはヘリシティごとに表現 (j + 1, j − 1) と
    (j − 1, j + 1) に属し、次元は各 (n + 2)(n − 2)、合計 2(n² − 4)
    (n = 2j + 1)。量子数が異なる多重項の間の結合が消えること
    (不変性からの帰結)と、パリティが左右のヘリシティを入れ替える
    ことの同定は入力とし、その入力から結合のブロック対角性と、
    パリティ不変な帽子 f = 0 の上で左右のブロックが一致することを導く。
    表現の分解そのものと結合の強さはここでは扱わない。
  * Dirac 準位:左不変な枠の上で還元された作用素のスペクトルの全体
    (三重項 3/2 + λ、一重項 3/2 − 3λ)と、固有空間の特徴付け
    (λ ≠ 0 のとき三重項は一重項成分が消える断面、一重項はその張る
    直線)、単位四元数の上での枠の正規直交性。還元した作用素が
    S³ 上の Dirac 作用素の左不変な断面への制限であることの同定は
    入力として残る。
  * 端点:主要項 s^{∓κ} の対とその Wronskian、摂動を受けた大きい解の
    下からの評価 F² ≥ (9/16)s⁻¹ と L² でないこと。初期値に対する
    解の存在と、L² でない解の存在から limit point を結論する
    Weyl の交代定理は入力として型に明示する。
-/
import CFT.Unification.IdeaChecks
import CFT.Quantum.S3DiracReduction
import CFT.Quantum.DiracEndpointAsymptotics
import CFT.Spherical.CapNeckIntegrals

open Filter Topology intervalIntegral

namespace CFT.MixingLevelEndpoint

/-! ### 重力波とゲージ場の混合の選択則 -/

/-- 種類:組立て定理（TT テンソルの次元）。
    強さ:表現 (j + 1, j − 1) の次元 (2(j + 1) + 1)(2(j − 1) + 1) に対する
    実数の恒等式。TT テンソルがこの表現に属すること自体は入力である。
    仮定:なし（n = 2j + 1 と置く）。
    結論:ヘリシティごとの次元は (n + 2)(n − 2)、両ヘリシティの合計は
    2(n² − 4) で、n > 2 なら正である。 -/
theorem tt_dimension (j : ℝ) :
    (2 * (j + 1) + 1) * (2 * (j - 1) + 1) = (2 * j + 1 + 2) * (2 * j + 1 - 2) ∧
    2 * ((2 * (j + 1) + 1) * (2 * (j - 1) + 1)) = 2 * ((2 * j + 1) ^ 2 - 4) ∧
    (2 < 2 * j + 1 → 0 < 2 * ((2 * j + 1) ^ 2 - 4)) := by
  refine ⟨by ring, ?_, fun hn => by
    nlinarith [mul_pos (show (0:ℝ) < 2 * j + 1 - 2 by linarith)
      (show (0:ℝ) < 2 * j + 1 + 2 by linarith)]⟩
  have h := CFT.ID.id_tt_count (2 * j + 1)
  linear_combination h

/-- 種類:組立て定理（結合のブロック対角性）。
    強さ:有限個の量子数のラベルに対する実結合行列の主張。
    仮定:量子数が異なる多重項の間の結合は消える（背景の対称性のもとで
    異なる既約表現の間に不変な結合がないことの帰結として入力する）。
    結論:結合は量子数ごとに閉じ、(C x)_q = C_qq x_q。すなわち混合は
    同じ量子数の多重項の内部でのみ起こる。 -/
theorem coupling_block_diagonal {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : Matrix Q Q ℝ) (hC : ∀ q q', q ≠ q' → C q q' = 0)
    (x : Q → ℝ) (q : Q) :
    C.mulVec x q = C q q * x q := by
  simp only [Matrix.mulVec, Matrix.dotProduct]
  exact Finset.sum_eq_single q
    (fun b _ hb => by show C q b * x b = 0; rw [hC q b (Ne.symm hb)]; simp)
    (fun hq => absurd (Finset.mem_univ q) hq)

/-- 種類:組立て定理（パリティ不変性と左右ブロックの一致）。
    強さ:任意の実ベクトル空間 V の上の線形作用素に対する主張。
    左・右ヘリシティの部門はともに V と同定され、二次作用素は
    ブロック対角形 (M_L, M_R) をとる。
    仮定:作用素が左右の入れ替え（パリティ）と可換である。
    結論:M_L = M_R。パリティで不変な背景の上では、左右のヘリシティの
    混合ブロックに差は出ない。 -/
theorem parity_blocks_equal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ML MR : V →ₗ[ℝ] V)
    (h : (LinearMap.prodMap ML MR).comp
          ((LinearEquiv.prodComm ℝ V V).toLinearMap : V × V →ₗ[ℝ] V × V)
        = ((LinearEquiv.prodComm ℝ V V).toLinearMap : V × V →ₗ[ℝ] V × V).comp
          (LinearMap.prodMap ML MR)) :
    ML = MR := by
  ext v
  have hv := LinearMap.congr_fun h (v, 0)
  have h2 := congrArg Prod.snd hv
  simpa using h2.symm

/-- 種類:組立て定理（パリティと帽子 f = 0）。
    強さ:実パラメータ λ、f = 2λ − 1 に対する主張。
    仮定:f = 2λ − 1。
    結論:パリティ λ → 1 − λ は f → −f を与え、帽子 f = 0 は
    λ = 1/2 と同値でパリティ不変であり、ポテンシャル (1 − f²)² は
    パリティで不変である。 -/
theorem cap_parity (lam f : ℝ) (hf : f = 2 * lam - 1) :
    2 * (1 - lam) - 1 = -f ∧ (f = 0 ↔ lam = 1 / 2) ∧
    (1 - (-f) ^ 2) ^ 2 = (1 - f ^ 2) ^ 2 := by
  refine ⟨?_, ⟨fun h => by linarith, fun h => by linarith⟩,
    CFT.ID.id_even f⟩
  rw [hf]
  exact CFT.ID.id_parity lam

/-- 種類:組立て定理（左右の差の帽子での消滅）。
    強さ:実関数に対する主張。
    仮定:左右ヘリシティの差 D(f) がパリティで符号を変える
    （D(−f) = −D(f)）。
    結論:帽子 f = 0 の上で差は消える。 -/
theorem odd_difference_at_cap (D : ℝ → ℝ) (hodd : ∀ f, D (-f) = -D f) :
    D 0 = 0 := by
  have h := hodd 0
  simp only [neg_zero] at h
  linarith

/-- 種類:組立て定理（混合の選択則の連言）。
    強さ:上の各部品の連言。表現の分解、異なる量子数の間の結合の消滅、
    パリティの作用の同定、結合の強さは入力または未計算として残る。
    仮定:左右の差 D がパリティで符号を変えること。
    結論:TT テンソルの次元の合計 2(n² − 4)（n = 2j + 1）、帽子の
    パリティ不変性、帽子の上での左右の差の消滅。 -/
theorem mixing_selection_assembly (j lam : ℝ) (D : ℝ → ℝ)
    (hodd : ∀ f, D (-f) = -D f) :
    2 * ((2 * (j + 1) + 1) * (2 * (j - 1) + 1)) = 2 * ((2 * j + 1) ^ 2 - 4) ∧
    (2 * lam - 1 = 0 ↔ lam = 1 / 2) ∧ D 0 = 0 :=
  ⟨(tt_dimension j).2.1, (cap_parity lam (2 * lam - 1) rfl).2.1,
    odd_difference_at_cap D hodd⟩

/-! ### 左不変な部分空間の上の Dirac 準位 -/

/-- 左不変な断面の上で還元された Dirac 作用素
    −i(スピン接続の定数項 ⊗ 1 + ゲージ項) -/
noncomputable def reducedOp (lam : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (-Complex.I) • (Matrix.kroneckerMap (· * ·)
      ((3 / 2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + CFT.S3Dirac.gaugeTerm lam)

/-- 種類:組立て定理（還元した作用素の固有空間の特徴付け）。
    強さ:4 次元の左不変な部分空間（スピノル ⊗ アイソスピン）の全体に
    対する主張。還元した作用素が S³ 上の Dirac 作用素の制限である
    ことの同定は入力として残る。
    仮定:λ ≠ 0。
    結論:固有値 3/2 + λ の固有空間は一重項成分
    c = (v₀₁ − v₁₀)/2 が消える断面全体（三重項）、固有値 3/2 − 3λ の
    固有空間は一重項の張る直線であり、二つの準位は異なる。 -/
theorem reducedOp_eigenspaces (lam : ℂ) (hlam : lam ≠ 0)
    (v : Fin 2 × Fin 2 → ℂ) :
    ((reducedOp lam).mulVec v = (3 / 2 + lam) • v ↔
      (v (0, 1) - v (1, 0)) / 2 = 0) ∧
    ((reducedOp lam).mulVec v = (3 / 2 - 3 * lam) • v ↔
      v = ((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet) ∧
    (3 / 2 - 3 * lam : ℂ) ≠ 3 / 2 + lam := by
  have hspec := CFT.S3Dirac.reduced_dirac_spectrum lam v
  have hs01 : CFT.AlphaV.singlet (0, 1) = 1 := by
    simp [CFT.AlphaV.singlet]
  constructor
  · constructor
    · intro h
      rw [show (reducedOp lam).mulVec v =
          (3 / 2 + lam) • (v - ((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet)
            + (3 / 2 - 3 * lam) •
              (((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet) from hspec] at h
      have h01 := congrFun h (0, 1)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hs01] at h01
      have h4 : 4 * lam * ((v (0, 1) - v (1, 0)) / 2) = 0 := by
        linear_combination -h01
      rcases mul_eq_zero.mp h4 with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · exact absurd h'' hlam
      · exact h'
    · intro hc
      rw [show (reducedOp lam).mulVec v =
          (3 / 2 + lam) • (v - ((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet)
            + (3 / 2 - 3 * lam) •
              (((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet) from hspec,
        hc]
      simp
  constructor
  · constructor
    · intro h
      rw [show (reducedOp lam).mulVec v =
          (3 / 2 + lam) • (v - ((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet)
            + (3 / 2 - 3 * lam) •
              (((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet) from hspec] at h
      ext ij
      have hij := congrFun h ij
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hij
      have h4 : 4 * lam * (v ij
          - ((v (0, 1) - v (1, 0)) / 2) * CFT.AlphaV.singlet ij) = 0 := by
        linear_combination hij
      have hdiff : v ij
          - ((v (0, 1) - v (1, 0)) / 2) * CFT.AlphaV.singlet ij = 0 := by
        rcases mul_eq_zero.mp h4 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · norm_num at h''
          · exact absurd h'' hlam
        · exact h'
      simp only [Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mp hdiff
    · intro hv
      rw [hv, Matrix.mulVec_smul]
      have hsing := CFT.S3Dirac.level_singlet lam
      rw [show (reducedOp lam).mulVec CFT.AlphaV.singlet
          = (3 / 2 - 3 * lam) • CFT.AlphaV.singlet from hsing, smul_comm]
  · intro h
    apply hlam
    have h4 : 4 * lam = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h4 with h' | h'
    · norm_num at h'
    · exact h'

/-- 種類:組立て定理（単位四元数の上での左不変な枠）。
    強さ:四元数 q と枠 X_a(q) = q e_a に対する主張。
    仮定:|q|² = 1。
    結論:枠は S³ に接し、正規直交である。 -/
theorem frame_on_unit_sphere (q : Quaternion ℝ)
    (hq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) (a b : Fin 3) :
    (star q * (q * CFT.S3Dirac.e a)).re = 0 ∧
    (star (q * CFT.S3Dirac.e a) * (q * CFT.S3Dirac.e b)).re
      = if a = b then 1 else 0 := by
  refine ⟨CFT.S3Dirac.frame_tangent q a, ?_⟩
  rw [CFT.S3Dirac.frame_orthonormal q a b, hq, one_mul]

/-- 種類:組立て定理（準位の連言）。
    強さ:左不変な 4 次元の部分空間の全体に対する主張。S³ 上の
    Dirac 作用素との同定、定義域（H¹）と L² 状態空間への帰属は
    入力として残る。
    仮定:なし。
    結論:任意の断面に対するスペクトルの分解、一重項の準位
    3/2 − 3λ、三重項の代表の準位 3/2 + λ。 -/
theorem levels_assembly (lam : ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    (reducedOp lam).mulVec v
      = (3 / 2 + lam) • (v - ((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet)
        + (3 / 2 - 3 * lam) •
          (((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet) ∧
    (reducedOp lam).mulVec CFT.AlphaV.singlet
      = (3 / 2 - 3 * lam) • CFT.AlphaV.singlet ∧
    (reducedOp lam).mulVec CFT.AlphaV.upup
      = (3 / 2 + lam) • CFT.AlphaV.upup :=
  ⟨CFT.S3Dirac.reduced_dirac_spectrum lam v,
    CFT.S3Dirac.level_singlet lam, CFT.S3Dirac.level_triplet' lam⟩

/-! ### 端点 Dirac 方程式の limit-point 性 -/

/-- 種類:組立て定理（主要項の対と Wronskian）。
    強さ:端点 s = 0 の近くの動径方程式の主要項に対する主張。
    仮定:s > 0。
    結論:F = s^{−κ} は F′ + (κ/s)F = 0 を、G = s^κ は
    −G′ + (κ/s)G = 0 をみたし、Wronskian F′G − FG′ は −2κ/s である。 -/
theorem principal_pair (κ s : ℝ) (hs : 0 < s) :
    (HasDerivAt (fun s => s ^ (-κ)) (-κ * s ^ (-κ - 1)) s ∧
      -κ * s ^ (-κ - 1) + κ / s * s ^ (-κ) = 0) ∧
    (HasDerivAt (fun s => s ^ κ) (κ * s ^ (κ - 1)) s ∧
      -(κ * s ^ (κ - 1)) + κ / s * s ^ κ = 0) ∧
    (-κ * s ^ (-κ - 1)) * s ^ κ - s ^ (-κ) * (κ * s ^ (κ - 1))
      = -2 * κ / s := by
  refine ⟨CFT.AlphaIntegrals.endpoint_F κ s hs,
    CFT.AlphaIntegrals.endpoint_G κ s hs, ?_⟩
  have e1 : s ^ (-κ - 1) * s ^ κ = s⁻¹ := by
    rw [← Real.rpow_add hs, show -κ - 1 + κ = -1 by ring,
      Real.rpow_neg_one]
  have e2 : s ^ (-κ) * s ^ (κ - 1) = s⁻¹ := by
    rw [← Real.rpow_add hs, show -κ + (κ - 1) = -1 by ring,
      Real.rpow_neg_one]
  linear_combination (-κ) * e1 + (-κ) * e2

/-- 種類:組立て定理（大きい解の下からの評価）。
    強さ:摂動を受けた動径 Dirac 方程式
    F′ = −(κ/s)F + pG、G′ = (κ/s)G − qF の解に対する主張。
    仮定:κ ≥ 1/2、0 < δ ≤ 1、|p|, |q| ≤ B、Bδ ≤ 1/8、
    初期値 s^κ F(δ) = 1、s^κ G(δ) = 0。
    結論:0 < s ≤ δ で s^κ F(s) ≥ 3/4 かつ F(s)² ≥ (9/16)s⁻¹。
    すなわち主要項 s^{−κ} と同じ漸近形を持ち、κ ≥ 1/2 では
    L² でない側の評価を与える。 -/
theorem large_solution_lower (κ B δ : ℝ) (F G p q : ℝ → ℝ)
    (hκ : 1 / 2 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ s ∈ Set.Ioc 0 δ, |p s| ≤ B) (hq : ∀ s ∈ Set.Ioc 0 δ, |q s| ≤ B)
    (F' G' : ℝ → ℝ)
    (hF : ∀ s ∈ Set.Ioc 0 δ, HasDerivAt F (F' s) s)
    (hG : ∀ s ∈ Set.Ioc 0 δ, HasDerivAt G (G' s) s)
    (eF : ∀ s ∈ Set.Ioc 0 δ, F' s = -(κ / s) * F s + p s * G s)
    (eG : ∀ s ∈ Set.Ioc 0 δ, G' s = (κ / s) * G s - q s * F s)
    (hB : B * δ ≤ 1 / 8) (hx1 : CFT.Endpoint.xf κ F δ = 1)
    (hy0 : CFT.Endpoint.xf κ G δ = 0)
    (s : ℝ) (hs : s ∈ Set.Ioc 0 δ) :
    3 / 4 ≤ s ^ κ * F s ∧ (9 / 16) * s⁻¹ ≤ F s ^ 2 := by
  have hx := CFT.Endpoint.large_solution κ B δ F G p q hκ hδ0 hp hq F' G'
    hF hG eF eG hB hx1 hy0 s hs
  simp only [CFT.Endpoint.xf] at hx
  refine ⟨hx, ?_⟩
  have hs0 := hs.1
  have hs1 : s ≤ 1 := le_trans hs.2 hδ1
  have h2k : s ^ κ * s ^ κ ≤ s := by
    rw [← Real.rpow_add hs0]
    calc s ^ (κ + κ) ≤ s ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
      _ = s := Real.rpow_one s
  have hsq : (9 / 16 : ℝ) ≤ (s ^ κ * F s) ^ 2 := by nlinarith
  rw [mul_pow] at hsq
  rw [← div_eq_mul_inv, div_le_iff₀ hs0]
  nlinarith [sq_nonneg (F s), sq_nonneg (s ^ κ)]

/-- 種類:組立て定理（端点の limit-point 性）。
    強さ:摂動を受けた動径 Dirac 方程式の解に対する主張。
    仮定:κ ≥ 1/2、0 < δ ≤ 1、|p|, |q| ≤ B、Bδ ≤ 1/8、初期値
    s^κ F(δ) = 1、s^κ G(δ) = 0 をみたす解の存在（線形 ODE の
    標準定理による入力）、および L² でない解が存在すれば端点が
    limit point であること（Weyl の交代定理による入力。
    LimitPoint はその結論を表す命題）。
    結論:端点は limit point であり、大きい解は
    ∫_ε^δ F² → ∞ (ε → 0+) をみたし、置き換え x = s^κ F、
    y = s^κ G は x′ = p y、y′ = (2κ/s)y − q x をみたす。 -/
theorem endpoint_limit_point_assembly {LimitPoint : Prop}
    (κ B δ : ℝ) (F G p q : ℝ → ℝ)
    (hκ : 1 / 2 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ s ∈ Set.Ioc 0 δ, |p s| ≤ B) (hq : ∀ s ∈ Set.Ioc 0 δ, |q s| ≤ B)
    (F' G' : ℝ → ℝ)
    (hF : ∀ s ∈ Set.Ioc 0 δ, HasDerivAt F (F' s) s)
    (hG : ∀ s ∈ Set.Ioc 0 δ, HasDerivAt G (G' s) s)
    (eF : ∀ s ∈ Set.Ioc 0 δ, F' s = -(κ / s) * F s + p s * G s)
    (eG : ∀ s ∈ Set.Ioc 0 δ, G' s = (κ / s) * G s - q s * F s)
    (hB : B * δ ≤ 1 / 8) (hx1 : CFT.Endpoint.xf κ F δ = 1)
    (hy0 : CFT.Endpoint.xf κ G δ = 0)
    (hWeyl : (∃ F₀ : ℝ → ℝ,
        Tendsto (fun ε => ∫ s in ε..δ, F₀ s ^ 2) (𝓝[>] 0) atTop)
      → LimitPoint) :
    LimitPoint ∧
    Tendsto (fun ε => ∫ s in ε..δ, F s ^ 2) (𝓝[>] 0) atTop ∧
    ∀ s ∈ Set.Ioc 0 δ,
      HasDerivAt (fun t => t ^ κ * F t) (p s * (s ^ κ * G s)) s ∧
      HasDerivAt (fun t => t ^ κ * G t)
        ((2 * κ / s) * (s ^ κ * G s) - q s * (s ^ κ * F s)) s := by
  have hnotL2 := CFT.Endpoint.large_not_L2 κ B δ F G p q hκ hδ0 hδ1 hp hq
    F' G' hF hG eF eG hB hx1 hy0
  refine ⟨hWeyl ⟨F, hnotL2⟩, hnotL2, fun s hs => ?_⟩
  exact CFT.Endpoint.xy_system κ F G p q s hs.1 (F' s) (G' s)
    (hF s hs) (hG s hs) (eF s hs) (eG s hs)

end CFT.MixingLevelEndpoint
