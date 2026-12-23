/-
  首のミニ超空間、反転対称性、物質の保存則と拘束伝播、球対称な理論の入口

  Kantowski–Sachs 型のミニ超空間では、運動量で書いた拘束は `p_r` について
  1 次であり、ラプスの変分から出る運動項とポテンシャルの等式のもとで
  見出しの形になる。`W = 0` の部分では `σ = a²r/2`、`θ = -(r + ℓ²/r)/2`
  に対して分離した Hamilton–Jacobi 解 `S = kσ + κθ` が拘束をみたすのは
  `kκ = 4c²` のときに限られ（非退化な点で）、平面波
  `Ψ(σ, θ) = exp(i(kσ + κθ))` は平坦な 2 次元の Klein–Gordon 方程式
  `∂_σ∂_θΨ = -4c²Ψ` をみたす。ここで演算子の順序は `∂_σ∂_θ` という
  形そのものとして定義に置く。反転 `r → ℓ²/r`、`a → ar/ℓ` は `σ`、`θ` を
  不変にし、`θ ≤ -ℓ` で等号は首 `r = ℓ` のときだけである。首でない点では
  二つの枝 `r` と `ℓ²/r` が同じ `θ` を持ち、任意の関数は反転について偶な
  部分と奇な部分に分解する。`W` のポテンシャルは `W = 0` で逆さの振動子
  である。

  反転の古典的な作用については、運動項とポテンシャルのスケーリングを
  ラプスの取り直し `N → Nℓ³/r³` と合成すると、作用の密度は符号だけが
  変わる。したがって拘束の零点と、符号の変わった変分方程式の解は保たれる。
  Reissner–Nordström の関数は反転で正の因子倍になり、二つの地平線の零点は
  入れ替わる。`W ≠ 0` ではポテンシャルのスケーリングは一般に成り立たず、
  差は `W²(2 - W²)` に比例する形で正確に書ける（`W² = 2` では偶然に
  一致する）。

  物質の源 `A`、`B`、`D` については、保存則と拘束の伝播は、場の方程式の
  もとで同値である。保存則は物質の中身によらず拘束を時間発展で保ち、
  Yang–Mills の源は保存則をみたす。フェルミオンの源が保存則をみたすことは
  ここでは仮定として型に明示する範囲にとどめ、成分での確認は含めない。

  球対称な理論の入口については、三つの運動方程式に加えて、正準形式の
  質量恒等式、量子の方程式の Hamilton 恒等式、有名な方程式（RN）、
  Dirac 場の数保存、熱力学の温度の規則、ダンベルの Bogomolny 恒等式、
  接合の位置の同定を一つの定理に束ねる。モジュールを一つにまとめて
  読み込むこと自体は import の構成であり、定理の主張ではない。
-/
import CFT.SphericalTheory
import CFT.Foundations.ClaimAssembly

open Real

namespace CFT.XV9KIXV23XV29Assembly

/-- 分離した Hamilton–Jacobi 解が `W = 0` の拘束をみたす条件は
    `kκ = 4c²` であり、非退化な点では同値である。 -/
theorem ks_hj_iff (a r k κ l c : ℝ) (hr : r ≠ 0)
    (hne : a * (1 - l ^ 2 / r ^ 2) ≠ 0) :
    -(k * a * r) * (k * a ^ 2 / 2 - κ * (1 - l ^ 2 / r ^ 2) / 2) / (2 * r)
        + a * (k * a * r) ^ 2 / (4 * r ^ 2)
      = c ^ 2 * a * (1 - l ^ 2 / r ^ 2) ↔ k * κ = 4 * c ^ 2 := by
  rw [CFT.KS.ks_hj a r k κ l hr]
  constructor
  · intro h
    have h0 : (k * κ - 4 * c ^ 2) * (a * (1 - l ^ 2 / r ^ 2) / 4) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact absurd (by linarith : a * (1 - l ^ 2 / r ^ 2) = 0) hne
  · intro h
    linear_combination (a * (1 - l ^ 2 / r ^ 2) / 4) * h

/-- 平面波 `exp(i(kσ + κθ))` の `θ` 微分と、その `σ` 微分。
    `kκ = 4c²` のとき `∂_σ∂_θΨ = -4c²Ψ` である。 -/
theorem ks_kg_plane_wave (k κ c σ θ : ℝ) (h : k * κ = 4 * c ^ 2) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((k * σ + κ * t : ℝ) : ℂ)))
        (Complex.I * κ * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ))) θ
      ∧ HasDerivAt
          (fun s : ℝ => Complex.I * κ
            * Complex.exp (Complex.I * ((k * s + κ * θ : ℝ) : ℂ)))
          (-(4 * c ^ 2 : ℂ)
            * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ))) σ := by
  have hderiv : ∀ (u v : ℝ) (w : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((u + v * t : ℝ) : ℂ)))
        (Complex.I * v * Complex.exp (Complex.I * ((u + v * w : ℝ) : ℂ))) w := by
    intro u v w
    have hinner : HasDerivAt (fun z : ℂ => Complex.I * ((u : ℂ) + (v : ℂ) * z))
        (Complex.I * v) (w : ℂ) := by
      have h1 := ((hasDerivAt_id (w : ℂ)).const_mul (v : ℂ)).const_add (u : ℂ)
      have h2 := h1.const_mul Complex.I
      simpa using h2
    have h3 := ((Complex.hasDerivAt_exp _).comp (w : ℂ) hinner).comp_ofReal
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((u : ℂ) + (v : ℂ) * (t : ℂ))))
        = fun t : ℝ => Complex.exp (Complex.I * ((u + v * t : ℝ) : ℂ)) := by
      funext t
      congr 1
      push_cast
      ring
    convert h3 using 1
    · funext t
      congr 1
      push_cast
      ring
    · push_cast
      ring
  constructor
  · exact hderiv (k * σ) κ θ
  · have h1 := (hderiv (κ * θ) k σ).const_mul (Complex.I * κ)
    have hfun : (fun s : ℝ => Complex.I * κ
          * Complex.exp (Complex.I * ((κ * θ + k * s : ℝ) : ℂ)))
        = fun s : ℝ => Complex.I * κ
          * Complex.exp (Complex.I * ((k * s + κ * θ : ℝ) : ℂ)) := by
      funext s
      congr 2
      congr 1
      push_cast
      ring
    rw [hfun] at h1
    convert h1 using 1
    have h' : (k : ℂ) * κ = 4 * c ^ 2 := by exact_mod_cast h
    have e : κ * θ + k * σ = k * σ + κ * θ := by ring
    rw [e]
    rw [show Complex.I * κ * (Complex.I * k
          * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ)))
        = -((k : ℂ) * κ)
          * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ)) from by
      rw [show Complex.I * κ * (Complex.I * k
            * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ)))
          = (Complex.I * Complex.I) * (((k : ℂ) * κ)
            * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ))) by ring,
        Complex.I_mul_I]
      ring, h']

/-- 任意の関数は反転 `x → ℓ²/x` について偶な部分と奇な部分に分解する。 -/
theorem inversion_even_odd (l : ℝ) (hl : l ≠ 0) (f : ℝ → ℝ) :
    ∃ e o : ℝ → ℝ,
      (∀ x : ℝ, x ≠ 0 → e (l ^ 2 / x) = e x)
        ∧ (∀ x : ℝ, x ≠ 0 → o (l ^ 2 / x) = -o x)
        ∧ ∀ x : ℝ, f x = e x + o x := by
  refine ⟨fun x => (f x + f (l ^ 2 / x)) / 2,
    fun x => (f x - f (l ^ 2 / x)) / 2, ?_, ?_, fun x => by ring⟩
  · intro x hx
    have hinv : l ^ 2 / (l ^ 2 / x) = x := by field_simp
    dsimp only
    rw [hinv]
    ring
  · intro x hx
    have hinv : l ^ 2 / (l ^ 2 / x) = x := by field_simp
    dsimp only
    rw [hinv]
    ring

/-- `W` のポテンシャルは `W = 0` の近くで下がり、逆さの振動子である。 -/
theorem ks_inverted_lt (W l : ℝ) (hl : l ≠ 0) (hW : W ≠ 0) (hW2 : W ^ 2 < 2) :
    l ^ 2 * (1 - W ^ 2) ^ 2 < l ^ 2 := by
  have e : l ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2 = l ^ 2 * W ^ 2 * (2 - W ^ 2) := by ring
  have hpos : 0 < l ^ 2 * W ^ 2 * (2 - W ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hl) (sq_pos_of_ne_zero hW)) (by linarith)
  linarith

/-- XV.9-K の組立て：拘束（`p_r` について 1 次、係数は `cṙ`）、
    `W = 0` での Hamilton–Jacobi と Klein–Gordon、反転の不変性と折り目、
    二つの枝と偶奇の境界条件、`W` 方向の逆さの振動子、RN の内部。
    残る入力は、ラプスの変分から出る運動項とポテンシャルの等式
    `hkin`（拘束の同定）と、演算子の順序を `∂_σ∂_θ` と置く定義である。
    RN の内部に関する先行研究の有無は含めない。 -/
theorem xv9k_ks_minisuperspace (a r ad rd W Wd c l k κ : ℝ)
    (hr : 0 < r) (ha : a ≠ 0) (hl : 0 < l) (hkκ : k * κ = 4 * c ^ 2)
    (hkin : -a * rd ^ 2 - 2 * r * ad * rd + 2 * l ^ 2 * a * Wd ^ 2
      = a * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)) :
    (-(-2 * c * r * rd) * (-2 * c * (a * rd + r * ad)) / (2 * r)
        + a * (-2 * c * r * rd) ^ 2 / (4 * r ^ 2)
        + (4 * c * l ^ 2 * a * Wd) ^ 2 / (8 * l ^ 2 * a)
      = c ^ 2 * a * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2))
      ∧ (∃ α β : ℝ, α = c * rd ∧ ∀ pr : ℝ,
          -(-2 * c * r * rd) * pr / (2 * r)
              + a * (-2 * c * r * rd) ^ 2 / (4 * r ^ 2)
              + (4 * c * l ^ 2 * a * Wd) ^ 2 / (8 * l ^ 2 * a)
            = α * pr + β)
      ∧ (a * (1 - l ^ 2 / r ^ 2) ≠ 0 →
          (-(k * a * r) * (k * a ^ 2 / 2 - κ * (1 - l ^ 2 / r ^ 2) / 2) / (2 * r)
              + a * (k * a * r) ^ 2 / (4 * r ^ 2)
            = c ^ 2 * a * (1 - l ^ 2 / r ^ 2) ↔ k * κ = 4 * c ^ 2))
      ∧ (∀ σ θ : ℝ,
          HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((k * σ + κ * t : ℝ) : ℂ)))
              (Complex.I * κ * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ))) θ
            ∧ HasDerivAt
                (fun s : ℝ => Complex.I * κ
                  * Complex.exp (Complex.I * ((k * s + κ * θ : ℝ) : ℂ)))
                (-(4 * c ^ 2 : ℂ)
                  * Complex.exp (Complex.I * ((k * σ + κ * θ : ℝ) : ℂ))) σ)
      ∧ ((a * r / l) ^ 2 * (l ^ 2 / r) / 2 = a ^ 2 * r / 2
          ∧ -(l ^ 2 / r + l ^ 2 / (l ^ 2 / r)) / 2 = -(r + l ^ 2 / r) / 2)
      ∧ (-(r + l ^ 2 / r) / 2 ≤ -l
          ∧ (-(r + l ^ 2 / r) / 2 = -l ↔ r = l))
      ∧ ((r ≠ l → l ^ 2 / r ≠ r
            ∧ -(l ^ 2 / r + l ^ 2 / (l ^ 2 / r)) / 2 = -(r + l ^ 2 / r) / 2)
          ∧ ∀ f : ℝ → ℝ, ∃ e o : ℝ → ℝ,
              (∀ x : ℝ, x ≠ 0 → e (l ^ 2 / x) = e x)
                ∧ (∀ x : ℝ, x ≠ 0 → o (l ^ 2 / x) = -o x)
                ∧ ∀ x : ℝ, f x = e x + o x)
      ∧ (l ^ 2 * (1 - W ^ 2) ^ 2 = l ^ 2 - 2 * l ^ 2 * W ^ 2 + l ^ 2 * W ^ 4
          ∧ -2 * l ^ 2 < 0
          ∧ (W ≠ 0 → W ^ 2 < 2 → l ^ 2 * (1 - W ^ 2) ^ 2 < l ^ 2))
      ∧ ∀ M : ℝ, (1 - 2 * M / r + l ^ 2 / r ^ 2)
          + r * (2 * M / r ^ 2 - 2 * l ^ 2 / r ^ 3) = 1 - l ^ 2 / r ^ 2 := by
  refine ⟨?_, ?_, fun hne => ks_hj_iff a r k κ l c hr.ne' hne,
    fun σ θ => ks_kg_plane_wave k κ c σ θ hkκ,
    ⟨CFT.KS.ks_inversion_sigma a r l hr.ne' hl.ne',
      CFT.KS.ks_inversion_theta r l hr.ne' hl.ne'⟩,
    ⟨CFT.KS.ks_fold_le r l hr, CFT.KS.ks_fold_eq r l hr, ?_⟩,
    ⟨?_, fun f => inversion_even_odd l hl.ne' f⟩,
    ⟨CFT.KS.ks_inverted W l, by nlinarith [sq_pos_of_ne_zero hl.ne'],
      fun hW hW2 => ks_inverted_lt W l hl.ne' hW hW2⟩,
    fun M => CFT.KS.ks_rn r M l hr.ne'⟩
  · rw [CFT.KS.ks_hamiltonian a r ad rd Wd c l hr.ne' ha hl.ne', hkin]
    ring
  · refine ⟨c * rd,
      a * (-2 * c * r * rd) ^ 2 / (4 * r ^ 2)
        + (4 * c * l ^ 2 * a * Wd) ^ 2 / (8 * l ^ 2 * a), rfl, fun pr => ?_⟩
    have hr' := hr.ne'
    have hl' := hl.ne'
    field_simp
    ring
  · intro h
    rw [h]
    have hl' := hl.ne'
    field_simp
    ring
  · intro hne
    refine ⟨?_, CFT.KS.ks_inversion_theta r l hr.ne' hl.ne'⟩
    intro hcontra
    apply hne
    rw [div_eq_iff hr.ne'] at hcontra
    have h2 : l ^ 2 = r ^ 2 := by linear_combination hcontra
    have hfactor : (r - l) * (r + l) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp hfactor with h3 | h3
    · linarith
    · linarith [hr, hl]

/-- ラプスを取り直した反転のもとで、作用の密度は符号だけが変わる。 -/
theorem inversion_density_sign (a r ad rd l N : ℝ)
    (hr : r ≠ 0) (hl : l ≠ 0) (hN : N ≠ 0) :
    (-(a * r / l) * (-(l ^ 2 * rd / r ^ 2)) ^ 2
        - 2 * (l ^ 2 / r) * ((ad * r + a * rd) / l) * (-(l ^ 2 * rd / r ^ 2)))
        / (N * l ^ 3 / r ^ 3)
      + (N * l ^ 3 / r ^ 3) * ((a * r / l) * (1 - l ^ 2 / (l ^ 2 / r) ^ 2))
    = -((-a * rd ^ 2 - 2 * r * ad * rd) / N + N * (a * (1 - l ^ 2 / r ^ 2))) := by
  rw [CFT.ID.id_inv_kinetic a r ad rd l hr hl,
    CFT.ID.id_inv_potential a r l hr hl]
  field_simp
  ring

/-- RN の関数は反転で因子 `r²/ℓ²` 倍になり、零点は入れ替わる。 -/
theorem rn_inversion (r M l : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) :
    (1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2)
      = (r ^ 2 / l ^ 2) * (1 - 2 * M / r + l ^ 2 / r ^ 2)
    ∧ ((1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2) = 0
      ↔ (1 - 2 * M / r + l ^ 2 / r ^ 2) = 0) := by
  have hscale : (1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2)
      = (r ^ 2 / l ^ 2) * (1 - 2 * M / r + l ^ 2 / r ^ 2) := by
    field_simp
    ring
  refine ⟨hscale, ?_⟩
  rw [hscale]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exfalso
      exact (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hl)) h1
    · exact h1
  · intro h
    rw [h, mul_zero]

/-- `W ≠ 0` でのポテンシャルのスケーリングのずれの正確な形。
    ずれは `W²(2 - W²)` に比例し、`W² = 2` では偶然に消える。 -/
theorem inversion_potential_W (a r W l : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) :
    (a * r / l) * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / (l ^ 2 / r) ^ 2)
        - (-(r ^ 3 / l ^ 3) * (a * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)))
      = (a * r / l) * (1 + r ^ 2 / l ^ 2) * (W ^ 2 * (2 - W ^ 2)) := by
  field_simp
  ring

/-- XV.9-I の組立て：運動項とポテンシャルのスケーリング、ラプスの
    取り直しによる作用の符号反転、解（拘束の零点と変分方程式）が
    解に写ること、地平線の入れ替え、`W ≠ 0` で成り立たないことの
    正確な形。`sl(2, ℝ)` との関係は、問いとして立たないという
    判断であり、定理の主張には含めない。 -/
theorem xv9i_inversion_action (a r ad rd l W : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) :
    (-(a * r / l) * (-(l ^ 2 * rd / r ^ 2)) ^ 2
        - 2 * (l ^ 2 / r) * ((ad * r + a * rd) / l) * (-(l ^ 2 * rd / r ^ 2))
      = -(l ^ 3 / r ^ 3) * (-a * rd ^ 2 - 2 * r * ad * rd))
    ∧ ((a * r / l) * (1 - l ^ 2 / (l ^ 2 / r) ^ 2)
      = -(r ^ 3 / l ^ 3) * (a * (1 - l ^ 2 / r ^ 2)))
    ∧ (∀ N : ℝ, N ≠ 0 →
        (-(a * r / l) * (-(l ^ 2 * rd / r ^ 2)) ^ 2
            - 2 * (l ^ 2 / r) * ((ad * r + a * rd) / l) * (-(l ^ 2 * rd / r ^ 2)))
            / (N * l ^ 3 / r ^ 3)
          + (N * l ^ 3 / r ^ 3) * ((a * r / l) * (1 - l ^ 2 / (l ^ 2 / r) ^ 2))
        = -((-a * rd ^ 2 - 2 * r * ad * rd) / N
            + N * (a * (1 - l ^ 2 / r ^ 2))))
    ∧ (∀ N : ℝ, N ≠ 0 →
        ((-(a * r / l) * (-(l ^ 2 * rd / r ^ 2)) ^ 2
            - 2 * (l ^ 2 / r) * ((ad * r + a * rd) / l) * (-(l ^ 2 * rd / r ^ 2)))
            / (N * l ^ 3 / r ^ 3)
          + (N * l ^ 3 / r ^ 3) * ((a * r / l) * (1 - l ^ 2 / (l ^ 2 / r) ^ 2)) = 0
        ↔ (-a * rd ^ 2 - 2 * r * ad * rd) / N
            + N * (a * (1 - l ^ 2 / r ^ 2)) = 0))
    ∧ (∀ D : ℝ → ℝ, (∀ v : ℝ, -D v = 0) ↔ ∀ v : ℝ, D v = 0)
    ∧ (∀ M : ℝ,
        (1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2)
          = (r ^ 2 / l ^ 2) * (1 - 2 * M / r + l ^ 2 / r ^ 2)
        ∧ ((1 - 2 * M / (l ^ 2 / r) + l ^ 2 / (l ^ 2 / r) ^ 2) = 0
          ↔ (1 - 2 * M / r + l ^ 2 / r ^ 2) = 0))
    ∧ ((a * r / l) * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / (l ^ 2 / r) ^ 2)
          - (-(r ^ 3 / l ^ 3) * (a * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)))
        = (a * r / l) * (1 + r ^ 2 / l ^ 2) * (W ^ 2 * (2 - W ^ 2))
        ∧ (a ≠ 0 → W ≠ 0 → W ^ 2 ≠ 2 →
            (a * r / l) * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / (l ^ 2 / r) ^ 2)
              ≠ -(r ^ 3 / l ^ 3) * (a * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)))) := by
  refine ⟨CFT.ID.id_inv_kinetic a r ad rd l hr hl,
    CFT.ID.id_inv_potential a r l hr hl,
    fun N hN => inversion_density_sign a r ad rd l N hr hl hN, ?_, ?_,
    fun M => rn_inversion r M l hr hl,
    ⟨inversion_potential_W a r W l hr hl, ?_⟩⟩
  · intro N hN
    rw [inversion_density_sign a r ad rd l N hr hl hN]
    constructor <;> intro h <;> linarith
  · intro D
    constructor
    · intro h v
      have := h v
      linarith
    · intro h v
      rw [h v, neg_zero]
  · intro ha hW hW2 hcontra
    have hdiff := inversion_potential_W a r W l hr hl
    rw [hcontra] at hdiff
    simp only [sub_self] at hdiff
    have hne : (a * r / l) * (1 + r ^ 2 / l ^ 2) * (W ^ 2 * (2 - W ^ 2)) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · exact div_ne_zero (mul_ne_zero ha hr) hl
        · have hpos : 0 < r ^ 2 / l ^ 2 :=
            div_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero hl)
          positivity
      · apply mul_ne_zero (pow_ne_zero 2 hW)
        intro h
        apply hW2
        linarith
    exact hne hdiff.symm

/-- 保存則と拘束の伝播は、場の方程式のもとで同値である。 -/
theorem conservation_iff_propagation
    (r ru rv ruu ruv ruuv Om Omu w wuv A Au B Bv D : ℝ) (hr : r ≠ 0)
    (h1 : r * ruv + ru * rv + Om / 2 = A)
    (h1u : 2 * ru * ruv + r * ruuv + ruu * rv + Omu / 2 = Au)
    (h3 : r * wuv + 2 * ruv + r * D = 0)
    (hC : ruu - w * ru + B = 0)
    (hw : w * Om = Omu) :
    (r * Bv + B * rv + Au - w * A + r * D * ru = 0)
      ↔ (ruuv - wuv * ru - w * ruv + Bv = 0) := by
  have key : r * (ruuv - wuv * ru - w * ruv + Bv)
      = r * Bv + B * rv + Au - w * A + r * D * ru := by
    linear_combination h1u - ru * h3 - rv * hC - w * h1 + (1 / 2) * hw
  constructor
  · intro hcons
    exact CFT.FER.fer_constraint_prop r ru rv ruu ruv ruuv Om Omu w wuv A Au B Bv D
      hr h1 h1u h3 hC hw hcons
  · intro hprop
    rw [hprop, mul_zero] at key
    exact key.symm

/-- XV.23 の組立て：源 `A`、`B`、`D` の同定のもとで、保存則と拘束の
    伝播は同値であり、保存則があれば拘束は時間発展で保たれる
    （物質の中身によらない）。Yang–Mills の源は保存則をみたし、
    その場合の拘束伝播が従う。フェルミオンの源が保存則をみたすことは
    含めず、保存則を仮定として明示した条件付きの主張にとどめる。
    残る入力は、源の同定 `h1`、`h1u`、`h3`、`hC`、`hw` と
    Yang–Mills の場の方程式である。 -/
theorem xv23_conservation_constraint_propagation
    (r ru rv ruu ruv ruuv Om Omu wuv W Wu Wuv l : ℝ)
    (hr : r ≠ 0) (hO : Om ≠ 0)
    (hW : Wuv = Om * W * (1 - W ^ 2) / (2 * r ^ 2))
    (h1YM : r * ruv + ru * rv + Om / 2
      = Om * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
    (h1uYM : 2 * ru * ruv + r * ruuv + ruu * rv + Omu / 2
      = Omu * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
        - 2 * Om * l ^ 2 * W * Wu * (1 - W ^ 2) / r ^ 2
        - Om * l ^ 2 * (1 - W ^ 2) ^ 2 * ru / r ^ 3)
    (h3YM : r * wuv + 2 * ruv + r * (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) = 0)
    (hCYM : ruu - Omu / Om * ru + 2 * l ^ 2 * Wu ^ 2 / r = 0) :
    (∀ (w wuv A Au B Bv D : ℝ),
        (r * ruv + ru * rv + Om / 2 = A)
        → (2 * ru * ruv + r * ruuv + ruu * rv + Omu / 2 = Au)
        → (r * wuv + 2 * ruv + r * D = 0)
        → (ruu - w * ru + B = 0)
        → (w * Om = Omu)
        → ((r * Bv + B * rv + Au - w * A + r * D * ru = 0)
            ↔ (ruuv - wuv * ru - w * ruv + Bv = 0)))
    ∧ (∀ (w wuv A Au B Bv D : ℝ),
        (r * ruv + ru * rv + Om / 2 = A)
        → (2 * ru * ruv + r * ruuv + ruu * rv + Omu / 2 = Au)
        → (r * wuv + 2 * ruv + r * D = 0)
        → (ruu - w * ru + B = 0)
        → (w * Om = Omu)
        → (r * Bv + B * rv + Au - w * A + r * D * ru = 0)
        → ∀ (C P : ℝ → ℝ), (∀ v : ℝ, HasDerivAt C (P v) v)
            → (∀ v : ℝ, P v = ruuv - wuv * ru - w * ruv + Bv)
            → ∀ v : ℝ, C v = C 0)
    ∧ (r * (4 * l ^ 2 * Wu * Wuv / r - 2 * l ^ 2 * Wu ^ 2 * rv / r ^ 2)
          + (2 * l ^ 2 * Wu ^ 2 / r) * rv
          + (Omu * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
            - 2 * Om * l ^ 2 * W * Wu * (1 - W ^ 2) / r ^ 2
            - Om * l ^ 2 * (1 - W ^ 2) ^ 2 * ru / r ^ 3)
          - (Omu / Om) * (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
          + r * (Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) * ru = 0)
    ∧ (ruuv - wuv * ru - Omu / Om * ruv
        + (4 * l ^ 2 * Wu * Wuv / r - 2 * l ^ 2 * Wu ^ 2 * rv / r ^ 2) = 0) := by
  refine ⟨fun w wuv A Au B Bv D h1 h1u h3 hC hw =>
      conservation_iff_propagation r ru rv ruu ruv ruuv Om Omu w wuv A Au B Bv D
        hr h1 h1u h3 hC hw, ?_,
    CFT.FER.fer_ym_conservation r ru rv Om Omu W Wu Wuv l hr hO hW,
    CFT.Assembly.fer_ym_constraint_prop r ru rv ruu ruv ruuv Om Omu wuv W Wu Wuv l
      hr hO hW h1YM h1uYM h3YM hCYM⟩
  intro w wuv A Au B Bv D h1 h1u h3 hC hw hcons C P hCderiv hP v
  have hprop : ruuv - wuv * ru - w * ruv + Bv = 0 :=
    CFT.FER.fer_constraint_prop r ru rv ruu ruv ruuv Om Omu w wuv A Au B Bv D
      hr h1 h1u h3 hC hw hcons
  have hderiv0 : ∀ x : ℝ, deriv C x = 0 := by
    intro x
    rw [(hCderiv x).deriv, hP x, hprop]
  exact is_const_of_deriv_eq_zero
    (fun x => (hCderiv x).differentiableAt) hderiv0 v 0

/-- XV.29 の組立て：球対称な理論の入口から読める各部門の代表式を
    一つの定理に束ねる。三つの運動方程式、正準形式の質量恒等式、
    量子の方程式の Hamilton 恒等式、RN の拘束、Dirac 場の数保存、
    熱力学の温度の規則、ダンベルの Bogomolny 恒等式、接合の位置の
    同定である。モジュールを一つにまとめて読み込むこと自体は
    import の構成であり、この定理の主張ではない。各部門の全内容は
    含めず、代表式までである。残る入力は、三つの運動方程式の形
    `h1`、`h2`、`h3` という同定である。 -/
theorem xv29_spherical_theory_entry
    (r ru rv ruv Om Omu Omv Omuv W Wuv l : ℝ)
    (a ad rd Wd c r1 r2 L L1 PL PL1 Pr : ℝ)
    (a1 a2 b1 b2 mu Fp x r' W' : ℝ)
    (hr : r ≠ 0) (hO : Om ≠ 0) (ha : a ≠ 0) (hl : 0 < l) (hL : L ≠ 0)
    (hFp : Fp ≠ 0) (hx0 : 0 < x) (hx1 : x < π * l)
    (h1 : ruv = 2⁻¹ * Om * (l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r)
    (h2 : Wuv = 2⁻¹ * Om * W * (1 - W ^ 2) / r ^ 2)
    (h3 : Omuv = Omu * Omv / Om - 2 * Om * ruv / r
      - Om ^ 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) :
    (2 * (2 * r * ruv + 2 * ru * rv) + 2 * Om
        - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2 = 0
      ∧ -16 * l ^ 2 * Wuv + 8 * l ^ 2 * Om * W * (1 - W ^ 2) / r ^ 2 = 0
      ∧ 4 * r * (Omuv / Om - Omu * Omv / Om ^ 2) + 8 * ruv
          + 4 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 3 = 0)
    ∧ (PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2) + r1 / 2 * (1 - r1 ^ 2 / L ^ 2)
          - r * r1 * r2 / L ^ 2 + r * r1 ^ 2 * L1 / L ^ 3
        = -(r1 / L) * (-Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
            - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2)
          - (PL / (r * L)) * (Pr * r1 - L * PL1))
    ∧ (-(-2 * c * r * rd) * (-2 * c * (a * rd + r * ad)) / (2 * r)
          + a * (-2 * c * r * rd) ^ 2 / (4 * r ^ 2)
          + (4 * c * l ^ 2 * a * Wd) ^ 2 / (8 * l ^ 2 * a)
        = c ^ 2 * (-a * rd ^ 2 - 2 * r * ad * rd + 2 * l ^ 2 * a * Wd ^ 2))
    ∧ (∀ M : ℝ, (1 - 2 * M / r + l ^ 2 / r ^ 2)
        + r * (2 * M / r ^ 2 - 2 * l ^ 2 / r ^ 3) = 1 - l ^ 2 / r ^ 2)
    ∧ (2 * (a1 * (mu * b2) + a2 * (-(mu * b1)))
        + 2 * (b1 * (mu * a2) + b2 * (-(mu * a1))) = 0)
    ∧ (Fp / 2 * (4 * π / Fp) = 2 * π)
    ∧ (r' * (r * r' * W' ^ 2 + 2 * W * W' * (1 - W ^ 2)
          + (1 - W ^ 2) ^ 2 * r' / r)
        = ((r * r' * W' + W * (1 - W ^ 2)) ^ 2
          + (1 - W ^ 2) ^ 2 * (r' ^ 2 - W ^ 2)) / r)
    ∧ (l * sin (x / l) = l ↔ x = π * l / 2) :=
  ⟨CFT.Spherical.spherical_field_equations r ru rv ruv Om Omu Omv Omuv W Wuv l
      hr hO h1 h2 h3,
    CFT.CAN.can_mass_identity r r1 r2 L L1 PL PL1 Pr hr hL,
    CFT.KS.ks_hamiltonian a r ad rd Wd c l hr ha hl.ne',
    fun M => CFT.KS.ks_rn r M l hr,
    CFT.SC.sc_number a1 a2 b1 b2 mu,
    CFT.SC.sc_temperature Fp hFp,
    CFT.DS.ds2_bogomolny r r' W W' hr,
    CFT.JU.ju_location l x hl hx0 hx1⟩

end CFT.XV9KIXV23XV29Assembly
