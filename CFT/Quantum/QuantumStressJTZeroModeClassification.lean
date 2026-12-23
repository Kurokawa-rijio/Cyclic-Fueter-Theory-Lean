/-
  帽子の量子応力の密度と反作用の枝の分類、首の近くの JT 重力の
  ポテンシャルの符号と `W` のポテンシャルの分類、単極子
  ゼロモードの半整数電荷の場合の数え上げとカイラリティの符号

  帽子（閉じた輻射 FRW、背景の SU(2) 場に結合しない共形場）では、
  トレースアノマリーの跡を与えた保存則を満たすエネルギー密度が
  状態の定数 `κ` を用いた `ρ_q` の形に限ることと、その `κ` が
  一意であることを示す。反作用の方程式 `γx² − a²x + L = 0`
  （`x = a²X`）については、実数解の存在が `4γL ≤ a⁴` と同値で
  あること（`a⁴ < 4γL` では半古典的な枝が存在しない）、二つの
  根の明示式と大小・和・積、小さい枝が古典の値 `L/a²` より大きく
  `2L/a²` 以下であること、小さい枝が Friedmann 方程式
  `X = L/a⁴ + γX²` の形に戻ることを示す。

  首の近くでは、縮約したポテンシャル `U(Φ) = 2 − 2ℓ²/Φ` の符号が
  `Φ` と首 `ℓ²` の大小で決まること、`U` の微分が正であること、
  `W` のポテンシャル `−2 + 4W² − 2W⁴ = −2(1 − W²)²` が
  `W = ±1` でのみ消えて他では負であることを示す。

  単極子については、半整数電荷 `q = ±(n + 1/2)` の場合に、同定を
  仮定した上でのゼロモードのラベルの集合と個数 `2|q|` を与え、
  カイラリティの符号が電荷の符号で決まることを両符号について
  一つの定理にまとめる。

  ここで示さない段：トレースアノマリーそのものの導出、状態の項の
  分類、密度から作用の積分の形への読み替えとエントロピーとの
  同定、`W` の二次の係数を質量と読む同定、球面上の Dirac
  作用素の二乗と還元された二階作用素の同定、磁気量子数の
  量子化、ゼロモードの完全性、分岐とカイラリティの同定。
  いずれも入力として型に明示する。
-/
import CFT.Quantum.QuantumStressBackreactionAssembly
import CFT.Unification.JTNeckAssembly
import CFT.Quantum.DiracEigenvalueIdentification

open Real Set MeasureTheory

namespace CFT.QuantumStressJTZeroMode

/-! ### 帽子の量子応力：密度の分類と反作用の枝 -/

/-- 種類：組立て定理（保存則の解の分類の完全性と状態の定数の一意性）。
    強さ：トレースアノマリーの跡 `tr` を入力として置く範囲まで。
    アノマリーそのものの導出と、状態の項が `κ₁/a⁴` の形であることの
    分類は含まない。同じ跡をもち保存則を満たす密度はすべて、
    ただ一つの定数 `κ` による `ρ_q(κ₁ + κ)` の形である。
    仮定：区間が空でないこと、区間で `a` と `ad` が微分可能で
    `a` が消えないこと、密度 `ρ` が跡 `tr` の保存則を満たすこと、
    跡がアノマリーの形 `-4k(ad/a)X` であること。
    結論：`ρ` を区間上で `ρ_q(κ₁ + κ)` と表す定数 `κ` が
    ただ一つ存在する。 -/
theorem v7_density_exists_unique (κ1 k : ℝ) (a ad add ρ tr : ℝ → ℝ)
    (t0 t1 : ℝ)
    (hne : ∃ t, t ∈ Icc t0 t1)
    (ha : ∀ t ∈ Icc t0 t1, HasDerivAt a (ad t) t)
    (had : ∀ t ∈ Icc t0 t1, HasDerivAt ad (add t) t)
    (ha0 : ∀ t ∈ Icc t0 t1, a t ≠ 0)
    (hρ : ∀ t ∈ Icc t0 t1, HasDerivAt ρ (-(ad t / a t) * (4 * ρ t + tr t)) t)
    (htr : ∀ t ∈ Icc t0 t1,
      tr t = -4 * k * (add t / a t) * CFT.FRW.Xf a ad t) :
    ∃! κ, ∀ t ∈ Icc t0 t1, ρ t = CFT.Anomaly.rhoq (κ1 + κ) k a ad t := by
  set κ : ℝ := a t0 ^ 4 * (ρ t0 - CFT.Anomaly.rhoq κ1 k a ad t0) with hκ
  have hex : ∀ t ∈ Icc t0 t1, ρ t = CFT.Anomaly.rhoq (κ1 + κ) k a ad t := by
    intro t ht
    have huniq := CFT.Anomaly.rho_unique κ1 k a ad add ρ tr t0 t1
      ha had ha0 hρ htr t ht
    have hat : a t ≠ 0 := ha0 t ht
    have ha4 : a t ^ 4 ≠ 0 := pow_ne_zero 4 hat
    have hdiff : ρ t - CFT.Anomaly.rhoq κ1 k a ad t = κ / a t ^ 4 := by
      rw [eq_div_iff ha4, mul_comm]
      exact huniq
    have hsplit : CFT.Anomaly.rhoq (κ1 + κ) k a ad t
        = CFT.Anomaly.rhoq κ1 k a ad t + κ / a t ^ 4 := by
      rw [show a t ^ 4 = (a t * a t) * (a t * a t) by ring]
      simp only [CFT.Anomaly.rhoq]
      rw [div_eq_mul_inv]
      ring
    rw [hsplit]
    linarith
  refine ⟨κ, hex, ?_⟩
  intro κ' hκ'
  obtain ⟨t, ht⟩ := hne
  have hat : a t ≠ 0 := ha0 t ht
  have hinv : ((a t * a t) * (a t * a t))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero hat hat) (mul_ne_zero hat hat))
  have heq : CFT.Anomaly.rhoq (κ1 + κ') k a ad t
      = CFT.Anomaly.rhoq (κ1 + κ) k a ad t := by
    rw [← hκ' t ht, ← hex t ht]
  simp only [CFT.Anomaly.rhoq] at heq
  have hnum : (κ1 + κ') * ((a t * a t) * (a t * a t))⁻¹
      = (κ1 + κ) * ((a t * a t) * (a t * a t))⁻¹ := by linarith
  have hcancel := mul_right_cancel₀ hinv hnum
  linarith

/-- 種類：組立て定理（反作用の枝の存在の閾値）。
    強さ：反作用の方程式 `γx² − a²x + L = 0`（`x = a²X`）の
    実数解の存在に対する代数的な主張。方程式そのものの導出は
    入力として使う。
    仮定：`0 < γ`。
    結論：実数解が存在するのは `4γL ≤ (a²)²` のときに限り、
    `(a²)² < 4γL` では実数解は存在しない。 -/
theorem v7_backreaction_threshold (γ L a : ℝ) (hγ : 0 < γ) :
    ((∃ x : ℝ, γ * x ^ 2 - a ^ 2 * x + L = 0) ↔ 4 * γ * L ≤ (a ^ 2) ^ 2)
      ∧ ((a ^ 2) ^ 2 < 4 * γ * L
        → ¬ ∃ x : ℝ, γ * x ^ 2 - a ^ 2 * x + L = 0) := by
  have hiff := CFT.Backreaction.quad_solvable γ (a ^ 2) L hγ.ne'
  refine ⟨hiff, fun hlt hex => ?_⟩
  have hle := hiff.mp hex
  linarith

/-- 種類：組立て定理（反作用の二つの根の分類と小さい枝の評価）。
    強さ：反作用の方程式の根に対する代数的な主張。方程式そのものの
    導出は入力として使う。
    仮定：`0 < γ`、`0 < L`、`a ≠ 0`、`4γL ≤ (a²)²`。
    結論：小さい根 `(a² − s)/(2γ)` と大きい根 `(a² + s)/(2γ)`
    （`s = √((a²)² − 4γL)`）はともに方程式を満たし、
    小さい根は大きい根以下で、和は `a²/γ`、積は `L/γ` である。
    小さい根は古典の値 `L/a²` より大きく `2L/a²` 以下であり、
    `X = x/a²` と置くと `γX² − X + L/a⁴ = 0`、すなわち
    Friedmann 方程式 `X = L/a⁴ + γX²` の形に戻る。 -/
theorem v7_backreaction_roots (γ L a : ℝ)
    (hγ : 0 < γ) (hL : 0 < L) (ha : a ≠ 0)
    (hbound : 4 * γ * L ≤ (a ^ 2) ^ 2) :
    γ * ((a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)) ^ 2
        - a ^ 2 * ((a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ))
        + L = 0
      ∧ γ * ((a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)) ^ 2
        - a ^ 2 * ((a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ))
        + L = 0
      ∧ (a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
        ≤ (a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
      ∧ (a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
        + (a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
        = a ^ 2 / γ
      ∧ ((a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ))
        * ((a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ))
        = L / γ
      ∧ L / a ^ 2
        < (a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
      ∧ (a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
        ≤ 2 * L / a ^ 2
      ∧ γ * (((a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ))
            / a ^ 2) ^ 2
        - ((a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)) / a ^ 2
        + L / a ^ 4 = 0 := by
  set s := Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L) with hs
  have hs2 : s ^ 2 = (a ^ 2) ^ 2 - 4 * γ * L :=
    Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha2' : a ^ 2 ≠ 0 := ha2.ne'
  have ha4' : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
  have hγ' : γ ≠ 0 := hγ.ne'
  have hsmall_eq : γ * ((a ^ 2 - s) / (2 * γ)) ^ 2
      - a ^ 2 * ((a ^ 2 - s) / (2 * γ)) + L = 0 := by
    have e : γ * ((a ^ 2 - s) / (2 * γ)) ^ 2
        - a ^ 2 * ((a ^ 2 - s) / (2 * γ)) + L
        = (s ^ 2 - ((a ^ 2) ^ 2 - 4 * γ * L)) / (4 * γ) := by
      field_simp; ring
    rw [e, hs2, sub_self, zero_div]
  have hlarge_eq : γ * ((a ^ 2 + s) / (2 * γ)) ^ 2
      - a ^ 2 * ((a ^ 2 + s) / (2 * γ)) + L = 0 := by
    have e : γ * ((a ^ 2 + s) / (2 * γ)) ^ 2
        - a ^ 2 * ((a ^ 2 + s) / (2 * γ)) + L
        = (s ^ 2 - ((a ^ 2) ^ 2 - 4 * γ * L)) / (4 * γ) := by
      field_simp; ring
    rw [e, hs2, sub_self, zero_div]
  have hbranch : (a ^ 2 - s) / (2 * γ) = 2 * L / (a ^ 2 + s) :=
    CFT.Backreaction.small_branch γ (a ^ 2) L hγ' hbound ha2
  have hslt : s < a ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have hprod : 0 ≤ (s - a ^ 2) * (s + a ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hs2, mul_pos hγ hL]
  refine ⟨hsmall_eq, hlarge_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_le_div_right (by linarith : (0 : ℝ) < 2 * γ)).mpr
      (by linarith)
  · field_simp; ring
  · have e : ((a ^ 2 - s) / (2 * γ)) * ((a ^ 2 + s) / (2 * γ))
        = ((a ^ 2) ^ 2 - s ^ 2) / (4 * γ ^ 2) := by
      field_simp; ring
    rw [e, hs2]
    field_simp; ring
  · rw [hbranch, div_lt_div_iff ha2 (by linarith : (0 : ℝ) < a ^ 2 + s)]
    nlinarith [mul_pos hL (sub_pos.mpr hslt)]
  · rw [hbranch]
    exact div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 2 * L) ha2
      (by linarith)
  · have e : γ * (((a ^ 2 - s) / (2 * γ)) / a ^ 2) ^ 2
        - ((a ^ 2 - s) / (2 * γ)) / a ^ 2 + L / a ^ 4
        = (γ * ((a ^ 2 - s) / (2 * γ)) ^ 2
            - a ^ 2 * ((a ^ 2 - s) / (2 * γ)) + L) / a ^ 4 := by
      field_simp; ring
    rw [e, hsmall_eq, zero_div]

/-! ### 首の近くの JT 重力：ポテンシャルの符号と `W` の分類 -/

/-- 種類：組立て定理（縮約したポテンシャルの符号の三分法と微分）。
    強さ：ポテンシャル `U(Φ) = 2 − 2ℓ²/Φ` に対する主張。
    密度への縮約と積分の形への読み替えは含まない。
    仮定：`ℓ ≠ 0`、`0 < Φ`。
    結論：`U(Φ) < 0` なのは `Φ < ℓ²` のときに限り、
    `U(Φ) = 0` なのは `Φ = ℓ²`（首）のときに限り、
    `0 < U(Φ)` なのは `ℓ² < Φ` のときに限る。
    微分は `U′(Φ) = 2ℓ²/Φ² > 0` である。 -/
theorem xv16_potential_sign_and_slope (l Φ : ℝ)
    (hl : l ≠ 0) (hΦ : 0 < Φ) :
    (CFT.JT.U l Φ < 0 ↔ Φ < l ^ 2)
      ∧ (CFT.JT.U l Φ = 0 ↔ Φ = l ^ 2)
      ∧ (0 < CFT.JT.U l Φ ↔ l ^ 2 < Φ)
      ∧ HasDerivAt (CFT.JT.U l) (2 * l ^ 2 / Φ ^ 2) Φ
      ∧ 0 < 2 * l ^ 2 / Φ ^ 2 := by
  have hl2 : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  have hlt : 2 < 2 * l ^ 2 / Φ ↔ Φ < l ^ 2 := by
    rw [lt_div_iff₀ hΦ]
    constructor <;> intro h <;> linarith
  have heq : 2 * l ^ 2 / Φ = 2 ↔ Φ = l ^ 2 := by
    rw [div_eq_iff hΦ.ne']
    constructor <;> intro h <;> linarith
  have hgt : 2 * l ^ 2 / Φ < 2 ↔ l ^ 2 < Φ := by
    rw [div_lt_iff₀ hΦ]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, CFT.JT.U_deriv l Φ hΦ.ne', by positivity⟩
  · simp only [CFT.JT.U]
    constructor
    · intro h; exact hlt.mp (by linarith)
    · intro h; have := hlt.mpr h; linarith
  · simp only [CFT.JT.U]
    constructor
    · intro h; exact heq.mp (by linarith)
    · intro h; have := heq.mpr h; linarith
  · simp only [CFT.JT.U]
    constructor
    · intro h; exact hgt.mp (by linarith)
    · intro h; have := hgt.mpr h; linarith

/-- 種類：組立て定理（`W` のポテンシャルの分類）。
    強さ：`W` のポテンシャルの多項式に対する主張。二次の係数を
    質量 `m²ℓ² = −1` と読む同定は含まない。
    仮定：`ℓ ≠ 0`。
    結論：ポテンシャルは `-2(1 − W²)²` に等しく常に `0` 以下で、
    消えるのは `W = 1` または `W = −1` のときに限り、
    それ以外では負である。`W = 0`（首）での値は `-2` である。 -/
theorem xv16_w_potential_classification (W l : ℝ) (hl : l ≠ 0) :
    -2 * l ^ 2 * (1 - W ^ 2) ^ 2 / l ^ 2 = -2 + 4 * W ^ 2 - 2 * W ^ 4
      ∧ -2 + 4 * W ^ 2 - 2 * W ^ 4 = -2 * (1 - W ^ 2) ^ 2
      ∧ -2 + 4 * W ^ 2 - 2 * W ^ 4 ≤ 0
      ∧ (-2 + 4 * W ^ 2 - 2 * W ^ 4 = 0 ↔ W = 1 ∨ W = -1)
      ∧ (-2 + 4 * W ^ 2 - 2 * W ^ 4 < 0 ↔ W ≠ 1 ∧ W ≠ -1)
      ∧ (-2 : ℝ) + 4 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 4 = -2 := by
  have hfact : -2 + 4 * W ^ 2 - 2 * W ^ 4 = -2 * (1 - W ^ 2) ^ 2 := by ring
  have hle : -2 + 4 * W ^ 2 - 2 * W ^ 4 ≤ 0 := by
    rw [hfact]
    nlinarith [sq_nonneg (1 - W ^ 2)]
  have heq : -2 + 4 * W ^ 2 - 2 * W ^ 4 = 0 ↔ W = 1 ∨ W = -1 := by
    constructor
    · intro h
      have h2 : (1 - W ^ 2) ^ 2 = 0 := by nlinarith [h]
      have h3 : 1 - W ^ 2 = 0 := pow_eq_zero h2
      have h4 : W ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp h4
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨CFT.FAM.fam_jt_Wmass W l hl, hfact, hle, heq, ?_, by norm_num⟩
  constructor
  · intro h
    constructor
    · intro hW; rw [hW] at h; norm_num at h
    · intro hW; rw [hW] at h; norm_num at h
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le hle with hlt | heq0
    · exact hlt
    · exact absurd (heq.mp heq0) (by push_neg; exact ⟨h1, h2⟩)

/-! ### 単極子ゼロモード：半整数電荷の数え上げとカイラリティ -/

/-- 種類：組立て定理（同定を仮定した半整数電荷の数え上げ）。
    強さ：述語 `IsZeroMode` が還元された一階方程式と両端の
    `L²` 条件に一致するという同定を仮定として与える。
    その同定そのものと、整数でない `m` の排除は含めない。
    仮定：上記の同定（`q = n + 1/2`）。
    結論：整数のラベル `k` のうちゼロモードであるものは
    ちょうど `-n ≤ k ≤ n` で、その個数は `2n + 1 = 2|q|` である。 -/
theorem vii7_half_charge_of_identification (n : ℕ) (IsZeroMode : ℝ → Prop)
    (hId : ∀ m : ℝ, IsZeroMode m ↔
      ((∀ θ : ℝ, 0 < θ → θ < π →
          HasDerivAt (fun θ => tan (θ / 2) ^ m * sin θ ^ ((n : ℝ) + 1 / 2))
            ((m + ((n : ℝ) + 1 / 2) * cos θ) / sin θ
              * (tan (θ / 2) ^ m * sin θ ^ ((n : ℝ) + 1 / 2))) θ)
        ∧ IntegrableOn
            (fun θ => (tan (θ / 2) ^ m * sin θ ^ ((n : ℝ) + 1 / 2)) ^ 2)
            (Ioo 0 (π / 2))
        ∧ IntegrableOn
            (fun φ => (tan ((π - φ) / 2) ^ m
              * sin (π - φ) ^ ((n : ℝ) + 1 / 2)) ^ 2)
            (Ioo 0 (π / 2)))) :
    {k : ℤ | IsZeroMode (k : ℝ)} = ↑(Finset.Icc (-(n : ℤ)) n)
      ∧ (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1
      ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ) = 2 * |(n : ℝ) + 1 / 2| := by
  refine ⟨?_, CFT.AlphaCompleteD.count_half_charge n, ?_⟩
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Icc]
    rw [hId (k : ℝ)]
    constructor
    · intro h
      have hadm := (CFT.ZeroModeL2.zero_mode_L2 (k : ℝ)
        ((n : ℝ) + 1 / 2)).mp ⟨h.2.1, h.2.2⟩
      rw [abs_lt] at hadm
      constructor
      · have h1 : (-(n : ℝ)) - 1 < k := by linarith
        have h2 : (-(n : ℤ)) - 1 < k := by exact_mod_cast h1
        omega
      · have h1 : (k : ℝ) < n + 1 := by linarith
        have h2 : k < (n : ℤ) + 1 := by exact_mod_cast h1
        omega
    · intro hk
      have hk1 : (-(n : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
      have hadm : |(k : ℝ)| < ((n : ℝ) + 1 / 2) + 1 / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      have hL2 := (CFT.ZeroModeL2.zero_mode_L2 (k : ℝ)
        ((n : ℝ) + 1 / 2)).mpr hadm
      exact ⟨fun θ h0 hπ =>
        CFT.AlphaCompleteD.zero_mode (k : ℝ) ((n : ℝ) + 1 / 2) θ h0 hπ,
        hL2.1, hL2.2⟩
  · rw [CFT.AlphaCompleteD.count_half_charge n]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    ring

/-- 種類：組立て定理（同定を仮定した負の半整数電荷の数え上げ）。
    強さ：述語 `IsZeroMode` が他方の分岐の還元された一階方程式と
    両端の `L²` 条件に一致するという同定を仮定として与える。
    その同定そのものと、整数でない `m` の排除は含めない。
    仮定：上記の同定（`q = -(n + 1/2)`、他方の分岐）。
    結論：整数のラベル `k` のうちゼロモードであるものは
    ちょうど `-n ≤ k ≤ n` で、その個数は `2n + 1 = 2|q|` である。 -/
theorem vii7_negative_half_charge_of_identification (n : ℕ)
    (IsZeroMode : ℝ → Prop)
    (hId : ∀ m : ℝ, IsZeroMode m ↔
      ((∀ θ : ℝ, 0 < θ → θ < π →
          HasDerivAt (fun θ => tan (θ / 2) ^ (-m)
              * sin θ ^ ((n : ℝ) + 1 / 2))
            ((-m + ((n : ℝ) + 1 / 2) * cos θ) / sin θ
              * (tan (θ / 2) ^ (-m) * sin θ ^ ((n : ℝ) + 1 / 2))) θ)
        ∧ IntegrableOn
            (fun θ => (tan (θ / 2) ^ (-m)
              * sin θ ^ ((n : ℝ) + 1 / 2)) ^ 2)
            (Ioo 0 (π / 2))
        ∧ IntegrableOn
            (fun φ => (tan ((π - φ) / 2) ^ (-m)
              * sin (π - φ) ^ ((n : ℝ) + 1 / 2)) ^ 2)
            (Ioo 0 (π / 2)))) :
    {k : ℤ | IsZeroMode (k : ℝ)} = ↑(Finset.Icc (-(n : ℤ)) n)
      ∧ (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1
      ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ)
        = 2 * |-((n : ℝ) + 1 / 2)| := by
  refine ⟨?_, CFT.AlphaCompleteD.count_half_charge n, ?_⟩
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Icc]
    rw [hId (k : ℝ)]
    constructor
    · intro h
      have hadm := (CFT.ZeroModeL2.zero_mode_L2 (-(k : ℝ))
        ((n : ℝ) + 1 / 2)).mp ⟨h.2.1, h.2.2⟩
      rw [abs_neg, abs_lt] at hadm
      constructor
      · have h1 : (-(n : ℝ)) - 1 < k := by linarith
        have h2 : (-(n : ℤ)) - 1 < k := by exact_mod_cast h1
        omega
      · have h1 : (k : ℝ) < n + 1 := by linarith
        have h2 : k < (n : ℤ) + 1 := by exact_mod_cast h1
        omega
    · intro hk
      have hk1 : (-(n : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
      have hadm : |-(k : ℝ)| < ((n : ℝ) + 1 / 2) + 1 / 2 := by
        rw [abs_neg, abs_lt]
        constructor <;> linarith
      have hL2 := (CFT.ZeroModeL2.zero_mode_L2 (-(k : ℝ))
        ((n : ℝ) + 1 / 2)).mpr hadm
      exact ⟨fun θ h0 hπ =>
        CFT.AlphaCompleteD.zero_mode (-(k : ℝ)) ((n : ℝ) + 1 / 2) θ h0 hπ,
        hL2.1, hL2.2⟩
  · rw [CFT.AlphaCompleteD.count_half_charge n]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    ring

/-- 種類：組立て定理（カイラリティの符号の分類、両符号）。
    強さ：還元された一階方程式の二つの分岐の両端での `L²` 条件に
    対する主張。分岐とカイラリティの同定、磁気量子数の量子化、
    完全性は含めない。
    仮定：なし（電荷の符号の場合分けを結論に含める）。
    結論：`1/2 ≤ q` では、正の分岐が両端で `L²` なのは
    `|m| < q + 1/2` のときに限り、他方の分岐はどの `m` でも
    両端で同時に `L²` にならない。`q ≤ -1/2` では符号が入れ替わり、
    他方の分岐が両端で `L²` なのは `|m| < -q + 1/2` のときに限り、
    正の分岐はどの `m` でも両端で同時に `L²` にならない。 -/
theorem vii7_chirality_sign_classification (q : ℝ) :
    (1 / 2 ≤ q →
      (∀ m : ℝ,
        (IntegrableOn (fun θ => (tan (θ / 2) ^ m * sin θ ^ q) ^ 2)
            (Ioo 0 (π / 2))
          ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ m
              * sin (π - φ) ^ q) ^ 2)
            (Ioo 0 (π / 2)))
        ↔ |m| < q + 1 / 2)
      ∧ ∀ m : ℝ,
        ¬ (IntegrableOn (fun θ => (tan (θ / 2) ^ (-m) * sin θ ^ (-q)) ^ 2)
              (Ioo 0 (π / 2))
            ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ (-m)
                * sin (π - φ) ^ (-q)) ^ 2)
              (Ioo 0 (π / 2))))
    ∧ (q ≤ -1 / 2 →
      (∀ m : ℝ,
        (IntegrableOn (fun θ => (tan (θ / 2) ^ (-m) * sin θ ^ (-q)) ^ 2)
            (Ioo 0 (π / 2))
          ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ (-m)
              * sin (π - φ) ^ (-q)) ^ 2)
            (Ioo 0 (π / 2)))
        ↔ |m| < -q + 1 / 2)
      ∧ ∀ m : ℝ,
        ¬ (IntegrableOn (fun θ => (tan (θ / 2) ^ m * sin θ ^ q) ^ 2)
              (Ioo 0 (π / 2))
            ∧ IntegrableOn (fun φ => (tan ((π - φ) / 2) ^ m
                * sin (π - φ) ^ q) ^ 2)
              (Ioo 0 (π / 2)))) := by
  constructor
  · intro hq
    refine ⟨fun m => CFT.ZeroModeL2.zero_mode_L2 m q, fun m h => ?_⟩
    have hcond := (CFT.ZeroModeL2.zero_mode_L2 (-m) (-q)).mp h
    rw [abs_neg, abs_lt] at hcond
    have hempty : q - 1 / 2 < m ∧ m < 1 / 2 - q := by
      constructor <;> linarith
    exact CFT.AlphaCompleteD.other_chirality_empty q m hq hempty
  · intro hq
    refine ⟨fun m => ?_,
      fun m => CFT.DiracEigenId.monopole_plus_branch_not_L2_of_nonpos
        q hq m⟩
    have h := CFT.ZeroModeL2.zero_mode_L2 (-m) (-q)
    rwa [abs_neg] at h

end CFT.QuantumStressJTZeroMode
