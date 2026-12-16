/-
  QG21 段取り (a):
  一様モード f の Chern–Simons 数 CS(f) = (1+f)²(2−f)/4 と、
  θ_YM 項のユニタリ変換による除去。

  命題帳 QG21 (a): 一様な場合、θ 項は全微分になり、ユニタリ変換
  exp(iθ_YM·CS(f)) で消せる。CS(f) は f ∈ ℝ 上で一価（多項式）である。
  形式化の範囲は点ごとの共役と点スペクトル存在の同値までであり、
  作用素としてのスペクトル一致・E₀ の θ_YM 独立性そのものは含まない
  （Khvedelidze–Pavel–Röpke 1999 の結果の全体を形式化したものではない）。

  ここで形式化するのは代数・作用素の核：
  - CS の値（f = −1 で 0、メロン f = 0 で 1/2、巻き数 1 の真空 f = 1 で 1）
  - CS′(f) = 3(1−f²)/4（θ 項の全微分係数が YM ポテンシャルの因子 (1−f²)
    に比例すること）
  - 位相 exp(iθ·CS(f)) は絶対値 1（ユニタリな乗算作用素）
  - 運動量作用素の共役：(π − θ·CS′)(U_θ ψ) = U_θ (πψ)。二回適用すれば
    運動項全体が共役で移り、ポテンシャル項は乗算作用素として可換。
    よって点ごとの作用のレベルでは θ 付きハミルトニアンは θ なしと
    ユニタリ乗算で共役である。作用素としてのスペクトル一致・自己共役性・
    E₀ の独立性そのものは、定義域の議論を含めてここでは形式化していない
    （点スペクトルの存在の同値は uniform_eigenfunction_exists_iff）。

  留保：これは一様モード（f ∈ ℝ 一変数）の場合のみ。大域ゲージ変換
  （π₃(SU(2)) = ℤ）のもとでは CS が整数だけずれ、U はゲージ軌道空間上で
  一価でなくなる——それが QG21 (b) の対象であり、ここでは扱わない。
  sympy 照合済み：CS = −f³/4 + 3f/4 + 1/2、CS′ = 3(1−f²)/4。
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open Complex

namespace CFT.QG21

/-- 一様モード f の Chern–Simons 数 CS(f) = (1+f)²(2−f)/4 -/
noncomputable def cs (f : ℝ) : ℝ := (1 + f) ^ 2 * (2 - f) / 4

theorem cs_neg_one : cs (-1) = 0 := by norm_num [cs]

theorem cs_zero : cs 0 = 1 / 2 := by norm_num [cs]

theorem cs_one : cs 1 = 1 := by norm_num [cs]

theorem cs_expand (f : ℝ) : cs f = -f ^ 3 / 4 + 3 * f / 4 + 1 / 2 := by
  unfold cs; ring

/-- CS′(f) = 3(1−f²)/4：θ 項の全微分係数 -/
theorem hasDerivAt_cs (f : ℝ) : HasDerivAt cs (3 * (1 - f ^ 2) / 4) f := by
  have h : cs = fun x : ℝ => -x ^ 3 / 4 + 3 * x / 4 + 1 / 2 := funext cs_expand
  rw [h]
  have h2 := (((hasDerivAt_pow 3 f).neg.div_const 4).add
    (((hasDerivAt_id f).const_mul 3).div_const 4)).add_const (1 / 2)
  convert h2 using 1
  ring

theorem deriv_cs (f : ℝ) : deriv cs f = 3 * (1 - f ^ 2) / 4 :=
  (hasDerivAt_cs f).deriv

/-- 位相因子 U_θ(f) = exp(iθ·CS(f)) -/
noncomputable def phase (θ f : ℝ) : ℂ := Complex.exp (θ * cs f * Complex.I)

theorem phase_norm (θ f : ℝ) : ‖phase θ f‖ = 1 := by
  rw [Complex.norm_eq_abs]
  unfold phase
  convert Complex.abs_exp_ofReal_mul_I (θ * cs f) using 2
  push_cast
  ring

/-- ユニタリ変換（乗算作用素）U_θ ψ = exp(iθ·CS) · ψ -/
noncomputable def U (θ : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun f => phase θ f * ψ f

/-- 運動量作用素 πψ = −i ψ′ -/
noncomputable def mom (ψ : ℝ → ℂ) : ℝ → ℂ := fun f => -Complex.I * deriv ψ f

/-- θ でずれた運動量 (π − θ·CS′)ψ -/
noncomputable def momθ (θ : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun f => mom ψ f - θ * deriv cs f * ψ f

theorem hasDerivAt_phase (θ f : ℝ) :
    HasDerivAt (phase θ) (phase θ f * (θ * deriv cs f * Complex.I)) f := by
  have hcs : HasDerivAt cs (deriv cs f) f := by
    rw [deriv_cs]; exact hasDerivAt_cs f
  have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt f
    (hcs.const_mul θ)).mul_const Complex.I).cexp
  simpa only [phase, Function.comp_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_mul] using h2

/-- 共役の核：(π − θ·CS′)(U_θ ψ) = U_θ (πψ)（微分可能な ψ について点ごと） -/
theorem momθ_U (θ : ℝ) (ψ : ℝ → ℂ) (f : ℝ) (hψ : DifferentiableAt ℝ ψ f) :
    momθ θ (U θ ψ) f = U θ (mom ψ) f := by
  have hderiv : deriv (fun x => phase θ x * ψ x) f
      = phase θ f * (θ * deriv cs f * Complex.I) * ψ f
        + phase θ f * deriv ψ f := by
    rw [deriv_mul (hasDerivAt_phase θ f).differentiableAt hψ,
      (hasDerivAt_phase θ f).deriv]
  unfold momθ mom U
  rw [hderiv]
  ring_nf
  simp [Complex.I_mul_I]

/-- 運動項全体の共役：(π − θ·CS′)²(U_θ ψ) = U_θ (π²ψ)。
    ポテンシャル項は乗算作用素として U_θ と可換なので、
    θ 付きハミルトニアンは θ なしとユニタリ同値。 -/
theorem momθ_momθ_U (θ : ℝ) (ψ : ℝ → ℂ) (f : ℝ)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (mom ψ)) :
    momθ θ (momθ θ (U θ ψ)) f = U θ (mom (mom ψ)) f := by
  have h1 : momθ θ (U θ ψ) = U θ (mom ψ) :=
    funext fun x => momθ_U θ ψ x (hψ x)
  rw [h1]
  exact momθ_U θ (mom ψ) f (hψ' f)

/-- ポテンシャル項（乗算作用素）は U_θ と可換 -/
theorem potential_U (θ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ) (f : ℝ) :
    V f * U θ ψ f = U θ (fun x => V x * ψ x) f := by
  unfold U; ring

/-- QG21(a) の組立て：一様モードのハミルトニアン（運動項 (π − θ·CS′)² と
    ポテンシャル乗算 V の和）は、ユニタリ乗算 U_θ による共役で θ = 0 の
    ハミルトニアンに移る。点ごとの恒等式であり、作用素としてのスペクトル
    一致そのもの（定義域・自己共役性の議論）は形式化していない。
    種類: 組立て定理 ／ 強さ: 運動項の共役とポテンシャルの可換性の合成 ／
    仮定: ψ と πψ の微分可能性 -/
theorem uniform_hamiltonian_conjugation (θ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ)
    (f : ℝ) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (mom ψ)) :
    momθ θ (momθ θ (U θ ψ)) f + V f * U θ ψ f
      = U θ (fun x => mom (mom ψ) x + V x * ψ x) f := by
  rw [momθ_momθ_U θ ψ f hψ hψ', potential_U]
  unfold U
  ring

/-- QG21(a) の組立て（点スペクトル）：θ = 0 のハミルトニアンの固有関数 ψ
    （固有値 E、点ごとの等式として仮定）に対して、U_θ ψ は θ 付き
    ハミルトニアンの同じ固有値 E の固有関数である。逆向きは U_{−θ} で
    同様であり、点スペクトルは θ_YM に依らない。連続スペクトルと
    自己共役性の議論は含まない。
    種類: 組立て定理の系 ／ 強さ: 共役恒等式からの固有値の保存 ／
    仮定: ψ と πψ の微分可能性、固有方程式 hE -/
theorem uniform_eigenvalue_preserved (θ E : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ)
    (f : ℝ) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (mom ψ))
    (hE : ∀ x, mom (mom ψ) x + V x * ψ x = E * ψ x) :
    momθ θ (momθ θ (U θ ψ)) f + V f * U θ ψ f = E * U θ ψ f := by
  rw [uniform_hamiltonian_conjugation θ V ψ f hψ hψ']
  unfold U
  show phase θ f * (mom (mom ψ) f + V f * ψ f) = E * (phase θ f * ψ f)
  rw [hE f]
  ring

/-- 位相因子は消えない：U_θ ψ の零点は ψ の零点と一致する。
    種類: 補題 ／ 強さ: 位相の絶対値1からの帰結 ／ 仮定: なし -/
theorem U_apply_ne_zero_iff (θ : ℝ) (ψ : ℝ → ℂ) (f : ℝ) :
    U θ ψ f ≠ 0 ↔ ψ f ≠ 0 := by
  unfold U
  constructor
  · intro h hψ; exact h (by rw [hψ, mul_zero])
  · intro hψ h
    have hphase : phase θ f ≠ 0 := by
      intro hp
      have := phase_norm θ f
      rw [hp] at this
      simp at this
    exact hψ ((mul_eq_zero.mp h).resolve_left hphase)

/-- U_{−θ} は U_θ の逆変換である（点ごと）。
    種類: 補題 ／ 強さ: 位相の積が1になること ／ 仮定: なし -/
theorem U_neg_U (θ : ℝ) (ψ : ℝ → ℂ) : U (-θ) (U θ ψ) = ψ := by
  funext f
  unfold U phase
  rw [← mul_assoc, ← Complex.exp_add]
  have h : ((-θ : ℝ) : ℂ) * cs f * Complex.I + θ * cs f * Complex.I = 0 := by push_cast; ring
  rw [h, Complex.exp_zero, one_mul]

/-- QG21(a) の逆向きを含む同値化：θ = 0 のハミルトニアンに
    零でない固有関数（点ごとの固有方程式、ψ と πψ の微分可能性つき）が
    存在することと、θ 付きハミルトニアンに零でない固有関数が存在する
    こととは同値である。右辺の微分可能性は U_{−θ} φ について課す
    （φ 自身の微分可能性は仮定しない）。点スペクトルの存在の同値であり、
    連続スペクトル・自己共役性・定義域の議論は含まない。
    種類: 組立て定理（同値）／ 強さ: 固有値の保存の両向きと ψ ≠ 0 の保存 ／
    仮定: 各向きで微分可能性を明示 -/
theorem uniform_eigenfunction_exists_iff (θ E : ℝ) (V : ℝ → ℂ) :
    (∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ Differentiable ℝ ψ ∧ Differentiable ℝ (mom ψ)
        ∧ ∀ x, mom (mom ψ) x + V x * ψ x = E * ψ x)
      ↔ (∃ φ : ℝ → ℂ, φ ≠ 0 ∧ Differentiable ℝ (U (-θ) φ)
        ∧ Differentiable ℝ (mom (U (-θ) φ))
        ∧ ∀ x, momθ θ (momθ θ φ) x + V x * φ x = E * φ x) := by
  constructor
  · rintro ⟨ψ, hψ0, hψ, hψ', hE⟩
    refine ⟨U θ ψ, ?_, ?_, ?_, fun x =>
      uniform_eigenvalue_preserved θ E V ψ x hψ hψ' hE⟩
    · intro hU
      apply hψ0
      funext f
      by_contra hf
      exact (U_apply_ne_zero_iff θ ψ f).mpr hf (by rw [hU]; rfl)
    · rw [U_neg_U]; exact hψ
    · rw [U_neg_U]; exact hψ'
  · rintro ⟨φ, hφ0, hφ, hφ', hE⟩
    refine ⟨U (-θ) φ, ?_, hφ, hφ', ?_⟩
    · intro hU
      apply hφ0
      -- U (-θ) φ = 0 なら φ = U θ (U (-θ) φ) = 0
      funext f
      have h2 : U θ (U (-θ) φ) f = φ f := by
        have := U_neg_U (-θ) φ
        simpa using congrFun this f
      rw [← h2, hU]
      simp [U]
    · intro x
      -- θ 付き固有方程式に U_{−θ} を作用させる代わりに、
      -- 保存定理を −θ で φ の逆像に適用し、U_θ(U_{−θ}φ)=φ を使う
      -- 共役恒等式から直接解く。
      have hconj := uniform_hamiltonian_conjugation θ V (U (-θ) φ) x hφ hφ'
      have hUU : U θ (U (-θ) φ) = φ := by
        have := U_neg_U (-θ) φ
        simpa using this
      rw [hUU] at hconj
      have hx := hE x
      -- hconj : θ付き作用 φ = phase * (θ=0作用 (U_{−θ}φ))
      -- hx と合わせ、phase ≠ 0 で割る
      have hphase : phase θ x ≠ 0 := by
        intro hp
        have hn := phase_norm θ x
        rw [hp] at hn
        simp at hn
      have hgoal : phase θ x * (mom (mom (U (-θ) φ)) x + V x * U (-θ) φ x)
          = phase θ x * (E * U (-θ) φ x) := by
        have hconj' : momθ θ (momθ θ φ) x + V x * φ x
            = phase θ x * (mom (mom (U (-θ) φ)) x + V x * U (-θ) φ x) := hconj
        have hφx : φ x = phase θ x * U (-θ) φ x := by
          have hcc := congrFun hUU x
          simpa [U] using hcc.symm
        rw [← hconj', hx, hφx]
        ring
      exact mul_left_cancel₀ hphase hgoal


end CFT.QG21
