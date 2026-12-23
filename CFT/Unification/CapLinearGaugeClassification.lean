/-
  帽子の線形摂動(共形平坦・球対称・磁気的な部分)の分類の組立て

  線形化方程式 LinSol の解のうち、χ 方向の切り口が
  f = −cos χ·p(η) + q(η)(f_χ/sin χ = p(η) が χ によらないことの
  積分した形)で書けるものは、三つの共形 Killing ベクトルが
  生む摂動の一次結合に限る。段は次のとおりである。
  * LinSol は摂動の成分について線形であり、三つのゲージモードの
    一次結合は LinSol をみたす。
  * η 方向の可積分性から出る L[f] = 0 を切り口の形に代入すると、
    p″ = −4p と q″ = −q が分離して出る。
  * したがって p は cos 2η、sin 2η の結合、q は cos η、sin η の
    結合であり、cos η の係数は、代数的に決まる δW の χ 微分と
    LinSol が要求する δW_χ の不一致から消える。
  線形化方程式そのものの導出、切り口の形への帰着
    (f_χ/sin χ の χ 方向の定数性と極での正則性)、代数的に
    決まる δW の χ 微分の式は、仮定として明示する。
-/
import CFT.Unification.ClaimAssemblyX10B13

open Real

namespace CFT.CapLinearGauge

/-- 種類：組立て定理（LinSol の線形性）。
    強さ：点ごとの代数的な主張。背景の値 c、s、C、S は固定する。
    仮定：二つの摂動の成分の組がそれぞれ LinSol をみたす。
    結論：係数 α、β による一次結合も LinSol をみたす。 -/
theorem linSol_linear_combination (c s C S α β : ℝ)
    (f1 fe1 fc1 fee1 fcc1 fec1 W1 We1 Wc1 : ℝ)
    (f2 fe2 fc2 fee2 fcc2 fec2 W2 We2 Wc2 : ℝ)
    (h1 : CFT.RR.LinSol c s C S f1 fe1 fc1 fee1 fcc1 fec1 W1 We1 Wc1)
    (h2 : CFT.RR.LinSol c s C S f2 fe2 fc2 fee2 fcc2 fec2 W2 We2 Wc2) :
    CFT.RR.LinSol c s C S (α * f1 + β * f2) (α * fe1 + β * fe2)
      (α * fc1 + β * fc2) (α * fee1 + β * fee2) (α * fcc1 + β * fcc2)
      (α * fec1 + β * fec2) (α * W1 + β * W2) (α * We1 + β * We2)
      (α * Wc1 + β * Wc2) := by
  unfold CFT.RR.LinSol at h1 h2 ⊢
  refine ⟨by linear_combination α * h1.1 + β * h2.1,
    by linear_combination α * h1.2.1 + β * h2.2.1,
    by linear_combination α * h1.2.2.1 + β * h2.2.2.1,
    by linear_combination α * h1.2.2.2 + β * h2.2.2.2⟩

/-- 種類：組立て定理（三つのゲージモードの一次結合は解）。
    強さ：点ごとの代数的な主張。c = cos η、s = sin η、
    C = cos χ、S = sin χ の代わりに s² + c² = 1 だけを使う。
    仮定：s² + c² = 1。
    結論：係数 α、β、γ による三つの共形 Killing ベクトルが
    生む摂動の一次結合は LinSol をみたす。 -/
theorem gauge_combination_linSol (c s C S α β γ : ℝ)
    (h : s ^ 2 + c ^ 2 = 1) :
    CFT.RR.LinSol c s C S
      (α * (-s) + β * (C * (c ^ 2 - s ^ 2)) + γ * (-C * (2 * s * c)))
      (α * (-c) + β * (-2 * C * (2 * s * c)) + γ * (-2 * C * (c ^ 2 - s ^ 2)))
      (α * 0 + β * (-S * (c ^ 2 - s ^ 2)) + γ * (S * (2 * s * c)))
      (α * s + β * (-4 * C * (c ^ 2 - s ^ 2)) + γ * (4 * C * (2 * s * c)))
      (α * 0 + β * (-C * (c ^ 2 - s ^ 2)) + γ * (C * (2 * s * c)))
      (α * 0 + β * (2 * S * (2 * s * c)) + γ * (2 * S * (c ^ 2 - s ^ 2)))
      (α * 0 + β * (-c * S ^ 2) + γ * (s * S ^ 2))
      (α * 0 + β * (s * S ^ 2) + γ * (c * S ^ 2))
      (α * 0 + β * (-2 * c * S * C) + γ * (2 * s * S * C)) := by
  have m0 := CFT.RR.rr_mode0 c s C S
  have m1 := CFT.RR.rr_mode1 c s C S h
  have m2 := CFT.RR.rr_mode2 c s C S h
  unfold CFT.RR.LinSol at m0 m1 m2 ⊢
  refine ⟨by linear_combination α * m0.1 + β * m1.1 + γ * m2.1,
    by linear_combination α * m0.2.1 + β * m1.2.1 + γ * m2.2.1,
    by linear_combination α * m0.2.2.1 + β * m1.2.2.1 + γ * m2.2.2.1,
    by linear_combination α * m0.2.2.2 + β * m1.2.2.2 + γ * m2.2.2.2⟩

/-- 種類：組立て定理（振動数 2 の常微分方程式の解の形）。
    強さ：実関数の主張。エネルギーの議論による一意性
    (oq_osc_unique、κ = 4)を使う。
    仮定：p の微分が p1、p1 の微分が −4p。
    結論：p(η) = p(0)cos 2η + (p1(0)/2)sin 2η。 -/
theorem osc4_solution {p p1 : ℝ → ℝ}
    (hp : ∀ η, HasDerivAt p (p1 η) η)
    (hp1 : ∀ η, HasDerivAt p1 (-(4 * p η)) η) :
    ∀ η, p η = p 0 * cos (2 * η) + (p1 0 / 2) * sin (2 * η) := by
  have hcos2 : ∀ η, HasDerivAt (fun x => cos (2 * x)) (-(2 * sin (2 * η))) η := by
    intro η
    have h := (hasDerivAt_cos (2 * η)).comp η ((hasDerivAt_id η).const_mul 2)
    convert h using 1
    ring
  have hsin2 : ∀ η, HasDerivAt (fun x => sin (2 * x)) (2 * cos (2 * η)) η := by
    intro η
    have h := (hasDerivAt_sin (2 * η)).comp η ((hasDerivAt_id η).const_mul 2)
    convert h using 1
    ring
  have hcand : ∀ η, HasDerivAt
      (fun x => p 0 * cos (2 * x) + (p1 0 / 2) * sin (2 * x))
      (-2 * p 0 * sin (2 * η) + p1 0 * cos (2 * η)) η := by
    intro η
    have h := ((hcos2 η).const_mul (p 0)).add ((hsin2 η).const_mul (p1 0 / 2))
    convert h using 1
    ring
  have hcand1 : ∀ η, HasDerivAt
      (fun x => -2 * p 0 * sin (2 * x) + p1 0 * cos (2 * x))
      (-(4 * (p 0 * cos (2 * η) + (p1 0 / 2) * sin (2 * η)))) η := by
    intro η
    have h := ((hsin2 η).const_mul (-2 * p 0)).add ((hcos2 η).const_mul (p1 0))
    convert h using 1
    ring
  have key := CFT.OQ.oq_osc_unique (κ := 4) (by norm_num)
    (y := fun η => p η - (p 0 * cos (2 * η) + (p1 0 / 2) * sin (2 * η)))
    (y1 := fun η => p1 η - (-2 * p 0 * sin (2 * η) + p1 0 * cos (2 * η)))
    (fun η => (hp η).sub (hcand η))
    (fun η => by
      have h := (hp1 η).sub (hcand1 η)
      convert h using 1
      ring)
    (by simp) (by simp)
  intro η
  have hη := key η
  simp only at hη
  linarith

/-- 種類：組立て定理（L[f] = 0 から p と q の方程式の分離）。
    強さ：点ごとの代数的な主張。切り口 f = −C·p + q、
    f_ηη = −C·p2 + q2、f_χ = S·p に対する
    L[f] = S(f_ηη + f) − 3C·f_χ = 0 を、二つの (C, S) の値で使う。
    仮定：S² + C² = 1、S ≠ 0 なるすべての C、S で L[f] = 0。
    結論：p2 + 4p = 0 かつ q2 + q = 0。 -/
theorem L_eq_imp_ode (p q p2 q2 : ℝ)
    (hL : ∀ C S : ℝ, S ^ 2 + C ^ 2 = 1 → S ≠ 0 →
      S * ((-C * p2 + q2) + (-C * p + q)) - 3 * C * (S * p) = 0) :
    p2 + 4 * p = 0 ∧ q2 + q = 0 := by
  have h1 := hL 0 1 (by norm_num) (by norm_num)
  have h2 := hL (3 / 5) (4 / 5) (by norm_num) (by norm_num)
  have hq : q2 + q = 0 := by
    linear_combination h1
  refine ⟨by linear_combination (-25 / 12 : ℝ) * h2 + (5 / 3 : ℝ) * hq, hq⟩

/-- 種類：組立て定理（点ごとの分類：cos η の係数の消滅と
    ゲージモードの結合への帰着）。
    強さ：点ごとの代数的な主張。摂動の成分が
    f = −C(a(c² − s²) + b·2sc) + e·c + d·s の形
    (p = a cos 2η + b sin 2η、q = e cos η + d sin η の切り口)
    であることと、代数的に決まる δW の χ 微分の式を仮定として
    明示する。線形化方程式の導出と切り口の形への帰着は含めない。
    仮定：s² + c² = 1、C ≠ 0、S ≠ 0、成分の形、LinSol、
    δW_χ の式。
    結論：e = 0 であり、f、δW は三つのゲージモードの一次結合
    (係数 −d、−a、b)で書け、δW_η、δW_χ の値もその結合の値に
    一致する。 -/
theorem cap_linear_pointwise_classification
    (c s C S a b d e f fe fc fee fcc fec W We Wc : ℝ)
    (hcs : s ^ 2 + c ^ 2 = 1) (hC : C ≠ 0) (hS : S ≠ 0)
    (hf : f = -C * (a * (c ^ 2 - s ^ 2) + b * (2 * s * c)) + e * c + d * s)
    (hfe : fe = -C * (a * (-4 * s * c) + b * (2 * (c ^ 2 - s ^ 2)))
      + e * (-s) + d * c)
    (hfc : fc = S * (a * (c ^ 2 - s ^ 2) + b * (2 * s * c)))
    (hfee : fee = -C * (a * (-4 * (c ^ 2 - s ^ 2)) + b * (-8 * s * c))
      + e * (-c) + d * (-s))
    (hfcc : fcc = C * (a * (c ^ 2 - s ^ 2) + b * (2 * s * c)))
    (hfec : fec = S * (a * (-4 * s * c) + b * (2 * (c ^ 2 - s ^ 2))))
    (hLin : CFT.RR.LinSol c s C S f fe fc fee fcc fec W We Wc)
    (hWc : Wc = 2 * S * C * (a * c + b * s) - e * S
      - e * S ^ 3 / (2 * C ^ 2)) :
    e = 0 ∧
      f = (-d) * (-s) + (-a) * (C * (c ^ 2 - s ^ 2))
        + b * (-C * (2 * s * c)) ∧
      W = (-d) * 0 + (-a) * (-c * S ^ 2) + b * (s * S ^ 2) ∧
      We = S ^ 2 * (-a * s + b * c) ∧
      Wc = 2 * S * C * (a * c + b * s) := by
  rw [hf, hfe, hfc, hfee, hfcc, hfec] at hLin
  unfold CFT.RR.LinSol at hLin
  obtain ⟨hA, hB, hCeq, -⟩ := hLin
  have hWc16 : 16 * Wc = 16 * (S * (2 * C * (a * c + b * s) - e)) := by
    linear_combination (hA + hB) + 16 * S * (2 * C * (a * c + b * s) - e) * hcs
  have he : e = 0 := by
    have hdiv : e * S ^ 3 / (2 * C ^ 2) = 0 := by
      linear_combination hWc - (1 / 16 : ℝ) * hWc16
    rcases div_eq_zero_iff.mp hdiv with hnum | hden
    · rcases mul_eq_zero.mp hnum with he0 | hS3
      · exact he0
      · exact absurd ((pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hS3) hS
    · exfalso
      exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hC)) hden
  rw [he] at hA hB hCeq
  have hWe16 : 16 * We = 16 * (S ^ 2 * (-a * s + b * c)) := by
    linear_combination (hA - hB) - 16 * S ^ 2 * (a * s - b * c) * hcs
  have hWc' : Wc = 2 * S * C * (a * c + b * s) := by
    have h16 : (16 : ℝ) * Wc = 16 * (2 * S * C * (a * c + b * s)) := by
      rw [he] at hWc16
      linear_combination hWc16
    exact mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0) h16
  have hW8 : 8 * C * W = 8 * C * ((-d) * 0 + (-a) * (-c * S ^ 2)
      + b * (s * S ^ 2)) := by
    linear_combination hCeq + 8 * C * S ^ 2 * (a * c + b * s) * hcs
  refine ⟨he, by rw [hf, he]; ring,
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hC) hW8,
    mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0) hWe16, hWc'⟩

/-- 種類：組立て定理（帽子の線形摂動の分類）。
    強さ：固定した (η, χ) における主張。切り口
    f = −cos χ·p(η) + q(η) の形、L[f] = 0、代数的に決まる
    δW の χ 微分の式を仮定として明示する。線形化方程式の導出、
    f_χ/sin χ の χ 方向の定数性から切り口の形への帰着、極での
    正則性は含めない。
    仮定：cos χ ≠ 0、sin χ ≠ 0、p、q の微分可能性、すべての
    (C, S) での L[f] = 0、点 (η, χ) での LinSol、δW_χ の式。
    結論：q(0) = 0 であり、f と δW は三つのゲージモードの
    一次結合(係数 −q′(0)、−p(0)、p′(0)/2)で書け、
    δW_η、δW_χ の値もその結合の値に一致する。 -/
theorem cap_linear_classification
    {p p1 p2 q q1 q2 : ℝ → ℝ} {η χ W We Wc : ℝ}
    (hC : cos χ ≠ 0) (hS : sin χ ≠ 0)
    (hp : ∀ x, HasDerivAt p (p1 x) x)
    (hp1 : ∀ x, HasDerivAt p1 (p2 x) x)
    (hq : ∀ x, HasDerivAt q (q1 x) x)
    (hq1 : ∀ x, HasDerivAt q1 (q2 x) x)
    (hL : ∀ x C S : ℝ, S ^ 2 + C ^ 2 = 1 → S ≠ 0 →
      S * ((-C * p2 x + q2 x) + (-C * p x + q x)) - 3 * C * (S * p x) = 0)
    (hLin : CFT.RR.LinSol (cos η) (sin η) (cos χ) (sin χ)
      (-cos χ * p η + q η) (-cos χ * p1 η + q1 η) (sin χ * p η)
      (-cos χ * p2 η + q2 η) (cos χ * p η) (sin χ * p1 η) W We Wc)
    (hWc : Wc = 2 * sin χ * cos χ * (p 0 * cos η + (p1 0 / 2) * sin η)
      - q 0 * sin χ - q 0 * sin χ ^ 3 / (2 * cos χ ^ 2)) :
    q 0 = 0 ∧
      (-cos χ * p η + q η)
        = (-q1 0) * (-sin η) + (-p 0) * (cos χ * (cos η ^ 2 - sin η ^ 2))
          + (p1 0 / 2) * (-cos χ * (2 * sin η * cos η)) ∧
      W = (-q1 0) * 0 + (-p 0) * (-cos η * sin χ ^ 2)
        + (p1 0 / 2) * (sin η * sin χ ^ 2) ∧
      We = sin χ ^ 2 * (-p 0 * sin η + (p1 0 / 2) * cos η) ∧
      Wc = 2 * sin χ * cos χ * (p 0 * cos η + (p1 0 / 2) * sin η) := by
  have hode : ∀ x, p2 x + 4 * p x = 0 ∧ q2 x + q x = 0 :=
    fun x => L_eq_imp_ode (p x) (q x) (p2 x) (q2 x) (hL x)
  have hp_eq : ∀ x, p x = p 0 * cos (2 * x) + (p1 0 / 2) * sin (2 * x) :=
    osc4_solution hp (fun x => by
      convert hp1 x using 1
      have h := (hode x).1
      linarith)
  have hq_eq : ∀ x, q x = q 0 * cos x + q1 0 * sin x :=
    CFT.OQ.oq_osc_solution hq (fun x => by
      convert hq1 x using 1
      have h := (hode x).2
      linarith)
  have hp2_deriv : ∀ x, HasDerivAt p2 (-(4 * p1 x)) x := by
    intro x
    have hfun : p2 = fun y => -(4 * p y) := by
      funext y
      have h := (hode y).1
      linarith
    rw [hfun]
    have h := (hp x).const_mul (-4)
    convert h using 1
    · ext y
      ring
    · ring
  have hp1_eq : ∀ x, p1 x = p1 0 * cos (2 * x) + (p2 0 / 2) * sin (2 * x) :=
    osc4_solution hp1 hp2_deriv
  have hq2_deriv : ∀ x, HasDerivAt q2 (-q1 x) x := by
    intro x
    have hfun : q2 = fun y => -q y := by
      funext y
      have h := (hode y).2
      linarith
    rw [hfun]
    exact (hq x).neg
  have hq1_eq : ∀ x, q1 x = q1 0 * cos x + q2 0 * sin x :=
    CFT.OQ.oq_osc_solution hq1 hq2_deriv
  have hcs : sin η ^ 2 + cos η ^ 2 = 1 := sin_sq_add_cos_sq η
  have hpη : p η = p 0 * (cos η ^ 2 - sin η ^ 2)
      + (p1 0 / 2) * (2 * sin η * cos η) := by
    rw [hp_eq η, cos_two_mul, sin_two_mul]
    linear_combination (p 0) * hcs
  have hp1η : p1 η = p 0 * (-4 * sin η * cos η)
      + (p1 0 / 2) * (2 * (cos η ^ 2 - sin η ^ 2)) := by
    have hp20 : p2 0 = -4 * p 0 := by
      have h := (hode 0).1
      linarith
    rw [hp1_eq η, hp20, cos_two_mul, sin_two_mul]
    linear_combination (p1 0) * hcs
  have hqη : q η = q 0 * cos η + q1 0 * sin η := hq_eq η
  have hq1η : q1 η = q 0 * (-sin η) + q1 0 * cos η := by
    have hq20 : q2 0 = -q 0 := by
      have h := (hode 0).2
      linarith
    rw [hq1_eq η, hq20]
    ring
  have hp2η : p2 η = p 0 * (-4 * (cos η ^ 2 - sin η ^ 2))
      + (p1 0 / 2) * (-8 * sin η * cos η) := by
    have h : p2 η = -4 * p η := by
      have h1 := (hode η).1
      linarith
    rw [h, hpη]
    ring
  have hq2η : q2 η = q 0 * (-cos η) + q1 0 * (-sin η) := by
    have h : q2 η = -q η := by
      have h1 := (hode η).2
      linarith
    rw [h, hqη]
    ring
  exact cap_linear_pointwise_classification (cos η) (sin η) (cos χ) (sin χ)
    (p 0) (p1 0 / 2) (q1 0) (q 0)
    (-cos χ * p η + q η) (-cos χ * p1 η + q1 η) (sin χ * p η)
    (-cos χ * p2 η + q2 η) (cos χ * p η) (sin χ * p1 η) W We Wc
    hcs hC hS
    (by rw [hpη, hqη]; ring)
    (by rw [hp1η, hq1η]; ring)
    (by rw [hpη])
    (by rw [hp2η, hq2η]; ring)
    (by rw [hpη])
    (by rw [hp1η])
    hLin hWc

end CFT.CapLinearGauge
