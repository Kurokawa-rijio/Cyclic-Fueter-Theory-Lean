/-
F5:共形変換でトールマン宇宙へ移す(共形な場では粒子生成 0)(2026-11-24、G/Q/F/R 集中日)

命題帳 F の方針:アインシュタイン静的宇宙 ℝ × S³(ESU、計量 ĝ = −dη² + dΩ₃²、
R̂ = 6)の上で量子化し、共形変換 Ω でトールマン宇宙(閉じた FRW、g = Ω²ĝ)へ移す。
共形結合スカラーの式 □̂φ = φ(□̂ = −∂_η² + Δ_{S³}、Δ_{S³} の固有値 −(n²−1)、
n ≥ 1、縮退 n²)は Ω の式 □̂Ω = Ω と同じ形で、帽子 Ω = ℓ cos η については
足場 `CFT.Conformal.cap_box` で □̂Ω = Ω が済んでいる。

ここで示すこと(すべて代数・微分の恒等式の水準):
* 場の再定義 χ = a·φ(a = Ω(η)、物理場 φ = χ/a)について、商の微分の恒等式から
φ の物理側の式 φ″ + 2(a′/a)φ′ + (n²−1)φ = 0 は、右辺が
(χ″ − (a″/a)χ + (n²−1)χ)/a に帰着する(`f5_reduction_identity`)。
帽子では a″/a = −1(`f5_scale_ratio_neg_one`、cap_box から)なので、
共形結合の寄与 +1 が (n²−1) と合わさって振動数² がちょうど n² になり、
物理側の式 ⇔ ESU 側のモード方程式 χ″ + n²χ = 0(`f5_conformal_equiv`、
`f5_mode_equiv`)。これが「モード関数 e^{−inη} がそのまま移る」ことの代数的な中身。
* 実モード A cos nη + B sin nη は χ″ + n²χ = 0 をみたす(`f5_mode_ode`)。
複素正周波数モード v = cos nη − i sin nη は v′ = −in·v をみたし
(`f5_modeC_deriv_eq`)、Bogoliubov 係数の抽出公式
β = ((w + w′/(in))/2)·e^{−inη}、α = ((w − w′/(in))/2)·e^{+inη}
(sympy で一般の α e^{−inη} + β e^{+inη} に対して抽出が正しいことを照合済み)
に w = v を入れると β = 0、α = 1(`f5_beta_of_positive_mode`、
`f5_alpha_of_positive_mode`)。正周波数は正周波数にしか移らないので、
粒子数 Σ|β_k|² = 0(`f5_particle_number_zero`):共形真空は保たれ粒子生成は 0。
* 応力の共形変換:状態の寄与は ρ → ρ/a⁴ の形で移り(FRWQuantumStress の
ħκ₁/a⁴)、p = ρ/3 なら跡ゼロ −ρ + 3p = 0 は移した先でも保たれる
(`f5_stress_scaling`、`f5_trace_preserved`)。物理側のスカラー曲率は
R = 6/Ω² − 6□̂Ω/Ω³ = 0(sympy 照合済み、足場の変換公式と □̂Ω = Ω から)。
* 共形でない場で壊れる点の同定:質量項は物理側で m²a²φ として入るため、
移した方程式は χ″ + (n² + m²a(η)²)χ = 0 となり、振動数² が η 依存になる
(`f5_mass_equiv`)。実際 a = ℓ cos η では η = 0 と η = π/2 で値が違う
(`f5_mass_frequency_nonconstant`)ので、正・負周波数の混合(β ≠ 0)が起こる
機構がここに入る。結合定数 ξ については、ESU 側の零次係数は
ξR̂ + (6ξ−1)(□̂Ω/Ω) = 12ξ − 1 で、共形値 1 と一致するのは ξ = 1/6 のとき
だけ(`f5_xi_coefficient`)。ただし帽子では □̂Ω/Ω = 1 が定数なので、
ξ ≠ 1/6 でも係数のずれは定数の振動数シフトに留まる(混合が起こるのは
一般の a(η) の場合)という留保がつく。

残る部分(このファイルでは扱わない):フォック空間の構成そのもの(F1 の領分)、
質量項がある場合の β_k の実際の値の計算(モード方程式は η 依存の振動数をもつ
ため解析が要る)、相互作用がある場合(F7)。
sympy 照合:商の 2 階微分の閉形式、帰着恒等式、共形の場合・質量の場合の帰着、
複素モードの微分、cos/sin の Wronskian = ω、R[Ω²ĝ] = 0、Bogoliubov 抽出公式、
跡ゼロの保存、ξ の係数 12ξ − 1。
-/
import CFT.Spherical.ConformalFrameOmega
import CFT.Quantum.QuantumStressBackreaction
import CFT.Quantum.FRWQuantumStress

namespace CFT.F5

open Real

/-! ### 1. 帽子のスケール因子 a(η) = ℓ cos η(足場 cap_box の再掲と比) -/

/-- 帽子 a = ℓ cos η の 1 階微分(足場 `CFT.Conformal.cap_box` の第 1 成分) -/
theorem f5_scale_hasDerivAt (ℓ η: ℝ):
HasDerivAt (fun e => ℓ * Real.cos e) (-(ℓ * Real.sin η)) η:=
(CFT.Conformal.cap_box ℓ η).1

/-- 帽子 a = ℓ cos η の 2 階微分(足場 `CFT.Conformal.cap_box` の第 2 成分) -/
theorem f5_scale_second_hasDerivAt (ℓ η: ℝ):
HasDerivAt (fun e => -(ℓ * Real.sin e)) (-(ℓ * Real.cos η)) η:=
(CFT.Conformal.cap_box ℓ η).2.1

/-- □̂a = −a″ = a(帽子、足場 `CFT.Conformal.cap_box` の第 3 成分) -/
theorem f5_scale_box_value (ℓ η: ℝ):
-(-(ℓ * Real.cos η)) = ℓ * Real.cos η:=
(CFT.Conformal.cap_box ℓ η).2.2

/-- a″/a = −1(a ≠ 0 の点で)。共形結合の寄与 +1 の出所 -/
theorem f5_scale_ratio_neg_one (ℓ η: ℝ) (h: ℓ * Real.cos η ≠ 0):
(-(ℓ * Real.cos η)) / (ℓ * Real.cos η) = -1:= by
have e: -(ℓ * Real.cos η) = -1 * (ℓ * Real.cos η):= by ring
rw [e, mul_div_cancel_right₀ _ h]

/-! ### 2. 場の再定義 φ = χ/a の帰着恒等式 -/

/-- 商 χ/a の 1 階微分(Mathlib の `HasDerivAt.div` の形) -/
theorem f5_quotient_hasDerivAt {χ a: ℝ → ℝ} {X₁ A₁ η: ℝ}
(hχ: HasDerivAt χ X₁ η) (ha: HasDerivAt a A₁ η) (h0: a η ≠ 0):
HasDerivAt (fun e => χ e / a e) ((X₁ * a η - χ η * A₁) / (a η) ^ 2) η:=
hχ.div ha h0

/-- 帰着恒等式:φ = χ/A の微分値(商の公式による 1 階・2 階の値)を
物理側の式 φ″ + 2(A′/A)φ′ + cφ に入れると (χ″ − (A″/A)χ + cχ)/A になる。
sympy で照合済み(φ″ の閉形式も含む) -/
theorem f5_reduction_identity (X₀ X₁ X₂ A₀ A₁ A₂ c: ℝ) (hA: A₀ ≠ 0):
((X₂ * A₀ - X₀ * A₂) / A₀ ^ 2 - 2 * A₁ * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 3))
+ 2 * (A₁ / A₀) * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 2) + c * (X₀ / A₀)
= (X₂ - (A₂ / A₀) * X₀ + c * X₀) / A₀:= by
field_simp
ring

/-- A″/A = −1(帽子)のとき:物理側の式 = 0 ⇔ χ″ + (c+1)χ = 0。
(c+1) の +1 が共形結合 R̂/6 = 1 の寄与 -/
theorem f5_conformal_equiv (X₀ X₁ X₂ A₀ A₁ c: ℝ) (hA: A₀ ≠ 0):
((X₂ * A₀ - X₀ * (-A₀)) / A₀ ^ 2 - 2 * A₁ * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 3))
+ 2 * (A₁ / A₀) * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 2) + c * (X₀ / A₀) = 0
↔ X₂ + (c + 1) * X₀ = 0:= by
have hid:= f5_reduction_identity X₀ X₁ X₂ A₀ A₁ (-A₀) c hA
have e: (X₂ - ((-A₀) / A₀) * X₀ + c * X₀) / A₀ = (X₂ + (c + 1) * X₀) / A₀:= by
  rw [neg_div, div_self hA]
  congr 1
  ring
rw [hid, e, div_eq_zero_iff]
constructor
· rintro (h | h)
  · exact h
  · exact absurd h hA
· intro h
  exact Or.inl h

/-- モード版:c = ω² − 1(S³ の空間固有値)なら、物理側の式 = 0 ⇔ χ″ + ω²χ = 0 -/
theorem f5_mode_equiv (X₀ X₁ X₂ A₀ A₁ ω: ℝ) (hA: A₀ ≠ 0):
((X₂ * A₀ - X₀ * (-A₀)) / A₀ ^ 2 - 2 * A₁ * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 3))
+ 2 * (A₁ / A₀) * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 2) + (ω ^ 2 - 1) * (X₀ / A₀) = 0
↔ X₂ + ω ^ 2 * X₀ = 0:= by
have h:= f5_conformal_equiv X₀ X₁ X₂ A₀ A₁ (ω ^ 2 - 1) hA
rwa [show ω ^ 2 - 1 + 1 = ω ^ 2 by ring] at h

/-- 振動数の勘定:(空間固有値 ω²−1) + (共形結合の寄与 1) = ω² -/
theorem f5_conformal_frequency (ω: ℝ):
(ω ^ 2 - 1) + 1 = ω ^ 2:= by ring

/-- 場の対応そのもの:a·(χ/a) = χ(a ≠ 0)。トールマンの場 φ = χ/a と
ESU の場 χ はこの再定義で 1 対 1 に対応する -/
theorem f5_field_correspondence (χ a: ℝ → ℝ) (η: ℝ) (h: a η ≠ 0):
a η * (χ η / a η) = χ η:= by
rw [mul_comm]
exact div_mul_cancel₀ _ h

/-! ### 3. 実モード:χ = A cos ωη + B sin ωη は χ″ + ω²χ = 0 をみたす -/

/-- モード関数の 1 階微分 -/
theorem f5_mode_hasDerivAt (A B ω t: ℝ):
HasDerivAt (fun s => A * Real.cos (ω * s) + B * Real.sin (ω * s))
(-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t:= by
have hcos: HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t:=
(hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)
have hsin: HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t:=
(hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)
have h:= (hcos.const_mul A).add (hsin.const_mul B)
convert h using 1
ring

/-- モード関数の導関数の微分 -/
theorem f5_mode_second_hasDerivAt (A B ω t: ℝ):
HasDerivAt (fun s => -A * ω * Real.sin (ω * s) + B * ω * Real.cos (ω * s))
(-ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t))) t:= by
have hcos: HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t:=
(hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)
have hsin: HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t:=
(hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)
have h:= ((hsin.const_mul (-A * ω)).add (hcos.const_mul (B * ω)))
convert h using 1 <;> ring

/-- モード方程式 χ″ = −ω²χ(ESU の正周波数モードの時間部分) -/
theorem f5_mode_ode (A B ω t: ℝ):
deriv (deriv (fun s => A * Real.cos (ω * s) + B * Real.sin (ω * s))) t
= -ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t)):= by
have hderiv: deriv (fun s => A * Real.cos (ω * s) + B * Real.sin (ω * s))
= fun s => -A * ω * Real.sin (ω * s) + B * ω * Real.cos (ω * s):=
funext fun s => (f5_mode_hasDerivAt A B ω s).deriv
rw [hderiv]
exact (f5_mode_second_hasDerivAt A B ω t).deriv

/-- cos/sin モードの Wronskian は ω で一定(正・負周波数の独立性と規格化の保存) -/
theorem f5_wronskian_cos_sin (ω η: ℝ):
Real.cos (ω * η) * (ω * Real.cos (ω * η))
- (-(ω * Real.sin (ω * η))) * Real.sin (ω * η) = ω:= by
have h:= Real.cos_sq_add_sin_sq (ω * η)
linear_combination ω * h

/-! ### 4. 複素正周波数モードと Bogoliubov 係数 -/

/-- 複素正周波数モード v(η) = e^{−iωη} = cos ωη − i sin ωη -/
noncomputable def f5ModeC (ω η: ℝ): ℂ:=
(Real.cos (ω * η): ℂ) - (Real.sin (ω * η): ℂ) * Complex.I

/-- 共役モード v̄(η) = e^{+iωη} = cos ωη + i sin ωη -/
noncomputable def f5ModeCbar (ω η: ℝ): ℂ:=
(Real.cos (ω * η): ℂ) + (Real.sin (ω * η): ℂ) * Complex.I

/-- Bogoliubov 係数 β の抽出式:β = ((w + w′/(iω))/2)·e^{−iωη}。
一般の w = α e^{−iωη} + β e^{+iωη} に対して β を返すことを sympy で照合済み -/
noncomputable def f5Beta (ω: ℝ) (w w': ℂ) (η: ℝ): ℂ:=
((w + w' / (Complex.I * (ω: ℂ))) / 2) * f5ModeC ω η

/-- Bogoliubov 係数 α の抽出式:α = ((w − w′/(iω))/2)·e^{+iωη} -/
noncomputable def f5Alpha (ω: ℝ) (w w': ℂ) (η: ℝ): ℂ:=
((w - w' / (Complex.I * (ω: ℂ))) / 2) * f5ModeCbar ω η

/-- 正周波数モードの微分:v の成分ごとの微分(−ω sin ωη, −ω cos ωη を実部・虚部にもつ)
は −iω·v に等しい。sympy 照合済み -/
theorem f5_modeC_deriv_eq (ω η: ℝ):
((-(ω * Real.sin (ω * η)): ℝ): ℂ)
- (((ω * Real.cos (ω * η)): ℝ): ℂ) * Complex.I
= -Complex.I * (ω: ℂ) * f5ModeC ω η:= by
rw [Complex.ext_iff]
simp only [f5ModeC, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
Complex.I_re, Complex.I_im]
constructor <;> ring

/-- v·v̄ = 1(|e^{−iωη}| = 1、規格化の保存) -/
theorem f5_modeC_mul_bar (ω η: ℝ):
f5ModeC ω η * f5ModeCbar ω η = 1:= by
rw [Complex.ext_iff]
simp only [f5ModeC, f5ModeCbar, Complex.mul_re, Complex.mul_im, Complex.add_re,
Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
refine ⟨?_,?_⟩
· linear_combination Real.cos_sq_add_sin_sq (ω * η)
· ring

/-- 正周波数モード w = v(w′ = −iωv)について β = 0:
正周波数は負周波数に混ざらない -/
theorem f5_beta_of_positive_mode (ω η: ℝ) (hω: ω ≠ 0):
f5Beta ω (f5ModeC ω η) (-Complex.I * (ω: ℂ) * f5ModeC ω η) η = 0:= by
have hI: (Complex.I * (ω: ℂ)) ≠ 0:=
mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
have e: -Complex.I * (ω: ℂ) * f5ModeC ω η
= (Complex.I * (ω: ℂ)) * (- f5ModeC ω η):= by ring
unfold f5Beta
rw [e, mul_div_cancel_left₀ _ hI, add_neg_cancel, zero_div, zero_mul]

/-- 同じモードについて α = 1:対応は恒等で、位相のずれもない -/
theorem f5_alpha_of_positive_mode (ω η: ℝ) (hω: ω ≠ 0):
f5Alpha ω (f5ModeC ω η) (-Complex.I * (ω: ℂ) * f5ModeC ω η) η = 1:= by
have hI: (Complex.I * (ω: ℂ)) ≠ 0:=
mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
have e: -Complex.I * (ω: ℂ) * f5ModeC ω η
= (Complex.I * (ω: ℂ)) * (- f5ModeC ω η):= by ring
have e2: f5ModeC ω η - - f5ModeC ω η = 2 * f5ModeC ω η:= by ring
unfold f5Alpha
rw [e, mul_div_cancel_left₀ _ hI, e2,
mul_div_cancel_left₀ _ (by norm_num: (2: ℂ) ≠ 0)]
exact f5_modeC_mul_bar ω η

/-- 粒子数:全モードで β_k = 0 なら ⟨N⟩ = Σ_k |β_k|² = 0(共形真空が保たれる) -/
theorem f5_particle_number_zero {ι: Type*} (s: Finset ι) (β: ι → ℂ)
(h: ∀ k ∈ s, β k = 0):
∑ k ∈ s, Complex.normSq (β k) = 0:= by
refine Finset.sum_eq_zero fun k hk =>?_
rw [h k hk]
simp

/-! ### 5. 応力テンソルの共形変換 -/

/-- 状態の寄与のスケーリング:ρ_phys = ρ_ESU/a⁴(FRWQuantumStress の ħκ₁/a⁴ の形)。
a⁴ を掛け戻すと ESU の値に戻る -/
theorem f5_stress_scaling (ρ a: ℝ) (ha: a ≠ 0):
(ρ / a ^ 4) * a ^ 4 = ρ:=
div_mul_cancel₀ ρ (pow_ne_zero 4 ha)

/-- 跡ゼロの保存:p = ρ/3(輻射)なら、ρ, p をともに a⁴ で割っても −ρ + 3p = 0 のまま -/
theorem f5_trace_preserved (ρ p a: ℝ) (hp: p = ρ / 3):
-(ρ / a ^ 4) + 3 * (p / a ^ 4) = 0:= by
rw [hp]
ring

/-! ### 6. 共形でない場で壊れる点 -/

/-- 質量項:物理側で m²a²φ として入るため、帰着した方程式は
χ″ + (ω² + m²A₀²)χ = 0 となり、振動数² が η 依存になる。sympy 照合済み -/
theorem f5_mass_equiv (X₀ X₁ X₂ A₀ A₁ ω m: ℝ) (hA: A₀ ≠ 0):
((X₂ * A₀ - X₀ * (-A₀)) / A₀ ^ 2 - 2 * A₁ * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 3))
+ 2 * (A₁ / A₀) * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 2) + (ω ^ 2 - 1) * (X₀ / A₀)
+ m ^ 2 * A₀ ^ 2 * (X₀ / A₀) = 0
↔ X₂ + (ω ^ 2 + m ^ 2 * A₀ ^ 2) * X₀ = 0:= by
have hid:= f5_reduction_identity X₀ X₁ X₂ A₀ A₁ (-A₀) (ω ^ 2 - 1) hA
have e: ((X₂ * A₀ - X₀ * (-A₀)) / A₀ ^ 2 - 2 * A₁ * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 3))
+ 2 * (A₁ / A₀) * ((X₁ * A₀ - X₀ * A₁) / A₀ ^ 2) + (ω ^ 2 - 1) * (X₀ / A₀)
+ m ^ 2 * A₀ ^ 2 * (X₀ / A₀)
= (X₂ + (ω ^ 2 + m ^ 2 * A₀ ^ 2) * X₀) / A₀:= by
  rw [hid]
  rw [neg_div, div_self hA]
  field_simp
  ring
rw [e, div_eq_zero_iff]
constructor
· rintro (h | h)
  · exact h
  · exact absurd h hA
· intro h
  exact Or.inl h

/-- 質量があると振動数² は η 依存:帽子 a = ℓ cos η では η = 0 で ω² + m²ℓ²、
η = π/2 で ω² となり、m ≠ 0, ℓ ≠ 0 なら両者は違う(定数振動数ではない) -/
theorem f5_mass_frequency_nonconstant (ω m ℓ: ℝ) (hm: m ≠ 0) (hℓ: ℓ ≠ 0):
ω ^ 2 + m ^ 2 * (ℓ * Real.cos 0) ^ 2 ≠ ω ^ 2 + m ^ 2 * (ℓ * Real.cos (π / 2)) ^ 2:= by
simp only [Real.cos_zero, Real.cos_pi_div_two]
rw [ne_eq, add_left_cancel_iff]
have e: m ^ 2 * (ℓ * 1) ^ 2 = (m * ℓ) ^ 2:= by ring
rw [e]
simp [pow_ne_zero 2 (mul_ne_zero hm hℓ)]

/-- 結合定数 ξ の診断:ESU 側の零次係数は ξR̂ + (6ξ−1)(□̂Ω/Ω) = 6ξ + (6ξ−1)·1 = 12ξ − 1 で、
共形結合の値 1 と一致するのは ξ = 1/6 のときだけ。sympy 照合済み -/
theorem f5_xi_coefficient (ξ: ℝ):
6 * ξ + (6 * ξ - 1) * 1 = 12 * ξ - 1 ∧ (12 * ξ - 1 = 1 ↔ ξ = 1 / 6):= by
refine ⟨by ring,?_⟩
constructor <;> intro h <;> linarith

end CFT.F5
