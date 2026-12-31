/-
  土台①の 1 段目：Einstein の式を、複素四元数 ℍ[ℂ] の一つの式で書く（一般の正規直交枠、1 点での代数）。

  I は i, j, k と可換な虚数単位（ℂ の I）。枠は E = e⁰ + I(e¹ i + e² j + e³ k)、その基底が `B 0 = 1`、`B n = I i, I j, I k`。
  接続 A と曲率 F は純虚の複素四元数 (p + I q)·(i, j, k)（`im p q`）。x* は I の符号だけを変えたもの（`cc`）。
    1. `act`：F B_c − B_c F* = Σ_d Ω^d_c B_d。純虚の複素四元数は、so(1,3) の行列 Ω（`Om`）として枠に作用する
    2. `torsion_unique`：捩れ 0 の式 dE + A∧E + E∧A* = 0 をみたす A は、dE の値（a, b に反対称）からただ一つに決まる（存在も含む）
    3. `einstein_dual`：⋆(F∧E + E∧F*)_d = I Σ_c η_d η_c G_dc B_c。G は Ω を縮約して作った Einstein テンソル。
       F は任意の 2 形式（F_ab = −F_ba）で、Bianchi は仮定しない
       `einstein_of_bianchi`：第 1 Bianchi（D²E = F∧E − E∧F* = 0）のもとで ⋆(F∧E)_d = (I/2) Σ_c η_d η_c G_dc B_c
    4. `stress_product`：𝔉 = E + I B（電場と磁場）とすると 𝔉 B_a 𝔉† = −2 Σ_c η_c T_ac B_c。T は Maxwell の応力
    5. `einstein_iff`：第 1 Bianchi（3 の仮定 `hB`）のもとで、G = κ Σ_色 T ⇔ ⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†

  ⋆ は `dual`：(⋆T)_d = (T₁₂₃, −T₀₂₃, T₀₁₃, −T₀₁₂)。ε_{0123} = +1 の Hodge 双対の添字 d を η で上げた成分にあたる。
  向きか縮約の順を逆にすると、右辺の符号が変わる。

  断り：
    * 1 点での代数。dE の値 τ と、曲率の値 p, q は与えられた数で、F = dA + A∧A の微分はここでは扱わない
    * 座標の計量から作った Einstein テンソルとの一致は `QuaternionCurvature.lean` の `einstein_eq`
    * `hB` は仮定で、捩れ 0 からの導出はここではしない
    * T は成分で定義した。F_{i0} = e_i、F_{ij} = ε_{ijk} b_k とした F_ac F_b^c − (1/4)η_ab F² に等しいが、その一致は定理にしていない
    * 作用から出したものではない。Einstein の式と応力の形は入力で、その書き直しである
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option maxHeartbeats 1600000

namespace CFT.QEinstein

open Quaternion Finset

/-- I の符号だけを変える -/
def cc (x : ℍ[ℂ]) : ℍ[ℂ] :=
  ⟨(starRingEnd ℂ) x.re, (starRingEnd ℂ) x.imI, (starRingEnd ℂ) x.imJ, (starRingEnd ℂ) x.imK⟩

/-- 純虚の複素四元数 (p + I q)·(i, j, k) -/
def im (p q : Fin 3 → ℝ) : ℍ[ℂ] := ⟨0, ⟨p 0, q 0⟩, ⟨p 1, q 1⟩, ⟨p 2, q 2⟩⟩

theorem im_surj {x : ℍ[ℂ]} (h : x.re = 0) : ∃ p q, x = im p q :=
  ⟨![x.imI.re, x.imJ.re, x.imK.re], ![x.imI.im, x.imJ.im, x.imK.im], by ext <;> simp [im, h]⟩

/-- 枠の基底 1、I i、I j、I k -/
def B : Fin 4 → ℍ[ℂ] := ![⟨1, 0, 0, 0⟩, ⟨0, ⟨0, 1⟩, 0, 0⟩, ⟨0, 0, ⟨0, 1⟩, 0⟩, ⟨0, 0, 0, ⟨0, 1⟩⟩]

/-- 計量の符号 (−, +, +, +) -/
def eta : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- Σ_c x_c B_c を成分で書いたもの -/
def vec (x : Fin 4 → ℝ) : ℍ[ℂ] := ⟨⟨x 0, 0⟩, ⟨0, x 1⟩, ⟨0, x 2⟩, ⟨0, x 3⟩⟩

theorem vec_eq (x : Fin 4 → ℝ) : vec x = ∑ c, ((x c : ℝ) : ℂ) • B c := by
  rw [Fin.sum_univ_four]
  ext <;> apply Complex.ext <;> simp [vec, B]

theorem vec_inj {x y : Fin 4 → ℝ} (h : vec x = vec y) : x = y := by
  have h0 := congrArg (fun z : ℍ[ℂ] => z.re.re) h
  have h1 := congrArg (fun z : ℍ[ℂ] => z.imI.im) h
  have h2 := congrArg (fun z : ℍ[ℂ] => z.imJ.im) h
  have h3 := congrArg (fun z : ℍ[ℂ] => z.imK.im) h
  funext c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- so(1,3) の行列 Ω^d_c：p は回転、q はブースト -/
def Om {S : Type*} [Ring S] (p q : Fin 3 → S) : Fin 4 → Fin 4 → S :=
  ![![0, 2 * q 0, 2 * q 1, 2 * q 2], ![2 * q 0, 0, -2 * p 2, 2 * p 1],
    ![2 * q 1, 2 * p 2, 0, -2 * p 0], ![2 * q 2, -2 * p 1, 2 * p 0, 0]]

/-- 純虚の複素四元数は、X ↦ F X − X F* で枠に so(1,3) として作用する -/
theorem act (p q : Fin 3 → ℝ) (c : Fin 4) :
    im p q * B c - B c * cc (im p q) = vec (fun d => Om p q d c) := by
  fin_cases c <;> ext <;> apply Complex.ext <;> simp [im, B, cc, vec, Om] <;> ring

/-- Ω は計量 η を保つ -/
theorem Om_eta (p q : Fin 3 → ℝ) (d c : Fin 4) : eta d * Om p q d c = -(eta c * Om p q c d) := by
  fin_cases d <;> fin_cases c <;> simp [eta, Om]

/-! ### 捩れ 0 の接続は一つ -/

/-- 捩れ 0 の式の (a, b) 成分：dE(a, b) + (A∧E)(a, b) + (E∧A*)(a, b) = 0。τ d a b は dE の B_d の成分 -/
def TorsionFree (τ : Fin 4 → Fin 4 → Fin 4 → ℝ) (p q : Fin 4 → Fin 3 → ℝ) : Prop :=
  ∀ a b, vec (fun d => τ d a b) + (im (p a) (q a) * B b - im (p b) (q b) * B a)
    + (B a * cc (im (p b) (q b)) - B b * cc (im (p a) (q a))) = 0

theorem vec_add (x y : Fin 4 → ℝ) : vec x + vec y = vec (fun c => x c + y c) := by
  ext <;> apply Complex.ext <;> simp [vec]
theorem vec_sub (x y : Fin 4 → ℝ) : vec x - vec y = vec (fun c => x c - y c) := by
  ext <;> apply Complex.ext <;> simp [vec]
theorem vec_zero : vec (fun _ => 0) = 0 := by
  ext <;> apply Complex.ext <;> simp [vec]

theorem torsion_real (τ : Fin 4 → Fin 4 → Fin 4 → ℝ) (p q : Fin 4 → Fin 3 → ℝ) :
    TorsionFree τ p q ↔ ∀ d a b, τ d a b + Om (p a) (q a) d b - Om (p b) (q b) d a = 0 := by
  have k : ∀ a b, vec (fun d => τ d a b) + (im (p a) (q a) * B b - im (p b) (q b) * B a)
      + (B a * cc (im (p b) (q b)) - B b * cc (im (p a) (q a)))
      = vec (fun d => τ d a b + Om (p a) (q a) d b - Om (p b) (q b) d a) := by
    intro a b
    rw [← vec_sub, ← vec_add, ← act, ← act]
    abel
  unfold TorsionFree
  constructor
  · intro h d a b
    have h1 := h a b
    rw [k, ← vec_zero] at h1
    exact congrFun (vec_inj h1) d
  · intro h a b
    rw [k, ← vec_zero]
    congr 1
    funext d
    exact h d a b

/-- 接続の成分の公式 -/
noncomputable def K (τ : Fin 4 → Fin 4 → Fin 4 → ℝ) (d b a : Fin 4) : ℝ :=
  (-(eta d * τ d a b) - eta a * τ a d b + eta b * τ b a d) / 2

noncomputable def solP (τ : Fin 4 → Fin 4 → Fin 4 → ℝ) (a : Fin 4) : Fin 3 → ℝ := ![K τ 3 2 a / 2, K τ 1 3 a / 2, K τ 2 1 a / 2]
noncomputable def solQ (τ : Fin 4 → Fin 4 → Fin 4 → ℝ) (a : Fin 4) : Fin 3 → ℝ := ![-K τ 0 1 a / 2, -K τ 0 2 a / 2, -K τ 0 3 a / 2]

/-- 捩れ 0 なら、Ω は公式で決まる -/
theorem K_of_torsion {τ : Fin 4 → Fin 4 → Fin 4 → ℝ} {p q : Fin 4 → Fin 3 → ℝ}
    (h : ∀ d a b, τ d a b + Om (p a) (q a) d b - Om (p b) (q b) d a = 0) (d b a : Fin 4) :
    eta d * Om (p a) (q a) d b = K τ d b a := by
  unfold K
  linear_combination (1 / 2 * eta d) * h d a b + (1 / 2 * eta a) * h a d b - (1 / 2 * eta b) * h b a d
    + 1 / 2 * Om_eta (p a) (q a) d b - 1 / 2 * Om_eta (p d) (q d) a b + 1 / 2 * Om_eta (p b) (q b) d a

theorem Om_sol {τ : Fin 4 → Fin 4 → Fin 4 → ℝ} (hτ : ∀ d a b, τ d a b = -τ d b a) (d b a : Fin 4) :
    Om (solP τ a) (solQ τ a) d b = eta d * K τ d b a := by
  have s : ∀ d b, K τ d b a = -K τ b d a := by
    intro d b
    unfold K
    rw [hτ a b d]
    ring
  have z : ∀ d, K τ d d a = 0 := fun d => by linarith [s d d]
  fin_cases d <;> fin_cases b <;> simp [Om, solP, solQ, eta, z] <;>
    linarith [s 1 0, s 2 0, s 3 0, s 1 2, s 3 1, s 2 3]

/-- dE の値を決めると、捩れ 0 の接続 A がただ一つある -/
theorem torsion_unique {τ : Fin 4 → Fin 4 → Fin 4 → ℝ} (hτ : ∀ d a b, τ d a b = -τ d b a) :
    ∃! A : (Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ), TorsionFree τ A.1 A.2 := by
  have e2 : ∀ d, eta d * eta d = 1 := by intro d; fin_cases d <;> simp [eta]
  refine ⟨(solP τ, solQ τ), ?_, ?_⟩
  · show TorsionFree τ (solP τ) (solQ τ)
    rw [torsion_real]
    intro d a b
    rw [Om_sol hτ, Om_sol hτ]
    unfold K
    linear_combination (-(τ d a b)) * e2 d + (eta d * eta d / 2) * hτ d b a - (eta d * eta a / 2) * hτ a d b
      + (eta d * eta b / 2) * hτ b a d
  · rintro ⟨p, q⟩ h
    replace h : TorsionFree τ p q := h
    rw [torsion_real] at h
    have k := K_of_torsion h
    refine Prod.ext (funext fun a => funext fun n => ?_) (funext fun a => funext fun n => ?_)
    · have h1 := k 3 2 a
      have h2 := k 1 3 a
      have h3 := k 2 1 a
      simp [eta, Om] at h1 h2 h3
      fin_cases n <;> simp [solP] <;> linarith
    · have h1 := k 0 1 a
      have h2 := k 0 2 a
      have h3 := k 0 3 a
      simp [eta, Om] at h1 h2 h3
      fin_cases n <;> simp [solQ] <;> linarith

/-! ### ⋆(F∧E) は Einstein テンソル -/

/-- 3 形式 T の双対：T(1,2,3)、−T(0,2,3)、T(0,1,3)、−T(0,1,2) -/
def dual (T : Fin 4 → Fin 4 → Fin 4 → ℍ[ℂ]) : Fin 4 → ℍ[ℂ] := ![T 1 2 3, -T 0 2 3, T 0 1 3, -T 0 1 2]

/-- F∧E の (a, b, c) 成分。F(a, b) = im (p a b) (q a b) -/
def FE (p q : Fin 4 → Fin 4 → Fin 3 → ℝ) (a b c : Fin 4) : ℍ[ℂ] :=
  im (p a b) (q a b) * B c + im (p b c) (q b c) * B a + im (p c a) (q c a) * B b

/-- E∧F* の (a, b, c) 成分 -/
def EF (p q : Fin 4 → Fin 4 → Fin 3 → ℝ) (a b c : Fin 4) : ℍ[ℂ] :=
  B c * cc (im (p a b) (q a b)) + B a * cc (im (p b c) (q b c)) + B b * cc (im (p c a) (q c a))

/-- Ricci：Ω^a_c(a, b) の縮約 -/
def Ric (p q : Fin 4 → Fin 4 → Fin 3 → ℝ) (c b : Fin 4) : ℝ := ∑ a, Om (p a b) (q a b) a c

/-- スカラー曲率 -/
def Sc (p q : Fin 4 → Fin 4 → Fin 3 → ℝ) : ℝ := ∑ i, eta i * Ric p q i i

/-- Einstein テンソル -/
noncomputable def G (p q : Fin 4 → Fin 4 → Fin 3 → ℝ) (d c : Fin 4) : ℝ :=
  Ric p q d c - (if d = c then eta d else 0) / 2 * Sc p q

/-- ⋆(F∧E + E∧F*)_d = I Σ_c η_d η_c G_dc B_c。Bianchi の式は仮定しない -/
theorem einstein_dual {p q : Fin 4 → Fin 4 → Fin 3 → ℝ} (hp : ∀ a b n, p a b n = -p b a n) (hq : ∀ a b n, q a b n = -q b a n)
    (d : Fin 4) : dual (FE p q) d + dual (EF p q) d = Complex.I • vec (fun c => eta d * eta c * G p q d c) := by
  have zp : ∀ a n, p a a n = 0 := fun a n => by linarith [hp a a n]
  have zq : ∀ a n, q a a n = 0 := fun a n => by linarith [hq a a n]
  have p1 := hp 1 0
  have p2 := hp 2 0
  have p3 := hp 3 0
  have p4 := hp 2 1
  have p5 := hp 3 1
  have p6 := hp 3 2
  have q1 := hq 1 0
  have q2 := hq 2 0
  have q3 := hq 3 0
  have q4 := hq 2 1
  have q5 := hq 3 1
  have q6 := hq 3 2
  fin_cases d <;> ext <;> apply Complex.ext <;>
    simp [dual, FE, EF, im, B, cc, vec, G, Sc, Ric, Om, eta, Fin.sum_univ_four, zp, zq, p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5, q6] <;> ring

/-- 第 1 Bianchi の式 D²E = F∧E − E∧F* = 0 のもとで、⋆(F∧E) は Einstein テンソル -/
theorem einstein_of_bianchi {p q : Fin 4 → Fin 4 → Fin 3 → ℝ} (hp : ∀ a b n, p a b n = -p b a n)
    (hq : ∀ a b n, q a b n = -q b a n) (hB : ∀ d, dual (FE p q) d = dual (EF p q) d) (d : Fin 4) :
    dual (FE p q) d = (Complex.I / 2) • vec (fun c => eta d * eta c * G p q d c) := by
  have h := einstein_dual hp hq d
  rw [← hB d] at h
  have h2 : dual (FE p q) d = (1 / 2 : ℂ) • (dual (FE p q) d + dual (FE p q) d) := by
    rw [← two_smul ℂ, smul_smul]
    norm_num
  rw [h2, h, smul_smul]
  congr 1
  ring

/-! ### 応力は積 -/

/-- x† = (x*) の四元数の共役 -/
def dag (x : ℍ[ℂ]) : ℍ[ℂ] := star (cc x)

/-- Maxwell の応力 T_ab（電場 e、磁場 b、単位の取り方は (e² + b²)/2 がエネルギー密度） -/
noncomputable def T (e b : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  let w := (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 + b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) / 2
  let s : Fin 3 → ℝ := ![e 1 * b 2 - e 2 * b 1, e 2 * b 0 - e 0 * b 2, e 0 * b 1 - e 1 * b 0]
  ![![w, -s 0, -s 1, -s 2],
    ![-s 0, w - e 0 ^ 2 - b 0 ^ 2, -(e 0 * e 1) - b 0 * b 1, -(e 0 * e 2) - b 0 * b 2],
    ![-s 1, -(e 1 * e 0) - b 1 * b 0, w - e 1 ^ 2 - b 1 ^ 2, -(e 1 * e 2) - b 1 * b 2],
    ![-s 2, -(e 2 * e 0) - b 2 * b 0, -(e 2 * e 1) - b 2 * b 1, w - e 2 ^ 2 - b 2 ^ 2]]

/-- 𝔉 B_a 𝔉† = −2 Σ_c η_c T_ac B_c、𝔉 = (e + I b)·(i, j, k) -/
theorem stress_product (e b : Fin 3 → ℝ) (a : Fin 4) :
    im e b * B a * dag (im e b) = vec (fun c => -2 * eta c * T e b a c) := by
  fin_cases a <;> ext <;> apply Complex.ext <;> simp [dag, im, B, cc, vec, T, eta] <;> ring

theorem vec_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) : ∑ i ∈ s, vec (f i) = vec (fun c => ∑ i ∈ s, f i c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vec_zero]
  | insert h ih => rw [Finset.sum_insert h, ih, vec_add]; simp only [Finset.sum_insert h]

theorem vec_smul (r : ℝ) (x : Fin 4 → ℝ) : (r : ℂ) • vec x = vec (fun c => r * x c) := by
  ext <;> apply Complex.ext <;> simp [vec]

/-- Einstein–Yang–Mills のうち Einstein の式（宇宙項なし）G = κ Σ_色 T は、第 1 Bianchi のもとで、⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉† と同値。
Yang–Mills の式は含まない。e_i、b_i は与えられた実数で、色の内積は δ_ij -/
theorem einstein_iff {ι : Type*} [Fintype ι] {p q : Fin 4 → Fin 4 → Fin 3 → ℝ} (hp : ∀ a b n, p a b n = -p b a n)
    (hq : ∀ a b n, q a b n = -q b a n) (hB : ∀ d, dual (FE p q) d = dual (EF p q) d) (κ : ℝ) (e b : ι → Fin 3 → ℝ) :
    (∀ d c, G p q d c = κ * ∑ i, T (e i) (b i) d c) ↔
      ∀ d, dual (FE p q) d = (-(Complex.I * κ / 4) * (eta d : ℝ)) • ∑ i, im (e i) (b i) * B d * dag (im (e i) (b i)) := by
  have R : ∀ d, (-(Complex.I * κ / 4) * (eta d : ℝ)) • ∑ i, im (e i) (b i) * B d * dag (im (e i) (b i))
      = (Complex.I / 2) • vec (fun c => eta d * eta c * (κ * ∑ i, T (e i) (b i) d c)) := by
    intro d
    simp only [stress_product]
    rw [vec_sum]
    have k : (-(Complex.I * κ / 4) * (eta d : ℝ)) = (Complex.I / 2) * ((-(κ / 2) * eta d : ℝ) : ℂ) := by push_cast; ring
    rw [k, ← smul_smul, vec_smul]
    congr 2
    funext c
    rw [← Finset.mul_sum]
    ring
  have e0 : ∀ d, eta d ≠ 0 := by intro d; fin_cases d <;> simp [eta]
  have I0 : (Complex.I / 2) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  constructor
  · intro h d
    rw [R, einstein_of_bianchi hp hq hB]
    simp only [h]
  · intro h d c
    have h1 := h d
    rw [R, einstein_of_bianchi hp hq hB] at h1
    have h2 := congrArg (fun x => (Complex.I / 2)⁻¹ • x) h1
    simp only [smul_smul, inv_mul_cancel₀ I0, one_smul] at h2
    exact mul_left_cancel₀ (mul_ne_zero (e0 d) (e0 c)) (congrFun (vec_inj h2) c)

end CFT.QEinstein
