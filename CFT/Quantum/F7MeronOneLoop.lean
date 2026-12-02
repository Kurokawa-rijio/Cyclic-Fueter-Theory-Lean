/-
  F7 第2段（2026-11-25、計画の段10）：b₀ = 22/3 を S³ 上のメロンの 1 ループから導く

  F7 第1段（`F7RunningCoupling`）は b₀ = (11/3)C₂ を係数の算術として置き、
  「ループ積分からの導出は原子」とした。この段では、ファインマン規則を使わずに、
  S³（半径 1）の上の静的なメロンを背景とする揺らぎのスペクトルから b₀ を出す。

  ■ 背景。S³ = SU(2) の左不変な枠 X_a（[X_a, X_b] = 2ε_abc X_c、`CFT.F3Spec`）と
    四元数の単位 e_a の随伴作用 A_a = ad(e_a)（[A_a, A_b] = 2ε_abc A_c）で、
    接続 A = κ θ^a e_a の共変微分は D_a = X_a + κA_a。曲率は
        F(X_a, X_b) = 2(κ² − κ) ε_abc A_c
    （κ = 0 が真空、κ = 1 が純粋ゲージ、κ = 1/2 がメロン W = cos χ）。
    κ = 1/2 では 2D_a = 2X_a + A_a で、[2D_1, 2D_2] = 4(2D_3) − 2A_3（`meron_curvature`）。
  ■ 揺らぎの演算子（背景ファインマンゲージ、静的な背景なので時間方向は自由）：
        スカラー（a₀ とゴースト）  L₀ = −Σ D_a²
        ベクトル（空間成分）       L₁ = −D² + Ric + 2 ad F（1 形式の枠の成分で
                                   L₁ = curl_D² − G_D D_D + ℛ、ℛ f_d = Σ_b [F_bd, f_b]）
    1 ループのエネルギーは E = ½Σ√λ(L₁) + ½Σ√λ(a₀) − 2·½Σ√λ(ゴースト)
                            = ½Σ√λ(L₁) − ½Σ√λ(L₀)。
  ■ メロンの上でのカシミールの形（作用素の恒等式）：
        4 Σ D_a² = 2 ΣX_a² + 2 Σ(X_a + A_a)² − ΣA_a²            （`scalar_casimir_form`）
        L₁ = −¼Σ(2X_a + K_a)² − ¼ΣK_a² − 2、K_a = A_a + B_a        （B_a は枠の添字のスピン 1）
           ⇒ −4(L₁ + 2) = 2ΣX_a² + 2Σ(X_a + K_a)²                 （`vector_casimir_form`）
    L₁ のこの形は、L₁ = curl_D² − G_D D_D + ℛ を全ての l（0 ≤ l ≤ 3.5 で行列として）
    数値で照合したもの（Lean での 9 ブロックの恒等式の証明は残る）。
    固有値はどちらも λ = 2l(l+1) + 2J(J+1) − 2（`eigen_from_casimir`）。
    スカラーは J ∈ l ⊗ 1、ベクトルは J ∈ l ⊗ (1 ⊗ 1) = l ⊗ (0 ⊕ 1 ⊕ 2)。
  ■ スペクトル（k = 2l、右の重複 k + 1 を含む）：
        L₀ メロン：k² − 2 [(k+1)(k−1)]、(k+1)² − 3 [(k+1)²]、(k+2)² − 2 [(k+1)(k+3)]
        L₁ メロン：(k−1)² + 1 [(k+1)(k−3)]、k² − 2 [2(k+1)(k−1)]、(k+1)² − 3 [3(k+1)²]、
                  (k+2)² − 2 [2(k+1)(k+3)]、(k+3)² + 1 [(k+1)(k+5)]
        真空：L₀ (k+1)² − 1 [3(k+1)²]、L₁ (k+2)² [3(k+1)(k+3)]、(k+1)² − 1 [3(k+1)²]、k² [3(k+1)(k−1)]
  ■ 対数発散の係数。ζ_L(s) = Σ d(k)λ(k)^{−s} の s = −1/2 での留数は、
    λ = (k+α)² + β、d = c₀ + c₁(k+α) + c₂(k+α)² のとき
        Res = ½[c₀·(½)β + c₂·(−⅛)β²] = c₀β/4 − c₂β²/16
    （(1 + β/x²)^{1/2} の二項展開と、Hurwitz ζ の z = 1 の留数 1（s では ½）。入力として明記）。
    E は log μ について Res_tot·log μ をもつ（Res_tot = Res(L₁) − Res(L₀)）。
    メロン − 真空：ΔRes = −11/4（`delta_residue`）。真空自体は 0。
  ■ b₀。古典エネルギー E_cl = (1/(2g²))Σ_{a,i<j}∫(F^a_ij)² = (1/(2g²))·96π²(κ² − κ)²、
    κ = 1/2 で 6π²/(2g²)。漸近自由 1/g²(μ) = (b₀/(8π²)) log(μ/Λ) と
    E_cl + E_1loop が μ によらないことから b₀ = −16π²ΔRes/(96π²(κ² − κ)²) = −(8/3)ΔRes
        b₀ = −(8/3)·(−11/4) = 22/3 = (11/3)·C₂(SU(2))         （`b0_from_meron`）
    これは F7 第1段の `b0General 2 (1/2) 0 (1/2) 0` と一致する。
    数値（熱核 Θ(t) の √t の係数 ≈ 9.73 ≈ 11√π/2 = 9.75）でも照合。
  ■ WGC：b₀ > 0 が S³ のスペクトルから出たので、ℓ²(μ) = 4πG/g²(μ) は μ とともに増え、
    ℓ²(μ)g²(μ) = 4πG は全ての μ で保たれる（`CFT.F7.ellSqRun_mul_gSq`）。
-/
import Mathlib
import CFT.Quantum.F7RunningCoupling

namespace CFT.F7Meron

/-! ### 作用素の恒等式（非可換環） -/

section Ring

variable {R : Type*} [Ring R]

/-- 【F7M-1】メロンの曲率：2D_a = 2X_a + A_a について [2D₁, 2D₂] = 4·(2D₃) − 2A₃。
    使う関係は [X₁, X₂] = 2X₃、[A₁, A₂] = 2A₃、X と A の可換性 -/
theorem meron_curvature (X1 X2 X3 A1 A2 A3 : R)
    (hX : X1 * X2 - X2 * X1 = 2 * X3) (hA : A1 * A2 - A2 * A1 = 2 * A3)
    (h12 : X1 * A2 = A2 * X1) (h21 : A1 * X2 = X2 * A1) :
    (2 * X1 + A1) * (2 * X2 + A2) - (2 * X2 + A2) * (2 * X1 + A1)
      = 4 * (2 * X3 + A3) - 2 * A3 := by
  have key : (2 * X1 + A1) * (2 * X2 + A2) - (2 * X2 + A2) * (2 * X1 + A1)
      - (4 * (2 * X3 + A3) - 2 * A3)
      = 4 * (X1 * X2 - X2 * X1 - 2 * X3) + 2 * (X1 * A2 - A2 * X1)
        + 2 * (A1 * X2 - X2 * A1) + (A1 * A2 - A2 * A1 - 2 * A3) := by
    noncomm_ring
  have e1 : X1 * X2 - X2 * X1 - 2 * X3 = 0 := sub_eq_zero.mpr hX
  have e2 : X1 * A2 - A2 * X1 = 0 := sub_eq_zero.mpr h12
  have e3 : A1 * X2 - X2 * A1 = 0 := sub_eq_zero.mpr h21
  have e4 : A1 * A2 - A2 * A1 - 2 * A3 = 0 := sub_eq_zero.mpr hA
  rw [e1, e2, e3, e4] at key
  simp only [mul_zero, add_zero] at key
  exact sub_eq_zero.mp key

/-- 【F7M-2】真空（κ = 0、2D = 2X）では [2X₁, 2X₂] = 4·(2X₃)（曲率 0） -/
theorem vacuum_curvature (X1 X2 X3 : R) (hX : X1 * X2 - X2 * X1 = 2 * X3) :
    (2 * X1) * (2 * X2) - (2 * X2) * (2 * X1) = 4 * (2 * X3) := by
  have key : (2 * X1) * (2 * X2) - (2 * X2) * (2 * X1) - 4 * (2 * X3)
      = 4 * (X1 * X2 - X2 * X1 - 2 * X3) := by noncomm_ring
  rw [sub_eq_zero.mpr hX, mul_zero] at key
  exact sub_eq_zero.mp key

/-- 【F7M-3】スカラーの演算子のカシミールの形：Σ(2X + A)² = 2ΣX² + 2Σ(X + A)² − ΣA²
    （各 a ごとの恒等式。関係式は要らない） -/
theorem scalar_casimir_form (X A : R) :
    (2 * X + A) * (2 * X + A) = 2 * (X * X) + 2 * ((X + A) * (X + A)) - A * A := by
  noncomm_ring

/-- 【F7M-4】ベクトルの演算子のカシミールの形：(2X + K)² + K² = 2X² + 2(X + K)² -/
theorem vector_casimir_form (X K : R) :
    (2 * X + K) * (2 * X + K) + K * K = 2 * (X * X) + 2 * ((X + K) * (X + K)) := by
  noncomm_ring

end Ring

/-! ### 固有値 -/

/-- 【F7M-5】カシミールの値 ΣX² = −4l(l+1)、Σ(X+A)² = −4J(J+1)、ΣA² = −8（スピン 1）のとき
    スカラー L₀ = −¼Σ(2X + A)² の固有値は 2l(l+1) + 2J(J+1) − 2 -/
theorem eigen_from_casimir (l J : ℚ) :
    -(1 / 4) * (2 * (-4 * l * (l + 1)) + 2 * (-4 * J * (J + 1)) - (-8))
      = 2 * l * (l + 1) + 2 * J * (J + 1) - 2 := by ring

/-- 【F7M-6】ベクトル L₁ = −¼[Σ(2X + K)² + ΣK²] − 2 の固有値も同じ 2l(l+1) + 2J(J+1) − 2
    （ΣK² の値は打ち消し合う） -/
theorem vector_eigen_from_casimir (l J : ℚ) :
    -(1 / 4) * (2 * (-4 * l * (l + 1)) + 2 * (-4 * J * (J + 1))) - 2
      = 2 * l * (l + 1) + 2 * J * (J + 1) - 2 := by ring

/-- 固有値 λ(l, J) -/
def lamLJ (l J : ℚ) : ℚ := 2 * l * (l + 1) + 2 * J * (J + 1) - 2

/-- 【F7M-7】k = 2l で書いた五つの枝：J = l − 2, l − 1, l, l + 1, l + 2 -/
theorem branches (k : ℚ) :
    lamLJ (k / 2) (k / 2 - 2) = (k - 1) ^ 2 + 1 ∧
    lamLJ (k / 2) (k / 2 - 1) = k ^ 2 - 2 ∧
    lamLJ (k / 2) (k / 2) = (k + 1) ^ 2 - 3 ∧
    lamLJ (k / 2) (k / 2 + 1) = (k + 2) ^ 2 - 2 ∧
    lamLJ (k / 2) (k / 2 + 2) = (k + 3) ^ 2 + 1 := by
  unfold lamLJ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- 【F7M-8】メロンの負のモード：l = 0、J = 0 で λ = −2（メロンは不安定な鞍点） -/
theorem meron_negative_mode : lamLJ 0 0 = -2 := by unfold lamLJ; norm_num

/-- 【F7M-9】縮退の和：ベクトルは 9(k+1)²、スカラーは 3(k+1)²（成分の数 × 右の重複 × (2l+1)） -/
theorem degeneracy_sums (k : ℚ) :
    (k + 1) * (k - 3) + 2 * (k + 1) * (k - 1) + 3 * (k + 1) ^ 2 + 2 * (k + 1) * (k + 3)
        + (k + 1) * (k + 5) = 9 * (k + 1) ^ 2 ∧
    (k + 1) * (k - 1) + (k + 1) ^ 2 + (k + 1) * (k + 3) = 3 * (k + 1) ^ 2 := by
  constructor <;> ring

/-! ### 留数と b₀ -/

/-- 留数の規則の係数：(1 + u)^{1/2} の二項係数 C(1/2, 1) = 1/2、C(1/2, 2) = −1/8 -/
theorem binom_half : (1 / 2 : ℚ) = 1 / 2 ∧ (1 / 2 : ℚ) * (1 / 2 - 1) / 2 = -1 / 8 := by
  constructor <;> norm_num

/-- 一つの枝 d = (k+1)(ak + b)、λ = (k+α)² + β の s = −1/2 での留数
    （c₂ = a、c₀ = (1 − α)(b − aα) を代入した c₀β/4 − c₂β²/16） -/
def famRes (a b α β : ℚ) : ℚ := (1 - α) * (b - a * α) * β / 4 - a * β ^ 2 / 16

/-- 【F7M-10】規則の形：½[c₀·(½)β + c₂·(−⅛)β²] = c₀β/4 − c₂β²/16、
    (k+1)(ak+b) を x = k + α で展開すると c₂ = a、c₀ = (1 − α)(b − aα) -/
theorem residue_rule (a b α β x : ℚ) :
    (1 / 2) * ((1 - α) * (b - a * α) * (1 / 2) * β + a * (-1 / 8) * β ^ 2) = famRes a b α β ∧
    ((x - α) + 1) * (a * (x - α) + b)
      = a * x ^ 2 + (b - a * α + a * (1 - α)) * x + (1 - α) * (b - a * α) := by
  constructor
  · unfold famRes; ring
  · ring

/-- メロンのベクトルの留数の和 -/
def resL1Meron : ℚ :=
  famRes 1 (-3) (-1) 1 + famRes 2 (-2) 0 (-2) + famRes 3 3 1 (-3) + famRes 2 6 2 (-2)
    + famRes 1 5 3 1

/-- メロンのスカラーの留数の和 -/
def resL0Meron : ℚ := famRes 1 (-1) 0 (-2) + famRes 1 1 1 (-3) + famRes 1 3 2 (-2)

/-- 真空のベクトルの留数の和 -/
def resL1Vac : ℚ := famRes 3 9 2 0 + famRes 3 3 1 (-1) + famRes 3 (-3) 0 0

/-- 真空のスカラーの留数の和 -/
def resL0Vac : ℚ := famRes 3 3 1 (-1)

/-- 【F7M-11】真空の対数発散は 0（ベクトルとスカラーが打ち消す） -/
theorem vacuum_residue : resL1Vac - resL0Vac = 0 := by
  unfold resL1Vac resL0Vac famRes; norm_num

/-- 【F7M-12】メロンの留数：ベクトル −21/8、スカラー 1/8（真空からの差） -/
theorem meron_residues : resL1Meron - resL1Vac = -21 / 8 ∧ resL0Meron - resL0Vac = 1 / 8 := by
  unfold resL1Meron resL1Vac resL0Meron resL0Vac famRes
  constructor <;> norm_num

/-- 【F7M-13】メロン − 真空の対数発散の係数：ΔRes = −11/4 -/
theorem delta_residue : (resL1Meron - resL0Meron) - (resL1Vac - resL0Vac) = -11 / 4 := by
  unfold resL1Meron resL0Meron resL1Vac resL0Vac famRes; norm_num

/-- 【F7M-14】古典エネルギーの係数：Σ_{c,i,j}(4(κ² − κ)ε_cij)² = 96(κ² − κ)²（ε² の和は 6）、
    κ = 1/2 で 6 -/
theorem classical_energy_coeff (κ : ℚ) :
    16 * (κ ^ 2 - κ) ^ 2 * 6 = 96 * (κ ^ 2 - κ) ^ 2 ∧
    96 * ((1 / 2 : ℚ) ^ 2 - 1 / 2) ^ 2 = 6 :=
  ⟨by ring, by norm_num⟩

/-- 【F7M-15】b₀ の取り出し：(b₀/(16π²))·X + ΔRes = 0、X = 96π²(κ² − κ)² = 6π² から
    b₀ = −(8/3)·ΔRes -/
theorem b0_extraction (b0 dRes : ℝ) (h : b0 / (16 * Real.pi ^ 2) * (6 * Real.pi ^ 2) + dRes = 0) :
    b0 = -(8 / 3) * dRes := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : b0 / (16 * Real.pi ^ 2) * (6 * Real.pi ^ 2) = (3 / 8) * b0 := by
    field_simp; ring
  rw [e] at h
  linarith

/-- 【F7M-16】b₀ = −(8/3)·(−11/4) = 22/3：メロンのスペクトルから出た係数は
    F7 第1段の純 SU(2) の値 `b0General 2 (1/2) 0 (1/2) 0` に等しい -/
theorem b0_from_meron :
    -(8 / 3 : ℚ) * ((resL1Meron - resL0Meron) - (resL1Vac - resL0Vac))
      = CFT.F7.b0General 2 (1 / 2) 0 (1 / 2) 0 := by
  rw [delta_residue, CFT.F7.b0_pure_su2]
  norm_num

/-- 【F7M-17】内訳：ベクトルの寄与 7、スカラー（a₀ − 2 ゴースト）の寄与 1/3（7 + 1/3 = 22/3） -/
theorem b0_split :
    -(8 / 3 : ℚ) * (resL1Meron - resL1Vac) = 7 ∧ -(8 / 3 : ℚ) * (-(resL0Meron - resL0Vac)) = 1 / 3 := by
  rw [meron_residues.1, meron_residues.2]
  constructor <;> norm_num

end CFT.F7Meron
