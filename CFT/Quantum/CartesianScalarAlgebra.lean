/-
  XI.7-B の補い、3 段目の A:直交座標の方程式の係数が、動径の方程式から 0 になること(点ごとの代数)

  ρ = s > 0 の一点での U、H、M、S と、その 2 階までの微分の値を実数の変数とする。n = 1 − 2sM、p = −2(U + sU')、γ = H + 2sH'、
  w = 1 − sU として、動径の方程式は
    h1:3M + 2sM' = α²E、E = np² + U²(2 − sU)²/2 + nγ²/2 + w²H²
    h2:2S' = α²S(2p² + γ²)
    h3:Snp + 2s(Snp)' = S(−wU(2 − sU) + s wH²)
    h4:Snγ + s(Snγ)' = S w²H
  と書ける。h1、h2 の微分(h1d、h2d)も合わせて、次の五つの式が 0 になる。
    cY(Yang–Mills)、cH(Higgs)、cA、cB(Einstein の空間成分の δ_ij と x_i x_j の係数)、c0(Einstein の時間成分)
  ただし Einstein の側は R_ij = 2α²(F_ik·F_j^k − ¼g_ij F² + D_iΦ·D_jΦ) の形。

  断り:実数の間の恒等式だけ。関数についての主張と s = 0 での値は、次のファイル。
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace CFT.MonopoleCartesian

/-- 一点での値(0、1、2 階の微分) -/
structure Jet where
  (U U1 U2 H H1 H2 M M1 M2 S S1 S2 : ℝ)

namespace Jet
variable (j : Jet) (al s : ℝ)

/-- n = 1 − 2sM -/
def n : ℝ := 1 - 2 * s * j.M
/-- n' -/
def n1 : ℝ := -2 * j.M - 2 * s * j.M1
/-- n'' -/
def n2 : ℝ := -4 * j.M1 - 2 * s * j.M2
/-- p = −2(U + sU') -/
def p : ℝ := -(2 * (j.U + s * j.U1))
/-- p' -/
def p1 : ℝ := -(4 * j.U1 + 2 * s * j.U2)
/-- γ = H + 2sH' -/
def g : ℝ := j.H + 2 * s * j.H1
/-- γ' -/
def g1 : ℝ := 3 * j.H1 + 2 * s * j.H2
/-- w = 1 − sU -/
def w : ℝ := 1 - s * j.U
/-- w' -/
def w1 : ℝ := -j.U - s * j.U1

/-- E -/
noncomputable def E : ℝ :=
  j.n s * j.p s ^ 2 + (j.U * (2 - s * j.U)) ^ 2 / 2 + j.n s * j.g s ^ 2 / 2 + j.w s ^ 2 * j.H ^ 2
/-- E' -/
noncomputable def E1 : ℝ :=
  j.n1 s * j.p s ^ 2 + 2 * j.n s * j.p s * j.p1 s
    + j.U * (2 - s * j.U) * (j.U1 * (2 - s * j.U) + j.U * j.w1 s)
    + (j.n1 s * j.g s ^ 2 / 2 + j.n s * j.g s * j.g1 s) + (2 * j.w s * j.w1 s * j.H ^ 2 + 2 * j.w s ^ 2 * j.H * j.H1)

/-- (Snp)' -/
def u1 : ℝ := j.S1 * j.n s * j.p s + j.S * j.n1 s * j.p s + j.S * j.n s * j.p1 s

/-- 動径の方程式と、その微分 -/
structure Rad : Prop where
  h1 : 3 * j.M + 2 * s * j.M1 = al * j.E s
  h1d : 5 * j.M1 + 2 * s * j.M2 = al * j.E1 s
  h2 : 2 * j.S1 = al * (j.S * (2 * j.p s ^ 2 + j.g s ^ 2))
  h2d : 2 * j.S2 = al * (j.S1 * (2 * j.p s ^ 2 + j.g s ^ 2) + j.S * (4 * j.p s * j.p1 s + 2 * j.g s * j.g1 s))
  h3 : j.S * j.n s * j.p s + 2 * s * j.u1 s
    = j.S * (-(j.w s * j.U * (2 - s * j.U)) + s * j.w s * j.H ^ 2)
  h4 : j.S * j.n s * j.g s + s * (j.S1 * j.n s * j.g s + j.S * j.n1 s * j.g s + j.S * j.n s * j.g1 s)
    = j.S * j.w s ^ 2 * j.H

/-! ### 係数 -/

/-- q = U² + 2U' -/
def q : ℝ := j.U ^ 2 + 2 * j.U1
/-- v = S(q + 2Mp) -/
def v : ℝ := j.S * (j.q + 2 * j.M * j.p s)
/-- α = H(1 − sU) -/
def A : ℝ := j.H * (1 - s * j.U)
/-- β = HU + 2H' -/
def B : ℝ := j.H * j.U + 2 * j.H1
/-- (Sα)' -/
def ah1 : ℝ := j.S1 * j.A s + j.S * (j.H1 * (1 - s * j.U) + j.H * j.w1 s)
/-- β̂ = S(β − 2M(α + sβ)) -/
def bh : ℝ := j.S * (j.B - 2 * j.M * (j.A s + s * j.B))
/-- β̂' -/
def bh1 : ℝ := j.S1 * (j.B - 2 * j.M * (j.A s + s * j.B))
  + j.S * (j.H1 * j.U + j.H * j.U1 + 2 * j.H2 - (2 * j.M1 * j.g s + 2 * j.M * j.g1 s))
/-- T = nS² -/
def T : ℝ := j.n s * j.S ^ 2
/-- T' -/
def T1 : ℝ := j.n1 s * j.S ^ 2 + 2 * j.n s * j.S * j.S1
/-- T'' -/
def T2 : ℝ := j.n2 s * j.S ^ 2 + 4 * j.n1 s * j.S * j.S1 + 2 * j.n s * j.S1 ^ 2 + 2 * j.n s * j.S * j.S2
/-- a = T'/T(k = 1/n、z = 1/S で書く) -/
def a (k z : ℝ) : ℝ := k * j.n1 s + 2 * z * j.S1
/-- a' -/
def a1 (k z : ℝ) : ℝ := k * j.n2 s - k ^ 2 * j.n1 s ^ 2 + 2 * (z * j.S2 - z ^ 2 * j.S1 ^ 2)
/-- b = nT' -/
def b : ℝ := j.n s * j.T1 s
/-- b' -/
def b1 : ℝ := j.n1 s * j.T1 s + j.n s * j.T2 s
/-- c = nF'(F = 2M/n) -/
def c (k : ℝ) : ℝ := 2 * j.M1 - 2 * j.M * k * j.n1 s
/-- F_ik·F_j^k の δ_ij の係数 -/
def fa : ℝ := j.n s * j.p s ^ 2 + (j.p s + s * j.q) ^ 2
/-- F_ik·F_j^k の x_i x_j の係数 -/
def fb : ℝ := 2 * j.M * j.p s ^ 2 - 2 * j.p s * j.q - s * j.q ^ 2
/-- F_kl·F^kl -/
def ft : ℝ := 3 * j.fa s + s * j.fb s - 2 * j.M * s * (j.fa s + s * j.fb s)

/-- Yang–Mills の係数 -/
def cY : ℝ := 2 * j.u1 s - j.v s + j.U * (j.S * j.n s * j.p s + s * j.v s) - j.H * (j.S * j.A s)
/-- Higgs の係数 -/
def cH : ℝ := 2 * j.ah1 s + 4 * j.bh s + 2 * s * j.bh1 s + 2 * j.U * (j.S * j.A s)
/-- Einstein(Ricci の形、δ_ij の係数) -/
noncomputable def cA (k z : ℝ) : ℝ :=
  4 * j.M + 4 * s * j.M1 - j.a s k z - s * j.c s k + 2 * j.M * s * (2 * j.M + j.a s k z + s * j.c s k)
    - 2 * al * (j.fa s - 1 / 4 * j.ft s + j.A s ^ 2)
/-- Einstein(Ricci の形、x_i x_j の係数) -/
noncomputable def cB (k z : ℝ) : ℝ :=
  3 * j.c s k - 4 * j.M1 - 2 * j.a1 s k z - 4 * j.M ^ 2 - 2 * j.M * s * j.c s k - j.a s k z ^ 2
      + s * j.a s k z * j.c s k
    - 2 * al * (j.fb s - 1 / 4 * (2 * j.M * k) * j.ft s + j.B * (2 * j.A s + s * j.B))
/-- Einstein(Ricci の形、tt) -/
noncomputable def c0 (k z : ℝ) : ℝ :=
  3 * j.b s + 2 * s * j.b1 s + s * j.b s * (2 * j.M - j.a s k z + s * j.c s k) - 2 * al * (1 / 4 * j.T s * j.ft s)

variable {j al s}

set_option maxHeartbeats 4000000

/-- 五つの係数は 0 -/
theorem all_zero (hs : 0 < s) (hn : j.n s ≠ 0) (hS : j.S ≠ 0) (R : j.Rad al s) :
    j.cY s = 0 ∧ j.cH s = 0 ∧ j.cA al s (j.n s)⁻¹ j.S⁻¹ = 0 ∧ j.cB al s (j.n s)⁻¹ j.S⁻¹ = 0
      ∧ j.c0 al s (j.n s)⁻¹ j.S⁻¹ = 0 := by
  obtain ⟨h1, h1d, h2, h2d, h3, h4⟩ := R
  obtain ⟨U, U1, U2, H, H1, H2, M, M1, M2, S, S1, S2⟩ := j
  simp only [cY, cH, cA, cB, c0, u1, v, q, A, B, ah1, bh, bh1, T, T1, T2, a, a1, b, b1, c, fa, fb, ft, E, E1, w, w1]
    at h1 h1d h2 h2d h3 h4 hS ⊢
  obtain ⟨n, en⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).n s := ⟨_, rfl⟩
  obtain ⟨n', en1⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).n1 s := ⟨_, rfl⟩
  obtain ⟨n'', en2⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).n2 s := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).p s := ⟨_, rfl⟩
  obtain ⟨p', ep1⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).p1 s := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).g s := ⟨_, rfl⟩
  obtain ⟨g', eg1⟩ : ∃ n, n = (Jet.mk U U1 U2 H H1 H2 M M1 M2 S S1 S2).g1 s := ⟨_, rfl⟩
  simp only [← en, ← en1, ← en2, ← ep, ← ep1, ← eg, ← eg1] at h1 h1d h2 h2d h3 h4 hn ⊢
  simp only [Jet.n, Jet.n1, Jet.n2, Jet.p, Jet.p1, Jet.g, Jet.g1] at en en1 en2 ep ep1 eg eg1
  have hs' := hs.ne'
  have s2 : 2 * s ≠ 0 := by positivity
  have sn : 2 * s * (S * n) ≠ 0 := mul_ne_zero s2 (mul_ne_zero hS hn)
  have sn' : s * (S * n) ≠ 0 := mul_ne_zero hs' (mul_ne_zero hS hn)
  have xU1 : U1 = -(p + 2 * U) / (2 * s) := by rw [eq_div_iff s2]; linear_combination ep
  have xH1 : H1 = (g - H) / (2 * s) := by rw [eq_div_iff s2]; linear_combination -eg
  have xM : M = (1 - n) / (2 * s) := by rw [eq_div_iff s2]; linear_combination en
  have xM1 : M1 = (al * (n * p ^ 2 + (U * (2 - s * U)) ^ 2 / 2 + n * g ^ 2 / 2 + (1 - s * U) ^ 2 * H ^ 2) - 3 * M)
      / (2 * s) := by rw [eq_div_iff s2]; linear_combination h1
  have xS1 : S1 = al * (S * (2 * p ^ 2 + g ^ 2)) / 2 := by linear_combination h2 / 2
  have xp1 : p' = (S * (-((1 - s * U) * U * (2 - s * U)) + s * (1 - s * U) * H ^ 2) - S * n * p
      - 2 * s * (S1 * n * p + S * n' * p)) / (2 * s * (S * n)) := by
    rw [eq_div_iff sn]; linear_combination h3
  have xg1 : g' = (S * (1 - s * U) ^ 2 * H - S * n * g - s * (S1 * n * g + S * n' * g)) / (s * (S * n)) := by
    rw [eq_div_iff sn']; linear_combination h4
  have xU2 : U2 = -(p' + 4 * U1) / (2 * s) := by rw [eq_div_iff s2]; linear_combination ep1
  have xH2 : H2 = (g' - 3 * H1) / (2 * s) := by rw [eq_div_iff s2]; linear_combination -eg1
  have xM2 : M2 = (al * (n' * p ^ 2 + 2 * n * p * p'
      + U * (2 - s * U) * (U1 * (2 - s * U) + U * (-U - s * U1)) + (n' * g ^ 2 / 2 + n * g * g')
      + (2 * (1 - s * U) * (-U - s * U1) * H ^ 2 + 2 * (1 - s * U) ^ 2 * H * H1)) - 5 * M1) / (2 * s) := by
    rw [eq_div_iff s2]; linear_combination h1d
  have xS2 : S2 = al * (S1 * (2 * p ^ 2 + g ^ 2) + S * (4 * p * p' + 2 * g * g')) / 2 := by
    linear_combination h2d / 2
  clear h1 h1d h2 h2d h3 h4 en ep ep1 eg eg1
  subst xS2 xM2 xH2 xU2 en2 xg1 xp1 en1 xS1 xM1 xM xH1 xU1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end Jet

end CFT.MonopoleCartesian
