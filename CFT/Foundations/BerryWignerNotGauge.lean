/-
  I.6 の小命題 (c)：Berry 接続と Wigner 接続はゲージ同値でない（組立て）。

  一般の非可換環 R（例：行列値の関数の環）と、Leibniz 則を満たし互いに可換な三つの微分 d₀, d₁, d₂、
  および「点 p での評価」にあたる環準同型 ev : R → M₂(ℂ) を考える。接続 A の曲率の成分を
  F_k = d_{k+1}A_{k+2} − d_{k+2}A_{k+1} + [A_{k+1}, A_{k+2}] とする。

  仮定として、Wigner 接続 A_W と Berry 接続 A_B の曲率を点 p で評価した値が、
  `CFT.AlphaI_AW.berry_not_gauge_wigner` に現れる閉じた形 F_W(p), F_B(p) に一致するとする（小命題 (c3)）。
  すると A_B = gA_Wg⁻¹ + g d g⁻¹ となる g は存在しない：もしあれば、ゲージ則（`curvature_gauge_covariant`）と
  評価の準同型性から F_B(p) = ev(g) F_W(p) ev(g)⁻¹ となり、`berry_not_gauge_wigner` に反する。
-/
import CFT.Foundations.GaugeCurvatureCovariance
import CFT.Foundations.BerryWignerConnections

namespace CFT.BerryWignerGauge

open CFT.AlphaI_AW

/-- `berry_not_gauge_wigner` の Wigner 曲率の閉じた形（定義、同じ式） -/
noncomputable def FWc (m E : ℝ) (p : Fin 3 → ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
  Complex.I • (((-1 / (2 * m * E) : ℝ) : ℂ) • σ k
    + (((-1 / (2 * m ^ 2 * E * (E + m)) : ℝ) : ℂ) * p k) • sd p + (0 : ℂ) • pxs p k)

/-- `berry_not_gauge_wigner` の Berry 曲率の閉じた形（定義、同じ式） -/
noncomputable def FBc (m E : ℝ) (p : Fin 3 → ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
  Complex.I • (((m / (2 * E ^ 3) : ℝ) : ℂ) • σ k
    + (((1 / (2 * E ^ 3 * (E + m)) : ℝ) : ℂ) * p k) • sd p + (0 : ℂ) • pxs p k)

variable {R : Type*} [Ring R]

/-- 接続 A の曲率の (i, j) 成分（定義）：d_i A_j − d_j A_i + [A_i, A_j] -/
def curv (d : Fin 3 → (R →+ R)) (A : Fin 3 → R) (i j : Fin 3) : R :=
  d i (A j) - d j (A i) + (A i * A j - A j * A i)

/-- I.6 (c1)（系・中）：ゲージ変換した接続の曲率は g F e。`curvature_gauge_covariant` の (i, j) 成分版。
    仮定：Leibniz 則、微分の可換性、g e = e g = 1 -/
theorem curv_gauge (d : Fin 3 → (R →+ R)) (L : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (hc : ∀ i j a, d i (d j a) = d j (d i a)) (g e : R) (A : Fin 3 → R)
    (hge : g * e = 1) (heg : e * g = 1) (i j : Fin 3) :
    curv d (fun l => g * A l * e + g * d l e) i j = g * curv d A i j * e := by
  unfold curv
  exact CFT.GaugeCov.curvature_gauge_covariant (d i) (d j) (L i) (L j) (hc i j) g e (A i) (A j) hge heg

/-- I.6（組立て定理・重）：Berry 接続と Wigner 接続はゲージ同値でない。
    p で評価した曲率が閉じた形 F_W(p), F_B(p) に一致するなら（仮定 hW, hB）、A_B = gA_Wg⁻¹ + g d(g⁻¹) となる
    可逆な g は R の中に存在しない。
    種類：組立て定理／強さ：重／仮定：0 < m < E、|p|² = E² − m²、Leibniz 則、微分の可換性、
    ev は環準同型（点での評価）、hW・hB（曲率の評価値の同定、小命題 (c3)） -/
theorem berry_wigner_not_gauge_equivalent (d : Fin 3 → (R →+ R))
    (L : ∀ i a b, d i (a * b) = d i a * b + a * d i b)
    (hc : ∀ i j a, d i (d j a) = d j (d i a)) (ev : R →+* Matrix (Fin 2) (Fin 2) ℂ)
    (m E : ℝ) (hm : 0 < m) (hEm : m < E) (p : Fin 3 → ℂ)
    (hs : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ((E ^ 2 - m ^ 2 : ℝ) : ℂ))
    (AW AB : Fin 3 → R)
    (hW : ∀ k : Fin 3, ev (curv d AW (k + 1) (k + 2)) = FWc m E p k)
    (hB : ∀ k : Fin 3, ev (curv d AB (k + 1) (k + 2)) = FBc m E p k) :
    ¬ ∃ g e : R, g * e = 1 ∧ e * g = 1 ∧ AB = fun l => g * AW l * e + g * d l e := by
  rintro ⟨g, e, hge, heg, hAB⟩
  have hev : ev g * ev e = 1 := by rw [← map_mul, hge, map_one]
  have hinv : (ev g)⁻¹ = ev e := Matrix.inv_eq_right_inv hev
  have hdet : IsUnit (ev g).det := Matrix.isUnit_det_of_right_inverse hev
  have key : ∀ k : Fin 3, FBc m E p k = ev g * FWc m E p k * (ev g)⁻¹ := by
    intro k
    have h1 := hB k
    rw [hAB, curv_gauge d L hc g e AW hge heg, map_mul, map_mul, hW k] at h1
    rw [hinv]
    exact h1.symm
  exact berry_not_gauge_wigner m E hm hEm p hs ⟨ev g, hdet, key⟩

end CFT.BerryWignerGauge
