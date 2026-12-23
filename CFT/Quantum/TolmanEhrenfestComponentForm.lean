/-
  首の Tolman–Ehrenfest 関係を、保存則の成分形の定義から導く。

  静的な計量 −N²dt² + dx² + R²dΩ²（首では N(x) = cosh(x/ℓ)、
  R = ℓ 一定）と対角な応力 T = diag(−ρ, p, p, p) に対して、
  x 成分の共変発散の成分表示は
    ∇_μT^μ_x = p′ + (Γ^t_tx + 2Γ^θ_θx)p
                − (Γ^t_tx(−ρ) + 2Γ^θ_θx p)
  であり、Γ^t_tx = ½g^tt∂_x g_tt、Γ^θ_θx = ½g^θθ∂_x g_θθ。
  首では R が一定なので Γ^θ_θx = 0 である。この表示を定義として
  明示した上で、輻射 ρ = aT⁴、p = aT⁴/3 について次を示す:
  発散が区間上で消えれば T(x) = T(0)/cosh(x/ℓ) であり
  （一意性）、逆にこの T は実際に発散を消す（存在）。

  ここで定義として置くのは上記の成分表示そのものである。
  実際の計量と応力テンソルからこの表示が得られること
  （静的性・等方性のもとでの Christoffel 記号の展開）は、
  この表示への同定として残る。
-/
import CFT.Quantum.TolmanEhrenfestDerivation
import CFT.Spherical.SliceGlobalPhases

open Real Set

namespace CFT.TolmanEhrenfest

/-- 首の Γ^t_tx = ½g^tt∂_x g_tt（g_tt = −cosh²(x/ℓ)）の定義式。 -/
noncomputable def neckGammaT (l x : ℝ) : ℝ :=
  1 / 2 * (-1 / cosh (x / l) ^ 2) * (-(2 * cosh (x / l) * (sinh (x / l) / l)))

/-- 首の x 成分の共変発散の成分表示。Γ^θ_θx は R = ℓ 一定のため 0、
    ρ = aT⁴、p = aT⁴/3、p′ = (4a/3)T³T′ を代入した形である。 -/
noncomputable def neckDivergenceX (a l : ℝ) (T Td : ℝ → ℝ) (x : ℝ) : ℝ :=
  (4 * a / 3 * T x ^ 3 * Td x)
    + (neckGammaT l x + 2 * 0) * (a * T x ^ 4 / 3)
    - (neckGammaT l x * (-(a * T x ^ 4)) + 2 * 0 * (a * T x ^ 4 / 3))

/-- Γ^t_tx = (sinh(x/ℓ)/ℓ)/cosh(x/ℓ)、Γ^θ_θx = 0（R = ℓ 一定）。
    種類: 定理（Christoffel 記号の計算）／ 強さ: 点ごと ／
    仮定: ℓ ≠ 0 -/
theorem neck_christoffel (l x : ℝ) (hl : l ≠ 0) :
    neckGammaT l x = (sinh (x / l) / l) / cosh (x / l) ∧
    1 / 2 * (1 / l ^ 2) * (2 * l * 0) = 0 / l := by
  exact CFT.FixGeo.christoffel_static (cosh (x / l)) (sinh (x / l) / l) l 0
    (cosh_pos _).ne' hl

/-- 成分表示は p′ + (N′/N)(ρ + p)（N = cosh(x/ℓ)）に等しい。
    種類: 定理（成分表示の簡約）／ 強さ: 点ごと ／ 仮定: ℓ ≠ 0 -/
theorem neckDivergenceX_eq (a l : ℝ) (T Td : ℝ → ℝ) (x : ℝ) (hl : l ≠ 0) :
    neckDivergenceX a l T Td x
      = 4 * a / 3 * T x ^ 3 * Td x
        + ((sinh (x / l) * (1 / l)) / cosh (x / l))
          * (a * T x ^ 4 + a * T x ^ 4 / 3) := by
  unfold neckDivergenceX
  rw [(neck_christoffel l x hl).1]
  have hΓ : (sinh (x / l) / l) / cosh (x / l)
      = (sinh (x / l) * (1 / l)) / cosh (x / l) := by ring
  rw [hΓ]
  ring

/-- 圧力 p = aT⁴/3 の微分は (4a/3)T³T′（連鎖律）。
    種類: 定理（微分の計算）／ 強さ: 点ごと ／
    仮定: T の微分の存在 -/
theorem pressure_hasDerivAt (a : ℝ) (T Td : ℝ → ℝ) (x : ℝ)
    (hT : HasDerivAt T (Td x) x) :
    HasDerivAt (fun y => a * T y ^ 4 / 3) (4 * a / 3 * T x ^ 3 * Td x) x := by
  have h := ((hT.pow 4).const_mul a).div_const 3
  convert h using 1
  simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 from rfl]
  ring

/-- 一意性: 成分表示の発散が区間上で消えれば、
    T(x) = T(0)/cosh(x/ℓ)（0 を含む区間上）。
    種類: 定理（保存則からの導出）／ 強さ: 区間全体 ／
    仮定: 発散の成分表示 `neckDivergenceX` が消えること、
    a ≠ 0、ℓ ≠ 0、区間上で T ≠ 0、T の微分の存在 -/
theorem neck_temperature_eq_of_divergence_zero
    (a l p q : ℝ) (T Td : ℝ → ℝ) (ha : a ≠ 0) (hl : l ≠ 0)
    (h0 : (0 : ℝ) ∈ Ioo p q)
    (hTderiv : ∀ x ∈ Ioo p q, HasDerivAt T (Td x) x)
    (hTne : ∀ x ∈ Ioo p q, T x ≠ 0)
    (hdiv : ∀ x ∈ Ioo p q, neckDivergenceX a l T Td x = 0) :
    ∀ x ∈ Ioo p q, T x = T 0 / cosh (x / l) := by
  intro x hx
  have hcons : ∀ y ∈ Ioo p q,
      (4 * a / 3 * T y ^ 3 * Td y)
        + ((sinh (y / l) * (1 / l)) / cosh (y / l))
          * (a * T y ^ 4 + a * T y ^ 4 / 3) = 0 := by
    intro y hy
    rw [← neckDivergenceX_eq a l T Td y hl]
    exact hdiv y hy
  have h := neck_tolman_temperature_of_conservation a l p q T Td
    (fun y => 4 * a / 3 * T y ^ 3 * Td y) ha hl hTderiv hTne
    (fun y _ => rfl) hcons x hx 0 h0
  rw [h]
  simp [Real.cosh_zero]

/-- 存在: T(x) = T₀/cosh(x/ℓ) は成分表示の発散を実際に消し、
    その微分は −T₀sinh(x/ℓ)/(ℓcosh²(x/ℓ)) である。
    種類: 定理（解の検証）／ 強さ: すべての x ／ 仮定: ℓ ≠ 0 -/
theorem neck_temperature_existence (a l T0 x : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun y => T0 / cosh (y / l))
      (-(T0 * sinh (x / l) / (l * cosh (x / l) ^ 2))) x ∧
    neckDivergenceX a l (fun y => T0 / cosh (y / l))
      (fun y => -(T0 * sinh (y / l) / (l * cosh (y / l) ^ 2))) x = 0 := by
  have hc : cosh (x / l) ≠ 0 := (cosh_pos _).ne'
  have hu : HasDerivAt (fun y : ℝ => y / l) (1 / l) x :=
    (hasDerivAt_id' x).div_const l
  have hch := (Real.hasDerivAt_cosh (x / l)).comp x hu
  constructor
  · have h := (hasDerivAt_const x T0).div hch hc
    convert h using 1
    field_simp
    try ring
  · rw [neckDivergenceX_eq a l _ _ x hl]
    field_simp
    try ring

/-- 同じ中心値をもつ二つの解は区間上で一致する。
    種類: 系（一意性）／ 強さ: 区間全体 ／
    仮定: 両解について発散の成分表示が消えること、
    a ≠ 0、ℓ ≠ 0、区間上で両解が非零、微分の存在 -/
theorem neck_temperature_unique
    (a l p q : ℝ) (T₁ T₂ Td₁ Td₂ : ℝ → ℝ) (ha : a ≠ 0) (hl : l ≠ 0)
    (h0 : (0 : ℝ) ∈ Ioo p q)
    (hT₁ : ∀ x ∈ Ioo p q, HasDerivAt T₁ (Td₁ x) x)
    (hT₂ : ∀ x ∈ Ioo p q, HasDerivAt T₂ (Td₂ x) x)
    (hT₁ne : ∀ x ∈ Ioo p q, T₁ x ≠ 0)
    (hT₂ne : ∀ x ∈ Ioo p q, T₂ x ≠ 0)
    (hdiv₁ : ∀ x ∈ Ioo p q, neckDivergenceX a l T₁ Td₁ x = 0)
    (hdiv₂ : ∀ x ∈ Ioo p q, neckDivergenceX a l T₂ Td₂ x = 0)
    (hcenter : T₁ 0 = T₂ 0) :
    ∀ x ∈ Ioo p q, T₁ x = T₂ x := by
  intro x hx
  rw [neck_temperature_eq_of_divergence_zero a l p q T₁ Td₁ ha hl h0 hT₁
      hT₁ne hdiv₁ x hx,
    neck_temperature_eq_of_divergence_zero a l p q T₂ Td₂ ha hl h0 hT₂
      hT₂ne hdiv₂ x hx, hcenter]

/-- 組立て: 成分表示の保存則のもとで、首の温度は
    T(x) = T(0)/cosh(x/ℓ) に限られ、この形は実際に解である。
    種類: 定理（存在と一意性の組立て）／ 強さ: 区間全体とすべての x ／
    仮定: 発散の成分表示への同定、a ≠ 0、ℓ ≠ 0、
    区間上で T ≠ 0、T の微分の存在 -/
theorem neck_tolman_existence_uniqueness
    (a l p q : ℝ) (T Td : ℝ → ℝ) (ha : a ≠ 0) (hl : l ≠ 0)
    (h0 : (0 : ℝ) ∈ Ioo p q)
    (hTderiv : ∀ x ∈ Ioo p q, HasDerivAt T (Td x) x)
    (hTne : ∀ x ∈ Ioo p q, T x ≠ 0)
    (hdiv : ∀ x ∈ Ioo p q, neckDivergenceX a l T Td x = 0) :
    (∀ x ∈ Ioo p q, T x = T 0 / cosh (x / l)) ∧
    ∀ x : ℝ, neckDivergenceX a l (fun y => T 0 / cosh (y / l))
      (fun y => -(T 0 * sinh (y / l) / (l * cosh (y / l) ^ 2))) x = 0 :=
  ⟨neck_temperature_eq_of_divergence_zero a l p q T Td ha hl h0 hTderiv
      hTne hdiv,
    fun x => (neck_temperature_existence a l (T 0) x hl).2⟩

end CFT.TolmanEhrenfest
