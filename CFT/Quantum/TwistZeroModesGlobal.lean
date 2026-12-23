/-
  鍵 K2（X.12）：断面の全体で H(fε, gε) = 0 をみたす場の全体と、二つの帽子への局在。

  1. `twist_zero_modes_iff`：断面の全点（極を除く）で H(fε, gε) = 0 ⇔ f = a e^{M} + b e^{−M}、g = i(a e^{M} − b e^{−M})。
     `yukawa_zero_iff`（点ごとの縮約）と `twist_system_iff`（常微分方程式の解の全体）の合成。
  2. `twist_cap_localization`：m ≥ 0 なら、右の帽子の側の任意の点 q と左の帽子の側の任意の点 p について
     |e^{−M(q)}|² ≤ e^{−2m₀(x₂−x₁)}|e^{−M(p)}|²。e^{M} は左右を入れ替えたもの。
     仮定 m ≥ 0 は外せない（帽子で m が大きく負になると、首の減衰を打ち消して反対の側に集まる）。
  背景 (r, W = r′, m) は与えたもので、Higgs の反作用は入れていない。扱うのは fε・gε の形の場だけ。
-/
import CFT.Quantum.TwistZeroModes

namespace CFT.TwistDirac -- 断面の全体での合成（X.12）

open Set CFT.FrameDirac CFT.BridgeTwist

/-- 補題（軽）：s ≥ 0 の点 (s, 0, 0) の長さは s -/
theorem nr_axis {s : ℝ} (hs : 0 ≤ s) : nr ![s, 0, 0] = s := by
  have h : rr ![s, 0, 0] = s ^ 2 := by
    show s ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = s ^ 2
    ring1
  unfold nr
  rw [h, Real.sqrt_sq hs]

/-- 定理（重）：断面の、極を除く全点で H(fε, gε) = 0 をみたすのは、f = a e^{M} + b e^{−M}、g = i(a e^{M} − b e^{−M}) に限る。
    仮定：P は (0, ∞) を (α, β) の上へ写し dP/ds = r/s、(α, β) で r ≠ 0、r′ = W、M′ = m、f と g は微分可能 -/
theorem twist_zero_modes_iff {r P W m M : ℝ → ℝ} {α β : ℝ} {f g : ℝ → ℂ} (hPm : ∀ s, 0 < s → P s ∈ Ioo α β)
    (hPs : ∀ ρ ∈ Ioo α β, ∃ s, 0 < s ∧ P s = ρ) (hP : ∀ s, 0 < s → HasDerivAt P (r (P s) / s) s)
    (hr0 : ∀ ρ ∈ Ioo α β, r ρ ≠ 0) (hr : ∀ ρ ∈ Ioo α β, HasDerivAt r (W ρ) ρ) (hM : ∀ ρ ∈ Ioo α β, HasDerivAt M (m ρ) ρ)
    (hf : ∀ ρ ∈ Ioo α β, DifferentiableAt ℝ f ρ) (hg : ∀ ρ ∈ Ioo α β, DifferentiableAt ℝ g ρ) :
    (∀ x, 0 < nr x → Hop r P W m (fun y => f (P (nr y)) • e2) (fun y => g (P (nr y)) • e2) x = 0) ↔
      ∃ a b : ℂ, ∀ t ∈ Ioo α β, f t = a * ((Real.exp (M t) : ℝ) : ℂ) + b * ((Real.exp (-M t) : ℝ) : ℂ) ∧
        g t = Complex.I * (a * ((Real.exp (M t) : ℝ) : ℂ) - b * ((Real.exp (-M t) : ℝ) : ℂ)) := by
  rw [← twist_system_iff hM f g]
  have red := fun (x : Fin 3 → ℝ) (hx : 0 < nr x) => x12_headline.2.1 r P W m f g x (deriv f (P (nr x))) (deriv g (P (nr x))) hx
    (hr0 _ (hPm _ hx)) (hP _ hx) (hr _ (hPm _ hx)) (hf _ (hPm _ hx)).hasDerivAt (hg _ (hPm _ hx)).hasDerivAt
  constructor
  · intro h t ht
    obtain ⟨s, hs, rfl⟩ := hPs t ht
    have n := nr_axis hs.le
    have hx : 0 < nr ![s, 0, 0] := by rw [n]; exact hs
    have k := (red _ hx).mp (h _ hx)
    rw [n] at k
    exact ⟨(hf _ ht).hasDerivAt.congr_deriv k.1, (hg _ ht).hasDerivAt.congr_deriv k.2⟩
  · intro h x hx
    exact (red x hx).mpr ⟨(h _ (hPm _ hx)).1.deriv, (h _ (hPm _ hx)).2.deriv⟩

/-- 定理（重）：m ≥ 0 で首 [x₁, x₂] の上で m ≥ m₀ なら、e^{−M} は左の帽子の側（ρ ≤ x₁）、e^{M} は右の帽子の側（ρ ≥ x₂）に
    局在する：反対の側のどの点でも、二乗は e^{−2m₀(x₂−x₁)} 倍以下 -/
theorem twist_cap_localization {M m : ℝ → ℝ} {α β x1 x2 m0 : ℝ} (h1 : α < x1) (h12 : x1 ≤ x2) (h2 : x2 < β)
    (hM : ∀ t ∈ Ioo α β, HasDerivAt M (m t) t) (hpos : ∀ t ∈ Ioo α β, 0 ≤ m t) (hm : ∀ t ∈ Icc x1 x2, m0 ≤ m t)
    {p q : ℝ} (hp : p ∈ Ioc α x1) (hq : q ∈ Ico x2 β) :
    Real.exp (-M q) ^ 2 ≤ Real.exp (-2 * m0 * (x2 - x1)) * Real.exp (-M p) ^ 2 ∧
    Real.exp (M p) ^ 2 ≤ Real.exp (-2 * m0 * (x2 - x1)) * Real.exp (M q) ^ 2 := by
  have mono : MonotoneOn M (Ioo α β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo α β) (fun t ht => (hM t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hM t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [(hM t (interior_subset ht)).deriv]
    exact hpos t (interior_subset ht)
  have mx1 : x1 ∈ Ioo α β := ⟨h1, h12.trans_lt h2⟩
  have mx2 : x2 ∈ Ioo α β := ⟨h1.trans_le h12, h2⟩
  have k1 : M p ≤ M x1 := mono ⟨hp.1, hp.2.trans_lt mx1.2⟩ mx1 hp.2
  have k2 : M x2 ≤ M q := mono mx2 ⟨mx2.1.trans_le hq.1, hq.2⟩ hq.1
  obtain ⟨l1, l2⟩ := twist_localization (M := M) (m := m) (m0 := m0) h12
    (fun t ht => hM t ⟨h1.trans_le ht.1, ht.2.trans_lt h2⟩) hm
  have sq : ∀ {a b : ℝ}, a ≤ b → Real.exp a ^ 2 ≤ Real.exp b ^ 2 := fun h =>
    pow_le_pow_left (Real.exp_pos _).le (Real.exp_le_exp.mpr h) 2
  have e0 : 0 ≤ Real.exp (-2 * m0 * (x2 - x1)) := (Real.exp_pos _).le
  exact ⟨((sq (neg_le_neg k2)).trans l1).trans (mul_le_mul_of_nonneg_left (sq (neg_le_neg k1)) e0),
    ((sq k1).trans l2).trans (mul_le_mul_of_nonneg_left (sq k2) e0)⟩

end CFT.TwistDirac
