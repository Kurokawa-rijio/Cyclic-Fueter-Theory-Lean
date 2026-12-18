/-
  II.1 の小命題 (a3)：球対称な 3 次元計量 ds² + r²dΩ² のねじれなしで反対称な接続は一つだけで、
  それは `CFT.Action.om`（ω^θ_s = r′dθ、ω^φ_s = r′ sinθ dφ、ω^φ_θ = cosθ dφ）。

  これで「W = r′ は（ただ一つの）スピン接続」と読める：`CFT.Action.spin_is_witten` は om の係数が
  Witten の球対称な形の W = r′ に当たることを示している。
  証明：差 δ = ω′ − om は反対称で Σ_b(δ^a_{b,i} e^b_j − δ^a_{b,j} e^b_i) = 0。枠は対角 (1, r, r sinθ) なので
  D_{abc} = δ^a_{b,c}/e_c は最初の二つの添字で反対称、後ろの二つで対称になり、D = 0。
-/
import CFT.Unification.ActionSpinConnection

namespace CFT.ActionUniq

open CFT.Action

/-- 補題（計算・軽）：最初の二つで反対称、後ろの二つで対称な 3 添字の量は 0。仮定：その二つの対称性 -/
theorem anti_sym_zero (D : Fin 3 → Fin 3 → Fin 3 → ℝ) (ha : ∀ a b c, D a b c = -D b a c)
    (hs : ∀ a b c, D a b c = D a c b) (a b c : Fin 3) : D a b c = 0 := by
  have h1 := ha a b c
  have h2 := hs b a c
  have h3 := ha b c a
  have h4 := hs c b a
  have h5 := ha c a b
  have h6 := hs a c b
  linarith

/-- II.1 (a3)（定理・中）：ds² + r²dΩ² の正規直交枠について、ねじれなし（Cartan の第一構造方程式）で
    反対称な接続 ω′ は `om` に等しい。仮定：r ≠ 0、sinθ = S ≠ 0、ω′ の反対称性、ω′ のねじれが 0 -/
theorem spin_unique (r rp S C : ℝ) (hr : r ≠ 0) (hS : S ≠ 0) (ω' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hanti : ∀ a b i, ω' a b i = -ω' b a i)
    (htor : ∀ a i j, de r rp S C a i j
      + ∑ b, (ω' a b i * e r S b j - ω' a b j * e r S b i) = 0) :
    ω' = om rp S C := by
  set w : Fin 3 → ℝ := ![1, r, r * S] with hwdef
  have hw0 : ∀ j, w j ≠ 0 := by
    intro j; fin_cases j <;> simp [hwdef, hr, hS]
  have hsum : ∀ (f : Fin 3 → Fin 3 → Fin 3 → ℝ) (a i j : Fin 3),
      ∑ b, (f a b i * e r S b j - f a b j * e r S b i) = f a j i * w j - f a i j * w i := by
    intro f a i j
    simp only [e, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [hwdef] <;> ring1
  have hom_anti : ∀ a b i, om rp S C a b i = -om rp S C b a i := by
    intro a b i; fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [om]
  have hd : ∀ a i j, (ω' a j i - om rp S C a j i) * w j = (ω' a i j - om rp S C a i j) * w i := by
    intro a i j
    have h1 := htor a i j
    have h2 := spin_torsion_free r rp S C a i j
    unfold torsion at h2
    rw [hsum ω' a i j] at h1
    rw [hsum (om rp S C) a i j] at h2
    linear_combination h1 - h2
  let D : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c => (ω' a b c - om rp S C a b c) / w c
  have hDa : ∀ a b c, D a b c = -D b a c := by
    intro a b c
    show (ω' a b c - om rp S C a b c) / w c = -((ω' b a c - om rp S C b a c) / w c)
    rw [hanti a b c, hom_anti a b c]
    ring1
  have hDs : ∀ a b c, D a b c = D a c b := by
    intro a b c
    show (ω' a b c - om rp S C a b c) / w c = (ω' a c b - om rp S C a c b) / w b
    rw [div_eq_div_iff (hw0 c) (hw0 b)]
    linear_combination hd a c b
  funext a b i
  have h0 := anti_sym_zero D hDa hDs a b i
  have h0' : (ω' a b i - om rp S C a b i) / w i = 0 := h0
  rw [div_eq_zero_iff] at h0'
  rcases h0' with h | h
  · linarith
  · exact absurd h (hw0 i)

end CFT.ActionUniq
