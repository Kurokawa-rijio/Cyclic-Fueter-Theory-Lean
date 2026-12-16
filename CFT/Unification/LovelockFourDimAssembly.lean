/-
  C-1 の組立て：4 次元で発散ゼロな重力テンソルは E = α·G + γ·g に限る。

  仮定の組（この定理が主張する範囲）：
  (A1) 次元は 4。
  (A2) E は Lovelock 型：k 次の項は一般化クロネッカー・デルタ
       δ^{a c₁…c₂ₖ}_{b d₁…d₂ₖ}（(2k+1)×(2k+1) 行列式）と曲率の積の縮約。
       k = 0 は計量 g、k = 1 は Ric と R·g の線形結合 α·Ric + β·R·g。
  (A3) 発散ゼロ。線形部分の発散は α·∇^a Ric_ad + β·∇_d R
       （計量の共変定数性による表示、`CFT.LovelockLinear.linDiv`）。
  (A4) 点 p はリーマン正規座標の点で、∇_d R がどこかの成分で 0 でない。

  証明の部品：
  * k ≥ 2 の項は、4 次元で 2k+1 ≥ 5 個の添字を反対称化するので、
    行列式の二つの行が一致して恒等的に 0（鳩の巣原理＋行列式）。
  * 縮約 Bianchi 恒等式 ∇^a Ric_ad = ½ ∇_d R は
    `CFT.ContractedBianchi.contracted_bianchi_normal`（計量の 3 階微分からの直接計算）
    から取る。
  * 線形部分は `CFT.LovelockLinear` の β = −α/2 と E = α·G + γ·g。

  この定理の外に残るもの：
  * 正規座標の点で 0 ならテンソルとして 0、という段（テンソル性）。
  * (A3) の発散の表示そのもの（計量の共変定数性）。
  * 公理の組の外（4 次元以外、曲率の 2 階を超える微分を含む作用、非局所な作用）。
-/
import CFT.Foundations.ContractedBianchiNormal
import CFT.Unification.LovelockLinearCurvature

namespace CFT.LovelockFourD

open Finset CFT.ContractedBianchi

/-! ## (1) 一般化クロネッカー・デルタと高階項の消滅 -/

/-- 一般化クロネッカー・デルタ δ^{v₁…vₘ}_{w₁…wₘ}（4 次元の添字）：
    (i, j) 成分が [vᵢ = wⱼ] の m×m 行列の行列式。 -/
noncomputable def gkd {m : ℕ} (v w : Fin m → Fin 4) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin m => if v i = w j then (1 : ℝ) else 0)

/-- 4 次元では 5 個以上の添字の一般化クロネッカー・デルタは恒等的に 0：
    鳩の巣原理で上の添字に重複があり、行列式の二つの行が一致する。 -/
theorem gkd_eq_zero {m : ℕ} (hm : 4 < m) (v w : Fin m → Fin 4) : gkd v w = 0 := by
  obtain ⟨x, y, hxy, hv⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt v (by simp only [Fintype.card_fin]; omega)
  unfold gkd
  apply Matrix.det_zero_of_row_eq hxy
  funext k
  simp only [Matrix.of_apply, hv]

/-- k = 0 の項：1 個の添字のデルタは δ^a_b（計量の項、宇宙項に対応）。 -/
theorem gkd_one (a b : Fin 4) :
    gkd (Matrix.vecCons a ![]) (Matrix.vecCons b ![]) = if a = b then 1 else 0 := by
  simp [gkd, Matrix.det_fin_one]

/-- k ≥ 2 の Lovelock 項は 4 次元で恒等的に 0：
    曲率の積 W がどんな形でも、δ^{a c}_{b d}（添字 2k+1 個）との縮約は消える。 -/
theorem lovelock_term_vanish {k : ℕ} (hk : 2 ≤ k)
    (W : (Fin (2 * k) → Fin 4) → (Fin (2 * k) → Fin 4) → ℝ) (a b : Fin 4) :
    ∑ x : Fin (2 * k) → Fin 4, ∑ y : Fin (2 * k) → Fin 4,
      gkd (Matrix.vecCons a x) (Matrix.vecCons b y) * W x y = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  have h0 : gkd (Matrix.vecCons a x) (Matrix.vecCons b y) = 0 := gkd_eq_zero (by omega) _ _
  rw [h0, zero_mul]

/-! ## (2) 縮約 Bianchi からの線形部分の決定 -/

variable {n : ℕ}

/-- 正規座標の点での ∇^a Ric_ad = g^ab ∂_b Ric_ad。 -/
noncomputable def divRic (gi : Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (d : Fin n) : ℝ :=
  ∑ a, ∑ b, gi a b * dRic gi H b a d

/-- 正規座標の点での ∇_d R = g^ab ∂_d Ric_ab。 -/
noncomputable def gradR (gi : Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (d : Fin n) : ℝ :=
  ∑ a, ∑ b, gi a b * dRic gi H d a b

/-- 縮約 Bianchi 恒等式 ∇^a Ric_ad = ½ ∇_d R（計量の 3 階微分からの計算）。 -/
theorem divRic_eq_half_gradR (gi : Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hgi : ∀ a b, gi a b = gi b a)
    (hH1 : ∀ x y u v w, H x y u v w = H y x u v w)
    (hH2 : ∀ x y u v w, H x y u v w = H x y v u w)
    (hH3 : ∀ x y u v w, H x y u v w = H x y u w v) (d : Fin n) :
    divRic gi H d = gradR gi H d / 2 := by
  have h := contracted_bianchi_normal gi H hgi hH1 hH2 hH3 d
  unfold divG at h
  unfold divRic gradR
  linarith

/-- 線形部分 α·Ric + β·R·g の発散が（実際の計量の 3 階微分で）0 で、
    ∇R がどこかで 0 でなければ β = −α/2。 -/
theorem beta_eq_of_div_free_geom (gi : Fin 4 → Fin 4 → ℝ)
    (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgi : ∀ a b, gi a b = gi b a)
    (hH1 : ∀ x y u v w, H x y u v w = H y x u v w)
    (hH2 : ∀ x y u v w, H x y u v w = H x y v u w)
    (hH3 : ∀ x y u v w, H x y u v w = H x y u w v) (α β : ℝ)
    (hdiv : ∀ d, CFT.LovelockLinear.linDiv α β (divRic gi H) (gradR gi H) d = 0)
    (hne : ∃ d, gradR gi H d ≠ 0) :
    β = -α / 2 := by
  have hb : divRic gi H = fun e => gradR gi H e / 2 :=
    funext (divRic_eq_half_gradR gi H hgi hH1 hH2 hH3)
  exact CFT.LovelockLinear.beta_eq_of_div_free α β (gradR gi H)
    (fun d => by have h := hdiv d; rwa [hb] at h) hne

/-! ## (3) 組立て：4 次元の Lovelock 型テンソルの一意性 -/

/-- C-1 の組立て（4 次元）：線形部分 α·Ric + β·R·g + γ·g に、
    任意の係数 c_k の高階 Lovelock 項（k = 2, …, K、曲率の積 W_k は任意）を
    加えたテンソルが発散ゼロなら、それは E = α·G + γ·g に等しい。
    高階項は恒等的に消え、線形部分は縮約 Bianchi から β = −α/2 に決まる。 -/
theorem lovelock_4d_unique (gi : Fin 4 → Fin 4 → ℝ)
    (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hgi : ∀ a b, gi a b = gi b a)
    (hH1 : ∀ x y u v w, H x y u v w = H y x u v w)
    (hH2 : ∀ x y u v w, H x y u v w = H x y v u w)
    (hH3 : ∀ x y u v w, H x y u v w = H x y u w v)
    (α β γ R : ℝ) (Ric g : Fin 4 → Fin 4 → ℝ) (K : ℕ) (c : ℕ → ℝ)
    (W : ∀ k : ℕ, (Fin (2 * k) → Fin 4) → (Fin (2 * k) → Fin 4) → ℝ)
    (hdiv : ∀ d, CFT.LovelockLinear.linDiv α β (divRic gi H) (gradR gi H) d = 0)
    (hne : ∃ d, gradR gi H d ≠ 0) (a d : Fin 4) :
    CFT.LovelockLinear.linE α β γ R Ric g a d
        + ∑ k ∈ Finset.Icc 2 K,
            c k * ∑ x : Fin (2 * k) → Fin 4, ∑ y : Fin (2 * k) → Fin 4, gkd (Matrix.vecCons a x) (Matrix.vecCons d y) * W k x y
      = α * CFT.LovelockLinear.einsteinG R Ric g a d + γ * g a d := by
  have hhigh : ∑ k ∈ Finset.Icc 2 K,
      c k * ∑ x : Fin (2 * k) → Fin 4, ∑ y : Fin (2 * k) → Fin 4, gkd (Matrix.vecCons a x) (Matrix.vecCons d y) * W k x y = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [lovelock_term_vanish hk.1 (W k) a d, mul_zero]
  rw [hhigh, add_zero]
  have hβ := beta_eq_of_div_free_geom gi H hgi hH1 hH2 hH3 α β hdiv hne
  rw [hβ]
  exact CFT.LovelockLinear.linE_eq_einstein α γ R Ric g a d

end CFT.LovelockFourD
