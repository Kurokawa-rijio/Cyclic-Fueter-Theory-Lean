/-
  VIII.2 の見出し:標準埋め込みで α′ 項が消え、Ω の方程式も成り立つこと

  設定(正規直交枠の成分、任意次元、Euclid 符号)。ヘテロティックの O(α′) の作用から出る方程式を、次の形で
  出発点に置く(`HetEqs`)。Ω = Γ − sH は重力の側の接続、A はゲージ場、F(·) は曲率、c₁, c₂, c₃ は α′ の係数。
    計量      :G_bd + c₁ (T_bd(A) − T_bd(Ω)) = 0、T_bd(A) = Σ_a tr(F_ba F_da)
    ディラトン:Φ + c₂ (|F(A)|² − |F(Ω)|²) = 0、|F|² = Σ_ab tr(F_ab F_ab)
    H         :B_bd = 0
    Bianchi   :(dH)_abcd + c₃ (P_abcd(A) − P_abcd(Ω)) = 0、P = tr F∧F の成分
    ゲージ場  :Σ_a (∇_aF)_ab − 2 Σ_a (∂_aφ) F_ab + s Σ_ax H_abx F_ax = 0
  c₁, c₂, c₃ は任意とする(作用から出る場合は c₁ = 2c₂、c₃ = 2c₂/s。この比は計算で確かめたもので、Lean にはない)。
  G, B は TorsionLowOrder.lean、Φ = R + 4∇²φ − 4(∂φ)² − (s²/3)H_abcH_abc。s = 1/2 がふつうの正規化。

  定理:
    * viii2_headline:A = ι(Ω)(標準埋め込み)なら
        (1) 5 つの方程式の全体 ⇔ α′ 項のない G = 0、Φ = 0、B = 0、dH = 0。ゲージ場の方程式は残らない
        (2) A は反対称(コンパクトな so(n + m) に値をとる)
    * viii2_dumbbell:Euclid 化した帽子と首(H = 0、φ = 一定、Ω = スピン接続)で、A = ι(Ω) は
        (1) 計量・ディラトン・Bianchi の α′ 項を消し、(2) ゲージ場の方程式をみたす。(3) Ricci テンソルは 0 でない

  断り:
    * 作用から HetEqs を導くことは形式化していない(理論の出発点としての入力)。計量の方程式は、ディラトンの
      方程式を使って g_bd の項を消した形で書いてある。O(α′) までの打ち切りで、高次の補正は含まない
    * HetEqs は、Ω を独立な場のように扱った形(Ω の変分からの寄与を書かない形)である。Ω を計量と H の関数として
      変分したときの寄与が低次の方程式に比例すること(Bergshoeff–de Roo の補題の変分の部分)は入力。
      ここで証明したのは、その核になる恒等式(TorsionYangMills.lean の ymTor_eq)と、それから従う (1)
    * どちらの符号の接続が A に入るかは H の符号の約束による(ここでは Ω_{−s})
    * viii2_dumbbell の (3) のとおり、帽子と首は低次の方程式の解ではなく、したがって HetEqs の
      全体の解でもない。(1) はどの枠のどの接続でも成り立つ代数で、ダンベルに固有なのは (2) と (3) である。ゲージ場の方程式は、U が調和なことから
      成り立つ(ConformalFlatYangMills.lean)。接合面は扱わない
    * ディラトンの方程式は (1) の両辺にそのまま現れるだけで、ゲージ場の方程式を導くのには使わない
-/
import CFT.Unification.DumbbellMetric
import CFT.Unification.GaugeStandardEmbedding

namespace CFT.BdR

open CFT.Embedding CFT.EmbeddingEOM

namespace OFrame

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℚ R] (F : OFrame ι R)
variable {p : Type*} [Fintype p]

/-- 行列の成分ごとの枠の微分 -/
def eM (a : ι) (M : Matrix p p R) : Matrix p p R := M.map (F.e a)

/-- 行列値のゲージ場 A_a の曲率(枠の成分) -/
def gCurv (A : ι → Matrix p p R) (k m : ι) : Matrix p p R :=
  F.eM k (A m) - F.eM m (A k) + (A k * A m - A m * A k) - ∑ x, F.br k m x • A x

/-- ゲージ場の方程式の左辺 -/
def gYM (H : ι → ι → ι → R) (s : ℚ) (f : ι → R) (A : ι → Matrix p p R) (b : ι) : Matrix p p R :=
  ∑ a, (F.eM a (F.gCurv A a b) + (A a * F.gCurv A a b - F.gCurv A a b * A a)
      - ∑ x, (F.Γ x a a • F.gCurv A x b + F.Γ x b a • F.gCurv A a x))
    - (2 : R) • ∑ a, f a • F.gCurv A a b
    + algebraMap ℚ R s • ∑ a, ∑ x, H a b x • F.gCurv A a x

/-- T_bd = Σ_a tr(F_ba F_da) -/
def gStress (A : ι → Matrix p p R) (b d : ι) : R :=
  ∑ a, (F.gCurv A b a * F.gCurv A d a).trace

/-- |F|² = Σ_ab tr(F_ab F_ab) -/
def gSq (A : ι → Matrix p p R) : R := ∑ a, ∑ b, (F.gCurv A a b * F.gCurv A a b).trace

/-- tr F∧F の成分(全体の定数倍を除く) -/
def gPont (A : ι → Matrix p p R) (a b c d : ι) : R :=
  (F.gCurv A a b * F.gCurv A c d).trace - (F.gCurv A a c * F.gCurv A b d).trace
    + (F.gCurv A a d * F.gCurv A b c).trace

/-- ディラトンの方程式の左辺 Φ = R + 4∇·f − 4 f² − (s²/3) H² -/
def dilEq (H : ι → ι → ι → R) (s : ℚ) (f : ι → R) : R :=
  ∑ a, F.ricT F.Γ a a + 4 * ∑ a, F.D1 F.Γ f a a - 4 * ∑ a, f a * f a
    - algebraMap ℚ R (s ^ 2 / 3) * ∑ a, ∑ b, ∑ c, H a b c * H a b c

/-- O(α′) の方程式の全体(出発点) -/
def HetEqs (H : ι → ι → ι → R) (s : ℚ) (φ : R) (c₁ c₂ c₃ : R) (A : ι → Matrix p p R) : Prop :=
  (∀ b d, F.metricEq H s (fun a => F.e a φ) b d
      + c₁ * (F.gStress A b d - F.gStress (mOm (F.Om H (-s))) b d) = 0)
    ∧ F.dilEq H s (fun a => F.e a φ) + c₂ * (F.gSq A - F.gSq (mOm (F.Om H (-s)))) = 0
    ∧ (∀ b d, F.fluxEq H (fun a => F.e a φ) b d = 0)
    ∧ (∀ a b c d, F.dH H a b c d
        + c₃ * (F.gPont A a b c d - F.gPont (mOm (F.Om H (-s))) a b c d) = 0)
    ∧ ∀ b, F.gYM H s (fun a => F.e a φ) A b = 0

/-- α′ 項のない方程式(ゲージ場の方程式を含まない) -/
def LowEqs (H : ι → ι → ι → R) (s : ℚ) (φ : R) : Prop :=
  (∀ b d, F.metricEq H s (fun a => F.e a φ) b d = 0) ∧ F.dilEq H s (fun a => F.e a φ) = 0
    ∧ (∀ b d, F.fluxEq H (fun a => F.e a φ) b d = 0) ∧ ∀ a b c d, F.dH H a b c d = 0

/-! ### Ω 自身の方程式は、成分で ymTor -/

theorem gCurv_mOm (Ω : ι → ι → ι → R) (k m : ι) : F.gCurv (mOm Ω) k m = F.mF Ω k m :=
  (F.mF_eq Ω k m).symm

/-- 計量と両立する接続では、行列の形のゲージ場の方程式は ymTor と一致する -/
theorem gYM_mOm {H : ι → ι → ι → R} (hH : Alt3 H) (s : ℚ) (f : ι → R) (b k d : ι) :
    F.gYM H s f (mOm (F.Om H (-s))) b k d = F.ymTor H s f b k d := by
  have hO : ∀ i j a, F.Om H (-s) i j a = -F.Om H (-s) j i a := by
    intro i j a
    simp only [Om]
    rw [F.metric i j a, hH.s12 i j a]; ring
  have hc : ∀ a, ∑ x, F.Om H (-s) k x a * F.curv (F.Om H (-s)) x d a b
        - ∑ x, F.curv (F.Om H (-s)) k x a b * F.Om H (-s) x d a
      = -∑ x, (F.Om H (-s) x k a * F.curv (F.Om H (-s)) x d a b
          + F.Om H (-s) x d a * F.curv (F.Om H (-s)) k x a b) := by
    intro a
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hO k x a]; ring
  simp only [gYM, gCurv_mOm, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [ymTor, divG]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := hc a
  show F.e a (F.curv (F.Om H (-s)) k d a b)
      + (∑ x, F.Om H (-s) k x a * F.curv (F.Om H (-s)) x d a b
        - ∑ x, F.curv (F.Om H (-s)) k x a b * F.Om H (-s) x d a)
      - ∑ x, (F.Γ x a a * F.curv (F.Om H (-s)) k d x b + F.Γ x b a * F.curv (F.Om H (-s)) k d a x)
    = _
  rw [h]; ring

/-! ### 標準埋め込み -/

variable [DecidableEq p] {m : Type*} [Fintype m] [DecidableEq m]

theorem eM_iota (a : ι) (X : Matrix p p R) :
    F.eM a (iota (m := m) X) = iota (F.eM a X) := by
  ext (i | i) (j | j) <;> simp [eM, iota]

/-- 曲率は埋め込みと可換 -/
theorem gCurv_iota (A : ι → Matrix p p R) (k n : ι) :
    F.gCurv (fun a => iota (m := m) (A a)) k n = iota (F.gCurv A k n) := by
  simp only [gCurv, eM_iota, iota_mul, iota_sub, iota_add, ← iota_smul, ← iota_sum]

/-- ゲージ場の方程式は埋め込みと可換 -/
theorem gYM_iota (H : ι → ι → ι → R) (s : ℚ) (f : ι → R) (A : ι → Matrix p p R) (b : ι) :
    F.gYM H s f (fun a => iota (m := m) (A a)) b = iota (F.gYM H s f A b) := by
  simp only [gYM, gCurv_iota, eM_iota, iota_mul, iota_sub, iota_add, ← iota_smul, ← iota_sum]

theorem gStress_iota (A : ι → Matrix p p R) (b d : ι) :
    F.gStress (fun a => iota (m := m) (A a)) b d = F.gStress A b d := by
  simp only [gStress, gCurv_iota, trace_embed]

theorem gSq_iota (A : ι → Matrix p p R) :
    F.gSq (fun a => iota (m := m) (A a)) = F.gSq A := by
  simp only [gSq, gCurv_iota, trace_embed]

theorem gPont_iota (A : ι → Matrix p p R) (a b c d : ι) :
    F.gPont (fun a => iota (m := m) (A a)) a b c d = F.gPont A a b c d := by
  simp only [gPont, gCurv_iota, trace_embed]

end OFrame

open OFrame

/-- **VIII.2 の見出し(一般)** -/
theorem viii2_headline {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [Algebra ℚ R] (F : OFrame ι R) {m : Type*} [Fintype m] [DecidableEq m]
    {H : ι → ι → ι → R} (hH : Alt3 H) (s : ℚ) (φ c₁ c₂ c₃ : R) :
    (F.HetEqs H s φ c₁ c₂ c₃ (fun a => iota (m := m) (mOm (F.Om H (-s)) a)) ↔ F.LowEqs H s φ)
      ∧ ∀ a, (iota (m := m) (mOm (F.Om H (-s)) a)).transpose
          = -iota (mOm (F.Om H (-s)) a) := by
  constructor
  · simp only [HetEqs, LowEqs, gStress_iota, gSq_iota, gPont_iota, sub_self, mul_zero, add_zero]
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, h4, fun b => ?_⟩
      have h : F.gYM H s (fun a => F.e a φ) (mOm (F.Om H (-s))) b = 0 := by
        ext k d
        rw [F.gYM_mOm hH, F.ymTor_of_eqs hH h4 s _ h1 h3]; rfl
      rw [gYM_iota, h, iota_zero]
  · intro a
    refine CFT.FixGauge.iota_antisymm _ ?_
    ext i j
    show F.Om H (-s) j i a = -F.Om H (-s) i j a
    simp only [Om]
    rw [F.metric j i a, hH.s12 j i a]; ring

/-- H = 0、φ = 一定 で、スピン接続が Yang–Mills 方程式をみたせば、A = ι(Γ) はゲージ場の方程式をみたす -/
theorem embedded_spin_connection {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [Algebra ℚ R] (F : OFrame ι R) {m : Type*} [Fintype m] [DecidableEq m]
    (h : ∀ b k d, F.divG F.Γ (F.curv F.Γ) b k d = 0) (s : ℚ) (b : ι) :
    F.gYM (fun _ _ _ => 0) s (fun _ => 0) (fun a => iota (m := m) (mOm F.Γ a)) b = 0 := by
  have hH : Alt3 (fun _ _ _ : ι => (0 : R)) := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  have hO : F.Om (fun _ _ _ => 0) (-s) = F.Γ := by funext a b c; simp [Om]
  have h1 : F.gYM (fun _ _ _ => 0) s (fun _ => 0) (mOm F.Γ) b = 0 := by
    ext k d
    have h2 := F.gYM_mOm hH s (fun _ => 0) b k d
    rw [hO] at h2
    rw [h2]
    simp only [ymTor, hO, h, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
    rfl
  rw [gYM_iota, h1, iota_zero]

/-- **VIII.2 の見出し(ダンベル)**:Euclid 化した帽子と首、H = 0、φ = 一定、Ω = スピン接続 -/
theorem viii2_dumbbell {l : ℝ} (hl : l ≠ 0) {m : Type*} [Fintype m] [DecidableEq m] (s : ℚ) :
    ((∀ b d, (capFrame hl).gStress (fun a => iota (m := m) (mOm (capFrame hl).Γ a)) b d
          = (capFrame hl).gStress (mOm (capFrame hl).Γ) b d)
      ∧ (capFrame hl).gSq (fun a => iota (m := m) (mOm (capFrame hl).Γ a))
          = (capFrame hl).gSq (mOm (capFrame hl).Γ)
      ∧ (∀ a b c d, (capFrame hl).gPont (fun a => iota (m := m) (mOm (capFrame hl).Γ a)) a b c d
          = (capFrame hl).gPont (mOm (capFrame hl).Γ) a b c d)
      ∧ (∀ b, (capFrame hl).gYM (fun _ _ _ => 0) s (fun _ => 0)
          (fun a => iota (m := m) (mOm (capFrame hl).Γ a)) b = 0)
      ∧ (capFrame hl).ricT (capFrame hl).Γ 0 1 ≠ 0)
    ∧ ((∀ b d, (neckFrame hl).gStress (fun a => iota (m := m) (mOm (neckFrame hl).Γ a)) b d
          = (neckFrame hl).gStress (mOm (neckFrame hl).Γ) b d)
      ∧ (neckFrame hl).gSq (fun a => iota (m := m) (mOm (neckFrame hl).Γ a))
          = (neckFrame hl).gSq (mOm (neckFrame hl).Γ)
      ∧ (∀ a b c d, (neckFrame hl).gPont (fun a => iota (m := m) (mOm (neckFrame hl).Γ a)) a b c d
          = (neckFrame hl).gPont (mOm (neckFrame hl).Γ) a b c d)
      ∧ (∀ b, (neckFrame hl).gYM (fun _ _ _ => 0) s (fun _ => 0)
          (fun a => iota (m := m) (mOm (neckFrame hl).Γ a)) b = 0)
      ∧ (neckFrame hl).ricT (neckFrame hl).Γ 1 2 ≠ 0) :=
  ⟨⟨fun b d => gStress_iota _ _ b d, gSq_iota _ _, fun a b c d => gPont_iota _ _ a b c d,
      embedded_spin_connection _ (cap_yangMills hl) s, cap_ricci_ne hl⟩,
    ⟨fun b d => gStress_iota _ _ b d, gSq_iota _ _, fun a b c d => gPont_iota _ _ a b c d,
      embedded_spin_connection _ (neck_yangMills hl) s, neck_ricci_ne hl⟩⟩

end CFT.BdR
