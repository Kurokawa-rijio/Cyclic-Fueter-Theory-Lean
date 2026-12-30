/-
  VI.6 の見出し：物理的内積は要請 (P1)〜(P3) のもとで一意（`vi6_headline`）。既約な表現についての主張である。

  要請は `Rep`（(P1)(P2)）と `Irred`（(P3)）。k̂ = K̂ − K₀ を T(t) = e^{−tk̂}（t ≥ 0）で、D̂ を V(u) = e^{−iuD̂/ħ} で表す。
  1. 古典：T = ab/(2p_a)、D = (K − K₀)T について {T, K} = 1、{D, K} = K − K₀、K > K₀ = 8c²ℓ。
     b > 0 で、p_a のどちらの符号でも（a の符号は制限しない）、(K, T) の像は半平面 K > K₀、T ∈ ℝ の全体（`half_plane`）。
     p_a の符号は軌道に沿って保存しない（b の折り返し点で a と p_a が同時に 0 を通る）ので、二つの符号は別々のセクターではない。
     K > K₀ の部分で (K, T) が軌道を一つずつ分けることは、別の定理 `CFT.NeckOrbit.vi6_orbits`（`ClassicalOrbits`）。この見出しの型には入れていない。
  2. 要請から：k̂、D̂ は自己共役、k̂ ≥ 0 で核は 0、k̂V(u) = e^{−u}V(u)k̂。
  3. 標準の表現 S は既約。L²(ℝ, du) の上で D̂f = iħf′（コンパクト台の C¹ 級の f）。f = e^{u/2}ψ と `lc_deriv` を合わせると D̂ψ = iħ(kψ′ + ½ψ)。
     旧い U(e^w, 0)ψ(k) = e^{w/2}ψ(e^w k) は、4 の V(w) と同じ式。
  4. (P1)〜(P3) をみたす 0 でない表現は S とユニタリ同値で、L²((K₀, ∞), dK) の上で
     T(t) は e^{−t(K − K₀)} の掛け算、V(w)ψ(K) = e^{w/2}ψ(K₀ + e^w(K − K₀))、k̂ は K − K₀ の掛け算（定義域も込めて）、内積は ∫ conj f·g dK。
  5. 既約な表現から有界な 0 でない絡作用素で移る内積は、正の定数倍を除いて一致。
  外部の分類定理（Gel'fand–Naimark）は使わない。

  断り：
  * 交換関係 [D̂, K̂] = iħ(K̂ − K₀) は、積分した形 V(u)T(t) = T(e^u t)V(u) で要請する。無限小の形との関係は
    `commutator_iff`・`vi6_stone`・`infinitesimal_not_enough`（この見出しの型には入れていない）。
  * 自己共役な k̂、D̂ から T、V を作る向き（Stone の定理）は `vi6_stone`・`vi6_operator`（この見出しの型には入れていない）。
  * 既約でない表現（同じ表現の直和など）では、成分どうしの相対的な重みは決まらない。
  * (P1)〜(P3) を要請することは量子化の規則で、古典からは導かない。
-/
import CFT.Quantum.AffinePhysicalSpace
import CFT.Quantum.PhysicalInnerProductUniquenessAssembly

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-- 種類：定理。どちらの符号の p_a でも、K > K₀ と T の任意の値が実現する（a の符号は制限しない） -/
theorem half_plane {c l C : ℝ} (T : ℝ) (hc : 0 < c) (hl : 0 < l) (h : 8 * c ^ 2 * l < C) :
    (∃ a b pa : ℝ, 0 < b ∧ 0 < pa ∧ (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b = C ∧ a * b / (2 * pa) = T)
    ∧ ∃ a b pa : ℝ, 0 < b ∧ pa < 0 ∧ (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b = C ∧ a * b / (2 * pa) = T := by
  obtain ⟨b, hb, hQ⟩ := (CFT.Phys2.physical_branch c l C hc hl).mpr h
  have s0 : 0 < Real.sqrt (CFT.WKB.Q c l C b) := Real.sqrt_pos.mpr hQ
  have sq : Real.sqrt (CFT.WKB.Q c l C b) ^ 2 = C * b - 4 * c ^ 2 * (b ^ 2 + l ^ 2) := by
    rw [Real.sq_sqrt hQ.le]
    rfl
  set s := Real.sqrt (CFT.WKB.Q c l C b)
  have k : ∀ p : ℝ, p ^ 2 = s ^ 2 → p ≠ 0 →
      (p ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b = C ∧ (2 * p * T / b) * b / (2 * p) = T := fun p hp p0 => by
    constructor
    · rw [hp, sq]
      field_simp
    · field_simp
  exact ⟨⟨2 * s * T / b, b, s, hb, s0, k s rfl s0.ne'⟩, ⟨2 * -s * T / b, b, -s, hb, neg_lt_zero.mpr s0, k (-s) (neg_sq s) (neg_ne_zero.mpr s0.ne')⟩⟩

/-- 旧い U(α, τ) の τ = 0 の部分：U(e^w, 0)ψ(k) = e^{w/2}ψ(e^w k) -/
theorem U_dilation (κ w : ℝ) (ψ : ℝ → ℂ) (k : ℝ) : CFT.Affine.U κ (rexp w) 0 ψ k = ((rexp (w / 2) : ℝ) : ℂ) * ψ (rexp w * k) := by
  have s : Real.sqrt (rexp w) = rexp (w / 2) := by
    rw [← exp_half, Real.sqrt_mul_self (Real.exp_pos _).le]
  unfold CFT.Affine.U
  rw [s, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- S の D̂：D̂f = iħf′（コンパクト台の C¹ 級の f） -/
theorem S_dhat (hb : ℝ) {f : ℝ → ℂ} (h1 : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {F G : L2R} (hF : F =ᵐ[volume] f)
    (hG : G =ᵐ[volume] deriv f) : ∃ m : F ∈ (dhat S hb).domain, dhat S hb ⟨F, m⟩ = (Complex.I * hb) • G := by
  have g := S_gen_V h1 hs hF hG
  exact ⟨genP_mem g, by rw [dhat_eq S g, neg_smul_neg]⟩

/-! ### 見出し -/

universe u v

/-- 種類：定理（VI.6 の見出し）。(P1)〜(P3) をみたす表現はユニタリ同値を除いて一つで、有界に移り合う内積は正の定数倍を除いて一致する -/
theorem vi6_headline :
    -- 1. 古典：p_a のどちらの符号でも、(K, T) の像は半平面 K > K₀、T ∈ ℝ の全体
    ((∀ a b pa c l : ℝ, 0 < b → pa ≠ 0 →
        8 * c ^ 2 * l < (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b
        ∧ CFT.AlphaVI.Ta b pa * CFT.AlphaVI.Kpa b pa - CFT.AlphaVI.Tpa a b pa * CFT.AlphaVI.Ka
          + CFT.AlphaVI.Tb a pa * CFT.AlphaVI.Kpb - CFT.AlphaVI.Tpb * CFT.AlphaVI.Kb b pa c l = 1
        ∧ (CFT.AlphaVI.Ka * (a * b / (2 * pa)) + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Ta b pa) * CFT.AlphaVI.Kpa b pa
          - (CFT.AlphaVI.Kpa b pa * (a * b / (2 * pa)) + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Tpa a b pa) * CFT.AlphaVI.Ka
          + (CFT.AlphaVI.Kb b pa c l * (a * b / (2 * pa)) + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Tb a pa) * CFT.AlphaVI.Kpb
          - (CFT.AlphaVI.Kpb * (a * b / (2 * pa)) + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) * CFT.AlphaVI.Tpb) * CFT.AlphaVI.Kb b pa c l
          = (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l)
      ∧ ∀ c l C T : ℝ, 0 < c → 0 < l → 8 * c ^ 2 * l < C →
        (∃ a b pa : ℝ, 0 < b ∧ 0 < pa ∧ (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b = C ∧ a * b / (2 * pa) = T)
        ∧ ∃ a b pa : ℝ, 0 < b ∧ pa < 0 ∧ (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b = C ∧ a * b / (2 * pa) = T)
    -- 2. 要請から出る k̂ = K̂ − K₀ と D̂ の性質
    ∧ (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : Rep H),
        IsSelfAdjoint (khat R)
        ∧ (∀ hb : ℝ, hb ≠ 0 → IsSelfAdjoint (dhat R hb))
        ∧ (∀ x : (khat R).domain, 0 ≤ RCLike.re (inner (x : H) (khat R x) : ℂ))
        ∧ (∀ x : (khat R).domain, khat R x = 0 → (x : H) = 0)
        ∧ ∀ (u : ℝ) (x : (khat R).domain),
          ∃ m : R.V u (x : H) ∈ (khat R).domain, khat R ⟨R.V u x, m⟩ = ((rexp (-u) : ℝ) : ℂ) • R.V u (khat R x))
    -- 3. 標準の表現
    ∧ (Irred S
      ∧ (∀ (κ w : ℝ) (ψ : ℝ → ℂ) (k : ℝ), CFT.Affine.U κ (rexp w) 0 ψ k = ((rexp (w / 2) : ℝ) : ℂ) * ψ (rexp w * k))
      ∧ (∀ (hb : ℝ) (f : ℝ → ℂ) (F G : L2R), ContDiff ℝ 1 f → HasCompactSupport f → F =ᵐ[volume] f → G =ᵐ[volume] deriv f →
          ∃ m : F ∈ (dhat S hb).domain, dhat S hb ⟨F, m⟩ = (Complex.I * hb) • G)
      ∧ ∀ (K0 : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (u : ℝ), HasDerivAt ψ ψ' (ee K0 u) →
          HasDerivAt (lK K0 ψ) (((rexp (u / 2) : ℝ) : ℂ) * (((rexp u : ℝ) : ℂ) * ψ' + 1 / 2 * ψ (ee K0 u))) u)
    -- 4. (P1)〜(P3) をみたす表現は、標準の表現と、また L²((K₀, ∞), dK) の上の具体的な形とユニタリ同値
    ∧ (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (R : Rep H), Irred R →
        Equivalent R S
        ∧ ∀ c l : ℝ, ∃ U : H ≃ₗᵢ[ℂ] CFT.Phys.Hphys c l,
          (∀ t, 0 ≤ t → ∀ x, U (R.T t x) =ᵐ[volume.restrict (Ioi (8 * c ^ 2 * l))]
            fun K => ((rexp (-(t * (K - 8 * c ^ 2 * l))) : ℝ) : ℂ) * U x K)
          ∧ (∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi (8 * c ^ 2 * l))]
            fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (8 * c ^ 2 * l + rexp w * (K - 8 * c ^ 2 * l)))
          ∧ (∀ x y, Gen R.T x y ↔ U y =ᵐ[volume.restrict (Ioi (8 * c ^ 2 * l))] fun K => ((K - 8 * c ^ 2 * l : ℝ) : ℂ) * U x K)
          ∧ ∀ x y, (inner x y : ℂ) = ∫ K in Ioi (8 * c ^ 2 * l), (starRingEnd ℂ) (U x K) * U y K)
    -- 5. 有界に移り合う内積は、正の定数倍を除いて一致
    ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (H' : Type v) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] (R : Rep H) (R' : Rep H') (J : H →L[ℂ] H'),
        Irred R → J ≠ 0 → (∀ t, 0 ≤ t → ∀ x, J (R.T t x) = R'.T t (J x)) → (∀ u x, J (R.V u x) = R'.V u (J x)) →
        ∃ c : ℝ, 0 < c ∧ ∀ x y, (inner (J x) (J y) : ℂ) = c * inner x y :=
  ⟨⟨fun a b pa c l hb hp => ⟨CFT.Phys2.K_gt_min b pa c l hb hp, CFT.AlphaVI.bracket_TK a b pa c l hb.ne' hp,
        CFT.Phys2.affine_bracket a b pa c l _ _ _ hb.ne' hp⟩,
      fun _ _ _ T hc hl h => half_plane T hc hl h⟩,
    fun _ _ _ _ R => ⟨khat_sa R, fun _ h => dhat_sa R h, khat_nonneg R, khat_inj R, khat_comm R⟩,
    ⟨S_irred, U_dilation, fun hb _ _ _ h1 hs hF hG => S_dhat hb h1 hs hF hG, fun _ _ _ _ h => lc_deriv h⟩,
    fun _ _ _ _ _ _ ir => ⟨classification ir, fun c l => phys_model ir (8 * c ^ 2 * l)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ ir j0 jT jV => inner_unique ir j0 jT jV⟩

end CFT.PhysInner
