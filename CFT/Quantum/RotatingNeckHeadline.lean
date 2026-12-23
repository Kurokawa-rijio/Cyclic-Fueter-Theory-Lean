/-
  XV.24 の組立て：対称性を仮定しない 2+2 分解、断面の形と拘束、回転する首。

  `xv24_headline` は次をまとめる（仮定は γ の正定値、滑らかさ、r₀ > 0 などで、結論を仮定に入れていない）。
  (1) 計量が 2+2 の形 −2e^f du dv + r² q_AB(…)(…)、det q = det γ に書ける ⇔ u, v が光的で断面が空間的。
      そのとき (f, r, b_u, b_v, q) はただ一通り。
  (2) γ = diag(1, m²) では q は楕円率 β ≥ 0 と向き θ で書ける。形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²。
  (3) ずれのない計量の Einstein–Yang–Mills の uu 成分 ⇔
      r_uu − f_u r_u + r(β_u² + sinh²(2β)θ_u²) + 2l² cosh(2β) W_u²/r = 0。よって r_uu − f_u r_u ≤ 0。
  (4) 回転する首は Einstein–Maxwell の解で、極限 Kerr–Newman 計量の地平線の近くの極限。断面の面積は
      軸に沿って一定で 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0。a ≠ 0 では断面は丸くない。

  注意：(3) の W_u² の係数は、丸くない断面では cosh 2β が掛かる（β = 0 で `gen_focusing` の 2l²/r）。
  軸対称でない断面の首を禁じる剛性の定理は、ここでは扱わない（外部の入力のまま）。
-/
import CFT.Quantum.NullSplitDecomposition
import CFT.Quantum.NullSplitRaychaudhuri
import CFT.Quantum.RotatingNeckGeometry

namespace CFT.RotatingNeck

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.NullSplit CFT.YMAnsatz Real Filter Topology

/-- 補題（軽）：a, Q のどちらかが 0 でなければ r₀ > 0 -/
theorem knR_pos (a Q : ℝ) (h : a ≠ 0 ∨ Q ≠ 0) : 0 < knR a Q := by
  refine sqrt_pos.2 ?_
  rcases h with h | h
  · have := sq_nonneg Q
    have : 0 < a ^ 2 := by positivity
    linarith
  · have := sq_nonneg a
    have : 0 < Q ^ 2 := by positivity
    linarith

/-- 2+2 の形の計量の例（空でないこと、軽）：平らな計量 −2du dv + dx² + dy² は `DoubleNull` -/
theorem doubleNull_example :
    DoubleNull (splitMetric 0 1 (fun _ => 0) (fun _ => 0) ![![1, 0], ![0, 1]]) := by
  refine (split_doubleNull 0 1 (fun _ => 0) (fun _ => 0) ![![1, 0], ![0, 1]] one_pos ?_).1
  refine (pos2_iff _).2 ⟨rfl, ?_, ?_⟩
  · show (0 : ℝ) < 1
    exact one_pos
  · show (0 : ℝ) < 1 * 1 - 0 * 0
    norm_num

/-- 面積の下限（定理・軽）：回転する首の断面の面積は 4πQ² 以上、等号は a = 0 だけ。仮定：r₀ > 0 -/
theorem sec_area_ge (a Q : ℝ) (h : 0 < knR a Q) (t ρ : ℝ) :
    4 * π * Q ^ 2 ≤ secArea (knMetric a Q) t ρ ∧
      (secArea (knMetric a Q) t ρ = 4 * π * Q ^ 2 ↔ a = 0) := by
  rw [sec_area a Q h]
  exact ⟨CFT.GEN.gen_kn_area_ge a Q, CFT.GEN.gen_kn_round_iff a Q⟩

/-- XV.24 の組立て（定理・重）：2+2 分解の存在と一意性、断面の形の表示、拘束、回転する首（冒頭の説明 (1)–(4)）。
    軸対称でない断面の剛性は含まない -/
theorem xv24_headline :
    -- (1) 2+2 分解
    (∀ (g : Fin 4 → Fin 4 → ℝ) (γ : Fin 2 → Fin 2 → ℝ), Pos2 γ →
      ((∃ d, IsSplit g γ d) ↔ DoubleNull g) ∧ (DoubleNull g → ∃! d, IsSplit g γ d)) ∧
    -- (2) 断面の形
    (∀ (m : ℝ) (q : Fin 2 → Fin 2 → ℝ), m ≠ 0 → Pos2 q → det2 q = det2 ![![1, 0], ![0, m ^ 2]] →
      ∃ β θ : ℝ, 0 ≤ β ∧ q 0 0 = cosh (2 * β) + sinh (2 * β) * cos (2 * θ) ∧
        q 1 1 = m ^ 2 * (cosh (2 * β) - sinh (2 * β) * cos (2 * θ)) ∧
        q 0 1 = m * (sinh (2 * β) * sin (2 * θ)) ∧ q 1 0 = m * (sinh (2 * β) * sin (2 * θ))) ∧
    (∀ β θ bd td : ℝ,
      -((2 * bd * (sinh (2 * β) + cosh (2 * β) * cos (2 * θ)) - 2 * td * sinh (2 * β) * sin (2 * θ))
          * (2 * bd * (sinh (2 * β) - cosh (2 * β) * cos (2 * θ)) + 2 * td * sinh (2 * β) * sin (2 * θ))
        - (2 * bd * cosh (2 * β) * sin (2 * θ) + 2 * td * sinh (2 * β) * cos (2 * θ)) ^ 2) / 4
        = bd ^ 2 + sinh (2 * β) ^ 2 * td ^ 2) ∧
    -- (3) 拘束
    (∀ (l : ℝ) (f r β θ m W : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (v : ℝ),
      ContDiff ℝ 2 (fun τ => f (Function.update x 0 τ)) →
      ContDiff ℝ 2 (fun τ => r (Function.update x 0 τ)) →
      ContDiff ℝ 2 (fun τ => β (Function.update x 0 τ)) →
      ContDiff ℝ 2 (fun τ => θ (Function.update x 0 τ)) →
      (∀ y, 0 < r y) → (∀ y, m y ≠ 0) → (∀ y τ, m (Function.update y 0 τ) = m y) →
      (einF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0
          = 2 * l ^ 2 * ymT (shapeG f r β θ m x) (shapeGi f r β θ m x)
              (ymF (W x) (pd 0 W x) (pd 1 W x) (m x) v) 0 0 ↔
        pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x
          + (r x * (pd 0 β x ^ 2 + sinh (2 * β x) ^ 2 * pd 0 θ x ^ 2)
            + 2 * l ^ 2 * cosh (2 * β x) * pd 0 W x ^ 2 / r x) = 0) ∧
      (einF (shapeG f r β θ m) (shapeGi f r β θ m) (shapeG_symm f r β θ m) x 0 0
          = 2 * l ^ 2 * ymT (shapeG f r β θ m x) (shapeGi f r β θ m x)
              (ymF (W x) (pd 0 W x) (pd 1 W x) (m x) v) 0 0 →
        pd 0 (pd 0 r) x - pd 0 f x * pd 0 r x ≤ 0)) ∧
    -- (4) 回転する首
    (∀ a Q : ℝ, a ≠ 0 ∨ Q ≠ 0 →
      (∀ x : Fin 4 → ℝ, x 1 ≠ 0 → sin (x 2) ≠ 0 →
        (∀ i j, einF (knMetric a Q) (knInv a Q) (knMetric_symm a Q) x i j
          = 2 * emT (knMetric a Q x) (knInv a Q x) (faraday (knA a Q) x) i j) ∧
        ∀ i, maxwellDiv (knVol a Q) (knInv a Q) (knA a Q) x i = 0) ∧
      (∀ x : Fin 4 → ℝ, x 1 ≠ 0 → ∀ i j,
        Tendsto (fun ε => pull (blMetric a Q) (zoom a Q ε) x i j) (𝓝[≠] 0)
          (𝓝 (knMetric a Q x i j))) ∧
      (∀ t ρ, secArea (knMetric a Q) t ρ = 4 * π * (Q ^ 2 + 2 * a ^ 2) ∧
        4 * π * Q ^ 2 ≤ secArea (knMetric a Q) t ρ ∧
        (secArea (knMetric a Q) t ρ = 4 * π * Q ^ 2 ↔ a = 0)) ∧
      ((∃ K, ∀ θ, 0 < θ → θ < π → gaussK (knS a Q) (knG a Q) θ = K) ↔ a = 0)) := by
  refine ⟨fun g γ hγ => ⟨split_iff g γ hγ, split_existsUnique g γ hγ⟩,
    fun m q hm hq hd => split_shape m hm q hq hd,
    fun β θ bd td => (CFT.ClaimAssemblyXV19.xv24_shape_unimodular_shear β θ bd td).2,
    fun l f r β θ m W x v hf hr hβ hθ hpos hm0 hm =>
      constraint_uu l f r β θ m W x v hf hr hβ hθ hpos hm0 hm, ?_⟩
  intro a Q haQ
  have h := knR_pos a Q haQ
  exact ⟨fun x hr hs => ⟨kn_einstein_tensor a Q h x hr hs, kn_maxwell a Q h x hr hs⟩,
    fun x hx i j => kn_limit a Q h x hx i j,
    fun t ρ => ⟨sec_area a Q h t ρ, sec_area_ge a Q h t ρ⟩, sec_gauss_const_iff a Q h⟩

end CFT.RotatingNeck
