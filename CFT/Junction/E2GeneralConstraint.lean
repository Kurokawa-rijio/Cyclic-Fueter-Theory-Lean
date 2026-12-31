/-
  E2 スピン接続型でないデータ (W ≠ r′) でのハミルトン拘束・第1段 (E2-1)
  : つなぎ目の二根は残るか

  命題帳 E2: スピン接続型でないデータ (W ≠ r′) でのハミルトン拘束。
  つなぎ目の二根が残るか。足場は EYMInitialData と RootJunctionJump。

  背景: スピン接続型 (W = r′) では、YM の応力の (W′/r)² の項が
  W′ = r″ によって r″² の項になり、ハミルトン拘束は r″ の二次式
    K r″² + 2r r″ + (K(1 − r′²)²/(2r²) − (1 − r′²)) = 0
  になる (RootJunctionJump.hamC_quadratic)。接合の点 (r, r′) = (ℓ, 0)
  では解はちょうど二つ、r″ = 0 (首) と r″ = −1/ℓ (帽子) だけ
  (junction_two_values)。二根はこの二次式の産物である。

  この段の結論: 一般のデータ (W, W′ を r, r′, r″ から独立なデータと
  する) では、ハミルトン拘束は r″ について一次式になり、解は一意に
  決まる。すなわち「二根」は r″ の方程式の根としては残らない。
    r″ = ((1 − r′²) − K((1 − W²)²/(2r²) + W′²)) / (2r)
  ただし K = 8πG/g²。接合の点 (ℓ, 0)、K = 2ℓ² では
    r″ = (1 − (1 − W²)² − 2ℓ²W′²) / (2ℓ)。
  二つの古典値は、自由なデータ W′ の二つの値として残る:
    W = 0, W′ = 0 ⟹ r″ = 0 (首)、³R = 2/ℓ²;
    W = 0, W′ = −1/ℓ ⟹ r″ = −1/ℓ (帽子)、³R = 6/ℓ²。
  すなわち角のあるダンベルでは、r″ の跳びは W′ の跳びに置き換わる (W は接合で
  連続で 0、W′ が −1/ℓ から 0 へ跳ぶ)。C^∞ のデータでは W′ も r″ も連続に移る
  (SmoothDumbbell)。二つの式 (³R とエネルギー) は、SliceFromQuaternions で
  単位四元数 q と θ = q̄ dq から計算してある。スピン接続型への帰着 (W = r′、W′ = r″)
  では旧来の hamC と一致し、接合での二根も再現される
  (e2_spin_junction_two_values)。

  注意: これは初期データ (一時刻の拘束) の話。W = r′ が時間発展で
  保たれるかは別問題で、EYMInitialData.sector_delta によれば
  保たれるのは三つの相 (平坦・S³(ℓ)・S²×ℝ(ℓ)) の上だけである。
-/
import CFT.Junction.RootJunctionJump

namespace CFT.E2

open Real

/-- 一般の初期データ (W, W′ を独立なデータとする) のハミルトン拘束:
    ³R = 2(1 − r′² − 2rr″)/r²、16πGρ = K((1 − W²)²/r⁴ + 2W′²/r²)
    (K = 8πG/g²、ρ は EYMInitialData.rho の一般形)。 -/
def e2HamC (K r0 r1 r2 W w1 : ℝ) : Prop :=
  2 * (1 - r1 ^ 2 - 2 * r0 * r2) / r0 ^ 2
    = K * ((1 - W ^ 2) ^ 2 / r0 ^ 4 + 2 * w1 ^ 2 / r0 ^ 2)

/-- 【E2-1】一般の拘束は r″ について一次式: r″ は一意に決まる -/
theorem e2_hamC_linear (K r0 r1 r2 W w1 : ℝ) (hr : r0 ≠ 0) :
    e2HamC K r0 r1 r2 W w1 ↔
      r2 = ((1 - r1 ^ 2) - K * ((1 - W ^ 2) ^ 2 / (2 * r0 ^ 2) + w1 ^ 2)) / (2 * r0) := by
  unfold e2HamC
  have hr2 : r0 ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hr4 : r0 ^ 4 ≠ 0 := pow_ne_zero 4 hr
  constructor
  · intro h
    have h' : 2 * (1 - r1 ^ 2 - 2 * r0 * r2) / r0 ^ 2
        - K * ((1 - W ^ 2) ^ 2 / r0 ^ 4 + 2 * w1 ^ 2 / r0 ^ 2) = 0 := sub_eq_zero.mpr h
    have e : 2 * (1 - r1 ^ 2 - 2 * r0 * r2) / r0 ^ 2
        - K * ((1 - W ^ 2) ^ 2 / r0 ^ 4 + 2 * w1 ^ 2 / r0 ^ 2)
        = (2 / r0 ^ 4) * (r0 ^ 2 * (1 - r1 ^ 2) - 2 * r0 ^ 3 * r2
          - (K / 2) * (1 - W ^ 2) ^ 2 - K * w1 ^ 2 * r0 ^ 2) := by
      field_simp
      ring
    rw [e] at h'
    have hpoly : r0 ^ 2 * (1 - r1 ^ 2) - 2 * r0 ^ 3 * r2
        - (K / 2) * (1 - W ^ 2) ^ 2 - K * w1 ^ 2 * r0 ^ 2 = 0 := by
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact absurd h1 (div_ne_zero two_ne_zero hr4)
      · exact h1
    have hlin : r2 * (2 * r0)
        = (1 - r1 ^ 2) - K * ((1 - W ^ 2) ^ 2 / (2 * r0 ^ 2) + w1 ^ 2) := by
      have e2 : (1 - r1 ^ 2) - K * ((1 - W ^ 2) ^ 2 / (2 * r0 ^ 2) + w1 ^ 2)
          = (r0 ^ 2 * (1 - r1 ^ 2) - (K / 2) * (1 - W ^ 2) ^ 2 - K * w1 ^ 2 * r0 ^ 2)
            / r0 ^ 2 := by
        field_simp
        ring
      rw [e2, eq_div_iff hr2]
      linear_combination -hpoly
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr)]
    exact hlin
  · intro h
    rw [h]
    field_simp
    ring

/-- 【E2-1】一般のデータでは r″ は一意: 二根は残らない -/
theorem e2_hamC_unique (K r0 r1 r2 r2' W w1 : ℝ) (hr : r0 ≠ 0)
    (h : e2HamC K r0 r1 r2 W w1) (h' : e2HamC K r0 r1 r2' W w1) : r2 = r2' := by
  rw [e2_hamC_linear _ _ _ _ _ _ hr] at h h'
  rw [h, h']

/-- 【E2-1】接合の点 (ℓ, 0)、K = 2ℓ² での r″ の値 -/
theorem e2_junction_value (l r2 W w1 : ℝ) (hl : l ≠ 0)
    (h : e2HamC (2 * l ^ 2) l 0 r2 W w1) :
    r2 = (1 - (1 - W ^ 2) ^ 2 - 2 * l ^ 2 * w1 ^ 2) / (2 * l) := by
  rw [e2_hamC_linear _ _ _ _ _ _ hl] at h
  rw [h]
  field_simp
  ring

/-- 【E2-1】接合で W = 0, W′ = 0 なら r″ = 0 (首の枝) -/
theorem e2_junction_neck (l r2 : ℝ) (hl : l ≠ 0)
    (h : e2HamC (2 * l ^ 2) l 0 r2 0 0) : r2 = 0 := by
  have hv := e2_junction_value l r2 0 0 hl h
  rw [hv]
  simp

/-- 【E2-1】接合で W = 0, W′ = −1/ℓ なら r″ = −1/ℓ (帽子の枝) -/
theorem e2_junction_cap (l r2 : ℝ) (hl : l ≠ 0)
    (h : e2HamC (2 * l ^ 2) l 0 r2 0 (-1 / l)) : r2 = -1 / l := by
  have hv := e2_junction_value l r2 0 (-1 / l) hl h
  rw [hv]
  field_simp

/-- 【E2-1】接合での曲率: ³R = 2((1 − W²)² + 2ℓ²W′²)/ℓ² -/
theorem e2_junction_curv (l r2 W w1 : ℝ) (hl : l ≠ 0)
    (h : e2HamC (2 * l ^ 2) l 0 r2 W w1) :
    CFT.RootJunction.R3 l 0 r2
      = 2 * ((1 - W ^ 2) ^ 2 + 2 * l ^ 2 * w1 ^ 2) / l ^ 2 := by
  have hv := e2_junction_value l r2 W w1 hl h
  unfold CFT.RootJunction.R3
  rw [hv]
  field_simp
  ring

/-- 【E2-1】首の枝の曲率 ³R = 2/ℓ² -/
theorem e2_junction_curv_neck (l r2 : ℝ) (hl : l ≠ 0)
    (h : e2HamC (2 * l ^ 2) l 0 r2 0 0) :
    CFT.RootJunction.R3 l 0 r2 = 2 / l ^ 2 := by
  have hc := e2_junction_curv l r2 0 0 hl h
  rw [hc]
  field_simp

/-- 【E2-1】帽子の枝の曲率 ³R = 6/ℓ² -/
theorem e2_junction_curv_cap (l r2 : ℝ) (hl : l ≠ 0)
    (h : e2HamC (2 * l ^ 2) l 0 r2 0 (-1 / l)) :
    CFT.RootJunction.R3 l 0 r2 = 6 / l ^ 2 := by
  have hc := e2_junction_curv l r2 0 (-1 / l) hl h
  rw [hc]
  field_simp
  ring

/-- 【E2-1】スピン接続型への帰着: W = r′、W′ = r″ なら旧来の hamC と一致 -/
theorem e2_spin_connection (K r0 r1 r2 : ℝ) (hr : r0 ≠ 0) :
    e2HamC K r0 r1 r2 r1 r2 ↔ CFT.EYM.hamC K r0 r1 r2 := by
  have hr2 : r0 ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hr4 : r0 ^ 4 ≠ 0 := pow_ne_zero 4 hr
  have h24 : (2 : ℝ) * r0 ^ 4 ≠ 0 := mul_ne_zero two_ne_zero hr4
  have e : K * ((1 - r1 ^ 2) ^ 2 / r0 ^ 4 + 2 * r2 ^ 2 / r0 ^ 2)
      = 2 * K * (r2 ^ 2 / r0 ^ 2 + (1 - r1 ^ 2) ^ 2 / (2 * r0 ^ 4)) := by
    field_simp
    ring
  unfold e2HamC CFT.EYM.hamC
  rw [e]

/-- 【E2-1】スピン接続型では接合の二根が再現される: W′ = r″ と置くと
    r″ = −ℓr″² となり、r″ = 0 ∨ r″ = −1/ℓ -/
theorem e2_spin_junction_two_values (l r2 : ℝ) (hl : l ≠ 0) :
    e2HamC (2 * l ^ 2) l 0 r2 0 r2 ↔ r2 = 0 ∨ r2 = -1 / l := by
  rw [e2_spin_connection _ _ _ _ hl]
  exact CFT.RootJunction.junction_two_values l r2 hl

/-- 【E2-1】まとめ: 一般のデータでは r″ は W′ の関数として一意に決まり、
    二つの古典値は W′ = 0 と W′ = −1/ℓ に対応する -/
theorem e2_summary (l : ℝ) (hl : l ≠ 0) :
    (∀ r2 W w1, e2HamC (2 * l ^ 2) l 0 r2 W w1 →
      r2 = (1 - (1 - W ^ 2) ^ 2 - 2 * l ^ 2 * w1 ^ 2) / (2 * l)) ∧
    (∀ r2, e2HamC (2 * l ^ 2) l 0 r2 0 0 → r2 = 0) ∧
    (∀ r2, e2HamC (2 * l ^ 2) l 0 r2 0 (-1 / l) → r2 = -1 / l) ∧
    (∀ r2, e2HamC (2 * l ^ 2) l 0 r2 0 r2 ↔ r2 = 0 ∨ r2 = -1 / l) := by
  exact ⟨fun r2 W w1 h => e2_junction_value l r2 W w1 hl h,
    fun r2 h => e2_junction_neck l r2 hl h,
    fun r2 h => e2_junction_cap l r2 hl h,
    fun r2 => e2_spin_junction_two_values l r2 hl⟩

end CFT.E2
