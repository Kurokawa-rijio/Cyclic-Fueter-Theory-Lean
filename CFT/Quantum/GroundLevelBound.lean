/-
  XII.8（n = 0）：H_K = p²/(4K) + K(1 − f²)² の、2 回微分可能な L² の固有関数の固有値は、どの K > 0 でも ½ より大きい
  （実数値は `ground_level`、複素数値は `ground_level_complex`）。
  したがって n = 0 の準位 ½ は、どの結合定数でも H_K の準位と一致しない（`xii8_ground`）。

  a = 1/(2K) の全体 a > 0 を、比較の関数 G（`CFT.GroundBarrier.no_low_level`）7 個で覆う：
    a ≥ 8 では G = 2x：(1 − x²)² − 4x² + a = (x² − 3)² + (a − 8)
    29/100 ≤ a ≤ 8 では [0, 4] の上の 4 次式 5 個、a ≤ 29/100 では [0, 1] の上の G = (8/5)x(x − 1)
  判定の量 (1 − x²)² − G² + a(G′ − 1) は a の一次式なので、各区間の両端の a で確かめればよい。両端では 8 次（4 次）の多項式で、
  小区間 [l, r] ごとに Σ c_k(x − l)^k(r − x)^{8−k}、c_k ≥ 0 の形（Bernstein の形）に書ける。係数はすべて有理数で、数値計算の誤差はない。
-/
import CFT.Foundations.GroundBarrier
import CFT.Quantum.FiniteCouplingLevel
import CFT.Foundations.HypothesisType

set_option maxHeartbeats 1000000

open Set Filter Topology MeasureTheory

namespace CFT.GroundLevel

open CFT.LinearOde CFT.Shooting CFT.GroundBarrier

/-- 4 次の比較の関数（定義）と、その微分 -/
def Gq (b c d e x : ℝ) : ℝ := b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4
def Gq1 (b c d e x : ℝ) : ℝ := b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3

theorem Gq_deriv (b c d e x : ℝ) : HasDerivAt (Gq b c d e) (Gq1 b c d e x) x :=
  ((((hasDerivAt_id' x).const_mul b).add ((hasDerivAt_pow 2 x).const_mul c)).add ((hasDerivAt_pow 3 x).const_mul d)).add
    ((hasDerivAt_pow 4 x).const_mul e) |>.congr_deriv (by unfold Gq1; push_cast; ring)

/-- Bernstein の形（8 次、係数 ≥ 0）は 0 以上 -/
theorem bern8 {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) (h8 : 0 ≤ c8) :
    0 ≤ c0 * w ^ 8 + c1 * (u * w ^ 7) + c2 * (u ^ 2 * w ^ 6) + c3 * (u ^ 3 * w ^ 5) + c4 * (u ^ 4 * w ^ 4) + c5 * (u ^ 5 * w ^ 3)
      + c6 * (u ^ 6 * w ^ 2) + c7 * (u ^ 7 * w) + c8 * u ^ 8 := by
  positivity

/-- Bernstein の形（4 次、係数 ≥ 0）は 0 以上 -/
theorem bern4 {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) {c0 c1 c2 c3 c4 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) :
    0 ≤ c0 * w ^ 4 + c1 * (u * w ^ 3) + c2 * (u ^ 2 * w ^ 2) + c3 * (u ^ 3 * w) + c4 * u ^ 4 := by
  positivity

/-- 判定の量は a の一次式なので、両端の a で 0 以上なら間でも 0 以上 -/
theorem q_between {a a0 a1 x : ℝ} {G G1 : ℝ → ℝ} (h0 : a0 ≤ a) (h1 : a ≤ a1) (h : a0 < a1) (q0 : 0 ≤ qG a0 G G1 x)
    (q1 : 0 ≤ qG a1 G G1 x) : 0 ≤ qG a G G1 x := by
  have e : qG a G G1 x = ((a1 - a) * qG a0 G G1 x + (a - a0) * qG a1 G G1 x) / (a1 - a0) := by
    rw [eq_div_iff (sub_pos.2 h).ne']
    unfold qG
    ring
  rw [e]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 h1) q0) (mul_nonneg (sub_nonneg.2 h0) q1)) (sub_pos.2 h).le

/-! ### 多項式の不等式（両端の a） -/

theorem cert1_lo : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG 2 (Gq (51 / 50) (-9 / 20) (33 / 50) (-11 / 100)) (Gq1 (51 / 50) (-9 / 20) (33 / 50) (-11 / 100)) x := by
  intro x hx
  rcases le_total x 1 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 26/25) (c1 := 163/25) (c2 := 43599/2500) (c3 := 64989/2500) (c4 := 232351/10000) (c5 := 31587/2500) (c6 := 10303/2500) (c7 := 477/625) (c8 := 41/625)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 2 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 41/625) (c1 := 179/625) (c2 := 1959/2500) (c3 := 5249/2500) (c4 := 39351/10000) (c5 := 10121/2500) (c6 := 5243/2500) (c7 := 351/625) (c8 := 64/625)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 hx.2) (c0 := 1/2500) (c1 := 417/80000) (c2 := 6629/160000) (c3 := 19111/80000) (c4 := 17877/20000) (c5 := 160201/80000) (c6 := 407337/160000) (c7 := 132499/80000) (c8 := 32737/80000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert1_hi : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG 8 (Gq (51 / 50) (-9 / 20) (33 / 50) (-11 / 100)) (Gq1 (51 / 50) (-9 / 20) (33 / 50) (-11 / 100)) x := by
  intro x hx
  rcases le_total x (1 / 4) with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 1900544/25) (c1 := 12255232/25) (c2 := 847051776/625) (c3 := 1307410176/625) (c4 := 1228562416/625) (c5 := 143729952/125) (c6 := 256510558/625) (c7 := 52024839/625) (c8 := 77235479/10000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x (1 / 2) with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 77235479/10000) (c1 := 5042128/125) (c2 := 13762233/125) (c3 := 151983872/625) (c4 := 272226906/625) (c5 := 66650368/125) (c6 := 248323664/625) (c7 := 100890624/625) (c8 := 17148016/625)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · rcases le_total x 1 with h2 | h2
      · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 h2) (c0 := 1071751/10000) (c1 := 1638837/1250) (c2 := 1683107/250) (c3 := 11736068/625) (c4 := 19555311/625) (c5 := 20086856/625) (c6 := 12504816/625) (c7 := 867328/125) (c8 := 644096/625)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
      · rcases le_total x 2 with h3 | h3
        · exact (bern8 (sub_nonneg.2 h2) (sub_nonneg.2 h3) (c0 := 2516/625) (c1 := 26504/625) (c2 := 471759/2500) (c3 := 1160549/2500) (c4 := 6927351/10000) (c5 := 1610021/2500) (c6 := 913043/2500) (c7 := 72426/625) (c8 := 9889/625)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
        · exact (bern8 (sub_nonneg.2 h3) (sub_nonneg.2 hx.2) (c0 := 9889/160000) (c1 := 23121/40000) (c2 := 363179/160000) (c3 := 49367/10000) (c4 := 134127/20000) (c5 := 124669/20000) (c6 := 675987/160000) (c7 := 77387/40000) (c8 := 65249/160000)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert2_lo : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (34 / 25) (Gq (11 / 20) (-3 / 20) (23 / 40) (-1 / 10)) (Gq1 (11 / 20) (-3 / 20) (23 / 40) (-1 / 10)) x := by
  intro x hx
  rcases le_total x 1 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 97/250) (c1 := 337/125) (c2 := 16103/2000) (c3 := 6521/500) (c4 := 4793/400) (c5 := 12381/2000) (c6 := 13723/8000) (c7 := 941/4000) (c8 := 131/8000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 2 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 131/8000) (c1 := 107/4000) (c2 := 2047/8000) (c3 := 1969/1000) (c4 := 547/100) (c5 := 3631/500) (c6 := 10171/2000) (c7 := 967/500) (c8 := 177/500)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 hx.2) (c0 := 177/128000) (c1 := 1157/64000) (c2 := 14161/128000) (c3 := 877/2000) (c4 := 31417/25600) (c5 := 148681/64000) (c6 := 346219/128000) (c7 := 53839/32000) (c8 := 26119/64000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert2_hi : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG 2 (Gq (11 / 20) (-3 / 20) (23 / 40) (-1 / 10)) (Gq1 (11 / 20) (-3 / 20) (23 / 40) (-1 / 10)) x := by
  intro x hx
  rcases le_total x (1 / 2) with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 128/5) (c1 := 128) (c2 := 6316/25) (c3 := 6028/25) (c4 := 2738/25) (c5 := 1777/50) (c6 := 16343/400) (c7 := 6489/200) (c8 := 3391/400)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 1 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 3391/400) (c1 := 20639/200) (c2 := 214443/400) (c3 := 152729/100) (c4 := 261577/100) (c5 := 69328/25) (c6 := 44641/25) (c7 := 3204/5) (c8 := 492/5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · rcases le_total x 2 with h2 | h2
      · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 h2) (c0 := 123/320) (c1 := 135/32) (c2 := 31411/1600) (c3 := 10109/200) (c4 := 7867/100) (c5 := 7571/100) (c6 := 17631/400) (c7 := 287/20) (c8 := 41/20)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
      · exact (bern8 (sub_nonneg.2 h2) (sub_nonneg.2 hx.2) (c0 := 41/5120) (c1 := 41/512) (c2 := 9021/25600) (c3 := 19/20) (c4 := 47737/25600) (c5 := 7153/2560) (c6 := 74191/25600) (c7 := 2199/1280) (c8 := 1047/2560)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert3_lo : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (51 / 50) (Gq (3 / 10) (-3 / 50) (31 / 50) (-3 / 25)) (Gq1 (3 / 10) (-3 / 50) (31 / 50) (-3 / 25)) x := by
  intro x hx
  rcases le_total x 1 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 143/500) (c1 := 2707/1250) (c2 := 4349/625) (c3 := 7397/625) (c4 := 28001/2500) (c5 := 748/125) (c6 := 4491/2500) (c7 := 184/625) (c8 := 59/2500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 2 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 59/2500) (c1 := 52/625) (c2 := 159/500) (c3 := 177/125) (c4 := 7861/2500) (c5 := 2037/625) (c6 := 1017/625) (c7 := 653/1250) (c8 := 383/2500)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 hx.2) (c0 := 383/640000) (c1 := 329/32000) (c2 := 3621/40000) (c3 := 15657/32000) (c4 := 524003/320000) (c5 := 530799/160000) (c6 := 310353/80000) (c7 := 375223/160000) (c8 := 345443/640000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert3_hi : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (34 / 25) (Gq (3 / 10) (-3 / 50) (31 / 50) (-3 / 25)) (Gq1 (3 / 10) (-3 / 50) (31 / 50) (-3 / 25)) x := by
  intro x hx
  rcases le_total x 2 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 3/16000) (c1 := 9/40000) (c2 := 511/160000) (c3 := 453/80000) (c4 := 2269/160000) (c5 := 849/10000) (c6 := 12497/160000) (c7 := 1873/80000) (c8 := 661/160000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 hx.2) (c0 := 661/160000) (c1 := 683/16000) (c2 := 6817/32000) (c3 := 29461/40000) (c4 := 307689/160000) (c5 := 280079/80000) (c6 := 629291/160000) (c7 := 5861/2500) (c8 := 42953/80000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert4_lo : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (7 / 10) (Gq (1 / 25) 0 (17 / 25) (-7 / 50)) (Gq1 (1 / 25) 0 (17 / 25) (-7 / 50)) x := by
  intro x hx
  rcases le_total x 1 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 41/125) (c1 := 328/125) (c2 := 10763/1250) (c3 := 9084/625) (c4 := 16677/1250) (c5 := 4231/625) (c6 := 2381/1250) (c7 := 38/125) (c8 := 69/2500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 2 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 69/2500) (c1 := 86/625) (c2 := 37/50) (c3 := 1823/625) (c4 := 7157/1250) (c5 := 3376/625) (c6 := 2947/1250) (c7 := 14/25) (c8 := 91/625)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 hx.2) (c0 := 91/160000) (c1 := 371/40000) (c2 := 7063/80000) (c3 := 10547/20000) (c4 := 37787/20000) (c5 := 158651/40000) (c6 := 375421/80000) (c7 := 28151/10000) (c8 := 100389/160000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert4_hi : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (51 / 50) (Gq (1 / 25) 0 (17 / 25) (-7 / 50)) (Gq1 (1 / 25) 0 (17 / 25) (-7 / 50)) x := by
  intro x hx
  rcases le_total x 1 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 13/625) (c1 := 104/625) (c2 := 827/1250) (c3 := 668/625) (c4 := 917/1250) (c5 := 519/625) (c6 := 1629/1250) (c7 := 542/625) (c8 := 97/500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 2 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 97/500) (c1 := 1398/625) (c2 := 13613/1250) (c3 := 18047/625) (c4 := 56357/1250) (c5 := 5264/125) (c6 := 28851/1250) (c7 := 4414/625) (c8 := 127/125)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 hx.2) (c0 := 127/32000) (c1 := 1603/40000) (c2 := 16167/80000) (c3 := 14963/20000) (c4 := 42527/20000) (c5 := 163787/40000) (c6 := 75337/16000) (c7 := 27999/10000) (c8 := 99557/160000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert5_lo : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (29 / 100) (Gq (-2 / 5) (3 / 20) (3 / 4) (-7 / 40)) (Gq1 (-2 / 5) (3 / 20) (3 / 4) (-7 / 40)) x := by
  intro x hx
  rcases le_total x 1 with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 297/500) (c1 := 4839/1000) (c2 := 31467/2000) (c3 := 25963/1000) (c4 := 927/40) (c5 := 5637/500) (c6 := 5753/2000) (c7 := 717/2000) (c8 := 199/8000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 2 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 199/8000) (c1 := 79/2000) (c2 := 1287/2000) (c3 := 2137/500) (c4 := 2101/200) (c5 := 12533/1000) (c6 := 16519/2000) (c7 := 3371/1000) (c8 := 377/500)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 hx.2) (c0 := 377/128000) (c1 := 5677/128000) (c2 := 10183/32000) (c3 := 36023/25600) (c4 := 12853/3200) (c5 := 921907/128000) (c6 := 121419/16000) (c7 := 525997/128000) (c8 := 20639/25600)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert5_hi : ∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ qG (7 / 10) (Gq (-2 / 5) (3 / 20) (3 / 4) (-7 / 40)) (Gq1 (-2 / 5) (3 / 20) (3 / 4) (-7 / 40)) x := by
  intro x hx
  rcases le_total x (1 / 2) with h0 | h0
  · exact (bern8 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 128/25) (c1 := 1696/25) (c2 := 7352/25) (c3 := 15368/25) (c4 := 17591/25) (c5 := 11459/25) (c6 := 4212/25) (c7 := 1357/40) (c8 := 5591/1600)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · rcases le_total x 1 with h1 | h1
    · exact (bern8 (sub_nonneg.2 h0) (sub_nonneg.2 h1) (c0 := 5591/1600) (c1 := 4397/200) (c2 := 849/10) (c3 := 13959/50) (c4 := 32177/50) (c5 := 22518/25) (c6 := 18096/25) (c7 := 7688/25) (c8 := 268/5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
    · rcases le_total x 2 with h2 | h2
      · exact (bern8 (sub_nonneg.2 h1) (sub_nonneg.2 h2) (c0 := 67/320) (c1 := 1049/400) (c2 := 681/50) (c3 := 7587/200) (c4 := 24661/400) (c5 := 5997/100) (c6 := 1389/40) (c7 := 1153/100) (c8 := 91/50)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
      · exact (bern8 (sub_nonneg.2 h2) (sub_nonneg.2 hx.2) (c0 := 91/12800) (c1 := 1031/12800) (c2 := 177/400) (c3 := 20697/12800) (c4 := 26731/6400) (c5 := 92121/12800) (c6 := 5991/800) (c7 := 51751/12800) (c8 := 2027/2560)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert6_lo : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ qG 0 (Gq (-8 / 5) (8 / 5) 0 0) (Gq1 (-8 / 5) (8 / 5) 0 0) x := by
  intro x hx
  exact (bern4 (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2) (c0 := 1) (c1 := 4) (c2 := 36/25) (c3 := 0) (c4 := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

theorem cert6_hi : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ qG (29 / 100) (Gq (-8 / 5) (8 / 5) 0 0) (Gq1 (-8 / 5) (8 / 5) 0 0) x := by
  intro x hx
  rcases le_total x (1 / 2) with h0 | h0
  · exact (bern4 (sub_nonneg.2 hx.1) (sub_nonneg.2 h0) (c0 := 492/125) (c1 := 2896/125) (c2 := 3456/125) (c3 := 1472/125) (c4 := 9/5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)
  · exact (bern4 (sub_nonneg.2 h0) (sub_nonneg.2 hx.2) (c0 := 9/5) (c1 := 328/125) (c2 := 24/125) (c3 := 464/125) (c4 := 348/125)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by unfold qG Gq Gq1; ring)

/-! ### 組立て -/

/-- [a₀, a₁] の a についての結論（補題・中） -/
theorem of_cert {b c d e a0 a1 X : ℝ} (ha01 : a0 < a1) (hX : 1 ≤ X) (GX : Gq b c d e X ≤ X ^ 2 - 1)
    (c0 : ∀ x ∈ Icc (0 : ℝ) X, 0 ≤ qG a0 (Gq b c d e) (Gq1 b c d e) x) (c1 : ∀ x ∈ Icc (0 : ℝ) X, 0 ≤ qG a1 (Gq b c d e) (Gq1 b c d e) x)
    (s0 : 0 < 1 + a0 * (b - 1)) (s1 : 0 < 1 + a1 * (b - 1)) {K E a : ℝ} (hK : 0 < K) (ha : 2 * K * a = 1) (h0 : a0 ≤ a) (h1 : a ≤ a1)
    (hE : E ≤ 1 / 2) {v w : ℝ → ℝ} (hs : IsSol (pE K E) v w) (hi : Integrable fun x => v x * v x) : ∀ x, v x = 0 := by
  have q0 : 0 < qG a (Gq b c d e) (Gq1 b c d e) 0 := by
    have e1 : qG a (Gq b c d e) (Gq1 b c d e) 0 = 1 + a * (b - 1) := by unfold qG Gq Gq1; ring
    rw [e1]
    rcases le_total 0 (b - 1) with h | h
    · linarith [mul_le_mul_of_nonneg_right h0 h]
    · linarith [mul_le_mul_of_nonpos_right h1 h]
  have cq : Continuous (qG a (Gq b c d e) (Gq1 b c d e)) := by
    unfold qG Gq Gq1
    fun_prop
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.1 (cq.continuousAt.eventually (lt_mem_nhds q0))
  refine no_low_level hK ha hE hs hi hX (r := min r X) (lt_min hr (by linarith)) (min_le_right _ _) (Gq_deriv b c d e)
    (by unfold Gq; simp) GX (fun x hx => q_between h0 h1 ha01 (c0 x hx) (c1 x hx)) fun x hx => hr1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
  exact hx.2.trans_le (min_le_left _ _)

/-- E ≤ ½ の L² の解は 0 だけ（定理・重） -/
theorem no_low {K E : ℝ} (hK : 0 < K) (hE : E ≤ 1 / 2) {v w : ℝ → ℝ} (hs : IsSol (pE K E) v w)
    (hi : Integrable fun x => v x * v x) : ∀ x, v x = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, 2 * K * a = 1 := ⟨1 / (2 * K), mul_one_div_cancel (by positivity)⟩
  have a0 : 0 < a := by
    by_contra hn
    have : 2 * K * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hn)
    linarith
  rcases le_total 8 a with h8 | h8
  · have q : ∀ x, qG a (fun x => 2 * x) (fun _ => 2) x = (x ^ 2 - 3) ^ 2 + (a - 8) := fun x => by unfold qG; ring
    refine no_low_level hK ha hE hs hi (X := 4) (r := 1) (by norm_num) one_pos (by norm_num) (G := fun x => 2 * x) (G1 := fun _ => 2)
      (fun x => ((hasDerivAt_id' x).const_mul 2).congr_deriv (by norm_num)) (by norm_num) (by norm_num) (fun x _ => ?_) fun x hx => ?_
    · rw [q]
      exact add_nonneg (sq_nonneg _) (by linarith)
    · rw [q]
      have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      nlinarith
  rcases le_total 2 a with h0 | h0
  · exact of_cert (by norm_num) (by norm_num) (by unfold Gq; norm_num) cert1_lo cert1_hi (by norm_num) (by norm_num) hK ha h0 h8 hE hs hi
  rcases le_total (34 / 25) a with h1 | h1
  · exact of_cert (by norm_num) (by norm_num) (by unfold Gq; norm_num) cert2_lo cert2_hi (by norm_num) (by norm_num) hK ha h1 h0 hE hs hi
  rcases le_total (51 / 50) a with h2 | h2
  · exact of_cert (by norm_num) (by norm_num) (by unfold Gq; norm_num) cert3_lo cert3_hi (by norm_num) (by norm_num) hK ha h2 h1 hE hs hi
  rcases le_total (7 / 10) a with h3 | h3
  · exact of_cert (by norm_num) (by norm_num) (by unfold Gq; norm_num) cert4_lo cert4_hi (by norm_num) (by norm_num) hK ha h3 h2 hE hs hi
  rcases le_total (29 / 100) a with h4 | h4
  · exact of_cert (by norm_num) (by norm_num) (by unfold Gq; norm_num) cert5_lo cert5_hi (by norm_num) (by norm_num) hK ha h4 h3 hE hs hi
  exact of_cert (by norm_num) (by norm_num) (by unfold Gq; norm_num) cert6_lo cert6_hi (by norm_num) (by norm_num) hK ha a0.le h4 hE hs hi

/-- XII.8（定理・重）：どの K > 0 でも、H_K = p²/(4K) + K(1 − f²)² の、実数値で 2 回微分可能な L² の固有関数（0 でない解、偶関数でなくてもよい）の固有値は ½ より大きい。
    遠方での減衰は L² であることだけを仮定する -/
theorem ground_level {K E : ℝ} (hK : 0 < K) {ψ ψ1 ψ2 : ℝ → ℝ} (h1 : ∀ f, HasDerivAt ψ (ψ1 f) f) (h2 : ∀ f, HasDerivAt ψ1 (ψ2 f) f)
    (hL : Memℒp ψ 2 (volume : Measure ℝ)) (hne : ∃ f, ψ f ≠ 0)
    (he : ∀ f, -(ψ2 f) / (4 * K) + K * (1 - f ^ 2) ^ 2 * ψ f = E * ψ f) : 1 / 2 < E := by
  by_contra hn
  obtain ⟨f, hf⟩ := hne
  refine hf (no_low hK (not_lt.1 hn) (v := ψ) (w := ψ1) (fun x => ⟨h1 x, (h2 x).congr_deriv ?_⟩) ?_ f)
  · have h := he x
    have h3 : -(ψ2 x) / (4 * K) * (4 * K) = -(ψ2 x) := div_mul_cancel₀ _ (by positivity)
    unfold pE
    linear_combination (-(4 * K)) * h + h3
  · refine hL.integrable_sq.congr (Eventually.of_forall fun x => ?_)
    exact sq (ψ x)

/-- XII.8（定理・重）：複素数値の固有関数でも、固有値 E は ½ より大きい（実部と虚部に分ける） -/
theorem ground_level_complex {K E : ℝ} (hK : 0 < K) {ψ ψ1 ψ2 : ℝ → ℂ} (h1 : ∀ f, HasDerivAt ψ (ψ1 f) f) (h2 : ∀ f, HasDerivAt ψ1 (ψ2 f) f)
    (hL : Memℒp ψ 2 (volume : Measure ℝ)) (hne : ∃ f, ψ f ≠ 0)
    (he : ∀ f, -(ψ2 f) / ((4 * K : ℝ) : ℂ) + ((K * (1 - f ^ 2) ^ 2 : ℝ) : ℂ) * ψ f = (E : ℂ) * ψ f) : 1 / 2 < E := by
  have dr : ∀ {g : ℝ → ℂ} {d : ℂ} {x : ℝ}, HasDerivAt g d x → HasDerivAt (fun t => (g t).re) d.re x := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have di : ∀ {g : ℝ → ℂ} {d : ℂ} {x : ℝ}, HasDerivAt g d x → HasDerivAt (fun t => (g t).im) d.im x := fun h =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  obtain ⟨f, hf⟩ := hne
  by_cases hr : (ψ f).re = 0
  · refine ground_level hK (fun x => di (h1 x)) (fun x => di (h2 x)) hL.im ⟨f, fun hi => hf (Complex.ext hr hi)⟩ fun x => ?_
    have := congrArg Complex.im (he x)
    rw [Complex.add_im, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.neg_im] at this
    exact this
  · refine ground_level hK (fun x => dr (h1 x)) (fun x => dr (h2 x)) hL.re ⟨f, hr⟩ fun x => ?_
    have := congrArg Complex.re (he x)
    rw [Complex.add_re, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.neg_re] at this
    exact this

/-- 仮定をみたす例：n = 1 の一致する準位 -/
theorem ground_level_nonempty : hyp% ground_level := by
  obtain ⟨K, hK, -, ψ, ψ1, ψ2, h1, h2, -, hp, -, hL, he⟩ := CFT.FiniteCoupling.finite_coupling_coincidence 1 le_rfl
  exact ⟨K, _, hK, ψ, ψ1, ψ2, h1, h2, hL, ⟨0, (hp 0).ne'⟩, he, trivial⟩

/-- 仮定をみたす例：n = 1 の一致する準位を複素数値とみたもの -/
theorem ground_level_complex_nonempty : hyp% ground_level_complex := by
  obtain ⟨K, hK, -, ψ, ψ1, ψ2, h1, h2, -, hp, -, hL, he⟩ := CFT.FiniteCoupling.finite_coupling_coincidence 1 le_rfl
  refine ⟨K, ((1 : ℕ) : ℝ) + 1 / 2, hK, fun f => (ψ f : ℂ), fun f => (ψ1 f : ℂ), fun f => (ψ2 f : ℂ), fun f => (h1 f).ofReal_comp,
    fun f => (h2 f).ofReal_comp, hL.ofReal, ⟨0, Complex.ofReal_ne_zero.2 (hp 0).ne'⟩, fun f => ?_, trivial⟩
  rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, he f]

/-- 見出し XII.8 の n = 0 の部分（組立て定理・重）：
    (1) n = 0：どの結合定数 g > 0 でも、K = 3π²/g² のハミルトニアン（ħ = 1）の L² の固有値（固有関数は実数値で 2 回微分可能）は 0 + ½ と一致しない（いつも大きい）
    (2) n ≥ 1：一致する結合定数がある（`finite_coupling_coincidence`）。
    したがって、n + ½ が H_K のある K > 0 での L² の固有値になるのは、n ≥ 1 のとき、かつそのときに限る -/
theorem xii8_ground :
    (∀ g : ℝ, 0 < g → ∀ (E : ℝ) (ψ ψ1 ψ2 : ℝ → ℝ), (∀ f, HasDerivAt ψ (ψ1 f) f) → (∀ f, HasDerivAt ψ1 (ψ2 f) f) →
      Memℒp ψ 2 (volume : Measure ℝ) → (∃ f, ψ f ≠ 0) →
      (∀ f, -(ψ2 f) / (4 * (3 * Real.pi ^ 2 / g ^ 2)) + 3 * Real.pi ^ 2 / g ^ 2 * (1 - f ^ 2) ^ 2 * ψ f = E * ψ f) →
      1 / 2 < E ∧ E ≠ ((0 : ℕ) : ℝ) + 1 / 2) ∧
    ∀ n : ℕ, (∃ K : ℝ, 0 < K ∧ ∃ ψ ψ1 ψ2 : ℝ → ℝ, (∀ f, HasDerivAt ψ (ψ1 f) f) ∧ (∀ f, HasDerivAt ψ1 (ψ2 f) f) ∧
      Memℒp ψ 2 (volume : Measure ℝ) ∧ (∃ f, ψ f ≠ 0) ∧
      ∀ f, -(ψ2 f) / (4 * K) + K * (1 - f ^ 2) ^ 2 * ψ f = ((n : ℝ) + 1 / 2) * ψ f) ↔ 1 ≤ n := by
  refine ⟨fun g hg E ψ ψ1 ψ2 h1 h2 hL hne he => ?_, fun n => ⟨?_, fun hn => ?_⟩⟩
  · have hπ := Real.pi_pos
    have h := ground_level (K := 3 * Real.pi ^ 2 / g ^ 2) (by positivity) h1 h2 hL hne he
    refine ⟨h, fun e => ?_⟩
    rw [e, Nat.cast_zero, zero_add] at h
    exact lt_irrefl _ h
  · rintro ⟨K, hK, ψ, ψ1, ψ2, h1, h2, hL, hne, he⟩
    have h := ground_level hK h1 h2 hL hne he
    have h3 : (0 : ℝ) < n := by linarith
    exact Nat.cast_pos.1 h3
  · obtain ⟨K, hK, -, ψ, ψ1, ψ2, h1, h2, -, hp, -, hL, he⟩ := CFT.FiniteCoupling.finite_coupling_coincidence n hn
    exact ⟨K, hK, ψ, ψ1, ψ2, h1, h2, hL, ⟨0, (hp 0).ne'⟩, he⟩

/-- 仮定をみたす例：g は n = 1 の一致する結合定数 -/
theorem xii8_ground_nonempty : hyp% xii8_ground := by
  obtain ⟨g, hg, -, -, -, ψ, ψ1, ψ2, h1, h2, -, hp, -, hL, he⟩ := CFT.FiniteCoupling.xii8_headline.2.2 1 le_rfl
  exact ⟨⟨g, hg, _, ψ, ψ1, ψ2, h1, h2, hL, ⟨0, (hp 0).ne'⟩, he, trivial⟩, ⟨0, trivial⟩⟩

end CFT.GroundLevel
