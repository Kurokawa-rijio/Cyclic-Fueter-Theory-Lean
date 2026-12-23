/-
  ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の無限列としての
  列挙の骨格

  正則成分（両端が特異点で内部が正則な区間）が整数で番号付けられ、
  成分と成分のあいだの隙間に正則点がない列を考える。このような列に
  ついて、次の必要条件を示す。

  1. 各成分は長さちょうど `πℓ` の帽子の弧であり、両端の値は符号が
     反対な首の値である。隙間は首であり、その長さは非負である。
  2. 成分を一つ進むごとに首の符号は反転し、二つ進むと元に戻る。
     非負の番号については、符号は `(-1)` の冪で書ける。
  3. 成分の左端は狭義単調に並び、番号を進めると少なくとも成分の長さ
     ずつ進む。したがって左端は両方向に無限遠へ行き、有界な区間に
     入る成分は有限個しかない（局所有限性）。
  4. 列の有限個の首の長さは、有限列の再構成により実現可能である。

  あわせて、一方向に無限に続く首の長さの列に対しては、帽子の弧と首を
  交互に並べる位置の列が存在し、その位置は狭義単調で無限遠へ行くことを
  示す。

  含まないもの:任意の解の正則成分全体がこのような整数列に並ぶこと
  （列が直線全体を覆うこと）、および首の長さの両方向無限列から解その
  ものを構成すること。ここで示すのは、列として並んだ場合の必要条件と、
  一方向の列に対する位置の構成である。円の方程式そのものは仮定として
  置く。
-/
import CFT.Spherical.DumbbellC1SequenceReconstruction

open Real Set Filter Topology

namespace CFT.DumbbellC1Seq

/-! ### 両方向に無限に続く成分の列 -/

/-- 正則成分が整数で番号付けられた列:各成分は正則成分であり、次の
成分との隙間には正則点がない。列が直線全体を覆うことは含まない -/
def IsBiInfiniteComponentSequence (l : ℝ) (r rp : ℝ → ℝ)
    (p q : ℤ → ℝ) : Prop :=
  IsC1Solution l r rp
    ∧ ∀ n, IsRegularComponent rp (p n) (q n)
      ∧ q n ≤ p (n + 1)
      ∧ ∀ z ∈ Ioo (q n) (p (n + 1)), rp z = 0

/-- 列の各成分は長さちょうど `πℓ` で、両端の値は符号が反対であり、
左端の値は首の値である。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_component_length_flip {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (n : ℤ) :
    q n - p n = π * l ∧ r (q n) = -r (p n)
      ∧ (r (p n) = l ∨ r (p n) = -l) := by
  obtain ⟨-, hlen, hflip, hsign, -⟩ :=
    component_length_flip_cap hl hseq.1 (hseq.2 n).1
  exact ⟨hlen, hflip, hsign⟩

/-- 列の隙間（首）の長さは非負である。
仮定：列が両方向無限の成分列 -/
theorem biInfinite_neck_length_nonneg {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ}
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (n : ℤ) :
    0 ≤ p (n + 1) - q n :=
  sub_nonneg.mpr (hseq.2 n).2.1

/-- 成分を一つ進むごとに首の符号は反転する。隙間が首であり、その値は
左の成分の右端の値と右の成分の左端の値に等しいことによる。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_sign_flip_succ {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (n : ℤ) :
    r (p (n + 1)) = -r (p n) := by
  obtain ⟨-, -, -, -, -, -, hflip, -⟩ :=
    gap_neck_between_components hl hseq.1 (hseq.2 n).1
      (hseq.2 (n + 1)).1 (hseq.2 n).2.1 (hseq.2 n).2.2
  exact hflip

/-- 成分を二つ進むと首の符号は元に戻る。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_sign_period_two {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (n : ℤ) :
    r (p (n + 2)) = r (p n) := by
  have e : n + 2 = (n + 1) + 1 := by ring
  rw [e, biInfinite_sign_flip_succ hl hseq (n + 1),
    biInfinite_sign_flip_succ hl hseq n, neg_neg]

/-- 非負の番号については、首の符号は `(-1)` の冪で書ける。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_sign_eq_pow_mul {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) :
    ∀ k : ℕ, r (p (k : ℤ)) = (-1) ^ k * r (p 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by
      push_cast
      ring
    rw [e, biInfinite_sign_flip_succ hl hseq (k : ℤ), ih, pow_succ]
    ring

/-! ### 位置の単調性と局所有限性 -/

/-- 成分の左端は次の成分の左端より左にある。
仮定：列が両方向無限の成分列 -/
theorem biInfinite_p_lt_succ {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ}
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (n : ℤ) :
    p n < p (n + 1) :=
  lt_of_lt_of_le (hseq.2 n).1.1 (hseq.2 n).2.1

/-- 成分の左端は番号について狭義単調である。
仮定：列が両方向無限の成分列 -/
theorem biInfinite_p_strictMono {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ}
    (hseq : IsBiInfiniteComponentSequence l r rp p q) :
    StrictMono p :=
  strictMono_int_of_lt_succ fun n => biInfinite_p_lt_succ hseq n

/-- 番号を `k` 進めると、左端は少なくとも `k` 個の帽子の弧の長さだけ
進む。首の長さが非負であることによる。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_spacing {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) :
    ∀ (n : ℤ) (k : ℕ), p n + (k : ℝ) * (π * l) ≤ p (n + (k : ℤ)) := by
  intro n k
  induction k with
  | zero => simp
  | succ k ih =>
    have hgap := (hseq.2 (n + (k : ℤ))).2.1
    have hlen := (biInfinite_component_length_flip hl hseq (n + (k : ℤ))).1
    have e1 : n + ((k + 1 : ℕ) : ℤ) = (n + (k : ℤ)) + 1 := by
      push_cast
      ring
    have e2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      push_cast
      ring
    have hexp : ((k : ℝ) + 1) * (π * l) = (k : ℝ) * (π * l) + π * l := by
      ring
    rw [e1, e2, hexp]
    linarith

/-- 成分の左端は番号を進めると無限遠へ行く。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_tendsto_p_atTop {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) :
    Tendsto p atTop atTop := by
  have hπl : 0 < π * l := mul_pos Real.pi_pos hl
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - p 0) / (π * l))
  have hk' : b < p 0 + (k : ℝ) * (π * l) := by
    have h := (div_lt_iff₀ hπl).mp hk
    linarith
  refine ⟨(k : ℤ), fun a ha => ?_⟩
  have hmono : p (k : ℤ) ≤ p a :=
    (biInfinite_p_strictMono hseq).monotone ha
  have hsp := biInfinite_spacing hl hseq 0 k
  rw [zero_add] at hsp
  linarith

/-- 成分の左端は番号を戻すと負の無限遠へ行く。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_tendsto_p_atBot {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) :
    Tendsto p atBot atBot := by
  have hπl : 0 < π * l := mul_pos Real.pi_pos hl
  rw [tendsto_atBot_atBot]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt ((p 0 - b) / (π * l))
  have hk' : p 0 - (k : ℝ) * (π * l) < b := by
    have h := (div_lt_iff₀ hπl).mp hk
    linarith
  refine ⟨-(k : ℤ), fun a ha => ?_⟩
  have hmono : p a ≤ p (-(k : ℤ)) :=
    (biInfinite_p_strictMono hseq).monotone ha
  have hsp := biInfinite_spacing hl hseq (-(k : ℤ)) k
  have e : -(k : ℤ) + (k : ℤ) = 0 := by ring
  rw [e] at hsp
  linarith

/-- 有界な区間に左端が入る成分は有限個しかない。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_finite_components_in_Icc {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (a b : ℝ) :
    {n : ℤ | p n ∈ Icc a b}.Finite := by
  obtain ⟨i, hi⟩ :=
    tendsto_atTop_atTop.mp (biInfinite_tendsto_p_atTop hl hseq) (b + 1)
  obtain ⟨j, hj⟩ :=
    tendsto_atBot_atBot.mp (biInfinite_tendsto_p_atBot hl hseq) (a - 1)
  refine (Set.finite_Icc (j + 1) (i - 1)).subset fun n hn => ⟨?_, ?_⟩
  · have hn' : a ≤ p n ∧ p n ≤ b := hn
    apply le_of_not_gt
    intro hgt
    have hnj : n ≤ j := by omega
    have hle := hj n hnj
    linarith [hn'.1]
  · have hn' : a ≤ p n ∧ p n ≤ b := hn
    apply le_of_not_gt
    intro hgt
    have hni : i ≤ n := by omega
    have hle := hi n hni
    linarith [hn'.2]

/-! ### 有限部分列の実現可能性 -/

/-- 列の最初の有限個の首の長さは、有限列の再構成により実現可能である。
仮定：`0 < ℓ`、列が両方向無限の成分列 -/
theorem biInfinite_finite_neck_list_realizable {r rp : ℝ → ℝ} {l : ℝ}
    {p q : ℤ → ℝ} (hl : 0 < l)
    (hseq : IsBiInfiniteComponentSequence l r rp p q) (N : ℕ) :
    ∃ r' rp' : ℝ → ℝ,
      IsSolutionWithNecks l
        ((List.range N).map fun k => p ((k : ℤ) + 1) - q (k : ℤ)) r' rp' := by
  apply (exists_isSolutionWithNecks_iff hl _).mpr
  intro L hL
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hL
  exact biInfinite_neck_length_nonneg hseq (k : ℤ)

/-! ### 一方向に無限に続く首の列に対する位置の構成 -/

/-- 一方向に無限に続く首の長さの列に対して、帽子の弧と首を交互に並べる
位置の列が存在する。位置は狭義単調であり、番号に比例して進む。
仮定：`0 < ℓ`、首の長さがすべて非負 -/
theorem exists_positions_of_neck_sequence {l : ℝ} (hl : 0 < l)
    {Ls : ℕ → ℝ} (hLs : ∀ n, 0 ≤ Ls n) :
    ∃ p : ℕ → ℝ, p 0 = 0
      ∧ (∀ n, p (n + 1) - p n = π * l + Ls n)
      ∧ StrictMono p
      ∧ ∀ n : ℕ, (n : ℝ) * (π * l) ≤ p n := by
  have hπl : 0 < π * l := mul_pos Real.pi_pos hl
  have hinc : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (π * l + Ls k))
      - (∑ k ∈ Finset.range n, (π * l + Ls k)) = π * l + Ls n := by
    intro n
    rw [Finset.sum_range_succ]
    ring
  have hbound : ∀ n : ℕ, (n : ℝ) * (π * l)
      ≤ ∑ k ∈ Finset.range n, (π * l + Ls k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        push_cast
        ring
      have hexp : ((n : ℝ) + 1) * (π * l) = (n : ℝ) * (π * l) + π * l := by
        ring
      rw [e, hexp]
      have hstep := hinc n
      have hnn := hLs n
      linarith
  refine ⟨fun n => ∑ k ∈ Finset.range n, (π * l + Ls k), by simp,
    hinc, ?_, hbound⟩
  apply strictMono_nat_of_lt_succ
  intro n
  show (∑ k ∈ Finset.range n, (π * l + Ls k))
    < ∑ k ∈ Finset.range (n + 1), (π * l + Ls k)
  have hstep := hinc n
  have hnn := hLs n
  linarith

/-! ### 組立て -/

/-- 組立て：両方向無限の成分列における成分の長さと符号の反転、首の
長さの非負性、左端の狭義単調性と両方向への発散、局所有限性、有限
部分列の実現可能性、および一方向の首の列に対する位置の構成 -/
theorem dumbbell_c1_infinite_sequence_assembly :
    (∀ (l : ℝ) (r rp : ℝ → ℝ) (p q : ℤ → ℝ), 0 < l
        → IsBiInfiniteComponentSequence l r rp p q
        → StrictMono p
          ∧ Tendsto p atTop atTop
          ∧ Tendsto p atBot atBot
          ∧ (∀ a b : ℝ, {n : ℤ | p n ∈ Icc a b}.Finite)
          ∧ (∀ n, r (p (n + 1)) = -r (p n))
          ∧ (∀ n, 0 ≤ p (n + 1) - q n)
          ∧ ∀ N : ℕ, ∃ r' rp' : ℝ → ℝ,
              IsSolutionWithNecks l
                ((List.range N).map fun k => p ((k : ℤ) + 1) - q (k : ℤ))
                r' rp')
      ∧ (∀ (l : ℝ) (Ls : ℕ → ℝ), 0 < l → (∀ n, 0 ≤ Ls n)
          → ∃ p : ℕ → ℝ, p 0 = 0
              ∧ (∀ n, p (n + 1) - p n = π * l + Ls n)
              ∧ StrictMono p
              ∧ ∀ n : ℕ, (n : ℝ) * (π * l) ≤ p n) :=
  ⟨fun l r rp p q hl hseq =>
      ⟨biInfinite_p_strictMono hseq,
        biInfinite_tendsto_p_atTop hl hseq,
        biInfinite_tendsto_p_atBot hl hseq,
        fun a b => biInfinite_finite_components_in_Icc hl hseq a b,
        fun n => biInfinite_sign_flip_succ hl hseq n,
        fun n => biInfinite_neck_length_nonneg hseq n,
        fun N => biInfinite_finite_neck_list_realizable hl hseq N⟩,
    fun l Ls hl hLs => exists_positions_of_neck_sequence hl hLs⟩

end CFT.DumbbellC1Seq
