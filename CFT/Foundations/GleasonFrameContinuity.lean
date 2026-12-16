/-
  3次元実枠関数の連続性への段。

  枠関数とは、単位球面上の関数 f であって、任意の正規直交基底
  {x, y, z} に対して f(x) + f(y) + f(z) = W（重み）となるものである。
  非負な枠関数が連続であることの証明は、次の部品からなる。

  (i)   振動の伝播：開集合 U 上で振動が a 以下なら、U の点に直交する
        点の近傍で振動は 2a 以下になる。代数的な核は、共通の第3方向を
        持つ2つの枠の対和の一致である。
  (ii)  極回転 u（北極のまわりの π/2 回転）による g(x) = f(x) + f(ux)。
        g は重み 2W の枠関数で、赤道上では定数 W − f(北極) になる。
  (iii) 緯度円に接する大円（EW 大円）に沿った1段の評価
        g(r) ≤ g(s) + 2η（ただし η は f(北極) の上界）。
        2段で g(x) ≤ g(z) + 4η となり、下界 β と合わせて
        振動 5η の開集合が得られる。
  (iv)  伝播を2回使って振動 20η、f ≤ g と g(北極) ≤ 2η から
        北極近傍で f の振動 22η、もう一度伝播して全体で 88η。
        η = ε/88 と取れば連続性が出る。

  ここでは (i)–(iv) の代数的な核と、外積による枠の補完、極回転の
  幾何、EW 大円の軌跡の方程式を形式化する。残るのは幾何的な存在の段
  （振動の小さい開集合の存在と、伝播における近傍と補助点の存在）と、
  連続な枠関数が2次形式であることの段である。後者はここでは使わない。
-/
import Mathlib

namespace CFT.GleasonFrame

/-- 3次元実ベクトル。 -/
abbrev Vec := Fin 3 → ℝ

/-- 内積。 -/
def dot (u v : Vec) : ℝ := ∑ i, u i * v i

/-- 外積。 -/
def cross (u v : Vec) : Vec :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- 単位ベクトル。 -/
def IsUnit (u : Vec) : Prop := dot u u = 1

/-- 直交。 -/
def Orth (u v : Vec) : Prop := dot u v = 0

/-- 重み W の枠関数：正規直交基底上で値の和が W。 -/
def IsFrameFunction (f : Vec → ℝ) (W : ℝ) : Prop :=
  ∀ x y z : Vec, IsUnit x → IsUnit y → IsUnit z →
    Orth x y → Orth x z → Orth y z → f x + f y + f z = W

theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot_neg_left (u v : Vec) : dot (-u) v = -dot u v := by
  simp [dot, Finset.sum_neg_distrib]

theorem dot_neg_self (u : Vec) : dot (-u) (-u) = dot u u := by
  simp [dot]

theorem cross_orth_left (u v : Vec) : Orth u (cross u v) := by
  simp [Orth, dot, cross, Fin.sum_univ_three]
  ring

theorem cross_orth_right (u v : Vec) : Orth v (cross u v) := by
  simp [Orth, dot, cross, Fin.sum_univ_three]
  ring

/-- Lagrange 恒等式：|u × v|² = |u|²|v|² − (u·v)²。 -/
theorem cross_dot_self (u v : Vec) :
    dot (cross u v) (cross u v) = dot u u * dot v v - (dot u v) ^ 2 := by
  simp [dot, cross, Fin.sum_univ_three]
  ring

theorem cross_unit_of_orth_unit {u v : Vec} (hu : IsUnit u) (hv : IsUnit v)
    (huv : Orth u v) : IsUnit (cross u v) := by
  unfold IsUnit Orth at *
  rw [cross_dot_self, hu, hv, huv]
  norm_num

/-- 直交する単位ベクトルの対は外積で枠に補完できる。 -/
theorem frame_completion_cross {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) {x y : Vec}
    (hx : IsUnit x) (hy : IsUnit y) (hxy : Orth x y) :
    f x + f y + f (cross x y) = W := by
  apply hf x y (cross x y) hx hy (cross_unit_of_orth_unit hx hy hxy) hxy
  · exact cross_orth_left x y
  · exact cross_orth_right x y

/-- 対蹠対称性：補完する枠があれば f(−x) = f(x)。 -/
theorem antipodal_of_completion {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) {x y z : Vec}
    (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z)
    (hxy : Orth x y) (hxz : Orth x z) (hyz : Orth y z) :
    f (-x) = f x := by
  have h1 := hf x y z hx hy hz hxy hxz hyz
  have h2 := hf (-x) y z
    (by unfold IsUnit at *; rw [dot_neg_self]; exact hx) hy hz
    (by unfold Orth at *; rw [dot_neg_left, hxy]; norm_num)
    (by unfold Orth at *; rw [dot_neg_left, hxz]; norm_num) hyz
  linarith

/-- 非負な枠関数では直交対の和は重み以下。 -/
theorem pair_sum_le {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    (hnn : ∀ u, 0 ≤ f u) {x y z : Vec}
    (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z)
    (hxy : Orth x y) (hxz : Orth x z) (hyz : Orth y z) :
    f x + f y ≤ W := by
  have h := hf x y z hx hy hz hxy hxz hyz
  have := hnn z
  linarith

/-- 共通の第3方向を持つ2つの枠では対和が一致する。
    振動伝播の代数的な核。 -/
theorem pair_sum_eq_shared_third {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) {r a q b n : Vec}
    (hr : IsUnit r) (ha : IsUnit a) (hq : IsUnit q) (hb : IsUnit b)
    (hn : IsUnit n)
    (hra : Orth r a) (hrn : Orth r n) (han : Orth a n)
    (hqb : Orth q b) (hqn : Orth q n) (hbn : Orth b n) :
    f r + f a = f q + f b := by
  have h1 := hf r a n hr ha hn hra hrn han
  have h2 := hf q b n hq hb hn hqb hqn hbn
  linarith

/-- 振動伝播の代数的な核：補助点が振動 a 以下の集合に入れば、
    対象点の差は 2a 以下。 -/
theorem osc_propagation_pair {f : Vec → ℝ} {a : ℝ} {r a₁ a₂ q₁ q₂ b₁ b₂ : Vec}
    (h₁ : f r + f a₁ = f q₁ + f b₁) (h₂ : f r + f a₂ = f q₂ + f b₂)
    (ha : |f a₁ - f a₂| ≤ a) (hb : |f b₁ - f b₂| ≤ a) :
    |f q₁ - f q₂| ≤ 2 * a := by
  have heq : f q₁ - f q₂ = (f a₁ - f a₂) - (f b₁ - f b₂) := by linarith
  rw [heq]
  calc |(f a₁ - f a₂) - (f b₁ - f b₂)|
      ≤ |f a₁ - f a₂| + |f b₁ - f b₂| := abs_sub _ _
    _ ≤ a + a := add_le_add ha hb
    _ = 2 * a := by ring

/-- 定数を引くと枠関数のまま重みが 3c 減る（下限を 0 に移す段）。 -/
theorem shift_frame {f : Vec → ℝ} {W c : ℝ} (hf : IsFrameFunction f W) :
    IsFrameFunction (fun u => f u - c) (W - 3 * c) := by
  intro x y z hx hy hz hxy hxz hyz
  have h := hf x y z hx hy hz hxy hxz hyz
  simp only
  linarith

theorem shift_nonneg {f : Vec → ℝ} {c : ℝ} (hc : ∀ u, c ≤ f u) :
    ∀ u, 0 ≤ f u - c := fun u => sub_nonneg.mpr (hc u)

/-- 北極のまわりの π/2 回転。 -/
def polarRot (u : Vec) : Vec := ![-u 1, u 0, u 2]

/-- 北極。 -/
def north : Vec := ![0, 0, 1]

theorem polarRot_dot (u v : Vec) : dot (polarRot u) (polarRot v) = dot u v := by
  simp [dot, polarRot, Fin.sum_univ_three]
  ring

theorem polarRot_unit {u : Vec} (hu : IsUnit u) : IsUnit (polarRot u) := by
  unfold IsUnit at *
  rw [polarRot_dot]
  exact hu

theorem polarRot_orth {u v : Vec} (h : Orth u v) :
    Orth (polarRot u) (polarRot v) := by
  unfold Orth at *
  rw [polarRot_dot]
  exact h

theorem north_unit : IsUnit north := by
  simp [IsUnit, dot, north, Fin.sum_univ_three]

/-- 赤道上の点 q に対して {q, uq, 北極} は正規直交枠。 -/
theorem equator_frame {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    {q : Vec} (hq : IsUnit q) (hq2 : q 2 = 0) :
    f q + f (polarRot q) + f north = W := by
  apply hf q (polarRot q) north hq (polarRot_unit hq) north_unit
  · simp [Orth, dot, polarRot, Fin.sum_univ_three, hq2]
    ring
  · simp [Orth, dot, north, Fin.sum_univ_three, hq2]
  · simp [Orth, dot, polarRot, north, Fin.sum_univ_three, hq2]

/-- g(x) = f(x) + f(ux) は重み 2W の枠関数。 -/
theorem polar_sum_frame {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W) :
    IsFrameFunction (fun u => f u + f (polarRot u)) (2 * W) := by
  intro x y z hx hy hz hxy hxz hyz
  have h1 := hf x y z hx hy hz hxy hxz hyz
  have h2 := hf (polarRot x) (polarRot y) (polarRot z)
    (polarRot_unit hx) (polarRot_unit hy) (polarRot_unit hz)
    (polarRot_orth hxy) (polarRot_orth hxz) (polarRot_orth hyz)
  simp only
  linarith

theorem polar_sum_nonneg {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u) :
    ∀ u, 0 ≤ f u + f (polarRot u) :=
  fun u => add_nonneg (hnn u) (hnn _)

theorem polar_sum_ge {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u) (u : Vec) :
    f u ≤ f u + f (polarRot u) :=
  le_add_of_nonneg_right (hnn _)

/-- g は赤道上で定数 W − f(北極)。 -/
theorem polar_sum_equator {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    {q : Vec} (hq : IsUnit q) (hq2 : q 2 = 0) :
    f q + f (polarRot q) = W - f north := by
  have h := equator_frame hf hq hq2
  linarith

/-- EW 大円が赤道と直交して交わる点 q を使う上界：
    g(q) = W − f(北極) なら、q と直交する r で g(r) ≤ W + f(北極)。 -/
theorem polar_sum_le_of_equator {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) {r q t : Vec}
    (hr : IsUnit r) (hq : IsUnit q) (ht : IsUnit t)
    (hrq : Orth r q) (hrt : Orth r t) (hqt : Orth q t)
    (hqeq : f q + f (polarRot q) = W - f north) :
    f r + f (polarRot r) ≤ W + f north := by
  have hg := polar_sum_frame hf
  have h := pair_sum_le hg (polar_sum_nonneg hnn) hr hq ht hrq hrt hqt
  simp only at h
  linarith

/-- EW 大円に沿った1段の評価 g(r) ≤ g(s) + 2η。
    対和の一致 g(r) + g(q) = g(s) + g(t)、赤道での定数性、
    g(t) の上界、f(北極) ≤ η から従う。 -/
theorem ew_step {g : Vec → ℝ} {W fp η : ℝ} {r q s t : Vec}
    (hpair : g r + g q = g s + g t)
    (hq : g q = W - fp) (ht : g t ≤ W + fp)
    (hη : fp ≤ η) :
    g r ≤ g s + 2 * η := by
  linarith

/-- EW 評価の f による形：g(x) = f(x) + f(ux)、g(北極) = 2f(北極)。 -/
theorem polarRot_north : polarRot north = north := by
  funext i
  fin_cases i <;> simp [polarRot, north]

theorem polar_sum_north (f : Vec → ℝ) :
    f north + f (polarRot north) = 2 * f north := by
  rw [polarRot_north]
  ring

/-- 2段の EW 評価で g(x) ≤ g(z) + 4η。 -/
theorem ew_two_steps {g : Vec → ℝ} {η : ℝ} {x y z : Vec}
    (h₁ : g x ≤ g y + 2 * η) (h₂ : g y ≤ g z + 2 * η) :
    g x ≤ g z + 4 * η := by linarith

/-- 下界 β、g(z) ≤ β + η、2段評価から振動 5η。 -/
theorem osc_five_eta {g : Vec → ℝ} {β η : ℝ} {x₁ x₂ z : Vec}
    (hβ₁ : β ≤ g x₁) (hβ₂ : β ≤ g x₂)
    (h₁ : g x₁ ≤ g z + 4 * η) (h₂ : g x₂ ≤ g z + 4 * η)
    (hz : g z ≤ β + η) :
    |g x₁ - g x₂| ≤ 5 * η := by
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- g の振動 20η と g(北極) ≤ 2η、0 ≤ f ≤ g から f の振動 22η。 -/
theorem osc_twenty_two_eta {f g : Vec → ℝ} {η : ℝ} {x y p : Vec}
    (hfx : 0 ≤ f x) (hfy : 0 ≤ f y)
    (hgx : f x ≤ g x) (hgy : f y ≤ g y)
    (hoscx : |g x - g p| ≤ 20 * η) (hoscy : |g y - g p| ≤ 20 * η)
    (hp : g p ≤ 2 * η) :
    |f x - f y| ≤ 22 * η := by
  have hx : f x ≤ 22 * η := by
    have := abs_le.mp hoscx
    linarith [this.2]
  have hy : f y ≤ 22 * η := by
    have := abs_le.mp hoscy
    linarith [this.2]
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- 伝播をもう一度使った最終形：振動 22η の開集合から全体で 88η、
    η = ε/88 で ε 以下。伝播そのものの幾何は仮定として受け取る。 -/
theorem osc_final_epsilon {f : Vec → ℝ} {ε η : ℝ} {x y : Vec}
    (hη : η = ε / 88) (h : |f x - f y| ≤ 4 * (22 * η)) :
    |f x - f y| ≤ ε := by
  rw [hη] at h
  linarith

/-- 緯度円の接方向。 -/
def latitudeTangent (y : Vec) : Vec := ![-y 1, y 0, 0]

theorem latitudeTangent_orth (y : Vec) : Orth y (latitudeTangent y) := by
  simp [Orth, dot, latitudeTangent, Fin.sum_univ_three]
  ring

/-- EW 大円の軌跡の方程式：点 z₀ = (c, 0, s) が y の EW 大円上にある
    条件は s(y₀² + y₁²) − c·y₂y₀ = 0。ここでは左辺の表示を証明する。 -/
theorem ew_locus_formula (y : Vec) (c s : ℝ) :
    dot ![c, 0, s] (cross y (latitudeTangent y))
      = s * (y 0 ^ 2 + y 1 ^ 2) - c * (y 2 * y 0) := by
  simp [dot, cross, latitudeTangent, Fin.sum_univ_three]
  ring

end CFT.GleasonFrame
