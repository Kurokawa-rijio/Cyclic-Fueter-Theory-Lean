/-
  鍵 K3（XV.9 の線形化）：非等方な応力の摂動がないとき、テンソル（TT）の摂動の方程式を、Einstein 方程式の微分から導く。

  * 計量の族：g_t = U(η)(−dη² + (δ_ab + t h(η) q_ab)θ^aθ^b)、U = a²、q は S³ の上のなめらかな TT テンソル（`metric`）。
    枠 E₀ = ∂_η、E_a = X_a の微分 `Ed` で成分・1 階・2 階の微分を作り、逆行列は本当の逆行列をとる（`jetOf`）。
    Einstein テンソルは `FrameEin.ein`（Koszul の公式から）に入れたもの（`einT`）。
  * ε での微分：`FrameEin.ein` は環の演算だけの式なので、(f(0), f′(0)) を双対数 ℂ[ε] の元とみれば、
    双対数の上の計算 `FrameEin.ein_all` がそのまま t = 0 での値と微分を与える（`einT_deriv`）。
  * 流体の応力（`fluid`）：T_00 = −ρ g_00、T_0a = w_a、T_ab = p g_ab（非等方な応力なし）。係数 8πG と宇宙項は ρ, p に含める。
  * 結論（`linear_einstein`）：背景が方程式をみたすとき、1 次の方程式が全成分で成り立つ
      ⇔ δρ = 0、δp = 0、δw = 0 かつ h″ + (U′/U)h′ + (κ + 2)h = 0（∇²q = −κq、q ≠ 0）。
  範囲：複素数値の摂動。計量の摂動は TT の部分だけで、δρ・δp・δw は任意（それらが 0 になるのは、計量のスカラー型・ベクトル型の
    摂動を 0 と置いた帰結）。宇宙項は定数とする。ρ + p = 0 のとき δw = 0 から流速の摂動が 0 とは言えない。
  非等方な応力の摂動がないことは仮定である。Yang–Mills 場を背景とする場合には自動的には成り立たず（場の枠の成分を固定して計量だけを
    揺らすと (E² − B²)h に比例する非等方な応力が 1 次で出る）、YM の揺らぎとの混合はここには含まない（台帳 XV.10）。
  `FrameEin.ric` が標準の Ricci テンソルであることは定義の読みによる（計量との両立とねじれのないことは `koszul_ok`）。
-/
import CFT.Quantum.FrameEinsteinLinear
import CFT.Quantum.TTTensorMultiplicity
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option maxHeartbeats 1000000

namespace CFT.TensorPert

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.FrameEin
open scoped DualNumber

/-! ### 双対数と 1 次の微分 -/

/-- f(0) = x の実部、f′(0) = x の ε の係数（定義） -/
def J1 (f : ℂ → ℂ) (x : ℂ[ε]) : Prop := f 0 = x.fst ∧ HasDerivAt f x.snd 0

theorem J1.add {f g : ℂ → ℂ} {x y : ℂ[ε]} (hf : J1 f x) (hg : J1 g y) : J1 (fun t => f t + g t) (x + y) := by
  refine ⟨?_, ?_⟩
  · show f 0 + g 0 = _
    rw [TrivSqZeroExt.fst_add, hf.1, hg.1]
  · rw [TrivSqZeroExt.snd_add]
    exact hf.2.add hg.2

theorem J1.sub {f g : ℂ → ℂ} {x y : ℂ[ε]} (hf : J1 f x) (hg : J1 g y) : J1 (fun t => f t - g t) (x - y) := by
  refine ⟨?_, ?_⟩
  · show f 0 - g 0 = _
    rw [TrivSqZeroExt.fst_sub, hf.1, hg.1]
  · rw [TrivSqZeroExt.snd_sub]
    exact hf.2.sub hg.2

theorem J1.mul {f g : ℂ → ℂ} {x y : ℂ[ε]} (hf : J1 f x) (hg : J1 g y) : J1 (fun t => f t * g t) (x * y) := by
  refine ⟨?_, ?_⟩
  · show f 0 * g 0 = _
    rw [TrivSqZeroExt.fst_mul, hf.1, hg.1]
  · have k := hf.2.mul hg.2
    rw [hf.1, hg.1] at k
    rw [DualNumber.snd_mul]
    exact k.congr_deriv (by ring)

theorem J1.inl (c : ℂ) : J1 (fun _ => c) (TrivSqZeroExt.inl c) :=
  ⟨rfl, hasDerivAt_const 0 c⟩

theorem J1.int (z : ℤ) : J1 (fun _ => (z : ℂ)) (z : ℂ[ε]) := by
  refine ⟨?_, ?_⟩
  · rw [TrivSqZeroExt.fst_intCast]
  · rw [TrivSqZeroExt.snd_intCast]
    exact hasDerivAt_const 0 _

theorem J1.id : J1 (fun t => t) (DualNumber.eps : ℂ[ε]) := by
  refine ⟨?_, ?_⟩
  · rw [DualNumber.fst_eps]
  · rw [DualNumber.snd_eps]
    exact hasDerivAt_id 0

theorem J1.sum {f : Fin 4 → ℂ → ℂ} {x : Fin 4 → ℂ[ε]} (h : ∀ i, J1 (f i) (x i)) : J1 (fun t => ∑ i, f i t) (∑ i, x i) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem J1.uniq {f g : ℂ → ℂ} {x y : ℂ[ε]} (hf : J1 f x) (hg : J1 g y) (h : f =ᶠ[nhds 0] g) : x = y :=
  TrivSqZeroExt.ext (by rw [← hf.1, ← hg.1]; exact h.eq_of_nhds) (hf.2.unique (hg.2.congr_of_eventuallyEq h))

/-- 計量のデータの族の 1 次の微分（定義） -/
structure JJ (J : ℂ → Jet ℂ) (K : Jet ℂ[ε]) : Prop where
  gi : ∀ i j, J1 (fun t => (J t).gi i j) (K.gi i j)
  g : ∀ i j, J1 (fun t => (J t).g i j) (K.g i j)
  dg : ∀ k i j, J1 (fun t => (J t).dg k i j) (K.dg k i j)
  ddg : ∀ k l i j, J1 (fun t => (J t).ddg k l i j) (K.ddg k l i j)

section natural

variable {J : ℂ → Jet ℂ} {K : Jet ℂ[ε]}

theorem JJ.low (h : JJ J K) (hf : ℂ) (l i j : Fin 4) :
    J1 (fun t => FrameEin.low hf (J t) l i j) (FrameEin.low (TrivSqZeroExt.inl hf) K l i j) := by
  unfold FrameEin.low
  exact (J1.inl hf).mul ((((h.dg i j l).add (h.dg j l i)).sub (h.dg l i j)).add
    (J1.sum fun k => (((J1.int _).mul (h.g k l)).sub ((J1.int _).mul (h.g k i))).add ((J1.int _).mul (h.g k j))))

theorem JJ.dlow (h : JJ J K) (hf : ℂ) (n l i j : Fin 4) :
    J1 (fun t => FrameEin.dlow hf (J t) n l i j) (FrameEin.dlow (TrivSqZeroExt.inl hf) K n l i j) := by
  unfold FrameEin.dlow
  exact (J1.inl hf).mul ((((h.ddg n i j l).add (h.ddg n j l i)).sub (h.ddg n l i j)).add
    (J1.sum fun k => (((J1.int _).mul (h.dg n k l)).sub ((J1.int _).mul (h.dg n k i))).add ((J1.int _).mul (h.dg n k j))))

theorem JJ.up (h : JJ J K) (hf : ℂ) (r i j : Fin 4) :
    J1 (fun t => FrameEin.up hf (J t) r i j) (FrameEin.up (TrivSqZeroExt.inl hf) K r i j) := by
  unfold FrameEin.up
  exact J1.sum fun l => (h.gi r l).mul (h.low hf l i j)

theorem JJ.dup (h : JJ J K) (hf : ℂ) (n r i j : Fin 4) :
    J1 (fun t => FrameEin.dup hf (J t) n r i j) (FrameEin.dup (TrivSqZeroExt.inl hf) K n r i j) := by
  unfold FrameEin.dup
  exact J1.sum fun l => (h.gi r l).mul ((h.dlow hf n l i j).sub (J1.sum fun s => (h.dg n l s).mul (h.up hf s i j)))

theorem JJ.ric (h : JJ J K) (hf : ℂ) (v s : Fin 4) :
    J1 (fun t => FrameEin.ric hf (J t) v s) (FrameEin.ric (TrivSqZeroExt.inl hf) K v s) := by
  unfold FrameEin.ric
  exact (J1.sum fun r => (h.dup hf r r s v).sub (h.dup hf s r r v)).add
    (J1.sum fun r => J1.sum fun l => (((h.up hf r r l).mul (h.up hf l s v)).sub ((h.up hf r s l).mul (h.up hf l r v))).sub
      ((J1.int _).mul (h.up hf r l v)))

theorem JJ.scal (h : JJ J K) (hf : ℂ) :
    J1 (fun t => FrameEin.scal hf (J t)) (FrameEin.scal (TrivSqZeroExt.inl hf) K) := by
  unfold FrameEin.scal
  exact J1.sum fun i => J1.sum fun j => (h.gi i j).mul (h.ric hf i j)

/-- 種類：定理。Einstein テンソルの式は 1 次の微分と可換：双対数の上の値が、t = 0 での値と微分を与える -/
theorem JJ.ein (h : JJ J K) (hf : ℂ) (i j : Fin 4) :
    J1 (fun t => FrameEin.ein hf (J t) i j) (FrameEin.ein (TrivSqZeroExt.inl hf) K i j) := by
  unfold FrameEin.ein
  exact (h.ric hf i j).sub (((J1.inl hf).mul (h.g i j)).mul (h.scal hf))

end natural

/-! ### 逆行列 -/

theorem det_diff {N : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun t => N t i j) 0) :
    DifferentiableAt ℂ (fun t => (N t).det) 0 := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.sum fun σ _ => (DifferentiableAt.finset_prod fun i _ => h (σ i) i).const_mul _

theorem inv_diff {N : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun t => N t i j) 0)
    (h0 : (N 0).det ≠ 0) (i j : Fin 4) : DifferentiableAt ℂ (fun t => (N t)⁻¹ i j) 0 := by
  have e : (fun t => (N t)⁻¹ i j) = fun t => (N t).det⁻¹ * ((N t).updateRow j (Pi.single i 1)).det := funext fun t => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [e]
  refine ((det_diff h).inv h0).mul (det_diff fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases hab : a = j
  · simp only [hab, if_true]
    exact differentiableAt_const _
  · simp only [hab, if_false]
    exact h a b

/-- 種類：定理。行列の族 N の 1 次の微分が A で、A の逆行列が B なら、N⁻¹ の 1 次の微分は B -/
theorem inv_J1 {N : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {A B : Fin 4 → Fin 4 → ℂ[ε]} (h : ∀ i j, J1 (fun t => N t i j) (A i j))
    (h0 : (N 0).det ≠ 0) (hAB : ∀ i j, ∑ k, A i k * B k j = if i = j then 1 else 0) (i j : Fin 4) :
    J1 (fun t => (N t)⁻¹ i j) (B i j) := by
  have hd : ∀ i j, DifferentiableAt ℂ (fun t => N t i j) 0 := fun i j => (h i j).2.differentiableAt
  let X : Fin 4 → Fin 4 → ℂ[ε] := fun i j => ((N 0)⁻¹ i j, deriv (fun t => (N t)⁻¹ i j) 0)
  have hX : ∀ i j, J1 (fun t => (N t)⁻¹ i j) (X i j) := fun i j => ⟨rfl, (inv_diff hd h0 i j).hasDerivAt⟩
  have ev : ∀ᶠ t in nhds (0 : ℂ), (N t).det ≠ 0 := (det_diff hd).continuousAt.eventually_ne h0
  have hAX : ∀ i j, ∑ k, A i k * X k j = if i = j then 1 else 0 := by
    intro i j
    have k1 : J1 (fun t => ∑ k, N t i k * (N t)⁻¹ k j) (∑ k, A i k * X k j) := J1.sum fun k => (h i k).mul (hX k j)
    have k2 : J1 (fun _ => if i = j then (1 : ℂ) else 0) (TrivSqZeroExt.inl (if i = j then (1 : ℂ) else 0)) := J1.inl _
    rw [k1.uniq k2 (ev.mono fun t ht => ?_)]
    · by_cases hij : i = j
      · simp only [hij, if_true]
        exact TrivSqZeroExt.inl_one _
      · simp only [hij, if_false]
        exact TrivSqZeroExt.inl_zero _
    · have m := congrFun (congrFun (Matrix.mul_nonsing_inv (N t) (isUnit_iff_ne_zero.mpr ht)) i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at m
      exact m
  have m1 : (Matrix.of A) * (Matrix.of X) = 1 := by
    ext1 i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hAX i j
  have m2 : (Matrix.of A) * (Matrix.of B) = 1 := by
    ext1 i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hAB i j
  have m3 : Matrix.of X = Matrix.of B := (Matrix.inv_eq_right_inv m1).symm.trans (Matrix.inv_eq_right_inv m2)
  have m4 : X i j = B i j := congrFun (congrFun m3 i) j
  rw [← m4]
  exact hX i j

/-! ### 計量の族 -/

/-- 枠の微分（定義）：E₀ = ∂_η、E_{c+1} = X_c -/
noncomputable def Ed (k : Fin 4) (F : ℝ → S3 → ℂ) (η : ℝ) (p : S3) : ℂ :=
  Fin.cases (deriv (fun s => F s p) η) (fun c => Xd c (F η) p) k

/-- 計量の成分 G_ij(η, p) から作るデータ（定義）：本当の逆行列と、枠の微分 -/
noncomputable def jetOf (G : Fin 4 → Fin 4 → ℝ → S3 → ℂ) (η : ℝ) (p : S3) : Jet ℂ where
  gi i j := ((Matrix.of fun i j => G i j η p : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) i j
  g i j := G i j η p
  dg k i j := Ed k (G i j) η p
  ddg k l i j := Ed k (Ed l (G i j)) η p

/-- 定義の確認：計量が可逆なら、`jetOf` の gi は本当の逆行列 Σ_k g_ik g^kj = δ_ij -/
theorem jetOf_inv (G : Fin 4 → Fin 4 → ℝ → S3 → ℂ) (η : ℝ) (p : S3)
    (hG : (Matrix.of fun i j => G i j η p : Matrix (Fin 4) (Fin 4) ℂ).det ≠ 0) (i j : Fin 4) :
    ∑ k, (jetOf G η p).g i k * (jetOf G η p).gi k j = if i = j then 1 else 0 := by
  have m := congrFun (congrFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG)) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at m
  exact m

/-- 計量 G の Einstein テンソルの枠 (∂_η, X_a) での成分（定義） -/
noncomputable def einT (G : Fin 4 → Fin 4 → ℝ → S3 → ℂ) (i j : Fin 4) (η : ℝ) (p : S3) : ℂ :=
  FrameEin.ein (1 / 2) (jetOf G η p) i j

/-- 対称テンソル q の 6 成分 (00, 01, 02, 11, 12, 22)（定義） -/
def cm (q : Fin 3 → Fin 3 → S3 → ℂ) : Fin 6 → S3 → ℂ := ![q 0 0, q 0 1, q 0 2, q 1 1, q 1 2, q 2 2]

/-- 時空の添字に広げた q（定義）：q̂_00 = q̂_0a = 0、q̂_{a+1,b+1} = q_ab（`emb_succ`） -/
def emb (q : Fin 3 → Fin 3 → S3 → ℂ) (i j : Fin 4) : S3 → ℂ := sy (cm q) i j

theorem emb_zero (q : Fin 3 → Fin 3 → S3 → ℂ) (j : Fin 4) : emb q 0 j = 0 ∧ emb q j 0 = 0 := by
  rcases fin4 j with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem emb_succ {q : Fin 3 → Fin 3 → S3 → ℂ} (hs : ∀ a b, q a b = q b a) (a b : Fin 3) : emb q a.succ b.succ = q a b := by
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> first | rfl | exact hs _ _

/-- 計量の族（定義）：g_t = U(η)(m_ij + t h(η) q̂_ij)、m = diag(−1, 1, 1, 1) -/
noncomputable def metric (U h : ℝ → ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (t : ℂ) (i j : Fin 4) (η : ℝ) (p : S3) : ℂ :=
  U η * ((mm i j : ℂ) + t * (h η * emb q i j p))

/-- A(η) + B(η) f(p) の形の場（定義） -/
def fl (A B : ℝ → ℂ) (f : S3 → ℂ) (η : ℝ) (p : S3) : ℂ := A η + B η * f p

theorem Ed_fl0 {A B : ℝ → ℂ} {x y : ℂ} {η : ℝ} (hA : HasDerivAt A x η) (hB : HasDerivAt B y η) (f : S3 → ℂ) (p : S3) :
    Ed 0 (fl A B f) η p = x + y * f p :=
  (hA.add (hB.mul_const (f p))).deriv

theorem Ed_fls {f : S3 → ℂ} (hf : Sm f) (A B : ℝ → ℂ) (c : Fin 3) : Ed c.succ (fl A B f) = fl (fun _ => 0) B (Xd c f) := by
  funext η p
  show Xd c (fun p => A η + B η * f p) p = 0 + B η * Xd c f p
  rw [Xd_add (Sm.const (A η)) (hf.cmul (B η)), Xd_const, Xd_cmul (B η) hf]

/-- sy は 0 を保つ写像と可換 -/
theorem sy_map {A B : Type*} [CommRing A] [CommRing B] (O : A → B) (h0 : O 0 = 0) (c : Fin 6 → A) (i j : Fin 4) :
    sy (fun m => O (c m)) i j = O (sy c i j) := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;> first | rfl | exact h0.symm

theorem fin6 : ∀ m : Fin 6, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by decide

theorem sm_cm {q : Fin 3 → Fin 3 → S3 → ℂ} (H : IsTT q) (m : Fin 6) : Sm (cm q m) := by
  rcases fin6 m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.sm 0 0
  · exact H.sm 0 1
  · exact H.sm 0 2
  · exact H.sm 1 1
  · exact H.sm 1 2
  · exact H.sm 2 2

theorem sm_emb {q : Fin 3 → Fin 3 → S3 → ℂ} (H : IsTT q) (i j : Fin 4) : Sm (emb q i j) := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
    first
    | exact Sm.const 0
    | exact H.sm 0 0
    | exact H.sm 0 1
    | exact H.sm 0 2
    | exact H.sm 1 1
    | exact H.sm 1 2
    | exact H.sm 2 2

/-- 1 階の微分のデータ（定義） -/
noncomputable def dD (h h1 : ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (p : S3) (k : Fin 4) (m : Fin 6) : ℂ :=
  Fin.cases (h1 * cm q m p) (fun c => h * Xd c (cm q m) p) k

/-- 2 階の微分のデータ（定義） -/
noncomputable def dDD (h h1 h2 : ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (p : S3) (k l : Fin 4) (m : Fin 6) : ℂ :=
  Fin.cases (Fin.cases (h2 * cm q m p) (fun d => h1 * Xd d (cm q m) p) l)
    (fun c => Fin.cases (h1 * Xd c (cm q m) p) (fun d => h * Xd c (Xd d (cm q m)) p) l) k

theorem Xd_zero (c : Fin 3) (p : S3) : Xd c (0 : S3 → ℂ) p = 0 := Xd_const 0 c p

theorem XXd_zero (c d : Fin 3) (p : S3) : Xd c (Xd d (0 : S3 → ℂ)) p = 0 := Xd_zero_of (fun p => Xd_zero d p) c p

theorem tz_zero : ((tz 0 : ℤ) : ℂ) = 1 := by rw [show tz 0 = 1 from by decide, Int.cast_one]

theorem tz_succ (c : Fin 3) : ((tz c.succ : ℤ) : ℂ) = 0 := by
  have : tz c.succ = 0 := by revert c; decide
  rw [this, Int.cast_zero]

section family

variable {U U1 U2 h h1 h2 : ℝ → ℂ} {q : Fin 3 → Fin 3 → S3 → ℂ}

theorem metric_eq (U h : ℝ → ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (t : ℂ) (i j : Fin 4) :
    metric U h q t i j = fl (fun s => U s * (mm i j : ℂ)) (fun s => t * (U s * h s)) (emb q i j) := by
  funext η p
  show U η * ((mm i j : ℂ) + t * (h η * emb q i j p)) = U η * (mm i j : ℂ) + t * (U η * h η) * emb q i j p
  ring

/-- 種類：定理。計量の族の成分と、その枠での 1 階・2 階の微分は `FrameEin.pj` のデータ（逆行列は別） -/
theorem jet_pj (H : IsTT q) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (Ui t : ℂ) (p : S3) :
    let J := pj (U η) Ui (U1 η) (U2 η) t (fun m => h η * cm q m p) (dD (h η) (h1 η) q p) (dDD (h η) (h1 η) (h2 η) q p)
    (∀ i j, (jetOf (metric U h q t) η p).g i j = J.g i j) ∧ (∀ k i j, (jetOf (metric U h q t) η p).dg k i j = J.dg k i j) ∧
      ∀ k l i j, (jetOf (metric U h q t) η p).ddg k l i j = J.ddg k l i j := by
  intro J
  have hP : ∀ i j, sy (fun m => h η * cm q m p) i j = h η * emb q i j p := fun i j =>
    sy_map (fun f : S3 → ℂ => h η * f p) (mul_zero _) (cm q) i j
  have hD0 : ∀ i j, sy (dD (h η) (h1 η) q p 0) i j = h1 η * emb q i j p := fun i j =>
    sy_map (fun f : S3 → ℂ => h1 η * f p) (mul_zero _) (cm q) i j
  have hDc : ∀ c i j, sy (dD (h η) (h1 η) q p (Fin.succ c)) i j = h η * Xd c (emb q i j) p := fun c i j =>
    sy_map (fun f : S3 → ℂ => h η * Xd c f p) (by show h η * Xd c (0 : S3 → ℂ) p = 0; rw [Xd_zero, mul_zero]) (cm q) i j
  have h00 : ∀ i j, sy (dDD (h η) (h1 η) (h2 η) q p 0 0) i j = h2 η * emb q i j p := fun i j =>
    sy_map (fun f : S3 → ℂ => h2 η * f p) (mul_zero _) (cm q) i j
  have h0c : ∀ c i j, sy (dDD (h η) (h1 η) (h2 η) q p 0 (Fin.succ c)) i j = h1 η * Xd c (emb q i j) p := fun c i j =>
    sy_map (fun f : S3 → ℂ => h1 η * Xd c f p) (by show h1 η * Xd c (0 : S3 → ℂ) p = 0; rw [Xd_zero, mul_zero]) (cm q) i j
  have hc0 : ∀ c i j, sy (dDD (h η) (h1 η) (h2 η) q p (Fin.succ c) 0) i j = h1 η * Xd c (emb q i j) p := fun c i j =>
    sy_map (fun f : S3 → ℂ => h1 η * Xd c f p) (by show h1 η * Xd c (0 : S3 → ℂ) p = 0; rw [Xd_zero, mul_zero]) (cm q) i j
  have hcd : ∀ c d i j, sy (dDD (h η) (h1 η) (h2 η) q p (Fin.succ c) (Fin.succ d)) i j = h η * Xd c (Xd d (emb q i j)) p :=
    fun c d i j => sy_map (fun f : S3 → ℂ => h η * Xd c (Xd d f) p)
      (by show h η * Xd c (Xd d (0 : S3 → ℂ)) p = 0; rw [XXd_zero, mul_zero]) (cm q) i j
  have hUη := hU.self_of_nhds
  have hhη := hh.self_of_nhds
  have a0 : ∀ (i j : Fin 4) (s : ℝ), HasDerivAt U (U1 s) s →
      HasDerivAt (fun s => U s * (mm i j : ℂ)) (U1 s * (mm i j : ℂ)) s := fun i j s k => k.mul_const _
  have a1 : ∀ i j : Fin 4, HasDerivAt (fun s => U1 s * (mm i j : ℂ)) (U2 η * (mm i j : ℂ)) η := fun i j => hU1.mul_const _
  have b0 : ∀ s, HasDerivAt U (U1 s) s → HasDerivAt h (h1 s) s →
      HasDerivAt (fun s => t * (U s * h s)) (t * (U1 s * h s + U s * h1 s)) s := fun s k l => (k.mul l).const_mul t
  have b1 : HasDerivAt (fun s => t * (U1 s * h s + U s * h1 s))
      (t * ((U2 η * h η + U1 η * h1 η) + (U1 η * h1 η + U η * h2 η))) η :=
    ((hU1.mul hhη).add (hUη.mul hh1)).const_mul t
  have z0 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 η := hasDerivAt_const η 0
  -- η の近くの時刻で、時間微分 1 回の形
  have ev : ∀ i j, ∀ᶠ s in nhds η, ∀ p, Ed 0 (fl (fun s => U s * (mm i j : ℂ)) (fun s => t * (U s * h s)) (emb q i j)) s p
      = fl (fun s => U1 s * (mm i j : ℂ)) (fun s => t * (U1 s * h s + U s * h1 s)) (emb q i j) s p := fun i j =>
    (hU.and hh).mono fun s hs p => Ed_fl0 (a0 i j s hs.1) (b0 s hs.1 hs.2) _ p
  refine ⟨fun i j => ?_, fun k i j => ?_, fun k l i j => ?_⟩
  · show U η * ((mm i j : ℂ) + t * (h η * emb q i j p)) = U η * ((mm i j : ℂ) + t * sy (fun m => h η * cm q m p) i j)
    rw [hP]
  · show Ed k (metric U h q t i j) η p = (tz k : ℂ) * U1 η * (mm i j : ℂ)
      + t * ((tz k : ℂ) * U1 η * sy (fun m => h η * cm q m p) i j + U η * sy (dD (h η) (h1 η) q p k) i j)
    rw [metric_eq, hP]
    refine Fin.cases ?_ (fun c => ?_) k
    · rw [Ed_fl0 (a0 i j η hUη) (b0 η hUη hhη), hD0, tz_zero]
      ring
    · rw [Ed_fls (sm_emb H i j), hDc, tz_succ]
      show 0 + t * (U η * h η) * Xd c (emb q i j) p = _
      ring
  · show Ed k (Ed l (metric U h q t i j)) η p = (tz k : ℂ) * (tz l : ℂ) * U2 η * (mm i j : ℂ)
      + t * ((tz k : ℂ) * (tz l : ℂ) * U2 η * sy (fun m => h η * cm q m p) i j + (tz k : ℂ) * U1 η * sy (dD (h η) (h1 η) q p l) i j
        + (tz l : ℂ) * U1 η * sy (dD (h η) (h1 η) q p k) i j + U η * sy (dDD (h η) (h1 η) (h2 η) q p k l) i j)
    rw [metric_eq, hP]
    refine Fin.cases ?_ (fun d => ?_) l
    · refine Fin.cases ?_ (fun c => ?_) k
      · have e : Ed 0 (Ed 0 (fl (fun s => U s * (mm i j : ℂ)) (fun s => t * (U s * h s)) (emb q i j))) η p
            = Ed 0 (fl (fun s => U1 s * (mm i j : ℂ)) (fun s => t * (U1 s * h s + U s * h1 s)) (emb q i j)) η p :=
          Filter.EventuallyEq.deriv_eq ((ev i j).mono fun s hs => hs p)
        rw [e, Ed_fl0 (a1 i j) b1, hD0, h00, tz_zero]
        ring
      · have e : Ed (Fin.succ c) (Ed 0 (fl (fun s => U s * (mm i j : ℂ)) (fun s => t * (U s * h s)) (emb q i j))) η p
            = Ed (Fin.succ c) (fl (fun s => U1 s * (mm i j : ℂ)) (fun s => t * (U1 s * h s + U s * h1 s)) (emb q i j)) η p :=
          congrArg (fun F : S3 → ℂ => Xd c F p) (funext (ev i j).self_of_nhds)
        rw [e, Ed_fls (sm_emb H i j), hD0, hDc, hc0, tz_zero, tz_succ]
        show 0 + t * (U1 η * h η + U η * h1 η) * Xd c (emb q i j) p = _
        ring
    · rw [Ed_fls (sm_emb H i j)]
      refine Fin.cases ?_ (fun c => ?_) k
      · rw [Ed_fl0 z0 (b0 η hUη hhη), hD0, hDc, h0c, tz_zero, tz_succ]
        ring
      · rw [Ed_fls ((sm_emb H i j).xd d), hDc, hDc, hcd, tz_succ, tz_succ]
        show 0 + t * (U η * h η) * Xd c (Xd d (emb q i j)) p = _
        ring

/-- 種類：定理。TT テンソルの微分は `FrameEin.TTRel` をみたす -/
theorem ttrel (H : IsTT q) (h h1 h2 : ℂ) (p : S3) : TTRel (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) where
  c12 m := by
    show h * Xd 0 (Xd 1 (cm q m)) p - h * Xd 1 (Xd 0 (cm q m)) p + 2 * (h * Xd 2 (cm q m) p) = 0
    linear_combination h * comm01 (sm_cm H m) p
  c23 m := by
    show h * Xd 1 (Xd 2 (cm q m)) p - h * Xd 2 (Xd 1 (cm q m)) p + 2 * (h * Xd 0 (cm q m) p) = 0
    linear_combination h * comm12 (sm_cm H m) p
  c31 m := by
    show h * Xd 2 (Xd 0 (cm q m)) p - h * Xd 0 (Xd 2 (cm q m)) p + 2 * (h * Xd 1 (cm q m) p) = 0
    linear_combination h * comm20 (sm_cm H m) p
  c0 k m := by
    refine Fin.cases ?_ (fun c => ?_) k
    · exact sub_self _
    · exact sub_self (h1 * Xd c (cm q m) p)
  tr := by
    show h * q 0 0 p + h * q 1 1 p + h * q 2 2 p = 0
    linear_combination h * H.tr p
  dv1 := by
    show h * Xd 0 (q 0 0) p + h * Xd 1 (q 0 1) p + h * Xd 2 (q 0 2) p = 0
    have k := H.div 0 p
    rw [H.symm 1 0, H.symm 2 0] at k
    linear_combination h * k
  dv2 := by
    show h * Xd 0 (q 0 1) p + h * Xd 1 (q 1 1) p + h * Xd 2 (q 1 2) p = 0
    have k := H.div 1 p
    rw [H.symm 2 1] at k
    linear_combination h * k
  dv3 := by
    show h * Xd 0 (q 0 2) p + h * Xd 1 (q 1 2) p + h * Xd 2 (q 2 2) p = 0
    linear_combination h * H.div 2 p
  ddv1 k := by
    refine Fin.cases ?_ (fun c => ?_) k
    · show h1 * Xd 0 (q 0 0) p + h1 * Xd 1 (q 0 1) p + h1 * Xd 2 (q 0 2) p = 0
      have k := H.div 0 p
      rw [H.symm 1 0, H.symm 2 0] at k
      linear_combination h1 * k
    · show h * Xd c (Xd 0 (q 0 0)) p + h * Xd c (Xd 1 (q 0 1)) p + h * Xd c (Xd 2 (q 0 2)) p = 0
      have k := H.ddiv 0 c p
      rw [H.symm 1 0, H.symm 2 0] at k
      linear_combination h * k
  ddv2 k := by
    refine Fin.cases ?_ (fun c => ?_) k
    · show h1 * Xd 0 (q 0 1) p + h1 * Xd 1 (q 1 1) p + h1 * Xd 2 (q 1 2) p = 0
      have k := H.div 1 p
      rw [H.symm 2 1] at k
      linear_combination h1 * k
    · show h * Xd c (Xd 0 (q 0 1)) p + h * Xd c (Xd 1 (q 1 1)) p + h * Xd c (Xd 2 (q 1 2)) p = 0
      have k := H.ddiv 1 c p
      rw [H.symm 2 1] at k
      linear_combination h * k
  ddv3 k := by
    refine Fin.cases ?_ (fun c => ?_) k
    · show h1 * Xd 0 (q 0 2) p + h1 * Xd 1 (q 1 2) p + h1 * Xd 2 (q 2 2) p = 0
      linear_combination h1 * H.div 2 p
    · show h * Xd c (Xd 0 (q 0 2)) p + h * Xd c (Xd 1 (q 1 2)) p + h * Xd c (Xd 2 (q 2 2)) p = 0
      linear_combination h * H.ddiv 2 c p
  dt k := by
    refine Fin.cases ?_ (fun c => ?_) k
    · show h1 * q 0 0 p + h1 * q 1 1 p + h1 * q 2 2 p = 0
      linear_combination h1 * H.tr p
    · show h * Xd c (q 0 0) p + h * Xd c (q 1 1) p + h * Xd c (q 2 2) p = 0
      linear_combination h * H.dtr c p
  ddt k l := by
    refine Fin.cases ?_ (fun c => ?_) k
    · refine Fin.cases ?_ (fun d => ?_) l
      · show h2 * q 0 0 p + h2 * q 1 1 p + h2 * q 2 2 p = 0
        linear_combination h2 * H.tr p
      · show h1 * Xd d (q 0 0) p + h1 * Xd d (q 1 1) p + h1 * Xd d (q 2 2) p = 0
        linear_combination h1 * H.dtr d p
    · refine Fin.cases ?_ (fun d => ?_) l
      · show h1 * Xd c (q 0 0) p + h1 * Xd c (q 1 1) p + h1 * Xd c (q 2 2) p = 0
        linear_combination h1 * H.dtr c p
      · show h * Xd c (Xd d (q 0 0)) p + h * Xd c (Xd d (q 1 1)) p + h * Xd c (Xd d (q 2 2)) p = 0
        have k := Xd_zero_of (H.dtr d) c p
        rw [Xd_add (((H.sm 0 0).xd d).add ((H.sm 1 1).xd d)) ((H.sm 2 2).xd d), Xd_add ((H.sm 0 0).xd d) ((H.sm 1 1).xd d)] at k
        linear_combination h * k

end family

/-! ### 双対数への移行 -/

/-- 関係は環準同型で移る -/
theorem ttrel_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {P : Fin 6 → A} {D : Fin 4 → Fin 6 → A}
    {DD : Fin 4 → Fin 4 → Fin 6 → A} (r : TTRel P D DD) :
    TTRel (fun m => φ (P m)) (fun k m => φ (D k m)) (fun k l m => φ (DD k l m)) := by
  have t2 : φ 2 = 2 := map_ofNat φ 2
  have t3 : ∀ {x y z : A}, x + y + z = 0 → φ x + φ y + φ z = 0 := fun {x y z} e => by
    rw [← map_add, ← map_add, e, map_zero]
  have t4 : ∀ {x y z : A}, x - y + 2 * z = 0 → φ x - φ y + 2 * φ z = 0 := fun {x y z} e => by
    rw [← t2, ← map_mul, ← map_sub, ← map_add, e, map_zero]
  exact
    { c12 := fun m => t4 (r.c12 m)
      c23 := fun m => t4 (r.c23 m)
      c31 := fun m => t4 (r.c31 m)
      c0 := fun k m => by
        show φ (DD 0 k m) - φ (DD k 0 m) = 0
        rw [← map_sub, r.c0 k m, map_zero]
      tr := t3 r.tr
      dv1 := t3 r.dv1
      dv2 := t3 r.dv2
      dv3 := t3 r.dv3
      ddv1 := fun k => t3 (r.ddv1 k)
      ddv2 := fun k => t3 (r.ddv2 k)
      ddv3 := fun k => t3 (r.ddv3 k)
      dt := fun k => t3 (r.dt k)
      ddt := fun k l => t3 (r.ddt k l) }

/-- lapL は環準同型と可換 -/
theorem lapL_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (P : Fin 6 → A) (D : Fin 4 → Fin 6 → A)
    (DD : Fin 4 → Fin 4 → Fin 6 → A) (m : Fin 6) :
    lapL (fun m => φ (P m)) (fun k m => φ (D k m)) (fun k l m => φ (DD k l m)) m = φ (lapL P D DD m) := by
  rcases fin6 m with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [frame_ein, map_add, map_sub, map_mul, map_ofNat]

/-- lin1 は環準同型と可換 -/
theorem lin1_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (U Ui U1 U2 hf : A) (P : Fin 6 → A)
    (D : Fin 4 → Fin 6 → A) (DD : Fin 4 → Fin 4 → Fin 6 → A) (m : Fin 6) :
    lin1 (φ U) (φ Ui) (φ U1) (φ U2) (φ hf) (fun m => φ (P m)) (fun k m => φ (D k m)) (fun k l m => φ (DD k l m)) m
      = φ (lin1 U Ui U1 U2 hf P D DD m) := by
  unfold lin1
  rw [lapL_map]
  simp only [map_add, map_sub, map_mul, map_ofNat]

/-- bgc は環準同型と可換 -/
theorem bgc_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (U Ui U1 U2 hf : A) (i : Fin 4) :
    bgc (φ U) (φ Ui) (φ U1) (φ U2) (φ hf) i = φ (bgc U Ui U1 U2 hf i) := by
  have a : φ (-(3 + 3 * U1 * U1 * Ui * Ui * hf * hf)) = -(3 + 3 * φ U1 * φ U1 * φ Ui * φ Ui * φ hf * φ hf) := by
    simp only [map_neg, map_add, map_mul, map_ofNat]
  have b : φ ((3 * U1 * U1 * Ui * Ui * Ui * hf * hf - U2 * Ui * Ui - Ui) * U)
      = (3 * φ U1 * φ U1 * φ Ui * φ Ui * φ Ui * φ hf * φ hf - φ U2 * φ Ui * φ Ui - φ Ui) * φ U := by
    simp only [map_sub, map_mul, map_ofNat]
  rcases fin4 i with rfl | rfl | rfl | rfl
  · exact a.symm
  · exact b.symm
  · exact b.symm
  · exact b.symm

/-- 双対数への埋め込み c ↦ c + 0ε（定義） -/
noncomputable def ι : ℂ →+* ℂ[ε] := TrivSqZeroExt.inlHom ℂ ℂ

theorem ι_apply (c : ℂ) : ι c = TrivSqZeroExt.inl c := rfl

/-- 計算の条件：双対数の上 -/
theorem ctx_dual {U : ℂ} (hU : U ≠ 0) : Ctx (ι U) (ι U⁻¹) (DualNumber.eps : ℂ[ε]) (ι (1 / 2)) where
  hU := by rw [← map_mul, mul_inv_cancel₀ hU, map_one]
  he := by rw [pow_two, DualNumber.eps_mul_eps]
  hh := by
    have t2 : ι 2 = 2 := map_ofNat ι 2
    rw [← t2, ← map_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, map_one]

/-- 計算の条件：t = 0 -/
theorem ctx_zero {U : ℂ} (hU : U ≠ 0) : Ctx U U⁻¹ (0 : ℂ) (1 / 2) :=
  ⟨mul_inv_cancel₀ hU, by norm_num, by norm_num⟩

/-- `pj` のデータは t = 0 での 1 次の微分で双対数のデータに移る（逆行列は別） -/
theorem pj_J1 (U Ui U1 U2 : ℂ) (P : Fin 6 → ℂ) (D : Fin 4 → Fin 6 → ℂ) (DD : Fin 4 → Fin 4 → Fin 6 → ℂ) :
    let K : Jet ℂ[ε] := pj (ι U) (ι Ui) (ι U1) (ι U2) DualNumber.eps (fun m => ι (P m)) (fun k m => ι (D k m))
      (fun k l m => ι (DD k l m))
    (∀ i j, J1 (fun t => (pj U Ui U1 U2 t P D DD).g i j) (K.g i j)) ∧
      (∀ k i j, J1 (fun t => (pj U Ui U1 U2 t P D DD).dg k i j) (K.dg k i j)) ∧
      ∀ k l i j, J1 (fun t => (pj U Ui U1 U2 t P D DD).ddg k l i j) (K.ddg k l i j) := by
  intro K
  have s : ∀ (c : Fin 6 → ℂ) (i j : Fin 4), J1 (fun _ => sy c i j) (sy (fun m => ι (c m)) i j) := fun c i j => by
    rw [sy_map (fun x => ι x) (map_zero ι) c i j]
    exact J1.inl _
  have c : ∀ x : ℂ, J1 (fun _ => x) (ι x) := J1.inl
  refine ⟨fun i j => ?_, fun k i j => ?_, fun k l i j => ?_⟩
  · exact (c U).mul ((J1.int _).add (J1.id.mul (s P i j)))
  · exact (((J1.int _).mul (c U1)).mul (J1.int _)).add
      (J1.id.mul ((((J1.int _).mul (c U1)).mul (s P i j)).add ((c U).mul (s (D k) i j))))
  · exact ((((J1.int _).mul (J1.int _)).mul (c U2)).mul (J1.int _)).add
      (J1.id.mul (((((((J1.int _).mul (J1.int _)).mul (c U2)).mul (s P i j)).add
        (((J1.int _).mul (c U1)).mul (s (D l) i j))).add (((J1.int _).mul (c U1)).mul (s (D k) i j))).add
          ((c U).mul (s (DD k l) i j))))

section main

variable {U U1 U2 h h1 h2 : ℝ → ℂ} {q : Fin 3 → Fin 3 → S3 → ℂ}

/-- 計量の族の 1 次の微分のデータ（定義、双対数の上） -/
noncomputable def dualK (U U1 U2 h h1 h2 : ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (p : S3) : Jet ℂ[ε] :=
  pj (ι U) (ι U⁻¹) (ι U1) (ι U2) DualNumber.eps (fun m => ι (h * cm q m p)) (fun k m => ι (dD h h1 q p k m))
    (fun k l m => ι (dDD h h1 h2 q p k l m))

/-- 種類：定理（重）。計量の族のデータ（逆行列と枠の微分を含む）の t = 0 での値と微分は `dualK` -/
theorem metric_JJ (H : IsTT q) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0) (p : S3) :
    JJ (fun t => jetOf (metric U h q t) η p) (dualK (U η) (U1 η) (U2 η) (h η) (h1 η) (h2 η) q p) := by
  set P : Fin 6 → ℂ := fun m => h η * cm q m p with hP
  set D := dD (h η) (h1 η) q p with hD
  set DD := dDD (h η) (h1 η) (h2 η) q p with hDD
  let K : Jet ℂ[ε] := pj (ι (U η)) (ι (U η)⁻¹) (ι (U1 η)) (ι (U2 η)) DualNumber.eps (fun m => ι (P m)) (fun k m => ι (D k m))
    (fun k l m => ι (DD k l m))
  show JJ (fun t => jetOf (metric U h q t) η p) K
  haveI cd : Ctx (ι (U η)) (ι (U η)⁻¹) (DualNumber.eps : ℂ[ε]) (ι (1 / 2)) := ctx_dual hη
  haveI cz : Ctx (U η) (U η)⁻¹ (0 : ℂ) (1 / 2) := ctx_zero hη
  have pd := fun t => jet_pj H hU hU1 hh hh1 (U η)⁻¹ t p
  obtain ⟨j1, j2, j3⟩ := pj_J1 (U η) (U η)⁻¹ (U1 η) (U2 η) P D DD
  have g1 : ∀ i j, J1 (fun t => (jetOf (metric U h q t) η p).g i j) (K.g i j) := fun i j => by
    rw [show (fun t => (jetOf (metric U h q t) η p).g i j) = fun t => (pj (U η) (U η)⁻¹ (U1 η) (U2 η) t P D DD).g i j from
      funext fun t => (pd t).1 i j]
    exact j1 i j
  have det0 : (Matrix.of fun i j => metric U h q 0 i j η p).det ≠ 0 := by
    have m : (Matrix.of fun i j => metric U h q 0 i j η p)
        * (Matrix.of (pj (U η) (U η)⁻¹ (U1 η) (U2 η) 0 P D DD).gi) = 1 := by
      ext1 i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← pj_inv (U := U η) (Ui := (U η)⁻¹) (U1 := U1 η) (U2 := U2 η) (e := (0 : ℂ))
        (hf := 1 / 2) (P := P) (D := D) (DD := DD) i j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← (pd 0).1 i k]
      rfl
    exact (Matrix.isUnit_det_of_right_inverse m).ne_zero
  exact
    { gi := fun i j => inv_J1 (N := fun t => Matrix.of fun i j => metric U h q t i j η p) (A := K.g) (B := K.gi) g1 det0
        (fun i j => pj_inv (U := ι (U η)) (Ui := ι (U η)⁻¹) (e := (DualNumber.eps : ℂ[ε])) (hf := ι (1 / 2)) i j) i j
      g := g1
      dg := fun k i j => by
        rw [show (fun t => (jetOf (metric U h q t) η p).dg k i j)
          = fun t => (pj (U η) (U η)⁻¹ (U1 η) (U2 η) t P D DD).dg k i j from funext fun t => (pd t).2.1 k i j]
        exact j2 k i j
      ddg := fun k l i j => by
        rw [show (fun t => (jetOf (metric U h q t) η p).ddg k l i j)
          = fun t => (pj (U η) (U η)⁻¹ (U1 η) (U2 η) t P D DD).ddg k l i j from funext fun t => (pd t).2.2 k l i j]
        exact j3 k l i j }

/-- 種類：定理（重）。計量の族 g_t = U(m + t h q̂) の Einstein テンソルの t = 0 での値と微分：
    G_ij(g_0) = m_ij·bgc i、 d/dt G_ij(g_t)|₀ = (lin1)_ij。時間を含む成分の微分は 0 -/
theorem einT_deriv (H : IsTT q) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0) (p : S3) (i j : Fin 4) :
    einT (metric U h q 0) i j η p = (mm i j : ℂ) * bgc (U η) (U η)⁻¹ (U1 η) (U2 η) (1 / 2) i ∧
      HasDerivAt (fun t => einT (metric U h q t) i j η p)
        (sy (lin1 (U η) (U η)⁻¹ (U1 η) (U2 η) (1 / 2) (fun m => h η * cm q m p) (dD (h η) (h1 η) q p)
          (dDD (h η) (h1 η) (h2 η) q p)) i j) 0 := by
  set P : Fin 6 → ℂ := fun m => h η * cm q m p with hP
  set D := dD (h η) (h1 η) q p with hD
  set DD := dDD (h η) (h1 η) (h2 η) q p with hDD
  let K : Jet ℂ[ε] := pj (ι (U η)) (ι (U η)⁻¹) (ι (U1 η)) (ι (U2 η)) DualNumber.eps (fun m => ι (P m)) (fun k m => ι (D k m))
    (fun k l m => ι (DD k l m))
  haveI cd : Ctx (ι (U η)) (ι (U η)⁻¹) (DualNumber.eps : ℂ[ε]) (ι (1 / 2)) := ctx_dual hη
  have jj : JJ (fun t => jetOf (metric U h q t) η p) K := metric_JJ H hU hU1 hh hh1 hη p
  have k := jj.ein (1 / 2) i j
  have r : TTRel (fun m => ι (P m)) (fun k m => ι (D k m)) (fun k l m => ι (DD k l m)) := ttrel_map ι (ttrel H (h η) (h1 η) (h2 η) p)
  have e := ein_all (U := ι (U η)) (Ui := ι (U η)⁻¹) (U1 := ι (U1 η)) (U2 := ι (U2 η)) (e := (DualNumber.eps : ℂ[ε]))
    (hf := ι (1 / 2)) r i j
  have l : (lin1 (ι (U η)) (ι (U η)⁻¹) (ι (U1 η)) (ι (U2 η)) (ι (1 / 2)) (fun m => ι (P m)) (fun k m => ι (D k m))
      (fun k l m => ι (DD k l m))) = fun m => ι (lin1 (U η) (U η)⁻¹ (U1 η) (U2 η) (1 / 2) P D DD m) :=
    funext fun m => lin1_map ι _ _ _ _ _ _ _ _ m
  rw [bgc_map, l, sy_map (fun x => ι x) (map_zero ι)] at e
  have k' : J1 (fun t => einT (metric U h q t) i j η p) _ := e ▸ k
  have f1 : ∀ (z : ℤ) (a b : ℂ), ((z : ℂ[ε]) * ι a + DualNumber.eps * ι b).fst = (z : ℂ) * a := fun z a b => by
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, DualNumber.fst_eps,
      ι_apply, ι_apply, TrivSqZeroExt.fst_inl, zero_mul, add_zero]
  have f2 : ∀ (z : ℤ) (a b : ℂ), ((z : ℂ[ε]) * ι a + DualNumber.eps * ι b).snd = b := fun z a b => by
    rw [TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.snd_mul, TrivSqZeroExt.snd_intCast, DualNumber.fst_eps,
      DualNumber.snd_eps, ι_apply, ι_apply]
    simp only [TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl]
    ring
  exact ⟨k'.1.trans (f1 _ _ _), k'.2.congr_deriv (f2 _ _ _)⟩

/-- 種類：定理。1 次の部分を場で書いた形：
    空間の成分は p₀ U h q + ½(h″ + (U′/U)h′)q − ½h ∇²q + h q、p₀ は背景の圧力 -/
theorem lin1_succ (H : IsTT q) (U Ui U1 U2 h h1 h2 : ℂ) (p : S3) (a b : Fin 3) :
    sy (lin1 U Ui U1 U2 (1 / 2) (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p)) a.succ b.succ
      = (3 * U1 * U1 * Ui * Ui * Ui * (1 / 2) * (1 / 2) - U2 * Ui * Ui - Ui) * U * (h * q a b p)
        + (1 / 2 * (h2 * q a b p + Ui * U1 * (h1 * q a b p)) - 1 / 2 * (h * lapT q a b p) + h * q a b p) := by
  have s10 := H.symm 1 0
  have s20 := H.symm 2 0
  have s21 := H.symm 2 1
  have L : ∀ a b, lapT q a b p = Xd 0 (Xd 0 (q a b)) p + Xd 1 (Xd 1 (q a b)) p + Xd 2 (Xd 2 (q a b)) p
      - 4 * dT q a b p - 6 * q a b p := fun a b => by
    rw [lapT_frame H]
    unfold lap
    rw [Fin.sum_univ_three]
  have key : ∀ (m : Fin 6) (a b : Fin 3), cm q m = q a b →
      lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) m = h * lapT q a b p →
      lin1 U Ui U1 U2 (1 / 2) (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) m
        = (3 * U1 * U1 * Ui * Ui * Ui * (1 / 2) * (1 / 2) - U2 * Ui * Ui - Ui) * U * (h * q a b p)
          + (1 / 2 * (h2 * q a b p + Ui * U1 * (h1 * q a b p)) - 1 / 2 * (h * lapT q a b p) + h * q a b p) := by
    intro m a b hm hl
    unfold lin1
    rw [hl]
    show _ * U * (h * cm q m p) + (1 / 2 * (h2 * cm q m p + Ui * U1 * (h1 * cm q m p)) - _ + h * cm q m p) = _
    rw [hm]
  have l0 : lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) 0 = h * lapT q 0 0 p := by
    rw [L, dT0]
    show h * Xd 0 (Xd 0 (q 0 0)) p + h * Xd 1 (Xd 1 (q 0 0)) p + h * Xd 2 (Xd 2 (q 0 0)) p
      - 4 * (h * Xd 1 (q 0 2) p - h * Xd 2 (q 0 1) p) - 6 * (h * q 0 0 p) = _
    rw [s20, s10]
    ring
  have l1 : lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) 1 = h * lapT q 0 1 p := by
    rw [L, dT0]
    show h * Xd 0 (Xd 0 (q 0 1)) p + h * Xd 1 (Xd 1 (q 0 1)) p + h * Xd 2 (Xd 2 (q 0 1)) p
      - 4 * (h * Xd 1 (q 1 2) p - h * Xd 2 (q 1 1) p) - 6 * (h * q 0 1 p) = _
    rw [s21]
    ring
  have l2 : lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) 2 = h * lapT q 0 2 p := by
    rw [L, dT0]
    show h * Xd 0 (Xd 0 (q 0 2)) p + h * Xd 1 (Xd 1 (q 0 2)) p + h * Xd 2 (Xd 2 (q 0 2)) p
      - 4 * (h * Xd 1 (q 2 2) p - h * Xd 2 (q 1 2) p) - 6 * (h * q 0 2 p) = _
    ring
  have l3 : lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) 3 = h * lapT q 1 1 p := by
    rw [L, dT1]
    show h * Xd 0 (Xd 0 (q 1 1)) p + h * Xd 1 (Xd 1 (q 1 1)) p + h * Xd 2 (Xd 2 (q 1 1)) p
      - 4 * (h * Xd 2 (q 0 1) p - h * Xd 0 (q 1 2) p) - 6 * (h * q 1 1 p) = _
    rw [s21]
    ring
  have l4 : lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) 4 = h * lapT q 1 2 p := by
    rw [L, dT1]
    show h * Xd 0 (Xd 0 (q 1 2)) p + h * Xd 1 (Xd 1 (q 1 2)) p + h * Xd 2 (Xd 2 (q 1 2)) p
      - 4 * (h * Xd 2 (q 0 2) p - h * Xd 0 (q 2 2) p) - 6 * (h * q 1 2 p) = _
    ring
  have l5 : lapL (fun m => h * cm q m p) (dD h h1 q p) (dDD h h1 h2 q p) 5 = h * lapT q 2 2 p := by
    rw [L, dT2]
    show h * Xd 0 (Xd 0 (q 2 2)) p + h * Xd 1 (Xd 1 (q 2 2)) p + h * Xd 2 (Xd 2 (q 2 2)) p
      - 4 * (h * Xd 0 (q 1 2) p - h * Xd 1 (q 0 2) p) - 6 * (h * q 2 2 p) = _
    ring
  have t : ∀ a b, lapT q a b p = lapT q b a p := fun a b => by
    rw [L a b, L b a, H.symm a b, congrFun ((dT_tt H).symm a b) p]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
  · exact key 0 0 0 rfl l0
  · exact key 1 0 1 rfl l1
  · exact key 2 0 2 rfl l2
  · exact key 1 1 0 (H.symm 0 1) (by rw [l1, t])
  · exact key 3 1 1 rfl l3
  · exact key 4 1 2 rfl l4
  · exact key 2 2 0 (H.symm 0 2) (by rw [l2, t])
  · exact key 4 2 1 (H.symm 1 2) (by rw [l4, t])
  · exact key 5 2 2 rfl l5

/-! ### 流体の応力と線形化した方程式 -/

/-- 応力テンソルの枠での成分（定義）：T_00 = −ρ g_00、T_0a = T_a0 = w_a、T_ab = P g_ab（非等方な応力なし）。
    完全流体 T = (ρ + P)u⊗u + P g で u_a が 1 次の小ささのとき、1 次までこの形。8πG と宇宙項は ρ, P に含める -/
def fluid (ρ P : ℂ) (w : Fin 3 → ℂ) (g : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  Fin.cases (Fin.cases (-ρ * g 0 0) (fun b => w b) j) (fun a => Fin.cases (w a) (fun b => P * g a.succ b.succ) j) i

/-- 種類：定理。背景 g_0 = U(−dη² + 丸い S³) は、時刻 η で U ≠ 0 なら、ある ρ₀, P₀ の流体の方程式をみたす -/
theorem background_fluid (H : IsTT q) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0) :
    ∃ ρ₀ P₀ : ℂ, ∀ i j p, einT (metric U h q 0) i j η p = fluid ρ₀ P₀ 0 (fun i j => metric U h q 0 i j η p) i j := by
  have ui : U η * (U η)⁻¹ = 1 := mul_inv_cancel₀ hη
  refine ⟨(3 + 3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2)) * (U η)⁻¹,
    3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2) - U2 η * (U η)⁻¹ * (U η)⁻¹ - (U η)⁻¹, fun i j p => ?_⟩
  rw [(einT_deriv H hU hU1 hh hh1 hη p i j).1]
  have m00 : ((mm 0 0 : ℤ) : ℂ) = -1 := by rw [show mm 0 0 = -1 from by decide]; norm_num
  have m0a : ∀ a : Fin 3, ((mm 0 a.succ : ℤ) : ℂ) = 0 := fun a => by
    have : mm 0 a.succ = 0 := by revert a; decide
    rw [this, Int.cast_zero]
  have ma0 : ∀ a : Fin 3, ((mm a.succ 0 : ℤ) : ℂ) = 0 := fun a => by
    have : mm a.succ 0 = 0 := by revert a; decide
    rw [this, Int.cast_zero]
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · show (mm 0 0 : ℂ) * (-(3 + 3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2)))
        = -((3 + 3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2)) * (U η)⁻¹)
          * (U η * ((mm 0 0 : ℂ) + 0 * (h η * emb q 0 0 p)))
      rw [m00]
      linear_combination (-(3 + 3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2))) * ui
    · show (mm 0 b.succ : ℂ) * _ = 0
      rw [m0a, zero_mul]
  · refine Fin.cases ?_ (fun b => ?_) j
    · show (mm a.succ 0 : ℂ) * _ = 0
      rw [ma0, zero_mul]
    · have k : bgc (U η) (U η)⁻¹ (U1 η) (U2 η) (1 / 2) a.succ = (3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2)
          - U2 η * (U η)⁻¹ * (U η)⁻¹ - (U η)⁻¹) * U η := by
        rcases fin3 a with rfl | rfl | rfl <;> rfl
      rw [k]
      show _ = (3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2) - U2 η * (U η)⁻¹ * (U η)⁻¹ - (U η)⁻¹)
        * (U η * ((mm a.succ b.succ : ℂ) + 0 * (h η * emb q a.succ b.succ p)))
      ring

/-- 種類：定理（重）。Einstein 方程式の線形化。S³ の上の TT テンソル q ≠ 0 が ∇²q = −κq をみたし、
    背景 g_0 = U(−dη² + 丸い S³) が時刻 η で G(g_0) = T(ρ₀, P₀) をみたすとする。
    g_t = U(−dη² + (δ + t h q)θθ)、ρ₀ + tδρ、P₀ + tδP、w = tδw について
      「全成分で d/dt|₀ (G(g_t) − T_t) = 0」 ⇔ δρ = 0、δP = 0、δw = 0 かつ h″ + (U′/U)h′ + (κ + 2)h = 0 -/
theorem linear_einstein (H : IsTT q) (hne : ∃ a b p, q a b p ≠ 0) {κ : ℂ} (hl : ∀ a b p, lapT q a b p = -κ * q a b p)
    {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0)
    {ρ₀ P₀ : ℂ} (hbg : ∀ i j p, einT (metric U h q 0) i j η p = fluid ρ₀ P₀ 0 (fun i j => metric U h q 0 i j η p) i j)
    (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ) :
    (∀ i j p, HasDerivAt (fun t => einT (metric U h q t) i j η p
        - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun a => t * δw a p) (fun i j => metric U h q t i j η p) i j) 0 0)
      ↔ ((∀ p, δρ p = 0) ∧ (∀ p, δP p = 0) ∧ ∀ a p, δw a p = 0) ∧ h2 η + U1 η / U η * h1 η + (κ + 2) * h η = 0 := by
  have m00 : ((mm 0 0 : ℤ) : ℂ) = -1 := by rw [show mm 0 0 = -1 from by decide]; norm_num
  have m11 : ((mm 1 1 : ℤ) : ℂ) = 1 := by rw [show mm 1 1 = 1 from by decide]; norm_num
  have p1 : S3 := 1
  have hP₀ : (3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2) - U2 η * (U η)⁻¹ * (U η)⁻¹ - (U η)⁻¹) = P₀ := by
    have k := (einT_deriv H hU hU1 hh hh1 hη p1 1 1).1
    rw [hbg 1 1 p1] at k
    have k2 : P₀ * (U η * ((mm 1 1 : ℂ) + 0 * (h η * emb q 1 1 p1)))
      = (mm 1 1 : ℂ) * ((3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2) - U2 η * (U η)⁻¹ * (U η)⁻¹
        - (U η)⁻¹) * U η) := k
    rw [m11] at k2
    refine mul_right_cancel₀ hη ?_
    linear_combination -k2
  have dm : ∀ i j p, HasDerivAt (fun t => metric U h q t i j η p) (U η * (h η * emb q i j p)) 0 := fun i j p => by
    have k := (((hasDerivAt_id (0 : ℂ)).mul_const (h η * emb q i j p)).const_add (mm i j : ℂ)).const_mul (U η)
    rw [one_mul] at k
    exact k
  have dl : ∀ x y : ℂ, HasDerivAt (fun t => x + t * y) y 0 := fun x y => by
    have k := ((hasDerivAt_id (0 : ℂ)).mul_const y).const_add x
    rw [one_mul] at k
    exact k
  have d00 : ∀ p, HasDerivAt (fun t => einT (metric U h q t) 0 0 η p
      - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun a => t * δw a p) (fun i j => metric U h q t i j η p) 0 0) (-(δρ p * U η)) 0 := by
    intro p
    have k := (einT_deriv H hU hU1 hh hh1 hη p 0 0).2.sub ((dl ρ₀ (δρ p)).neg.mul (dm 0 0 p))
    refine k.congr_deriv ?_
    have e0 : emb q 0 0 p = 0 := rfl
    rw [e0]
    show (0 : ℂ) - (-(δρ p) * (U η * ((mm 0 0 : ℂ) + 0 * (h η * emb q 0 0 p))) + -(ρ₀ + 0 * δρ p) * (U η * (h η * 0))) = _
    rw [m00, e0]
    ring
  have d0a : ∀ a p, HasDerivAt (fun t => einT (metric U h q t) 0 (Fin.succ a) η p
      - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun a => t * δw a p) (fun i j => metric U h q t i j η p) 0 (Fin.succ a))
        (-(δw a p)) 0 := by
    intro a p
    have k1 : HasDerivAt (fun t : ℂ => t * δw a p) (δw a p) 0 := by
      have k := (hasDerivAt_id (0 : ℂ)).mul_const (δw a p)
      rw [one_mul] at k
      exact k
    have k := (einT_deriv H hU hU1 hh hh1 hη p 0 a.succ).2.sub k1
    refine k.congr_deriv ?_
    have e0 : ∀ c : Fin 6 → ℂ, sy c 0 (Fin.succ a) = 0 := fun c => by
      rcases fin3 a with rfl | rfl | rfl <;> rfl
    rw [e0, zero_sub]
  have da0 : ∀ a p, HasDerivAt (fun t => einT (metric U h q t) (Fin.succ a) 0 η p
      - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun a => t * δw a p) (fun i j => metric U h q t i j η p) (Fin.succ a) 0)
        (-(δw a p)) 0 := by
    intro a p
    have k1 : HasDerivAt (fun t : ℂ => t * δw a p) (δw a p) 0 := by
      have k := (hasDerivAt_id (0 : ℂ)).mul_const (δw a p)
      rw [one_mul] at k
      exact k
    have k := (einT_deriv H hU hU1 hh hh1 hη p a.succ 0).2.sub k1
    refine k.congr_deriv ?_
    have e0 : ∀ c : Fin 6 → ℂ, sy c (Fin.succ a) 0 = 0 := fun c => by
      rcases fin3 a with rfl | rfl | rfl <;> rfl
    rw [e0, zero_sub]
  have dab : ∀ a b p, HasDerivAt (fun t => einT (metric U h q t) (Fin.succ a) (Fin.succ b) η p
      - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun a => t * δw a p) (fun i j => metric U h q t i j η p) (Fin.succ a) (Fin.succ b))
        (1 / 2 * (h2 η + U1 η / U η * h1 η + (κ + 2) * h η) * q a b p - δP p * (U η * (mm a.succ b.succ : ℂ))) 0 := by
    intro a b p
    have k := (einT_deriv H hU hU1 hh hh1 hη p a.succ b.succ).2.sub ((dl P₀ (δP p)).mul (dm a.succ b.succ p))
    refine k.congr_deriv ?_
    rw [lin1_succ H, hl, hP₀, emb_succ H.symm]
    show _ - (δP p * (U η * ((mm a.succ b.succ : ℂ) + 0 * (h η * emb q a.succ b.succ p)))
      + (P₀ + 0 * δP p) * (U η * (h η * q a b p))) = _
    rw [div_eq_mul_inv (U1 η) (U η)]
    ring
  have mss : ∀ a : Fin 3, ((mm a.succ a.succ : ℤ) : ℂ) = 1 := fun a => by
    have : mm a.succ a.succ = 1 := by revert a; decide
    rw [this, Int.cast_one]
  constructor
  · intro K
    have r : ∀ p, δρ p = 0 := fun p => by
      have k := (d00 p).unique (K 0 0 p)
      exact (mul_eq_zero.mp (neg_eq_zero.mp k)).resolve_right hη
    have w : ∀ a p, δw a p = 0 := fun a p => neg_eq_zero.mp ((d0a a p).unique (K 0 a.succ p))
    have s : ∀ a b p, 1 / 2 * (h2 η + U1 η / U η * h1 η + (κ + 2) * h η) * q a b p - δP p * (U η * (mm a.succ b.succ : ℂ)) = 0 :=
      fun a b p => (dab a b p).unique (K a.succ b.succ p)
    have P : ∀ p, δP p = 0 := fun p => by
      have k0 := s 0 0 p
      have k1 := s 1 1 p
      have k2 := s 2 2 p
      rw [mss] at k0 k1 k2
      have k3 : 3 * δP p * U η = 0 := by
        linear_combination -k0 - k1 - k2 + 1 / 2 * (h2 η + U1 η / U η * h1 η + (κ + 2) * h η) * H.tr p
      exact (mul_eq_zero.mp ((mul_eq_zero.mp k3).resolve_right hη)).resolve_left three_ne_zero
    refine ⟨⟨r, P, w⟩, ?_⟩
    obtain ⟨a, b, p, hq⟩ := hne
    have k := s a b p
    rw [P p, zero_mul, sub_zero] at k
    have k' := (mul_eq_zero.mp k).resolve_right hq
    linear_combination 2 * k'
  · rintro ⟨⟨r, P, w⟩, Z⟩ i j p
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · exact (d00 p).congr_deriv (by rw [r p, zero_mul, neg_zero])
      · exact (d0a b p).congr_deriv (by rw [w b p, neg_zero])
    · refine Fin.cases ?_ (fun b => ?_) j
      · exact (da0 a p).congr_deriv (by rw [w a p, neg_zero])
      · exact (dab a b p).congr_deriv (by rw [Z, P p]; ring)

end main

end CFT.TensorPert
