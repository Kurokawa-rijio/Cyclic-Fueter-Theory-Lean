/-
  土台①の 4 段目（橋）：台帳の一部の項目が使う球対称の Einstein テンソルの表と Yang–Mills の応力を、複素四元数の式につなぐ。

  計量は −N²dt² + A²dr² + R²(dθ² + sin²θ dφ²)、枠は e = diag(N, A, R, R sin θ)。S と導分 D、点 φ は `QuaternionCurvature` と同じ。
    1. `jet_sph`：この枠から作った計量の jet は、`DiagonalMetricCurvature.sphJet` に等しい
    2. `einSph_quaternion`：`einSph` の (b, d) 成分 = e_b e_d G_bd。G は四元数の曲率 F = dA + A∧A から作った Einstein テンソル
    3. `stress_frame`：`QEinstein.T` は、場の強さの行列から作った F_ac F_b^c − (1/4) η_ab F²（F_{i0} = E_i、F_{ij} = ε_{ijk} B_k）
    4. `ymT_frame`：`YMAnsatz.ymT` は、g = Mᵀ η M（M は可逆）、F^a = Mᵀ F̂(E_a, B_a) M（色は 3 つ）のとき、枠の応力 Σ_色 T(E, B) を枠で移したもの
  これで、`einSph` の値と `ymT` を四元数の側の量に書きかえる部品がそろう。Einstein の式 G = κT の全体を四元数の式と
  結ぶ定理と、台帳の各定理への適用は、ここにはない。

  断り：
    * 1 と 2 は、D が互いに可換で、N, A, R, sin θ が S の中に逆をもつとき（極、R = 0、N = 0 や A = 0 の点は含まない）。
      2 は捩れ 0 の接続 (p, q) を仮定する（2 が可逆なら `exists_connection` が与える）。関数の例は C^∞ 級
    * 反対称な F がすべて Mᵀ F̂ M の形に書けることは、定理にしていない
    * 場の強さ F^a を四元数のゲージ場 A の曲率から出す段は、ここにはない
-/
import CFT.Foundations.QuaternionEinsteinHeadline
import CFT.Quantum.YangMillsAnsatzStress

set_option maxHeartbeats 4000000

namespace CFT.QEinstein

open Finset Matrix CFT.DiagonalMetricCurvature

variable {S : Type*} [CommRing S] (D : Fin 4 → Derivation ℤ S S)

/-- 球対称の枠の条件：N, A, R は t, r だけの関数、s = sin θ、c = cos θ、n, a, r, u は N, A, R, s の逆 -/
structure Sph (N A R s c n a r u : S) : Prop where
  hN : N * n = 1
  hA : A * a = 1
  hR : R * r = 1
  hs : s * u = 1
  N2 : D 2 N = 0
  N3 : D 3 N = 0
  A2 : D 2 A = 0
  A3 : D 3 A = 0
  R2 : D 2 R = 0
  R3 : D 3 R = 0
  s0 : D 0 s = 0
  s1 : D 1 s = 0
  s2 : D 2 s = c
  s3 : D 3 s = 0
  c0 : D 0 c = 0
  c1 : D 1 c = 0
  c2 : D 2 c = -s
  c3 : D 3 c = 0

/-- 球対称の枠 -/
def sE (N A R s : S) : Matrix (Fin 4) (Fin 4) S := Matrix.diagonal ![N, A, R, R * s]

theorem met_diag (v : Fin 4 → S) : met (Matrix.diagonal v) = Matrix.diagonal fun i => ![-1, 1, 1, 1] i * (v i * v i) := by
  unfold met ET
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by ring)

theorem imet_diag (v : Fin 4 → S) : imet (Matrix.diagonal v) = Matrix.diagonal fun i => ![-1, 1, 1, 1] i * (v i * v i) := by
  unfold imet ET
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by ring)

theorem d_inv {x y : S} (h : x * y = 1) (m : Fin 4) : D m y = -(y * y * D m x) := by
  have k := congrArg (D m) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at k
  linear_combination y * k - D m y * h

variable {N A R s c n a r u : S}

theorem sE_inv (H : Sph D N A R s c n a r u) : sE N A R s * sE n a r u = 1 ∧ sE n a r u * sE N A R s = 1 := by
  have h1 := H.hN
  have h2 := H.hA
  have h3 := H.hR
  have h4 := H.hs
  have k : (fun i => ![N, A, R, R * s] i * ![n, a, r, r * u] i) = fun _ => (1 : S) := by
    funext i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · show R * s * (r * u) = 1
      linear_combination s * u * h3 + h4
  have k2 : (fun i => ![n, a, r, r * u] i * ![N, A, R, R * s] i) = fun _ => (1 : S) := by
    rw [← k]; funext i; exact mul_comm _ _
  unfold sE
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, k, k2, Matrix.diagonal_one]
  exact ⟨rfl, rfl⟩

/-- 枠 diag(N, A, R, R sin θ) から作った計量の jet は `sphJet` -/
theorem jet_sph (H : Sph D N A R s c n a r u) (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ) :
    jetAt D φ (sE N A R s) (sE n a r u) =
      sphJet (φ N) (φ A) (φ R) (φ s) (φ c) (φ (D 0 N)) (φ (D 1 N)) (φ (D 0 A)) (φ (D 1 A)) (φ (D 0 R)) (φ (D 1 R))
        (φ (D 0 (D 0 N))) (φ (D 0 (D 1 N))) (φ (D 1 (D 1 N))) (φ (D 0 (D 0 A))) (φ (D 0 (D 1 A))) (φ (D 1 (D 1 A)))
        (φ (D 0 (D 0 R))) (φ (D 0 (D 1 R))) (φ (D 1 (D 1 R))) := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3⟩ := H
  have z : ∀ (k m : Fin 4) (X : S), D k X = 0 → D k (D m X) = 0 := fun k m X h => by rw [hD, h, _root_.map_zero]
  have pN : φ N * φ n = 1 := by rw [← _root_.map_mul, hN, _root_.map_one]
  have pA : φ A * φ a = 1 := by rw [← _root_.map_mul, hA, _root_.map_one]
  have pR : φ R * φ r = 1 := by rw [← _root_.map_mul, hR, _root_.map_one]
  have ps : φ s * φ u = 1 := by rw [← _root_.map_mul, hs, _root_.map_one]
  have N0 : φ N ≠ 0 := left_ne_zero_of_mul_eq_one pN
  have A0 : φ A ≠ 0 := left_ne_zero_of_mul_eq_one pA
  have R0 : φ R ≠ 0 := left_ne_zero_of_mul_eq_one pR
  have S0 : φ s ≠ 0 := left_ne_zero_of_mul_eq_one ps
  have en : φ n = (φ N)⁻¹ := eq_inv_of_mul_eq_one_right pN
  have ea : φ a = (φ A)⁻¹ := eq_inv_of_mul_eq_one_right pA
  have er : φ r = (φ R)⁻¹ := eq_inv_of_mul_eq_one_right pR
  have eu : φ u = (φ s)⁻¹ := eq_inv_of_mul_eq_one_right ps
  unfold jetAt sphJet diagJet
  simp only [CFT.Classical.MetricJet.mk.injEq]
  unfold sE
  simp only [met_diag, imet_diag]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      unfold diagInv
      rw [if_pos rfl]
      fin_cases i <;> simp [sphH, en, ea, er, eu] <;> field_simp <;> ring
    · rw [Matrix.diagonal_apply_ne _ hij]
      unfold diagInv
      rw [if_neg hij, _root_.map_zero]
  · funext k i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      unfold diagDginv
      rw [if_pos rfl]
      fin_cases k <;> fin_cases i <;>
        simp [sphH, sphDh, Derivation.leibniz, d_inv D hN, d_inv D hA, d_inv D hR, d_inv D hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, en, ea, er, eu] <;>
        field_simp <;> ring
    · rw [Matrix.diagonal_apply_ne _ hij]
      unfold diagDginv
      rw [if_neg hij, _root_.map_zero, _root_.map_zero]
  · funext k i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      unfold diagDg
      rw [if_pos rfl]
      fin_cases k <;> fin_cases i <;>
        simp [sphDh, Derivation.leibniz, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3] <;> ring
    · rw [Matrix.diagonal_apply_ne _ hij]
      unfold diagDg
      rw [if_neg hij, _root_.map_zero, _root_.map_zero]
  · funext x k i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      unfold diagDdg
      rw [if_pos rfl]
      fin_cases x <;> fin_cases k <;> fin_cases i <;>
        simp [sphDdh, Derivation.leibniz, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, z 2 0 N N2, z 2 1 N N2, z 3 0 N N3, z 3 1 N N3,
          z 2 0 A A2, z 2 1 A A2, z 3 0 A A3, z 3 1 A A3, z 2 0 R R2, z 2 1 R R2, z 3 0 R R3, z 3 1 R R3, hD 1 0 N, hD 1 0 A, hD 1 0 R] <;> ring
    · rw [Matrix.diagonal_apply_ne _ hij]
      unfold diagDdg
      rw [if_neg hij, _root_.map_zero, _root_.map_zero, _root_.map_zero]

/-- 球対称の Einstein テンソルの表 `einSph` は、四元数の曲率から作った Einstein テンソルに枠の成分を掛けたもの -/
theorem einSph_quaternion (H : Sph D N A R s c n a r u) (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ)
    {p q : Fin 4 → Fin 3 → S} (T0 : TF D (sE N A R s) p q) (b d : Fin 4) :
    einSph (φ N) (φ A) (φ R) (φ s) (φ c) (φ (D 0 N)) (φ (D 1 N)) (φ (D 0 A)) (φ (D 1 A)) (φ (D 0 R)) (φ (D 1 R))
        (φ (D 0 (D 0 N))) (φ (D 0 (D 1 N))) (φ (D 1 (D 1 N))) (φ (D 0 (D 0 A))) (φ (D 0 (D 1 A))) (φ (D 1 (D 1 A)))
        (φ (D 0 (D 0 R))) (φ (D 0 (D 1 R))) (φ (D 1 (D 1 R))) b d
      = φ (![N, A, R, R * s] b) * φ (![N, A, R, R * s] d) * G (fr φ (sE n a r u) (cP D p q)) (fr φ (sE n a r u) (cQ D p q)) b d := by
  have ne : ∀ {x y : S}, x * y = 1 → φ x ≠ 0 := fun {x y} h =>
    left_ne_zero_of_mul_eq_one (b := φ y) (by rw [← _root_.map_mul, h, _root_.map_one])
  have k := einstein_eq D hD φ (sE_inv D H).1 (sE_inv D H).2 T0 b d
  have g1 : (fun a b => φ (met (sE N A R s) a b)) = diagMetric (sphH (φ N) (φ A) (φ R) (φ s)) := by
    funext i j
    unfold sE
    rw [met_diag]
    unfold diagMetric
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, if_pos rfl]
      fin_cases i <;> simp [sphH] <;> ring
    · rw [Matrix.diagonal_apply_ne _ hij, if_neg hij, _root_.map_zero]
  rw [g1, jet_sph D H hD φ] at k
  have gi : ∀ (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : ℝ),
      (sphJet x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20).ginv = diagInv (sphH x1 x2 x3 x4) := by
    intros; rfl
  rw [gi, einsteinOf_sphJet (hN := ne H.hN) (hA := ne H.hA) (hR := ne H.hR) (hs := ne H.hs)] at k
  rw [k]
  unfold sE
  rw [Finset.sum_eq_single b, Finset.sum_eq_single d]
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · intro y _ hy
    rw [Matrix.diagonal_apply_ne _ hy, _root_.map_zero]
    ring
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.diagonal_apply_ne _ hx, _root_.map_zero]
    ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 応力 -/

/-- 場の強さの枠の成分：F_{i0} = E_i、F_{ij} = ε_{ijk} B_k -/
def Fh (E B' : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -E 0, -E 1, -E 2], ![E 0, 0, B' 2, -B' 1], ![E 1, -B' 2, 0, B' 0], ![E 2, B' 1, -B' 0, 0]]

/-- F_ac F_b^c の枠の成分 -/
def QQ (E B' : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Fh E B' * ET * (Fh E B')ᵀ

theorem QQ_apply (E B' : Fin 3 → ℝ) (i j : Fin 4) : QQ E B' i j = ∑ k, Fh E B' i k * ![-1, 1, 1, 1] k * Fh E B' j k := by
  unfold QQ
  rw [Matrix.mul_apply]
  simp only [ET, Matrix.mul_diagonal, Matrix.transpose_apply]

theorem tr_ET (Z : Matrix (Fin 4) (Fin 4) ℝ) : (ET * Z).trace = ∑ i, ![-1, 1, 1, 1] i * Z i i := by
  unfold Matrix.trace
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, ET, Matrix.diagonal_mul]

/-- `T` は F_ac F_b^c − (1/4) η_ab F² -/
theorem stress_frame (E B' : Fin 3 → ℝ) (x y : Fin 4) :
    T E B' x y = QQ E B' x y - 1 / 4 * (ET : Matrix (Fin 4) (Fin 4) ℝ) x y * (ET * QQ E B').trace := by
  rw [tr_ET]
  simp only [QQ_apply, Fin.sum_univ_four]
  fin_cases x <;> fin_cases y <;> simp [T, Fh, ET, Matrix.diagonal] <;> ring

/-- 枠の場の強さを座標に移したもの -/
def Fc (M : Matrix (Fin 4) (Fin 4) ℝ) (E B' : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Mᵀ * Fh E B' * M

/-- 枠の対称テンソルを座標に移したもの -/
def tr2 (M Z : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Mᵀ * Z * M

theorem tr2_apply (M Z : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : tr2 M Z i j = ∑ x, ∑ y, M x i * M y j * Z x y := by
  unfold tr2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by ring

/-- 一般の計量と場の強さの応力 `ymT` は、枠の応力の色についての和を枠で移したもの。
計量は g = Mᵀ η M（`met M`）、逆は K η Kᵀ（`imet K`）、場の強さは F^a = Mᵀ F̂(E_a, B_a) M -/
theorem ymT_frame {M K : Matrix (Fin 4) (Fin 4) ℝ} (hM : M * K = 1) (E B' : Fin 3 → Fin 3 → ℝ) (i j : Fin 4) :
    CFT.YMAnsatz.ymT (met M) (imet K) (fun a => Fc M (E a) (B' a)) i j
      = ∑ x, ∑ y, M x i * M y j * ∑ a, T (E a) (B' a) x y := by
  have hM' : Kᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]
  have k1 : ∀ i j, CFT.YMAnsatz.ymK (imet K) (fun a => Fc M (E a) (B' a)) i j = ∑ a, tr2 M (QQ (E a) (B' a)) i j := by
    intro i j
    unfold CFT.YMAnsatz.ymK
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : tr2 M (QQ (E a) (B' a)) = Fc M (E a) (B' a) * imet K * (Fc M (E a) (B' a))ᵀ := by
      unfold tr2 QQ Fc imet
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc _ = Mᵀ * Fh (E a) (B' a) * 1 * ET * 1 * (Fh (E a) (B' a))ᵀ * M := by noncomm_ring
        _ = Mᵀ * Fh (E a) (B' a) * (M * K) * ET * (Kᵀ * Mᵀ) * (Fh (E a) (B' a))ᵀ * M := by rw [hM, hM']
        _ = _ := by noncomm_ring
    rw [e, Matrix.mul_apply]
    simp only [Matrix.mul_apply (M := Fc M (E a) (B' a)) (N := imet K), Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have sy : ∀ a, (QQ (E a) (B' a))ᵀ = QQ (E a) (B' a) := by
    intro a
    unfold QQ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ET, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have k2 : CFT.YMAnsatz.ymFsq (imet K) (fun a => Fc M (E a) (B' a)) = ∑ a, (ET * QQ (E a) (B' a)).trace := by
    unfold CFT.YMAnsatz.ymFsq
    simp only [k1, Finset.mul_sum]
    have o : ∀ a, ∑ i, ∑ j, imet K i j * tr2 M (QQ (E a) (B' a)) i j = (ET * QQ (E a) (B' a)).trace := by
      intro a
      have t1 : ∑ i, ∑ j, imet K i j * tr2 M (QQ (E a) (B' a)) i j = (imet K * (tr2 M (QQ (E a) (B' a)))ᵀ).trace := by
        unfold Matrix.trace
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        rfl
      rw [t1]
      unfold tr2 imet
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, sy]
      calc _ = (K * (ET * (Kᵀ * Mᵀ) * QQ (E a) (B' a) * M)).trace := by congr 1; noncomm_ring
        _ = (ET * (Kᵀ * Mᵀ) * QQ (E a) (B' a) * M * K).trace := Matrix.trace_mul_comm _ _
        _ = (ET * (Kᵀ * Mᵀ) * QQ (E a) (B' a) * (M * K)).trace := by rw [Matrix.mul_assoc _ M K]
        _ = _ := by rw [hM, hM', Matrix.mul_one, Matrix.mul_one]
    calc _ = ∑ i, ∑ a, ∑ j, imet K i j * tr2 M (QQ (E a) (B' a)) i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, imet K i j * tr2 M (QQ (E a) (B' a)) i j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => o a
  have g0 : met M i j = tr2 M ET i j := rfl
  unfold CFT.YMAnsatz.ymT
  rw [k1, k2, g0]
  simp only [tr2_apply, stress_frame]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  ring

end CFT.QEinstein
