/-
  鍵 K3（XV.10-T の線形化）：帽子の上の重力波と混ざるゲージ場の摂動の方程式を、Yang–Mills 方程式の微分から導く。

  * 計量の族 g_t = U(η)(−dη² + (δ_ab + t h q_ab)θ^aθ^b)（`TensorPert.metric`）と、ゲージ場の族
    A^i = −(1 + f(η))θ^i + t φ(η) q_ia θ^a（`gauge`）。q は同じ TT テンソルで Cq = cq。
    θ^a は左不変な枠（[X_a, X_b] = −2ε_abc X_c）の双対。符号 −(1 + f) は、場の強さが (f² − 1)ε_iab になる向き（f = ±1 が真空）。
  * Yang–Mills の左辺（`ymT`）は、枠の実際の微分と本当の逆行列から `FrameEin.ymR` に入れたもの。
  * 結論（`ym_tensor`・`ym_tensor_iff`）：t = 0 での微分は、時間成分（Gauss の拘束）で 0、空間成分で
      −U⁻²[φ″ + (c² + 2cf + 1)φ + (f′h)′ + (f² − 1)(c + f)h] q_ia。
    背景の方程式は仮定しない（1 次の項の式はどの f でも成り立つ）。U は 1 次の式に現れない（共形不変）。
  範囲：複素数値の摂動、計量とゲージ場の TT の部分だけ。
-/
import CFT.Quantum.FrameYangMillsLinear
import CFT.Quantum.TensorPerturbation

set_option maxHeartbeats 1000000

namespace CFT.GaugePert

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.FrameEin CFT.TensorPert
open scoped DualNumber

/-- ゲージ場のデータの族の 1 次の微分（定義） -/
structure JG (B : ℂ → GJet ℂ) (L : GJet ℂ[ε]) : Prop where
  A : ∀ i μ, J1 (fun t => (B t).A i μ) (L.A i μ)
  dA : ∀ k i μ, J1 (fun t => (B t).dA k i μ) (L.dA k i μ)
  ddA : ∀ k l i μ, J1 (fun t => (B t).ddA k l i μ) (L.ddA k l i μ)

theorem J1.neg {f : ℂ → ℂ} {x : ℂ[ε]} (hf : J1 f x) : J1 (fun t => -f t) (-x) := by
  have k := (J1.int 0).sub hf
  simp only [Int.cast_zero, zero_sub] at k
  exact k

section natural

variable {J : ℂ → Jet ℂ} {K : Jet ℂ[ε]} {B : ℂ → GJet ℂ} {L : GJet ℂ[ε]}

theorem J1_fs (b : JG B L) (i μ ν : Fin 4) : J1 (fun t => fs (B t) i μ ν) (fs L i μ ν) := by
  unfold fs
  exact (((b.dA μ i ν).sub (b.dA ν i μ)).sub (J1.sum fun l => (J1.int _).mul (b.A i l))).add
    (J1.sum fun j => J1.sum fun k => ((J1.int _).mul (b.A j μ)).mul (b.A k ν))

theorem J1_dfs (b : JG B L) (n i μ ν : Fin 4) : J1 (fun t => dfs (B t) n i μ ν) (dfs L n i μ ν) := by
  unfold dfs
  exact (((b.ddA n μ i ν).sub (b.ddA n ν i μ)).sub (J1.sum fun l => (J1.int _).mul (b.dA n i l))).add
    (J1.sum fun j => J1.sum fun k => (J1.int _).mul (((b.dA n j μ).mul (b.A k ν)).add ((b.A j μ).mul (b.dA n k ν))))

theorem J1_dgi (h : JJ J K) (n μ κ : Fin 4) : J1 (fun t => dgi (J t) n μ κ) (dgi K n μ κ) := by
  unfold dgi
  exact J1.neg (J1.sum fun α => J1.sum fun β => ((h.gi μ α).mul (h.dg n α β)).mul (h.gi β κ))

theorem J1_fu (h : JJ J K) (b : JG B L) (i μ ν : Fin 4) : J1 (fun t => fu (J t) (B t) i μ ν) (fu K L i μ ν) := by
  unfold fu
  exact J1.sum fun κ => J1.sum fun l => ((h.gi μ κ).mul (h.gi ν l)).mul (J1_fs b i κ l)

theorem J1_dfu (h : JJ J K) (b : JG B L) (n i μ ν : Fin 4) : J1 (fun t => dfu (J t) (B t) n i μ ν) (dfu K L n i μ ν) := by
  unfold dfu
  exact J1.sum fun κ => J1.sum fun l => ((((J1_dgi h n μ κ).mul (h.gi ν l)).mul (J1_fs b i κ l)).add
    (((h.gi μ κ).mul (J1_dgi h n ν l)).mul (J1_fs b i κ l))).add (((h.gi μ κ).mul (h.gi ν l)).mul (J1_dfs b n i κ l))

/-- 種類：定理。Yang–Mills の左辺の式は 1 次の微分と可換 -/
theorem J1_ymR (h : JJ J K) (b : JG B L) (hf : ℂ) (i ν : Fin 4) :
    J1 (fun t => ymR hf (J t) (B t) i ν) (ymR (TrivSqZeroExt.inl hf) K L i ν) := by
  unfold ymR
  exact J1.sum fun μ => ((J1_dfu h b μ i μ ν).add (J1.sum fun l =>
    ((h.up hf μ μ l).mul (J1_fu h b i l ν)).add ((h.up hf ν μ l).mul (J1_fu h b i μ l)))).add
    (J1.sum fun j => J1.sum fun k => ((J1.int _).mul (b.A j μ)).mul (J1_fu h b k μ ν))

end natural

/-! ### ゲージ場の族 -/

/-- ゲージ場の成分 A^i_μ(η, p) から作るデータ（定義）：枠の微分 -/
noncomputable def gjetOf (A : Fin 4 → Fin 4 → ℝ → S3 → ℂ) (η : ℝ) (p : S3) : GJet ℂ where
  A i μ := A i μ η p
  dA k i μ := Ed k (A i μ) η p
  ddA k l i μ := Ed k (Ed l (A i μ)) η p

/-- 計量 g、ゲージ場 A の Yang–Mills の左辺 D_μF^{iμν} の枠での成分（定義） -/
noncomputable def ymT (g A : Fin 4 → Fin 4 → ℝ → S3 → ℂ) (i ν : Fin 4) (η : ℝ) (p : S3) : ℂ :=
  ymR (1 / 2) (jetOf g η p) (gjetOf A η p) i ν

/-- ゲージ場の族（定義）：A^i_a = al(η) δ^i_a + t φ(η) q_ia、A^i_0 = 0 -/
noncomputable def gauge (al φ : ℝ → ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (t : ℂ) (i μ : Fin 4) (η : ℝ) (p : S3) : ℂ :=
  al η * (de i μ : ℂ) + t * (φ η * emb q i μ p)

section family

variable {al al1 al2 φ φ1 φ2 : ℝ → ℂ} {q : Fin 3 → Fin 3 → S3 → ℂ}

theorem gauge_eq (al φ : ℝ → ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (t : ℂ) (i μ : Fin 4) :
    gauge al φ q t i μ = fl (fun s => al s * (de i μ : ℂ)) (fun s => t * φ s) (emb q i μ) := by
  funext η p
  show al η * (de i μ : ℂ) + t * (φ η * emb q i μ p) = al η * (de i μ : ℂ) + t * φ η * emb q i μ p
  ring

/-- 種類：定理。ゲージ場の族の成分と、枠での 1 階・2 階の微分は `FrameEin.pa` のデータ -/
theorem gjet_pa (H : IsTT q) {η : ℝ} (ha : ∀ᶠ s in nhds η, HasDerivAt al (al1 s) s) (ha1 : HasDerivAt al1 (al2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hh1 : HasDerivAt φ1 (φ2 η) η) (t : ℂ) (p : S3) :
    let B := pa (al η) (al1 η) (al2 η) t (fun m => φ η * cm q m p) (dD (φ η) (φ1 η) q p) (dDD (φ η) (φ1 η) (φ2 η) q p)
    (∀ i μ, (gjetOf (gauge al φ q t) η p).A i μ = B.A i μ) ∧ (∀ k i μ, (gjetOf (gauge al φ q t) η p).dA k i μ = B.dA k i μ) ∧
      ∀ k l i μ, (gjetOf (gauge al φ q t) η p).ddA k l i μ = B.ddA k l i μ := by
  intro B
  have hP : ∀ i j, sy (fun m => φ η * cm q m p) i j = φ η * emb q i j p := fun i j =>
    sy_map (fun f : S3 → ℂ => φ η * f p) (mul_zero _) (cm q) i j
  have hD0 : ∀ i j, sy (dD (φ η) (φ1 η) q p 0) i j = φ1 η * emb q i j p := fun i j =>
    sy_map (fun f : S3 → ℂ => φ1 η * f p) (mul_zero _) (cm q) i j
  have hDc : ∀ c i j, sy (dD (φ η) (φ1 η) q p (Fin.succ c)) i j = φ η * Xd c (emb q i j) p := fun c i j =>
    sy_map (fun f : S3 → ℂ => φ η * Xd c f p) (by show φ η * Xd c (0 : S3 → ℂ) p = 0; rw [Xd_zero, mul_zero]) (cm q) i j
  have h00 : ∀ i j, sy (dDD (φ η) (φ1 η) (φ2 η) q p 0 0) i j = φ2 η * emb q i j p := fun i j =>
    sy_map (fun f : S3 → ℂ => φ2 η * f p) (mul_zero _) (cm q) i j
  have h0c : ∀ c i j, sy (dDD (φ η) (φ1 η) (φ2 η) q p 0 (Fin.succ c)) i j = φ1 η * Xd c (emb q i j) p := fun c i j =>
    sy_map (fun f : S3 → ℂ => φ1 η * Xd c f p) (by show φ1 η * Xd c (0 : S3 → ℂ) p = 0; rw [Xd_zero, mul_zero]) (cm q) i j
  have hc0 : ∀ c i j, sy (dDD (φ η) (φ1 η) (φ2 η) q p (Fin.succ c) 0) i j = φ1 η * Xd c (emb q i j) p := fun c i j =>
    sy_map (fun f : S3 → ℂ => φ1 η * Xd c f p) (by show φ1 η * Xd c (0 : S3 → ℂ) p = 0; rw [Xd_zero, mul_zero]) (cm q) i j
  have hcd : ∀ c d i j, sy (dDD (φ η) (φ1 η) (φ2 η) q p (Fin.succ c) (Fin.succ d)) i j = φ η * Xd c (Xd d (emb q i j)) p :=
    fun c d i j => sy_map (fun f : S3 → ℂ => φ η * Xd c (Xd d f) p)
      (by show φ η * Xd c (Xd d (0 : S3 → ℂ)) p = 0; rw [XXd_zero, mul_zero]) (cm q) i j
  have haη := ha.self_of_nhds
  have hhη := hh.self_of_nhds
  have a0 : ∀ (i j : Fin 4) (s : ℝ), HasDerivAt al (al1 s) s →
      HasDerivAt (fun s => al s * (de i j : ℂ)) (al1 s * (de i j : ℂ)) s := fun i j s k => k.mul_const _
  have a1 : ∀ i j : Fin 4, HasDerivAt (fun s => al1 s * (de i j : ℂ)) (al2 η * (de i j : ℂ)) η := fun i j => ha1.mul_const _
  have b0 : ∀ s, HasDerivAt φ (φ1 s) s → HasDerivAt (fun s => t * φ s) (t * φ1 s) s := fun s l => l.const_mul t
  have b1 : HasDerivAt (fun s => t * φ1 s) (t * φ2 η) η := hh1.const_mul t
  have z0 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 η := hasDerivAt_const η 0
  have ev : ∀ i j, ∀ᶠ s in nhds η, ∀ p, Ed 0 (fl (fun s => al s * (de i j : ℂ)) (fun s => t * φ s) (emb q i j)) s p
      = fl (fun s => al1 s * (de i j : ℂ)) (fun s => t * φ1 s) (emb q i j) s p := fun i j =>
    (ha.and hh).mono fun s hs p => Ed_fl0 (a0 i j s hs.1) (b0 s hs.2) _ p
  refine ⟨fun i j => ?_, fun k i j => ?_, fun k l i j => ?_⟩
  · show al η * (de i j : ℂ) + t * (φ η * emb q i j p) = al η * (de i j : ℂ) + t * sy (fun m => φ η * cm q m p) i j
    rw [hP]
  · show Ed k (gauge al φ q t i j) η p = (tz k : ℂ) * al1 η * (de i j : ℂ) + t * sy (dD (φ η) (φ1 η) q p k) i j
    rw [gauge_eq]
    refine Fin.cases ?_ (fun c => ?_) k
    · rw [Ed_fl0 (a0 i j η haη) (b0 η hhη), hD0, tz_zero]
      ring
    · rw [Ed_fls (sm_emb H i j), hDc, tz_succ]
      show 0 + t * φ η * Xd c (emb q i j) p = _
      ring
  · show Ed k (Ed l (gauge al φ q t i j)) η p = (tz k : ℂ) * (tz l : ℂ) * al2 η * (de i j : ℂ)
      + t * sy (dDD (φ η) (φ1 η) (φ2 η) q p k l) i j
    rw [gauge_eq]
    refine Fin.cases ?_ (fun d => ?_) l
    · refine Fin.cases ?_ (fun c => ?_) k
      · have e : Ed 0 (Ed 0 (fl (fun s => al s * (de i j : ℂ)) (fun s => t * φ s) (emb q i j))) η p
            = Ed 0 (fl (fun s => al1 s * (de i j : ℂ)) (fun s => t * φ1 s) (emb q i j)) η p :=
          Filter.EventuallyEq.deriv_eq ((ev i j).mono fun s hs => hs p)
        rw [e, Ed_fl0 (a1 i j) b1, h00, tz_zero]
        ring
      · have e : Ed (Fin.succ c) (Ed 0 (fl (fun s => al s * (de i j : ℂ)) (fun s => t * φ s) (emb q i j))) η p
            = Ed (Fin.succ c) (fl (fun s => al1 s * (de i j : ℂ)) (fun s => t * φ1 s) (emb q i j)) η p :=
          congrArg (fun F : S3 → ℂ => Xd c F p) (funext (ev i j).self_of_nhds)
        rw [e, Ed_fls (sm_emb H i j), hc0, tz_zero, tz_succ]
        show 0 + t * φ1 η * Xd c (emb q i j) p = _
        ring
    · rw [Ed_fls (sm_emb H i j)]
      refine Fin.cases ?_ (fun c => ?_) k
      · rw [Ed_fl0 z0 (b0 η hhη), h0c, tz_zero, tz_succ]
        ring
      · rw [Ed_fls ((sm_emb H i j).xd d), hcd, tz_succ, tz_succ]
        show 0 + t * φ η * Xd c (Xd d (emb q i j)) p = _
        ring

end family

/-! ### 双対数への移行 -/

/-- ゲージ場の族の 1 次の微分のデータ（定義） -/
noncomputable def dualG (al al1 al2 φ φ1 φ2 : ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (p : S3) : GJet ℂ[ε] :=
  pa (ι al) (ι al1) (ι al2) DualNumber.eps (fun m => ι (φ * cm q m p)) (fun k m => ι (dD φ φ1 q p k m))
    (fun k l m => ι (dDD φ φ1 φ2 q p k l m))

theorem gauge_JG {al al1 al2 φ φ1 φ2 : ℝ → ℂ} {q : Fin 3 → Fin 3 → S3 → ℂ} (H : IsTT q) {η : ℝ}
    (ha : ∀ᶠ s in nhds η, HasDerivAt al (al1 s) s) (ha1 : HasDerivAt al1 (al2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hh1 : HasDerivAt φ1 (φ2 η) η) (p : S3) :
    JG (fun t => gjetOf (gauge al φ q t) η p) (dualG (al η) (al1 η) (al2 η) (φ η) (φ1 η) (φ2 η) q p) := by
  have s : ∀ (c : Fin 6 → ℂ) (i j : Fin 4), J1 (fun _ => sy c i j) (sy (fun m => ι (c m)) i j) := fun c i j => by
    rw [sy_map (fun x => ι x) (map_zero ι) c i j]
    exact J1.inl _
  have c : ∀ x : ℂ, J1 (fun _ => x) (ι x) := J1.inl
  have k := fun t => gjet_pa H ha ha1 hh hh1 t p
  refine ⟨fun i μ => ?_, fun n i μ => ?_, fun n l i μ => ?_⟩
  · rw [funext fun t => (k t).1 i μ]
    exact ((c _).mul (J1.int _)).add (J1.id.mul (s _ i μ))
  · rw [funext fun t => (k t).2.1 n i μ]
    exact (((J1.int _).mul (c _)).mul (J1.int _)).add (J1.id.mul (s _ i μ))
  · rw [funext fun t => (k t).2.2 n l i μ]
    exact ((((J1.int _).mul (J1.int _)).mul (c _)).mul (J1.int _)).add (J1.id.mul (s _ i μ))

theorem rotL_map {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B) (D : Fin 4 → Fin 6 → A) (m : Fin 6) :
    rotL (fun k m => F (D k m)) m = F (rotL D m) := by
  rcases fin6 m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [frame_ein, map_sub]

theorem yml_map {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B) (al al1 al2 : A) (P : Fin 6 → A) (D : Fin 4 → Fin 6 → A)
    (Q : Fin 6 → A) (G : Fin 4 → Fin 6 → A) (GG : Fin 4 → Fin 4 → Fin 6 → A) (m : Fin 6) :
    yml (F al) (F al1) (F al2) (fun m => F (P m)) (fun k m => F (D k m)) (fun m => F (Q m)) (fun k m => F (G k m))
      (fun k l m => F (GG k l m)) m = F (yml al al1 al2 P D Q G GG m) := by
  unfold yml
  rw [rotL_map, rotL_map]
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]

theorem ymb_map {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B) (al al2 : A) : ymb (F al) (F al2) = F (ymb al al2) := by
  unfold ymb
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]

section main

variable {U U1 U2 h h1 h2 al al1 al2 φ φ1 φ2 : ℝ → ℂ} {q : Fin 3 → Fin 3 → S3 → ℂ}

/-- 種類：定理（重）。Yang–Mills の左辺の t = 0 での値と微分（ゲージの添字 i = 1, 2, 3）：
    値は U⁻²(f″ − 2f(1 − f²))δ^iν、微分は −U⁻²(yml)_iν、ν = 0 の微分は 0 -/
theorem ymT_deriv (H : IsTT q) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0)
    (ha : ∀ᶠ s in nhds η, HasDerivAt al (al1 s) s) (ha1 : HasDerivAt al1 (al2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) (p : S3) (i ν : Fin 4) (hi : i ≠ 0) :
    ymT (metric U h q 0) (gauge al φ q 0) i ν η p = (U η)⁻¹ * (U η)⁻¹ * ymb (al η) (al2 η) * (de i ν : ℂ) ∧
      HasDerivAt (fun t => ymT (metric U h q t) (gauge al φ q t) i ν η p)
        (-((U η)⁻¹ * (U η)⁻¹ * sy (yml (al η) (al1 η) (al2 η) (fun m => h η * cm q m p) (dD (h η) (h1 η) q p)
          (fun m => φ η * cm q m p) (dD (φ η) (φ1 η) q p) (dDD (φ η) (φ1 η) (φ2 η) q p)) i ν)) 0 := by
  haveI cd : Ctx (ι (U η)) (ι (U η)⁻¹) (DualNumber.eps : ℂ[ε]) (ι (1 / 2)) := ctx_dual hη
  have k := J1_ymR (metric_JJ H hU hU1 hh hh1 hη p) (gauge_JG H ha ha1 hp hp1 p) (1 / 2) i ν
  have r := ttrel_map ι (ttrel H (h η) (h1 η) (h2 η) p)
  have s := ttrel_map ι (ttrel H (φ η) (φ1 η) (φ2 η) p)
  have e := ym_all (U := ι (U η)) (Ui := ι (U η)⁻¹) (U1 := ι (U1 η)) (U2 := ι (U2 η)) (e := (DualNumber.eps : ℂ[ε]))
    (hf := ι (1 / 2)) (al := ι (al η)) (al1 := ι (al1 η)) (al2 := ι (al2 η)) r s i ν hi
  rw [ymb_map, funext fun m => yml_map ι (al η) (al1 η) (al2 η) (fun m => h η * cm q m p) (dD (h η) (h1 η) q p)
    (fun m => φ η * cm q m p) (dD (φ η) (φ1 η) q p) (dDD (φ η) (φ1 η) (φ2 η) q p) m, sy_map (fun x => ι x) (map_zero ι)] at e
  have k' : J1 (fun t => ymT (metric U h q t) (gauge al φ q t) i ν η p) _ := e ▸ k
  have f1 : ∀ (z : ℤ) (u a b : ℂ), (ι u * ι u * ι a * (z : ℂ[ε]) - DualNumber.eps * (ι u * ι u * ι b)).fst = u * u * a * (z : ℂ) :=
    fun z u a b => by
      simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, DualNumber.fst_eps, ι_apply,
        TrivSqZeroExt.fst_inl]
      ring
  have f2 : ∀ (z : ℤ) (u a b : ℂ), (ι u * ι u * ι a * (z : ℂ[ε]) - DualNumber.eps * (ι u * ι u * ι b)).snd = -(u * u * b) :=
    fun z u a b => by
      simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_intCast,
        TrivSqZeroExt.fst_intCast, DualNumber.fst_eps, DualNumber.snd_eps, ι_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
      ring
  exact ⟨k'.1.trans (f1 _ _ _ _), k'.2.congr_deriv (f2 _ _ _ _)⟩

/-- 回転 D の 6 成分 -/
theorem rotL_cm (H : IsTT q) (x x1 : ℂ) (p : S3) :
    rotL (dD x x1 q p) 0 = x * dT q 0 0 p ∧ rotL (dD x x1 q p) 1 = x * dT q 0 1 p ∧ rotL (dD x x1 q p) 2 = x * dT q 0 2 p ∧
      rotL (dD x x1 q p) 3 = x * dT q 1 1 p ∧ rotL (dD x x1 q p) 4 = x * dT q 1 2 p ∧ rotL (dD x x1 q p) 5 = x * dT q 2 2 p := by
  have s10 := H.symm 1 0
  have s20 := H.symm 2 0
  have s21 := H.symm 2 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dT0, s20, s10]
    show x * Xd 1 (q 0 2) p - x * Xd 2 (q 0 1) p = _
    ring
  · rw [dT0, s21]
    show x * Xd 1 (q 1 2) p - x * Xd 2 (q 1 1) p = _
    ring
  · rw [dT0]
    show x * Xd 1 (q 2 2) p - x * Xd 2 (q 1 2) p = _
    ring
  · rw [dT1, s21]
    show x * Xd 2 (q 0 1) p - x * Xd 0 (q 1 2) p = _
    ring
  · rw [dT1]
    show x * Xd 2 (q 0 2) p - x * Xd 0 (q 2 2) p = _
    ring
  · rw [dT2]
    show x * Xd 0 (q 1 2) p - x * Xd 1 (q 0 2) p = _
    ring

/-- 種類：定理。Cq = cq のとき、1 次の式は q の定数倍：
    (yml)_ia = [φ″ + (c² + 2cf + 1)φ + (f″h + f′h′) + (f² − 1)(c + f)h] q_ia、al = −(1 + f)、al1 = −f′、al2 = −f″ -/
theorem yml_succ {c : ℂ} (hq : q ∈ eigC c) (f f1 f2 h h1 φ φ1 φ2 : ℂ) (p : S3) (a b : Fin 3) :
    sy (yml (-(1 + f)) (-f1) (-f2) (fun m => h * cm q m p) (dD h h1 q p) (fun m => φ * cm q m p) (dD φ φ1 q p) (dDD φ φ1 φ2 q p))
        a.succ b.succ
      = (φ2 + (c ^ 2 + 2 * c * f + 1) * φ + (f2 * h + f1 * h1) + (f ^ 2 - 1) * (c + f) * h) * q a b p := by
  have H := hq.1
  have key : ∀ (m : Fin 6) (a b : Fin 3), cm q m = q a b → rotL (dD h h1 q p) m = h * dT q a b p →
      rotL (dD φ φ1 q p) m = φ * dT q a b p →
      yml (-(1 + f)) (-f1) (-f2) (fun m => h * cm q m p) (dD h h1 q p) (fun m => φ * cm q m p) (dD φ φ1 q p) (dDD φ φ1 φ2 q p) m
        = (φ2 + (c ^ 2 + 2 * c * f + 1) * φ + (f2 * h + f1 * h1) + (f ^ 2 - 1) * (c + f) * h) * q a b p := by
    intro m a b hm e1 e2
    have l := eigC_lap hq a b p
    rw [lap_three] at l
    unfold yml
    rw [e1, e2, eigC_dT hq]
    show φ2 * cm q m p - (φ * Xd 0 (Xd 0 (cm q m)) p + φ * Xd 1 (Xd 1 (cm q m)) p + φ * Xd 2 (Xd 2 (cm q m)) p)
      + 4 * (φ * ((c - 3) * q a b p)) + 10 * (φ * cm q m p) - 2 * (1 + -(1 + f)) * (φ * ((c - 3) * q a b p) + 3 * (φ * cm q m p))
      - -f2 * (h * cm q m p) - -f1 * (h1 * cm q m p)
      + ((1 + -(1 + f)) * (1 + -(1 + f)) - 1) * (h * ((c - 3) * q a b p) + (2 - -(1 + f)) * (h * cm q m p)) = _
    rw [hm]
    linear_combination (-φ) * l
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := rotL_cm H h h1 p
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := rotL_cm H φ φ1 p
  have t : ∀ a b, dT q a b p = dT q b a p := fun a b => congrFun ((dT_tt H).symm a b) p
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
  · exact key 0 0 0 rfl u0 v0
  · exact key 1 0 1 rfl u1 v1
  · exact key 2 0 2 rfl u2 v2
  · exact key 1 1 0 (H.symm 0 1) (by rw [u1, t]) (by rw [v1, t])
  · exact key 3 1 1 rfl u3 v3
  · exact key 4 1 2 rfl u4 v4
  · exact key 2 2 0 (H.symm 0 2) (by rw [u2, t]) (by rw [v2, t])
  · exact key 4 2 1 (H.symm 1 2) (by rw [u4, t]) (by rw [v4, t])
  · exact key 5 2 2 rfl u5 v5

variable {f f1 f2 : ℝ → ℂ}

/-- 種類：定理（重、ゲージ場の線形化した方程式）。Cq = cq の TT テンソル q、計量 U(−dη² + (δ + t h q)θθ)、
    ゲージ場 A^i = −(1 + f)θ^i + t φ q_ia θ^a について、Yang–Mills の左辺 D_μF^{iμν} の d/dt|₀ は、ν = 0（Gauss の拘束）で 0、
    空間成分で −U⁻²[φ″ + (c² + 2cf + 1)φ + (f″h + f′h′) + (f² − 1)(c + f)h] q_ia -/
theorem ym_tensor {c : ℂ} (hq : q ∈ eigC c) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0)
    (hf : ∀ᶠ s in nhds η, HasDerivAt f (f1 s) s) (hf1 : HasDerivAt f1 (f2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) (p : S3) (a : Fin 3) :
    HasDerivAt (fun t => ymT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) a.succ 0 η p) 0 0 ∧
      ∀ b : Fin 3, HasDerivAt (fun t => ymT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) a.succ b.succ η p)
        (-((U η)⁻¹ * (U η)⁻¹ * ((φ2 η + (c ^ 2 + 2 * c * f η + 1) * φ η + (f2 η * h η + f1 η * h1 η)
          + (f η ^ 2 - 1) * (c + f η) * h η) * q a b p))) 0 := by
  have ha : ∀ᶠ s in nhds η, HasDerivAt (fun s => -(1 + f s)) (-(f1 s)) s := hf.mono fun s k => (k.const_add 1).neg
  have ha1 : HasDerivAt (fun s => -(f1 s)) ((fun s => -(f2 s)) η) η := hf1.neg
  have k := fun ν => (ymT_deriv (al2 := fun s => -(f2 s)) hq.1 hU hU1 hh hh1 hη ha ha1 hp hp1 p a.succ ν (Fin.succ_ne_zero a)).2
  constructor
  · refine (k 0).congr_deriv ?_
    have z : ∀ x : Fin 6 → ℂ, sy x a.succ 0 = 0 := fun x => by rcases fin3 a with rfl | rfl | rfl <;> rfl
    rw [z, mul_zero, neg_zero]
  · intro b
    exact (k b.succ).congr_deriv (by rw [yml_succ hq])

/-- 種類：定理（重）。q ≠ 0 のとき、線形化した Yang–Mills 方程式が全成分で成り立つ
    ⇔ φ″ + (c² + 2cf + 1)φ + (f″h + f′h′) + (f² − 1)(c + f)h = 0 -/
theorem ym_tensor_iff {c : ℂ} (hq : q ∈ eigC c) (hne : ∃ a b p, q a b p ≠ 0) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s)
    (hU1 : HasDerivAt U1 (U2 η) η) (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0)
    (hf : ∀ᶠ s in nhds η, HasDerivAt f (f1 s) s) (hf1 : HasDerivAt f1 (f2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) :
    (∀ (a : Fin 3) (ν : Fin 4) (p : S3),
      HasDerivAt (fun t => ymT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) a.succ ν η p) 0 0)
      ↔ φ2 η + (c ^ 2 + 2 * c * f η + 1) * φ η + (f2 η * h η + f1 η * h1 η) + (f η ^ 2 - 1) * (c + f η) * h η = 0 := by
  constructor
  · intro K
    obtain ⟨a, b, p, hn⟩ := hne
    have k := ((ym_tensor hq hU hU1 hh hh1 hη hf hf1 hp hp1 p a).2 b).unique (K a b.succ p)
    have k2 := (mul_eq_zero.mp (neg_eq_zero.mp k)).resolve_left (mul_ne_zero (inv_ne_zero hη) (inv_ne_zero hη))
    exact (mul_eq_zero.mp k2).resolve_right hn
  · intro z a ν p
    obtain ⟨k0, k⟩ := ym_tensor hq hU hU1 hh hh1 hη hf hf1 hp hp1 p a
    refine Fin.cases k0 (fun b => ?_) ν
    exact (k b).congr_deriv (by rw [z, zero_mul, mul_zero, neg_zero])

end main

end CFT.GaugePert
