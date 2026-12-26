import CFT.Quantum.MeronFields

/-!
# S³ の上の実際の関数の空間でのメロンのスペクトル（V.7′ の部品）

最高の重さの関数 q_m = z₁^m z₂^{k−m} から f でつくる k + 1 次元の空間 V_{k,m} は `Level` で、V_{k,m} ⊗ 随伴表現は su(2) 値の関数の空間に
X_a・[e_a, ·] と両立して埋め込まれる。よって `scalar_spectrum`・`vector_spectrum` の固有ベクトルは、作用の二次の変分の作用素
L₀（`l0`）・L₁（`l1`, `l2`, `l3`）の実際の固有関数になる。
-/

open TensorProduct

namespace CFT.MeronLevels

open CFT.MeronFields CFT.MeronSpectrum CFT.Sl2Strings CFT.MeronAction

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- V_{k,m}（定義）：f^i q_m（i = 0, …, k）の張る空間 -/
noncomputable def Vk (k m : ℕ) : Submodule ℂ F := Submodule.span ℂ (Set.range fun i : Fin (k + 1) => (fF ^ (i : ℕ)) (qq k m))

variable {k m : ℕ}

theorem mem_Vk {i : ℕ} (hi : i ≤ k) : (fF ^ i) (qq k m) ∈ Vk k m := Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩

theorem map_Vk (T : Module.End ℂ F) (h : ∀ i, i ≤ k → T ((fF ^ i) (qq k m)) ∈ Vk k m) : ∀ v ∈ Vk k m, T v ∈ Vk k m := fun v hv => by
  have : Vk k m ≤ (Vk k m).comap T := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i (by omega))
  exact this hv

theorem f_Vk (hm : m ≤ k) : ∀ v ∈ Vk k m, fF v ∈ Vk k m := map_Vk _ fun i hi => by
  rw [← LinearMap.mul_apply, ← pow_succ']
  rcases Nat.lt_or_ge i k with h | h
  · exact mem_Vk h
  · obtain rfl : i = k := le_antisymm hi h
    rw [f_top (qq_prim hm)]; exact Submodule.zero_mem _

theorem h_Vk (hm : m ≤ k) : ∀ v ∈ Vk k m, hF v ∈ Vk k m := map_Vk _ fun i hi => by
  rw [show hF ((fF ^ i) (qq k m)) = _ from string_h (su2_rep XF_su2) (qq_prim hm) i]
  exact Submodule.smul_mem _ _ (mem_Vk hi)

theorem e_Vk (hm : m ≤ k) : ∀ v ∈ Vk k m, eF v ∈ Vk k m := map_Vk _ fun i hi => by
  rcases i with _ | i
  · rw [pow_zero, LinearMap.one_apply, (qq_prim hm).ev]; exact Submodule.zero_mem _
  · rw [show eF ((fF ^ (i + 1)) (qq k m)) = _ from string_e (su2_rep XF_su2) (qq_prim hm) i]
    exact Submodule.smul_mem _ _ (mem_Vk (by omega))

theorem X_Vk (hm : m ≤ k) (a : Fin 3) : ∀ v ∈ Vk k m, XF a v ∈ Vk k m := fun v hv => by
  have he := e_Vk hm v hv
  have hf := f_Vk hm v hv
  have hh' := h_Vk hm v hv
  have I2 := Complex.I_mul_I
  fin_cases a
  · have : XF 0 v = (-Complex.I) • (eF v + fF v) := by
      simp only [eF, fF, ee, ff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_add, smul_sub, smul_smul]
      rw [show -Complex.I * (Complex.I / 2) = 1 / 2 by linear_combination (-(1 / 2) : ℂ) * I2]
      module
    show XF 0 v ∈ _
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ he hf)
  · have : XF 1 v = fF v - eF v := by
      simp only [eF, fF, ee, ff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      module
    show XF 1 v ∈ _
    rw [this]; exact Submodule.sub_mem _ hf he
  · have : XF 2 v = (-Complex.I) • hF v := by
      simp only [hF, hh, LinearMap.smul_apply, smul_smul]
      rw [show -Complex.I * Complex.I = 1 by linear_combination (-1 : ℂ) * I2, one_smul]
    show XF 2 v ∈ _
    rw [this]; exact Submodule.smul_mem _ _ hh'

/-- 座標 ι（定義）：c ↦ Σ c_i f^i q_m -/
noncomputable def iota (k m : ℕ) : (Fin (k + 1) → ℂ) →ₗ[ℂ] F := Fintype.linearCombination ℂ ℂ fun i : Fin (k + 1) => (fF ^ (i : ℕ)) (qq k m)

theorem iota_apply (c : Fin (k + 1) → ℂ) : iota k m c = ∑ i, c i • (fF ^ (i : ℕ)) (qq k m) := Fintype.linearCombination_apply _ _ _

theorem iota_mem {x : F} : x ∈ Vk k m ↔ ∃ c, iota k m c = x := by
  simp only [iota_apply]; exact mem_span_range_iff_exists_fun ℂ

theorem iota_inj (hm : m ≤ k) : Function.Injective (iota k m) := by
  have li : LinearIndependent ℂ fun i : Fin (k + 1) => (fF ^ (i : ℕ)) (qq k m) :=
    Module.End.eigenvectors_linearIndependent' hF (fun i : Fin (k + 1) => (k : ℂ) - 2 * ((i : ℕ) : ℂ))
      (fun i j hij => by
        have : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := mul_left_cancel₀ (two_ne_zero (α := ℂ)) (sub_right_injective hij)
        exact Fin.ext (by exact_mod_cast this)) _
      (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (string_h (su2_rep XF_su2) (qq_prim hm) i), string_ne (su2_rep XF_su2) (qq_prim hm) (by omega)⟩)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [iota_apply] at hc
  exact funext (Fintype.linearIndependent_iff.mp li c hc)

theorem X_ex (hm : m ≤ k) (a : Fin 3) (v : Fin (k + 1) → ℂ) : ∃ w, iota k m w = XF a (iota k m v) :=
  iota_mem.mp (X_Vk hm a _ (iota_mem.mpr ⟨v, rfl⟩))

/-- V_{k,m} の座標での X_a（定義） -/
noncomputable def XV (hm : m ≤ k) (a : Fin 3) : Module.End ℂ (Fin (k + 1) → ℂ) where
  toFun v := (X_ex hm a v).choose
  map_add' v w := iota_inj hm (by
    rw [(X_ex hm a (v + w)).choose_spec, map_add, map_add, map_add, (X_ex hm a v).choose_spec, (X_ex hm a w).choose_spec])
  map_smul' c v := iota_inj hm (by
    rw [(X_ex hm a (c • v)).choose_spec, RingHom.id_apply, _root_.map_smul, _root_.map_smul, _root_.map_smul, (X_ex hm a v).choose_spec])

theorem XV_coe (hm : m ≤ k) (a : Fin 3) (v : Fin (k + 1) → ℂ) : iota k m (XV hm a v) = XF a (iota k m v) := (X_ex hm a v).choose_spec

/-- 定理（重・主）：V_{k,m} は水準 k の空間（次元 k + 1、最高の重さ k） -/
theorem level (hm : m ≤ k) : Level (XV hm 0) (XV hm 1) (XV hm 2) k where
  su2 := by
    have h : ∀ a b c : Fin 3, XF a * XF b - XF b * XF a = 2 * XF c → XV hm a * XV hm b - XV hm b * XV hm a = 2 * XV hm c := fun a b c e =>
      LinearMap.ext fun v => iota_inj hm (by
        have := LinearMap.congr_fun e (iota k m v)
        simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end] at this
        have t : (2 * XV hm c : Module.End ℂ (Fin (k + 1) → ℂ)) v = (2 : ℂ) • XV hm c v := two_end _
        rw [t, LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.mul_apply, map_sub, _root_.map_smul, XV_coe, XV_coe, XV_coe, XV_coe, XV_coe]
        exact this)
    exact ⟨h _ _ _ XF_su2.r12, h _ _ _ XF_su2.r23, h _ _ _ XF_su2.r31⟩
  dim := by simp
  prim := by
    have P := qq_prim hm
    have hq : qq k m ∈ Vk k m := by simpa using mem_Vk (k := k) (m := m) (Nat.zero_le k)
    obtain ⟨x, hx⟩ := iota_mem.mp hq
    refine ⟨x, fun h => P.ne (by rw [← hx, h, map_zero]), iota_inj hm ?_, iota_inj hm ?_⟩
    · have := P.hv
      rw [← hx] at this
      rw [_root_.map_smul, ← this]
      simp only [hh, LinearMap.smul_apply, _root_.map_smul, XV_coe]
    · have := P.ev
      rw [← hx] at this
      rw [map_zero, ← this]
      simp only [ee, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, _root_.map_smul, XV_coe]

/-! ### 埋め込み -/

section embed
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 埋め込み j（定義）：v ⊗ t ↦ (t_i v)_i -/
noncomputable def jj (ι : V →ₗ[ℂ] F) : V ⊗[ℂ] T3 →ₗ[ℂ] Nf :=
  (ι.compLeft (Fin 3)) ∘ₗ (TensorProduct.piScalarRight ℂ ℂ V (Fin 3)).toLinearMap

theorem jj_tmul (ι : V →ₗ[ℂ] F) (v : V) (t : T3) (i : Fin 3) : jj ι (v ⊗ₜ t) i = t i • (ι v) := by
  simp [jj, TensorProduct.piScalarRight, LinearMap.compLeft_apply]

theorem jj_inj (ι : V →ₗ[ℂ] F) (hι : Function.Injective ι) : Function.Injective (jj ι) := by
  have h : Function.Injective (ι.compLeft (Fin 3)) := fun f g e => funext fun i => hι (congrFun e i)
  exact h.comp (TensorProduct.piScalarRight ℂ ℂ V (Fin 3)).injective

theorem jj_X (ι : V →ₗ[ℂ] F) (Y : Module.End ℂ V) (a : Fin 3) (hY : ∀ v : V, ι (Y v) = XF a (ι v)) (z : V ⊗[ℂ] T3) :
    jj ι (Y.rTensor T3 z) = (XF a).compLeft (Fin 3) (jj ι z) := by
  induction z with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul v t =>
    funext i
    rw [LinearMap.rTensor_tmul, jj_tmul, LinearMap.compLeft_apply, Function.comp_apply, jj_tmul, _root_.map_smul, hY]

theorem jj_ad (ι : V →ₗ[ℂ] F) (z : V ⊗[ℂ] T3) : jj ι (ad1.lTensor V z) = s3.br s3.e1 (jj ι z) ∧ jj ι (ad2.lTensor V z) = s3.br s3.e2 (jj ι z)
    ∧ jj ι (ad3.lTensor V z) = s3.br s3.e3 (jj ι z) := by
  induction z with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp.1, hq.1, hp.2.1, hq.2.1, hp.2.2, hq.2.2, and_self]
  | tmul v t =>
    refine ⟨?_, ?_, ?_⟩ <;>
    · show _ = brN _ _
      rw [LinearMap.lTensor_tmul, brN_apply]
      funext i
      rw [jj_tmul]
      fin_cases i <;> simp [s3, jj_tmul, ad1_apply, ad2_apply, ad3_apply, oneF_mul, smul_smul] <;> exact Subtype.ext (funext fun p => neg_mul _ _)

/-- 六つの作用素からつくる 4L₁ の成分（定義、`L1mat` と同じ形） -/
def L1gen {N : Type*} [AddCommGroup N] [Module ℂ N] (X1 X2 X3 A1 A2 A3 : Module.End ℂ N) (d c : Fin 3) : Module.End ℂ N :=
  sqE (curlE X1 X2 X3 A1 A2 A3) d c - gradDiv X1 X2 X3 A1 A2 A3 d c + curvF X1 X2 X3 A1 A2 A3 d c

/-- 補題（中）：六つの作用素と両立する写像は 4L₁ とも両立する -/
theorem L1gen_comm {N M : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup M] [Module ℂ M] {X1 X2 X3 A1 A2 A3 : Module.End ℂ N}
    {Y1 Y2 Y3 B1 B2 B3 : Module.End ℂ M} (j : N →ₗ[ℂ] M) (h1 : ∀ z, j (X1 z) = Y1 (j z)) (h2 : ∀ z, j (X2 z) = Y2 (j z)) (h3 : ∀ z, j (X3 z) = Y3 (j z))
    (g1 : ∀ z, j (A1 z) = B1 (j z)) (g2 : ∀ z, j (A2 z) = B2 (j z)) (g3 : ∀ z, j (A3 z) = B3 (j z)) (d c : Fin 3) (z : N) :
    j (L1gen X1 X2 X3 A1 A2 A3 d c z) = L1gen Y1 Y2 Y3 B1 B2 B3 d c (j z) := by
  fin_cases d <;> fin_cases c <;>
    simp [L1gen, sqE, curlE, gradDiv, curvF, two_app, four_app, h1, h2, h3, g1, g2, g3]

/-- 補題（中）：su(2) 値の関数の空間での関係 -/
theorem s3_rel : Su2 s3.X1 s3.X2 s3.X3 ∧ Su2 (s3.br s3.e1 : Module.End ℂ Nf) (s3.br s3.e2) (s3.br s3.e3) ∧
    (∀ (a : Fin 3) (u v : Nf), (XF a).compLeft (Fin 3) (brN u v) = brN ((XF a).compLeft (Fin 3) u) v + brN u ((XF a).compLeft (Fin 3) v)) := by
  refine ⟨?_, ?_, fun a u v => ?_⟩
  · have h : ∀ a b c : Fin 3, XF a * XF b - XF b * XF a = 2 * XF c → ((XF a).compLeft (Fin 3) : Module.End ℂ Nf) * (XF b).compLeft (Fin 3)
        - (XF b).compLeft (Fin 3) * (XF a).compLeft (Fin 3) = 2 * (XF c).compLeft (Fin 3) := fun a b c e =>
      LinearMap.ext fun f => funext fun i => by
        have := LinearMap.congr_fun e (f i)
        have t : (2 * (XF c).compLeft (Fin 3) : Module.End ℂ Nf) f = (2 : ℂ) • (XF c).compLeft (Fin 3) f := two_end _
        rw [t]
        simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end] at this
        exact this
    exact ⟨h _ _ _ XF_su2.r12, h _ _ _ XF_su2.r23, h _ _ _ XF_su2.r31⟩
  · -- ヤコビ恒等式
    have h : ∀ (x y z : Nf), brN x y = (2 : ℂ) • z → (brN x : Module.End ℂ Nf) * brN y - (brN y : Module.End ℂ Nf) * brN x = 2 * brN z := fun x y z e =>
      LinearMap.ext fun u => by
        have t : (2 * brN z : Module.End ℂ Nf) u = (2 : ℂ) • brN z u := two_end _
        rw [t, ← LinearMap.smul_apply, ← map_smul, ← e]
        show brN x (brN y u) - brN y (brN x u) = brN (brN x y) u
        simp only [brN_apply]
        funext i
        fin_cases i <;> refine Subtype.ext (funext fun p => ?_) <;> simp [mulF_apply] <;> ring
    exact ⟨h _ _ _ s3.br12, h _ _ _ s3.br23, h _ _ _ s3.br31⟩
  · rw [brN_apply, brN_apply, brN_apply]
    funext i
    fin_cases i <;> simp [LinearMap.compLeft_apply, XF_mul] <;> module

/-- 固有値（定義） -/
noncomputable def ev (k n : ℕ) : ℂ := (k : ℂ) * (k + 2) / 2 + (n : ℂ) * (n + 2) / 2 - 2

/-- 補題（中）：X_a は定数の切断との括弧と可換 -/
theorem s3_comm (a : Fin 3) (x : Nf) (hx : (XF a).compLeft (Fin 3) x = 0) (u : Nf) : (XF a).compLeft (Fin 3) (brN x u) = brN x ((XF a).compLeft (Fin 3) u) := by
  rw [s3_rel.2.2 a x u, hx, map_zero, LinearMap.zero_apply, zero_add]

/-- 補題（中）：4L₁ の行列の作用 -/
theorem s3_act (a1 a2 a3 : Nf) : act (L1gen s3.X1 s3.X2 s3.X3 (s3.br s3.e1) (s3.br s3.e2) (s3.br s3.e3)) ![a1, a2, a3]
    = (4 : ℂ) • ![s3.l1 a1 a2 a3, s3.l2 a1 a2 a3, s3.l3 a1 a2 a3] := by
  have c := s3.const
  exact (s3.operators a1 a2 a3).2 s3_rel.1 s3_rel.2.1 (s3_comm 0 _ c.2.1) (s3_comm 1 _ c.2.2.2.1) (s3_comm 1 _ c.2.2.2.2.2.1)
    (s3_comm 2 _ c.2.2.2.2.2.2.2.1) (s3_comm 2 _ c.2.2.2.2.2.2.1) (s3_comm 0 _ c.2.2.1)

/-- 補題（中）：4L₁ の固有ベクトルなら L₁ の固有ベクトル -/
theorem eig_of_act {a1 a2 a3 : Nf} {r : ℂ} (h : act (L1gen s3.X1 s3.X2 s3.X3 (s3.br s3.e1) (s3.br s3.e2) (s3.br s3.e3)) ![a1, a2, a3] = (4 * r) • ![a1, a2, a3]) :
    s3.l1 a1 a2 a3 = r • a1 ∧ s3.l2 a1 a2 a3 = r • a2 ∧ s3.l3 a1 a2 a3 = r • a3 := by
  rw [s3_act, mul_smul] at h
  have h' : ![s3.l1 a1 a2 a3, s3.l2 a1 a2 a3, s3.l3 a1 a2 a3] = r • ![a1, a2, a3] := smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h
  exact ⟨congrFun h' 0, congrFun h' 1, congrFun h' 2⟩

/-- 補題（中）：埋め込みは 4L₁ と両立する -/
theorem jj_act (ι : V →ₗ[ℂ] F) {Y : Fin 3 → Module.End ℂ V} (hY : ∀ a (v : V), ι (Y a v) = XF a (ι v)) (f : Fin 3 → V ⊗[ℂ] T3) :
    act (L1gen s3.X1 s3.X2 s3.X3 (s3.br s3.e1) (s3.br s3.e2) (s3.br s3.e3)) (fun d => jj ι (f d)) = fun d => jj ι (act (L1mat (Y 0) (Y 1) (Y 2)) f d) := by
  funext d
  have cm : ∀ d c (z : V ⊗[ℂ] T3), jj ι (L1mat (Y 0) (Y 1) (Y 2) d c z)
      = L1gen s3.X1 s3.X2 s3.X3 (s3.br s3.e1) (s3.br s3.e2) (s3.br s3.e3) d c (jj ι z) := fun d c z =>
    L1gen_comm (jj ι) (jj_X ι _ 0 (hY 0)) (jj_X ι _ 1 (hY 1)) (jj_X ι _ 2 (hY 2)) (fun z => (jj_ad ι z).1) (fun z => (jj_ad ι z).2.1) (fun z => (jj_ad ι z).2.2) d c z
  rw [act_apply, act_apply, map_add, map_add, cm, cm, cm]

/-- 補題（重）：V が X_a で不変な水準 k の空間のとき、L₁ の固有関数 -/
theorem vector_functions_gen {ι : V →ₗ[ℂ] F} (hι : Function.Injective ι) {Y : Fin 3 → Module.End ℂ V} (hY : ∀ a (v : V), ι (Y a v) = XF a (ι v))
    (H : Level (Y 0) (Y 1) (Y 2) k) : ∃ b : Idx k bv → Fin 3 → Nf, LinearIndependent ℂ b ∧ ∀ j,
    s3.l1 (b j 0) (b j 1) (b j 2) = ev k (wt k bv j) • b j 0 ∧ s3.l2 (b j 0) (b j 1) (b j 2) = ev k (wt k bv j) • b j 1 ∧
    s3.l3 (b j 0) (b j 1) (b j 2) = ev k (wt k bv j) • b j 2 := by
  obtain ⟨B, hB⟩ := vector_spectrum H
  have hJ : Function.Injective ((jj ι).compLeft (Fin 3)) := fun f g e => funext fun i => jj_inj ι hι (congrFun e i)
  refine ⟨fun j d => jj ι (B j d), B.linearIndependent.map' ((jj ι).compLeft (Fin 3)) (LinearMap.ker_eq_bot.mpr hJ), fun j => ?_⟩
  have h4 := hB j
  rw [L1, LinearMap.smul_apply] at h4
  have h5 : act (L1mat (Y 0) (Y 1) (Y 2)) (B j) = (4 * ev k (wt k bv j)) • B j := by
    rw [mul_smul, show ev k (wt k bv j) • B j = _ from h4.symm, smul_smul]; norm_num
  refine eig_of_act ?_
  have e : ![jj ι (B j 0), jj ι (B j 1), jj ι (B j 2)] = fun d => jj ι (B j d) := by funext d; fin_cases d <;> rfl
  rw [e, jj_act ι hY, h5]
  funext d
  rw [Pi.smul_apply, _root_.map_smul, Pi.smul_apply]

/-- 定理（重・主）：実際の固有関数。水準 k と m ≤ k（右の重複 k + 1 個）ごとに、su(2) 値のなめらかな関数の三つ組の独立な族で、
    Yang–Mills の作用の二次の変分の作用素 L₁ の固有関数になるものがある（固有値 ½k(k+2) + ½n(n+2) − 2） -/
theorem vector_functions (hm : m ≤ k) : ∃ b : Idx k bv → Fin 3 → Nf, LinearIndependent ℂ b ∧ ∀ j,
    s3.l1 (b j 0) (b j 1) (b j 2) = ev k (wt k bv j) • b j 0 ∧ s3.l2 (b j 0) (b j 1) (b j 2) = ev k (wt k bv j) • b j 1 ∧
    s3.l3 (b j 0) (b j 1) (b j 2) = ev k (wt k bv j) • b j 2 :=
  vector_functions_gen (iota_inj hm) (XV_coe hm) (level hm)

/-- 補題（重）：V が X_a で不変な水準 k の空間のとき、L₀ の固有関数 -/
theorem scalar_functions_gen {ι : V →ₗ[ℂ] F} (hι : Function.Injective ι) {Y : Fin 3 → Module.End ℂ V} (hY : ∀ a (v : V), ι (Y a v) = XF a (ι v)) (H : Level (Y 0) (Y 1) (Y 2) k) : ∃ b : Idx k (fun _ : Unit => 2) → Nf, LinearIndependent ℂ b ∧ ∀ j,
    s3.l0 (b j) = ev k (wt k (fun _ : Unit => 2) j) • b j := by
  obtain ⟨B, hB⟩ := scalar_spectrum H
  refine ⟨fun j => jj ι (B j), B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (jj_inj ι hι)), fun j => ?_⟩
  have h := congrArg (jj ι) (hB j)
  have e1 : ∀ z, jj ι (E2 (Y 0) ad1 z) = (2 * s3.X1 + s3.br s3.e1) (jj ι z) := fun z => by
    have t : (2 * s3.X1 : Module.End ℂ Nf) (jj ι z) = (2 : ℂ) • s3.X1 (jj ι z) := two_end _
    rw [E2_apply, map_add, _root_.map_smul, jj_X ι _ _ (hY _), (jj_ad ι z).1, LinearMap.add_apply, t]; rfl
  have e2 : ∀ z, jj ι (E2 (Y 1) ad2 z) = (2 * s3.X2 + s3.br s3.e2) (jj ι z) := fun z => by
    have t : (2 * s3.X2 : Module.End ℂ Nf) (jj ι z) = (2 : ℂ) • s3.X2 (jj ι z) := two_end _
    rw [E2_apply, map_add, _root_.map_smul, jj_X ι _ _ (hY _), (jj_ad ι z).2.1, LinearMap.add_apply, t]; rfl
  have e3 : ∀ z, jj ι (E2 (Y 2) ad3 z) = (2 * s3.X3 + s3.br s3.e3) (jj ι z) := fun z => by
    have t : (2 * s3.X3 : Module.End ℂ Nf) (jj ι z) = (2 : ℂ) • s3.X3 (jj ι z) := two_end _
    rw [E2_apply, map_add, _root_.map_smul, jj_X ι _ _ (hY _), (jj_ad ι z).2.2, LinearMap.add_apply, t]; rfl
  simp only [L0, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mul_apply, _root_.map_smul, map_add] at h
  rw [e1, e1, e2, e2, e3, e3] at h
  have h0 := (s3.operators (jj ι (B j)) 0 0).1 (jj ι (B j))
  have h7 : s3.l0 (jj ι (B j)) = (1 / 4 : ℂ) • ((4 : ℂ) • s3.l0 (jj ι (B j))) := by rw [smul_smul]; norm_num
  rw [h7, h0, smul_neg, ← neg_smul]
  exact h

/-- 定理（重・主）：スカラー（a₀ とゴースト）の実際の固有関数 -/
theorem scalar_functions (hm : m ≤ k) : ∃ b : Idx k (fun _ : Unit => 2) → Nf, LinearIndependent ℂ b ∧ ∀ j,
    s3.l0 (b j) = ev k (wt k (fun _ : Unit => 2) j) • b j :=
  scalar_functions_gen (iota_inj hm) (XV_coe hm) (level hm)

end embed

end CFT.MeronLevels
