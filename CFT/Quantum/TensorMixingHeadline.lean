/-
  鍵 K3（XV.10-T の見出し）：帽子の幾何の上の、重力波（TT テンソル）とゲージ場の摂動の混合。

  * `MixingSelection`：表現の分解と選択則。`CoupledTensorModes`：4 次元の Einstein–Yang–Mills の方程式からの連立 2 本。
  * `ParityPullback`：反転 p → p⁻¹ の引き戻しが二つのヘリシティを入れかえる。ここでは三つを結ぶ（`xv10t_headline`）。
  範囲：
  * 摂動は δg = Ω²h q_ab θ^aθ^b、δA = φ q_ia θ^a e_i/2（q は Cq = cq の TT テンソル）。線形化した方程式の全成分がこの形の中で閉じる。
  * 選択則は、回転と可換な線形作用素の全体についての定理。線形化した EYM の作用素が、この形でない一般の摂動の上でも回転と可換なことは
    型に入れていない（連立 2 本はそれを使わず、成分の計算で出している）。
  * ラプス・シフト・δA₀・TT でない部分は、同じ量子数の多重項がないこと（`lower_index_none`）まで。
  * 宇宙項とほかの物質はなし。背景の Yang–Mills の式 f″ = 2f(1 − f²) は `UniformEYM.uniform_eym_iff` にあり、ここでは仮定も結論もしない
    （帽子 f ≡ 0 では自明に成り立つ）。関数は複素数値で、主張は時刻ごと。
  * 引き戻し・ゲージ変換と、`metric`・`gauge` の成分との同定は定義の読み。
  * 線形の運動方程式。2 次の作用と量子化は含まない。モードごとに扱い、無限個のモードの和と展開の完全性は扱わない。
-/
import CFT.Quantum.CoupledTensorModes
import CFT.Quantum.ParityPullback

set_option maxHeartbeats 1000000

namespace CFT.Coupled

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.Mixing CFT.Parity Module

/-- y の微分が y1、y1 の微分が y2（時刻 η、定義） -/
structure Path (y y1 y2 : ℝ → ℂ) (η : ℝ) : Prop where
  d1 : ∀ᶠ s in nhds η, HasDerivAt y (y1 s) s
  d2 : HasDerivAt y1 (y2 η) η

theorem Path.neg {y y1 y2 : ℝ → ℂ} {η : ℝ} (P : Path y y1 y2 η) : Path (fun s => -y s) (fun s => -y1 s) (fun s => -y2 s) η :=
  ⟨P.d1.mono fun _ k => k.neg, P.d2.neg⟩

theorem Path.zero (η : ℝ) : Path (fun _ => 0) (fun _ => 0) (fun _ => 0) η :=
  ⟨Filter.Eventually.of_forall fun s => hasDerivAt_const s 0, hasDerivAt_const η 0⟩

theorem Path.sq {y y1 y2 : ℝ → ℂ} {η : ℝ} (P : Path y y1 y2 η) :
    Path (fun s => y s * y s) (fun s => y1 s * y s + y s * y1 s) (fun s => y2 s * y s + y1 s * y1 s + (y1 s * y1 s + y s * y2 s)) η :=
  ⟨P.d1.mono fun _ k => k.mul k, (P.d2.mul P.d1.self_of_nhds).add (P.d1.self_of_nhds.mul P.d2)⟩

/-- 帽子の Ω = ℓcos η -/
theorem cap_path (l : ℝ) (η : ℝ) : Path (fun s => ((l * Real.cos s : ℝ) : ℂ)) (fun s => ((l * -Real.sin s : ℝ) : ℂ))
    (fun s => ((l * -Real.cos s : ℝ) : ℂ)) η :=
  ⟨Filter.Eventually.of_forall fun s => ((Real.hasDerivAt_cos s).const_mul l).ofReal_comp,
    ((Real.hasDerivAt_sin η).neg.const_mul l).ofReal_comp⟩

variable {h h1 h2 φ φ1 φ2 f f1 f2 O O1 O2 : ℝ → ℂ} {q : T3}

/-- `coupled_equations` を `Path` で書いたもの -/
theorem cpl {U U1 U2 : ℝ → ℂ} {c κ : ℂ} (hq : q ∈ eigC c) (hne : ∃ a b p, q a b p ≠ 0) {η : ℝ} (u : Path U U1 U2 η) (u0 : U η ≠ 0)
    (hh : Path h h1 h2 η) (hf : Path f f1 f2 η) (hp : Path φ φ1 φ2 η) (hbg : BackgroundE κ U h f φ q η) :
    LinearEYM κ U h f φ q η ↔ eqφ c (f η) (f1 η) (f2 η) (h η) (h1 η) (φ η) (φ2 η) = 0 ∧
      eqh c (U1 η / U η) (2 * κ / U η) (f η) (f1 η) (h η) (h1 η) (h2 η) (φ η) (φ1 η) = 0 :=
  coupled_equations (U2 := U2) (h2 := h2) (f2 := f2) (φ2 := φ2) hq hne u.d1 u.d2 hh.d1 hh.d2 u0 hf.d1 hf.d2 hp.d1 hp.d2 hbg

/-- `background_iff` を `Path` で書いたもの -/
theorem bgi {κ : ℂ} (H : IsTT q) {η : ℝ} (o : Path O O1 O2 η) (o0 : O η ≠ 0) (hh : Path h h1 h2 η) (hf : Path f f1 f2 η)
    (hp : Path φ φ1 φ2 η) : BackgroundE κ (fun s => O s * O s) h f φ q η ↔
      O2 η = -O η ∧ O1 η ^ 2 + O η ^ 2 = κ / 2 * (f1 η ^ 2 + (1 - f η ^ 2) ^ 2) :=
  background_iff (O2 := O2) (h2 := h2) (f2 := f2) (φ2 := φ2) H o.d1 o.d2 o0 hh.d1 hh.d2 hf.d1 hf.d2 hp.d1 hp.d2

theorem pull_ne (H : IsTT q) (hne : ∃ a b p, q a b p ≠ 0) : ∃ a b p, pull q a b p ≠ 0 := by
  by_contra k
  push_neg at k
  obtain ⟨a, b, p, z⟩ := hne
  refine z ?_
  rw [← pull_pull H a b p, pull_exp]
  simp only [k, mul_zero, add_zero]

/-- 種類：定理（パリティ）。Cq = cq のとき、背景 (Ω, f) の上の解 (h, φ, q) は、背景 (Ω, −f) の上の解 (h, −φ, Pq) と一対一に対応する。
    Pq は反転による引き戻しで C(Pq) = −c Pq -/
theorem parity_solution {c κ : ℂ} (hq : q ∈ eigC c) (hne : ∃ a b p, q a b p ≠ 0) {η : ℝ} (o : Path O O1 O2 η) (o0 : O η ≠ 0)
    (hh : Path h h1 h2 η) (hf : Path f f1 f2 η) (hp : Path φ φ1 φ2 η) (hbg : BackgroundE κ (fun s => O s * O s) h f φ q η) :
    BackgroundE κ (fun s => O s * O s) h (fun s => -f s) (fun s => -φ s) (pull q) η ∧
      (LinearEYM κ (fun s => O s * O s) h f φ q η ↔
        LinearEYM κ (fun s => O s * O s) h (fun s => -f s) (fun s => -φ s) (pull q) η) := by
  have hb : BackgroundE κ (fun s => O s * O s) h (fun s => -f s) (fun s => -φ s) (pull q) η := by
    rw [bgi (pull_tt hq.1) o o0 hh hf.neg hp.neg]
    have k := (bgi hq.1 o o0 hh hf hp).mp hbg
    refine ⟨k.1, ?_⟩
    rw [k.2]
    ring
  refine ⟨hb, ?_⟩
  rw [cpl hq hne o.sq (mul_ne_zero o0 o0) hh hf hp hbg, cpl (pull_mem hq) (pull_ne hq.1 hne) o.sq (mul_ne_zero o0 o0) hh hf.neg hp.neg hb]
  obtain ⟨p1, p2⟩ := parity_equations c ((O1 η * O η + O η * O1 η) / (O η * O η)) (2 * κ / (O η * O η)) (f η) (f1 η) (f2 η)
    (h η) (h1 η) (h2 η) (φ η) (φ1 η) (φ2 η)
  rw [p1, p2, neg_eq_zero]

/-- 種類：定理（帽子の上の方程式）。Ω = ℓcos η、f = 0、κ = 2ℓ² では、μ = (cos η) h/s、s² = 8 とおくと、線形化した方程式の全成分 ⇔
    φ″ + (c² + 1)φ = bμ、μ″ + (c² + 4/cos²η)μ = bφ、b = sc/cos η。μ″ は (cos η · h/s)″ を a″ = −a で開いた形 -/
theorem cap_equations {c : ℂ} (hq : q ∈ eigC c) (hne : ∃ a b p, q a b p ≠ 0) {l η : ℝ} (hl : l ≠ 0) (hc : Real.cos η ≠ 0)
    (hh : Path h h1 h2 η) (hp : Path φ φ1 φ2 η) {s : ℂ} (hs : s ^ 2 = 8) :
    LinearEYM (2 * (l : ℂ) ^ 2) (fun s => ((l * Real.cos s : ℝ) : ℂ) * ((l * Real.cos s : ℝ) : ℂ)) h (fun _ => 0) φ q η ↔
      φ2 η + (c ^ 2 + 1) * φ η = s * c / (Real.cos η : ℂ) * ((Real.cos η : ℂ) * h η / s) ∧
      (-(Real.cos η : ℂ) * h η + 2 * (-Real.sin η : ℂ) * h1 η + (Real.cos η : ℂ) * h2 η) / s
        + (c ^ 2 + 4 / (Real.cos η : ℂ) ^ 2) * ((Real.cos η : ℂ) * h η / s) = s * c / (Real.cos η : ℂ) * φ η := by
  have a0 : (Real.cos η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have l0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have u0 : ((l * Real.cos η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hl hc)
  have o := (cap_path l η).sq
  have z := Path.zero η
  rw [cpl hq hne o (mul_ne_zero u0 u0) hh z hp
    (cap_background hl hq.1 hc hh.d1 hh.d2 hp.d1 hp.d2)]
  have x : (((l * -Real.sin η : ℝ) : ℂ) * ((l * Real.cos η : ℝ) : ℂ) + ((l * Real.cos η : ℝ) : ℂ) * ((l * -Real.sin η : ℝ) : ℂ))
      / (((l * Real.cos η : ℝ) : ℂ) * ((l * Real.cos η : ℝ) : ℂ)) = 2 * (-Real.sin η : ℂ) / (Real.cos η : ℂ) := by
    rw [div_eq_div_iff (mul_ne_zero u0 u0) a0]
    push_cast
    ring
  have y : 2 * (2 * (l : ℂ) ^ 2) / (((l * Real.cos η : ℝ) : ℂ) * ((l * Real.cos η : ℝ) : ℂ)) = 4 / (Real.cos η : ℂ) ^ 2 := by
    rw [div_eq_div_iff (mul_ne_zero u0 u0) (pow_ne_zero 2 a0)]
    push_cast
    ring
  obtain ⟨n1, n2⟩ := cap_normal_form c (Real.cos η : ℂ) (-Real.sin η : ℂ) (h η) (h1 η) (h2 η) (φ η) (φ1 η) (φ2 η) s a0 hs
  rw [x, y]
  exact and_congr n1 n2

/-- 種類：見出し（XV.10-T）。
    (1) n ≥ 3、c = ±n の TT テンソルの空間 V_c は、SU(2)_L × SU(2)_R（SU(2)_R はゲージの回転との対角）の量子数 (c − 1)(c − 3)、
        (c + 1)(c + 3) をもつ 3 × 3 テンソル（対称もトレース 0 も発散 0 も仮定しない）の全体に等しく、次元は (n − 2)(n + 2)。
        c = n は (j − 1, j + 1)、c = −n は (j + 1, j − 1)（n = 2j + 1）。二つの共通部分は 0 で、合わせて 2(n² − 4)。
        （ΣY² = −4j_L(j_L + 1)、Σ𝒥² = −4j_R(j_R + 1)。型にあるのは Casimir の値と次元。）だから計量 δg_ab にもゲージ場 δA^i_a にも、同じ多重項がちょうど一つずつある。
    (2) 足が 1 本以下の場（ラプス、シフト、δA₀）には、この量子数の多重項はない。
    (3) 背景 αδ_ab は両方の SU(2) で不変（無限小の作用で 0）。回転と可換な線形作用素の 2 × 2 の組は、V_c の上では定数の 2 × 2 行列。
    (4) 背景 Ω²(−dη² + δ_ab θ^aθ^b)、A = −(1 + f)θ^a e_a/2 が G = κT をみたす ⇔ Ω″ = −Ω かつ Ω′² + Ω² = (κ/2)(f′² + (1 − f²)²)。
        帽子 f = 0、Ω = ℓcos η、κ = 2ℓ² は G = κT の解。
    (5) (4) の背景のもとで、q ≠ 0 なら、線形化した Einstein–Yang–Mills の全成分 ⇔ φ と h の二つの式（`eqφ`、`eqh`）。
    (6) 帽子の上では φ″ + (c² + 1)φ = bμ、μ″ + (c² + 4/cos²η)μ = bφ、μ = (cos η)h/s、b = sc/cos η、s² = 8。共形時間で測り、
        φ を F = dA + ½εAA の規格化で測るとき、|b| は G にも g にもよらない（一般には √(4κ)c/Ω で、ℓ² = κ/2 のため）。
    (7) パリティ：反転 p → p⁻¹ の引き戻し P は V_c を V_{−c} に移し、P² = 1。背景 A は、反転の引き戻しと g = p のゲージ変換で f → −f。
        反転の微分は X_k(p) を −Σ_c M_ck X_c(p̄) に移し、δA の成分は引き戻しとゲージ変換で −Pq になる。
        解 (f, h, φ, q) ⇔ 解 (−f, h, −φ, Pq)。帽子 f = 0 では (h, φ, q) ⇔ (h, −φ, Pq)：左右のヘリシティに差は出ない。
    (8) (h, φ) → (h, −φ) という対応で、f を変えずに連立の係数が左右対称なのは f = f′ = f″ = 0 のときに限る（ほかの対応がないこと、
        観測できる差が出ることまでは言わない）。φ の係数の差は 4cf（番号 c の付け方による分を含む）。重力波の式で φ = φ′ = 0 とおくと
        c は c² を通してだけ入る（f による項は残る）：c の符号による項は φ との混合の項だけ。f² = 1、f′ = f″ = 0 では二つの式は切れる（係数の恒等式）。
        実数の背景 (4) では f² = 1、f′ = 0 は起こらない（Ω = 0 になる） -/
theorem xv10t_headline :
    (∀ n : ℕ, 3 ≤ n → ∀ c : ℂ, c = n ∨ c = -(n : ℂ) →
      ({q : T3 | (∀ a b, Sm (q a b)) ∧
        (∀ a b p, Yd 0 (Yd 0 (q a b)) p + Yd 1 (Yd 1 (q a b)) p + Yd 2 (Yd 2 (q a b)) p = -((c - 1) * (c - 3)) * q a b p) ∧
        ∀ a b p, jd 0 (jd 0 q) a b p + jd 1 (jd 1 q) a b p + jd 2 (jd 2 q) a b p = -((c + 1) * (c + 3)) * q a b p}
        = (eigC c : Set T3) ∧ finrank ℂ (eigC c) = (n - 2) * (n + 2)) ∧
      ((∀ v : Fin 3 → S3 → ℂ, (∀ a, Sm (v a)) →
        (∀ a p, Yd 0 (Yd 0 (v a)) p + Yd 1 (Yd 1 (v a)) p + Yd 2 (Yd 2 (v a)) p = -((c - 1) * (c - 3)) * v a p) →
        (∀ a p, jv 0 (jv 0 v) a p + jv 1 (jv 1 v) a p + jv 2 (jv 2 v) a p = -((c + 1) * (c + 3)) * v a p) → v = 0) ∧
      ∀ u : S3 → ℂ, Sm u → (∀ p, Yd 0 (Yd 0 u) p + Yd 1 (Yd 1 u) p + Yd 2 (Yd 2 u) p = -((c - 1) * (c - 3)) * u p) →
        (∀ p, Xd 0 (Xd 0 u) p + Xd 1 (Xd 1 u) p + Xd 2 (Xd 2 u) p = -((c + 1) * (c + 3)) * u p) → u = 0) ∧
      ∀ L : Fin 2 → Fin 2 → SmT →ₗ[ℂ] SmT, (∀ i j, Equivariant (L i j)) →
        ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ q : Fin 2 → SmT, (∀ j, (q j).1 ∈ eigC c) →
          ∀ i, ∑ j, L i j (q j) = ∑ j, M i j • q j ∧ (∑ j, L i j (q j)).1 ∈ eigC c) ∧
    (∀ n : ℕ, 3 ≤ n → (∀ q : T3, q ∈ eigC (n : ℂ) → q ∈ eigC (-(n : ℂ)) → q = 0) ∧
      finrank ℂ (eigC (n : ℂ)) + finrank ℂ (eigC (-(n : ℂ))) = 2 * (n ^ 2 - 4)) ∧
    (∀ (α : ℂ) (k : Fin 3), jd k (fun a b _ => if a = b then α else 0) = 0 ∧ yd k (fun a b _ => if a = b then α else 0) = 0) ∧
    (∀ (c κ : ℂ) (q : T3), q ∈ eigC c → (∃ a b p, q a b p ≠ 0) →
      ∀ (O O1 O2 f f1 f2 h h1 h2 φ φ1 φ2 : ℝ → ℂ) (η : ℝ), Path O O1 O2 η → O η ≠ 0 → Path f f1 f2 η → Path h h1 h2 η →
        Path φ φ1 φ2 η →
        (BackgroundE κ (fun s => O s * O s) h f φ q η ↔
          O2 η = -O η ∧ O1 η ^ 2 + O η ^ 2 = κ / 2 * (f1 η ^ 2 + (1 - f η ^ 2) ^ 2)) ∧
        (BackgroundE κ (fun s => O s * O s) h f φ q η →
          (LinearEYM κ (fun s => O s * O s) h f φ q η ↔
            eqφ c (f η) (f1 η) (f2 η) (h η) (h1 η) (φ η) (φ2 η) = 0 ∧
              eqh c (2 * O1 η / O η) (2 * κ / O η ^ 2) (f η) (f1 η) (h η) (h1 η) (h2 η) (φ η) (φ1 η) = 0) ∧
          BackgroundE κ (fun s => O s * O s) h (fun s => -f s) (fun s => -φ s) (pull q) η ∧
          (LinearEYM κ (fun s => O s * O s) h f φ q η ↔
            LinearEYM κ (fun s => O s * O s) h (fun s => -f s) (fun s => -φ s) (pull q) η))) ∧
    (∀ (c : ℂ) (q : T3), q ∈ eigC c → (∃ a b p, q a b p ≠ 0) → ∀ (l η : ℝ), l ≠ 0 → Real.cos η ≠ 0 →
      ∀ (h h1 h2 φ φ1 φ2 : ℝ → ℂ), Path h h1 h2 η → Path φ φ1 φ2 η →
        BackgroundE (2 * (l : ℂ) ^ 2) (fun s => ((l * Real.cos s : ℝ) : ℂ) * ((l * Real.cos s : ℝ) : ℂ)) h (fun _ => 0) φ q η ∧
        (∀ s : ℂ, s ^ 2 = 8 →
          (LinearEYM (2 * (l : ℂ) ^ 2) (fun s => ((l * Real.cos s : ℝ) : ℂ) * ((l * Real.cos s : ℝ) : ℂ)) h (fun _ => 0) φ q η ↔
            φ2 η + (c ^ 2 + 1) * φ η = s * c / (Real.cos η : ℂ) * ((Real.cos η : ℂ) * h η / s) ∧
            (-(Real.cos η : ℂ) * h η + 2 * (-Real.sin η : ℂ) * h1 η + (Real.cos η : ℂ) * h2 η) / s
              + (c ^ 2 + 4 / (Real.cos η : ℂ) ^ 2) * ((Real.cos η : ℂ) * h η / s) = s * c / (Real.cos η : ℂ) * φ η)) ∧
        (LinearEYM (2 * (l : ℂ) ^ 2) (fun s => ((l * Real.cos s : ℝ) : ℂ) * ((l * Real.cos s : ℝ) : ℂ)) h (fun _ => 0) φ q η ↔
          LinearEYM (2 * (l : ℂ) ^ 2) (fun s => ((l * Real.cos s : ℝ) : ℂ) * ((l * Real.cos s : ℝ) : ℂ)) h (fun _ => 0)
            (fun s => -φ s) (pull q) η)) ∧
    ((∀ (p : S3) (k : Fin 3), star (fld k (p : ℍ[ℝ]))
        = (-Mr 0 k p) • fld 0 (iv p : ℍ[ℝ]) + (-Mr 1 k p) • fld 1 (iv p : ℍ[ℝ]) + (-Mr 2 k p) • fld 2 (iv p : ℍ[ℝ])) ∧
      (∀ (c : ℂ) (q : T3), q ∈ eigC c → pull q ∈ eigC (-c) ∧ ∀ a b p, pull (pull q) a b p = q a b p) ∧
      (∀ (f : ℝ) (p : S3) (v : ℍ[ℝ]), star v * (p : ℍ[ℝ]) + star (p : ℍ[ℝ]) * v = 0 →
        star (p : ℍ[ℝ]) * bgA f (star (p : ℍ[ℝ])) (star v) * p + star (p : ℍ[ℝ]) * v = bgA (-f) p v) ∧
      ∀ (p : S3) (Q : Fin 3 → Fin 3 → ℝ) (b : Fin 3),
        star (p : ℍ[ℝ]) * (∑ i, (∑ c, -Mr c b p * Q i c) • ((1 / 2 : ℝ) • e i)) * (p : ℍ[ℝ])
          = -∑ a, (∑ i, ∑ c, Mr i a p * Mr c b p * Q i c) • ((1 / 2 : ℝ) • e a)) ∧
    (∀ c x y f f1 f2 : ℂ, c ≠ 0 →
      ((∀ h h1 h2 φ φ1 φ2 : ℂ, eqφ (-c) f f1 f2 h h1 (-φ) (-φ2) = -eqφ c f f1 f2 h h1 φ φ2 ∧
        eqh (-c) x y f f1 h h1 h2 (-φ) (-φ1) = eqh c x y f f1 h h1 h2 φ φ1) ↔ f = 0 ∧ f1 = 0 ∧ f2 = 0) ∧
      (c ^ 2 + 2 * c * f + 1) - ((-c) ^ 2 + 2 * (-c) * f + 1) = 4 * c * f ∧
      (f ^ 2 = 1 → ∀ h h1 h2 φ φ1 φ2 : ℂ, eqφ c f 0 0 h h1 φ φ2 = φ2 + (c + f) ^ 2 * φ ∧
        eqh c x y f 0 h h1 h2 φ φ1 = h2 + x * h1 + (c ^ 2 - 1) * h) ∧
      ∀ h h1 h2 : ℂ, eqh (-c) x y f f1 h h1 h2 0 0 = eqh c x y f f1 h h1 h2 0 0) ∧
    (∀ O O1 f f1 κ : ℝ, O ≠ 0 → O1 ^ 2 + O ^ 2 = κ / 2 * (f1 ^ 2 + (1 - f ^ 2) ^ 2) → ¬(f ^ 2 = 1 ∧ f1 = 0)) := by
  refine ⟨fun n hn c hc => ⟨same_numbers hn hc, lower_index_none hn hc, fun L hL => selection_rule hn hc hL⟩,
    fun n hn => ⟨fun q h1 h2 => helicity_disjoint hn h1 h2, ?_⟩, background_invariant, ?_, ?_,
    ⟨star_frame, fun c q hq => ⟨pull_mem hq, pull_pull hq.1⟩, parity_background, gauge_pull⟩,
    fun c x y f f1 f2 hc => ⟨symmetric_iff c x y f f1 f2 hc, (helicity_split c f hc).2.1,
      fun hf h h1 h2 φ φ1 φ2 => vacuum_decouples c x y f h h1 h2 φ φ1 φ2 hf,
      fun h h1 h2 => by unfold eqh; ring⟩, ?_⟩
  · rw [(same_numbers hn (Or.inl rfl)).2, (same_numbers hn (Or.inr rfl)).2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have k : (m + 2) ^ 2 - 4 = m * (m + 4) := by
      rw [show (m + 2) ^ 2 = m * (m + 4) + 4 by ring, Nat.add_sub_cancel]
    rw [k, Nat.add_sub_cancel]
    ring
  · intro c κ q hq hne O O1 O2 f f1 f2 h h1 h2 φ φ1 φ2 η o o0 hf hh hp
    refine ⟨bgi hq.1 o o0 hh hf hp, fun hbg => ⟨?_, parity_solution hq hne o o0 hh hf hp hbg⟩⟩
    have x : (O1 η * O η + O η * O1 η) / (O η * O η) = 2 * O1 η / O η := by
      rw [div_eq_div_iff (mul_ne_zero o0 o0) o0]
      ring
    rw [cpl hq hne o.sq (mul_ne_zero o0 o0) hh hf hp hbg, x, pow_two (O η)]
  · intro c q hq hne l η hl hc h h1 h2 φ φ1 φ2 hh hp
    have b := cap_background hl hq.1 hc hh.d1 hh.d2 hp.d1 hp.d2
    refine ⟨b, fun s hs => cap_equations hq hne hl hc hh hp hs, ?_⟩
    have k := (parity_solution hq hne (cap_path l η) (Complex.ofReal_ne_zero.mpr (mul_ne_zero hl hc)) hh (Path.zero η) hp b).2
    simpa only [neg_zero] using k
  · rintro O O1 f f1 κ o0 k ⟨a, b⟩
    rw [a, b] at k
    have z : O1 ^ 2 + O ^ 2 = 0 := by
      rw [k]
      ring
    have := pow_pos (abs_pos.mpr o0) 2
    rw [sq_abs] at this
    linarith [sq_nonneg O1]

end CFT.Coupled
