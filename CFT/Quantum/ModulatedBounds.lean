/-
  変調エネルギーの各項の大きさ（VI.8-B の道具）。

  波が一様に Ce^{−|f|} 以下で小さく、|P|、|c| ≤ B なら、g・flux・∂_f(flux) はどれも η について一様に Ke^{−|f|} 以下（`dm_dens`・`dm_flux`・`dm_Jf`）。
-/
import CFT.Quantum.DecayClass
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace CFT.ModEnergy

open MeasureTheory Set Filter Topology

/-- e^{−|f|} は可積分 -/
theorem exp_abs_int : Integrable fun f : ℝ => Real.exp (-|f|) := by
  have h1 : IntegrableOn (fun f : ℝ => Real.exp (-|f|)) (Ioi 0) := by
    have h := exp_neg_integrableOn_Ioi (0 : ℝ) one_pos
    refine h.congr_fun (fun f hf => ?_) measurableSet_Ioi
    show Real.exp (-1 * f) = Real.exp (-|f|)
    rw [abs_of_pos hf, neg_one_mul]
  have h3 : IntegrableOn (fun f : ℝ => Real.exp (-|f|)) (Iic 0) := by
    refine (integrableOn_exp_Iic 0).congr_fun (fun f hf => ?_) measurableSet_Iic
    show Real.exp f = Real.exp (-|f|)
    rw [abs_of_nonpos hf, neg_neg]
  have := h3.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem exp_abs_top : Tendsto (fun f : ℝ => Real.exp (-|f|)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atTop_atTop
theorem exp_abs_bot : Tendsto (fun f : ℝ => Real.exp (-|f|)) atBot (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atBot_atTop

/-- 波が一様に Ce^{−|f|} 以下（定義） -/
structure Small (C : ℝ) (a b a1 b1 m n m1 n1 : ℝ → ℝ → ℝ) : Prop where
  C0 : 0 ≤ C
  a : ∀ η f, |a η f| ≤ C * Real.exp (-|f|)
  b : ∀ η f, |b η f| ≤ C * Real.exp (-|f|)
  a1 : ∀ η f, |a1 η f| ≤ C * Real.exp (-|f|)
  b1 : ∀ η f, |b1 η f| ≤ C * Real.exp (-|f|)
  m : ∀ η f, |m η f| ≤ C * Real.exp (-|f|)
  n : ∀ η f, |n η f| ≤ C * Real.exp (-|f|)
  m1 : ∀ η f, |m1 η f| ≤ C * Real.exp (-|f|)
  n1 : ∀ η f, |n1 η f| ≤ C * Real.exp (-|f|)

variable {ε C B : ℝ} {a b a1 b1 m n m1 n1 : ℝ → ℝ → ℝ} {c P : ℝ → ℝ}

theorem dm_y (hc : ∀ η, |c η| ≤ B) : Dm univ 0 fun η f => f - c η := Dm.f.sub (Dm.param fun η _ => hc η)

theorem dm_c0 (hc : ∀ η, |c η| ≤ B) : Dm univ 0 fun η _ => c η := Dm.param fun η _ => hc η

/-- 補題（中）：flux、g、rest、∂_f(flux) は Ke^{−|f|} 以下 -/
theorem dm_flux (h : Small C a b a1 b1 m n m1 n1) (hc : ∀ η, |c η| ≤ B) (hP : ∀ η, |P η| ≤ B) :
    Dm univ 2 fun η f => flux ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f := by
  have A := Dm.wave (I := univ) h.C0 h.a
  have B' := Dm.wave (I := univ) h.C0 h.b
  have A1 := Dm.wave (I := univ) h.C0 h.a1
  have B1 := Dm.wave (I := univ) h.C0 h.b1
  have M := Dm.wave (I := univ) h.C0 h.m
  have N := Dm.wave (I := univ) h.C0 h.n
  have c0 := dm_c0 hc
  have p0 := dm_c0 hP
  have y := dm_y hc
  have vc : Dm univ 0 fun η _ => V (c η) := (((Dm.num 1).sub c0.sq).sq).congr fun _ _ => rfl
  have v1c : Dm univ 0 fun η _ => V1 (c η) := (((Dm.num 4).cmul (c0.cmul c0.sq)).sub ((Dm.num 4).cmul c0)).congr fun _ _ => by unfold V1; ring
  exact ((((Dm.num (-ε)).cmul ((A1.mul N).sub (B1.mul M))).sub (((Dm.num 2).cmul p0).cmul
    ((((Dm.num (1 / 2)).cmul ((A.mul M).add (B'.mul N))).sub (((Dm.num (1 / 2)).cmul Dm.V).cmul ((A.mul A).add (B'.mul B')))).add
      ((Dm.num (1 / 2 * ε ^ 2)).cmul ((A1.mul A1).add (B1.mul B1)))))).add
    (((((p0.sq).sub vc).sub (v1c.cmul y)).add ((Dm.num 3).cmul y.sq)).cmul ((Dm.num ε).cmul ((A.mul B1).sub (B'.mul A1))))).congr
    fun η f => by unfold flux; ring

theorem dm_dens (h : Small C a b a1 b1 m n m1 n1) (hc : ∀ η, |c η| ≤ B) (hP : ∀ η, |P η| ≤ B) :
    Dm univ 2 fun η f => dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f := by
  have A := Dm.wave (I := univ) h.C0 h.a
  have B' := Dm.wave (I := univ) h.C0 h.b
  have A1 := Dm.wave (I := univ) h.C0 h.a1
  have B1 := Dm.wave (I := univ) h.C0 h.b1
  have c0 := dm_c0 hc
  have p0 := dm_c0 hP
  have y := dm_y hc
  have w0 : Dm univ 0 fun η f => W (c η) f :=
    (y.sq.cmul (((Dm.num 1).add (y.add ((Dm.num 2).cmul c0)).sq).add ((Dm.num 2).cmul c0.sq))).congr fun _ _ => rfl
  exact ((((Dm.num (ε ^ 2)).cmul ((A1.mul A1).add (B1.mul B1))).sub (((Dm.num 2).cmul p0).cmul ((Dm.num ε).cmul ((A.mul B1).sub (B'.mul A1))))).add
    ((p0.sq.add w0).cmul ((A.mul A).add (B'.mul B')))).congr fun η f => by unfold dens; ring

theorem dm_Jf (h : Small C a b a1 b1 m n m1 n1) (hc : ∀ η, |c η| ≤ B) (hP : ∀ η, |P η| ≤ B) :
    Dm univ 2 fun η f => Jf ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) (m1 η f) (n1 η f) f := by
  have A := Dm.wave (I := univ) h.C0 h.a
  have B' := Dm.wave (I := univ) h.C0 h.b
  have A1 := Dm.wave (I := univ) h.C0 h.a1
  have B1 := Dm.wave (I := univ) h.C0 h.b1
  have M := Dm.wave (I := univ) h.C0 h.m
  have N := Dm.wave (I := univ) h.C0 h.n
  have M1 := Dm.wave (I := univ) h.C0 h.m1
  have N1 := Dm.wave (I := univ) h.C0 h.n1
  have c0 := dm_c0 hc
  have p0 := dm_c0 hP
  have y := dm_y hc
  have vc : Dm univ 0 fun η _ => V (c η) := (((Dm.num 1).sub c0.sq).sq).congr fun _ _ => rfl
  have v1c : Dm univ 0 fun η _ => V1 (c η) := (((Dm.num 4).cmul (c0.cmul c0.sq)).sub ((Dm.num 4).cmul c0)).congr fun _ _ => by unfold V1; ring
  exact (((((Dm.num (-ε)).cmul ((A1.mul N1).sub (B1.mul M1))).sub (((Dm.num ε⁻¹).cmul Dm.V).cmul ((A.mul N).sub (B'.mul M)))).sub
    (((Dm.num 2).cmul p0).cmul ((((Dm.num (1 / 2)).cmul ((A.mul M1).add (B'.mul N1))).sub ((Dm.num (1 / 2)).cmul ((A1.mul M).add (B1.mul N)))).sub
      (((Dm.num (1 / 2)).cmul Dm.V1).cmul ((A.mul A).add (B'.mul B')))))).add
    (((v1c.neg.add ((Dm.num 6).cmul y)).cmul ((Dm.num ε).cmul ((A.mul B1).sub (B'.mul A1)))).add
      ((((p0.sq.sub vc).sub (v1c.cmul y)).add ((Dm.num 3).cmul y.sq)).cmul ((Dm.num ε⁻¹).cmul ((B'.mul M).sub (A.mul N)))))).congr
    fun η f => by unfold Jf; ring

end CFT.ModEnergy
