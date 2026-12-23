/-
  鍵 K1（XI.4）：首 Ω = ℓ/sin χ、W = 0、H = v のまわりの Einstein–Yang–Mills–Higgs の方程式の線形化。
  縮約した方程式 E_W・E_H と Einstein の四成分（`HiggsReduction` で 31 成分から導いたもの）を、
  Ω = ℓ/sin χ + εω、W = εw、H = v + εh の ε で実際に微分する。
-/
import CFT.Quantum.HiggsReduction

namespace CFT.HiggsConf -- 首のまわりの一次の揺らぎ

open Real Set Filter Topology MeasureTheory CFT.DAlembert CFT.ReducedAction CFT.NeckIsometry CFT.TraceKey
  CFT.ConformalEinstein CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.CapLinear

/-! ### 1. 線形化 -/

/-- 補題（軽）：ε の多項式の ε = 0 での微分は一次の係数 -/
theorem poly_lin (c c0 a0 a1 a2 a3 a4 a5 : ℝ) :
    HasDerivAt (fun ε : ℝ => c + ε * c0 + ε * ε * (a0 + ε * (a1 + ε * (a2 + ε * (a3 + ε * (a4 + ε * a5)))))) c0 0 := by
  have k := hasDerivAt_id' (0 : ℝ)
  have r1 := (k.mul_const a5).const_add a4
  have r2 := (k.mul r1).const_add a3
  have r3 := (k.mul r2).const_add a2
  have r4 := (k.mul r3).const_add a1
  have r5 := (k.mul r4).const_add a0
  refine (((k.mul_const c0).const_add c).add ((k.mul k).mul r5)).congr_deriv ?_
  try beta_reduce
  ring1

/-- 計算（中）：E_W の ε の一次の係数。i = 1/sin χ -/
theorem eqW_poly (O o v w wee wcc h i g : ℝ) :
    HasDerivAt (fun ε : ℝ => ε * wee - ε * wcc - ε * w * (1 - (ε * w) ^ 2) * i ^ 2 + g ^ 2 * ((O + ε * o) ^ 2 * (v + ε * h) ^ 2 * (ε * w)))
      (wee - wcc - w * i ^ 2 + g ^ 2 * (O ^ 2 * v ^ 2 * w)) 0 := by
  have e : (fun ε : ℝ => ε * wee - ε * wcc - ε * w * (1 - (ε * w) ^ 2) * i ^ 2 + g ^ 2 * ((O + ε * o) ^ 2 * (v + ε * h) ^ 2 * (ε * w))) = fun ε => (0) + ε * (O ^ 2*g ^ 2*v ^ 2*w - i ^ 2*w - wcc + wee) + ε * ε * ((2*O ^ 2*g ^ 2*h*v*w + 2*O*g ^ 2*o*v ^ 2*w) + ε * ((O ^ 2*g ^ 2*h ^ 2*w + 4*O*g ^ 2*h*o*v*w + g ^ 2*o ^ 2*v ^ 2*w + i ^ 2*w ^ 3)
      + ε * ((2*O*g ^ 2*h ^ 2*o*w + 2*g ^ 2*h*o ^ 2*v*w) + ε * ((g ^ 2*h ^ 2*o ^ 2*w) + ε * ((0) + ε * (0)))))) := by
    funext ε
    ring1
  rw [e]
  refine (poly_lin (0) (O ^ 2*g ^ 2*v ^ 2*w - i ^ 2*w - wcc + wee) (2*O ^ 2*g ^ 2*h*v*w + 2*O*g ^ 2*o*v ^ 2*w) (O ^ 2*g ^ 2*h ^ 2*w + 4*O*g ^ 2*h*o*v*w + g ^ 2*o ^ 2*v ^ 2*w + i ^ 2*w ^ 3) (2*O*g ^ 2*h ^ 2*o*w + 2*g ^ 2*h*o ^ 2*v*w) (g ^ 2*h ^ 2*o ^ 2*w) (0) (0)).congr_deriv ?_
  ring1

/-- 計算（中）：E_H の ε の一次の係数。首では Ω = ℓ/sin χ、Ω_χ = −ℓ cos χ/sin²χ -/
theorem eqH_poly (O o oe Oc oc S C i v w h he hc hee hcc lam l : ℝ) (h1 : O = l * i) (h2 : Oc = -(l * C * i ^ 2)) (h3 : S * i = 1) :
    HasDerivAt (fun ε : ℝ => -((2 * (O + ε * o) * (ε * oe)) * S ^ 2 * (ε * he) + (O + ε * o) ^ 2 * S ^ 2 * (ε * hee)) + ((2 * (O + ε * o) * (Oc + ε * oc)) * S ^ 2 + (O + ε * o) ^ 2 * (2 * S * C)) * (ε * hc) + (O + ε * o) ^ 2 * S ^ 2 * (ε * hcc) - 2 * (O + ε * o) ^ 2 * (ε * w) ^ 2 * (v + ε * h) - lam * (O + ε * o) ^ 4 * S ^ 2 * ((v + ε * h) ^ 2 - v ^ 2) * (v + ε * h))
      (l ^ 2 * (hcc - hee - 2 * lam * v ^ 2 * l ^ 2 * i ^ 2 * h)) 0 := by
  have e : (fun ε : ℝ => -((2 * (O + ε * o) * (ε * oe)) * S ^ 2 * (ε * he) + (O + ε * o) ^ 2 * S ^ 2 * (ε * hee)) + ((2 * (O + ε * o) * (Oc + ε * oc)) * S ^ 2 + (O + ε * o) ^ 2 * (2 * S * C)) * (ε * hc) + (O + ε * o) ^ 2 * S ^ 2 * (ε * hcc) - 2 * (O + ε * o) ^ 2 * (ε * w) ^ 2 * (v + ε * h) - lam * (O + ε * o) ^ 4 * S ^ 2 * ((v + ε * h) ^ 2 - v ^ 2) * (v + ε * h)) = fun ε => (0) + ε * (2*C*O ^ 2*S*hc - 2*O ^ 4*S ^ 2*h*lam*v ^ 2 + O ^ 2*S ^ 2*hcc - O ^ 2*S ^ 2*hee + 2*O*Oc*S ^ 2*hc) + ε * ε * ((4*C*O*S*hc*o - 3*O ^ 4*S ^ 2*h ^ 2*lam*v - 8*O ^ 3*S ^ 2*h*lam*o*v ^ 2 - 2*O ^ 2*v*w ^ 2 + 2*O*S ^ 2*hc*oc + 2*O*S ^ 2*hcc*o - 2*O*S ^ 2*he*oe - 2*O*S ^ 2*hee*o + 2*Oc*S ^ 2*hc*o) + ε * ((2*C*S*hc*o ^ 2 - O ^ 4*S ^ 2*h ^ 3*lam - 12*O ^ 3*S ^ 2*h ^ 2*lam*o*v - 12*O ^ 2*S ^ 2*h*lam*o ^ 2*v ^ 2 - 2*O ^ 2*h*w ^ 2 - 4*O*o*v*w ^ 2 + 2*S ^ 2*hc*o*oc + S ^ 2*hcc*o ^ 2 - 2*S ^ 2*he*o*oe - S ^ 2*hee*o ^ 2)
      + ε * ((-4*O ^ 3*S ^ 2*h ^ 3*lam*o - 18*O ^ 2*S ^ 2*h ^ 2*lam*o ^ 2*v - 8*O*S ^ 2*h*lam*o ^ 3*v ^ 2 - 4*O*h*o*w ^ 2 - 2*o ^ 2*v*w ^ 2) + ε * ((-6*O ^ 2*S ^ 2*h ^ 3*lam*o ^ 2 - 12*O*S ^ 2*h ^ 2*lam*o ^ 3*v - 2*S ^ 2*h*lam*o ^ 4*v ^ 2 - 2*h*o ^ 2*w ^ 2) + ε * ((-4*O*S ^ 2*h ^ 3*lam*o ^ 3 - 3*S ^ 2*h ^ 2*lam*o ^ 4*v) + ε * (-S ^ 2*h ^ 3*lam*o ^ 4)))))) := by
    funext ε
    ring1
  rw [e]
  refine (poly_lin (0) (2*C*O ^ 2*S*hc - 2*O ^ 4*S ^ 2*h*lam*v ^ 2 + O ^ 2*S ^ 2*hcc - O ^ 2*S ^ 2*hee + 2*O*Oc*S ^ 2*hc) (4*C*O*S*hc*o - 3*O ^ 4*S ^ 2*h ^ 2*lam*v - 8*O ^ 3*S ^ 2*h*lam*o*v ^ 2 - 2*O ^ 2*v*w ^ 2 + 2*O*S ^ 2*hc*oc + 2*O*S ^ 2*hcc*o - 2*O*S ^ 2*he*oe - 2*O*S ^ 2*hee*o + 2*Oc*S ^ 2*hc*o) (2*C*S*hc*o ^ 2 - O ^ 4*S ^ 2*h ^ 3*lam - 12*O ^ 3*S ^ 2*h ^ 2*lam*o*v - 12*O ^ 2*S ^ 2*h*lam*o ^ 2*v ^ 2 - 2*O ^ 2*h*w ^ 2 - 4*O*o*v*w ^ 2 + 2*S ^ 2*hc*o*oc + S ^ 2*hcc*o ^ 2 - 2*S ^ 2*he*o*oe - S ^ 2*hee*o ^ 2) (-4*O ^ 3*S ^ 2*h ^ 3*lam*o - 18*O ^ 2*S ^ 2*h ^ 2*lam*o ^ 2*v - 8*O*S ^ 2*h*lam*o ^ 3*v ^ 2 - 4*O*h*o*w ^ 2 - 2*o ^ 2*v*w ^ 2) (-6*O ^ 2*S ^ 2*h ^ 3*lam*o ^ 2 - 12*O*S ^ 2*h ^ 2*lam*o ^ 3*v - 2*S ^ 2*h*lam*o ^ 4*v ^ 2 - 2*h*o ^ 2*w ^ 2) (-4*O*S ^ 2*h ^ 3*lam*o ^ 3 - 3*S ^ 2*h ^ 2*lam*o ^ 4*v) (-S ^ 2*h ^ 3*lam*o ^ 4)).congr_deriv ?_
  linear_combination (2*C*O*S*hc + 2*C*S*hc*i*l - 2*O ^ 3*S ^ 2*h*lam*v ^ 2 - 2*O ^ 2*S ^ 2*h*i*l*lam*v ^ 2 - 2*O*S ^ 2*h*i ^ 2*l ^ 2*lam*v ^ 2 + O*S ^ 2*(hcc - hee) + 2*Oc*S ^ 2*hc - 2*S ^ 2*h*i ^ 3*l ^ 3*lam*v ^ 2 + S ^ 2*i*l*(hcc - hee)) * h1 + (2*S ^ 2*hc*i*l) * h2 + (-2*C*S*hc*i ^ 2*l ^ 2 - 2*S*h*i ^ 3*l ^ 4*lam*v ^ 2 + S*i*l ^ 2*(hcc - hee) - 2*h*i ^ 2*l ^ 4*lam*v ^ 2 + l ^ 2*(hcc - hee)) * h3

/-- 計算（中）：Einstein の (0, 0) 成分の ε の一次の係数は 0（計量は固定） -/
theorem ein_poly00 (O OE Oc Oee Oec Occ S C i J v w we wc h he hc lam l G : ℝ) :
    HasDerivAt (fun ε : ℝ => (3 * (O * O) - 4 * (C * i) * (O * Oc) - 2 * (O * Occ) + Oc * Oc + 3 * (OE * OE) - 2 * (l * l) * ((ε * we * (ε * we) + ε * wc * (ε * wc)) * (i * i) + (1 - ε * w * (ε * w)) * (1 - ε * w * (ε * w)) * (i * i * i * i) * (1 / 2))) * J ^ 2 - 8 * π * G * ((ε * he) ^ 2 + O ^ 2 * (1 / 2 * ((-(ε * he) ^ 2 + (ε * hc) ^ 2 + 2 * ((ε * w) ^ 2 * (v + ε * h) ^ 2) * i ^ 2) * J ^ 2) + lam / 4 * ((v + ε * h) ^ 2 - v ^ 2) ^ 2)))
      (0) 0 := by
  have e : (fun ε : ℝ => (3 * (O * O) - 4 * (C * i) * (O * Oc) - 2 * (O * Occ) + Oc * Oc + 3 * (OE * OE) - 2 * (l * l) * ((ε * we * (ε * we) + ε * wc * (ε * wc)) * (i * i) + (1 - ε * w * (ε * w)) * (1 - ε * w * (ε * w)) * (i * i * i * i) * (1 / 2))) * J ^ 2 - 8 * π * G * ((ε * he) ^ 2 + O ^ 2 * (1 / 2 * ((-(ε * he) ^ 2 + (ε * hc) ^ 2 + 2 * ((ε * w) ^ 2 * (v + ε * h) ^ 2) * i ^ 2) * J ^ 2) + lam / 4 * ((v + ε * h) ^ 2 - v ^ 2) ^ 2))) = fun ε => (-4*C*J ^ 2*O*Oc*i + 3*J ^ 2*O ^ 2 - 2*J ^ 2*O*Occ + 3*J ^ 2*OE ^ 2 + J ^ 2*Oc ^ 2 - J ^ 2*i ^ 4*l ^ 2) + ε * (0) + ε * ε * ((-4*G*J ^ 2*O ^ 2*π*hc ^ 2 + 4*G*J ^ 2*O ^ 2*π*he ^ 2 - 8*G*J ^ 2*O ^ 2*π*i ^ 2*v ^ 2*w ^ 2 - 8*G*O ^ 2*π*h ^ 2*lam*v ^ 2 - 8*G*π*he ^ 2 + 2*J ^ 2*i ^ 4*l ^ 2*w ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*wc ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*we ^ 2) + ε * ((-16*G*J ^ 2*O ^ 2*π*h*i ^ 2*v*w ^ 2 - 8*G*O ^ 2*π*h ^ 3*lam*v)
      + ε * ((-8*G*J ^ 2*O ^ 2*π*h ^ 2*i ^ 2*w ^ 2 - 2*G*O ^ 2*π*h ^ 4*lam - J ^ 2*i ^ 4*l ^ 2*w ^ 4) + ε * ((0) + ε * ((0) + ε * (0)))))) := by
    funext ε
    ring1
  rw [e]
  refine (poly_lin (-4*C*J ^ 2*O*Oc*i + 3*J ^ 2*O ^ 2 - 2*J ^ 2*O*Occ + 3*J ^ 2*OE ^ 2 + J ^ 2*Oc ^ 2 - J ^ 2*i ^ 4*l ^ 2) (0) (-4*G*J ^ 2*O ^ 2*π*hc ^ 2 + 4*G*J ^ 2*O ^ 2*π*he ^ 2 - 8*G*J ^ 2*O ^ 2*π*i ^ 2*v ^ 2*w ^ 2 - 8*G*O ^ 2*π*h ^ 2*lam*v ^ 2 - 8*G*π*he ^ 2 + 2*J ^ 2*i ^ 4*l ^ 2*w ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*wc ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*we ^ 2) (-16*G*J ^ 2*O ^ 2*π*h*i ^ 2*v*w ^ 2 - 8*G*O ^ 2*π*h ^ 3*lam*v) (-8*G*J ^ 2*O ^ 2*π*h ^ 2*i ^ 2*w ^ 2 - 2*G*O ^ 2*π*h ^ 4*lam - J ^ 2*i ^ 4*l ^ 2*w ^ 4) (0) (0) (0)).congr_deriv ?_
  ring1

/-- 計算（中）：Einstein の (0, 1) 成分の ε の一次の係数は 0（計量は固定） -/
theorem ein_poly01 (O OE Oc Oee Oec Occ S C i J v w we wc h he hc lam l G : ℝ) :
    HasDerivAt (fun ε : ℝ => (-2 * (O * Oec) + 4 * (OE * Oc) - 4 * (l * l) * (ε * we * (ε * wc)) * (i * i)) * J ^ 2 - 8 * π * G * (ε * he * (ε * hc)))
      (0) 0 := by
  have e : (fun ε : ℝ => (-2 * (O * Oec) + 4 * (OE * Oc) - 4 * (l * l) * (ε * we * (ε * wc)) * (i * i)) * J ^ 2 - 8 * π * G * (ε * he * (ε * hc))) = fun ε => (-2*J ^ 2*O*Oec + 4*J ^ 2*OE*Oc) + ε * (0) + ε * ε * ((-8*G*π*hc*he - 4*J ^ 2*i ^ 2*l ^ 2*wc*we) + ε * ((0)
      + ε * ((0) + ε * ((0) + ε * ((0) + ε * (0)))))) := by
    funext ε
    ring1
  rw [e]
  refine (poly_lin (-2*J ^ 2*O*Oec + 4*J ^ 2*OE*Oc) (0) (-8*G*π*hc*he - 4*J ^ 2*i ^ 2*l ^ 2*wc*we) (0) (0) (0) (0) (0)).congr_deriv ?_
  ring1

/-- 計算（中）：Einstein の (1, 1) 成分の ε の一次の係数は 0（計量は固定） -/
theorem ein_poly11 (O OE Oc Oee Oec Occ S C i J v w we wc h he hc lam l G : ℝ) :
    HasDerivAt (fun ε : ℝ => (-(O * O) + 4 * (C * i) * (O * Oc) - 2 * (O * Oee) + 3 * (Oc * Oc) + OE * OE - 2 * (l * l) * ((ε * we * (ε * we) + ε * wc * (ε * wc)) * (i * i) - (1 - ε * w * (ε * w)) * (1 - ε * w * (ε * w)) * (i * i * i * i) * (1 / 2))) * J ^ 2 - 8 * π * G * ((ε * hc) ^ 2 - O ^ 2 * (1 / 2 * ((-(ε * he) ^ 2 + (ε * hc) ^ 2 + 2 * ((ε * w) ^ 2 * (v + ε * h) ^ 2) * i ^ 2) * J ^ 2) + lam / 4 * ((v + ε * h) ^ 2 - v ^ 2) ^ 2)))
      (0) 0 := by
  have e : (fun ε : ℝ => (-(O * O) + 4 * (C * i) * (O * Oc) - 2 * (O * Oee) + 3 * (Oc * Oc) + OE * OE - 2 * (l * l) * ((ε * we * (ε * we) + ε * wc * (ε * wc)) * (i * i) - (1 - ε * w * (ε * w)) * (1 - ε * w * (ε * w)) * (i * i * i * i) * (1 / 2))) * J ^ 2 - 8 * π * G * ((ε * hc) ^ 2 - O ^ 2 * (1 / 2 * ((-(ε * he) ^ 2 + (ε * hc) ^ 2 + 2 * ((ε * w) ^ 2 * (v + ε * h) ^ 2) * i ^ 2) * J ^ 2) + lam / 4 * ((v + ε * h) ^ 2 - v ^ 2) ^ 2))) = fun ε => (4*C*J ^ 2*O*Oc*i - J ^ 2*O ^ 2 - 2*J ^ 2*O*Oee + J ^ 2*OE ^ 2 + 3*J ^ 2*Oc ^ 2 + J ^ 2*i ^ 4*l ^ 2) + ε * (0) + ε * ε * ((4*G*J ^ 2*O ^ 2*π*hc ^ 2 - 4*G*J ^ 2*O ^ 2*π*he ^ 2 + 8*G*J ^ 2*O ^ 2*π*i ^ 2*v ^ 2*w ^ 2 + 8*G*O ^ 2*π*h ^ 2*lam*v ^ 2 - 8*G*π*hc ^ 2 - 2*J ^ 2*i ^ 4*l ^ 2*w ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*wc ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*we ^ 2) + ε * ((16*G*J ^ 2*O ^ 2*π*h*i ^ 2*v*w ^ 2 + 8*G*O ^ 2*π*h ^ 3*lam*v)
      + ε * ((8*G*J ^ 2*O ^ 2*π*h ^ 2*i ^ 2*w ^ 2 + 2*G*O ^ 2*π*h ^ 4*lam + J ^ 2*i ^ 4*l ^ 2*w ^ 4) + ε * ((0) + ε * ((0) + ε * (0)))))) := by
    funext ε
    ring1
  rw [e]
  refine (poly_lin (4*C*J ^ 2*O*Oc*i - J ^ 2*O ^ 2 - 2*J ^ 2*O*Oee + J ^ 2*OE ^ 2 + 3*J ^ 2*Oc ^ 2 + J ^ 2*i ^ 4*l ^ 2) (0) (4*G*J ^ 2*O ^ 2*π*hc ^ 2 - 4*G*J ^ 2*O ^ 2*π*he ^ 2 + 8*G*J ^ 2*O ^ 2*π*i ^ 2*v ^ 2*w ^ 2 + 8*G*O ^ 2*π*h ^ 2*lam*v ^ 2 - 8*G*π*hc ^ 2 - 2*J ^ 2*i ^ 4*l ^ 2*w ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*wc ^ 2 - 2*J ^ 2*i ^ 2*l ^ 2*we ^ 2) (16*G*J ^ 2*O ^ 2*π*h*i ^ 2*v*w ^ 2 + 8*G*O ^ 2*π*h ^ 3*lam*v) (8*G*J ^ 2*O ^ 2*π*h ^ 2*i ^ 2*w ^ 2 + 2*G*O ^ 2*π*h ^ 4*lam + J ^ 2*i ^ 4*l ^ 2*w ^ 4) (0) (0) (0)).congr_deriv ?_
  ring1

/-- 計算（中）：Einstein の (2, 2) 成分の ε の一次の係数は 0（計量は固定） -/
theorem ein_poly22 (O OE Oc Oee Oec Occ S C i J v w we wc h he hc lam l G : ℝ) :
    HasDerivAt (fun ε : ℝ => (S * S * (-(O * O) + 2 * (O * Occ) - 2 * (O * Oee) + 2 * (C * i) * (O * Oc) - Oc * Oc + OE * OE) - l * l * ((1 - ε * w * (ε * w)) * (1 - ε * w * (ε * w))) * (i * i)) * J ^ 2 - 8 * π * G * ((ε * w) ^ 2 * (v + ε * h) ^ 2 - (O * S) ^ 2 * (1 / 2 * ((-(ε * he) ^ 2 + (ε * hc) ^ 2 + 2 * ((ε * w) ^ 2 * (v + ε * h) ^ 2) * i ^ 2) * J ^ 2) + lam / 4 * ((v + ε * h) ^ 2 - v ^ 2) ^ 2)))
      (0) 0 := by
  have e : (fun ε : ℝ => (S * S * (-(O * O) + 2 * (O * Occ) - 2 * (O * Oee) + 2 * (C * i) * (O * Oc) - Oc * Oc + OE * OE) - l * l * ((1 - ε * w * (ε * w)) * (1 - ε * w * (ε * w))) * (i * i)) * J ^ 2 - 8 * π * G * ((ε * w) ^ 2 * (v + ε * h) ^ 2 - (O * S) ^ 2 * (1 / 2 * ((-(ε * he) ^ 2 + (ε * hc) ^ 2 + 2 * ((ε * w) ^ 2 * (v + ε * h) ^ 2) * i ^ 2) * J ^ 2) + lam / 4 * ((v + ε * h) ^ 2 - v ^ 2) ^ 2))) = fun ε => (2*C*J ^ 2*O*Oc*S ^ 2*i - J ^ 2*O ^ 2*S ^ 2 + 2*J ^ 2*O*Occ*S ^ 2 - 2*J ^ 2*O*Oee*S ^ 2 + J ^ 2*OE ^ 2*S ^ 2 - J ^ 2*Oc ^ 2*S ^ 2 - J ^ 2*i ^ 2*l ^ 2) + ε * (0) + ε * ε * ((4*G*J ^ 2*O ^ 2*π*S ^ 2*hc ^ 2 - 4*G*J ^ 2*O ^ 2*π*S ^ 2*he ^ 2 + 8*G*J ^ 2*O ^ 2*π*S ^ 2*i ^ 2*v ^ 2*w ^ 2 + 8*G*O ^ 2*π*S ^ 2*h ^ 2*lam*v ^ 2 - 8*G*π*v ^ 2*w ^ 2 + 2*J ^ 2*i ^ 2*l ^ 2*w ^ 2) + ε * ((16*G*J ^ 2*O ^ 2*π*S ^ 2*h*i ^ 2*v*w ^ 2 + 8*G*O ^ 2*π*S ^ 2*h ^ 3*lam*v - 16*G*π*h*v*w ^ 2)
      + ε * ((8*G*J ^ 2*O ^ 2*π*S ^ 2*h ^ 2*i ^ 2*w ^ 2 + 2*G*O ^ 2*π*S ^ 2*h ^ 4*lam - 8*G*π*h ^ 2*w ^ 2 - J ^ 2*i ^ 2*l ^ 2*w ^ 4) + ε * ((0) + ε * ((0) + ε * (0)))))) := by
    funext ε
    ring1
  rw [e]
  refine (poly_lin (2*C*J ^ 2*O*Oc*S ^ 2*i - J ^ 2*O ^ 2*S ^ 2 + 2*J ^ 2*O*Occ*S ^ 2 - 2*J ^ 2*O*Oee*S ^ 2 + J ^ 2*OE ^ 2*S ^ 2 - J ^ 2*Oc ^ 2*S ^ 2 - J ^ 2*i ^ 2*l ^ 2) (0) (4*G*J ^ 2*O ^ 2*π*S ^ 2*hc ^ 2 - 4*G*J ^ 2*O ^ 2*π*S ^ 2*he ^ 2 + 8*G*J ^ 2*O ^ 2*π*S ^ 2*i ^ 2*v ^ 2*w ^ 2 + 8*G*O ^ 2*π*S ^ 2*h ^ 2*lam*v ^ 2 - 8*G*π*v ^ 2*w ^ 2 + 2*J ^ 2*i ^ 2*l ^ 2*w ^ 2) (16*G*J ^ 2*O ^ 2*π*S ^ 2*h*i ^ 2*v*w ^ 2 + 8*G*O ^ 2*π*S ^ 2*h ^ 3*lam*v - 16*G*π*h*v*w ^ 2) (8*G*J ^ 2*O ^ 2*π*S ^ 2*h ^ 2*i ^ 2*w ^ 2 + 2*G*O ^ 2*π*S ^ 2*h ^ 4*lam - 8*G*π*h ^ 2*w ^ 2 - J ^ 2*i ^ 2*l ^ 2*w ^ 4) (0) (0) (0)).congr_deriv ?_
  ring1

/-- 補題（中）：首 Ω = ℓ/sin χ の 1 階の偏微分。仮定：0 < χ < π -/
theorem neckO_first (l : ℝ) {η χ : ℝ} (hs : sin χ ≠ 0) :
    pE (neckO l) (η, χ) = 0 ∧ pC (neckO l) (η, χ) = -(l * cos χ * (sin χ)⁻¹ ^ 2) := by
  have k := partials_of_snd (fun t => l * (sin t)⁻¹) (l * (-cos χ / sin χ ^ 2)) η χ
    (((Real.hasDerivAt_sin χ).inv hs).const_mul l)
  have e : neckO l = fun q : ℝ × ℝ => l * (sin q.2)⁻¹ := by
    funext q
    show l / sin q.2 = l * (sin q.2)⁻¹
    rw [div_eq_mul_inv]
  rw [e]
  exact ⟨k.1, k.2.trans (by ring1)⟩

/-- 首のまわりの揺らぎ：Ω = ℓ/sin χ + εω（定義） -/
noncomputable def flO (l : ℝ) (o : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ := fun q => neckO l q + ε * o q

/-- 首のまわりの揺らぎ：W = εw（定義） -/
def flW (w : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ := fun q => ε * w q

/-- 首のまわりの揺らぎ：H = v + εh（定義） -/
def flH (v : ℝ) (h : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ := fun q => v + ε * h q

/-- 補題（中）：H = v + εh の偏微分 -/
theorem flH_partials (v : ℝ) {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h strip) {p : ℝ × ℝ} (hp : p ∈ strip) (ε : ℝ) :
    pE (flH v h ε) p = ε * pE h p ∧ pC (flH v h ε) p = ε * pC h p ∧
    pE (pE (flH v h ε)) p = ε * pE (pE h) p ∧ pC (pC (flH v h ε)) p = ε * pC (pC h) p := by
  have c2 : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => v) strip := contDiffOn_const
  have a1 : pE (fun _ : ℝ × ℝ => v) = fun _ => 0 := funext fun q => pE_const v q
  have a2 : pC (fun _ : ℝ × ℝ => v) = fun _ => 0 := funext fun q => pC_const v q
  obtain ⟨n1, n2⟩ := lin_first (diff_of_C2 isOpen_strip c2 hp) (diff_of_C2 isOpen_strip hh hp) ε
  obtain ⟨n3, -, n5⟩ := lin_second isOpen_strip c2 hh hp ε
  rw [a1, pE_const, zero_add] at n3
  rw [a2, pC_const, zero_add] at n5
  rw [pE_const, zero_add] at n1
  rw [pC_const, zero_add] at n2
  exact ⟨n1, n2, n3, n5⟩

/-- W の揺らぎの方程式（定理・重）：E_W の ε = 0 での微分は w_ηη − w_χχ + (−1 + (gv)²ℓ²) w/sin²χ。
    計量の揺らぎ ω と Higgs の揺らぎ h は入らない。仮定：w は帯の上で C² 級 -/
theorem eqW_linearized (g v l : ℝ) (o h : ℝ × ℝ → ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w strip) {η χ : ℝ}
    (h0 : 0 < χ) (h1 : χ < π) :
    HasDerivAt (fun ε => eqW g (flO l o ε) (flW w ε) (flH v h ε) (η, χ))
      (pE (pE w) (η, χ) - pC (pC w) (η, χ) + (-1 + (g * v) ^ 2 * l ^ 2) * (sin χ)⁻¹ ^ 2 * w (η, χ)) 0 := by
  have hp := mem_strip (η := η) h0 h1
  have e : (fun ε => eqW g (flO l o ε) (flW w ε) (flH v h ε) (η, χ)) = fun ε : ℝ => ε * pE (pE w) (η, χ)
      - ε * pC (pC w) (η, χ) - ε * w (η, χ) * (1 - (ε * w (η, χ)) ^ 2) * (sin χ)⁻¹ ^ 2
      + g ^ 2 * ((neckO l (η, χ) + ε * o (η, χ)) ^ 2 * (v + ε * h (η, χ)) ^ 2 * (ε * w (η, χ))) := by
    funext ε
    obtain ⟨n3, -, n5⟩ := const_second isOpen_strip hw hp ε
    have n3' : pE (pE (flW w ε)) (η, χ) = _ := n3
    have n5' : pC (pC (flW w ε)) (η, χ) = _ := n5
    unfold eqW
    rw [n3', n5']
    rfl
  rw [e]
  refine (eqW_poly (neckO l (η, χ)) (o (η, χ)) v (w (η, χ)) (pE (pE w) (η, χ)) (pC (pC w) (η, χ)) (h (η, χ))
    (sin χ)⁻¹ g).congr_deriv ?_
  have hO : neckO l (η, χ) = l * (sin χ)⁻¹ := div_eq_mul_inv l (sin χ)
  rw [hO]
  ring1

/-- Higgs の揺らぎの方程式（定理・重）：E_H の ε = 0 での微分は ℓ²(h_χχ − h_ηη − 2λv²ℓ² h/sin²χ)。
    計量の揺らぎ ω と W の揺らぎ w は入らない。仮定：ω, h は帯の上で C² 級 -/
theorem eqH_linearized (lam v l : ℝ) {o h : ℝ × ℝ → ℝ} (w : ℝ × ℝ → ℝ) (ho : ContDiffOn ℝ 2 o strip)
    (hh : ContDiffOn ℝ 2 h strip) {η χ : ℝ} (h0 : 0 < χ) (h1 : χ < π) :
    HasDerivAt (fun ε => eqH lam v (flO l o ε) (flW w ε) (flH v h ε) (η, χ))
      (l ^ 2 * (pC (pC h) (η, χ) - pE (pE h) (η, χ) - 2 * lam * v ^ 2 * l ^ 2 * (sin χ)⁻¹ ^ 2 * h (η, χ))) 0 := by
  have hp := mem_strip (η := η) h0 h1
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  obtain ⟨o1, o2⟩ := neckO_first l (η := η) hs
  have e : (fun ε => eqH lam v (flO l o ε) (flW w ε) (flH v h ε) (η, χ)) = fun ε : ℝ =>
      -((2 * (neckO l (η, χ) + ε * o (η, χ)) * (ε * pE o (η, χ))) * sin χ ^ 2 * (ε * pE h (η, χ))
          + (neckO l (η, χ) + ε * o (η, χ)) ^ 2 * sin χ ^ 2 * (ε * pE (pE h) (η, χ)))
        + ((2 * (neckO l (η, χ) + ε * o (η, χ)) * (pC (neckO l) (η, χ) + ε * pC o (η, χ))) * sin χ ^ 2
          + (neckO l (η, χ) + ε * o (η, χ)) ^ 2 * (2 * sin χ * cos χ)) * (ε * pC h (η, χ))
        + (neckO l (η, χ) + ε * o (η, χ)) ^ 2 * sin χ ^ 2 * (ε * pC (pC h) (η, χ))
        - 2 * (neckO l (η, χ) + ε * o (η, χ)) ^ 2 * (ε * w (η, χ)) ^ 2 * (v + ε * h (η, χ))
        - lam * (neckO l (η, χ) + ε * o (η, χ)) ^ 4 * sin χ ^ 2 * ((v + ε * h (η, χ)) ^ 2 - v ^ 2)
          * (v + ε * h (η, χ)) := by
    funext ε
    obtain ⟨n1, n2, n3, n5⟩ := flH_partials v hh hp ε
    obtain ⟨m1, m2⟩ := lin_first (diff_of_C2 isOpen_strip (neckO_C2 l) hp) (diff_of_C2 isOpen_strip ho hp) ε
    rw [o1, zero_add] at m1
    have m1' : pE (flO l o ε) (η, χ) = _ := m1
    have m2' : pC (flO l o ε) (η, χ) = _ := m2
    unfold eqH
    rw [n1, n2, n3, n5, m1', m2']
    rfl
  rw [e]
  exact eqH_poly (neckO l (η, χ)) (o (η, χ)) (pE o (η, χ)) (pC (neckO l) (η, χ)) (pC o (η, χ)) (sin χ) (cos χ)
    (sin χ)⁻¹ v (w (η, χ)) (h (η, χ)) (pE h (η, χ)) (pC h (η, χ)) (pE (pE h) (η, χ)) (pC (pC h) (η, χ)) lam l
    (div_eq_mul_inv l (sin χ)) o2 (mul_inv_cancel₀ hs)

/-- Einstein の四成分の残差（左辺 − 右辺、定義）。`RedEinstein` は四つとも 0 であること -/
noncomputable def einRes (G l lam v : ℝ) (Ω W H : ℝ × ℝ → ℝ) (η χ : ℝ) : Fin 4 → ℝ :=
  ![num00 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
      - 8 * π * G * (pE H (η, χ) ^ 2 + Ω (η, χ) ^ 2 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))),
    num01 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
      - 8 * π * G * (pE H (η, χ) * pC H (η, χ)),
    num11 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
      - 8 * π * G * (pC H (η, χ) ^ 2 - Ω (η, χ) ^ 2 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ))),
    num22 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ)) (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) * (Ω (η, χ))⁻¹ ^ 2
      - 8 * π * G * (W (η, χ) ^ 2 * H (η, χ) ^ 2 - (Ω (η, χ) * sin χ) ^ 2 * hDen lam v (Ω (η, χ)) (sin χ) (W (η, χ)) (H (η, χ)) (pE H (η, χ)) (pC H (η, χ)))]

/-- 補題（軽）：残差が四つとも 0 ⇔ `RedEinstein` -/
theorem einRes_zero_iff (G l lam v : ℝ) (Ω W H : ℝ × ℝ → ℝ) (η χ : ℝ) :
    (∀ k, einRes G l lam v Ω W H η χ k = 0) ↔ RedEinstein G l lam v Ω W H η χ := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (h 0), sub_eq_zero.mp (h 1), sub_eq_zero.mp (h 2), sub_eq_zero.mp (h 3)⟩
  · rintro ⟨h0, h1, h2, h3⟩ k
    fin_cases k
    · exact sub_eq_zero.mpr h0
    · exact sub_eq_zero.mpr h1
    · exact sub_eq_zero.mpr h2
    · exact sub_eq_zero.mpr h3

/-- 定理（重）：w, h は Einstein 方程式に ε の一次では入らない（四成分の残差の微分は 0）。計量は首のまま。
    仮定：w, h は帯の上で C² 級 -/
theorem einRes_flat (G l lam v : ℝ) {w h : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w strip) (hh : ContDiffOn ℝ 2 h strip)
    {η χ : ℝ} (h0 : 0 < χ) (h1 : χ < π) (k : Fin 4) :
    HasDerivAt (fun ε => einRes G l lam v (neckO l) (flW w ε) (flH v h ε) η χ k) 0 0 := by
  have hp := mem_strip (η := η) h0 h1
  have W1 : ∀ ε, pE (flW w ε) (η, χ) = ε * pE w (η, χ) := fun ε => (const_first (diff_of_C2 isOpen_strip hw hp) ε).1
  have W2 : ∀ ε, pC (flW w ε) (η, χ) = ε * pC w (η, χ) := fun ε => (const_first (diff_of_C2 isOpen_strip hw hp) ε).2
  have H1 : ∀ ε, pE (flH v h ε) (η, χ) = ε * pE h (η, χ) := fun ε => (flH_partials v hh hp ε).1
  have H2 : ∀ ε, pC (flH v h ε) (η, χ) = ε * pC h (η, χ) := fun ε => (flH_partials v hh hp ε).2.1
  fin_cases k
  · have e : (fun ε => einRes G l lam v (neckO l) (flW w ε) (flH v h ε) η χ 0) = fun ε : ℝ => (3 * (neckO l (η, χ) * neckO l (η, χ)) - 4 * (cos χ * (sin χ)⁻¹) * (neckO l (η, χ) * pC (neckO l) (η, χ)) - 2 * (neckO l (η, χ) * pC (pC (neckO l)) (η, χ)) + pC (neckO l) (η, χ) * pC (neckO l) (η, χ) + 3 * (pE (neckO l) (η, χ) * pE (neckO l) (η, χ)) - 2 * (l * l) * ((ε * pE w (η, χ) * (ε * pE w (η, χ)) + ε * pC w (η, χ) * (ε * pC w (η, χ))) * ((sin χ)⁻¹ * (sin χ)⁻¹) + (1 - ε * w (η, χ) * (ε * w (η, χ))) * (1 - ε * w (η, χ) * (ε * w (η, χ))) * ((sin χ)⁻¹ * (sin χ)⁻¹ * (sin χ)⁻¹ * (sin χ)⁻¹) * (1 / 2))) * (neckO l (η, χ))⁻¹ ^ 2 - 8 * π * G * ((ε * pE h (η, χ)) ^ 2 + neckO l (η, χ) ^ 2 * (1 / 2 * ((-(ε * pE h (η, χ)) ^ 2 + (ε * pC h (η, χ)) ^ 2 + 2 * ((ε * w (η, χ)) ^ 2 * (v + ε * h (η, χ)) ^ 2) * (sin χ)⁻¹ ^ 2) * (neckO l (η, χ))⁻¹ ^ 2) + lam / 4 * ((v + ε * h (η, χ)) ^ 2 - v ^ 2) ^ 2)) := by
      funext ε
      show num00 _ _ _ _ _ _ _ _ _ _ _ _ * _ - _ = _
      rw [W1 ε, W2 ε, H1 ε, H2 ε]
      rfl
    exact e ▸ ein_poly00 (neckO l (η, χ)) (pE (neckO l) (η, χ)) (pC (neckO l) (η, χ)) (pE (pE (neckO l)) (η, χ)) (pE (pC (neckO l)) (η, χ)) (pC (pC (neckO l)) (η, χ)) (sin χ) (cos χ) ((sin χ)⁻¹) ((neckO l (η, χ))⁻¹) (v) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) (h (η, χ)) (pE h (η, χ)) (pC h (η, χ)) (lam) (l) (G)
  · have e : (fun ε => einRes G l lam v (neckO l) (flW w ε) (flH v h ε) η χ 1) = fun ε : ℝ => (-2 * (neckO l (η, χ) * pE (pC (neckO l)) (η, χ)) + 4 * (pE (neckO l) (η, χ) * pC (neckO l) (η, χ)) - 4 * (l * l) * (ε * pE w (η, χ) * (ε * pC w (η, χ))) * ((sin χ)⁻¹ * (sin χ)⁻¹)) * (neckO l (η, χ))⁻¹ ^ 2 - 8 * π * G * (ε * pE h (η, χ) * (ε * pC h (η, χ))) := by
      funext ε
      show num01 _ _ _ _ _ _ _ _ _ _ _ _ * _ - _ = _
      rw [W1 ε, W2 ε, H1 ε, H2 ε]
      rfl
    exact e ▸ ein_poly01 (neckO l (η, χ)) (pE (neckO l) (η, χ)) (pC (neckO l) (η, χ)) (pE (pE (neckO l)) (η, χ)) (pE (pC (neckO l)) (η, χ)) (pC (pC (neckO l)) (η, χ)) (sin χ) (cos χ) ((sin χ)⁻¹) ((neckO l (η, χ))⁻¹) (v) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) (h (η, χ)) (pE h (η, χ)) (pC h (η, χ)) (lam) (l) (G)
  · have e : (fun ε => einRes G l lam v (neckO l) (flW w ε) (flH v h ε) η χ 2) = fun ε : ℝ => (-(neckO l (η, χ) * neckO l (η, χ)) + 4 * (cos χ * (sin χ)⁻¹) * (neckO l (η, χ) * pC (neckO l) (η, χ)) - 2 * (neckO l (η, χ) * pE (pE (neckO l)) (η, χ)) + 3 * (pC (neckO l) (η, χ) * pC (neckO l) (η, χ)) + pE (neckO l) (η, χ) * pE (neckO l) (η, χ) - 2 * (l * l) * ((ε * pE w (η, χ) * (ε * pE w (η, χ)) + ε * pC w (η, χ) * (ε * pC w (η, χ))) * ((sin χ)⁻¹ * (sin χ)⁻¹) - (1 - ε * w (η, χ) * (ε * w (η, χ))) * (1 - ε * w (η, χ) * (ε * w (η, χ))) * ((sin χ)⁻¹ * (sin χ)⁻¹ * (sin χ)⁻¹ * (sin χ)⁻¹) * (1 / 2))) * (neckO l (η, χ))⁻¹ ^ 2 - 8 * π * G * ((ε * pC h (η, χ)) ^ 2 - neckO l (η, χ) ^ 2 * (1 / 2 * ((-(ε * pE h (η, χ)) ^ 2 + (ε * pC h (η, χ)) ^ 2 + 2 * ((ε * w (η, χ)) ^ 2 * (v + ε * h (η, χ)) ^ 2) * (sin χ)⁻¹ ^ 2) * (neckO l (η, χ))⁻¹ ^ 2) + lam / 4 * ((v + ε * h (η, χ)) ^ 2 - v ^ 2) ^ 2)) := by
      funext ε
      show num11 _ _ _ _ _ _ _ _ _ _ _ _ * _ - _ = _
      rw [W1 ε, W2 ε, H1 ε, H2 ε]
      rfl
    exact e ▸ ein_poly11 (neckO l (η, χ)) (pE (neckO l) (η, χ)) (pC (neckO l) (η, χ)) (pE (pE (neckO l)) (η, χ)) (pE (pC (neckO l)) (η, χ)) (pC (pC (neckO l)) (η, χ)) (sin χ) (cos χ) ((sin χ)⁻¹) ((neckO l (η, χ))⁻¹) (v) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) (h (η, χ)) (pE h (η, χ)) (pC h (η, χ)) (lam) (l) (G)
  · have e : (fun ε => einRes G l lam v (neckO l) (flW w ε) (flH v h ε) η χ 3) = fun ε : ℝ => (sin χ * sin χ * (-(neckO l (η, χ) * neckO l (η, χ)) + 2 * (neckO l (η, χ) * pC (pC (neckO l)) (η, χ)) - 2 * (neckO l (η, χ) * pE (pE (neckO l)) (η, χ)) + 2 * (cos χ * (sin χ)⁻¹) * (neckO l (η, χ) * pC (neckO l) (η, χ)) - pC (neckO l) (η, χ) * pC (neckO l) (η, χ) + pE (neckO l) (η, χ) * pE (neckO l) (η, χ)) - l * l * ((1 - ε * w (η, χ) * (ε * w (η, χ))) * (1 - ε * w (η, χ) * (ε * w (η, χ)))) * ((sin χ)⁻¹ * (sin χ)⁻¹)) * (neckO l (η, χ))⁻¹ ^ 2 - 8 * π * G * ((ε * w (η, χ)) ^ 2 * (v + ε * h (η, χ)) ^ 2 - (neckO l (η, χ) * sin χ) ^ 2 * (1 / 2 * ((-(ε * pE h (η, χ)) ^ 2 + (ε * pC h (η, χ)) ^ 2 + 2 * ((ε * w (η, χ)) ^ 2 * (v + ε * h (η, χ)) ^ 2) * (sin χ)⁻¹ ^ 2) * (neckO l (η, χ))⁻¹ ^ 2) + lam / 4 * ((v + ε * h (η, χ)) ^ 2 - v ^ 2) ^ 2)) := by
      funext ε
      show num22 _ _ _ _ _ _ _ _ _ _ _ _ * _ - _ = _
      rw [W1 ε, W2 ε, H1 ε, H2 ε]
      rfl
    exact e ▸ ein_poly22 (neckO l (η, χ)) (pE (neckO l) (η, χ)) (pC (neckO l) (η, χ)) (pE (pE (neckO l)) (η, χ)) (pE (pC (neckO l)) (η, χ)) (pC (pC (neckO l)) (η, χ)) (sin χ) (cos χ) ((sin χ)⁻¹) ((neckO l (η, χ))⁻¹) (v) (w (η, χ)) (pE w (η, χ)) (pC w (η, χ)) (h (η, χ)) (pE h (η, χ)) (pC h (η, χ)) (lam) (l) (G)

end CFT.HiggsConf
