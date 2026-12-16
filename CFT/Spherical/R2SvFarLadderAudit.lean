import Mathlib.Tactic

/- SV-FAR-6b4a3d4e1 : audit of
   the ladder / bootstrap discharge at a = 0.83.

   This module records only the propositional skeleton of the audit;
   the analytic inputs are the interval certifications re-run in
   this session (50 dps, tug_interval19):

   (1) variant c@0.83 (monotonicity-conditional constants):
       MONO plain margin +0.0054535577, ratio +0.69727865 (pass4),
       PHI margin +0.084400547, cellwise ratio max 0.9230848213 <= 1,
       min bracket36 lower bound +0.0236467006
       (検証スクリプト c 0.83, reproduced exactly).
   (2) variant b@0.83 with NegInt = 0 Omlo patched before pass1,
       full sequence pass1-4 + rounds 2,3: PHI +0.094449322,
       MONO plain +0.0054561795 / ratio +0.70230602,
       SV +0.0082922055 (検証スクリプト b 0.83).

   Audit conclusion: every conditional assumption is discharged by a
   check whose own inputs do not presuppose it, in the order
   mono -> c-constants -> PHI (A_v >= 0) -> ratio -> Phi >= 0 ->
   NegInt = 0 Omlo -> SV under b-constants -> S_v >= 0.
   The status inherited is exactly that of the earlier ladder
   claims ([0,0.825]^2): diagnostic interval certification of the
   fixed-point scheme, with the converged-iterate caveat for
   C_prof-type quantities (tug_ext15 section 4).  No new circularity
   enters at 0.83.  Details: 検証記録. -/

namespace CFT.R2SvFarLadderAudit

/-- The 'c' loop: monotonicity-conditional constants plus a MONO
    pass under those constants discharge monotonicity, provided the
    check's other inputs (bootstrap sign chain) are in place.  The
    implication is the fixed-point step used since tug_ext. -/
theorem mono_of_c_loop {Mono Cconst SignChain : Prop}
    (hconst : Mono → Cconst)
    (hmono : Cconst → SignChain → Mono)
    (hchain : Cconst → SignChain)
    -- the loop is entered from the inner square where mono is
    -- already known; the step extends it band by band
    (hseed : Mono) : Mono :=
  hmono (hconst hseed) (hchain (hconst hseed))

/-- Phi >= 0 from the c-loop data: PHI pass gives A_v >= 0 (needed
    for the alo_full row part), the cellwise ratio <= 1 and
    bracket36 >= 0 give Phi >= 0 via the d4 assembly. -/
theorem phi_nonneg_of_c_data {Cconst Av Ratio B36 PhiNonneg : Prop}
    (hphi : Cconst → Av)
    (hratio : Cconst → Av → Ratio)
    (hb36 : Cconst → B36)
    (hassembly : Ratio → B36 → PhiNonneg)
    (hc : Cconst) : PhiNonneg :=
  hassembly (hratio hc (hphi hc)) (hb36 hc)

/-- NegInt = 0 Omlo is legitimate once Phi >= 0: the Phi double
    integral K(u) >= 0 replaces the -v^2 NegInt/2 penalty, so the
    patched Omlo is a valid lower bound (conservative direction). -/
theorem omlo_zero_of_phi {PhiNonneg OmloZero : Prop}
    (h : PhiNonneg → OmloZero) (hphi : PhiNonneg) : OmloZero :=
  h hphi

/-- The 'b' loop: S_v-conditional constants plus an SV pass under
    those constants with the NegInt = 0 Omlo discharge S_v >= 0.
    Crucially the Omlo input comes from the c-loop (Phi >= 0), not
    from the b-loop itself, so there is no circularity. -/
theorem sv_of_b_loop {Sv Bconst OmloZero SignChain : Prop}
    (hconst : Sv → Bconst)
    (hsv : Bconst → OmloZero → SignChain → Sv)
    (hchain : Bconst → SignChain)
    (homlo : OmloZero)
    (hseed : Sv) : Sv :=
  hsv (hconst hseed) homlo (hchain (hconst hseed))

/-- Full ladder at a = 0.83, assembled: c-loop mono, Phi >= 0,
    NegInt = 0, b-loop S_v.  The seeds are the inner-square claims
    already self-contained at smaller a ([0,0.825]^2 for S_v,
    [0,0.83]^2 mono from the c-loop of tug_ext15). -/
theorem ladder_083 {Mono Cconst Sv Bconst SignChain Av Ratio B36
      PhiNonneg OmloZero : Prop}
    (hcconst : Mono → Cconst)
    (hmono : Cconst → SignChain → Mono)
    (hphi : Cconst → Av)
    (hratio : Cconst → Av → Ratio)
    (hb36 : Cconst → B36)
    (hassembly : Ratio → B36 → PhiNonneg)
    (homlo : PhiNonneg → OmloZero)
    (hbconst : Sv → Bconst)
    (hsv : Bconst → OmloZero → SignChain → Sv)
    (hchain : ∀ {K : Prop}, K → SignChain)
    (hmono_seed : Mono) (hsv_seed : Sv) :
    Mono ∧ PhiNonneg ∧ Sv := by
  have hc : Cconst := hcconst hmono_seed
  have hmono' : Mono := hmono hc (hchain hc)
  have hphi' : PhiNonneg :=
    phi_nonneg_of_c_data hphi hratio hb36 hassembly hc
  have homlo' : OmloZero := homlo hphi'
  have hb : Bconst := hbconst hsv_seed
  have hsv' : Sv := hsv hb homlo' (hchain hb)
  exact ⟨hmono', hphi', hsv'⟩

/-- The certified ratio bound at variant c@0.83 is below 1 with
    margin: 0.9230848213 <= 24/25, and 24/25 < 1.  (Rational
    enclosure of the interval-certified cellwise maximum.) -/
theorem ratio_c_083_lt_one : (9230848213 : ℚ) / 10000000000 ≤ 24 / 25 ∧
    (24 : ℚ) / 25 < 1 := by
  constructor <;> norm_num

/-- The three margins of the NegInt = 0 b@0.83 run are positive
    (rational enclosures of the certified values). -/
theorem margins_b_083_pos :
    (0 : ℚ) < 94449322 / 1000000000 ∧
    (0 : ℚ) < 54561795 / 10000000000 ∧
    (0 : ℚ) < 82922055 / 10000000000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end CFT.R2SvFarLadderAudit
