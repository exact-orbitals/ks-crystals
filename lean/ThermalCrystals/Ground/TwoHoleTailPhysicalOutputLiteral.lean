import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputFamily
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputCarrier
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlateau

/-! Apply the output payment to the selected physical chart. Use the
same depth, angular tail, count exponent and inverse spectator map
as in the retained paired sections. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ
local notation "volX" => (volume : Measure Phys)

set_option maxSynthPendingDepth 2 in
theorem physical_output_literal {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green}
    (c R : Phys) {δf δ Cf Cs α : ℝ}
    (Qf : Γ.NormingExteriorForm hN gr (cellPoint L c) (cellPoint L R) δf Cf)
    (Qs : Γ.NormingExteriorForm hN gr (cellPoint L c) (cellPoint L R) ((δ/2)/(l:ℝ)) Cs)
    (ha : 0 < α) (hf : 0 ≤ Cf) (hs : 0 ≤ Cs)
    {b t : ℝ} (mY : MeasurableSet (ball (0:Phys) b))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (Z ζ r_obs p q : ℝ) (hδ : 0 < δ) (i : ℕ) (hi : i ≤ 4)
    {top : ℕ} (p₀ : PhysicalPairScales top b t) (e : PhysicalPairCut b)
    {j₀ m₀ Ncol : ℕ} {r s ε E₀ E₁ C : ℝ} (hε : 0 < ε) (he : ε < 1/4)
    (core : r ≤ t/(2*((top:ℝ)+2))) :
    let E := conormalEvaluation Qf α
    let G := conormalTransverseChart Qf ha mY
    let δg := δ / (2:ℝ)^i
    let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let J := fun j => conormalDriftRadialGate Qf ha mY (d j) (sg j) p₀.pos j
    let W := twoHoleColumnMult L (Γ.twoHoleWeightRep η hη c R Z ζ r_obs (-p) (-(q+1/2)))
    let S := graphShift E mY e.η e.sm e.cp e.off
    ∀ Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol,
    PhysicalLowerSections (ipF := physicalGraphIP E mY) G (J 0) (p₀.χ 0)
      Cr.column S p₀.step j₀ m₀ ε E₀ E₁ →
    (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ axis,
      PhysicalPairedSections (ipF := physicalGraphIP E mY) G J p₀.χ
        (W.compLpL 2 volX) (Cr.column σ) axis (cutMul e.η e.sm e.cp) p₀.step m₀ ε E₁ C) →
    PhysicalOutputFamily (ipF := physicalGraphIP E mY) G J p₀.χ (W.compLpL 2 volX)
      Cr.column j₀ m₀ Qs.evaluation r s ε (max 1 ((1+Cs)*α) * physicalOutputCap E₀ E₁ C) := by
  intro E G δg d sg J W S Cr lower paired
  let inj := conormalEvaluation_injective Qf ha
  let T := twoHoleColumnMult L (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+((0:ℕ):ℝ)/2) δg 0)
  have read := plateau_conormalGate_value_ae Qf ha mY (d 0) (sg 0)
    (rootRadialCut p₀.h₀ 0) (radial_pad_smooth p₀.pos 0).1 (radial_pad_smooth p₀.pos 0).2
  have gate := Γ.physical_statement_gate_fixed c R hδ i hi η hη Z ζ r_obs p q
    (rootRadialCut p₀.h₀ 0) (J 0).value (fun v =>
      (read v).trans (Filter.Eventually.of_forall fun y =>
        congrArg (fun g => rootRadialCut p₀.h₀ 0 y • twoHoleColumnMult L g (v y))
          (Γ.physical_output_symbol η hη c R Z ζ r_obs p q δ i)))
  refine physical_output_family (ipF := physicalGraphIP E mY) G J p₀.χ (W.compLpL 2 volX)
    Cr.column S (cutMul e.η e.sm e.cp) p₀.step hε he lower paired ?_ Qs.evaluation r s _ ?_
  · intro U k a pos
    exact physical_output_chart E inj mY p₀ e (J 0) T read U (k := k) (E₀ := E₀) (E₁ := E₁) pos
  · intro k a u paid
    exact physical_output_carrier Qf Qs ha hf hs mY (A := G.fibre) rfl (J := (J 0).value)
      gate (χ := p₀.χ 0) (p₀.cuts.smooth 0).continuous (p₀.cuts.compact 0) r s
      (fun x hx => p₀.cuts.core 0 ‖x‖ ((mem_ball_zero_iff.mp hx).le.trans core)) u paid

end ThermalCrystals.Ground.GroundCell
