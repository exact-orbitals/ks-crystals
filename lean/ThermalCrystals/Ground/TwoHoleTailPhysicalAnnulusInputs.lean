import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusGate
import ThermalCrystals.Ground.TwoHoleTailPhysicalRetainedWeak

/-! Both transfer hypotheses of physical_retained_shell on the
literal chart and step sequence of the retained family. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)

theorem physical_literal_shell_inputs {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green} {X Y : Cell} {width C α b r : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α)
    (mY : MeasurableSet (ball (0:Phys) b))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg)
    {top : ℕ} (one : 1 ≤ top) (p₀ : PhysicalPairScales top b r) (e : PhysicalPairCut b) :
    let E := conormalEvaluation Q α
    let G := conormalTransverseChart Q ha mY
    let d := fun k : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q ha mY (d k) (sg k) p₀.pos k
    (∀ z, ‖(J 0).value z‖ ≤ ‖(J 1).value z‖) ∧
      PhysicalRetainedWeak (ipF := physicalGraphIP E mY) G (J 1).value
        (graphShift E mY e.η e.sm e.cp e.off) p₀.step := by
  intro E G d sg J
  refine ⟨Γ.physical_literal_gate_norm Q ha mY η hη c R Z ζ r_obs p q δg hδg p₀.pos 0, ?_⟩
  let W := twoHoleColumnMult L (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+((1:ℕ):ℝ)/2) δg 1)
  exact physical_retained_first_weak E (conormalEvaluation_injective Q ha) mY one p₀ e (J 1).value W
    (plateau_conormalGate_value_ae Q ha mY (d 1) (sg 1) _
      (radial_pad_smooth p₀.pos 1).1 (radial_pad_smooth p₀.pos 1).2)

end ThermalCrystals.Ground.GroundCell
