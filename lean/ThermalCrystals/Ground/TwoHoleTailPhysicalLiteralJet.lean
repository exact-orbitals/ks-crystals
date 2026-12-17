import ThermalCrystals.Ground.TwoHoleTailPhysicalWordJet
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedJet
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection

/-! Read the local first and second tests for every selected x word.
The second test uses the localized graph of axis i, before applying
axis j and the inverse wider spectator weight. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

attribute [local irreducible] graph supported embed conormalEvaluation
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ
local notation "volX" => (volume : Measure Phys)

open private output_radial_one from ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection

theorem physical_literal_word_jet {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green} {X Y : Cell} {width Cf α b t : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width Cf) (ha : 0 < α)
    (mY : MeasurableSet (ball (0:Phys) b))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδg : 0 < δg)
    {top : ℕ} (p₀ : PhysicalPairScales top b t) {r s : ℝ}
    (core : r ≤ t/(2*((top:ℝ)+2))) (sy : s ≤ p₀.h₀) (j₀ : ℕ) :
    let E := conormalEvaluation Q α
    let G := conormalTransverseChart Q ha mY
    let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let J := fun j => conormalDriftRadialGate Q ha mY (d j) (sg j) p₀.pos j
    let W := twoHoleColumnMult L (Γ.twoHoleWeightRep η hη c R Z ζ r_obs (-p) (-(q+1/2)))
    ∀ (col : List ConormalGenerator → GraphColumn E mY)
      (V : List ConormalGenerator → Fin 3 → GraphColumn E mY),
      (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i, ∀ᵐ x ∂volX,
        (G.kinetic.compLp (V σ i)) x = p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col σ)) x)) →
      ∀ k : ℕ, PhysicalJointJet (fun σ => physicalKineticWord (ipF := physicalGraphIP E mY)
        G (J 0).value (W.compLpL 2 volX) k (col σ) (V σ)) j₀ r s := by
  intro E G d sg J W col V read k
  letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) := physicalGraphIP E mY
  let inj := conormalEvaluation_injective Q ha
  let T := twoHoleColumnMult L (Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δg 0)
  have gate (v : Lp Kₛ 2 volX) :
      ∀ᵐ y ∂volX, y ∈ ball (0:Phys) p₀.h₀ → (J 0).value v y = T (v y) := by
    have h := plateau_conormalGate_value_ae Q ha mY (d 0) (sg 0)
      (rootRadialCut p₀.h₀ 0) (radial_pad_smooth p₀.pos 0).1 (radial_pad_smooth p₀.pos 0).2 v
    filter_upwards [h] with y hy inside
    simpa only [output_radial_one p₀.pos inside, one_smul, Nat.cast_zero, zero_div, add_zero, T] using hy
  refine physical_word_jet (ipF := ip) G (J 0).value (W.compLpL 2 volX) k col V j₀
    core sy T gate ?_ ?_
  · intro σ _ i
    exact physical_tail_first T _ _ (physical_graph_tail_axis E inj mY (col σ) i k)
  · intro σ hσ i j
    exact Γ.physical_literal_tail_derivative Q ha mY η hη c R Z ζ r_obs p q δg hp hq hδg
      p₀ (col σ) (V σ i) i (read σ hσ i) j k

end ThermalCrystals.Ground.GroundCell
