import ThermalCrystals.Ground.OneHoleJetLiftPayment

/-! # A physical mode with its first mixed graphs and differentiated source

The smaller ball restricts the readout and the tests of the same physical
mode. The outer plateau, spectator form and source column stay fixed.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

private theorem restrict_mode {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c : Phys} {δ Z r R shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
    {Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 4 / (l : ℝ)) shift}
    {d : ℕ} {a : Fin (2*d+1)} {χ : Cutoff (2*d+3)}
    {w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ)}
    {F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))}
    (le : r ≤ R) (mode : OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F) :
    OneHoleLiftMode E g c δ Z r shift η hη Q d a χ w F := by
  have sub : ball (0 : PartialWaveSpace d) r ⊆ ball 0 R := ball_subset_ball le
  have tag : ball (0 : Phys) r ⊆ ball 0 R := ball_subset_ball le
  refine ⟨fun X h => mode.plateau X (sub h),mode.value.mono (fun _ e h => e (sub h)),?_,?_⟩
  · intro S n z k
    obtain ⟨P,A,du,weak,read,act,src⟩ := mode.source
    exact ⟨P,A,du,weak,read.mono (fun _ e h => e (tag h)),act.mono (fun _ e h => e (tag h)),src⟩
  · intro I z θ ht support
    obtain ⟨C,compact,incl,zero⟩ := ht
    exact mode.law θ ⟨C,compact,incl.trans sub,zero⟩ support

end ThermalCrystals.Ground
