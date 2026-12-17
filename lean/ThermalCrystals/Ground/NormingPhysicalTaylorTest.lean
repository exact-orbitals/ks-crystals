import ThermalCrystals.Ground.NormingPhysicalTaylorSymbol
import ThermalCrystals.Ground.NormingTestCutoff

/-! # The signed point-Coulomb Taylor multipliers on the physical wave test -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy

/-- Only the distances to the other physical nuclei and the spectator hole enter.
The charge at the chosen site is retained in the one-tag increment. -/
theorem normingTaylorSymbol_eq_on_hole {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) {n : ℕ} (hN : M.q*l^3=n+2)
    (c R : Phys) {a t D : ℝ} (ht : 0<t) (fit : ‖toCoordCLM Λ‖*(t+ρ)<2*a)
    (sep : ∀ p, crystalNucleus M p=c ∨ D≤‖c-crystalNucleus M p‖) (clear : t+ρ≤D)
    (inj : ρ<greenInjectivityRadius (Λ.supercell l hl)) (p : ColumnIndex' n)
    (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) (a/(l:ℝ)) n p=1)
    {d : ℕ} (hd : 0<d) (v : Fin d → Phys) :
    let X := greenProjection (Λ.supercell l hl) c
    normingTaylorSymbol M l hl G η X d v (fun i => (p.2.2.2 i).1) =
      iteratedFDeriv ℝ d (fun x => twoHoleOneTagIncrement M l hl g X x p.2.2.2) 0 v / d.factorial := by
  let S := Λ.supercell l hl
  have mem : p∈twoHoleSupport (greenProjection S c) (greenProjection S R) (a/(l:ℝ)) n := by
    by_contra h
    change twoHoleSymbol (greenProjection S c) (greenProjection S R) (a/(l:ℝ)) n p=1 at one
    simp [twoHoleSymbol,h] at one
  apply normingTaylorSymbol_eq_point M l hl hG g η hη hN _ p.2.2.2 inj _ _ hd v
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ht)] with x hx
    have dis : dist (c+x) c≤t := by simpa [dist_eq_norm] using (mem_ball_zero_iff.mp hx).le
    intro i
    have exc := (twoHoleSupport_excludes_packets hl dis (le_trans (le_of_eq (dist_self R)) ht.le) fit fit mem i).1
    simpa only [greenProjection_add] using torusDist_of_notMem_packet (p:=p.2.2.2 i) exc
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ht)] with x hx j s hne
    simpa only [greenProjection_add] using twoHole_nuclear_clearance M l hl sep
      (by linarith only [mem_ball_zero_iff.mp hx,clear] : ‖x‖+ρ ≤ D) j s hne

namespace PhysicalNormingTest
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {c R : Phys} {δ C b K τ ε U : ℝ}
local notation "S" => Λ.supercell l hl
local notation "X" => greenProjection S c
local notation "Y" => greenProjection S R

end PhysicalNormingTest
end ThermalCrystals.Ground
