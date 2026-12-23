module

public import ThermalCrystals.Ground.TwoHoleHeldForm
public import ThermalCrystals.Ground.TwoColumnGraph

/-! # Agreement of the regular two-hole form with the two-tag graph -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q * l^3

/-- A common full-measure set of tag positions on which every spectator test sees the
held potential of the Hamiltonian. -/
theorem ae_twoHoleCoulombPotential {n : ℕ} (hN : N = n+2)
    (g : GreenLocalRepresentative S E.cell.green) :
    ∀ᵐ xy ∂(cellMeasure S).prod (cellMeasure S), ∀ᵐ p : TwoColumnIndex n ∂twoTagColumnMeasure S n,
      twoHoleCoulombPotential M l hl hN g.value xy.1 xy.2 p.2.2.2 =
        coulomb M l hl E.cell.green
          (twoTagJoin hN (((xy.1,p.2.1),(xy.2,p.2.2.1)),p.2.2.2)) := by
  have h := ae_twoTagSlice S hN (coulomb_congr_ae M l hl g.ae_eq)
  filter_upwards [h] with xy hxy
  apply ae_columnMeasure'
  intro k
  filter_upwards [hxy] with z hz
  exact (coulomb_twoTagJoin_spin M l hl hN g.value xy.1 xy.2 z.1 z.2.1 z.2.2).symm.trans hz

/-- The regular multiplier acting on the column of two removed electrons. The same exceptional
set works for every selection of local coordinates and charges for the two tags. -/
theorem ae_twoHoleRegularPotential_column (hN : 2 ≤ N) (g : GreenLocalRepresentative S E.cell.green) :
    ∀ᵐ xy ∂(cellMeasure S).prod (cellMeasure S), ∀ᵐ p : TwoColumnIndex (N-2) ∂twoTagColumnMeasure S (N-2),
      ∀ (c R : Cell) (Z ζ : ℝ) (x y : Phys),
      xy = (c + toCell (toCoord S x), R + toCell (toCoord S y)) →
      x ∈ ball 0 (greenInjectivityRadius S) → y ∈ ball 0 (greenInjectivityRadius S) →
      x ≠ 0 → y ≠ 0 →
      (E.twoHoleRegularPotential (n := N-2) (by omega) g c R Z ζ x y p.2.2.2 : ℂ) *
        E.twoColumnFun hN xy p = E.twoPotentialColumnFun hN xy p +
          ((Z/‖x‖ + ζ/‖y‖ - E.groundEnergy : ℝ) : ℂ) * E.twoColumnFun hN xy p := by
  filter_upwards [E.ae_twoHoleCoulombPotential (n := N-2) (by omega) g] with xy hxy
  filter_upwards [hxy] with p hp
  intro c R Z ζ x y hchart hx hy hx₀ hy₀
  subst xy
  unfold twoHoleRegularPotential twoPotentialColumnFun twoColumnFun
  rw [twoHolePoleCorrection_offSite g hx hx₀, twoHolePoleCorrection_offSite g hy hy₀]
  dsimp only at hp
  rw [hp]
  push_cast
  ring

/-- Subtracting the two bare nuclear poles from the tag Hamiltonians and adding them to the
Hamiltonian of the spectators leaves the graph equation unchanged. -/
theorem ae_twoColumn_graph_regular (hN : 2 ≤ N) :
    ∀ᵐ xy ∂(cellMeasure S).prod (cellMeasure S), ∀ (Z ζ : ℝ) (x y : Phys),
      let F := E.twoColumn hN xy
      let a : ℂ := (Z / ‖x‖ : ℝ)
      let b : ℂ := (ζ / ‖y‖ : ℝ)
      (E.twoTagKinFirst hN xy - a • F) + (E.twoTagKinSecond hN xy - b • F) +
        (E.twoRestKinColumn hN xy + E.twoPotentialColumn hN xy -
          (E.groundEnergy : ℂ) • F + (a+b) • F) = 0 := by
  filter_upwards [E.twoColumn_graph hN] with xy hx
  intro Z ζ x y F a b
  rw [add_smul]
  linear_combination (norm := abel) hx

end GroundCell
end ThermalCrystals.Ground
