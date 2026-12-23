module

public import ThermalCrystals.Ground.AngularCuspEquation
public import ThermalCrystals.Ground.MultiplierTagTrace
public import ThermalCrystals.Ground.TwoHoleProductEquation

/-! # The y-gauged ordered ground-column graph in the two-tag chart -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "volP" => (volume : Measure (Phys × Phys))

/-- The empty-word graph after gauging only the second coordinate.
Both kinetic traces use Γ's Fourier derivatives. The first Coulomb
pole is unchanged, while the second contributes the radial drift and the
negative half-square shift. The same full-measure set works for all charges. -/
theorem twoColumn_yGauge_graph (Γ : GroundCell M l hl) (hN : 2≤N) (c R : Cell) :
    let xy := fun x y => (c+greenProjection S x,R+greenProjection S y)
    let v := fun x y => Γ.twoColumn hN (xy x y)
    let i := secondTagIndex (n:=N-2) (show N=(N-2)+2 by omega)
    let d := fun x (j : Fin 3) y => Γ.twoLevelColumn hN (fun k => hardySectorGradient S (Γ.cell.ψ k) i j) (xy x y)
    let dd := fun x (j t : Fin 3) y => Γ.twoLevelColumn hN (fun k =>
      hardySectorGradient S (hardySectorGradient S (Γ.cell.ψ k) i j) i t) (xy x y)
    ∀ᵐ z : Phys × Phys ∂volP, ∀ Z ζ : ℝ,
      cuspGauge ζ z.2 • (Γ.twoTagKinFirst hN (xy z.1 z.2) - (Z/‖z.1‖) • v z.1 z.2) +
      ((-(1/2):ℝ) • (∑ j, cuspGaugeDD ζ (v z.1) (d z.1) (dd z.1) j j z.2) +
        ζ • (∑ j, cuspDirection j z.2 • cuspGaugeD ζ (v z.1) (d z.1) j z.2) -
        (ζ^2/2) • (cuspGauge ζ z.2 • v z.1 z.2)) +
      cuspGauge ζ z.2 • Γ.twoHoleRestGraph hN c R Z ζ z = 0 := by
  intro xy v i d dd
  have trace := ae_twoHoleChart S c R (Γ.twoLevelColumn_tag_trace hN i)
  have puncture : ∀ᵐ z : Phys × Phys ∂volP, z.2≠0 := Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Phys))
  filter_upwards [trace,Γ.ae_twoHoleGraph hN c R,puncture] with z tr eqn hz Z ζ
  rw [cuspGauge_kinetic_identity ζ (v z.1) (d z.1) (dd z.1) hz]
  change (∑ j, dd z.1 j j z.2) = (-2:ℂ) • Γ.twoTagKinSecond hN (xy z.1 z.2) at tr
  rw [tr]
  have raw := eqn Z ζ
  change (Γ.twoTagKinFirst hN (xy z.1 z.2) - ((Z/‖z.1‖ : ℝ):ℂ) • v z.1 z.2) +
    (Γ.twoTagKinSecond hN (xy z.1 z.2) - ((ζ/‖z.2‖ : ℝ):ℂ) • v z.1 z.2) =
    -Γ.twoHoleRestGraph hN c R Z ζ z at raw
  rw [Complex.coe_smul,Complex.coe_smul] at raw
  have co : (((3:ℕ):ℝ)-1)*ζ/(2*‖z.2‖)=ζ/‖z.2‖ := by ring
  have k₂ (f : K) : (-(1/2):ℝ) • ((-2:ℝ) • f)=f := by module
  rw [co]
  let A := Γ.twoTagKinSecond hN (xy z.1 z.2)
  have collapse : (-(1/2):ℝ) • ((-2 : ℂ) • A) = A := by
    rw [show (-2:ℂ)=((-2:ℝ):ℂ) by norm_num,Complex.coe_smul]
    exact k₂ A
  rw [collapse]
  rw [←smul_add]
  exact (congrArg (fun v : K => cuspGauge ζ z.2 • v + cuspGauge ζ z.2 • Γ.twoHoleRestGraph hN c R Z ζ z) raw).trans
    (by rw [smul_neg,neg_add_cancel])

end GroundCell
end ThermalCrystals.Ground
