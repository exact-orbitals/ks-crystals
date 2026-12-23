module

public import ThermalCrystals.Ground.AngularTagPlateau
public import ThermalCrystals.Ground.AngularTensorIntegrals
public import ThermalCrystals.Ground.AngularGaugedFirstNorm

/-! # The two tested kinetic forms of the y-gauged Γ -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open ColumnRegularity Interacting
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys

/-- The tagged kinetic operators of the original y-gauged product
equation, localized after differentiation. -/
def gaugedTaggedKinetics (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) (z : P) : K × K :=
  let xy := fun (x y : Phys) => (greenProjection S c+greenProjection S x,greenProjection S R+greenProjection S y)
  let m := cut.χ (z.1+c)*cut.η (z.2+R)
  let f := fun y => Γ.twoColumn hn (xy z.1 y)
  let d := fun j y => Γ.twoColumnGradSecond hn j (xy z.1 y)
  let dd := fun j t y => Γ.twoLevelColumn hn (secondTagGradient hn (secondTagGradient hn Γ.cell.ψ j) t) (xy z.1 y)
  (m • T (cuspGauge ζ z.2 • Γ.twoTagKinFirst hn (xy z.1 z.2)),
    m • T ((-(1/2):ℝ) • ∑ i, cuspGaugeDD ζ f d dd i i z.2))

theorem inner_real_scalar (r : ℝ) (w u : K) :
    ⟪w,r • u⟫_ℂ=(r:ℂ)*⟪w,u⟫_ℂ :=
  (congrArg (inner ℂ w) (Complex.coe_smul r u).symm).trans (inner_smul_right ..)

end GroundCell
end ThermalCrystals.Ground
