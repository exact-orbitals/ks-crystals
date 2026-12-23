module

public import ThermalCrystals.PrescribedDensitySpectralAverage
public import ThermalCrystals.PrescribedDensityForward

/-! The density and the energy density of a potential in `L²`, computed from one choice of Bloch
orbitals. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.PrescribedDensity
local notation "V" => Lp ℝ 2 μcell

/-- A density represented by the potential `v`. -/
def forwardDensityFn (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : Cell → ℝ :=
  (exists_forward (L:=L) hβ μ (Lp.memLp v)).choose

/-- A Bloch representation of this density. -/
def forwardDensityRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) :
    BlochFDRep L β μ v (forwardDensityFn L hβ μ v) :=
  (exists_forward (L:=L) hβ μ (Lp.memLp v)).choose_spec.choose

/-- The eigenbasis chosen for the potential `v` at quasimomentum `k`. -/
def forwardBasis (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) (k : BZ) :=
  (forwardDensityRep L hβ μ v).E k.val

/-- The continuous density of the potential `v`, per unit volume. -/
def forwardDensity (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : C(Cell,ℝ) :=
  cartesianZoneField L (fun k => densityFibre (forwardBasis L hβ μ v k) β μ)

/-- The continuous energy density of the potential `v`, per unit volume. -/
def forwardSignedEnergy (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : C(Cell,ℝ) :=
  cartesianZoneField L (fun k => energyFibre (forwardBasis L hβ μ v k) β μ)

/-- The chosen orbitals represent the continuous density of `v`. -/
def forwardBlochRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) :
    BlochFDRep L β μ v (forwardDensity L hβ μ v) where
  E := (forwardDensityRep L hβ μ v).E
  summable := (forwardDensityRep L hβ μ v).summable
  integrable := (forwardDensityRep L hβ μ v).integrable
  density := by
    have h := density_average_ae hβ (Lp.memLp v) (forwardDensityRep L hβ μ v)
    filter_upwards [h,(forwardDensityRep L hβ μ v).density] with x he hd
    exact (congrArg (L.vol*·) he).trans hd

end ThermalCrystals.PrescribedDensity
