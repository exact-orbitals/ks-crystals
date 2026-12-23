module

public import ThermalCrystals.Ground.LiftEnergyGraph
public import ThermalCrystals.Ground.LiftChartEnergy
public import ThermalCrystals.Ground.LiftTransverseMask
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The inner product on an energy graph used as a fibre

`graphInner` is the submodule inner product on an energy graph, to be opted into locally when
that graph is the fibre of another graph. `gradient_eq`: equal columns have equal weak gradient
rows.
-/

@[expose] public noncomputable section
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity.GraphTransport

variable {n : ℕ} {F G H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The scalar product
is inherited from the energy rows with their kinetic normalization. -/
abbrev graphInner (m : ℕ) (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph m I) :=
  Submodule.innerProductSpace (energyGraph m I)

/-- A global equality of columns identifies the Cartesian weak rows
without choosing any pointwise values. -/
theorem gradient_eq {f g : Column n H} {df dg : Fin n → Column n H}
    (hf : HasHilbertWeakGradientN f (fun i => df i))
    (hg : HasHilbertWeakGradientN g (fun i => dg i))
    (e : f = g) (i : Fin n) : df i = dg i := by
  subst g
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ hd hc
  have a := hf φ hd hc (EuclideanSpace.single i 1)
  have b := hg φ hd hc (EuclideanSpace.single i 1)
  simpa [ite_smul] using neg_injective (a.symm.trans b)

end ThermalCrystals.Ground.LiftRegularity.GraphTransport
