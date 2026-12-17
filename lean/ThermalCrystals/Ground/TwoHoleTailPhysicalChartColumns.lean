import ThermalCrystals.Ground.GenericConormalWordSources
import ThermalCrystals.Ground.GenericAngularSupportedFibre

/-! Make the Hilbert structure of the ambient graph explicit at
column boundaries. Both abbreviations reduce to the existing objects. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

abbrev PhysicalChartColumns {F H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : F →L[ℂ] H) (N : ℕ) := ConormalChartColumns E N

namespace TransverseDomain

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

abbrev physicalGraphIP {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) :
    InnerProductSpace ℂ ↥(graph (embed E mY)) :=
  instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
    (Q := ↥(supported Q mY)) (K := K) (embed E mY)

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
