module

public import ThermalCrystals.Ground.AdjointTagTest
public import ThermalCrystals.Ground.LiftTransverseMask
public import ThermalCrystals.Ground.LiftInteriorEquation
public import ThermalCrystals.Ground.NormingFormMultiplier
public import ThermalCrystals.Ground.AngularSpectatorMultiplier
public import ThermalCrystals.Ground.TwoHoleTailWeights
public import ThermalCrystals.Ground.NestedTwoTagMasks

/-! The adjoint test for the two-tag equation with the weighted spectator mask. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The adjoint derivative product applied to a squared cutoff and squared mask of the
differentiated energy vector. -/
def localizedAdjointVector (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (ha : I.comp A = K.comp I) (χ : Cutoff n) (ss : List (CoordinateStep n))
    (w : energyGraph n I) : energyGraph n I :=
  let v := coordinateEnergyProduct I ss w
  let mv := transverseMask (n := n) I A K ha
  adjointEnergyProduct I ss (cutEnergy I χ (cutEnergy I χ (mv (mv v))))

omit [CompleteSpace F] in
/-- With sufficient cutoff clearance and a mask fixing the inner multiplier, the adjoint vector is
an interior test fixed by the outer mask. -/
theorem localizedAdjointVector_spec (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K J : H →L[ℝ] H)
    (ha : I.comp A = K.comp I) (hJ : ∀ f : H, J (K f) = K f)
    (χ : Cutoff n) (ss : List (CoordinateStep n)) (w : energyGraph n I)
    {D : Set (Euclid n)} {margin : ℝ}
    (small : (ss.map fun s => ‖s.shift‖).sum ≤ margin)
    (collar : ∀ z ∈ tsupport (⇑χ), closedBall z margin ⊆ D) :
    let t := localizedAdjointVector I A K ha χ ss w
    InteriorEnergyTest I D t ∧
      ∀ᵐ z ∂(volume : Measure (Euclid n)), J (energyValue I t z) = energyValue I t z := by
  let mv := transverseMask (n := n) I A K ha
  let v := coordinateEnergyProduct I ss w
  let u := cutEnergy I χ (cutEnergy I χ (mv (mv v)))
  have hmv : ⇑(energyValue I (mv (mv v))) =ᵐ[volume] fun z =>
      K (energyValue I (mv v) z) := by
    change ⇑(energyValue I (transverseMask I A K ha (mv v))) =ᵐ[volume] _
    rw [transverseMask_value]
    exact K.coeFn_compLpL _
  have hcut : ⇑(energyValue I u) =ᵐ[volume]
      fun z => χ z • energyValue I (cutEnergy I χ (mv (mv v))) z := by
    change ⇑(energyValue I (cutEnergy I χ _)) =ᵐ[volume] _
    rw [cutEnergy_value]
    exact cutColumn_ae _ _
  have hcut' : ⇑(energyValue I (cutEnergy I χ (mv (mv v)))) =ᵐ[volume]
      fun z => χ z • energyValue I (mv (mv v)) z := by
    rw [cutEnergy_value]
    exact cutColumn_ae _ _
  have hfixed : ∀ᵐ z ∂(volume : Measure (Euclid n)), J (energyValue I u z) =
      energyValue I u z := by
    filter_upwards [hcut, hcut', hmv] with z hz hz' hm
    rw [hz, hz', hm, map_smul, map_smul]
    exact congrArg (fun a : H => χ z • (χ z • a)) (hJ _)
  have hzero : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∉ tsupport (⇑χ) → energyValue I u z = 0 := by
    filter_upwards [hcut] with z hz
    intro hout
    rw [hz, image_eq_zero_of_notMem_tsupport hout, zero_smul]
  exact ⟨⟨_, adjointSupport_compact ss χ.hasCompactSupport, adjointSupport_subset_of_collar ss small collar,
      adjointEnergyProduct_zero I ss u hzero⟩,
    adjointEnergyProduct_fixed I J ss u hfixed⟩

end ThermalCrystals.Ground.LiftRegularity

