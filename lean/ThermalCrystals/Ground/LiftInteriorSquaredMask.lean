import ThermalCrystals.Ground.LiftInteriorEquation
import ThermalCrystals.Ground.LiftWeightedLocalized
import ThermalCrystals.Ground.LiftPhysicalMaskedEnergy

/-! # Local differentiation on the range of the physical squared mask -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private twice_range from ThermalCrystals.Ground.LiftPhysicalMaskedEnergy
variable {n : ℕ} {F H V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem transverseMask_cutEnergy (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (χ : Cutoff n) (θ : energyGraph n I) :
    transverseMask I A K compat (cutEnergy I χ θ)=cutEnergy I χ (transverseMask I A K compat θ) := by
  apply ext_inner_left ℝ
  intro z
  simp only [energy_inner,transverseMask_transverse,cutEnergy_transverse,cutEnergy_gradient,
    transverseMask_value,transverseMask_gradient,cutColumn_compLp,map_add]

/-- A weak equation whose admissible transverse directions contain the image
of the squared physical mask supplies precisely the tests in the energy gain. -/
theorem squared_mask_equation_of_admissible (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (D : F → Prop) (range : ∀ f, D (A (A f)))
    (w : energyGraph n I) (G : Column n H) (S : Column n F) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ → (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
      EnergyEquationAt I w θ G S) (v : energyGraph n I) (inside : InteriorEnergyTest I U v) :
    EnergyEquationAt I w (transverseMask I A K compat (transverseMask I A K compat v)) G S :=
  base _ (transverseMask_interior I A K compat (transverseMask_interior I A K compat inside))
    ((twice_range I A K compat v).mono (fun _ ⟨f,e⟩ => e ▸ range f))

end ThermalCrystals.Ground.LiftRegularity
