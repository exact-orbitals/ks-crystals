import ThermalCrystals.Ground.LiftPhysicalDerivativeRows
import Mathlib.Topology.MetricSpace.Thickening

/-! # Differentiating a weak energy equation inside the original open chart -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Physical values supported on a compact subset of the original chart. -/
def InteriorEnergyTest (I : F →L[ℝ] H) (U : Set (Space n)) (θ : energyGraph n I) : Prop :=
  ∃ C : Set (Space n), IsCompact C ∧ C ⊆ U ∧ ∀ᵐ x ∂volume, x ∉ C → energyValue I θ x=0

theorem cutEnergy_interior (I : F →L[ℝ] H) (U : Set (Space n)) (χ : Cutoff n)
    (inside : tsupport (⇑χ) ⊆ U) (θ : energyGraph n I) : InteriorEnergyTest I U (cutEnergy I χ θ) := by
  refine ⟨_,χ.hasCompactSupport,inside,?_⟩
  rw [cutEnergy_value]
  filter_upwards [cutColumn_ae χ (energyValue I θ)] with x hx
  exact fun h => by rw [hx,image_eq_zero_of_notMem_tsupport h,zero_smul]

end ThermalCrystals.Ground.LiftRegularity
