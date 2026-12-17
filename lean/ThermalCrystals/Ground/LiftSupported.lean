import ThermalCrystals.Ground.LiftChartCutoff

/-! # Using a local equality under a supported multiplier -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace ThermalCrystals.Ground.LiftRegularity

/-- A scalar supported in the comparison set turns local almost
everywhere agreement into global agreement after multiplication. -/
theorem smul_of_local {X H : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X}
    {O : Set X} {t : X → ℝ} {f g : X → H}
    (ho : MeasurableSet O) (sub : tsupport t ⊆ O) (same : f =ᵐ[μ.restrict O] g) :
    (fun z => t z • f z) =ᵐ[μ] fun z => t z • g z := by
  filter_upwards [(ae_restrict_iff' ho).mp same] with z hz
  by_cases e : z ∈ tsupport t
  · rw [hz (sub e)]
  · rw [image_eq_zero_of_notMem_tsupport e, zero_smul, zero_smul]

/-- Equality of columns localized inside an open set. -/
theorem cutColumn_of_local {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (χ : Cutoff n) {Ω : Set (Space n)} (ho : IsOpen Ω) (sub : tsupport (⇑χ) ⊆ Ω)
    (u v : Column n H) (same : ⇑u =ᵐ[volume.restrict Ω] ⇑v) :
    cutColumn χ u = cutColumn χ v := by
  apply Lp.ext
  exact (cutColumn_ae χ u).trans ((smul_of_local ho.measurableSet sub same).trans
    (cutColumn_ae χ v).symm)

end ThermalCrystals.Ground.LiftRegularity
