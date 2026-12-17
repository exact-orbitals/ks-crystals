import ThermalCrystals.GridStateClosure
import ThermalCrystals.OperatorLayerEntropyContinuity

/-! # Trace topology and compact kinetic sublevels of actual fibre states -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer
local instance stateOperatorNormedGroup : NormedAddCommGroup (CellHilbert →L[ℂ] CellHilbert) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance stateOperatorNormedSpace : NormedSpace ℂ (CellHilbert →L[ℂ] CellHilbert) :=
  ContinuousLinearMap.toNormedSpace
open DensityMatrix OperatorLayerEntropy OperatorLayerEntropyContinuity

/-- Spectral records carry the trace pseudometric: different presentations of the same
operator have distance zero. This retains the actual finite-kinetic record as a point. -/
instance fibreTracePseudoMetric (L : Lattice) (κ : Fin 3 → ℝ) :
    PseudoMetricSpace (FibreState L κ) :=
  PseudoMetricSpace.induced (fun γ : FibreState L κ => γ.matrix.traceFunctional) inferInstance

theorem fibreTrace_isInducing (L : Lattice) (κ : Fin 3 → ℝ) :
    IsInducing (fun γ : FibreState L κ => γ.matrix.traceFunctional) := ⟨rfl⟩

/-- The finite kinetic energy of an actual fibre state. -/
def fibreKinetic {L : Lattice} {κ : Fin 3 → ℝ} (γ : FibreState L κ) : ℝ :=
  γ.matrix.kineticEnergy L κ γ.finite_kinetic

/-- Entropy is finite for every state in a reduced Bloch fibre, by A1. -/
def fibreEntropy {L : Lattice} {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (γ : FibreState L κ) : ℝ :=
  γ.matrix.entropy (entropy_summable γ.matrix L hκ γ.finite_kinetic)

theorem fibreKinetic_eq_of_trace_eq {L : Lattice} {κ : Fin 3 → ℝ}
    (γ η : FibreState L κ) (he : γ.matrix.traceFunctional = η.matrix.traceFunctional) :
    fibreKinetic γ = fibreKinetic η := by
  have hop : γ.matrix.operator = η.matrix.operator :=
    operator_eq_of_traceDistance_zero (by simp only [traceDistance, he, sub_self, norm_zero])
  exact congrArg ENNReal.toReal (kineticENN_eq_of_operator_eq hop L κ)

/-- Closedness is pulled back from the proved closed actual trace image. -/
theorem fibre_kinetic_sublevel_closed (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (K : ℝ) :
    IsClosed {γ : FibreState L κ | fibreKinetic γ ≤ K} := by
  have heq : {γ : FibreState L κ | fibreKinetic γ ≤ K} =
      (fun γ : FibreState L κ => γ.matrix.traceFunctional) ⁻¹'
        {F | ∃ η : DensityMatrix, ∃ hT : η.FiniteKinetic L κ,
          η.kineticEnergy L κ hT ≤ K ∧ F = η.traceFunctional} := by
    ext γ
    constructor
    · exact fun h => ⟨γ.matrix, γ.finite_kinetic, h, rfl⟩
    · rintro ⟨η, hT, hK, he⟩
      change fibreKinetic γ ≤ K
      rw [fibreKinetic_eq_of_trace_eq γ ⟨η, hT⟩ he]
      exact hK
  rw [heq]
  exact (kinetic_state_image_closed L hκ K).preimage (fibreTrace_isInducing L κ).continuous

/-- Actual fibre kinetic sublevels are compact, including all spectral presentations. -/
theorem fibre_kinetic_sublevel_compact (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (K : ℝ) :
    IsCompact {γ : FibreState L κ | fibreKinetic γ ≤ K} := by
  rw [(fibreTrace_isInducing L κ).isCompact_iff]
  convert kinetic_state_image_compact L hκ K using 1
  ext F
  constructor
  · rintro ⟨γ, hK, rfl⟩
    exact ⟨γ.matrix, γ.finite_kinetic, hK, rfl⟩
  · rintro ⟨γ, hT, hK, rfl⟩
    exact ⟨⟨γ, hT⟩, hK, rfl⟩

theorem fibreKinetic_lowerSemicontinuous (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    LowerSemicontinuous (fibreKinetic : FibreState L κ → ℝ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  exact fibre_kinetic_sublevel_closed L hκ

/-- A1's sequential entropy continuity becomes continuity on each actual kinetic box. -/
theorem fibreEntropy_continuousOn (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (K : ℝ) :
    ContinuousOn (fibreEntropy hκ) {γ : FibreState L κ | fibreKinetic γ ≤ K} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro γ η hconv
  have ht : Tendsto (fun j => (γ j).val.matrix.traceFunctional) atTop
      (𝓝 η.val.matrix.traceFunctional) :=
    (((fibreTrace_isInducing L κ).continuous.comp continuous_subtype_val).tendsto η).comp hconv
  exact entropy_tendsto L hκ (fun j => (γ j).val.finite_kinetic) η.val.finite_kinetic K
    (fun j => (γ j).property) η.property ht

end ThermalCrystals.GridMinimizer
