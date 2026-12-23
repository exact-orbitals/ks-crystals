module

public import ThermalCrystals.DensityMatrixBasic

/-!
# The trace norm of density matrices

A density matrix acts on bounded operators by `B ↦ Tr(γB)`. The norm of this functional is the
trace norm. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.DensityMatrix

local instance traceOperatorNormedGroup : NormedAddCommGroup (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance traceOperatorNormedSpace : NormedSpace ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedSpace

/-- The vector functional B ↦ ⟨u,Bu⟩ on bounded operators. -/
def vectorFunctional (u : Lp ℂ 2 μcell) : StrongDual ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) u)

lemma norm_vectorFunctional_le (u : Lp ℂ 2 μcell) : ‖vectorFunctional u‖ ≤ ‖u‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro B
  change ‖inner ℂ u (B u)‖ ≤ ‖u‖ ^ 2 * ‖B‖
  calc
    ‖inner ℂ u (B u)‖ ≤ ‖u‖ * ‖B u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖B‖ * ‖u‖) := mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg _)
    _ = _ := by ring

lemma functional_summable (γ : DensityMatrix) :
    Summable (fun i => (γ.n i : ℂ) • vectorFunctional (γ.vector i)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ γ.trace_summable
  intro i
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg i)]
  have hi : ‖vectorFunctional (γ.vector i)‖ ≤ 1 := by
    simpa only [γ.vector_norm, one_pow] using norm_vectorFunctional_le (γ.vector i)
  nlinarith [γ.occ_nonneg i]

/-- The functional `B ↦ Tr(γB)` on bounded operators. -/
def traceFunctional (γ : DensityMatrix) : StrongDual ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ∑' i, (γ.n i : ℂ) • vectorFunctional (γ.vector i)

/-- The trace norm of the difference of two density matrices. It is zero when they have the same
operator. -/
def traceDistance (γ η : DensityMatrix) : ℝ := ‖γ.traceFunctional - η.traceFunctional‖

lemma traceFunctional_apply (γ : DensityMatrix) (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :
    γ.traceFunctional B = ∑' i, (γ.n i : ℂ) * inner ℂ (γ.vector i) (B (γ.vector i)) := by
  exact (ContinuousLinearMap.apply ℂ ℂ B).map_tsum γ.functional_summable

/-- The trace pairing with a rank-one operator is a matrix element of the operator of `γ`. -/
theorem traceFunctional_rankOne (γ : DensityMatrix) (u v : Lp ℂ 2 μcell) :
    γ.traceFunctional (rankOne ℂ v u) = inner ℂ u (γ.operator v) := by
  rw [γ.traceFunctional_apply]
  have he := ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) v)).map_tsum γ.operator_summable
  change _ = ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) v)) γ.operator
  rw [show γ.operator = ∑' i, (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i) from rfl, he]
  apply tsum_congr
  intro i
  simp only [rankOne_apply, inner_smul_right, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  change _ = inner ℂ u ((γ.n i : ℂ) • (inner ℂ (γ.vector i) v • γ.vector i))
  rw [inner_smul_right, inner_smul_right]
  ring

/-- The pairing with a bounded operator is Lipschitz in the trace norm. -/
theorem traceFunctional_difference_le (γ η : DensityMatrix)
    (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :
    ‖γ.traceFunctional B - η.traceFunctional B‖ ≤ γ.traceDistance η * ‖B‖ :=
  (γ.traceFunctional - η.traceFunctional).le_opNorm B

lemma traceDistance_nonneg (γ η : DensityMatrix) : 0 ≤ γ.traceDistance η := by
  change 0 ≤ ‖γ.traceFunctional - η.traceFunctional‖
  exact norm_nonneg _

/-- The pairing with the identity is the trace. -/
theorem traceFunctional_id (γ : DensityMatrix) :
    γ.traceFunctional (ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell)) = (γ.trace : ℂ) := by
  rw [γ.traceFunctional_apply]
  have hv (i : ℕ) : inner ℂ (γ.vector i)
      ((ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell)) (γ.vector i)) = 1 := by
    simp [inner_self_eq_norm_sq_to_K, γ.vector_norm]
  simp_rw [hv, mul_one]
  exact (Complex.ofRealCLM.map_tsum γ.trace_summable).symm

end ThermalCrystals.DensityMatrix
