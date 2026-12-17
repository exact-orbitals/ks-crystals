import ThermalCrystals.OperatorLayerBasic

/-!
# Trace-norm geometry from bounded-operator duality

A trace-class operator is paired with bounded operators by its absolutely convergent nuclear
series. The dual operator norm is its standard trace norm. Compactness will be stated for
the image in this Banach dual, not for nonunique lists of spectral data.
-/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.DensityMatrix

-- Fix the canonical operator-space instances before forming its dual. The C*-algebra
-- inheritance path otherwise gives a second elaboration of the same module structure.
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

/-- The normal trace pairing B ↦ Tr(γB), in the complete dual of bounded operators.
Absolute convergence follows from `functional_summable`. -/
def traceFunctional (γ : DensityMatrix) : StrongDual ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ∑' i, (γ.n i : ℂ) • vectorFunctional (γ.vector i)

/-- Standard variational trace norm of the difference. It is pulled back from the Banach
dual and is a pseudodistance on spectral records, since the records are nonunique. -/
def traceDistance (γ η : DensityMatrix) : ℝ := ‖γ.traceFunctional - η.traceFunctional‖

lemma traceFunctional_apply (γ : DensityMatrix) (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :
    γ.traceFunctional B = ∑' i, (γ.n i : ℂ) * inner ℂ (γ.vector i) (B (γ.vector i)) := by
  exact (ContinuousLinearMap.apply ℂ ℂ B).map_tsum γ.functional_summable

/-- Rank-one tests recover every matrix element of the represented operator. -/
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

/-- Bounded tests are Lipschitz in the trace norm. -/
theorem traceFunctional_difference_le (γ η : DensityMatrix)
    (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :
    ‖γ.traceFunctional B - η.traceFunctional B‖ ≤ γ.traceDistance η * ‖B‖ :=
  (γ.traceFunctional - η.traceFunctional).le_opNorm B

lemma traceDistance_nonneg (γ η : DensityMatrix) : 0 ≤ γ.traceDistance η := by
  change 0 ≤ ‖γ.traceFunctional - η.traceFunctional‖
  exact norm_nonneg _
lemma traceDistance_symm (γ η : DensityMatrix) : γ.traceDistance η = η.traceDistance γ := by
  change ‖γ.traceFunctional - η.traceFunctional‖ = ‖η.traceFunctional - γ.traceFunctional‖
  exact norm_sub_rev _ _

/-- Zero trace distance forces equality of the actual bounded operators. No assertion of
record equality (which would be false) is made. -/
theorem operator_eq_of_traceDistance_zero {γ η : DensityMatrix} (h : γ.traceDistance η = 0) :
    γ.operator = η.operator := by
  have hF : γ.traceFunctional = η.traceFunctional := sub_eq_zero.mp (norm_eq_zero.mp h)
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have he := congrArg (fun F : StrongDual ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) => F (rankOne ℂ v u)) hF
  simpa only [traceFunctional_rankOne] using he

/-- The identity test recovers the particle number. -/
theorem traceFunctional_id (γ : DensityMatrix) :
    γ.traceFunctional (ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell)) = (γ.trace : ℂ) := by
  rw [γ.traceFunctional_apply]
  have hv (i : ℕ) : inner ℂ (γ.vector i)
      ((ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell)) (γ.vector i)) = 1 := by
    simp [inner_self_eq_norm_sq_to_K, γ.vector_norm]
  simp_rw [hv, mul_one]
  exact (Complex.ofRealCLM.map_tsum γ.trace_summable).symm

/-- On a positive density matrix the trace norm is its trace. -/
theorem norm_traceFunctional (γ : DensityMatrix) : ‖γ.traceFunctional‖ = γ.trace := by
  have hterm (i : ℕ) : ‖(γ.n i : ℂ) • vectorFunctional (γ.vector i)‖ ≤ γ.n i := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg i)]
    have hi : ‖vectorFunctional (γ.vector i)‖ ≤ 1 := by
      simpa only [γ.vector_norm, one_pow] using norm_vectorFunctional_le (γ.vector i)
    nlinarith [γ.occ_nonneg i]
  have hs : Summable (fun i => ‖(γ.n i : ℂ) • vectorFunctional (γ.vector i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm γ.trace_summable
  apply le_antisymm
  · exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm γ.trace_summable)
  · have ht := γ.traceFunctional.le_opNorm (ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell))
    have hn : 0 ≤ γ.trace := tsum_nonneg γ.occ_nonneg
    rw [γ.traceFunctional_id, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at ht
    have hid : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact ht.trans (by nlinarith [norm_nonneg γ.traceFunctional])

end ThermalCrystals.DensityMatrix
