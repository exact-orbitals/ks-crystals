module

public import ThermalCrystals.Ground.ConormalFlowDerivative
public import ThermalCrystals.Ground.ConormalDifferenceLimit
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Chart-domain realization of the physical conormal derivative -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem testVector_memLp {φ : Phys → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (v : H) :
    MemLp (fun x : Phys => φ x • v) 2 (volume : Measure Phys) :=
  (hφ.smul continuous_const).memLp_of_hasCompactSupport (hc.smul_right (f' := fun _ => v))

theorem inner_testVector (u : Lp H 2 (volume : Measure Phys)) {φ : Phys → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (v : H) :
    ⟪(testVector_memLp hφ hc v).toLp _,u⟫_ℂ = ⟪v,∫ x, φ x • u x⟫_ℂ := by
  have hi := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hc
  rw [L2.inner_def, ←integral_inner hi]
  apply integral_congr_ae
  filter_upwards [(testVector_memLp hφ hc v).coeFn_toLp] using fun x hx => by
    rw [hx]
    exact inner_ofReal_smul_left _ _ _

omit [CompleteSpace H] in
/-- Each conormal combination of square-integrable gradients is locally integrable. -/
theorem ConormalGenerator.ofGradient_locallyIntegrable (V : ConormalGenerator) {g : Fin 3 → Phys → H}
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys)) :
    LocallyIntegrable (V.ofGradient g) (volume : Measure Phys) := by
  apply locallyIntegrable_finsetSum
  intro j _
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (V.coeff j).continuous.continuousOn
  have hi := ((hg j).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  apply (hi.norm.const_mul C).mono' (((V.coeff j).continuous.aestronglyMeasurable.smul (hg j).aestronglyMeasurable).restrict)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  change ‖(V.coeff j x) • (g j x)‖ ≤ C*‖g j x‖
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using hC x hx

end ThermalCrystals.Ground.ColumnRegularity
