module

public import ThermalCrystals.Ground.LeadingTraceDipole
public import ThermalCrystals.Ground.PolarTestFunctions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The antipodal map of the unit sphere

The surface measure is invariant under `ω ↦ -ω`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics Pointwise
namespace ThermalCrystals.Ground
open AxisBootstrap

/-! ## Parity on the unit sphere -/

theorem neg_mem_unitSphere (ω : sphere (0 : Phys) 1) : -(ω : Phys) ∈ sphere (0 : Phys) 1 :=
  mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact norm_eq_of_mem_sphere ω)

/-- The antipodal map `ω ↦ -ω` of the unit sphere. -/
def sphereNegFun (ω : sphere (0 : Phys) 1) : sphere (0 : Phys) 1 :=
  ⟨-(ω : Phys), neg_mem_unitSphere ω⟩

theorem continuous_sphereNegFun : Continuous sphereNegFun :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk neg_mem_unitSphere

/-- The antipodal map of the unit sphere, as a homeomorphism. -/
def sphereNeg : sphere (0 : Phys) 1 ≃ₜ sphere (0 : Phys) 1 where
  toFun := sphereNegFun
  invFun := sphereNegFun
  left_inv ω := by ext1; simp [sphereNegFun]
  right_inv ω := by ext1; simp [sphereNegFun]
  continuous_toFun := continuous_sphereNegFun
  continuous_invFun := continuous_sphereNegFun

@[simp] theorem sphereNeg_coe (ω : sphere (0 : Phys) 1) :
    ((sphereNeg ω : sphere (0 : Phys) 1) : Phys) = -(ω : Phys) :=
  rfl

/-- The sphere measure is invariant under the antipodal map. -/
theorem sphMeasure_sphereNeg : MeasurePreserving sphereNeg sphMeasure sphMeasure := by
  refine ⟨sphereNeg.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply sphereNeg.continuous.measurable hs,
    Measure.toSphere_apply' _ (sphereNeg.continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let g : Phys ≃ₜ Phys := (LinearIsometryEquiv.neg ℝ (E := Phys)).toHomeomorph
  have hg : MeasurePreserving g (volume : Measure Phys) volume :=
    (LinearIsometryEquiv.neg ℝ (E := Phys)).measurePreserving
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (sphereNeg ⁻¹' s) : Set Phys) =
      g ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set Phys)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨t, ht, _, ⟨sphereNeg ω, hω, rfl⟩, by simp [g]⟩
    · rintro ⟨t, ht, _, ⟨ω, hω, rfl⟩, hx⟩
      have hω' : sphereNeg (sphereNeg ω) = ω := Subtype.ext (by simp [sphereNeg, sphereNegFun])
      refine ⟨t, ht, _, ⟨sphereNeg ω, by rw [hω']; exact hω, rfl⟩, ?_⟩
      have : -x = t • (ω : Phys) := by simpa [g] using hx.symm
      simp [← this]
  rw [hset]
  have hg' : MeasurePreserving g.toMeasurableEquiv volume volume := hg
  exact hg'.measure_preimage_equiv _

/-- Integrals over the sphere are invariant under the antipodal map. -/
theorem integral_sphere_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : sphere (0 : Phys) 1 → E) :
    ∫ ω, f (sphereNeg ω) ∂sphMeasure = ∫ ω, f ω ∂sphMeasure :=
  sphMeasure_sphereNeg.integral_comp sphereNeg.measurableEmbedding f

end ThermalCrystals.Ground
