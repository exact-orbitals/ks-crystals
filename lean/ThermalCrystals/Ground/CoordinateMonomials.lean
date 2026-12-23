module

public import ThermalCrystals.Ground.FirstTagSourceColumn
public import ThermalCrystals.Ground.TaylorRemainder
public import ThermalCrystals.Ground.AngularTaylorSelection

/-!
# Coordinate monomials

`angularJetMonomial ι = ∏ₜ X_{ι t}` is homogeneous of degree `j` for `ι : Fin j → Fin 3`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground

theorem inner_ofReal_smul_right {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Θ v : K) (t : ℝ) : inner ℂ Θ (t • v) = (t : ℂ) * inner ℂ Θ v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; rfl

/-- A continuous real weight on the sphere times an integrable function is integrable. -/
theorem integrable_sphere_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : sphere (0 : Phys) 1 → ℝ} (hw : Continuous w) {u : sphere (0 : Phys) 1 → H}
    (hu : Integrable u sphMeasure) : Integrable (fun ω => w ω • u ω) sphMeasure := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine Integrable.mono' (hu.norm.const_mul B) (hw.aestronglyMeasurable.smul hu.1)
    (ae_of_all _ fun ω => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB ω (mem_univ _)) (norm_nonneg _)

end ThermalCrystals.Ground
