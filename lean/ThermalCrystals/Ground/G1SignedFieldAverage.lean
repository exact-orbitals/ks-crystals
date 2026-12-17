import ThermalCrystals.Ground.G1SignedFieldAverageStatements
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The pointwise field-amplitude estimate for one translated signed kernel -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

universe u

namespace ThermalCrystals.Ground

/-- Uniform Cauchy–Schwarz on the moving centre, with no loss from replacing
the fixed observation patch by an individual moving support. -/
theorem g1_signed_field_average_holds : g1_signed_field_average_statement.{u} := by
  intro X _ μ e he S O hSO F w hF hw
  have hmap : MeasurePreserving e (μ.restrict S) (μ.restrict (e '' S)) := by
    refine ⟨e.measurable, ?_⟩
    have hm := e.restrict_map μ (e '' S)
    rw [he.map_eq, preimage_image_eq _ e.injective] at hm
    exact hm.symm
  have hm := Measure.restrict_mono hSO (le_refl μ)
  have hFs : MemLp (F ∘ e) 2 (μ.restrict S) := (hF.mono_measure hm).comp_measurePreserving hmap
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (F ∘ e) (ENNReal.ofReal 2) (μ.restrict S) from by simpa using hFs)
    (show MemLp w (ENNReal.ofReal 2) (μ.restrict S) from by simpa using hw)
  have hsq := hF.integrable_norm_pow (by norm_num)
  have hinc : (∫ x in e '' S, |F x| ^ 2 ∂μ) ≤ ∫ x in O, |F x| ^ 2 ∂μ :=
    integral_mono_measure hm (.of_forall fun _ => sq_nonneg _) (by simpa [Real.norm_eq_abs] using hsq)
  calc
    _ ≤ ∫ x in S, |F (e x)| * |w x| ∂μ := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (μ := μ.restrict S) (f := fun x => F (e x) * w x))
    _ ≤ Real.sqrt (∫ x in S, |F (e x)| ^ 2 ∂μ) * Real.sqrt (∫ x in S, |w x| ^ 2 ∂μ) := by
      simpa only [Real.norm_eq_abs, Function.comp_apply, ← Real.rpow_natCast, Nat.cast_ofNat,
        ← Real.sqrt_eq_rpow] using hcs
    _ = Real.sqrt (∫ x in e '' S, |F x| ^ 2 ∂μ) * Real.sqrt (∫ x in S, |w x| ^ 2 ∂μ) := by
      rw [hmap.integral_comp e.measurableEmbedding (fun x => |F x| ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hinc) (Real.sqrt_nonneg _)

/-- Translate the origin tensor identity by the evaluation point, then use the
fixed observation patch for the resulting signed kernel integral. -/
theorem g1_offCentre_tensor_budget_holds : g1_offCentre_tensor_budget_statement.{u} := by
  intro X _ _ _ μ ν S O d v w hOrigin P C hP x hmean e he htrans hsub hF hw
  let Q := fun z : X => P (x + z)
  have hQ : ContDiff ℝ ∞ Q := hP.comp (contDiff_const.add contDiff_id)
  have hT : Tendsto (fun z : X => x + z) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun z : X => x + z) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := (0 : X))).tendsto
  have hQmean : ∀ᶠ y in 𝓝 (0 : X), (∫ t, Q (y + t) ∂ν) = Q y - C := by
    filter_upwards [hT.eventually hmean] with y hy
    simpa only [Q, add_assoc] using hy
  have h := hOrigin Q C hQ hQmean
  simp only [Q, iteratedFDeriv_comp_add_left, add_zero, fderiv_comp_add_left] at h
  rw [h]
  simpa only [htrans] using g1_signed_field_average_holds μ e he S O hsub
    (fun t => fderiv ℝ P t (v (Fin.last d))) w hF hw

end ThermalCrystals.Ground
