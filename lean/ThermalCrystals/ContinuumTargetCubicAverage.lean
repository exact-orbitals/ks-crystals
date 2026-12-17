import ThermalCrystals.SharedCellFourierTest
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Cubic bounds survive Bochner integration in the weaker L² topology.
This permits integration of full kinetic fields without choosing measurable
L³ representatives of a family of eigenbases. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell

private def cubicSublevel (K : ℝ) : Set V :=
  {f | eLpNorm (f : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal K}

private theorem closed_cubicSublevel (K : ℝ) : IsClosed (cubicSublevel K) := by
  refine IsSeqClosed.isClosed fun f v hf lim => ?_
  exact eLpNorm_le_of_tendstoInMeasure (.of_forall hf) (tendstoInMeasure_of_tendsto_Lp lim)
    (fun n => Lp.aestronglyMeasurable (f n))

private theorem convex_cubicSublevel (K : ℝ) : Convex ℝ (cubicSublevel K) := by
  intro u hu v hv a b ha hb hab
  have rep : ⇑(a • u + b • v : V) =ᵐ[μcell] (a • (u:Cell→ℝ)) + b • (v:Cell→ℝ) := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,Lp.coeFn_smul b v] with x hs h₁ h₂
    exact hs.trans (congrArg₂ (·+·) h₁ h₂)
  change eLpNorm _ 3 μcell ≤ ENNReal.ofReal K
  rw [eLpNorm_congr_ae rep]
  apply (eLpNorm_add_le (by norm_num : 1 ≤ (3:ℝ≥0∞))).trans
  rw [eLpNorm_const_smul,eLpNorm_const_smul,← ofReal_norm,← ofReal_norm,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  apply (add_le_add (mul_le_mul' le_rfl hu) (mul_le_mul' le_rfl hv)).trans_eq
  rw [←add_mul,←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]

/-- A uniform strong L³ bound on a probability-indexed Bochner-integrable
L² field gives the same strong L³ bound for its L² integral. -/
theorem cubic_bound_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → V} (hf : Integrable f P) {K : ℝ}
    (bound : ∀ᵐ t ∂P, eLpNorm (f t : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal K) :
    eLpNorm ((∫ t, f t ∂P) : V) 3 μcell ≤ ENNReal.ofReal K :=
  (convex_cubicSublevel K).integral_mem (closed_cubicSublevel K) bound hf

end ThermalCrystals.ContinuumTarget
