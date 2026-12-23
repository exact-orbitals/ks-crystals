module

public import ThermalCrystals.H1Basics
public import ThermalCrystals.H1Embedding
public import ThermalCrystals.L2Norm

/-!
# The form domain of a potential in `L²`

By Hölder's inequality with exponents `(2,4,4)`, the product `v |f|²` is integrable for every `f`
in H¹. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ThermalCrystals

/-- For a real potential in `L²` the form domain is H¹. -/
theorem formDom_iff_memH1_of_memLp_two {v : Cell → ℝ} {f : Cell → ℂ}
    (hv : MemLp v 2 μcell) :
    FormDom v f ↔ MemH1 f := by
  refine ⟨And.left, fun hf => ⟨hf, ?_⟩⟩
  let := holderTriple_four_four_two
  have hnorm := (memLp_four_of_memH1 hf).norm
  have hf₂ : MemLp (fun θ => ‖f θ‖ * ‖f θ‖) 2 μcell := hnorm.fun_mul hnorm
  have hV : MemLp (fun θ => ‖v θ‖ * (‖f θ‖ * ‖f θ‖)) 1 μcell := hv.norm.fun_mul hf₂
  simpa only [Real.norm_eq_abs, pow_two] using memLp_one_iff_integrable.mp hV

end ThermalCrystals
