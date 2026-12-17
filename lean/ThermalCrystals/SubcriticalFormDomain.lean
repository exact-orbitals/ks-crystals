import ThermalCrystals.H1Basics
import ThermalCrystals.PhysicalH1Embedding

/-!
# The (L^2)-potential form domain of a Bloch fibre

The Fourier (H^1) domain controls both arguments of the potential pairing
through Hölder with exponents (2,4,4). The form and weak eigenpair definitions
are those of `ThermalCrystals.Defs`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace ThermalCrystals

/-- The (L^4) membership conclusion of
`memLp_four_of_memH1` for a complex cell function. -/
def MemLpFourOfMemH1 (f : Cell → ℂ) : Prop :=
  MemH1 f → MemLp f 4 μcell

private lemma holder_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h4 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ :=
    ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0)
  rw [← h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  congr 1
  norm_num

/-- An (L^2) real cell potential has an integrable pairing with any two
Fourier (H^1) functions, using the (L^4) embedding. -/
theorem integrable_potential_pairing {v : Cell → ℝ} {f g : Cell → ℂ}
    (hv : MemLp v 2 μcell)
    (hf : MemH1 f) (hg : MemH1 g) :
    Integrable (fun θ => (v θ : ℂ) * (starRingEnd ℂ (f θ) * g θ)) μcell := by
  let := holder_four_four_two
  have hconj : MemLp (fun θ => starRingEnd ℂ (f θ)) 4 μcell := (memLp_four_of_memH1 hf).star
  have hfg : MemLp (fun θ => starRingEnd ℂ (f θ) * g θ) 2 μcell :=
    hconj.fun_mul (memLp_four_of_memH1 hg)
  have hvℂ : MemLp (fun θ => (v θ : ℂ)) 2 μcell := hv.ofReal
  exact memLp_one_iff_integrable.mp (hvℂ.fun_mul hfg)

/-- For a real cell potential in (L^2), the full fibre form domain is the
Fourier (H^1) space. -/
theorem formDom_iff_memH1_of_memLp_two {v : Cell → ℝ} {f : Cell → ℂ}
    (hv : MemLp v 2 μcell) :
    FormDom v f ↔ MemH1 f := by
  refine ⟨And.left, fun hf => ⟨hf, ?_⟩⟩
  let := holder_four_four_two
  have hnorm := (memLp_four_of_memH1 hf).norm
  have hf₂ : MemLp (fun θ => ‖f θ‖ * ‖f θ‖) 2 μcell := hnorm.fun_mul hnorm
  have hV : MemLp (fun θ => ‖v θ‖ * (‖f θ‖ * ‖f θ‖)) 1 μcell := hv.norm.fun_mul hf₂
  simpa only [Real.norm_eq_abs, pow_two] using memLp_one_iff_integrable.mp hV

end ThermalCrystals
