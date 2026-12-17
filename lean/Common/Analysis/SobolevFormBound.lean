import Common.Analysis.ProbeFree
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! # Shared analysis lemmas: SobolevFormBound

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace
noncomputable section
namespace CoulombSystems
namespace SobolevFormBound
open RealAnalysis.C2WeakGradient CoulombSystems.ProbeFree

/-- Sobolev in the squared form used by the potential estimate. -/
theorem sobolev_sq : ∃ S : ℝ, 0 ≤ S ∧ ∀ ζ ∈ testFns univ,
    (eLpNorm ζ 6 vol3).toReal ^ 2 ≤ S * (∫ x, ‖gradient ζ x‖ ^ 2) := by
  let C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ vol3 2
  refine ⟨(C : ℝ) ^ 2, sq_nonneg _, ?_⟩
  intro ζ hζ
  have hd : MemLp (fderiv ℝ ζ) 2 vol3 :=
    (hζ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hζ.2.1.fderiv ℝ)
  have he : eLpNorm ζ 6 vol3 ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ ζ) 2 vol3 := by
    simpa [C] using eLpNorm_le_eLpNorm_fderiv_of_eq vol3
      (hζ.1.of_le (by simp)) hζ.2.1 (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0))
      (by norm_num) (by simp) (by norm_num)
  have her : (eLpNorm ζ 6 vol3).toReal ≤ (C : ℝ) * (eLpNorm (fderiv ℝ ζ) 2 vol3).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hd.eLpNorm_ne_top) he
  have hg : eLpNorm (gradient ζ) 2 vol3 = eLpNorm (fderiv ℝ ζ) 2 vol3 := by
    apply eLpNorm_congr_norm_ae (test_gradient_memLp hζ).aestronglyMeasurable hd.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simp [gradient]
  have hi := integral_norm_sq_eq_norm_toLp (test_gradient_memLp hζ)
  rw [Lp.norm_toLp, hg] at hi
  rw [hi]
  nlinarith [sq_nonneg ((C : ℝ) * (eLpNorm (fderiv ℝ ζ) 2 vol3).toReal -
    (eLpNorm ζ 6 vol3).toReal), ENNReal.toReal_nonneg (a := eLpNorm ζ 6 vol3)]

end SobolevFormBound

open RealAnalysis.C2WeakGradient CoulombSystems.ProbeFree SobolevFormBound


namespace SobolevFormBound

end SobolevFormBound

end CoulombSystems
