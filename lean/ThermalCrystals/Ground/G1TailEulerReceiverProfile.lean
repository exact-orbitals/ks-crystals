import ThermalCrystals.Ground.G1PositiveReceiverDilation
import ThermalCrystals.Ground.G1EulerSymbolRowStatements
import Mathlib.MeasureTheory.Integral.Prod

/-! # The degree-zero pair profile after one first-tag dilation -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

open private g1_dirWord_contDiffOn g1_dirPartial_comm g1_fderiv_translate
  from ThermalCrystals.Ground.G1ReceiverRayRow
open private g1_pairRemainder_polar_eq_cartesian
  from ThermalCrystals.Ground.G1PositiveReceiverDilation

/-- The receiver test survives angular averaging once both test products
are jointly integrable. Harmonic weights can be included in `f` and `g`. -/
theorem g1_receiver_weak_pair_integral {A B H : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (a b : B → ℝ) (f g : A → B → H)
    (hf : Integrable (fun z : A × B => a z.2 • f z.1 z.2) (μ.prod ν))
    (hg : Integrable (fun z : A × B => b z.2 • g z.1 z.2) (μ.prod ν))
    (hw : ∀ᵐ z ∂μ, (∫ y, a y • f z y ∂ν) = -∫ y, b y • g z y ∂ν) :
    (∫ y, a y • (∫ z, f z y ∂μ) ∂ν) = -∫ y, b y • (∫ z, g z y ∂μ) ∂ν := by
  calc
    _ = ∫ y, ∫ z, a y • f z y ∂μ ∂ν := by simp only [integral_smul]
    _ = ∫ z, ∫ y, a y • f z y ∂ν ∂μ :=
      (integral_integral_swap (f := fun z y => a y • f z y) hf).symm
    _ = ∫ z, -(∫ y, b y • g z y ∂ν) ∂μ := integral_congr_ae hw
    _ = -(∫ y, ∫ z, b y • g z y ∂μ ∂ν) := by
      rw [integral_neg, integral_integral_swap (f := fun z y => b y • g z y) hg]
    _ = _ := by simp only [integral_smul]

end ThermalCrystals.Ground
