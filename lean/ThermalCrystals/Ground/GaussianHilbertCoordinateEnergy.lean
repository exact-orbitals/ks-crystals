module

public import ThermalCrystals.Ground.GaussianSpatialCoefficients
public import ThermalCrystals.Ground.GaussianHilbertParseval
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import ThermalCrystals.Defs

/-!
# Real coordinates of a Hilbert-valued field

Parseval for a Hilbert-valued Gaussian field and for its three partial gradients.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*}

/-- The real or imaginary part of a coordinate `⟪u, z⟫`. -/
def gaussianHilbertCoordinate (u : H) (im : Bool) (z : H) : ℝ :=
  if im then (⟪u, z⟫_ℂ).im else (⟪u, z⟫_ℂ).re

theorem gaussianHilbertCoordinate_memLp (u : H) (im : Bool) {F : Phys → H}
    (hF : MemLp F 2 μ) : MemLp (fun x => gaussianHilbertCoordinate u im (F x)) 2 μ := by
  have h := (innerSL ℂ u).comp_memLp' hF
  cases im
  · exact Complex.reCLM.comp_memLp' h
  · exact Complex.imCLM.comp_memLp' h

/-- The Cartesian vector of the same coordinate of the three partial gradients. -/
def gaussianHilbertGradientCoordinate (u : H) (im : Bool) (D : Fin 3 → H) : Phys :=
  WithLp.toLp 2 (fun k => gaussianHilbertCoordinate u im (D k))

theorem gaussianHilbertGradientCoordinate_memLp (u : H) (im : Bool)
    {D : Fin 3 → Phys → H} (hD : ∀ k, MemLp (D k) 2 μ) :
    MemLp (fun x => gaussianHilbertGradientCoordinate u im (fun k => D k x)) 2 μ := by
  have h : MemLp (fun (x : Phys) (k : Fin 3) => gaussianHilbertCoordinate u im (D k x)) 2 μ :=
    memLp_pi_iff.mpr (fun k => gaussianHilbertCoordinate_memLp u im (hD k))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp_memLp'
    h

/-- The Gaussian mass of the field is the sum of the masses of its real coordinates. -/
theorem gaussianHilbertCoordinate_mass [Countable ι] (b : HilbertBasis ι ℂ H)
    {F : Phys → H} (hF : MemLp F 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ) =
      ∑' j, (ENNReal.ofReal
        (‖(gaussianHilbertCoordinate_memLp (b j) false hF).toLp
          (fun x => gaussianHilbertCoordinate (b j) false (F x))‖ ^ 2) +
      ENNReal.ofReal
        (‖(gaussianHilbertCoordinate_memLp (b j) true hF).toLp
          (fun x => gaussianHilbertCoordinate (b j) true (F x))‖ ^ 2)) := by
  rw [lintegral_hilbertParseval b hF.aestronglyMeasurable]
  apply tsum_congr
  intro j
  rw [gaussianL2_sq_lintegral, gaussianL2_sq_lintegral]
  simp only [gaussianHilbertCoordinate, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, sq_abs]

/-- The Gaussian mass of one coordinate of the gradient is the sum over its three directions. -/
theorem gaussianHilbertGradientCoordinate_mass (u : H) (im : Bool)
    {D : Fin 3 → Phys → H} (hD : ∀ k, MemLp (D k) 2 μ) :
    ENNReal.ofReal (‖(gaussianHilbertGradientCoordinate_memLp u im hD).toLp
        (fun x => gaussianHilbertGradientCoordinate u im (fun k => D k x))‖ ^ 2) =
      ∑ k, ∫⁻ x, ENNReal.ofReal ((gaussianHilbertCoordinate u im (D k x)) ^ 2) ∂μ := by
  rw [gaussianL2_sq_lintegral]
  have hm (k : Fin 3) : AEMeasurable
      (fun x => ENNReal.ofReal ((gaussianHilbertCoordinate u im (D k x)) ^ 2)) μ :=
    ((gaussianHilbertCoordinate_memLp u im (hD k)).aestronglyMeasurable.aemeasurable.pow_const
      2).ennreal_ofReal
  rw [← lintegral_finsetSum' _ (fun k _ => hm k)]
  apply lintegral_congr
  intro x
  rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg]
  · simp only [Real.norm_eq_abs, sq_abs, gaussianHilbertGradientCoordinate]
  · intro i hi
    exact sq_nonneg _

/-- The Gaussian Dirichlet energy of the field is the sum of the energies of its real coordinates.
-/
theorem gaussianHilbertCoordinate_energy [Countable ι] (b : HilbertBasis ι ℂ H)
    {D : Fin 3 → Phys → H} (hD : ∀ k, MemLp (D k) 2 μ) :
    (∑ k, ∫⁻ x, ENNReal.ofReal (‖D k x‖ ^ 2) ∂μ) =
      ∑' j, (ENNReal.ofReal
        (‖(gaussianHilbertGradientCoordinate_memLp (b j) false hD).toLp
          (fun x => gaussianHilbertGradientCoordinate (b j) false (fun k => D k x))‖ ^ 2) +
      ENNReal.ofReal
        (‖(gaussianHilbertGradientCoordinate_memLp (b j) true hD).toLp
          (fun x => gaussianHilbertGradientCoordinate (b j) true (fun k => D k x))‖ ^ 2)) := by
  let R (j : ι) (k : Fin 3) :=
    ∫⁻ x, ENNReal.ofReal ((⟪b j, D k x⟫_ℂ).re ^ 2) ∂μ
  let I (j : ι) (k : Fin 3) :=
    ∫⁻ x, ENNReal.ofReal ((⟪b j, D k x⟫_ℂ).im ^ 2) ∂μ
  calc
    _ = ∑ k, ∑' j, (R j k + I j k) := by
      exact Finset.sum_congr rfl fun k _ => lintegral_hilbertParseval b (hD k).aestronglyMeasurable
    _ = ∑' j, ∑ k, (R j k + I j k) := by
      simpa only [tsum_fintype] using
        (tsum_comm : (∑' k, ∑' j, (R j k + I j k)) = ∑' j, ∑' k, (R j k + I j k))
    _ = _ := by
      apply tsum_congr
      intro j
      rw [Finset.sum_add_distrib, gaussianHilbertGradientCoordinate_mass (b j) false hD,
        gaussianHilbertGradientCoordinate_mass (b j) true hD]
      rfl

end ThermalCrystals.Ground
