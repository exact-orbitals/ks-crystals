import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleTest
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleHardy

/-! Match the composed reverse test with the two first-derivative
Hardy factors on adjacent physical gates. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

/-- The transverse part after both adjoints have been moved back.
The input u consists of the three derivatives at the original word. -/
def physicalDoubleDriftDensity (T : K →L[ℂ] K) (ρ : Phys → ℝ) (a : ℝ)
    (h k : Phys) (c d : ℝ) (f : H) (u : Fin 3 → H) (y : Phys) : ℂ :=
  let v := (physicalUnit y - physicalUnit (y+h)) - (physicalUnit (y+k) - physicalUnit (y+h+k))
  (c*d) • ∑ i, v i • ⟪a^2 • (ρ y • T (ρ y • T (f y))), u i (y+h+k)⟫_ℂ

/-- The input is the exact pointwise read of the wider first
derivative, with its own y gradient. The test needs just one mask. -/
theorem physical_double_moved [TopologicalSpace.SeparableSpace K]
    (T W M : K →L[ℂ] K) (self : T.adjoint = T)
    (factor : ∀ v, M (W v) = T v) (unit : ‖M‖ ≤ 1)
    (ρ σ : Phys → ℝ) (a b : ℝ) (nest : |a| ≤ b)
    (h k : Phys) (hr : ∀ y, |ρ y| ≤ 1) (flat : ∀ y, ρ y ≠ 0 → σ (y+h+k) = 1)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (f : H) (u : Fin 3 → H) (A : H) (U : Fin 3 → H)
    (read : ∀ᵐ y ∂μ, A y = a • (ρ y • T (f y)))
    (wide : ∀ i, ∀ᵐ z ∂μ, U i z = b • (σ z • W (u i z)))
    (dA : Fin 3 → H) (dU : Fin 3 → Fin 3 → H)
    (hA : HasHilbertWeakGradient (fun y => A y) (fun i y => dA i y))
    (hU : ∀ i, HasHilbertWeakGradient (fun y => U i y) (fun j y => dU i j y)) :
    ‖∫ y, physicalDoubleDriftDensity T ρ a h k c d f u y‖ ≤
      32 * Real.sqrt (∑ i, ‖dA i‖^2) * Real.sqrt (∑ i, ∑ j, ‖dU i j‖^2) := by
  apply physical_double_drift_integral (h+k) A U dA dU hA hU
  have tr := (measurePreserving_add_right μ (h+k)).quasiMeasurePreserving.tendsto_ae
  have hall : ∀ᵐ z ∂μ, ∀ i, U i z = b • (σ z • W (u i z)) := ae_all_iff.mpr wide
  filter_upwards [read, (volume : Measure Phys).ae_ne 0, tr.eventually ((volume : Measure Phys).ae_ne 0), tr.eventually hall]
    with y hy hn hz hu
  change y+(h+k) ≠ 0 at hz
  change ∀ i, U i (y+(h+k)) = b • (σ (y+(h+k)) • W (u i (y+(h+k)))) at hu
  rw [← add_assoc] at hz
  simp only [← add_assoc y h k] at hu
  simp only [← add_assoc y h k, hu, hy]
  exact physical_double_drift_pointwise T W M self factor unit a b (ρ y) (σ (y+h+k))
    nest (hr y) (flat y) y h k hn hz c d hs ks (f y) (fun i => u i (y+h+k))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
