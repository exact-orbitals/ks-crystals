import ThermalCrystals.Ground.LiftColumnCut
import ThermalCrystals.Ground.LiftJointColumns
import ThermalCrystals.Ground.LiftChartEnergy

/-! # Narrow the X cutoff of a product window

The plateau identity is scalar. Apply it to an arbitrary column
before specializing to columns whose entries are themselves in L².
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace ThermalCrystals.Ground.LiftRegularity

section
variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The inner cutoff absorbs any multiplier equal to one on its support. -/
theorem cutColumn_plateau (χ ξ : Cutoff n) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    (u : Column n H) : cutColumn χ (cutColumn ξ u) = cutColumn χ u := by
  have product (x : Space n) : χ x * ξ x = χ x := by
    by_cases hx : x ∈ tsupport (⇑χ)
    · rw [flat x hx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (cutColumn ξ u), cutColumn_ae ξ u, cutColumn_ae χ u]
    with x outer inner single
  rw [outer, inner, single, smul_smul, product]

/-- Product localization of one of the already available receiver levels. -/
def m1_box (χ : Cutoff n) (η : Cutoff 3) (f : Space n × Phys → H) :
    Column n (Column 3 H) :=
  cutColumn χ ((tagCutMap η).compLpL 2 volume (topZeroSlices f))

end

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Narrow just the X plateau after the y seed. Apply once to the W
reading and once to the count reading of that same graph. -/
theorem m1_receiver_box_read (I : F →L[ℝ] Column 3 H) (P : Column 3 H →L[ℝ] Column 3 H)
    (χ ξ : Cutoff n) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1) (η : Cutoff 3)
    (w : energyGraph n I) (U : Space n × Phys → H)
    (read : P.compLpL 2 volume (energyValue I w) = m1_box ξ η U) :
    P.compLpL 2 volume (energyValue I (cutEnergy I χ w)) = m1_box χ η U := by
  rw [cutEnergy_value, cutColumn_compLp, read]
  unfold m1_box
  exact cutColumn_plateau (H := Column 3 H) χ ξ flat _

end ThermalCrystals.Ground.LiftRegularity
