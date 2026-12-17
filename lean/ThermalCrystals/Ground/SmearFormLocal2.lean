import Mathlib.MeasureTheory.Measure.SeparableMeasure
import ThermalCrystals.Ground.SmearOuter
import ThermalCrystals.Ground.SmearGraphLocal

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q * l ^ 3 - 2

/-- Exact first input for normingTest_of_components. The same frozen diagonal
bound works for every Hilbert realization of the chosen shift and form hole. -/
theorem smear_column_form (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) {δ h : ℝ}
    (hδ : 0 < δ) (hfit : ‖toCoordCLM S‖ * h < 1 / 2)
    {K : Phys × Phys → ℝ} (hK : MemLp K 2 (volume.restrict (ball (0 : Phys × Phys) h)))
    {hN : M.q * l ^ 3 = N + 2} {green : GreenLocalRepresentative S E.cell.green}
    {b C : ℝ} (Q : E.NormingExteriorForm hN green (cellPoint S c) (cellPoint S R) b C)
    {A : ℝ} (hA : 0 ≤ A)
    (dom : ∀ᵐ z ∂volume.restrict (ball (0 : Phys × Phys) h),
      TwoHoleFormDomain (cellPoint S c) (cellPoint S R) b
        (E.twoHolePhysicalSmoothMask c R (32*δ) (E.twoHoleChartColumn hn c R z)))
    (cap : (∫⁻ z in ball (0 : Phys) h ×ˢ ball (0 : Phys) h,
      let v := E.twoHolePhysicalSmoothMask c R (32*δ) (E.twoHoleChartColumn hn c R z)
      ENNReal.ofReal (E.twoHoleShiftedFormPair hN green (cellPoint S c) (cellPoint S R)
        C 0 0 v v).re) ≤ ENNReal.ofReal A) :
    ∃ z : Q.Carrier, Q.evaluation z = E.twoHolePhysicalSmoothMask c R (32*δ)
      (∫ p in ball (0 : Phys × Phys) h, K p • E.twoHolePhysicalSmoothMask c R δ
        (E.twoHoleChartColumn hn c R p)) ∧
      ‖z‖ ≤ Real.sqrt A * Real.sqrt (∫ p in ball (0 : Phys × Phys) h, ‖K p‖ ^ 2) := by
  have : SecondCountableTopology (ColumnSpace' S N) := by
    have : IsSeparable (columnMeasure' S N) :=
      MeasureTheory.instIsSeparableOfCountablyGeneratedOfSFinite (columnMeasure' S N)
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    exact Lp.SecondCountableTopology
  obtain ⟨col,eq⟩ := E.smear_outer hn c R hδ (by linarith : 2*δ ≤ 32*δ) hfit hK
  rw [eq]
  have inj : Function.Injective Q.evaluation := by
    intro x y e
    apply ext_inner_right ℂ
    intro z
    rw [Q.represents,Q.represents,e]
  refine Q.smear_lift inj hK col dom hA ?_
  rw [← ball_prod_same]
  exact cap

end GroundCell
end ThermalCrystals.Ground
