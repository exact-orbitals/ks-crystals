import ThermalCrystals.Ground.LiftColumnOrder

/-! # Scalar X tests of a column after changing the outer variable -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The scalar observation of a transposed column has no trace ambiguity. -/
theorem xProbeTranspose {n : ℕ} (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (u : Column 3 (Column n H)) :
    scalarTest (H := Column 3 H) φ hs hc (SliceTransport.inXOrder u) =
      (scalarTest (H := H) φ hs hc).compLpL 2 (volume : Measure (Space 3)) u := by
  obtain ⟨f, mf, outer, inner⟩ := SliceTransport.inXOrder_spec (m := 3) (n := n) u
  let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  exact (congrArg (probe (H := Column 3 H) b) inner).trans
    ((SliceTransport.probe_slices (m := n) (n := 3) mf hs.continuous hc).trans
      (congrArg ((probe (H := H) b).compLpL 2 (volume : Measure (Space 3))) outer.symm))

end ThermalCrystals.Ground.ColdGain
