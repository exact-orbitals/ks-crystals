import ThermalCrystals.Ground.TwoHoleTailYShiftedRow

/-!
# The Leibniz correction for the physical two-mask drift source

The commutator may move a value mask to the root side. Turning that value
mask into a mask on the full graph differentiates the shifted cutoff. The
resulting correction is a separate, angle-independent source.
-/

noncomputable section

open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- Moving the second copy of the test mask through a shift commutator
produces the Leibniz correction at the column-side mask. -/
theorem physical_drift_pairing_mask_correction (G : AngularChartDomain F Q H n)
    (J J₂ : G.Mask) (C : H →L[ℂ] H) (i : Fin n)
    (move : ∀ v, C (J.value v) = J₂.value (C v)) (f w : F) :
    inner ℂ (C (G.kinetic (J.full (J.full f)))) (G.dy i w) =
      inner ℂ (C (G.kinetic (J.full f))) (G.dy i (J₂.full w)) -
        inner ℂ (C (G.kinetic (J.full f))) (J₂.derivative i (G.kinetic w)) := by
  let a := C (G.kinetic (J.full f))
  have move' : C (G.kinetic (J.full (J.full f))) = J₂.value a := by
    rw [J.kinetic]
    exact move _
  rw [move']
  change inner ℂ (J₂.value a) (G.dy i w) =
    inner ℂ a (G.dy i (J₂.full w)) - inner ℂ a (J₂.derivative i (G.kinetic w))
  have adj := J₂.value.adjoint_inner_right a (G.dy i w)
  rw [J₂.selfAdjoint] at adj
  rw [← adj, J₂.leibniz, inner_add_right]
  ring

end ThermalCrystals.Ground.ColumnEngine
