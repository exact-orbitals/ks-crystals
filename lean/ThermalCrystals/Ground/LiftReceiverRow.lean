import ThermalCrystals.Ground.LiftGraphTransport

/-! # The receiver derivatives are determined by the root value

Uniqueness holds in the ambient Hilbert space. The form witnesses
themselves may be different.
-/

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.LiftRegularity

variable {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The empty word, first letters and ordered pairs all refer to w
and its three first rows. Orders above two are unused. -/
def receiverRow (V : F →L[ℝ] G) (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V) :
    List (Fin 3) → Column 3 G
  | [] => energyValue V w
  | [k] => energyValue V (dw k)
  | [j,k] => energyGradient V j (dw k)
  | _ => 0

theorem receiverWeak (V : F →L[ℝ] G) (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ i, energyValue V (dw i) = energyGradient V i w)
    (v : List (Fin 3)) (hv : v.length < 2) :
    HasHilbertWeakGradientN (receiverRow V w dw v) (fun j => receiverRow V w dw (j::v)) := by
  cases v with
  | nil => simpa only [receiverRow, read] using energyValue_gradient V w
  | cons k t =>
    cases t with
    | nil => exact energyValue_gradient V (dw k)
    | cons i t => simp at hv

end ThermalCrystals.Ground.LiftRegularity
