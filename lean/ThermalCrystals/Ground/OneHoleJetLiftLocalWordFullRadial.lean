import ThermalCrystals.Ground.OneHoleJetLiftLocalWordPoles

/-! # The last gradient in an unprojected product

The n-coordinate source needs orders j+2 of the j-coordinate
columns for 0 ≤ j ≤ n. At n = 4 the top order is six.
The recurrence starts with the gradient itself, retaining the
cancellation of the constant part of the original column.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private word_cross_order from ThermalCrystals.Ground.OneHoleJetLiftLocalWordCut
open private order_deriv from ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleWordRawCost (χ : Cutoff 3) (B : ℝ) (n : ℕ) :=
  let S := 2^(n+1) * ((oneHole_local_cap (n+1) χ).choose * B)
  oneHoleWordCrossCost S S n

theorem oneHole_word_gradient (χ τ : Cutoff 3) (U : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN U (fun j => g j))
    (a : List (Fin 3)) (i : Fin 3) {B : ℝ}
    (top : ∀ w : List (Fin 3), w.length ≤ a.length →
      OneHoleModeOrder (w.length+2) (oneHoleWordValue τ U w) B) :
    OneHoleModeOrder (a.length+1) (cutColumn (oneHoleWordCut χ a) (oneHoleWordGrad τ U g [] i))
      (oneHoleWordRawCost χ B a.length) := by
  let n := a.length
  let D := (oneHole_local_cap (n+1) χ).choose
  let S := 2^(n+1) * (D * B)
  have cap : OneHoleLocalCap (n+1) χ D := (oneHole_local_cap (n+1) χ).choose_spec.2
  have first (w : List (Fin 3)) (hw : w.length+1 = n+1) (j : Fin 3) :
      OneHoleModeOrder (n+1) (angularTail 0 (cutColumn χ (oneHoleWordGrad τ U g w j))) S := by
    have z : w.length = n := Nat.add_right_cancel hw
    have h := top w z.le
    rw [z] at h
    simp [angularTail]
    exact oneHole_local_order_cut cap (order_deriv h (oneHole_word_weak τ U g weak w) j)
  have second (w : List (Fin 3)) (hw : w.length+2 = n+1) :
      OneHoleModeOrder (n+1) (angularTail 0 (cutColumn χ (oneHoleWordValue τ U w))) S := by
    have h := top w (show w.length ≤ n by omega)
    rw [hw] at h
    simp [angularTail]
    exact oneHole_local_order_cut cap h
  have out := word_cross_order (n+1) 0 (n+1) χ τ U g first second a [] (by simp [n]) i
  simp [angularTail] at out
  exact out

/-- No angular floor is used. In particular the n=4 case retains all
the low harmonics and pays the fifth-order drift on the full column. -/
theorem oneHole_word_full_radial (χ τ : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), τ x = 1) (U : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN U (fun j => g j))
    (w : List (Fin 3)) (Z : ℝ) {B : ℝ}
    (top : ∀ a : List (Fin 3), a.length ≤ w.length →
      OneHoleModeOrder (a.length+2) (oneHoleWordValue τ U a) B) :
    OneHoleModeOrder (w.length+1)
      (∑ j, oneHoleAxisDir Z j (cutColumn (oneHoleWordCut χ w) (oneHoleWordGrad τ U g [] j)))
      (3 * oneHoleWordDirectionCost Z τ (oneHoleWordRawCost χ B) w) := by
  refine oneHole_order_sum_three _ ?_
  intro j
  exact oneHole_word_direction χ τ flat _ (oneHoleWordRawCost χ B) w
    (fun v hv => oneHole_word_gradient χ τ U g weak v j
      (fun a ha => top a (ha.trans hv))) Z j

end ThermalCrystals.Ground.LiftRegularity
