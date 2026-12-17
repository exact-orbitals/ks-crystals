import ThermalCrystals.Ground.ColdOrderedDrift
import ThermalCrystals.Ground.ColdOrderedTranspose
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Errors
import ThermalCrystals.Ground.ColdOrderedCut
import ThermalCrystals.Ground.LiftRowOrder

/-! # One estimate for measured root and first-derivative sources

The four estimates are combined after observation. Only the motion and
the error still require the final X cutoff.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ}
local notation "XWord" => List (Fin n)

/-- The radial cost already includes the final X cutoff. -/
def orderedSourceCost (p : ℕ) (χ ξ : Cutoff n) (η : Cutoff 3) (κ ζ C D E : ℝ)
    (r : XWord → ℝ) (v : XWord) : ℝ :=
  topZeroBoxCost χ η |E| v +
    orderedCutCost p χ (orderedDriftCost p κ (C + ζ^2/2) (topZeroBoxCost ξ η |D|)) v +
    r v + orderedCutCost p χ (topZeroYErrorCost ξ η |D|) v

variable {p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Joint" => Column 3 (Column n H)
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- The external and radial rows already include χ. Restrict the error to
order p before cutting it and the motion. Only linearity of T is needed. -/
private theorem combineSourceRows {n p : ℕ} {A Z : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (χ : Cutoff n) (T : A →ₗ[ℝ] Column n Z) (g e : A)
    {a b z : Column n Z} {f m r t : List (Fin n) → ℝ}
    (split : cutColumn χ (T g) = a + cutColumn χ b - z)
    (ext : TopZeroHasRows p a f) (motion : TopZeroHasRows p b m)
    (radial : TopZeroHasRows p z r) (error : TopZeroHasRows (p+1) (T e) t) :
    TopZeroHasRows p (cutColumn χ (T (g - e)))
      (fun v => f v + orderedCutCost p χ m v + r v + orderedCutCost p χ t v) := by
  have low := error.mono_order (Nat.le_succ p)
  have diff : cutColumn χ (T (g - e)) = cutColumn χ (T g) - cutColumn χ (T e) :=
    map_sub ((tagCutMap (H := Z) χ).toLinearMap.comp T) g e
  rw [diff, split]
  exact topZero_rows_sub (topZero_rows_sub
    (topZero_rows_add ext (orderedCutRows χ motion)) radial) (orderedCutRows χ low)

/-- The four measured columns suffice. The chart error is still uncut in X. -/
theorem lowerSourceColumns (B : H →L[ℝ] H) (χ ξ : Cutoff n) (η : Cutoff 3)
    (κ ζ C D E : ℝ) {a b z : Column n (Column 3 H)} {r : XWord → ℝ} {e g : Joint}
    (ext : TopZeroHasRows p a (topZeroBoxCost χ η |E|))
    (motion : TopZeroHasRows p b (orderedDriftCost p κ (C + ζ^2/2) (topZeroBoxCost ξ η |D|)))
    (radial : TopZeroHasRows p z r)
    (error : TopZeroHasRows (p+1) ((obsX (obs B)) (sourceOrder e)) (topZeroYErrorCost ξ η |D|))
    (split : cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η g))) = a + cutColumn χ b - z) :
    TopZeroHasRows p (cutColumn χ ((obsX (obs B)) (SliceTransport.inXOrder (cutColumn η g - e))))
      (orderedSourceCost p χ ξ η κ ζ C D E r) :=
  combineSourceRows (p := p) χ
    ((obsX (obs B)).toLinearMap.comp (sourceOrder (n := n) (H := H))) (cutColumn η g) e
    split ext motion radial error

end ThermalCrystals.Ground.ColdGain
