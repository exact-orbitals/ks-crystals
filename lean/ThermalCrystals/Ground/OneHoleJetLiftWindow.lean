import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.OneHoleJetLiftMixed

/-! # The uncorrected first row on a concentric inner cutoff

The differentiated outer cutoff vanishes near the inner support. Equality
of the cut values and their cutoff-derivative terms gives equality of the
cut gradients by uniqueness, even for a separately chosen first graph.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem window_cancel (ψ φ : Cutoff n) (i : Fin n) (u f : Column n H)
    (plateau : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) :
    cutColumn φ (cutColumn (cutDeriv i ψ) u + f) = cutColumn φ f := by
  apply Lp.ext
  filter_upwards [cutColumn_ae φ (cutColumn (cutDeriv i ψ) u + f),cutColumn_ae φ f,
    Lp.coeFn_add (cutColumn (cutDeriv i ψ) u) f,cutColumn_ae (cutDeriv i ψ) u] with x a b e r
  simp only [a,b,e,Pi.add_apply,r]
  by_cases hx : x ∈ tsupport (⇑φ)
  · have zero := (cutDeriv_eventuallyEq_zero ψ i (plateau x hx)).eq_of_nhds
    rw [zero,zero_smul,zero_add]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul]

end LiftRegularity

end ThermalCrystals.Ground
