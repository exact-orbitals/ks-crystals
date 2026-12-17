import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveDrift
import ThermalCrystals.Ground.OneHoleJetLiftWordBudget
import ThermalCrystals.Ground.OneHoleJetLiftLocalFormThreeGain

/-! # The full source in the fifth physical graph

Write φ = xᵢ θ. Both φV and (∂ⱼφ)V have four derivatives, although
V itself need have only three. Differentiating these two products
pays φ∂ⱼV and (∂ⱼφ)∂ⱼV without a fourth derivative of V. The last
cutoff term uses precisely five derivatives of the fixed φ.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
variable {B X : ℝ}

private theorem order_sub {s : ℕ} {u v : Column 3 H}
    (h : OneHoleModeOrder s u B) (g : OneHoleModeOrder s v X) :
    OneHoleModeOrder s (u-v) (B+X) := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using
    oneHole_order_plus h (oneHole_order_scale g (-1))

private theorem order_deriv {s : ℕ} {u : Column 3 H} {g : Fin 3 → Column 3 H}
    (h : OneHoleModeOrder (s+1) u B) (w : HasHilbertWeakGradientN u (fun i => g i))
    (j : Fin 3) : OneHoleModeOrder s (g j) B := by
  rw [OneHoleModeOrder] at h
  obtain ⟨_,f,r,c⟩ := h
  rw [tendsto_nhds_unique (difference_tendsto _ _ w j) (difference_tendsto _ _ r j)]
  exact c j

end LiftRegularity
end ThermalCrystals.Ground
