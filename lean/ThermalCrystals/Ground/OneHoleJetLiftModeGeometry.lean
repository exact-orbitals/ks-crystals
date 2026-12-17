import ThermalCrystals.Ground.OneHoleJetLiftModeParity
import ThermalCrystals.Ground.OneHoleJetLiftModeOrderFive
import ThermalCrystals.Ground.OneHoleJetLiftModeMatrix
import ThermalCrystals.Ground.OneHoleJetLiftModeJet
import ThermalCrystals.Ground.OneHoleStatements

/-! # Geometric estimate for the original degree-three increment

Absorb the sign, the given cutoff and the reciprocal field multiplier
in the Taylor coefficients. The linear row uses only the even part.
All nine terms of the quadratic remainder use the full physical column.
The final gauge constant is chosen before the physical fibre.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem row_sum_read (u : Fin 3 → Column 3 H) (v : Fin 3 → Phys → H)
    (h : ∀ i, ⇑(u i) =ᵐ[volume] v i) :
    ∀ᵐ x ∂volume, (∑ i, u i : Column 3 H) x = ∑ i, v i x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ u,ae_all_iff.mpr h] with x e r
  rw [e,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => r i

end ThermalCrystals.Ground.LiftRegularity
