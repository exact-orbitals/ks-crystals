import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyIncrement
import ThermalCrystals.Ground.OneHoleJetLiftLocalSevenPaid
import ThermalCrystals.Ground.OneHoleJetLiftInnerRead
import ThermalCrystals.Ground.OneHoleJetLiftCommon
import ThermalCrystals.Ground.OneHoleExteriorForm
import ThermalCrystals.Ground.OneHoleJetCoreStatements
import ThermalCrystals.PhysicalSmearChoice

/-! # The finite set of signed increments for any given inner jet

One extra count buys the IMS branch. The other branch keeps the
count and raises the gate exponent. At fixed degree d the physical
product estimates needed at source order r+5 have r+b+j+3=d.
Here b counts IMS branches and j counts branches without a loss.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

theorem oneHole_poly_graph {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ R : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (hR : 0 < R) (d p q m : ℕ) (hd : 2 ≤ d)
    (base : ∀ b j, OneHoleGraphsAt M c δ Z R r_obs η hη d 5 p (q+b) (m+j+6))
    (table : ∀ r b j : ℕ, r+b+j+3 = d →
      OneHolePolyAt M c δ Z R r_obs η hη d (r+5) (r+1) p (q+b) (m+j+r+3)) :
    OneHoleGraphsAt M c δ Z R r_obs η hη d (d+3) p q (m+d+4) := by
  have gain (r b j : ℕ) (depth : r+b+j+2 = d) :
      OneHoleGraphsAt M c δ Z R r_obs η hη d (r+5) p (q+b) (m+j+r+6) := by
    induction r generalizing b j with
    | zero => exact base b j
    | succ r ih =>
      have high := ih b (j+1) (by omega)
      rw [show m+(j+1)+r+6 = m+j+r+6+1 by omega] at high
      have low := ih (b+1) j (by omega)
      have inc := oneHole_poly_increment M c hc hδ η hη hr hfit hclear hR d
        (r+5) (r+1) p (q+b) (m+j+r+3) (by omega) (table r b j (by omega))
      exact oneHole_lift_graph_step M c hc hδ η hη hR d (r+5) p (q+b) (m+j+r+6)
        (by omega) high low inc
  have top := gain (d-2) 0 0 (by omega)
  rw [show d-2+5 = d+3 by omega,show m+0+(d-2)+6 = m+d+4 by omega] at top
  exact top

end ThermalCrystals.Ground
