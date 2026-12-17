import ThermalCrystals.Ground.MixedChartJet
import ThermalCrystals.Ground.TwoHoleTheoremMTrace

/-! Read the physical second trace from two lifted chart jets. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- The inner jet identifies the trace at scale s. The outer mask absorbs
that scale and gives its value through the outer jet at every receiver point. -/
theorem lift_trace (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ : ℝ)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (e : ℕ) (i : Fin (2*e+1)) {B : ℝ}
    {J J' : List (Fin (2*e+3)) → List (Fin 3) → PartialWaveSpace e × Phys → K}
    (inner : TopZeroChartJet (d := e) (e+3) B L L (fun z =>
      E.twoHolePhysicalSmoothMask c R (s/2) (E.twoHoleLiftedMode hn c R Z ζ e i z)) J)
    (outer : TopZeroChartJet (d := e) (e+3) B L L (fun z =>
      E.twoHolePhysicalSmoothMask c R (2*s) (E.twoHoleLiftedMode hn c R Z ζ e i z)) J')
    {y : Phys} (hy : ‖y‖ < L) :
    E.twoHolePhysicalSmoothMask c R (2*s) (E.twoHoleSecondTrace hn c R Z ζ s e i y) =
      Real.exp (-ζ * ‖y‖) • mixedPointValue J' 0 y := by
  have hp : 2*e+3 < 2*(e+3) := by omega
  have hq : 3 < 2*(2 : ℕ) := by decide
  exact E.twoHoleSecondTrace_map_of_inner_jets hn c R Z ζ (δ := s)
    (half_pos hs) (by linarith) e i (E.twoHolePhysicalSmoothMask c R (2*s))
    (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hs le_rfl)
    hp hq hp hq inner.1 outer.1 hL inner.2.2.2 outer.2.2.2 hy

end ThermalCrystals.Ground.GroundCell
