import ThermalCrystals.Ground.ShortLiftTrace
import ThermalCrystals.Ground.SelectedOriginLocal3

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The same physical lift at two widths. The inner mask identifies the
trace used by the low-mode premise. No subsequence of Taylor words is used. -/
def liftEnergy (s L : ℝ) (φ : ℕ → ℕ) : Prop :=
  ∀ e ≤ 2*T.q+8, ∀ i : Fin (2*e+1), ∃ B : ℝ, ∀ᶠ n in atTop,
    let E := T.seq.ensemble (φ n)
    let f := E.twoHoleLiftedMode (T.two (φ n)) c R Z (M.charge T.p.1) e i
    (∃ J, TopZeroChartJet (d := e) (e+3) B L L
      (fun z => E.twoHolePhysicalSmoothMask c R (s/2) (f z)) J) ∧
    (∃ J, TopZeroChartJet (d := e) (e+3) B L L
      (fun z => E.twoHolePhysicalSmoothMask c R (2*s) (f z)) J)

end ThermalCrystals.Ground.CFinalGDRetained
