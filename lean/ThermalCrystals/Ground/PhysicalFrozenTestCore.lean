import ThermalCrystals.Ground.PhysicalUnmaskedTensorSplit
import ThermalCrystals.Ground.GenericAngularSpectatorTensor

/-! # A compact transverse test of the physical frozen equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine TransverseDomain

/-- The original supported complex transverse form graph. -/
abbrev PhysicalColumnFormTest {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (E : Q →L[ℂ] H)
    {V : Set Phys} (mV : MeasurableSet V) : Type _ := graph (embed E mV)

theorem signed_frozen_balance {x y q d p m h : ℂ} {f r c o : ℝ}
    (law : x+y+q+d-p-m=h) (split : q.re=f+r-c*o) :
    x.re+y.re+f+r-c*o+d.re-p.re-m.re=h.re := by
  have eqn := congrArg Complex.re law
  simp only [Complex.add_re,Complex.sub_re] at eqn
  linarith only [eqn,split]

end ThermalCrystals.Ground
