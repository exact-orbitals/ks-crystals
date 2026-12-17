import ThermalCrystals.Ground.OneHoleJetLiftAxisSource
import ThermalCrystals.Ground.OneHoleJetLiftAxisThree
import ThermalCrystals.Ground.OneHoleJetLiftDoubleSigned

/-! # Cutoff budgets and the order-three to order-two projection -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

private theorem axis_caps (χ : Cutoff 3) :
    ∃ D : ℝ, OneHoleRegularCut χ D ∧ ∀ j, OneHoleRegularCut (oneHoleCoordCut χ j) D := by
  obtain ⟨A,a⟩ := oneHole_regular_cut_exists χ
  choose d hd using (fun j => oneHole_regular_cut_exists (oneHoleCoordCut χ j))
  obtain ⟨U,hu⟩ := (Set.finite_range d).bddAbove
  exact ⟨max A U,oneHole_regular_cut_mono a (le_max_left _ _),
    fun j => oneHole_regular_cut_mono (hd j) ((hu ⟨j,rfl⟩).trans (le_max_right _ _))⟩

private theorem axis_forget {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Column 3 H} {B : ℝ} (h : OneHolePhysicalThree V B) : OneHolePhysicalTwo V B := by
  obtain ⟨g,p,w,d,m,b,e,_⟩ := h
  exact ⟨g,p,w,d,m,b,e⟩

end ThermalCrystals.Ground
