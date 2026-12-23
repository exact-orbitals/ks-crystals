module

public import ThermalCrystals.Ground.AngularTensorKinetic
public import ThermalCrystals.Ground.TwoHoleDomainLinear
public import ThermalCrystals.Ground.AngularTransverseMask
public import ThermalCrystals.Ground.MultiplierTagLadder

/-! # Compact tensor factors from the physical transverse form graph -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open ColumnRegularity TransverseDomain

/-- The inner open ball of the tag ladder is a neighbourhood plateau
for every nonzero test value there. Its outer support lies in both Green charts. -/
theorem FieldTagLadder.tensor_chart {S : Lattice} {depth : ℕ} {c R : Phys} {inner outer A : ℝ}
    (p : FieldTagLadder S depth c R inner outer A) (i : Fin (depth+1)) :
    (∀ x, x+c∈tsupport (p.cut i).χ → x∈ball 0 (greenInjectivityRadius S)) ∧
    (∀ y, y+R∈tsupport (p.cut i).η → y∈ball 0 (greenInjectivityRadius S)) ∧
    (∀ x∈ball (0:Phys) inner, (p.cut i).χ =ᶠ[𝓝 (x+c)] fun _ => 1) ∧
    (∀ y∈ball (0:Phys) inner, (p.cut i).η =ᶠ[𝓝 (y+R)] fun _ => 1) := by
  have green := p.green i
  have core {a : Phys → ℝ} {z : Phys} (h : EqOn a 1 (closedBall z inner))
      (x : Phys) (hx : x∈ball (0:Phys) inner) : a =ᶠ[𝓝 (x+z)] fun _ => 1 := by
    have h' : x+z∈ball z inner := by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hx
    filter_upwards [isOpen_ball.mem_nhds h'] with t ht
    exact h (ball_subset_closedBall ht)
  exact ⟨fun x h => by simpa using green.1 (x+c) h,fun y h => by simpa using green.2 (y+R) h,
    core (p.core i).1,core (p.core i).2⟩

end ThermalCrystals.Ground
