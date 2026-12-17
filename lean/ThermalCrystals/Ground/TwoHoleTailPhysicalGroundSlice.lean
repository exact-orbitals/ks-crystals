import ThermalCrystals.Ground.TwoHoleLiftBase
import ThermalCrystals.Ground.GenericMultiplierTagLadder
import ThermalCrystals.Ground.GenericAngularGaugedFibre

/-! Ungated local representative for the angular projection. Use
the original two-column mass and the same interior tag ladder. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine TransverseDomain
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private gauge_joint_mem from ThermalCrystals.Ground.GenericAngularGaugedFibre
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)

local notation "S" => Λ.supercell l hl
local notation "Kₛ" => ColumnSpace' S (M.q*l^3-2)

/-- The ungated representative agrees pointwise on the entire core,
including every direction of every sphere used there. -/
theorem physical_ground_slice {b r : ℝ} (hb : 0 < b) (rb : r ≤ b/2)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A)
    (i : Fin (m+1)) (ζ : ℝ) :
    ∃ f : Phys × Phys → Kₛ, MemLp f 2 ν ∧
      (∃ B : ℝ, ∀ x y : Phys, B < ‖y‖ → f (x,y) = 0) ∧
      ∀ x ∈ closedBall (0:Phys) (r/8), ∀ y ∈ closedBall (0:Phys) (b/4),
        f (x,y) = Γ.twoHoleGaugedColumn hn c R ζ (x,y) := by
  let cut := inner.cut i
  let v (z : Phys × Phys) :=
    twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn) (z.1+c,z.2+R)
  let tr := (measurePreserving_add_right μ c).prod (measurePreserving_add_right μ R)
  have mv : MemLp v 2 ν := (twoTagChartLift_memLp S cut.b cut.d
    cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy
    (Γ.twoColumn_memLp hn)).comp_measurePreserving tr
  let B := 7*b/8
  have hB : tsupport cut.η ⊆ closedBall R B := (inner.support i).2
  have out (z : Phys × Phys) (hz : B < ‖z.2‖) : v z = 0 := by
    have off : z.2 + R ∉ tsupport cut.η := by
      intro h
      have a := mem_closedBall.mp (hB h)
      rw [dist_eq_norm, add_sub_cancel_right] at a
      exact hz.not_ge a
    simp only [v, twoTagChartLift, image_eq_zero_of_notMem_tsupport off, mul_zero, zero_smul]
  refine ⟨fun z => cuspGauge ζ z.2 • v z, gauge_joint_mem ζ B mv (.of_forall out),
    ⟨B, fun x y hy => (congrArg (fun w : Kₛ => cuspGauge ζ y • w) (out (x,y) hy)).trans
      (smul_zero _)⟩, ?_⟩
  intro x hx y hy
  have ix : x+c ∈ closedBall c (3*b/4) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    linarith only [mem_closedBall_zero_iff.mp hx, rb, hb]
  have iy : y+R ∈ closedBall R (3*b/4) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    linarith only [mem_closedBall_zero_iff.mp hy, hb]
  have cx : cut.χ (x+c) = 1 := (inner.core i).1 ix
  have cy : cut.η (y+R) = 1 := (inner.core i).2 iy
  change cuspGauge ζ y • ((cut.χ (x+c) * cut.η (y+R)) •
    Γ.twoColumn hn (greenProjection S (x+c),greenProjection S (y+R))) = _
  rw [cx, cy, one_mul, one_smul, greenProjection_add, greenProjection_add,
    add_comm (greenProjection S x), add_comm (greenProjection S y)] <;> rfl

end ThermalCrystals.Ground.GroundCell
