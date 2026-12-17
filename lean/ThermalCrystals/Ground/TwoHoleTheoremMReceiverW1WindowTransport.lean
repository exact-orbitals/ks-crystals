import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1WindowRepresentative
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftGraphTransport

/-! # Match a retained window to a physical row

The outer column fixes the L² class. Only the given ball carries the
physical equality, and only almost everywhere. The derivative rows stay
with the kinetic argument.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace ENNReal
universe u

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space m × Phys

private theorem outer_eq_of_slices {f g : Z → H} (mf : MemLp f 2 volume)
    (mg : MemLp g 2 volume) (eq : topZeroSlices f = topZeroSlices g) :
    topZeroOuter f = topZeroOuter g :=
  SliceTransport.eq_of_outer_eq (SliceTransport.memLp_swap mf)
    (SliceTransport.memLp_swap mg) eq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The transpose identifies the X slices. Changing order gives the
receiver column of the very same joint representative. -/
theorem WindowTransport.joint_outer (I : Q →L[ℝ] H)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (w : energyGraph 3 (energyValue (n := m) I)) :
    ∃ r : WindowTransport.Joint (m := m) I, topZeroOuter (fun z => I (r.value z)) =
      energyValue (n := 3) (energyValue (n := m) I) w := by
  refine Exists.elim (m1_step_transpose (m := m) I B T w) (fun v transposed => ?_)
  obtain ⟨f,mf,ey,ex⟩ := transposed
  refine Exists.elim (WindowTransport.joint_rebased (m := m) I T.toGraph.toContinuousLinearMap v)
    (fun r val => ?_)
  exact ⟨r,(outer_eq_of_slices (I.comp_memLp' r.mem) mf (val.trans ex)).trans ey.symm⟩

set_option maxHeartbeats 500000 in
/-- The base can be supplied by the retained chart row, before the
choice of any Q preimage or kinetic representative. -/
theorem m1_window_match {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (eq : topZeroOuter f = topZeroOuter g) (L : ℝ) :
    f =ᵐ[volume.restrict (ball (0 : Z) L)] g := by
  have same := SliceTransport.eq_of_outer_eq mf mg eq
  apply M1Tight.joint_match mf mg
  have a := topZeroSlices_ae mf
  rw [same] at a
  filter_upwards [a,topZeroSlices_ae mg] with x h e
  filter_upwards [h,e] with y u v _ _
  exact u.symm.trans v

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.LiftRegularity.WindowTransport

variable {m : ℕ} {Q H : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space m × Phys

/-- Transfer a local identification through the common outer value. This
form also works when the kinetic proof already has the full row tuple. -/
theorem match_on (I : Q →L[ℝ] H) {q : Z → Q} {a : Column 3 (Column m H)}
    (mq : MemLp q 2 volume) (ev : topZeroOuter (fun z => I (q z)) = a)
    {f fine : Z → H} {L : ℝ} (mf : MemLp f 2 volume) (val : topZeroOuter f = a)
    (same : f =ᵐ[volume.restrict (ball (0 : Z) L)] fine) :
    (fun z => I (q z)) =ᵐ[volume.restrict (ball (0 : Z) L)] fine :=
  (m1_window_match (I.comp_memLp' mq) mf (ev.trans val.symm) L).trans same

/-- The value-only interface retains the graph column it represents.
No choice of physical test, radius or derivative is stored. -/
structure Row (I : Q →L[ℝ] H) (a : Column 3 (Column m H)) where
  value : Z → Q
  mem : MemLp value 2 volume
  outer : topZeroOuter (fun z => I (value z)) = a

/-- Use the retained representative on any window where the input row agrees. -/
theorem Row.read {I : Q →L[ℝ] H} {a : Column 3 (Column m H)} (r : Row I a)
    {f fine : Z → H} {L : ℝ} (mf : MemLp f 2 volume) (val : topZeroOuter f = a)
    (same : f =ᵐ[volume.restrict (ball (0 : Z) L)] fine) :
    (fun z => I (r.value z)) =ᵐ[volume.restrict (ball (0 : Z) L)] fine :=
  match_on I r.mem r.outer mf val same

attribute [local instance] GraphTransport.graphInner
variable [CompleteSpace Q]

/-- Select the base of the same measured graph used for the two kinetic
rows. We keep the injectivity parameter for existing callers. The
outer value is already determined before identifying the preimage. -/
theorem select (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (w : energyGraph 3 (energyValue (n := m) I)) :
    Nonempty (Row I (energyValue (n := 3) (energyValue (n := m) I) w)) := by
  exact Exists.elim (joint_outer (m := m) I B T w) fun r val => ⟨⟨r.value,r.mem,val⟩⟩

end ThermalCrystals.Ground.LiftRegularity.WindowTransport
