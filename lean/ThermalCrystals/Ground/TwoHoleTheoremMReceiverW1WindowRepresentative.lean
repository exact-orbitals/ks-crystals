import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointJoint
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.LiftSliceRecovery

/-! # Read the joint representative of a factored graph in X order -/

noncomputable section
open MeasureTheory Filter
universe u

namespace ThermalCrystals.Ground.LiftRegularity.WindowTransport
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H E : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space m × Phys

/-- A joint preimage and the weak derivatives of its observation.
The two column orders use this same data. -/
structure Joint (I : Q →L[ℝ] H) where
  value : Z → Q
  dx : Fin m → Z → H
  dy : Fin 3 → Z → H
  mem : MemLp value 2 volume
  memX : ∀ i, MemLp (dx i) 2 volume
  memY : ∀ j, MemLp (dy j) 2 volume
  weakX : HasMixedWeakGradientX (fun z => I (value z)) dx
  weakY : HasMixedWeakGradientY (fun z => I (value z)) dy

private theorem joint_columns (I : Q →L[ℝ] H) (P : E →L[ℝ] Column 3 Q) (V : E →L[ℝ] Column 3 H)
    (D : Fin 3 → E →L[ℝ] Column 3 H)
    (align : ∀ a, V a = I.compLpL 2 volume (P a))
    (grad : ∀ a, HasHilbertWeakGradientN (V a) (fun j => D j a))
    (s : Column m E) (X : Fin m → Column m (Column 3 H))
    (weak : HasHilbertWeakGradientN (V.compLpL 2 volume s) (fun i => X i)) :
    ∃ r : Joint (m := m) I, topZeroSlices (fun z => I (r.value z)) = V.compLpL 2 volume s := by
  obtain ⟨q,dy,mq,my,wy,val⟩ := SliceRecovery.recover_y I P V D align grad s
  choose dx mx ex using fun i => SliceRecovery.realize (X i)
  refine ⟨⟨q,dx,dy,mq,mx,my,?_,wy⟩,val⟩
  have derivatives : (fun i => topZeroSlices (dx i)) = X := funext ex
  rw [← val, ← derivatives] at weak
  exact m1_adjoint_joint_x (f := fun z => I (q z)) (I.comp_memLp' mq) mx weak

/-- Read the joint row in X order through a bounded change of fibre. -/
theorem joint_rebased (I : Q →L[ℝ] H) (R : E →L[ℝ] energyGraph 3 I)
    (v : energyGraph m ((energyValue (n := 3) I).comp R)) :
    ∃ r : Joint (m := m) I, topZeroSlices (fun z => I (r.value z)) =
      energyValue (n := m) ((energyValue (n := 3) I).comp R) v := by
  let V := (energyValue (n := 3) I).comp R
  exact joint_columns (m := m) I ((energyTransverse (n := 3) I).comp R) V
    (fun j => (energyGradient (n := 3) I j).comp R)
    (fun _ => rfl) (fun a => energyValue_gradient (n := 3) I (R a))
    (energyTransverse (n := m) V v) (fun i => energyGradient (n := m) V i v)
    (energyValue_gradient (n := m) V v)

end ThermalCrystals.Ground.LiftRegularity.WindowTransport
