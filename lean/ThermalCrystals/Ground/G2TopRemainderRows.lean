import ThermalCrystals.Ground.G2TopRemainderPair
import ThermalCrystals.Ground.G2TopPhysicalRows
import ThermalCrystals.Ground.G1RungTwoFirstMixedShell

/-! # The complete upper-source column before normalized angular projection -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport GateKinetic SpectatorSymbol
open private g1_paid_add_shell from ThermalCrystals.Ground.G1RungTwoFirstMixedShell

private theorem g2_top_weak_fin {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {O Y : Set Phys} (hO : MeasurableSet O) (f g : ι → Phys × Phys → H)
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict (O ×ˢ Y)))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (O ×ˢ Y)))
    (hw : ∀ i, ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      ConormalGenerator.dilation.WeakDerivativeOn O (fun x => f i (x,y)) (fun x => g i (x,y)))
    (I : Finset ι) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ConormalGenerator.dilation.WeakDerivativeOn O
      (fun x => ∑ i ∈ I, f i (x,y)) (fun x => ∑ i ∈ I, g i (x,y)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact .of_forall fun _ _ _ _ _ => by simp
  | @insert i I hi ih =>
    have hfI : MemLp (fun z => ∑ j ∈ I, f j z) 2 (volume.restrict (O ×ˢ Y)) :=
      memLp_finsetSum I fun j _ => hf j
    have hgI : MemLp (fun z => ∑ j ∈ I, g j z) 2 (volume.restrict (O ×ˢ Y)) :=
      memLp_finsetSum I fun j _ => hg j
    have h := g1_paid_add_shell (H := H) (O := O) (Y := Y) hO .dilation
      (f := f i) (g := fun z => ∑ j ∈ I, f j z)
      (f' := g i) (g' := fun z => ∑ j ∈ I, g j z)
      (hf i) hfI (hg i) hgI (hw i) ih
    simpa only [Finset.sum_insert hi] using h

end ThermalCrystals.Ground
