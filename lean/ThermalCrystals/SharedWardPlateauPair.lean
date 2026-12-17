import ThermalCrystals.SharedWardDirectionalGraph
import ThermalCrystals.SharedCountConfigurationGate

/-! Localization of two distinct tagged columns with a smooth gate of the
actual particle count. The count derivatives vanish on the localization plateau. -/
noncomputable section
open MeasureTheory Complex
open scoped ContDiff
namespace ThermalCrystals.SharedWard
open GateKinetic RadialCountGate
variable {N : ℕ} {S : Lattice}

def tagCut (i : Fin N) (f : C(Cell,ℝ)) : Rep N :=
  ⟨fun x => f (x i).1, f.continuous.comp (continuous_fst.comp (continuous_apply i))⟩

private theorem cut_along (i t : Fin N) (a : Fin 3) (f d : C(Cell,ℝ))
    (hd : ∀ (q : Cell) (s : ℝ), HasDerivAt (fun r => f (toCell (toCoord S (r • EuclideanSpace.single a 1))+q))
      (d (toCell (toCoord S (s • EuclideanSpace.single a 1))+q)) s) :
    WardPilot.Along S t a (tagCut i f) ((if i=t then tagCut i d else 0) : Rep N) := by
  intro x s
  change HasDerivAt (fun r => f ((sectorDisplace S (sectorAxis t a r) x i).1))
    (((if i=t then tagCut i d else 0) : Rep N) (sectorDisplace S (sectorAxis t a s) x)) s
  by_cases it : i=t
  · subst t
    simpa only [ite_true,sectorDisplace,sectorAxis,Pi.single_eq_same,tagCut,ContinuousMap.coe_mk] using hd (x i).1 s
  · have h (r : ℝ) : (sectorDisplace S (sectorAxis t a r) x i).1 = toCell (toCoord S 0)+(x i).1 := by
      simp only [sectorDisplace,sectorAxis,Pi.single_eq_of_ne it]
    simp only [h,ite_eq_right it,ContinuousMap.zero_apply]
    exact hasDerivAt_const s _

def tagCutJet (i : Fin N) (P : WardPilot.Profile S) : Derivatives S (tagCut i P.val) where
  d t a := if i=t then tagCut i (P.d a) else 0
  dd t a := if i=t then tagCut i (P.dd a) else 0
  first t a := cut_along i t a P.val (P.d a) (P.deriv a)
  second t a := by
    by_cases it : i=t
    · simpa only [ite_eq_left it] using cut_along i t a (P.d a) (P.dd a) (P.deriv₂ a)
    · simp only [ite_eq_right it]
      exact fun x r => hasDerivAt_const r 0

end ThermalCrystals.SharedWard
