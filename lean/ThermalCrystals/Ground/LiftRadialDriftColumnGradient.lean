import ThermalCrystals.Ground.LiftPhysicalDriftSource
import ThermalCrystals.Ground.HilbertHardyFirst

/-! # First weak derivative of the radial drift times a localized energy vector -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private firstJet firstJet_weak from ThermalCrystals.Ground.HilbertHardyFirst
open private driftTerm_memLp from ThermalCrystals.Ground.LiftDriftCommutator
open private coeff_measurable from ThermalCrystals.Ground.LiftDriftSubcritical
open private splits term from ThermalCrystals.Ground.HilbertSobolevCutoff

theorem liftDriftComponent_memLp_top (hn : 2<n) (κ : ℝ) (j : Fin n) : MemLp (liftDriftComponent κ j) ⊤ volume := by
  let : Nonempty (Fin n) := ⟨j⟩
  have meas := coeff_measurable κ j [] (by omega)
  obtain ⟨B,_,bound⟩ := liftDriftComponent_derivative_bound κ j []
  exact memLp_top_of_bound meas B ((volume.ae_ne (0:Space n)).mono fun x hx => by simpa [hardyCartesianDerivative] using bound x hx)

/-- Multiplying an H¹ column by the radial direction preserves H¹ in every
lifted dimension n>2. The derivative includes the signed derivative of the
direction at order one and the actual weak derivative of the column. -/
theorem radial_drift_column_gradient (hn : 2<n) (κ : ℝ) (j : Fin n) (u : Column n H)
    (du : Fin n → Column n H) (weak : HasHilbertWeakGradientN u (fun i => du i)) :
    let a := liftDriftComponent κ j
    let g := fun (i : Fin n) (x : Space n) => hardyCartesianDerivative a [i] x • u x + a x • du i x
    MemLp (fun x => a x • u x) 2 volume ∧ (∀ i, MemLp (g i) 2 volume) ∧
      HasHilbertWeakGradientN (jetColumn (fun x => a x • u x)) (fun i => jetColumn (g i)) := by
  intro a g
  let : Nonempty (Fin n) := ⟨j⟩
  let J := firstJet (⇑u) (fun i => ⇑(du i))
  have jet : IsHilbertSobolevJet 1 J := firstJet_weak (Lp.memLp u) (fun i => Lp.memLp (du i)) weak
  have bounded := liftDriftComponent_memLp_top hn κ j
  have val : MemLp (fun x => a x • u x) 2 volume := bounded.smul (Lp.memLp u)
  have mg (i : Fin n) : MemLp (g i) 2 volume := by
    have meas := coeff_measurable κ j [i] (by omega)
    obtain ⟨B,_,bound⟩ := liftDriftComponent_derivative_bound κ j [i]
    have der : MemLp (fun x => hardyCartesianDerivative a [i] x • u x) 2 volume := by
      apply driftTerm_memLp (p:=1) (C:=B) meas (Lp.memLp u).aestronglyMeasurable
      · exact (volume.ae_ne (0:Space n)).mono fun x hx => by simpa only [List.length_singleton] using bound x hx
      · simpa using (hilbert_hardy_first_integral hn (Lp.memLp u) (fun j => Lp.memLp (du j)) weak).1
    exact der.add (bounded.smul (Lp.memLp (du i)))
  have row (i : Fin n) : chartCutoffJet a J [i] = g i := by
    funext x
    simp [g,chartCutoffJet,splits,term,firstJet,J,hardyCartesianDerivative]
  have base : chartCutoffJet a J [] = (fun x => a x • u x) := funext fun x => chartCutoffJet_nil a J x
  have prod : IsHilbertSobolevJet 1 (chartCutoffJet a J) := by
    apply jet.puncturedProduct (by omega) (fun x hx => liftDriftComponent_smooth κ j hx)
    intro w len
    cases w with
    | nil => rwa [base]
    | cons i w =>
      have endWord : w=[] := by simpa using len
      subst w
      change MemLp (chartCutoffJet a J [i]) 2 volume
      rw [row]
      exact mg i
  refine ⟨val,mg,?_⟩
  apply weakGradient_congr_ae _ (jetColumn_ae val).symm (fun i => (jetColumn_ae (mg i)).symm)
  simpa only [base,row] using prod.weak [] (by simp)

end ThermalCrystals.Ground.LiftRegularity
