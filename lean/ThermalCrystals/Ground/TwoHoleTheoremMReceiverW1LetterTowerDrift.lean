import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Drift
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource

/-! # Subcritical ordered drift for the measured letter -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
namespace ThermalCrystals.Ground.LiftRegularity
open private total_nonneg term_le_total from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Drift
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private weak_on_open from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : Column n H} {b : List (Fin n) → ℝ}

/-- The prescribed gradient and the supplied ordered rows agree in L².
The initial letter goes on the right of every subsequent word. -/
theorem m1_tower_gradient (DX : Fin n → Column n H) (h : TopZeroHasRows (p+1) v b)
    (weak : HasHilbertWeakGradientN v (fun i => DX i)) (i : Fin n) :
    TopZeroHasRows p (DX i) (fun a => b (a ++ [i])) := by
  obtain ⟨U,e,d,c⟩ := h
  have base : ⇑(U []) =ᵐ[volume.restrict univ] ⇑v := by
    rw [e] <;> exact .of_forall fun _ => rfl
  refine ⟨fun a => U (a ++ [i]),?_,fun a ha => d (a ++ [i]) (by simpa using ha),
    fun a ha => c (a ++ [i]) (by simpa using ha)⟩
  apply Lp.ext
  simpa only [Measure.restrict_univ, List.nil_append] using
    weak_on_open isOpen_univ (d [] (by simp)) weak base i

/-- Localizing a priced column does not consume another derivative. -/
theorem m1_tower_cut (χ : Cutoff n) (h : TopZeroHasRows p v b) :
    TopZeroHasRows p (cutColumn χ v) (fun a => topZeroCutCost χ a * topZeroWordSum p b) := by
  obtain ⟨U,e,d,c⟩ := h
  have jet : IsHilbertSobolevJet p (fun a => ⇑(U a)) := ⟨fun _ _ => Lp.memLp _,d⟩
  have coe (a) : jetColumn (⇑(U a)) = U a := by simp [jetColumn,Lp.memLp]
  have bound (a) (ha : a.length ≤ p) : ‖jetColumn (⇑(U a))‖ ≤ topZeroWordSum p b := by
    rw [coe]
    exact (c a ha).trans (term_le_total p b a ha)
  obtain ⟨V,base,grad,cost⟩ := topZero_cut_rows_budget χ jet bound
  rw [coe,e] at base
  exact ⟨V,base,grad,cost⟩

end ThermalCrystals.Ground.LiftRegularity
