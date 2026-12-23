module

public import ThermalCrystals.ReferenceMeasure

/-!
# The measure of the cell

`cellMeasure S` is the Haar probability measure `μcell` times the volume of the cell. Integrals and
null sets are compared, and a property that holds almost everywhere holds almost everywhere at the
difference of two points.
-/

@[expose] public section

open MeasureTheory Measure Filter
open scoped ENNReal

namespace ThermalCrystals

variable {E : Type*} [NormedAddCommGroup E]

theorem integral_cellMeasure [NormedSpace ℝ E] (S : Lattice) (f : Cell → E) :
    (∫ θ, f θ ∂cellMeasure S) = S.vol • ∫ θ, f θ ∂μcell := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le]

theorem integral_cellMeasure_eq_mul (S : Lattice) (f : Cell → ℝ) :
    (∫ θ, f θ ∂cellMeasure S) = S.vol * ∫ θ, f θ ∂μcell :=
  integral_cellMeasure S f

theorem integrable_μcell_of_cellMeasure {S : Lattice} {f : Cell → E}
    (hf : Integrable f (cellMeasure S)) : Integrable f μcell := by
  rw [cellMeasure, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.2 (vol_pos S))
    ENNReal.ofReal_ne_top] at hf
  exact hf

theorem memLp_μcell_of_cellMeasure {S : Lattice} {f : Cell → E}
    (hf : MemLp f 2 (cellMeasure S)) : MemLp f 2 μcell := by
  have hv : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  refine hf.of_measure_le_smul (c := (ENNReal.ofReal S.vol)⁻¹) (ENNReal.inv_ne_top.mpr hv) ?_
  rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel hv ENNReal.ofReal_ne_top, one_smul]

theorem μcell_singleton_zero : μcell ({0} : Set Cell) = 0 := by
  by_contra hn
  exact (measure_ne_top μcell Set.univ)
    (Set.infinite_univ.meas_eq_top ⟨μcell ({0} : Set Cell), hn, fun x _ => le_of_eq (by simp)⟩)

theorem measurePreserving_sub_left_cell (θ : Cell) :
    MeasurePreserving (fun φ : Cell => θ - φ) μcell μcell := by
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_left μcell θ).comp (Measure.measurePreserving_neg μcell)

variable {f g : Cell → ℝ}

theorem sub_left_ae_cellMeasure (S : Lattice) (h : f =ᵐ[μcell] g) (c : Cell) :
    ∀ᵐ θ ∂cellMeasure S, f (c - θ) = g (c - θ) :=
  Measure.smul_absolutelyContinuous
    ((measurePreserving_sub_left_cell c).quasiMeasurePreserving.ae h)

theorem sub_right_ae_cellMeasure (S : Lattice) (h : f =ᵐ[μcell] g) (c : Cell) :
    ∀ᵐ θ ∂cellMeasure S, f (θ - c) = g (θ - c) := by
  have mp : MeasurePreserving (fun θ : Cell => θ - c) μcell μcell := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μcell (-c)
  exact Measure.smul_absolutelyContinuous (mp.quasiMeasurePreserving.ae h)

theorem sub_ae_prod_cellMeasure (S : Lattice) (h : f =ᵐ[μcell] g) :
    ∀ᵐ z : Cell × Cell ∂(cellMeasure S).prod (cellMeasure S), f (z.1 - z.2) = g (z.1 - z.2) :=
  MeasureTheory.QuasiMeasurePreserving.ae (p := fun θ => f θ = g θ)
    (MeasureTheory.QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun c => by
      have mp : MeasurePreserving (fun θ : Cell => θ - c) μcell μcell := by
        simpa only [sub_eq_add_neg] using measurePreserving_add_right μcell (-c)
      exact ⟨mp.measurable.aemeasurable, (Measure.smul_absolutelyContinuous.map mp.measurable).trans
        mp.quasiMeasurePreserving.absolutelyContinuous⟩)) h

end ThermalCrystals
