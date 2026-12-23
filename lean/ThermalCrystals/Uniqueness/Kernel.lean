module

public import ThermalCrystals.FermiDirac

/-! Sums over a product index set with a doubly stochastic kernel. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- If the rows of a nonnegative kernel sum to one, then the double sum of the kernel times a
function of the row is the sum of the function. -/
theorem weighted_rows {ι η : Type*} (P : ι → η → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, HasSum (P i) 1)
    {f : ι → ℝ} (hf : Summable f) :
    Summable (fun p : ι × η => P p.1 p.2 * f p.1) ∧
      (∑' p : ι × η, P p.1 p.2 * f p.1) = ∑' i, f i := by
  have hr (i : ι) : HasSum (fun j => ‖P i j * f i‖) ‖f i‖ := by
    convert (hrow i).mul_right ‖f i‖ using 1
    · funext j
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hP i j)]
    · rw [one_mul]
  have hnorm : Summable (fun p : ι × η => ‖P p.1 p.2 * f p.1‖) :=
    (summable_prod_of_nonneg (fun p => norm_nonneg _)).mpr
      ⟨fun i => (hr i).summable, hf.norm.congr (fun i => (hr i).tsum_eq.symm)⟩
  have hs := Summable.of_norm hnorm
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun i => (hrow i).summable.mul_right (f i))]
  exact tsum_congr fun i => by simpa using ((hrow i).mul_right (f i)).tsum_eq

/-- The same statement for the columns. -/
theorem weighted_columns {ι η : Type*} (P : ι → η → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, HasSum (fun i => P i j) 1)
    {f : η → ℝ} (hf : Summable f) :
    Summable (fun p : ι × η => P p.1 p.2 * f p.2) ∧
      (∑' p : ι × η, P p.1 p.2 * f p.2) = ∑' j, f j := by
  have hh := weighted_rows (fun j i => P i j) (fun j i => hP i j) hcol hf
  have hs : Summable (fun p : ι × η => P p.1 p.2 * f p.2) := hh.1.prod_symm
  refine ⟨hs, ?_⟩
  calc
    _ = ∑' p : η × ι, P p.2 p.1 * f p.1 := by
      exact (Equiv.prodComm ι η).tsum_eq (fun p : η × ι => P p.2 p.1 * f p.1)
    _ = _ := hh.2
end ThermalCrystals.Uniqueness
