module

public import ThermalCrystals.Uniqueness.CellCover

/-! Integrals of periodic functions over a set covered by finitely many unit cells. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- A periodic nonnegative function that is integrable on the cell is integrable on a set covered
by finitely many cells, with at most the number of cells times the integral over one cell. -/
theorem integral_lift_cover_le (L : Lattice) {K : Set Phys}
    (s : Finset (Fin 3 → ℤ)) (hcover : K ⊆ ⋃ m ∈ s, fromCoord L '' cellCube m)
    {F : Cell → ℝ} (hF : Measurable F) (hFi : Integrable F μcell) (hFn : ∀ θ, 0 ≤ F θ) :
    IntegrableOn (L.lift F) K volume ∧
      (∫ x in K, L.lift F x) ≤ (s.card : ℝ) * L.vol * (∫ θ, F θ ∂μcell) := by
  have hm : Measurable (L.lift F) :=
    hF.comp ((measurable_quotientProj).comp (measurable_toCoord L))
  have hLn (x : Phys) : 0 ≤ L.lift F x := hFn _
  have hD : 0 ≤ (s.card : ℝ) * L.vol := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hmass := ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hFn)
  have hb : (∫⁻ x in K, ENNReal.ofReal (L.lift F x)) ≤
      ENNReal.ofReal ((s.card : ℝ) * L.vol * (∫ θ, F θ ∂μcell)) := by
    have hh := setLIntegral_lift_cover_le L s hcover hF.ennreal_ofReal
    change (∫⁻ x in K, ENNReal.ofReal (L.lift F x)) ≤ _ at hh
    rw [← hmass] at hh
    convert hh using 1
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (Nat.cast_nonneg s.card)]
    simp only [ENNReal.ofReal_natCast, mul_assoc]
  have hi : IntegrableOn (L.lift F) K volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ x in K, ‖L.lift F x‖ₑ) < ∞
    simp_rw [Real.eNorm_of_nonneg (hLn _)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hLn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (integral_nonneg hFn))).mp hb
end ThermalCrystals.Uniqueness
