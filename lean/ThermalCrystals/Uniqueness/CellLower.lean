import ThermalCrystals.Uniqueness.CellIntegrals
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- A globally integrable nonnegative physical field agreeing with a periodic
field on one cell proves that cell field genuinely integrable and dominates its
physical mass. The positive lattice determinant is used before cancelling it. -/
theorem cell_integral_le_global (L : Lattice) {F : Cell → ℝ} (hF : Measurable F)
    (hFn : ∀ θ, 0 ≤ F θ) {H : Phys → ℝ} (hH : Integrable H volume)
    (hHn : ∀ x, 0 ≤ H x)
    (he : ∀ x ∈ fromCoord L '' cellCube 0, L.lift F x = H x) :
    Integrable F μcell ∧ L.vol * (∫ θ, F θ ∂μcell) ≤ (∫ x, H x) := by
  have hb : ENNReal.ofReal L.vol * (∫⁻ θ, ENNReal.ofReal (F θ) ∂μcell) ≤
      ENNReal.ofReal (∫ x, H x) := by
    rw [show L.vol = |L.A.det| from rfl, ← setLIntegral_lift_cellImage L (0 : Fin 3 → ℤ) hF.ennreal_ofReal]
    calc
      _ = ∫⁻ x in fromCoord L '' cellCube 0, ENNReal.ofReal (H x) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_cellImage L 0)] with x hx
        change ENNReal.ofReal (L.lift F x) = ENNReal.ofReal (H x)
        rw [he x hx]
      _ ≤ ∫⁻ x, ENNReal.ofReal (H x) := by
        simpa using (lintegral_mono_set (f := fun x => ENNReal.ofReal (H x))
          (subset_univ (fromCoord L '' cellCube 0)))
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hH (Eventually.of_forall hHn)).symm
  have hprod := hb.trans_lt ENNReal.ofReal_lt_top
  have hdet : ENNReal.ofReal L.vol ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr L.det_ne_zero))
  have hfin : (∫⁻ θ, ENNReal.ofReal (F θ) ∂μcell) < ∞ := by
    by_contra! ht
    have heq : (∫⁻ θ, ENNReal.ofReal (F θ) ∂μcell) = ∞ := top_le_iff.mp ht
    simp [heq,hdet] at hprod
  have hi : Integrable F μcell := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ θ, ‖F θ‖ₑ ∂μcell) < ∞
    simp_rw [Real.eNorm_of_nonneg (hFn _)]
    exact hfin
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hFn),
    ← ENNReal.ofReal_mul (show 0 ≤ L.vol from abs_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hHn)).mp hb
end ThermalCrystals.Uniqueness
