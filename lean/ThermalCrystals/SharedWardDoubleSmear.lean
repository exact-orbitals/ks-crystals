import ThermalCrystals.GreenSmearing
import ThermalCrystals.GibbsShortRangeStability

/-! The twice-smoothed Coulomb kernel is the one-source potential of one
physical unit profile, including at zero separation. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.PhysicalBoundary
private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

def doubleSmearProfile (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile) : NeutralSmear :=
  let h := greenDoubleSmear_data hr
  { profile := greenDoubleSmear η.profile, smooth := h.smooth, nonneg := h.nonneg,
    compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*r))
      (h.support_ball.trans Metric.ball_subset_closedBall), radial := h.radial, mass := h.mass_one }

theorem double_smear_potential (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile) :
    smearedPotential S G (doubleSmearProfile η hr) [(1,0)] = symmetricSmearPair S G η := by
  let ρ := doubleSmearProfile η hr
  funext q
  rw [symmetricSmearPair_eq_physical_pair S hG]
  change smearedPotential S G ρ [(1,0)] q = ∫ u, ρ.profile u * G (q-toCell (toCoord S u))
  rw [periodized_probe_pair S ρ (F:=fun θ => G (q-θ)) (hG.1.comp_sub_left q)]
  have form : smearedPotential S G ρ [(1,0)] q =
      ∫ θ, G θ * periodizedSmear S ρ.profile (q-θ) ∂cellMeasure S := by
    simp [smearedPotential,smearedCharge]
  rw [form,cellMeasure,integral_smul_measure,integral_smul_measure]
  congr 1
  rw [← integral_sub_left_eq_self (fun θ => G θ * periodizedSmear S ρ.profile (q-θ)) μcell q]
  simp only [sub_sub_cancel,mul_comm]

end ThermalCrystals.PhysicalBoundary
