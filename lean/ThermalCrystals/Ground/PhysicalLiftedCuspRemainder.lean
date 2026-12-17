import ThermalCrystals.Ground.PhysicalModeCuspSource

/-! # The canonical L² remainder after subtracting the lifted first-site Coulomb pole -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order Hardy integrability at the origin applies to every lifted graph,
without requiring a radial representative or an equation. -/
theorem energy_pole_mem (hn : 2<n) (I : F →L[ℝ] H) (w : energyGraph n I) (Z : ℝ) :
    MemLp (fun x => (Z/‖x‖) • energyValue I w x) 2 volume := by
  let v := fun x : Space n => ‖x‖⁻¹ • energyValue I w x
  let J := physicalEnergyJet I (fun _ : List (Fin n) => w)
  have jet : IsHilbertSobolevJet 1 J := physicalEnergyJet_sobolev I 0 _ (by simp)
  have hi := (hilbert_hardy_iterate_integral jet (by omega)).1
  have sq (x : Space n) : ‖v x‖^2=‖J [] x‖^2*‖x‖^(-(2*((1:ℕ):ℝ))) := by
    change ‖‖x‖⁻¹ • energyValue I w x‖^2 = ‖energyValue I w x‖^2 * _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    simp only [Nat.cast_one,mul_one,Real.rpow_neg (norm_nonneg x),Real.rpow_two,inv_pow,mul_pow]
    ring
  have hv : MemLp v 2 volume := (memLp_two_iff_integrable_sq_norm
    (measurable_norm.inv.aestronglyMeasurable.smul (Lp.memLp (energyValue I w)).aestronglyMeasurable)).2
      (hi.congr (Eventually.of_forall fun x => (sq x).symm))
  have scaled : MemLp (fun x => Z • v x) 2 volume := hv.const_smul Z
  simpa only [v,smul_smul,div_eq_mul_inv] using scaled

end ThermalCrystals.Ground.LiftRegularity
