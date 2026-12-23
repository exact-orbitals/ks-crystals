module

public import ThermalCrystals.ForceBalanceLongWindow
public import ThermalCrystals.ForceBalancePatchAverage
public import ThermalCrystals.GibbsPoissonEnergy
public import ThermalCrystals.LocalFieldEnergy

/-! # The bound of the long-range force

The fourth moment of the count and the field energy near an electron bound the long-range force,
uniformly in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}

/-- The average per unit cell of the sum of the `3/2` powers of the long-range forces is
bounded, uniformly in the supercell and the spin sector. -/
theorem intensive_restored_moment (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    {𝒮 : StateFamily M β} (collar : UniformCollarEnergy 𝒮 η (closedBall 0 (2*a))) (A : ℝ≥0) :
    ∃ C : ℝ, ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl,
    (∀ p : Cell, (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂B.configurationLaw) ≤ A) →
    ((l:ℝ)^3)⁻¹ * (∑ i, ∫ x, ‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) ≤ C := by
  obtain ⟨D,field⟩ := collar
  let c := Real.sqrt (∫ r, ‖η.profile r‖^2)
  let K := c^(3/2:ℝ) * ((A:ℝ)^(1/4:ℝ) * (D:ℝ)^(3/4:ℝ))
  refine ⟨Λ.vol*K,fun l hl B hB count => ?_⟩
  let mark i : C(SectorConfig (M.q*l^3),ℝ) := ⟨fun x => ‖B.restoredForce η i x‖^(3/2:ℝ),(B.continuous_restoredFieldMark η i).norm.rpow_const
    fun _ => Or.inr (by norm_num)⟩
  apply B.patch_moment_bound η mark
  intro p
  obtain ⟨b,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)))).surjective p
  let E x := CubePartition.fieldEnergy (closedBall 0 (2*a)) (fullSmearChart B.toGibbsCell η x b)
  have pos x : 0 ≤ E x := integral_nonneg fun _ => sq_nonneg _
  have energy : (∫ x, E x ∂B.configurationLaw) ≤ (D:ℝ) := by
    by_cases m : AEStronglyMeasurable E B.configurationLaw
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos) m]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (field l hl B hB b)
    · rw [integral_undef (fun h => m h.aestronglyMeasurable)]
      exact D.coe_nonneg
  apply (B.restoredForce_local_moment η hη b).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  apply mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (count _) (by norm_num))
    (Real.rpow_le_rpow (integral_nonneg pos) energy (by norm_num))
    (Real.rpow_nonneg (integral_nonneg pos) _) (Real.rpow_nonneg A.coe_nonneg _)

end ThermalCrystals.Interacting
