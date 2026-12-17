import ThermalCrystals.SharedWardLongWindow
import ThermalCrystals.SharedWardPatchAverage
import ThermalCrystals.GibbsPoissonEnergy

/-! The signed restored field in the physical cell, at a fixed positive smear radius.
A fourth local count moment and the unweighted physical field collar suffice uniformly. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}

/-- The same constant works at every supercell size and every allowed spin sector.
The last displayed pairing identifies the signed measure for every measurable set. -/
theorem intensive_restored_force (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (collar : UniformGibbsCollarEnergy Λ M β η (closedBall 0 (2*a))) (A H : ℝ≥0) :
    ∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    (∀ p : Cell, (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂B.configurationLaw) ≤ A) →
    (∀ᵐ y ∂cellMeasure Λ, B.primitiveDensity y ≤ (H:ℝ)) →
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∫ y, ‖F y‖^(3/2:ℝ) ∂cellMeasure Λ) ≤ C ∧
      ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw (B.restoredFieldMark η) := by
  obtain ⟨D,field⟩ := collar
  let c := Real.sqrt (∫ r, ‖η.profile r‖^2)
  let K := c^(3/2:ℝ) * ((A:ℝ)^(1/4:ℝ) * (D:ℝ)^(3/4:ℝ))
  refine ⟨Real.sqrt H * (Λ.vol*K),fun l hl B count cap => ?_⟩
  obtain ⟨F,Fmem,pair,bound⟩ := B.restoredField_spatial η cap
  refine ⟨F,Fmem,bound.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)),pair⟩
  let mark i : C(SectorConfig (M.q*l^3),ℝ) := ⟨fun x => ‖B.restoredFieldMark η i x‖^(3/2:ℝ),(B.continuous_restoredFieldMark η i).norm.rpow_const
    fun _ => Or.inr (by norm_num)⟩
  apply B.patch_moment_bound η mark
  intro p
  obtain ⟨b,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)))).surjective p
  let E x := WardShell.fieldEnergy (closedBall 0 (2*a)) (fullSmearChart B η x b)
  have pos x : 0 ≤ E x := integral_nonneg fun _ => sq_nonneg _
  have energy : (∫ x, E x ∂B.configurationLaw) ≤ (D:ℝ) := by
    by_cases m : AEStronglyMeasurable E B.configurationLaw
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos) m]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (field l hl B b)
    · rw [integral_undef (fun h => m h.aestronglyMeasurable)]
      exact D.coe_nonneg
  apply (B.restoredFieldMark_local_moment η hη b).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  apply mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (count _) (by norm_num))
    (Real.rpow_le_rpow (integral_nonneg pos) energy (by norm_num))
    (Real.rpow_nonneg (integral_nonneg pos) _) (Real.rpow_nonneg A.coe_nonneg _)

end ThermalCrystals.PhysicalBoundary
