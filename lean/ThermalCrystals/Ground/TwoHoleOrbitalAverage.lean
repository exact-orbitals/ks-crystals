import ThermalCrystals.Ground.TwoHoleCoulombTrialLaw
import ThermalCrystals.SharedCountCalibratedClassical

/-! # The independent orbital averages of two inserted radial packets -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
variable {S : Lattice}

open private integrable_smear_pair_cell from ThermalCrystals.SharedCountCalibratedClassical

private theorem orbital_density_measurable (f : OneMode S) :
    Measurable (fun p => ENNReal.ofReal (‖f p‖^2)) :=
  ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal

theorem integral_twoHoleOrbitalLaw (f : OneMode S) (K : Cell × Fin 2 → ℝ) :
    ∫ p, K p ∂twoHoleOrbitalLaw S f = ∫ p, K p * ‖f p‖^2 ∂spaceSpinMeasure S := by
  rw [twoHoleOrbitalLaw, integral_withDensity_eq_integral_toReal_smul
    (orbital_density_measurable f) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) K]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

theorem integrable_twoHoleOrbitalLaw_iff (f : OneMode S) (K : Cell × Fin 2 → ℝ) :
    Integrable K (twoHoleOrbitalLaw S f) ↔ Integrable (fun p => K p * ‖f p‖^2) (spaceSpinMeasure S) := by
  rw [twoHoleOrbitalLaw, integrable_withDensity_iff (orbital_density_measurable f)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Forgetting spin gives the physical, translated smear density against spatial cell volume. -/
theorem IsRadialPacket.spatial_orbitalLaw {z : Cell} {r : ℝ} {ρ : Phys → ℝ} {f : OneMode S}
    (hf : IsRadialPacket S z r ρ f) :
    MeasurePreserving Prod.fst (twoHoleOrbitalLaw S f)
      ((cellMeasure S).withDensity (fun x => ENNReal.ofReal (greenPeriodize S ρ (x-z)))) := by
  refine ⟨measurable_fst, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA, twoHoleOrbitalLaw, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have pre : (Prod.fst ⁻¹' A : Set (Cell × Fin 2)) = A ×ˢ (univ : Set (Fin 2)) := by ext; simp
  rw [pre]
  change ∫⁻ p, _ ∂((cellMeasure S).prod Measure.count).restrict (A ×ˢ univ) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ (orbital_density_measurable f).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.2] with x hx
  rw [lintegral_count, tsum_fintype, ← hx, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

private theorem radial_density_measurable {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) (x : Cell) :
    Measurable (fun p : Cell => ENNReal.ofReal (greenPeriodize S ρ (p-x))) :=
  ((greenPeriodize_continuous S hρ.smooth hρ.hasCompactSupport').comp
    (continuous_id.sub continuous_const)).measurable.ennreal_ofReal

private theorem radial_density_nonneg {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) (x : Cell) :
    0 ≤ greenPeriodize S ρ x := tsum_nonneg (fun _ => hρ.nonneg _)

/-- The interaction of two spinful radial orbitals is a single convolution, with the second
coordinate minus the first matching the order of the physical labelled pair. -/
theorem IsRadialPacket.integral_orbitalPair {X Y : Cell} {r s : ℝ} {ρ σ : Phys → ℝ}
    {f g : OneMode S} (hf : IsRadialPacket S X r ρ f) (hg : IsRadialPacket S Y s σ g)
    {G : Cell → ℝ} (hGM : Measurable G) (hG : Integrable G μcell) :
    Integrable (fun p : (Cell × Fin 2) × (Cell × Fin 2) => G (p.2.1-p.1.1))
      ((twoHoleOrbitalLaw S f).prod (twoHoleOrbitalLaw S g)) ∧
    (∫ p : (Cell × Fin 2) × (Cell × Fin 2), G (p.2.1-p.1.1)
      ∂(twoHoleOrbitalLaw S f).prod (twoHoleOrbitalLaw S g)) =
      smearPotential S G (blobPairProfile ρ σ) (Y-X) := by
  let mf := twoHoleOrbitalLaw S f
  let mg := twoHoleOrbitalLaw S g
  let μ := cellMeasure S
  let dρ (p : Cell) := ENNReal.ofReal (greenPeriodize S ρ (p-X))
  let dσ (p : Cell) := ENNReal.ofReal (greenPeriodize S σ (p-Y))
  have mρ : Measurable dρ := radial_density_measurable hf.1 X
  have mσ : Measurable dσ := radial_density_measurable hg.1 Y
  have trρ (q : Cell) : (dρ q).toReal = periodizedSmear S ρ (q-X) :=
    (ENNReal.toReal_ofReal (radial_density_nonneg hf.1 _)).trans (congr_fun (greenPeriodize_eq_periodizedSmear S ρ) _)
  have trσ (q : Cell) : (dσ q).toReal = periodizedSmear S σ (q-Y) :=
    (ENNReal.toReal_ofReal (radial_density_nonneg hg.1 _)).trans (congr_fun (greenPeriodize_eq_periodizedSmear S σ) _)
  have md : Measurable (fun p : Cell × Cell => dσ p.1 * dρ p.2) :=
    (mσ.comp measurable_fst).mul (mρ.comp measurable_snd)
  have mp := (hg.spatial_orbitalLaw.prod hf.spatial_orbitalLaw).comp (Measure.measurePreserving_swap (μ := mf) (ν := mg))
  let P (p : (Cell × Fin 2) × (Cell × Fin 2)) := (p.2.1,p.1.1)
  let K (p : Cell × Cell) := G (p.1-p.2)
  have pres : MeasurePreserving P (mf.prod mg) ((μ.withDensity dσ).prod (μ.withDensity dρ)) := mp
  have km : Measurable K := hGM.comp (measurable_fst.sub measurable_snd)
  constructor
  · apply pres.integrable_comp_of_integrable (g := K)
    rw [prod_withDensity mσ mρ, integrable_withDensity_iff
      md (ae_of_all _ fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    simpa only [K, ENNReal.toReal_mul, trρ, trσ]
      using integrable_smear_pair_cell S hG hg.1 hf.1 Y X
  change ∫ p, K (P p) ∂mf.prod mg = _
  rw [← integral_map pres.measurable.aemeasurable km.stronglyMeasurable.aestronglyMeasurable, pres.map_eq,
    prod_withDensity mσ mρ, integral_withDensity_eq_integral_toReal_smul
      md (ae_of_all _ fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) K,
    blobPairProfile_comm ρ σ, ← integral_cell_smear_pair S hG hg.1 hf.1 Y X]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [K, ENNReal.toReal_mul, trρ, trσ, smul_eq_mul]
    ring

end ThermalCrystals.Ground
