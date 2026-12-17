import ThermalCrystals.Ground.ColdKatoGreenForm
import ThermalCrystals.Ground.ColdKatoGreenTail
import ThermalCrystals.Ground.ColdKatoFormPassage
import ThermalCrystals.Ground.ColdTorusBoundary

/-! # The torus Kato form bound and the cold physical boundary

The Green function of the primitive torus controls all ordinary Kato
competitors through its local Newton singularity and its Fourier symbol.
No form estimate on Euclidean space is a hypothesis of this comparison. -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Uniqueness

/-- Infinitesimal form bound on the physical Fourier H¹ domain at zero twist. -/
theorem torus_h1_form_bound_of_kato (L : Lattice) {w : Cell → ℝ} (hw : Kato L w) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |w x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |w x| * ‖f x‖ ^ 2 ∂μcell) ≤
        ε * (kinForm L 0 f f).re + C * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  obtain ⟨G, hG, _, hmG, even, tails⟩ := exists_kato_green_high_tail L
  let v := hw.1.mk w
  have hm : Measurable v := hw.1.stronglyMeasurable_mk.measurable
  have eqv : w =ᵐ[μcell] v := hw.1.ae_eq_mk
  have hv := kato_ae_transfer L hw eqv
  have hA : 0 ≤ L.vol / (2 * Real.pi) := div_nonneg (vol_pos L).le (by positivity)
  have bounded := torus_form_bound_of_small_green_tails L v G hm hmG hA
    (fun _ hδ => tails hv hδ) (fun _ u hu hn ⟨_, hB⟩ mass row =>
      KatoGreen.periodicGreen_form L hG even u hu hn hB mass row)
  intro ε hε
  obtain ⟨C, hC, form⟩ := bounded ε hε
  refine ⟨C, hC, fun f hf => ?_⟩
  have eq : (fun x => |w x| * ‖f x‖ ^ 2) =ᵐ[μcell] (fun x => |v x| * ‖f x‖ ^ 2) :=
    eqv.mono fun x hx => congrArg (fun q : ℝ => |q| * ‖f x‖ ^ 2) hx
  exact ⟨(form f hf).1.congr eq.symm, (integral_congr_ae eq).le.trans (form f hf).2⟩

/-- The strict zone-uniform form comparison for each ordinary Kato competitor. -/
theorem strictZoneFormBound_of_kato (L : Lattice) {w : Cell → ℝ} (hw : Kato L w) :
    StrictZoneFormBound L w :=
  strictZoneFormBound_of_zero_fibre (torus_h1_form_bound_of_kato L hw)

/-- The exact physical boundary with arbitrary Kato competitors at every
filling, using contact, cooling and the signed Ward estimate for the actual
nuclear Green potential. -/
theorem coldCrystalBoundary_of_contact_cooling_ward {Λ : Lattice} (M : NeutralMotif Λ)
    (contact : GroundContact M) {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green)
    (cool : ∀ n : Cell → ℝ, Continuous n → InW2p Λ 2 n →
      (∃ c > (0 : ℝ), ∀ x, c ≤ n x) → Λ.vol * (∫ x, n x ∂μcell) = M.q →
      ∀ g, IsLaplacian Λ n g → MemLp g 2 μcell → FixedTargetCoolingBound Λ n g)
    (ward : GroundSignedWardEstimates M (PhysicalBoundary.nuclear Λ M green)) :
    ColdCrystalBoundary M green :=
  coldCrystalBoundary_of_torus_form_bound M (fun _ hw => strictZoneFormBound_of_kato Λ hw)
    contact hgreen cool ward

end ThermalCrystals.Ground
