import ThermalCrystals.Ground.ColdTorusGauge
import ThermalCrystals.Ground.ColdCrystalBoundary
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.ColdWeightedRow

/-! # The cold crystal boundary with torus gauge uniqueness -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open Uniqueness

/-- A represented Kato competitor at any filling inherits the same filling and gauge. -/
theorem GroundOccupation.gauge_at_any_filling_of_strict_form_bound {L : Lattice}
    {v w n : Cell → ℝ} {μ μ' q q' : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q')
    (hv : MemLp v 2 μcell) (hw : Kato L w) (bound : StrictZoneFormBound L w)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hW : W.density =ᵐ[μcell] n) :
    q' = q ∧ ∃ c : ℝ, w =ᵐ[μcell] fun x => v x+c := by
  have fill := (W.filling_eq_of_density hW).trans (G.filling_eq_of_density hG).symm
  subst q'
  exact ⟨rfl, target_local_gauge_of_strict_form_bound L G W hv hw bound hn hpos hG hW⟩

/-- The strong cubic exclusion at every filling uses the unconditional torus bound on L²
potentials. The general ordinary Kato form estimate is only needed for the larger gauge class. -/
theorem GroundOccupation.no_strong_competitor_of_memLp_two {L : Lattice}
    {v n V : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)
    (hv : MemLp v 2 μcell) (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hV : ¬ MemLp V 3 μcell)
    (hr : MemLp (fun x => v x + V x) 3 μcell) :
    ∀ (w : Cell → ℝ) (μ' q' : ℝ), MemLp w 3 μcell →
      ¬ ∃ W : GroundOccupation L w μ' q', W.density =ᵐ[μcell] n := by
  rintro w μ' q' h3 ⟨W,hW⟩
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have h2 : MemLp w 2 μcell := h3.mono_exponent (by norm_num)
  have kw : Kato L w := kato_of_memLp L (s := 2) (by norm_num) (by simpa using h2)
  obtain ⟨C,hC,pot⟩ := l2_bloch_form_bound L h2 (by norm_num : 0 < (1/2:ℝ))
  have bound : StrictZoneFormBound L w := ⟨1/2, by constructor <;> norm_num, C, hC, pot⟩
  obtain ⟨_,c,equal⟩ := G.gauge_at_any_filling_of_strict_form_bound W hv kw bound hn hpos hG hW
  have v3 : MemLp v 3 μcell := (memLp_congr_ae (equal.mono fun x hx => by
    change w x - c = v x
    change w x = v x+c at hx
    rw [hx, add_sub_cancel_right])).mp (h3.sub (memLp_const c))
  apply hV
  convert hr.sub v3 using 1
  ext x
  change V x = v x + V x - v x
  ring

/-- The zero-temperature boundary uses the physical ground count and tagged Hessian
estimates. The remaining inputs are contact, cooling, the signed Ward estimate and a
strict torus form bound for each ordinary Kato competitor. -/
theorem coldCrystalBoundary_of_torus_form_bound {Λ : Lattice} (M : NeutralMotif Λ)
    (torus : ∀ w : Cell → ℝ, Kato Λ w → StrictZoneFormBound Λ w)
    (contact : GroundContact M) {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green)
    (cool : ∀ n : Cell → ℝ, Continuous n → InW2p Λ 2 n →
      (∃ c > (0 : ℝ), ∀ x, c ≤ n x) → Λ.vol * (∫ x, n x ∂μcell) = M.q →
      ∀ g, IsLaplacian Λ n g → MemLp g 2 μcell → FixedTargetCoolingBound Λ n g)
    (ward : GroundSignedWardEstimates M (PhysicalBoundary.nuclear Λ M green)) :
    ColdCrystalBoundary M green := by
  rintro ν _ ⟨G, hG⟩
  have h2 := (groundRowInputs_of_physical_count (groundCountExpMoment_physical M)).1
  obtain ⟨sites, offSites⟩ := floors_of_contact M G contact
  obtain ⟨n, hn, hH2, mass, test, _, floor⟩ :=
    ground_limit_positive Λ M.q ν G.density (fun j => (G.isDensity j).1)
      (fun j => (G.isDensity j).2.1) (fun j => (G.isDensity j).mass)
      (G.h2_of_uniform h2) (G.weak hG) (motifSites M) sites offSites
  have nuclearL2 := PhysicalBoundary.nuclear_l2 Λ M (PhysicalBoundary.periodicGreen_memLp_two hgreen)
  obtain ⟨g, lap, g2, signed⟩ := ground_signed_ward_limit G hG nuclearL2 ward hn test
  obtain ⟨v, μ, O, v2, same, residual⟩ := positive_target_ground_inverse_of_cooling_bound Λ
    hn floor mass lap g2 (cool n hn hH2 floor mass g lap g2)
  have remainder := ground_nuclear_remainder hn floor signed residual
  obtain ⟨weakNuclear, strongNuclear⟩ := nuclear_ground_weak_not_strong M hgreen
  have weak : WeakCellL3 v := by
    simpa only [add_sub_cancel_right] using (weakCellL3_of_memLp remainder).sub weakNuclear
  have kato : Kato Λ v := kato_of_memLp Λ (s := 2) (by norm_num) (by simpa using v2)
  have pos : ∀ x, 0 < n x := fun x => floor.choose_spec.1.trans_le (floor.choose_spec.2 x)
  let d : C(Cell, ℝ) := ⟨n,hn⟩
  have physicalMass : (∫ x, d x ∂cellMeasure Λ) = M.q := (O.filling_eq_of_density same).symm
  refine ⟨d, v, μ, O, hH2, floor, measure_eq_ground_density d (fun x => (pos x).le) test,
    physicalMass, same, kato, weak.physical, remainder, ?_,
    O.no_strong_competitor_of_memLp_two v2 hn pos same strongNuclear remainder⟩
  intro w μ' q' W hW
  exact ⟨(W.filling_eq_of_density hW).trans physicalMass,
    fun kw => (O.gauge_at_any_filling_of_strict_form_bound W v2 kw (torus w kw) hn pos same hW).2⟩

end ThermalCrystals.Ground
