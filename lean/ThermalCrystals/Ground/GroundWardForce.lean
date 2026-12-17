import ThermalCrystals.Ground.GroundWardForceLong
import ThermalCrystals.Ground.GroundWardForceBalance

/-!
# The signed Ward estimates of the ground state

Ground twin of the warm derivation of the finite-cell signed Ward estimates, at the level of
`gibbsWardPassage_of_shellTransfer_and_shortMajorant`. The main statement
`groundSignedWardEstimates_of_hessian_and_shortMajorant` proves
`GroundSignedWardEstimates M (nuclear Λ M green)` for every periodic Green function from

* `GroundCountExpMoment M` (ground twin of `GibbsCountExpMoment`),
* `GroundUniformTaggedHessian M` (ground twin of `UniformTaggedHessian`; it follows from the
  count moment and `GroundTaggedShellTransfer M`, the ground twin of `TaggedShellTransfer`,
  see `groundSignedWardEstimates_of_shellTransfer_and_shortMajorant`),
* `GroundUniformShortForceMajorant M η` for every admissible smear (ground twin of
  `UniformShortForceMajorant`).

The steps are the warm ones with the ground law in place of the Gibbs law:

* the stress divergence from the Hessian (`groundUniformStressDivergence_of_hessian`);
* the short pair force from the window majorant (`groundUniformShortPairForce_of_majorant`);
* the long pair force from the collar field energy, the Hessian and the count moment
  (`groundUniformLongPairForce_of_collar`), the collar field energy being the proved ground
  field budget `ground_canonical_field_of_weyl`;
* the pair force from its long and short parts and the electronic force from the pair force
  (`groundUniformPairForce_of_long_short`, `groundUniformElectronicForce_of_pairForce`);
* the finite measured balance (`groundSignedWardEstimates_of_hessian_and_forces`).

The warm spectator readouts enter only the limit passage and have no counterpart here. No
temperature and no heat term occur. The Euclidean inputs (`newtonEnclosedMassLaw`,
`euclidean_newton_poisson`) are proved in the library.
-/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- **Ground uniform electronic force from the short pair force.** The ground count moment,
the uniform ground tagged Hessian and the ground short pair force for every admissible smear
give the uniform ground electronic force for the bare nuclear multiplier of every periodic
Green function (ground twin of `uniformElectronicForce_of_shortForce`). The collar field
energy is the ground field budget `ground_canonical_field_of_weyl`. -/
theorem groundUniformElectronicForce_of_shortForce
    (moment : GroundCountExpMoment M) (hessian : GroundUniformTaggedHessian M)
    (short : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      GroundUniformShortPairForce M η) :
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      GroundUniformElectronicForce M (nuclear Λ M G) := by
  obtain ⟨r,hr,c,hc,D,_,mom⟩ := moment
  obtain ⟨η,a,ha,small,_,collars⟩ := ground_canonical_field_of_weyl M hr
  have collar := collars _ (isCompact_closedBall (0:Phys) (2*a))
  have har : a ≤ r := by linarith [ha.radius_pos]
  have count := GroundCountExpMoment.smaller_radius mom hc har
  have long := groundUniformLongPairForce_of_collar η ha collar hessian (half_pos hc) count
  exact groundUniformElectronicForce_of_pairForce hessian
    (groundUniformPairForce_of_long_short newtonEnclosedMassLaw euclidean_newton_poisson ha
      hessian long (short η a ha))

/-- **Ground uniform electronic force from the short force majorant.** The same statement
with the short pair force reduced to its window majorant. -/
theorem groundUniformElectronicForce_of_shortMajorant
    (moment : GroundCountExpMoment M) (hessian : GroundUniformTaggedHessian M)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      GroundUniformShortForceMajorant M η) :
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      GroundUniformElectronicForce M (nuclear Λ M G) :=
  groundUniformElectronicForce_of_shortForce moment hessian fun η a ha =>
    groundUniformShortPairForce_of_majorant newtonEnclosedMassLaw ha (major η a ha)

/-- **The signed Ward estimates of the ground state.** For every periodic Green function, the
ground count moment, the uniform ground tagged Hessian and the window majorant of the short
pair force for every admissible smear give the signed Ward estimates for the nuclear
potential: a uniform ceiling of the folded ground density and a signed Laplacian identity
with a remainder bounded in `L³`, eventually in the supercell size. -/
theorem groundSignedWardEstimates_of_hessian_and_shortMajorant
    (moment : GroundCountExpMoment M) (hessian : GroundUniformTaggedHessian M)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      GroundUniformShortForceMajorant M η)
    {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green) :
    GroundSignedWardEstimates M (nuclear Λ M green) :=
  groundSignedWardEstimates_of_hessian_and_forces hessian
    (groundUniformStressDivergence_of_hessian M hessian)
    (nuclear_l2 Λ M (periodicGreen_memLp_two hgreen))
    (groundUniformElectronicForce_of_shortMajorant moment hessian major green hgreen
      (periodicGreen_memLp_two hgreen))

/-- **The signed Ward estimates of the ground state from the shell transfer.** The Hessian
premise of `groundSignedWardEstimates_of_hessian_and_shortMajorant` is discharged from the
ground count moment and the ground shell transfer. The premises are the ground twins of the
count moment, shell transfer and short force majorant premises of
`gibbsWardPassage_of_shellTransfer_and_shortMajorant`. -/
theorem groundSignedWardEstimates_of_shellTransfer_and_shortMajorant
    (moment : GroundCountExpMoment M) (transfer : GroundTaggedShellTransfer M)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      GroundUniformShortForceMajorant M η)
    {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green) :
    GroundSignedWardEstimates M (nuclear Λ M green) :=
  groundSignedWardEstimates_of_hessian_and_shortMajorant moment
    (groundUniformTaggedHessian_of_local_absorption
      (groundTaggedHessianLocalAbsorption_of_shellTransfer moment transfer)) major hgreen

/-! ## Consumer

The result is the `hward` argument of `zero_temperature_limit_physical_of_ground_estimates`:
the zero-temperature statement holds with the short force majorant in place of the signed Ward estimates. -/

example (M : NeutralMotif Λ)
    (G : GroundSequence M) (ν : Measure Cell) [IsFiniteMeasure ν] (hconv : G.Converges ν)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    (hcontact : GroundContact M)
    (moment : GroundCountExpMoment M) (transfer : GroundTaggedShellTransfer M)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      GroundUniformShortForceMajorant M η)
    {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green)
    (hcool : ∀ n : Cell → ℝ, Continuous n → InW2p Λ 2 n →
      (∃ c > (0 : ℝ), ∀ x, c ≤ n x) → Λ.vol * (∫ x, n x ∂μcell) = M.q →
      ∀ g, IsLaplacian Λ n g → MemLp g 2 μcell → FixedTargetCoolingBound Λ n g) :
    ∃ (n v : Cell → ℝ) (μ : ℝ) (O : GroundOccupation Λ v μ M.q),
      Continuous n ∧ InW2p Λ 2 n ∧ Λ.vol * (∫ x, n x ∂μcell) = M.q ∧
      (∀ f : C(Cell, ℝ), Λ.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) ∧
      TendstoUniformly G.density n atTop ∧ (∃ c > (0 : ℝ), ∀ x, c ≤ n x) ∧
      O.density =ᵐ[μcell] n ∧ Kato Λ v ∧
      MemLp (fun x => v x + PhysicalBoundary.nuclear Λ M green x) 3 μcell ∧
      WeakCellL3 v ∧
      (∀ {w μ'}, (W : GroundOccupation Λ w μ' M.q) → Kato Λ w →
        W.density =ᵐ[μcell] n → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) ∧
      ¬ ∃ (w : Cell → ℝ) (μ' : ℝ) (W : GroundOccupation Λ w μ' M.q),
        MemLp w 3 μcell ∧ W.density =ᵐ[μcell] n :=
  zero_temperature_limit_physical_of_ground_estimates M G ν hconv hInput hcontact moment
    transfer hgreen hcool
    (groundSignedWardEstimates_of_shellTransfer_and_shortMajorant moment transfer major hgreen)

end ThermalCrystals.Ground
