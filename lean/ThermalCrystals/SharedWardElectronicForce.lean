import ThermalCrystals.SharedWardLongPairForce
import ThermalCrystals.PhysicalCanonicalFieldOfWeyl

/-! # The uniform electronic force and the Ward passage

Assembly of items (b) and (c). The bare nuclear part of the electronic force is
removed exactly (`uniformElectronicForce_of_pairForce`); the pair force splits
into the long and short parts (`uniformPairForce_of_long_short`); the long part
is bounded by the collar field energy of `physical_canonical_field_of_weyl`, the
density ceiling and the count moment (`uniformLongPairForce_of_collar`).
The other estimate in the force is the short pair force
`UniformShortPairForce` for small smears. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

/-- The exponential count moment at its radius bounds the exponential moment of the
ball count at every smaller radius, uniformly in the supercell and the center. -/
theorem GibbsCountExpMoment.smaller_radius {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {r c D : ℝ} (mom : ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
      let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
      (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
      (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
        D / (1 - Real.exp (-c / 2)))
    (hc : 0 < c) {a : ℝ} (har : a ≤ r) :
    ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) (z : Phys),
      (∫ x, Real.exp ((c/2) * (taggedCount (N := M.q*l^3)
        (radialCoreBall (Λ.supercell l hl) z a) x)^(5/4:ℝ)) ∂B.configurationLaw) ≤
        D / (1 - Real.exp (-c / 2)) := by
  classical
  intro l hl B z
  let S := Λ.supercell l hl
  have sub : radialCoreBall S z a ⊆ radialCoreBall S z r :=
    image_mono (Metric.closedBall_subset_closedBall har)
  have cnt (U : Set Cell) (x : SectorConfig (M.q*l^3)) : taggedCount (N := M.q*l^3) U x =
      ((Finset.univ.filter fun i => (x i).1 ∈ U).card : ℝ) := by
    simp [taggedCount, regionTagCount]
  have mono x : taggedCount (N := M.q*l^3) (radialCoreBall S z a) x ≤
      taggedCount (N := M.q*l^3) (radialCoreBall S z r) x := by
    rw [cnt, cnt]
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact sub hi)
  have pos U x : 0 ≤ taggedCount (N := M.q*l^3) U x := by rw [cnt]; positivity
  have bound U x : taggedCount (N := M.q*l^3) U x ≤ ((M.q*l^3 : ℕ) : ℝ) := by
    rw [cnt]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have integ (U : Set Cell) (hU : MeasurableSet U) :
      Integrable (fun x => Real.exp ((c/2) * (taggedCount (N := M.q*l^3) U x)^(5/4:ℝ)))
        B.configurationLaw := by
    refine Integrable.of_bound (C := Real.exp ((c/2) * ((M.q*l^3 : ℕ):ℝ)^(5/4:ℝ)))
      (((measurable_taggedCount hU).pow_const _).const_mul _).exp.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pos U x) (bound U x) (by norm_num)) (by positivity))
  refine (integral_mono (integ _ (measurableSet_radialCoreBall _ _ _))
    (integ _ (measurableSet_radialCoreBall _ _ _)) fun x => ?_).trans (mom B z).2
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (pos _ x) (mono x) (by norm_num)) (by positivity))

/-- **Uniform electronic force (items (b) and (c)).** For positive temperature,
Newton's laws and Weyl's lemma (Euclidean library inputs), the exponential
count moment, the intensive tagged Hessian and the short pair force for every
small smear give the uniform electronic force for the bare nuclear multiplier of
every periodic Green function. -/
theorem uniformElectronicForce_of_shortForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw)
    (moment : GibbsCountExpMoment Λ M β) (hessian : UniformTaggedHessian Λ M β)
    (short : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile → UniformShortPairForce Λ M β η) :
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      UniformElectronicForce Λ M β (nuclear Λ M G) := by
  obtain ⟨r,hr,c,hc,D,_,mom⟩ := moment
  obtain ⟨η,a,ha,small,field⟩ := physical_canonical_field_of_weyl M hr hN hP hW
  obtain ⟨_,collars⟩ := field β hβ (fun _ _ => 0)
  have collar := collars _ (isCompact_closedBall (0:Phys) (2*a))
  have har : a ≤ r := by linarith [ha.radius_pos]
  have count := GibbsCountExpMoment.smaller_radius mom hc har
  have long := uniformLongPairForce_of_collar η ha collar hessian (half_pos hc) count
  exact uniformElectronicForce_of_pairForce hessian
    (uniformPairForce_of_long_short hN hP ha hessian long (short η a ha))

/-- **Physical Gibbs–Ward passage.** The hypotheses are the floor
readouts, the exponential count moment, the canonical shell transfer and the
short pair force. Newton's laws and Weyl's lemma are Euclidean library inputs. -/
theorem gibbsWardPassage_of_shellTransfer_and_shortForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw)
    (floor : EventualSpectatorReadouts Λ M β)
    (moment : GibbsCountExpMoment Λ M β) (transfer : TaggedShellTransfer Λ M β)
    (short : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile → UniformShortPairForce Λ M β η) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_shellTransfer_and_force hβ floor moment transfer
    (uniformElectronicForce_of_shortForce hβ hN hP hW moment
      (uniformTaggedHessian_of_local_absorption
        (taggedHessianLocalAbsorption_of_shellTransfer moment transfer)) short)

end ThermalCrystals.PhysicalBoundary
