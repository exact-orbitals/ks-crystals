import ThermalCrystals.SharedTaggedHessianCutoffResidual
import ThermalCrystals.SharedTaggedHessianShortAnchorCost
import ThermalCrystals.PhysicalSpectatorRemovalInput

/-! # A common local integral for the nuclear kinetic estimates

The label exchange is done in the physical spectator sector, before
any upper bound. The one selected slot with its factor n is exactly
the unweighted sum of local mass and kinetic energy over all slots.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary TaggedHessian PhysicalSpectator

variable {S : Lattice} {n : ℕ}

/-- Local mass plus three squared derivatives at a single label. -/
def oneHoleNuclear_slot (U : Set Cell) (u : SpaceSpinL2 S n) (i : Fin n)
    (q : SectorConfig n) : ℝ :=
  U.indicator (fun _ => (1:ℝ)) (q i).1 *
    (‖u q‖^2 + ∑ d, ‖hardySectorGradient S u i d q‖^2)

theorem oneHoleNuclear_slot_nonneg (U : Set Cell) (u : SpaceSpinL2 S n) (i : Fin n)
    (q : SectorConfig n) : 0 ≤ oneHoleNuclear_slot U u i q :=
  mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem marked_sq {U : Set Cell} (hU : MeasurableSet U) (i : Fin n)
    (u : SpaceSpinL2 S n) : Integrable (fun q : SectorConfig n =>
      U.indicator (fun _ => (1:ℝ)) (q i).1 * ‖u q‖^2) (fermionConfigMeasure S n) := by
  refine (Lp.memLp u).norm.integrable_sq.bdd_mul (c := 1)
    ((measurable_const.indicator hU).comp
      (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable (.of_forall fun q => ?_)
  by_cases h : (q i).1 ∈ U <;> simp [h]

theorem oneHoleNuclear_slot_integrable {U : Set Cell} (hU : MeasurableSet U)
    (u : SpaceSpinL2 S n) (i : Fin n) :
    Integrable (oneHoleNuclear_slot U u i) (fermionConfigMeasure S n) := by
  unfold oneHoleNuclear_slot
  simp only [mul_add, Finset.mul_sum]
  exact (marked_sq hU i u).add (integrable_finsetSum _ fun d _ =>
    marked_sq hU i (hardySectorGradient S u i d))

private theorem slot_integral {U : Set Cell} (hU : MeasurableSet U)
    (u : SpaceSpinL2 S n) (i : Fin n) :
    let μ := fermionConfigMeasure S n
    let f := U.indicator (fun _ => (1:ℝ))
    (∫ q, oneHoleNuclear_slot U u i q ∂μ) =
      (∫ q, f (q i).1 * ‖u q‖^2 ∂μ) +
        ∑ d, ∫ q, f (q i).1 * ‖WardPilot.first S u i d q‖^2 ∂μ := by
  intro μ f
  have hi (d : Fin 3) := marked_sq hU i (hardySectorGradient S u i d)
  simp only [oneHoleNuclear_slot, mul_add, Finset.mul_sum, wardFirst_eq_hardySectorGradient]
  rw [integral_add (marked_sq hU i u) (integrable_finsetSum _ fun d _ => hi d),
    integral_finsetSum _ fun d _ => hi d]

/-- The spectator multiplicity is exhausted by this equality. -/
theorem oneHoleNuclear_slot_exchange {U : Set Cell} (hU : MeasurableSet U)
    (u : SpaceSpinL2 S n) (hf : u ∈ FermionSpace S n) (hu : sectorMemH1 S u)
    (i : Fin n) :
    (n : ℝ) * (∫ q, oneHoleNuclear_slot U u i q ∂fermionConfigMeasure S n) =
      ∫ q, ∑ t, oneHoleNuclear_slot U u t q ∂fermionConfigMeasure S n := by
  rw [integral_finsetSum _ fun t _ => oneHoleNuclear_slot_integrable hU u t]
  symm
  refine sum_window_perm (f := fun t =>
    ∫ q, oneHoleNuclear_slot U u t q ∂fermionConfigMeasure S n) (fun t k => ?_) i
  rw [slot_integral hU u t, slot_integral hU u k]
  exact congrArg₂ (· + ·) (mass_window_perm u hf (U.indicator (fun _ => (1:ℝ))) t k)
    (Finset.sum_congr rfl fun d _ => first_window_perm u hu hf d (U.indicator (fun _ => (1:ℝ))) t k)

/-- Unweighted local cost on one fermionic slice. -/
def oneHoleNuclear_local_cost (U : Set Cell) (u : SpaceSpinL2 S n) : ℝ :=
  ∫ q, ∑ i, oneHoleNuclear_slot U u i q ∂fermionConfigMeasure S n

theorem oneHoleNuclear_slot_sum (U : Set Cell) (u : SpaceSpinL2 S n) (q : SectorConfig n) :
    ∑ i, oneHoleNuclear_slot U u i q = taggedCount U q * ‖u q‖^2 +
      ∑ i, U.indicator (fun _ => (1:ℝ)) (q i).1 *
        ∑ d, ‖hardySectorGradient S u i d q‖^2 := by
  simp only [oneHoleNuclear_slot, mul_add, Finset.sum_add_distrib,
    PhysicalBoundary.taggedCount_eq_sum, Finset.sum_mul]

end ThermalCrystals.Ground
