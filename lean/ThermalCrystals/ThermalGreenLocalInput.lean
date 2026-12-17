import ThermalCrystals.GreenLocalRepresentative
import ThermalCrystals.GreenSmearing

/-! # Euclidean input for the supercell off-pole bound -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Laplacian
namespace ThermalCrystals

/-- Weyl's lemma on open subsets of physical space, in the weak-test
normalization of the retained local Green proof.

This is a theorem of the library: it is proved as
`ThermalCrystals.euclidean_harmonic_weyl` in `ThermalCrystals.EuclideanWeyl`
(and restated as `PhysicalBoundary.harmonicWeylLaw`).

Textbook result: E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies
in Mathematics 14, AMS, 2001, Theorem 9.3 (Weyl's lemma): if `Ω ⊆ ℝⁿ` is open
and a distribution `T ∈ 𝒟'(Ω)` satisfies `ΔT = 0` in `𝒟'(Ω)`, then `T` is a
harmonic function on `Ω` (it equals a `C^∞` function with zero Laplacian).
This `Prop` is the case `n = 3` with `T` given by a locally integrable function. -/
def HarmonicWeylLaw : Prop :=
  ∀ (U : Set Phys), IsOpen U → ∀ f : Phys → ℝ, LocallyIntegrableOn f U volume →
    (∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x => f x * (-(Δ φ x))) volume ∧ (∫ x, f x * (-(Δ φ x))) = 0) →
    ∃ h : Phys → ℝ, ContDiffOn ℝ ∞ h U ∧ (∀ x ∈ U, Δ h x = 0) ∧ h =ᵐ[volume.restrict U] f

/-- The short-kernel fundamental-solution identity also supplies the
Newton clause of local Euclidean regularity. -/
theorem euclidean_green_regularity (weyl : HarmonicWeylLaw) (hp : NewtonPotentialPoisson) :
    GreenEuclideanRegularity := by
  have hi : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by simp [Real.rpow_neg_one])
  refine ⟨weyl,hi,fun φ hs hc => ?_⟩
  obtain ⟨hd,hdc⟩ := AdjointCoulomb.laplacian_test hs hc
  exact ⟨AdjointCoulomb.integrable_mul_test hi hd.continuous.neg hdc.neg, hp.point φ hs hc⟩

/-- The constant is chosen at the primitive lattice, before the supercell
size and before the choice of its almost-everywhere Green representative. -/
theorem green_off_pole_of_weyl (weyl : HarmonicWeylLaw) (hp : NewtonPotentialPoisson) :
    GreenOffPoleLocalLaw := by
  intro Λ δ hδ hsep
  obtain ⟨n,hn,hmin⟩ := (greenInjectivityRadius_spec Λ).2.1
  have small : δ < greenInjectivityRadius Λ / 4 := by
    have hs : 8*δ < ‖greenLatticeVector Λ n‖ := hsep n hn
    linarith
  obtain ⟨G,hG,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨_,C,hC,bound⟩ := green_lower_scaled (euclidean_green_regularity weyl hp) hG hδ small
  refine ⟨C,hC,fun L hL H hH => ?_⟩
  obtain ⟨h,_,near⟩ := bound L hL hH
  exact ⟨h.value,h.ae_eq,near⟩

end ThermalCrystals
