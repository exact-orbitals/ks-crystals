module

public import ThermalCrystals.CountCutoffOnBall

/-! # The expected squared gradient of the cutoff at the chosen radius -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
namespace ThermalCrystals.RadialCountCutoff
open Interacting SmoothMultiplier

/-- If the derivatives of a cutoff are bounded by those of the product of the three factors, its
expected squared gradient is bounded by its mass and by the probability of a high count in the
outer ball. -/
theorem selected_cutoff_kinetic :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N))
      [IsProbabilityMeasure ν] (z : Phys) {r a t ℓ : ℝ}
      (hr : 0<r) (ha : 0<a) (ht : 2*r<t) (_hℓ : 0<ℓ),
      ℓ≤r → 2*r≤a → t+2*r≤2*a → 2*a<greenInjectivityRadius S →
      ∀ (K α b m : ℝ), 0≤K → 0<b →
      let χ := countProfile_cartesian S z hr
      let ξ := countProfile_cartesian S z ha
      let ρ := collarProfile_cartesian S z ℓ hr ht
      let G := derivatives (N := N) K α b χ ξ ρ
      let w := fun x : SectorConfig N =>
        lowerCountCutoff K α (profileCount χ.val x)*upperCountCutoff b (profileCount ξ.val x)
      let H := {x : SectorConfig N | b ≤ electronCount (torusBall S z (2*a)) x}
      (3/4)*(∫ x, (w x)^2 ∂ν) ≤ m →
      ∀ {f : Rep N} (J : Derivatives S f),
      (∀ i j x, |J.d i j x| ≤ |G.d i j x|) →
        (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
          4*(((K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2))*m) +
            3*(A*(D/r^2)/b)*ν.real H := by
  obtain ⟨A,hA,D,hD,all⟩ := kinetic_bound
  refine ⟨A,hA,D,hD,?_⟩
  intro S N ν _ z r a t ℓ hr ha ht lh scale core room fit K α b m hK hb χ ξ ρ G w H retain f J dom
  let C := (K^α)^2*(D/r^2)*(2*b)+4*A*(D/ℓ^2)
  have cn : 0≤C := by dsimp [C]; positivity
  have old := all S ν z hr ha ht lh scale core room fit K α b hK hb
  have bound : (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤ (∑ i, ∑ j, ∫ x, (G.d i j x)^2 ∂ν) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have ij (g : Rep N) : Integrable (fun x => (g x)^2) ν :=
      (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_mono (ij _) (ij _) (fun x => sq_le_sq.mpr (dom i j x))
  have total : (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
      3*(C*(∫ x, (w x)^2 ∂ν)+(A*(D/r^2)/b)*ν.real H) := bound.trans old
  have weighted := mul_le_mul_of_nonneg_left retain cn
  change _ ≤ 4*(C*m)+3*(A*(D/r^2)/b)*ν.real H
  linarith only [total,weighted]

end ThermalCrystals.RadialCountCutoff
