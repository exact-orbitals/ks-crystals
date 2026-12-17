import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.LiftTensorEnergyEquation

/-! # Local source identification on a lifted energy test -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Only local agreement of the two physical source columns is needed in an
interior equation. The principal transverse forcing is separated from the
first-tag drift without changing either kinetic term. -/
theorem EnergyEquationAt.split_principal (J Y : F →L[ℝ] H) (κ : ℝ) (w θ : energyGraph n J)
    (G k : Column n H) (S : Column n F) (U : Set (Space n)) (interior : InteriorEnergyTest J U θ)
    (split : ∀ᵐ x ∂volume, x∈U → G x=k x+Y (energyTransverse J w x))
    (eqn : EnergyEquationAt J w θ (originalDriftForcing J κ (⇑G) w) S) :
    EnergyEquationAt J w θ (originalDriftForcing J κ (⇑k) w + Y.compLpL 2 volume (energyTransverse J w)) S := by
  let p := Y.compLpL 2 volume (energyTransverse J w)
  have localPair : inner ℝ G (energyValue J θ) = inner ℝ (k+p) (energyValue J θ) := by
    obtain ⟨K,_,sub,supp⟩ := interior
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [supp,split,Lp.coeFn_add k p,Y.coeFn_compLpL (energyTransverse J w)] with x s h a b
    by_cases hx : x∈K
    · rw [h (sub hx),a,Pi.add_apply]
      change p x = _ at b
      rw [b]
    · rw [s hx,inner_zero_right,inner_zero_right]
  have coe (f : Column n H) : jetColumn (⇑f)=f := by simp [jetColumn,Lp.memLp]
  unfold EnergyEquationAt at eqn ⊢
  simp only [originalDriftForcing,coe,inner_add_left] at eqn ⊢
  rw [inner_add_left] at localPair
  dsimp only [p] at localPair
  linarith only [eqn,localPair]
end ThermalCrystals.Ground.LiftRegularity
