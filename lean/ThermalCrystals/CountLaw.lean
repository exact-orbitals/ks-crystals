module

public import ThermalCrystals.GibbsCellMass

/-! # The mass of the Gibbs state after multiplication by a cutoff -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The law of the configurations in the Gibbs state after multiplication of the wave functions by
a real function `g`. Its total mass is the expectation of `g²`. -/
def GibbsCell.truncatedLaw (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ) :=
  B.configurationLaw.withDensity fun x => ENNReal.ofReal (g x ^ 2)

theorem GibbsCell.truncatedLaw_le (B : GibbsCell M β l hl) {g : SectorConfig (M.q*l^3) → ℝ}
    (hg : ∀ x, |g x| ≤ 1) : B.truncatedLaw g ≤ B.configurationLaw := by
  calc
    _ ≤ B.configurationLaw.withDensity (fun _ => 1) := withDensity_mono (ae_of_all _ fun x =>
      ENNReal.ofReal_le_one.mpr (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2))
    _ = _ := withDensity_one

end ThermalCrystals.Interacting
