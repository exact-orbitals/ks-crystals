import ThermalCrystals.GibbsCellMass

/-! # Normalization of the gated canonical configuration law -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The unnormalized law of the canonical state after multiplication of its
wave functions by a real spatial gate. Its mass is the gate success probability. -/
def GibbsCell.radialGateLaw (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ) :=
  B.configurationLaw.withDensity fun x => ENNReal.ofReal (g x ^ 2)

/-- The same conditioning for a successful gate, including spectator correlations. -/
def GibbsCell.radialSelectedLaw (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ) :=
  ((B.radialGateLaw g) univ)⁻¹ • B.radialGateLaw g

theorem GibbsCell.radialGateLaw_le (B : GibbsCell M β l hl) {g : SectorConfig (M.q*l^3) → ℝ}
    (hg : ∀ x, |g x| ≤ 1) : B.radialGateLaw g ≤ B.configurationLaw := by
  calc
    _ ≤ B.configurationLaw.withDensity (fun _ => 1) := withDensity_mono (ae_of_all _ fun x =>
      ENNReal.ofReal_le_one.mpr (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2))
    _ = _ := withDensity_one

theorem GibbsCell.radialSelectedLaw_prob (B : GibbsCell M β l hl) {g : SectorConfig (M.q*l^3) → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (hp : (B.radialGateLaw g) univ ≠ 0) :
    IsProbabilityMeasure (B.radialSelectedLaw g) := by
  have fin := (B.radialGateLaw_le hg univ).trans_lt (measure_lt_top _ _)
  exact ⟨by simp [GibbsCell.radialSelectedLaw,ENNReal.inv_mul_cancel hp fin.ne]⟩

end ThermalCrystals.PhysicalBoundary
