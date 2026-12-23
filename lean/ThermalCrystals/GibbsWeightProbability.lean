module

public import ThermalCrystals.ForceBalanceDoubleSmear
public import ThermalCrystals.GibbsShortRangeGreenTransfer
public import ThermalCrystals.GibbsCellMass
public import ThermalCrystals.CountLaw

/-! The probability of a weight under the Gibbs law, as a sum over the eigenstates. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
abbrev Config := SectorConfig (M.q*l^3)

/-- For a weight `g` with `|g| ≤ 1`, the Gibbs expectation of `g²` is the weighted sum of the
squared norms of `g ψₙ`. -/
theorem GibbsCell.weight_probability (B : GibbsCell M β l hl) (g : Config (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) :
    let term := fun n => canonicalGibbs B.levels n * ∫ x, ‖B.ψ n x‖^2 * g x^2
      ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable term ∧ ∑' n, term n = ((B.truncatedLaw g) univ).toReal := by
  have hb (x) : g x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2
  have h := B.bounded_observable (fun x => g x^2) (hm.pow_const 2) (fun x => ⟨sq_nonneg _,hb x⟩)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [GibbsCell.truncatedLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hm.pow_const 2).aestronglyMeasurable

end ThermalCrystals.Interacting
