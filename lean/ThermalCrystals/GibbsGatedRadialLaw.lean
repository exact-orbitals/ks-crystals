import ThermalCrystals.GibbsRadialTaggedReplacement
import ThermalCrystals.SharedCountLaw

/-! # The spectator marginal of the radial replacement of a gated Gibbs law -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
private abbrev Config := SectorConfig (M.q*l^3)

/-- The gate mass is the canonical sum of the squared norms of the actually
gated many-electron eigenfunctions. -/
theorem GibbsCell.radialGateSuccess (B : GibbsCell M β l hl) (g : Config (M:=M) (l:=l) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) :
    let term := fun n => canonicalGibbs B.levels n * ∫ x, ‖B.ψ n x‖^2 * g x^2
      ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable term ∧ ∑' n, term n = ((B.radialGateLaw g) univ).toReal := by
  have hb (x) : g x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2
  have h := B.bounded_observable (fun x => g x^2) (hm.pow_const 2) (fun x => ⟨sq_nonneg _,hb x⟩)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [GibbsCell.radialGateLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hm.pow_const 2).aestronglyMeasurable


end ThermalCrystals.PhysicalBoundary
