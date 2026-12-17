import ThermalCrystals.GridTargetEnergy
import ThermalCrystals.GridH1Product

/-! # Relative densities on the full variation space -/
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Relative density is defined on the full variation space, without fixing its mass. -/
def relativeDensity (L : Lattice) (ρ : Cell → ℝ) (u : VariationSpace L) (θ : Cell) : ℝ :=
  ρ θ * (1 + variationValue L u θ)

theorem bounded_real_ae_norm (u : Lp ℝ ∞ μcell) : ∀ᵐ θ ∂μcell, |u θ| ≤ ‖u‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (u : Cell → ℝ)) (μ := μcell)] with θ hθ
  have h := ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne (hθ.trans eLpNormEssSup_le_eLpNorm_top)
  simpa only [Lp.norm_def, toReal_eNorm, Real.norm_eq_abs] using h

theorem relativeDensity_integrable {L : Lattice} {ρ : Cell → ℝ}
    (hρ : Integrable ρ μcell) (u : VariationSpace L) : Integrable (relativeDensity L ρ u) μcell := by
  have hu : ∀ᵐ θ ∂μcell, ‖variationValue L u θ‖ ≤ ‖variationValue L u‖ := by
    simpa only [Real.norm_eq_abs] using bounded_real_ae_norm (variationValue L u)
  have hp := hρ.bdd_mul (Lp.aestronglyMeasurable (variationValue L u)) hu
  have he : relativeDensity L ρ u = fun θ => ρ θ + variationValue L u θ * ρ θ := by
    funext θ
    dsimp [relativeDensity]
    ring
  rw [he]
  exact hρ.add hp

/-- Affinity is an a.e. identity on the quotient variation space. -/
theorem relativeDensity_affine (L : Lattice) (ρ : Cell → ℝ) (u v : VariationSpace L)
    {a c : ℝ} (hac : a + c = 1) :
    relativeDensity L ρ (a • u + c • v) =ᵐ[μcell]
      fun θ => a * relativeDensity L ρ u θ + c * relativeDensity L ρ v θ := by
  have hv : variationValue L (a • u + c • v) = a • variationValue L u + c • variationValue L v := by
    simp only [map_add, map_smul]
  have ha := Lp.coeFn_smul a (variationValue L u)
  have hc := Lp.coeFn_smul c (variationValue L v)
  have hadd := Lp.coeFn_add (a • variationValue L u) (c • variationValue L v)
  filter_upwards [ha, hc, hadd] with θ haθ hcθ haddθ
  dsimp only [relativeDensity]
  rw [hv, haddθ, Pi.add_apply, haθ, hcθ]
  change ρ θ * (1 + (a * variationValue L u θ + c * variationValue L v θ)) = _
  have hh := congrArg (fun t : ℝ => t * ρ θ) hac
  nlinarith

/-- A bounded representative of the L-infinity class, used only for pointwise witness
construction. The relative constraint continues to use its original a.e. class. -/
def variationRep {L : Lattice} (u : VariationSpace L) (θ : Cell) : ℝ :=
  max (-‖variationValue L u‖) (min ‖variationValue L u‖ (variationValue L u θ))

theorem variationRep_bounds {L : Lattice} (u : VariationSpace L) (θ : Cell) :
    -‖variationValue L u‖ ≤ variationRep u θ ∧ variationRep u θ ≤ ‖variationValue L u‖ := by
  exact ⟨le_max_left _ _, max_le (by linarith [norm_nonneg (variationValue L u)]) (min_le_left _ _)⟩

theorem variationRep_ae {L : Lattice} (u : VariationSpace L) :
    variationRep u =ᵐ[μcell] (variationValue L u : Cell → ℝ) := by
  filter_upwards [bounded_real_ae_norm (variationValue L u)] with θ hθ
  rw [abs_le] at hθ
  exact max_eq_right (hθ.1.trans_eq (min_eq_right hθ.2).symm) |>.trans (min_eq_right hθ.2)

/-- H1 is invariant under changing representatives on a null set. -/
theorem memH1_congr_ae {f g : Cell → ℂ} (he : f =ᵐ[μcell] g) (hf : MemH1 f) : MemH1 g := by
  refine ⟨(memLp_congr_ae he).mp hf.1, ?_⟩
  simpa only [coeff_congr_ae he] using hf.2

theorem variationRep_memH1 {L : Lattice} (u : VariationSpace L) :
    MemH1 (fun θ => (variationRep u θ : ℂ)) := by
  apply memH1_congr_ae _ (variation_memH1 L u)
  filter_upwards [boundedComplex_coe u.1.1, variationRep_ae u] with θ hθ hrep
  exact hθ.trans (congrArg Complex.ofReal hrep.symm)

end ThermalCrystals.GridMinimizer
