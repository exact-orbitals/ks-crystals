import ThermalCrystals.NearbyUpper
import ThermalCrystals.NearbySpectralWeak

/-! Uniform two-sided bounds on the actual selected Γ orbital. -/
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Once the strict ground estimates hold for an inverse class, no further
potential regularity is needed for its essential upper bound. -/
theorem selected_ground_box_of_strict (L : Lattice) {β m M K p : ℝ} (hβ : 0 < β)
    {P : (Cell → ℝ) → Prop} (H : StrictGridGroundEstimates L β m M K p P) :
    SelectedGroundBox L β m M K p P := by
  apply selected_box_of_euler L hβ H
  intro G hG v ρ hv R hM i₀ g hu d hd hfloor hg hi j h hh _ f
  exact sampled_euler_step_weak R hG hM hu hd hfloor j hh f

/-- Handoff to the regularity estimate: the actual divided orbitals of this
inverse solve the weighted equation, with common ellipticity constants for
the coefficient. The bounds precede the mesh and all the sampled fibres. -/
theorem selected_uniform_quotient (L : Lattice) {β m M K p : ℝ}
    {P : (Cell → ℝ) → Prop} (hbox : SelectedGroundBox L β m M K p P) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap →
    (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
    ∀ {G}, 0 < G → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ g,
    IsCanonicalGridGround R i₀ g ∧ (∀ᵐ x ∂μcell, a ≤ (g x)^2 ∧ (g x)^2 ≤ b) ∧
    ∀ (j : Fin 3 → Fin G) (n : ℕ),
      let κ := gridPoint G j
      let χ := fun x => (R.E κ).φ n x / (g x : ℂ)
      ∃ hχ : MemH1 χ, ∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
      (∑ i, ∫ x, (g x : ℂ)^2*(conj (Quotient.covGrad L κ hχ i x) * Quotient.covGrad L κ hη i x) ∂μcell) =
        (2 * (((R.E κ).ε n - (R.E 0).ε i₀ : ℝ) : ℂ)) *
          ∫ x, (g x : ℂ)^2*(conj (χ x)*η x) ∂μcell := by
  obtain ⟨d,hd,U,hU,h⟩ := hbox
  refine ⟨d^2,by positivity,U^2,by positivity,?_⟩
  intro ρ lap hΔ hρ hK G hG v hv R
  obtain ⟨i₀,g,hu,hbounds⟩ := h ρ lap hΔ hρ hK hG v hv R
  refine ⟨i₀,g,hu,hbounds.mono (fun x hx => ⟨pow_le_pow_left₀ hd.le hx.1 2,
    pow_le_pow_left₀ (hu.2.1 x) hx.2 2⟩),?_⟩
  exact strict_ground_weak_quotient R hG (.of_forall fun x => (hρ x).2) hu hd
    (hbounds.mono fun _ hx => hx.1)

end ThermalCrystals.GridMinimizer
