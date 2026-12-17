import ThermalCrystals.PhysicalSmearChoice
import ThermalCrystals.GibbsIntensiveCollar
import ThermalCrystals.GibbsShortRangeLocalization

/-! # Extensive canonical field and intensive physical collars for the clamped motif -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary

/-- The physical trial and replicated pole stability use the same clamped
energy shift. The actual tagged Hardy, spin-sector trial, heat trace,
canonical symmetry and energy comparison are proved in their source
modules. The analytic inputs here are the three stated Green laws. -/
theorem physical_field_of_green {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {β : ℝ} (hβ : 0 < β) {δ a d : ℝ} (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8*δ < ‖fromCoord Λ (fun i => (n i:ℝ))‖)
    (haδ : 2*a ≤ δ) (had : 4*a < d) (hN : NewtonEnclosedMassLaw)
    (hP : NewtonPotentialPoisson) (hLocal : GreenOffPoleLocalLaw) (shift : ∀ l : ℕ, 1 ≤ l → ℝ) :
    (∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl))/(8*Real.pi) ≤ C*(l:ℝ)^3) ∧
      ∀ O : Set Phys, IsCompact O → UniformGibbsCollarEnergy Λ M β η O := by
  obtain ⟨G₁,h₁,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨A,level⟩ := short_stability_of_green M η h₁ hη hδ hsep haδ had hN hP hLocal
  have stability l (hl : 1 ≤ l) (B : GibbsCell M β l hl) := level l hl β B (shift l hl)
  exact ⟨canonical_field_of_short_range M η hβ (a:=1/2) (by norm_num) A shift stability,
    fun _ hO => intensive_collar_of_short_range M η hβ (a:=1/2) (by norm_num) A shift stability hO⟩

/-- Every fixed lattice admits a single radial unit smear as small as any
prescribed positive physical scale. It works for all positive temperatures,
supercells, centers and full or fixed spin traces. -/
theorem physical_canonical_field {Λ : Lattice} (M : NeutralMotif Λ) {d : ℝ} (hd : 0 < d)
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hLocal : GreenOffPoleLocalLaw) :
    ∃ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile ∧ 4*a < d ∧
      ∀ β : ℝ, 0 < β → ∀ shift : (∀ l : ℕ, 1 ≤ l → ℝ),
      (∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
        (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl))/(8*Real.pi) ≤ C*(l:ℝ)^3) ∧
        ∀ O : Set Phys, IsCompact O → UniformGibbsCollarEnergy Λ M β η O := by
  obtain ⟨δ,a,η,hη,hδ,sep,small,small'⟩ := physical_smear_geometry Λ hd
  exact ⟨η,a,hη,small',fun _ hβ shift => physical_field_of_green M η hβ hη hδ sep small small'
    hN hP hLocal shift⟩

end ThermalCrystals.PhysicalBoundary
