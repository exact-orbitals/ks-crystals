import ThermalCrystals.GridStrictGround
import ThermalCrystals.WeakQuotientEquation

/-! Handoff to the quotient equation and a probe on the true free-grid inverse. -/
open MeasureTheory Filter Set Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- The same normalized strict Γ ground supplies every sampled Bloch orbital
in the physical weak quotient equation, with its factor two and Haar measure. -/
theorem strict_ground_weak_quotient {L : Lattice} {β M d : ℝ} {v ρ u : Cell → ℝ}
    {G i₀ : ℕ} (R : GridFDRep L β 0 v ρ G) (hG : 0 < G)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hu : IsCanonicalGridGround R i₀ u)
    (hd : 0 < d) (hfloor : ∀ᵐ x ∂μcell, d ≤ u x) (j : Fin 3 → Fin G) (n : ℕ) :
    let κ := gridPoint G j
    let χ := fun x => (R.E κ).φ n x / (u x : ℂ)
    ∃ hχ : MemH1 χ, ∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
      (∑ i, ∫ x, (u x : ℂ)^2*(conj (Quotient.covGrad L κ hχ i x) * Quotient.covGrad L κ hη i x) ∂μcell) =
        (2 * (((R.E κ).ε n - (R.E 0).ε i₀ : ℝ) : ℂ)) *
          ∫ x, (u x : ℂ)^2*(conj (χ x)*η x) ∂μcell := by
  apply Quotient.weak_quotient_equation hu.2.2.2.1 ((R.E _).eigen n)
    (canonicalGround_memLp_top R hG hM hu).ofReal (Quotient.grid_orbital_memLp_top R hG hM j n) hd hfloor

end ThermalCrystals.GridMinimizer
