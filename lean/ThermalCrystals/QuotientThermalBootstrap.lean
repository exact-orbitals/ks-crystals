import ThermalCrystals.QuotientGridMoments

/-! Uniform quantitative thermal bootstrap for the coefficient of the quotient equation.
All constants precede the choice of grid and raw eigenbasis. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace ThermalCrystals.QuotientThermal

/-- Scalar DGNM polynomial bounds with degree k give mesh-independent Hölder constants
for the actual quotient density, using only the occupation q-moment of that mesh
and a spectral floor. The required absolute shifted energy moment has degree 2k. -/
theorem quotientDensity_grid_bootstrap {β q B A M : ℝ} (hβ : 0 < β) (hq : q < 1)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) {u α : ℝ}, |u| ≤ B →
    (∀ j i, -B ≤ energy R j i) → (∀ j, Summable fun i => fd β 0 (energy R j i)^q) →
    ((G:ℝ)^3)⁻¹ * (∑ j : Fin 3 → Fin G, ∑' i, fd β 0 (energy R j i)^q) ≤ M →
    ∀ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ,
      (∀ j i x, ‖χ j i x‖ ≤ A*(1+|energy R j i-u|)^k) →
      (∀ j i x y, ‖χ j i x - χ j i y‖ ≤ A*(1+|energy R j i-u|)^k * dist x y^α) →
        (∀ x, quotientDensity R χ x ≤ K) ∧ ∀ x y,
          |quotientDensity R χ x - quotientDensity R χ y| ≤ (2*K)*dist x y^α := by
  obtain ⟨C,hC,h⟩ := shifted_moment_of_grid_occupation hβ hq hB (k*2)
  refine ⟨A^2*(C*M),by positivity,?_⟩
  intro L v ρ G R u α hu hbot hqsum hmass χ hsup hhold
  obtain ⟨hs,hm⟩ := h R hu hbot hqsum hmass
  simp only [pow_mul] at hs hm
  obtain ⟨hz,hd⟩ := quotientDensity_holder R χ (fun j i => (1+|energy R j i-u|)^k) hs hsup hhold
  refine ⟨fun x => (hz x).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg A)), ?_⟩
  intro x y
  apply (hd x y).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg A)]

end ThermalCrystals.QuotientThermal
